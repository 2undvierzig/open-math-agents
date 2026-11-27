import OMAStatements.S_oeis_a002293

open List

private def Avoids (w : List ℕ) : Prop :=
  ∀ ⦃x y z : ℕ⦄, [x, y, z] <+ w → x ≤ y → x ≤ z

private def OrderedCut (L R : List ℕ) : Prop := ∀ x ∈ L, ∀ z ∈ R, x ≤ z

private theorem triple_append_cases {x y z : ℕ} {L R : List ℕ}
    (h : [x, y, z] <+ L ++ R) :
    [x, y, z] <+ L ∨ ([x, y] <+ L ∧ z ∈ R) ∨ (x ∈ L ∧ [y, z] <+ R) ∨ [x, y, z] <+ R := by
  obtain ⟨u, v, he, hu, hv⟩ := List.sublist_append_iff.mp h
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
  · exact Or.inr (Or.inr (Or.inr (by simpa using he ▸ hv)))
  · have hh : x = a ∧ [y, z] = v := by simpa using he
    obtain ⟨rfl, rfl⟩ := hh
    exact Or.inr (Or.inr (Or.inl ⟨List.singleton_sublist.mp hu, hv⟩))
  · have hh : x = a ∧ y = b ∧ [z] = v := by simpa using he
    obtain ⟨rfl, rfl, rfl⟩ := hh
    exact Or.inr (Or.inl ⟨hu, List.singleton_sublist.mp hv⟩)
  · have hh : x = a ∧ y = b ∧ z = c ∧ u = [] ∧ v = [] := by simpa using he
    obtain ⟨rfl, rfl, rfl, hh⟩ := hh
    have : u = [] := hh.1
    subst u
    exact Or.inl hu

private theorem disallow_top {m : ℕ} {w : List ℕ} (hm : ∀ x ∈ w, x < m) :
    m ∉ w := by
  intro h
  exact (Nat.lt_irrefl m) (hm m h)

private theorem avoids_append_top {m : ℕ} {w : List ℕ} (hb : ∀ x ∈ w, x ≤ m) :
    Avoids (w ++ [m]) ↔ Avoids w := by
  constructor
  · intro h x y z ht hxy
    exact h (ht.trans (sublist_append_left _ _)) hxy
  · intro h x y z ht hxy
    rcases triple_append_cases ht with hl | ⟨hl, hr⟩ | ⟨hl, hr⟩ | hr
    · exact h hl hxy
    · have hz : z = m := by simpa using hr
      exact hz ▸ hb x (hl.subset (by simp))
    · have hh := hr.length_le
      simp at hh
    · have hh := hr.length_le
      simp at hh

private theorem avoids_insert_top {m : ℕ} {L R : List ℕ}
    (hL : ∀ x ∈ L, x < m) (hR : ∀ x ∈ R, x < m) :
    Avoids (L ++ m :: R) ↔ Avoids (L ++ R) ∧ OrderedCut L R := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro x y z ht hxy
      exact h (ht.trans ((List.Sublist.refl L).append (List.sublist_cons_self _ _))) hxy
    · intro x hx z hz
      apply h (y := m) _ (hL _ hx).le
      exact (List.singleton_sublist.mpr hx).append ((List.singleton_sublist.mpr hz).cons_cons m)
  · rintro ⟨h, hc⟩ x y z ht hxy
    by_contra! hzx
    have hbound : ∀ t ∈ (L ++ m :: R), t ≤ m := by
      intro t hin
      rcases List.mem_append.mp hin with hl | hr
      · exact (hL t hl).le
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact le_rfl
        · exact (hR t hr).le
    have hy : y ≤ m := hbound y (ht.subset (by simp))
    have hz : z < m := hzx.trans_le (hxy.trans hy)
    rcases hy.lt_or_eq with hy | rfl
    · let keep := fun t : ℕ => decide (t < m)
      have hl : L.filter keep = L := List.filter_eq_self.mpr (fun t ht => by simp [keep, hL t ht])
      have hr : R.filter keep = R := List.filter_eq_self.mpr (fun t ht => by simp [keep, hR t ht])
      have hf := ht.filter keep
      have hl' : (L ++ m :: R).filter keep = L ++ R := by
        rw [List.filter_append, hl]
        simp [keep, show R.filter (fun t => decide (t < m)) = R from hr]
      rw [hl'] at hf
      simp [keep, hxy.trans_lt hy, hy, hz] at hf
      exact (not_le_of_gt hzx) (h hf hxy)
    · rcases triple_append_cases ht with hl | ⟨hl, hr⟩ | ⟨hl, hr⟩ | hr
      · exact disallow_top hL (hl.subset (by simp))
      · exact disallow_top hL (hl.subset (by simp))
      · have hzr : z ∈ R := by
          have hzmem : z ∈ y :: R := hr.subset (by simp)
          exact (List.mem_cons.mp hzmem).resolve_left (ne_of_lt hz)
        exact (not_le_of_gt hzx) (hc x hl z hzr)
      · rcases List.cons_sublist_cons'.mp hr with hrr | ⟨_, hrr⟩
        · exact disallow_top hR (hrr.subset (by simp))
        · exact disallow_top hR (hrr.subset (by simp))

private theorem avoids_augment_top {m : ℕ} {L R : List ℕ}
    (hL : ∀ x ∈ L, x < m) (hR : ∀ x ∈ R, x < m) :
    Avoids ((L ++ m :: R) ++ [m, m]) ↔ Avoids (L ++ R) ∧ OrderedCut L R := by
  have hb : ∀ x ∈ L ++ m :: R, x ≤ m := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact (hL _ h).le
    · rcases List.mem_cons.mp h with rfl | h
      · exact le_rfl
      · exact (hR _ h).le
  have hb' : ∀ x ∈ (L ++ m :: R) ++ [m], x ≤ m := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hb _ h
    · have he : x = m := by simpa using h
      exact he.le
  rw [show [m, m] = [m] ++ [m] by rfl, ← List.append_assoc,
    avoids_append_top hb', avoids_append_top hb, avoids_insert_top hL hR]

private def GoodGap (w : List ℕ) (k : ℕ) : Prop := OrderedCut (w.take k) (w.drop k)

private theorem good_augmented_gaps {m k : ℕ} {L R : List ℕ}
    (hL : ∀ x ∈ L, x < m) (hR : ∀ x ∈ R, x < m) :
    GoodGap (L ++ m :: (R ++ [m, m])) k ↔
      (k ≤ L.length ∧ GoodGap (L ++ R) k) ∨ L.length + R.length + 1 ≤ k := by
  unfold GoodGap
  by_cases hk : k ≤ L.length
  · rw [take_append_of_le_length hk, take_append_of_le_length hk,
      drop_append_of_le_length hk, drop_append_of_le_length hk]
    have hn : ¬L.length + R.length + 1 ≤ k := by omega
    simp only [hk, true_and, hn, or_false]
    constructor
    · intro h x hx z hz
      apply h x hx z
      rcases mem_append.mp hz with hz | hz
      · exact mem_append_left _ hz
      · exact mem_append_right _ (mem_cons_of_mem _ (mem_append_left _ hz))
    · intro h x hx z hz
      have hxm : x ≤ m := (hL x (mem_of_mem_take hx)).le
      rcases mem_append.mp hz with hz | hz
      · exact h x hx z (mem_append_left _ hz)
      · rcases mem_cons.mp hz with rfl | hz
        · exact hxm
        · rcases mem_append.mp hz with hz | hz
          · exact h x hx z (mem_append_right _ hz)
          · have he : z = m := by simpa using hz
            exact he ▸ hxm
  · obtain ⟨t, rfl⟩ : ∃ t, k = L.length + (t + 1) := ⟨k - L.length - 1, by omega⟩
    rw [take_length_add_append, drop_length_add_append, take_succ_cons, drop_succ_cons]
    simp only [show ¬L.length + (t + 1) ≤ L.length by omega, false_and, false_or]
    have hle : L.length + R.length + 1 ≤ L.length + (t + 1) ↔ R.length ≤ t := by omega
    rw [hle]
    constructor
    · intro h
      by_contra! hn
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (R.drop t) (by
        exact fun e => (not_le_of_gt hn) (List.drop_eq_nil_iff.mp e))
      have h₁ : m ∈ L ++ m :: (R ++ [m, m]).take t := by simp
      have h₂ : z ∈ (R ++ [m, m]).drop t := by
        rw [drop_append_of_le_length hn.le]
        exact mem_append_left _ hz
      exact (not_le_of_gt (hR z ((List.drop_sublist _ _).subset hz))) (h m h₁ z h₂)
    · intro ht x hx z hz
      have hzz : z = m := by
        rw [List.drop_append, List.drop_eq_nil_iff.mpr ht, List.nil_append] at hz
        exact by simpa using (List.drop_sublist _ _).subset hz
      subst z
      rcases List.mem_append.mp hx with hx | hx
      · exact (hL _ hx).le
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · rcases List.mem_append.mp (mem_of_mem_take hx) with hx | hx
          · exact (hR _ hx).le
          · have he : x = m := by simpa using hx
            exact he.le

private theorem top_decomposition {m : ℕ} {w : List ℕ}
    (hw : Avoids w) (hm : w.count m = 3) (hb : ∀ x ∈ w, x ≤ m) :
    ∃ L R : List ℕ, w = (L ++ m :: R) ++ [m, m] ∧
      (∀ x ∈ L, x < m) ∧ (∀ x ∈ R, x < m) ∧ Avoids (L ++ R) ∧ OrderedCut L R := by
  obtain ⟨L, rem, rfl, hL⟩ := eq_append_cons_of_mem (count_pos_iff.mp (by omega : 0 < w.count m))
  have hc : rem.count m = 2 := by
    simp [count_eq_zero_of_not_mem hL] at hm
    omega
  obtain ⟨R, tail, rfl, hR⟩ := eq_append_cons_of_mem (count_pos_iff.mp (by omega : 0 < rem.count m))
  have hc' : tail.count m = 1 := by
    simp [count_eq_zero_of_not_mem hR] at hc
    omega
  have ht (z : ℕ) (hz : z ∈ tail) : m = z := by
    have hzle : z ≤ m := hb z (by simp [hz])
    apply le_antisymm _ hzle
    have h₂ : [m, z] <+ R ++ m :: tail :=
      ((List.singleton_sublist.mpr hz).cons_cons m).trans (List.sublist_append_right _ _)
    have hh : [m, m, z] <+ L ++ m :: (R ++ m :: tail) :=
      (h₂.cons_cons m).trans (List.sublist_append_right _ _)
    exact hw hh le_rfl
  have htail : [m] = tail := by
    simpa [hc'] using List.replicate_count_eq_of_count_eq_length (List.count_eq_length.mpr ht)
  subst tail
  have hlt (x : ℕ) (hx : x ∈ L) : x < m :=
    lt_of_le_of_ne (hb x (by simp [hx])) (fun h => hL (h ▸ hx))
  have hrt (x : ℕ) (hx : x ∈ R) : x < m :=
    lt_of_le_of_ne (hb x (by simp [hx])) (fun h => hR (h ▸ hx))
  have e : L ++ m :: (R ++ m :: [m]) = (L ++ m :: R) ++ [m, m] := by simp [List.append_assoc]
  rw [e] at hw
  exact ⟨L, R, e, hlt, hrt, (avoids_augment_top hlt hrt).mp hw⟩

private def Uniform (n : ℕ) (w : List ℕ) : Prop :=
  (∀ x ∈ w, x < n) ∧ (∀ x < n, w.count x = 3) ∧ Avoids w

private def grow (n : ℕ) (w : List ℕ) (k : ℕ) : List ℕ :=
  w.take k ++ n :: (w.drop k ++ [n,n])

private theorem count_grow (n x : ℕ) (w : List ℕ) (k : ℕ) (h : x ≠ n) :
    (grow n w k).count x = w.count x := by
  have hc : (w.take k).count x + (w.drop k).count x = w.count x := by
    rw [← List.count_append, List.take_append_drop]
  simpa [grow, Ne.symm h] using hc

private theorem grow_valid {n k : ℕ} {w : List ℕ}
    (hw : Uniform n w) (hk : GoodGap w k) : Uniform (n + 1) (grow n w k) := by
  have hL : ∀ x ∈ w.take k, x < n := fun x h => hw.1 x (mem_of_mem_take h)
  have hR : ∀ x ∈ w.drop k, x < n := fun x h => hw.1 x ((drop_sublist _ _).subset h)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change x ∈ (w.take k ++ n :: (w.drop k ++ [n,n])) at hx
    rcases mem_append.mp hx with hx | hx
    · exact Nat.lt_succ_of_lt (hL x hx)
    · rcases mem_cons.mp hx with rfl | hx
      · omega
      · rcases mem_append.mp hx with hx | hx
        · exact Nat.lt_succ_of_lt (hR x hx)
        · have : x = n := by simpa using hx
          omega
  · intro x hx
    by_cases he : x = n
    · subst x
      simp [grow, count_eq_zero_of_not_mem (disallow_top hL), count_eq_zero_of_not_mem (disallow_top hR)]
    · exact (count_grow _ _ _ _ he).trans (hw.2.1 _ (by omega))
  · have ha : Avoids (w.take k ++ w.drop k) := by simpa using hw.2.2
    have h := (avoids_augment_top hL hR).mpr ⟨ha,hk⟩
    simpa [grow, List.append_assoc] using h

private theorem grow_surjective {n : ℕ} {v : List ℕ} (hv : Uniform (n + 1) v) :
    ∃ w k, Uniform n w ∧ k ≤ w.length ∧ GoodGap w k ∧ grow n w k = v := by
  obtain ⟨L, R, he, hl, hr, ha, hc⟩ := top_decomposition hv.2.2
    (hv.2.1 _ (Nat.lt_succ_self _)) (fun x hx => Nat.le_of_lt_succ (hv.1 x hx))
  have hform : grow n (L ++ R) L.length = v := by
    rw [he, grow, List.take_append_length, List.drop_append_length]
    simp [List.append_assoc]
  refine ⟨L ++ R, L.length, ⟨?_, ?_, ha⟩, by simp, ?_, hform⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (hl x) (hr x)
  · intro x hx
    rw [← count_grow n x (L ++ R) L.length hx.ne, hform]
    exact hv.2.1 _ (Nat.lt_succ_of_lt hx)
  · simpa [GoodGap, List.take_append_length, List.drop_append_length] using hc

private theorem grow_index {n k : ℕ} {w : List ℕ} (hw : Uniform n w) (hk : k ≤ w.length) :
    (grow n w k).idxOf n = k := by
  have h : n ∉ w.take k := disallow_top (fun x hx => hw.1 x (mem_of_mem_take hx))
  simp [grow, List.idxOf_append_of_notMem h, List.length_take, Nat.min_eq_left hk]

private theorem grow_filter {n k : ℕ} {w : List ℕ} (hw : Uniform n w) :
    (grow n w k).filter (fun x => decide (x < n)) = w := by
  have hL : (w.take k).filter (fun x => decide (x < n)) = w.take k :=
    List.filter_eq_self.mpr (fun x hx => by simp [hw.1 x (mem_of_mem_take hx)])
  have hR : (w.drop k).filter (fun x => decide (x < n)) = w.drop k :=
    List.filter_eq_self.mpr (fun x hx => by simp [hw.1 x ((drop_sublist _ _).subset hx)])
  simp [grow, List.filter_append, hL, hR]

open scoped BigOperators

private noncomputable def gaps (w : List ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (w.length + 1)).filter (GoodGap w)

private theorem mem_gaps {w : List ℕ} {k : ℕ} : k ∈ gaps w ↔ k ≤ w.length ∧ GoodGap w k := by
  classical
  simp [gaps]

private theorem card_gaps_grow {n k : ℕ} {w : List ℕ} (hw : Uniform n w) (hk : k ∈ gaps w) :
    (gaps (grow n w k)).card = ((gaps w).filter (· ≤ k)).card + 3 := by
  have hkw := (mem_gaps.mp hk).1
  have hl : (w.take k).length = k := by simp [Nat.min_eq_left hkw]
  have hlen : (grow n w k).length = w.length + 3 := by
    simp [grow, hl]; omega
  have hg (i : ℕ) : GoodGap (grow n w k) i ↔
      (i ≤ k ∧ GoodGap w i) ∨ w.length + 1 ≤ i := by
    have hf := good_augmented_gaps (m := n) (k := i)
      (L := w.take k) (R := w.drop k)
      (fun x hx => hw.1 x (mem_of_mem_take hx)) (fun x hx => hw.1 x ((drop_sublist _ _).subset hx))
    have hsumLen : (w.take k).length + (w.drop k).length = w.length := by
      rw [← List.length_append, List.take_append_drop]
    rw [hsumLen] at hf
    simpa only [grow, hl, List.take_append_drop] using hf
  have heq : gaps (grow n w k) = (gaps w).filter (· ≤ k) ∪ Finset.Ico (w.length + 1) (w.length + 4) := by
    ext i
    simp only [mem_gaps, hlen, hg, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨_, ⟨hi, hgood⟩ | hi⟩
      · exact Or.inl ⟨⟨by omega, hgood⟩, hi⟩
      · exact Or.inr ⟨hi, by omega⟩
    · rintro (⟨⟨hi, hgood⟩, hip⟩ | ⟨hi, hi'⟩)
      · exact ⟨by omega, Or.inl ⟨hip, hgood⟩⟩
      · exact ⟨by omega, Or.inr hi⟩
  rw [heq, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]
    intro i hi hI
    have hh := (mem_gaps.mp (Finset.mem_filter.mp hi).1).1
    have hI' := (Finset.mem_Ico.mp hI).1
    omega

private theorem sum_gap_ranks (S : Finset ℕ) (f : ℕ → ℤ) :
    (∑ k ∈ S, f ((S.filter (· ≤ k)).card + 3)) =
      ∑ j ∈ Finset.range S.card, f (j + 4) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hlt ih =>
    have hnot : a ∉ S := fun ha => (Nat.lt_irrefl _) (hlt _ ha)
    have ha : (insert a S).filter (· ≤ a) = insert a S := by
      apply Finset.filter_eq_self.mpr
      intro x hx
      exact (Finset.mem_insert.mp hx).elim (fun h => h.le) (fun h => (hlt _ h).le)
    rw [Finset.sum_insert hnot, ha, Finset.card_insert_of_notMem hnot, Finset.sum_range_succ]
    have hfil (k : ℕ) (hk : k ∈ S) : (insert a S).filter (· ≤ k) = S.filter (· ≤ k) := by
      rw [Finset.filter_insert, if_neg (Nat.not_le_of_lt (hlt _ hk))]
    have hsum : (∑ k ∈ S, f (((insert a S).filter (· ≤ k)).card + 3)) =
        ∑ k ∈ S, f ((S.filter (· ≤ k)).card + 3) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hfil _ hk]
    rw [hsum, ih]
    exact add_comm _ _

private def weight : ℕ → ℕ → ℤ
  | 0, _ => 1
  | s + 1, h => ((4 * s + h + 3).choose (s + 1) : ℤ) - 3 * ((4 * s + h + 3).choose s : ℤ)

private theorem weight_zero (s : ℕ) : weight (s + 1) 0 = 0 := by
  change ((4 * s + 3).choose (s + 1) : ℤ) - 3 * ((4 * s + 3).choose s : ℤ) = 0
  have hN : (4 * s + 3).choose (s + 1) * (s + 1) = (4 * s + 3).choose s * (3 * (s + 1)) := by
    rw [Nat.choose_succ_right_eq, show 4 * s + 3 - s = 3 * (s + 1) by omega]
  have hZ : ((4 * s + 3).choose (s + 1) : ℤ) * ((s : ℤ) + 1) =
      ((4 * s + 3).choose s : ℤ) * (3 * ((s : ℤ) + 1)) := by exact_mod_cast hN
  have hh : (((4 * s + 3).choose (s + 1) : ℤ) - 3 * ((4 * s + 3).choose s : ℤ)) *
      ((s : ℤ) + 1) = 0 := by linarith
  exact (mul_eq_zero.mp hh).resolve_right (by positivity)

private theorem weight_step (s h : ℕ) : weight (s + 1) (h + 1) = weight (s + 1) h + weight s (h + 4) := by
  rcases s with _ | s
  · simp [weight, Nat.choose_one_right, Nat.cast_add]
  · simp only [weight]
    have h₁ : 4 * (s + 1) + (h + 1) + 3 = (4 * (s + 1) + h + 3) + 1 := by omega
    have h₂ : 4 * s + (h + 4) + 3 = 4 * (s + 1) + h + 3 := by omega
    rw [h₁, h₂, Nat.choose_succ_succ' (4 * (s + 1) + h + 3) (s + 1),
      Nat.choose_succ_succ' (4 * (s + 1) + h + 3) s]
    push_cast
    ring

private theorem sum_weight (s h : ℕ) :
    (∑ j ∈ Finset.range h, weight s (j + 4)) = weight (s + 1) h := by
  induction h with
  | zero => simp [weight_zero]
  | succ h ih => rw [Finset.sum_range_succ, ih, weight_step]

private abbrev Words (n : ℕ) := {w : List ℕ // Uniform n w}

private noncomputable def stepEquiv (n : ℕ) : (Σ w : Words n, ↥(gaps w.val)) ≃ Words (n + 1) :=
  Equiv.ofBijective
    (fun s => ⟨grow n s.1.val s.2.val, grow_valid s.1.prop (mem_gaps.mp s.2.prop).2⟩) (by
      constructor
      · rintro ⟨⟨w, hw⟩, k⟩ ⟨⟨u, hu⟩, j⟩ h
        have he : grow n w k.val = grow n u j.val := congrArg Subtype.val h
        have hwu : w = u := by
          simpa only [grow_filter hw, grow_filter hu] using
            congrArg (List.filter (fun x => decide (x < n))) he
        subst u
        have hkj : k = j := by
          apply Subtype.ext
          simpa only [grow_index hw (mem_gaps.mp k.prop).1, grow_index hw (mem_gaps.mp j.prop).1]
            using congrArg (List.idxOf n) he
        subst j
        rfl
      · intro v
        obtain ⟨w, k, hw, hk, hgood, he⟩ := grow_surjective v.prop
        exact ⟨⟨⟨w, hw⟩, ⟨k, mem_gaps.mpr ⟨hk, hgood⟩⟩⟩, Subtype.ext he⟩)

private theorem words_zero (w : Words 0) : w.val = [] := by
  by_contra h
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil w.val h
  exact (Nat.not_lt_zero x) (w.prop.1 x hx)

private def emptyWord : Words 0 := ⟨[], by simp [Uniform, Avoids]⟩

private instance : Unique (Words 0) where
  default := emptyWord
  uniq w := Subtype.ext (words_zero w)

private theorem words_finite (n : ℕ) : Finite (Words n) := by
  induction n with
  | zero => infer_instance
  | succ n ih =>
    let : Finite (Words n) := ih
    exact Finite.of_equiv _ (stepEquiv n)

private noncomputable instance wordsFintype (n : ℕ) : Fintype (Words n) := by
  letI := words_finite n
  exact Fintype.ofFinite _

private noncomputable def mass (n s : ℕ) : ℤ := ∑ w : Words n, weight s (gaps w.val).card

private theorem mass_step (n s : ℕ) : mass (n + 1) s = mass n (s + 1) := by
  unfold mass
  rw [← (stepEquiv n).sum_comp (fun w : Words (n + 1) => weight s (gaps w.val).card), Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro w
  change (∑ k : ↥(gaps w.val), weight s (gaps (grow n w.val k.val)).card) =
    weight (s + 1) (gaps w.val).card
  have h (k : ↥(gaps w.val)) := card_gaps_grow w.prop k.prop
  simp_rw [h]
  rw [Finset.sum_coe_sort (gaps w.val) (fun k => weight s (((gaps w.val).filter (· ≤ k)).card + 3)),
    sum_gap_ranks, sum_weight]

private theorem mass_total (n s : ℕ) : mass n s = weight (s + n) 1 := by
  induction n generalizing s with
  | zero =>
    have h : gaps [] = {0} := by
      ext k
      simp [mem_gaps, GoodGap, OrderedCut]
    simp [mass, words_zero, h]
  | succ n ih => rw [mass_step, ih, show s + 1 + n = s + (n + 1) by omega]

private theorem length_uniform (n : ℕ) (w : List ℕ) (hw : Uniform n w) : w.length = 3 * n := by
  induction n generalizing w with
  | zero => rw [show w = [] from words_zero ⟨w, hw⟩]; rfl
  | succ n ih =>
    obtain ⟨u, k, hu, hk, _, rfl⟩ := grow_surjective hw
    have hl := ih u hu
    simp [grow, Nat.min_eq_left hk]
    omega

private theorem avoid_indices (w : List ℕ) : Avoids w ↔
    ∀ i j k : Fin w.length, i < j → j < k → w[i] ≤ w[j] → w[i] ≤ w[k] := by
  constructor
  · intro h i j k hij hjk hp
    exact h (List.map_getElem_sublist (is := [i, j, k]) (by simp [hij, hjk, hij.trans hjk])) hp
  · intro h x y z hs hxy
    obtain ⟨is, he, hp⟩ := List.sublist_eq_map_getElem hs
    rcases is with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨t, ts⟩⟩⟩⟩ <;> simp at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hij := (List.pairwise_cons.mp hp).1 j List.mem_cons_self
    have hjk := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 k List.mem_cons_self
    exact h i j k hij hjk hxy

private theorem count_ofFn_eq {m : ℕ} (f : Fin m → ℕ) (a : ℕ) :
    (List.ofFn f).count a = ∑ i : Fin m, if f i = a then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
    simp [Nat.add_comm]

open OMA.S_oeis_a002293

private theorem avoid_ofFn_iff {m : ℕ} (f : Fin m → ℕ) :
    Avoids (List.ofFn f) ↔ ∀ i j k : Fin m, i < j → j < k → f i ≤ f j → f i ≤ f k := by
  rw [avoid_indices]
  constructor
  · intro h i j k hij hjk
    simpa using h (Fin.cast List.length_ofFn.symm i) (Fin.cast List.length_ofFn.symm j)
      (Fin.cast List.length_ofFn.symm k) (by simpa) (by simpa)
  · intro h i j k hij hjk
    simpa [Fin.cast] using h (Fin.cast List.length_ofFn i) (Fin.cast List.length_ofFn j)
      (Fin.cast List.length_ofFn k) (by simpa) (by simpa)

private def wordList {n : ℕ} (f : Fin (3 * n) → Fin n) : List ℕ :=
  List.ofFn fun i => (f i).val

private theorem word_count {n : ℕ} (f : Fin (3 * n) → Fin n) (a : Fin n) :
    (wordList f).count a.val = (Finset.univ.filter fun i => f i = a).card := by
  rw [wordList, count_ofFn_eq, Finset.card_filter]
  apply Fintype.sum_congr
  intro i
  simp [Fin.ext_iff]

private theorem word_uniform {n : ℕ} (f : Fin (3 * n) → Fin n) :
    Uniform n (wordList f) ↔ IsUniformAvoidingWord f := by
  have hsmall : ∀ x ∈ wordList f, x < n := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (f i).isLt
  constructor
  · intro h
    refine ⟨fun a => (word_count f a).symm.trans (h.2.1 _ a.isLt), ?_⟩
    have ha := (avoid_ofFn_iff (fun i => (f i).val)).mp h.2.2
    intro i j k hij hjk hbad
    exact (not_le_of_gt hbad.1) (ha i j k hij hjk hbad.2)
  · intro h
    refine ⟨hsmall, ?_, ?_⟩
    · intro a ha
      exact (word_count f ⟨a, ha⟩).trans (h.1 ⟨a, ha⟩)
    · apply (avoid_ofFn_iff _).mpr
      intro i j k hij hjk hle
      exact le_of_not_gt (fun hgt => h.2 i j k hij hjk ⟨hgt, hle⟩)

private noncomputable def wordEquiv (n : ℕ) :
    {f : Fin (3 * n) → Fin n // IsUniformAvoidingWord f} ≃ Words n :=
  Equiv.ofBijective (fun f => ⟨wordList f.val, (word_uniform f.val).mpr f.prop⟩) (by
    constructor
    · intro f g h
      apply Subtype.ext
      funext i
      apply Fin.ext
      have he : wordList f.val = wordList g.val := congrArg Subtype.val h
      have hf : i.val < (wordList f.val).length := by simpa [wordList] using i.isLt
      have hg : i.val < (wordList g.val).length := by simpa [wordList] using i.isLt
      have hh := congrArg (fun l : List ℕ => l[i.val]?) he
      simp only [List.getElem?_eq_getElem hf, List.getElem?_eq_getElem hg, Option.some.injEq] at hh
      simpa [wordList] using hh
    · intro w
      have hl := length_uniform n w.val w.prop
      let f : Fin (3 * n) → Fin n := fun i =>
        ⟨w.val[i.val]'(by rw [hl]; exact i.isLt), w.prop.1 _ (List.getElem_mem _)⟩
      have hl' : wordList f = w.val := by
        apply List.ext_getElem
        · simp [wordList, hl]
        · intro i hi hj
          simp [wordList, f]
      exact ⟨⟨f, (word_uniform f).mp (hl'.symm ▸ w.prop)⟩, Subtype.ext hl'⟩)

theorem OMA.solution : type_of% @OMA.S_oeis_a002293.main := by
  intro n
  rw [Nat.card_congr (wordEquiv n), Nat.card_eq_fintype_card]
  have hm : (Fintype.card (Words n) : ℤ) = weight n 1 := by
    simpa [mass, weight] using mass_total n 0
  rcases n with _ | s
  · simp
  · have hnum : 4 * (s + 1) = 4 * s + 1 + 3 := by omega
    have hratio : (4 * (s + 1)).choose (s + 1) * (s + 1) =
        (4 * (s + 1)).choose s * (3 * (s + 1) + 1) := by
      rw [Nat.choose_succ_right_eq, show 4 * (s + 1) - s = 3 * (s + 1) + 1 by omega]
    have hratioZ : ((4 * (s + 1)).choose (s + 1) : ℤ) * ((s : ℤ) + 1) =
        ((4 * (s + 1)).choose s : ℤ) * (3 * ((s : ℤ) + 1) + 1) := by exact_mod_cast hratio
    have hmZ : (Fintype.card (Words (s + 1)) : ℤ) =
        ((4 * (s + 1)).choose (s + 1) : ℤ) - 3 * ((4 * (s + 1)).choose s : ℤ) := by
      rw [hnum]
      exact hm
    apply Nat.eq_div_of_mul_eq_right (by omega)
    have he : (3 * ((s : ℤ) + 1) + 1) * (Fintype.card (Words (s + 1)) : ℤ) =
        ((4 * (s + 1)).choose (s + 1) : ℤ) := by
      rw [hmZ]
      linarith
    exact_mod_cast he
