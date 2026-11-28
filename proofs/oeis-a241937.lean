import OMAStatements.S_oeis_a241937

namespace OMA.A241937Proof

open OMA.S_oeis_a241937 Finset PowerSeries

private abbrev Tuples (d s : ℕ) := {x : Fin d → ℕ // (∑ i, x i) ≤ s}

private lemma entry_le {d : ℕ} (x : Fin d → ℕ) (i : Fin d) : x i ≤ ∑ j, x j :=
  single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)

private instance (d s : ℕ) : Finite (Tuples d s) :=
  Finite.of_injective
    (fun x : Tuples d s => fun i : Fin d => (⟨x.1 i, by
      have hh := (entry_le x.1 i).trans x.2
      omega⟩ : Fin (s + 1)))
    (by intro x y h; apply Subtype.ext; funext i; exact congrArg Fin.val (congrFun h i))

private def splitFirst (d s : ℕ) :
    Tuples (d + 1) s ≃ (Σ i : Fin (s + 1), Tuples d (s - i.val)) where
  toFun x :=
    ⟨⟨x.1 0, Nat.lt_succ_of_le ((entry_le x.1 0).trans x.2)⟩,
      ⟨fun i => x.1 i.succ, by
        have h := x.2
        rw [Fin.sum_univ_succ] at h
        change (∑ i : Fin d, x.1 i.succ) ≤ s - x.1 0
        omega⟩⟩
  invFun p :=
    ⟨Fin.cons p.1.val p.2.val, by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hp := p.2.2
      have hi := p.1.isLt
      omega⟩
  left_inv x := by
    apply Subtype.ext
    exact Fin.cons_self_tail _
  right_inv p := by
    rcases p with ⟨i, x⟩
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      funext j
      change (@Fin.cons d (fun _ => ℕ) i.val x.val) j.succ = x.val j
      exact Fin.cons_succ _ _ _

private lemma tuple_card (d s : ℕ) : Nat.card (Tuples d s) = (s + d).choose d := by
  induction d generalizing s with
  | zero =>
    let : Unique (Tuples 0 s) := {
      default := ⟨fun i => i.elim0, by simp⟩
      uniq := fun x => Subtype.ext (funext fun i => i.elim0) }
    simp
  | succ d ih =>
    rw [Nat.card_congr (splitFirst d s), Nat.card_sigma]
    simp_rw [ih]
    rw [Fin.sum_univ_eq_sum_range (fun i => (s - i + d).choose d)]
    have hr := Finset.sum_range_reflect (fun i : ℕ => (i + d).choose d) (s + 1)
    simpa [Nat.add_assoc, Nat.sum_range_add_choose] using hr

private abbrev Bounded (n : ℕ) :=
  {x : Fin 5 → ℕ // (∑ i, x i) ≤ 2 * n ∧ ∀ i, x i ≤ n}

private lemma sum_update_balance {d : ℕ} (x : Fin d → ℕ) (i : Fin d) (t : ℕ) :
    (∑ j, Function.update x i t j) + x i = (∑ j, x j) + t := by
  rw [sum_update_of_mem (mem_univ i)]
  have h := sum_erase_add univ x (mem_univ i)
  simp only [erase_eq] at h
  omega

private lemma unique_excess {n : ℕ} (x : Tuples 5 (2 * n)) {i j : Fin 5}
    (hi : n < x.1 i) (hj : n < x.1 j) : i = j := by
  by_contra h
  have hh : x.1 i + x.1 j ≤ ∑ k, x.1 k := by
    rw [← sum_pair h]
    apply sum_le_sum_of_subset_of_nonneg
    · exact subset_univ _
    · intros; exact Nat.zero_le _
  have hn := x.2
  omega

private def addExcess (n : ℕ) (i : Fin 5) (x : Tuples 5 (n - 1)) : Fin 5 → ℕ :=
  Function.update x.1 i (x.1 i + n + 1)

private lemma addExcess_sum {n : ℕ} (i : Fin 5) (x : Tuples 5 (n - 1)) :
    (∑ j, addExcess n i x j) = (∑ j, x.1 j) + n + 1 := by
  have h := sum_update_balance x.1 i (x.1 i + n + 1)
  unfold addExcess
  omega

private noncomputable def splitExcess (n : ℕ) (hn : 0 < n) :
    Bounded n ⊕ (Fin 5 × Tuples 5 (n - 1)) ≃ Tuples 5 (2 * n) := by
  let add : Bounded n ⊕ (Fin 5 × Tuples 5 (n - 1)) → Tuples 5 (2 * n)
    | .inl x => ⟨x.1, x.2.1⟩
    | .inr (i, x) => ⟨addExcess n i x, by
        rw [addExcess_sum]
        have h := x.2
        omega⟩
  apply Equiv.ofBijective add
  constructor
  · rintro (x | ⟨i, x⟩) (y | ⟨j, y⟩) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : Tuples 5 (2 * n) => z.val) h))
    · have hh := congrFun (congrArg Subtype.val h) j
      change x.1 j = addExcess n j y j at hh
      have hb := x.2.2 j
      simp [addExcess] at hh
      omega
    · have hh := congrFun (congrArg Subtype.val h) i
      change addExcess n i x i = y.1 i at hh
      have hb := y.2.2 i
      simp [addExcess] at hh
      omega
    · have he : addExcess n i x = addExcess n j y := congrArg Subtype.val h
      have hi : n < (add (.inr (i, x))).1 i := by change n < addExcess n i x i; simp [addExcess]
      have hj : n < (add (.inr (i, x))).1 j := by
        change n < addExcess n i x j
        rw [he]
        simp [addExcess]
      have hij := unique_excess (add (.inr (i, x))) hi hj
      subst j
      refine congrArg Sum.inr (Prod.ext rfl (Subtype.ext ?_))
      funext t
      have ht := congrFun he t
      by_cases ht' : t = i
      · subst t
        simp [addExcess] at ht
        omega
      · simpa [addExcess, Function.update_of_ne ht'] using ht
  · intro x
    by_cases h : ∀ i, x.1 i ≤ n
    · exact ⟨.inl ⟨x.1, x.2, h⟩, rfl⟩
    · have existsExcess : ∃ i, n < x.val i := by simpa only [not_forall, not_le] using h
      obtain ⟨i, hi⟩ := existsExcess
      let y : Tuples 5 (n - 1) := ⟨Function.update x.1 i (x.1 i - (n + 1)), by
        have hs := sum_update_balance x.1 i (x.1 i - (n + 1))
        have hb := x.2
        omega⟩
      refine ⟨.inr (i, y), Subtype.ext ?_⟩
      change addExcess n i y = x.1
      funext j
      by_cases hj : j = i
      · subst j
        simp [addExcess, y]
        omega
      · simp [addExcess, y, Function.update_of_ne hj]

private lemma good_iff {n : ℕ} (x : Fin 5 → Fin (n + 1)) :
    good x = true ↔ (∑ i : Fin 5, (x i).val) ≤ 2 * n := by
  unfold good
  simp only [decide_eq_true_eq]
  have hs : (∑ k ∈ range 5, get x k) = ∑ i : Fin 5, (x i).val := by
    rw [← Fin.sum_univ_eq_sum_range (get x)]
    apply sum_congr rfl
    intro i _
    exact dif_pos i.isLt
  constructor
  · intro h
    simpa only [zero_add, hs] using h 0 (by decide)
  · intro h i hi
    have hz : i = 0 := by omega
    subst i
    simpa only [zero_add, hs] using h


private lemma bounded_count (n : ℕ) : Nat.card (Bounded n) = (a n).toNat := by
  classical
  let e : Bounded n ≃ {x : Fin 5 → Fin (n + 1) // good x = true} := {
    toFun := fun x =>
      ⟨fun i => ⟨x.1 i, Nat.lt_succ_of_le (x.2.2 i)⟩, (good_iff _).2 x.2.1⟩
    invFun := fun x =>
      ⟨fun i => (x.1 i).val, (good_iff _).1 x.2, fun i => Nat.le_of_lt_succ (x.1 i).isLt⟩
    left_inv := fun _ => rfl
    right_inv := fun x => Subtype.ext (funext fun i => Fin.ext rfl) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [a]

private lemma count_formula (n : ℕ) (hn : 0 < n) :
    a n + 5 * ((n + 4).choose 5 : ℤ) = ((2 * n + 5).choose 5 : ℕ) := by
  let : Finite (Bounded n) := Finite.of_injective
    (fun x : Bounded n => (⟨x.1, x.2.1⟩ : Tuples 5 (2 * n)))
      (by intro x y h; exact Subtype.ext (congrArg (fun z : Tuples 5 (2 * n) => z.val) h))
  have h := Nat.card_congr (splitExcess n hn)
  rw [Nat.card_sum, Nat.card_prod, Nat.card_fin, bounded_count, tuple_card, tuple_card] at h
  rw [show n - 1 + 5 = n + 4 by omega] at h
  have hc : ((a n).toNat : ℤ) + 5 * ((n + 4).choose 5 : ℤ) =
      ((2 * n + 5).choose 5 : ℤ) := by exact_mod_cast h
  rw [Int.toNat_of_nonneg (by simp [a])] at hc
  exact hc

private lemma choose_five (m : ℕ) :
    ((m + 5).choose 5 : ℚ) =
      ((m : ℚ) + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1) / 120 := by
  have hf : (m + 5).factorial = (m + 5) * ((m + 4) * ((m + 3) * ((m + 2) * ((m + 1) * m.factorial)))) := by
    rfl
  rw [Nat.cast_choose ℚ (by omega : 5 ≤ m + 5), show m + 5 - 5 = m by omega, hf]
  push_cast
  norm_num
  have hne : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp

private def polynomial (x : ℚ) : ℚ :=
  ((2*x+5)*(2*x+4)*(2*x+3)*(2*x+2)*(2*x+1) - 5*(x+4)*(x+3)*(x+2)*(x+1)*x)/120

private lemma polynomial_count (n : ℕ) (hn : 0 < n) : (a n : ℚ) = polynomial n := by
  have h : (a n : ℚ) + 5 * ((n + 4).choose 5 : ℚ) = ((2 * n + 5).choose 5 : ℚ) := by
    exact_mod_cast count_formula n hn
  rw [show n + 4 = (n - 1) + 5 by omega, choose_five, choose_five,
    Nat.cast_sub (show 1 ≤ n by omega)] at h
  push_cast at h
  unfold polynomial
  linarith only [h]

private lemma recurrence (n : ℕ) (hn : 7 ≤ n) :
    (a n : ℚ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) -
      15 * a (n - 4) + 6 * a (n - 5) - a (n - 6) := by
  rw [polynomial_count n (by omega), polynomial_count (n - 1) (by omega),
    polynomial_count (n - 2) (by omega), polynomial_count (n - 3) (by omega),
    polynomial_count (n - 4) (by omega), polynomial_count (n - 5) (by omega),
    polynomial_count (n - 6) (by omega)]
  simp only [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega),
    Nat.cast_sub (show 5 ≤ n by omega), Nat.cast_sub (show 6 ≤ n by omega), polynomial]
  ring

private lemma genfun :
    (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 6 : PowerSeries ℚ)) =
      X * (16 + 21 * X ^ 2 - 15 * X ^ 3 + 6 * X ^ 4 - X ^ 5) := by
  let F : ℚ⟦X⟧ := PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ))
  change F * _ = _
  have hmul : F * ((1-X)^6) = F - C 6 * (X^1 * F) + C 15 * (X^2 * F) -
      C 20 * (X^3 * F) + C 15 * (X^4 * F) - C 6 * (X^5 * F) + X^6 * F := by
    simp only [map_ofNat]
    ring
  have hnum : (X * (16 + 21 * X ^ 2 - 15 * X ^ 3 + 6 * X ^ 4 - X ^ 5) : ℚ⟦X⟧) =
      C 16 * X^1 + C 21 * X^3 - C 15 * X^4 + C 6 * X^5 - X^6 := by
    simp only [map_ofNat]
    ring
  rw [hmul, hnum]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, F, coeff_mk]
  by_cases hn : 7 ≤ n
  · simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega),
      if_pos (show 6 ≤ n by omega), if_neg (show ¬ n < 1 by omega),
      if_neg (show ¬ n - 1 < 1 by omega), if_neg (show ¬ n - 2 < 1 by omega),
      if_neg (show ¬ n - 3 < 1 by omega), if_neg (show ¬ n - 4 < 1 by omega),
      if_neg (show ¬ n - 5 < 1 by omega), if_neg (show ¬ n - 6 < 1 by omega),
      if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega),
      if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 6 by omega), mul_zero, sub_zero, add_zero]
    linarith [recurrence n hn]
  · have v1 := polynomial_count 1 (by decide)
    have v2 := polynomial_count 2 (by decide)
    have v3 := polynomial_count 3 (by decide)
    have v4 := polynomial_count 4 (by decide)
    have v5 := polynomial_count 5 (by decide)
    have v6 := polynomial_count 6 (by decide)
    interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, polynomial]

theorem result : type_of% @OMA.S_oeis_a241937.main := ⟨genfun, recurrence⟩

end OMA.A241937Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a241937.main := OMA.A241937Proof.result
