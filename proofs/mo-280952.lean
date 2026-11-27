import OMAStatements.S_mo_280952

open OMA.S_mo_280952 Finset

private def permitted {N M : Type*} [DecidableEq N] (b : N → M) (R S : Finset N) : Prop :=
  ∀ i ∈ R, ∀ j ∈ R, b i = b j → (i ∈ S ↔ j ∈ S)

private def pay {N : Type*} (x : N → ℝ) (S : Finset N) : ℝ := ∑ i ∈ S, x i

private theorem pay_modular {N : Type*} [DecidableEq N] (x : N → ℝ) (S T : Finset N) :
    pay x (S ∪ T) + pay x (S ∩ T) = pay x S + pay x T := by
  exact Finset.sum_union_inter

private theorem permitted_union {N M : Type*} [DecidableEq N] {b : N → M} {R S T : Finset N}
    (hS : permitted b R S) (hT : permitted b R T) : permitted b R (S ∪ T) := by
  intro i hi j hj he
  simp only [mem_union, hS i hi j hj he, hT i hi j hj he]

private theorem permitted_inter {N M : Type*} [DecidableEq N] {b : N → M} {R S T : Finset N}
    (hS : permitted b R S) (hT : permitted b R T) : permitted b R (S ∩ T) := by
  intro i hi j hj he
  simp only [mem_inter, hS i hi j hj he, hT i hi j hj he]

private theorem permitted_insert {N M : Type*} [DecidableEq N] {b : N → M} {R S : Finset N}
    {i : N} (hS : permitted b R S)
    (hi : ∀ j ∈ R, b i = b j → (i ∈ S ↔ j ∈ S)) : permitted b (insert i R) S := by
  intro u hu w hw he
  rcases mem_insert.mp hu with hu' | hu'
  · subst u
    rcases mem_insert.mp hw with hw' | hw'
    · subst w
      rfl
    · exact hi _ hw' he
  · rcases mem_insert.mp hw with hw' | hw'
    · subst w
      exact (hi _ hu' he.symm).symm
    · exact hS _ hu' _ hw' he

private def shift {N : Type*} [DecidableEq N] (x : N → ℝ) (i j : N) (t : ℝ) : N → ℝ :=
  fun k => x k + ((if k = i then t else 0) - (if k = j then t else 0))

private theorem pay_shift {N : Type*} [DecidableEq N] (x : N → ℝ) (i j : N) (t : ℝ) (S : Finset N) :
    pay (shift x i j t) S = pay x S + ((if i ∈ S then t else 0) - (if j ∈ S then t else 0)) := by
  simp [pay, shift, sum_add_distrib, sum_sub_distrib]

private theorem totals_shift {N M : Type*} [Fintype N] [DecidableEq N] [DecidableEq M]
    (b : N → M) (x : N → ℝ) (i j : N) (t : ℝ) (h : b i = b j) :
    unionTotals b (shift x i j t) = unionTotals b x := by
  funext k
  change pay (shift x i j t) (univ.filter fun a => b a = k) = pay x (univ.filter fun a => b a = k)
  rw [pay_shift]
  simp [h]

private theorem finite_bounds (L U : Finset ℝ)
    (hb : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) : ∃ t : ℝ, (∀ l ∈ L, l ≤ t) ∧ (∀ u ∈ U, t ≤ u) := by
  by_cases hn : L.Nonempty
  · exact ⟨L.max' hn, fun l hl => le_max' L l hl, hb _ (max'_mem L hn)⟩
  · have he : L = ∅ := not_nonempty_iff_eq_empty.mp hn
    subst L
    by_cases hu : U.Nonempty
    · exact ⟨U.min' hu, by simp, fun u hm => min'_le U u hm⟩
    · have he : U = ∅ := not_nonempty_iff_eq_empty.mp hu
      subst U
      exact ⟨0, by simp, by simp⟩

private theorem lift {N M : Type*} [Fintype N] [DecidableEq N] [DecidableEq M]
    (v : Finset N → ℝ) (hv : IsConvexGame v) (b : N → M) (R : Finset N) :
    ∀ x : N → ℝ, (∀ S, permitted b R S → v S ≤ pay x S) →
      ∃ z : N → ℝ, unionTotals b z = unionTotals b x ∧ ∀ S, v S ≤ pay z S := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    intro x hx
    exact ⟨x, rfl, fun S => hx S (by simp [permitted])⟩
  | @insert i R hi ih =>
    intro x hx
    by_cases hj : ∃ j ∈ R, b i = b j
    · obtain ⟨j, hj, hij⟩ := hj
      let L := (univ.filter fun S : Finset N => permitted b R S ∧ i ∈ S ∧ j ∉ S).image
        (fun S => v S - pay x S)
      let U := (univ.filter fun S : Finset N => permitted b R S ∧ i ∉ S ∧ j ∈ S).image
        (fun S => pay x S - v S)
      have hb : ∀ l ∈ L, ∀ u ∈ U, l ≤ u := by
        intro l hl u hu
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hl
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hu
        obtain ⟨hpS, hiS, hjS⟩ := (mem_filter.mp hS).2
        obtain ⟨hpT, hiT, hjT⟩ := (mem_filter.mp hT).2
        have hUnionR := permitted_union hpS hpT
        have hInterR := permitted_inter hpS hpT
        have hUnion := hx (S ∪ T) (permitted_insert hUnionR fun k hk he => by
          rw [← hUnionR j hj k hk (hij.symm.trans he)]
          simp [hiS, hjT])
        have hInter := hx (S ∩ T) (permitted_insert hInterR fun k hk he => by
          rw [← hInterR j hj k hk (hij.symm.trans he)]
          simp [hiT, hjS])
        linarith [hv S T, pay_modular x S T]
      obtain ⟨t, hL, hU⟩ := finite_bounds L U hb
      have hnew (S : Finset N) (hS : permitted b R S) : v S ≤ pay (shift x i j t) S := by
        rw [pay_shift]
        have hsame (h : i ∈ S ↔ j ∈ S) : v S ≤ pay x S := hx S
          (permitted_insert hS fun k hk he => h.trans (hS j hj k hk (hij.symm.trans he)))
        by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
        · simpa [hiS, hjS] using hsame (by simp [hiS, hjS])
        · have hl := hL _ (mem_image.mpr ⟨S, mem_filter.mpr ⟨mem_univ _, hS, hiS, hjS⟩, rfl⟩)
          simp only [hiS, hjS, if_true, if_false, sub_zero]
          linarith
        · have hu := hU _ (mem_image.mpr ⟨S, mem_filter.mpr ⟨mem_univ _, hS, hiS, hjS⟩, rfl⟩)
          simp only [hiS, hjS, if_true, if_false, zero_sub]
          linarith
        · simpa [hiS, hjS] using hsame (by simp [hiS, hjS])
      obtain ⟨z, ht, hz⟩ := ih _ hnew
      exact ⟨z, ht.trans (totals_shift b x i j t hij), hz⟩
    · exact ih x fun S hS => hx S (permitted_insert hS fun j hj' he => (hj ⟨j, hj', he⟩).elim)

private theorem pay_fibers {N M : Type*} [Fintype N] [DecidableEq M]
    (b : N → M) (x : N → ℝ) (T : Finset M) :
    pay x (univ.filter fun i => b i ∈ T) = pay (unionTotals b x) T := by
  exact (Finset.sum_fiberwise_eq_sum_filter univ T b x).symm

private theorem grand_pay {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    (b : N → M) (x : N → ℝ) : pay (unionTotals b x) univ = pay x univ := by
  simpa using (pay_fibers b x univ).symm

theorem OMA.solution : type_of% @OMA.S_mo_280952.main := by
  intro N M _ _ _ _ v _ hv b hb
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨s, hs⟩ : ∃ s : M → N, ∀ k, b (s k) = k := ⟨Function.surjInv hb, Function.rightInverse_surjInv hb⟩
    let x : N → ℝ := fun i => if s (b i) = i then y (b i) else 0
    have hx : unionTotals b x = y := by
      funext k
      unfold unionTotals
      rw [sum_eq_single_of_mem (s k) (by simp [hs k])]
      · simp [x, hs k]
      · intro j hj hne
        have he := (mem_filter.mp hj).2
        have hn : s k ≠ j := Ne.symm hne
        simp [x, he, hn]
    have init (S : Finset N) (hS : permitted b univ S) : v S ≤ pay x S := by
      let T := S.image b
      have he : (univ.filter fun i => b i ∈ T) = S := by
        ext i
        simp only [mem_filter, mem_univ, true_and, T, mem_image]
        exact ⟨fun ⟨j, hj, he⟩ => (hS i (mem_univ i) j (mem_univ j) he.symm).mpr hj,
          fun hi => ⟨i, hi, rfl⟩⟩
      have hh := hy.2 T
      change v (univ.filter fun i => b i ∈ T) ≤ pay y T at hh
      rw [← he, pay_fibers, hx]
      simpa only [he] using hh
    obtain ⟨z, hz, hfeas⟩ := lift v hv b univ x init
    refine ⟨z, ⟨?_, hfeas⟩, hz.trans hx⟩
    change pay z univ = v univ
    rw [← grand_pay b z, hz, hx]
    simpa [quotientGame, pay] using hy.1
  · rintro ⟨x, hx, rfl⟩
    constructor
    · change pay (unionTotals b x) univ = v (univ.filter fun i => b i ∈ (univ : Finset M))
      rw [grand_pay]
      simpa [pay] using hx.1
    · intro T
      change v (univ.filter fun i => b i ∈ T) ≤ pay (unionTotals b x) T
      rw [← pay_fibers b x T]
      exact hx.2 _
