import OMAStatements.S_oeis_a264100

open Finset OMA.S_oeis_a264100

private theorem endingWeight_difference (n : ℕ) :
    endingWeight (n + 1) = endingWeight n + ∑ d ∈ (n + 1).divisors, (d + 1) := by
  have hold :
      (∑ d ∈ Icc 1 (n + 1), (d + 1) * (n / d)) =
        ∑ d ∈ Icc 1 n, (d + 1) * (n / d) := by
    symm
    apply Finset.sum_subset
    · intro d hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans (by omega)⟩
    · intro d hd hd'
      have hd1 := mem_Icc.mp hd
      have he : d = n + 1 := by
        have hnle : ¬ d ≤ n := fun h => hd' (mem_Icc.mpr ⟨hd1.1, h⟩)
        omega
      subst d
      rw [Nat.div_eq_of_lt (Nat.lt_succ_self n), mul_zero]
  have hdivisors :
      (Icc 1 (n + 1)).filter (fun d => d ∣ n + 1) = (n + 1).divisors := by
    ext d
    constructor
    · intro hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, by omega⟩
    · intro hd
      exact mem_filter.mpr
        ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩,
          Nat.dvd_of_mem_divisors hd⟩
  have hadvance :
      (∑ d ∈ Icc 1 (n + 1), (d + 1) * ((n + 1) / d)) =
        (∑ d ∈ Icc 1 (n + 1), (d + 1) * (n / d)) +
          ∑ d ∈ Icc 1 (n + 1), if d ∣ n + 1 then d + 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Nat.succ_div, mul_add]
    by_cases h : d ∣ n + 1 <;> simp [h]
  unfold endingWeight
  rw [hadvance, hold, ← Finset.sum_filter, hdivisors, Nat.add_assoc]

private theorem totalLength_difference (n : ℕ) :
    totalLength (n + 1) - totalLength n = endingWeight n := by
  unfold totalLength
  rw [Finset.sum_range_succ]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a264100.main := by
  intro n
  rw [totalLength_difference (n + 1), totalLength_difference n, endingWeight_difference]
  simp [Finset.sum_add_distrib]
