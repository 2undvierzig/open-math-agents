import OMAStatements.S_oeis_a137560

namespace CatalanStabilization

open Polynomial Finset OMA.S_oeis_a137560

private theorem constant_zero (n : ℕ) : (P n).coeff 0 = 0 := by
  induction n with
  | zero => simp [P]
  | succ n ih => simp [P, pow_two, coeff_mul, ih]

private theorem stable (k n : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    (P n).coeff k = (catalan (k - 1) : ℤ) := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [P.eq_2, coeff_add, pow_two, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      by_cases h : k = 1
      · subst k
        simp [sum_range_succ, constant_zero]
      · obtain ⟨m, hm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        subst k
        rw [show m + 2 - 1 = m + 1 by omega, catalan_succ', Nat.cast_sum,
          Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        rw [sum_range_succ']
        simp only [constant_zero, zero_mul, add_zero, coeff_X, if_neg (show 1 ≠ m + 2 by omega)]
        rw [sum_range_succ]
        simp only [show m + 2 - (m + 1 + 1) = 0 by omega, constant_zero, mul_zero, add_zero]
        apply sum_congr rfl
        intro i hi
        have hil : i < m + 1 := mem_range.mp hi
        rw [ih (i + 1) (by omega), ih (m + 2 - (i + 1)) (by omega)]
        · simp only [show i + 1 - 1 = i by omega, show m + 2 - (i + 1) - 1 = m - i by omega,
            Nat.cast_mul]
        all_goals omega

end CatalanStabilization

theorem OMA.solution : type_of% @OMA.S_oeis_a137560.main := by
  intro k hk
  exact ⟨k, fun n hn => CatalanStabilization.stable k n hk hn⟩
