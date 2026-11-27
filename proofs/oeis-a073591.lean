import OMAStatements.S_oeis_a073591

namespace FactorialQuotientSum

open OMA.S_oeis_a073591

private theorem factorial_sum_succ (n : ℕ) :
    A000522 (n + 1) = (n + 1) * A000522 n + 1 := by
  unfold A000522
  rw [Finset.sum_range_succ, Nat.div_self (Nat.factorial_pos _), Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hd := Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [Nat.factorial_succ, Nat.mul_div_assoc _ hd]

private theorem sequence_succ (n : ℕ) :
    a (n + 1) - ((n : ℤ) + 1) * a n = 1 - (n : ℤ) := by
  unfold a
  rw [factorial_sum_succ]
  push_cast
  ring

private theorem recurrence : type_of% @OMA.S_oeis_a073591.main := by
  intro n hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [show n = k + 3 by omega]
  rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
    show k + 3 - 3 = k by omega]
  have h₁ := sequence_succ (k + 2)
  have h₂ := sequence_succ (k + 1)
  have h₃ := sequence_succ k
  push_cast at h₁ h₂ h₃ ⊢
  linear_combination h₁ - 2 * h₂ + h₃

end FactorialQuotientSum

theorem OMA.solution : type_of% @OMA.S_oeis_a073591.main := FactorialQuotientSum.recurrence
