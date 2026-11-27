import OMAStatements.S_oeis_a025165

namespace ScaledHermite

open OMA.S_oeis_a025165

private theorem step (n : ℕ) :
    a (n + 2) = (if n % 2 = 0 then (1 : ℚ) else 2) * a (n + 1) - ((n : ℚ) + 1) * a n := by
  unfold a
  rw [hermiteOne.eq_3, show (n + 2) / 2 = n / 2 + 1 by omega, pow_succ]
  push_cast
  by_cases h : n % 2 = 0
  · rw [if_pos h, show (n + 1) / 2 = n / 2 by omega]
    field_simp
  · rw [if_neg h, show (n + 1) / 2 = n / 2 + 1 by omega, pow_succ]
    field_simp

private theorem recurrence : type_of% @OMA.S_oeis_a025165.main := by
  intro n hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [show n = k + 5 by omega, show k + 5 - 1 = k + 4 by omega,
    show k + 5 - 2 = k + 3 by omega, show k + 5 - 3 = k + 2 by omega,
    show k + 5 - 4 = k + 1 by omega, show k + 5 - 5 = k by omega]
  rw [step (k + 3), step (k + 2), step (k + 1), step k]
  by_cases h : k % 2 = 0
  · simp only [if_pos h, if_neg (show (k + 1) % 2 ≠ 0 by omega),
      if_pos (show (k + 2) % 2 = 0 by omega), if_neg (show (k + 3) % 2 ≠ 0 by omega),
      Nat.cast_add, Nat.cast_ofNat]
    ring
  · simp only [if_neg h, if_pos (show (k + 1) % 2 = 0 by omega),
      if_neg (show (k + 2) % 2 ≠ 0 by omega), if_pos (show (k + 3) % 2 = 0 by omega),
      Nat.cast_add, Nat.cast_ofNat]
    ring

end ScaledHermite

theorem OMA.solution : type_of% @OMA.S_oeis_a025165.main := ScaledHermite.recurrence
