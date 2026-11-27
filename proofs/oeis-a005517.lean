import OMAStatements.S_oeis_a005517

open OMA.S_oeis_a005517 PowerSeries

private theorem a005517_step (n : ℕ) (hn : 3 ≤ n) :
    A005517 (n + 3) = 5 * A005517 n := by
  have hmod : (n + 3) % 3 = n % 3 := by omega
  have h3 : n / 3 = (n - 3) / 3 + 1 := by omega
  have h1 : (n + 2) / 3 = (n - 1) / 3 + 1 := by omega
  have h5 : n % 3 = 2 → (n - 2) / 3 = (n - 5) / 3 + 1 := by omega
  have hsmall : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n + 3 ≠ 0 ∧ n + 3 ≠ 1 ∧ n + 3 ≠ 2 := by omega
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hr | hr | hr
  · simp [A005517, hsmall, hmod, hr, h3, pow_succ]
    ring
  · simp [A005517, hsmall, hmod, hr]
    rw [h1, pow_succ]
    ring
  · simp [A005517, hsmall, hmod, hr, h5 hr, pow_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a005517.main := by
  apply PowerSeries.ext
  intro n
  have h2 : (2 : PowerSeries ℚ) = C 2 := (map_natCast (C : ℚ →+* PowerSeries ℚ) 2).symm
  have h3 : (3 : PowerSeries ℚ) = C 3 := (map_natCast (C : ℚ →+* PowerSeries ℚ) 3).symm
  have h5 : (5 : PowerSeries ℚ) = C 5 := (map_natCast (C : ℚ →+* PowerSeries ℚ) 5).symm
  simp only [h2, h3, h5, mul_sub, mul_one, ← mul_assoc, map_add, map_sub,
    coeff_mul_X_pow', coeff_mul_C, coeff_C_mul, coeff_mk, coeff_one, coeff_X_pow, coeff_X]
  by_cases h : n < 5
  · interval_cases n <;> norm_num [A005517]
  · have hn : 3 ≤ n - 3 + 1 := by omega
    have he : n - 3 + 1 + 3 = n + 1 := by omega
    have hrec := a005517_step (n - 3 + 1) hn
    rw [he] at hrec
    simp only [if_pos (show 3 ≤ n by omega), if_neg (show n ≠ 0 by omega),
      if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 4 by omega), mul_zero, add_zero, sub_zero]
    rw [hrec, Nat.cast_mul]
    simp [coeff_C, show 2 ≤ n by omega, show n - 2 ≠ 0 by omega]
    ring
