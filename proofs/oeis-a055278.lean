import OMAStatements.S_oeis_a055278

open OMA.S_oeis_a055278 PowerSeries

private def poly {R : Type*} [Ring R] (x : R) : R :=
  3 * x ^ 4 - 20 * x ^ 3 + 54 * x ^ 2 - 60 * x + 32

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rem_period (n : ℕ) :
    poly (↑(n + 6) : ℤ) % 144 = poly (n : ℤ) % 144 := by
  have h : ∀ x : ZMod 144, poly (x + 6) = poly x := by decide
  apply (ZMod.intCast_eq_intCast_iff' _ _ 144).mp
  simpa [poly] using h (n : ZMod 144)

private theorem rem_reduce (n : ℕ) :
    poly (n : ℤ) % 144 = poly (↑(n % 6) : ℤ) % 144 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n < 6
      · rw [Nat.mod_eq_of_lt hn]
      · have hstep := rem_period (n - 6)
        rw [show n - 6 + 6 = n by omega] at hstep
        rw [hstep, ih (n - 6) (by omega), show (n - 6) % 6 = n % 6 by omega]

private def combination (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  f (n + 12) - 3 * f (n + 11) + 2 * f (n + 10) + f (n + 9) -
    f (n + 7) - 2 * f (n + 6) + 3 * f (n + 5) - f (n + 4)

private theorem rem_combination (n : ℕ) :
    combination (fun k => poly (k : ℤ) % 144) n = 0 := by
  have h (j : ℕ) :
      poly (↑(n + j) : ℤ) % 144 = poly (↑(n % 6 + j) : ℤ) % 144 := by
    rw [rem_reduce (n + j), rem_reduce (n % 6 + j),
      show (n + j) % 6 = (n % 6 + j) % 6 by omega]
  simp only [combination]
  rw [h 12, h 11, h 10, h 9, h 7, h 6, h 5, h 4]
  have hn : n % 6 < 6 := Nat.mod_lt _ (by decide)
  generalize n % 6 = r at hn ⊢
  interval_cases r <;> decide

private theorem a055278_combination (n : ℕ) : combination A055278 n = 0 := by
  have h (k : ℕ) : 144 * A055278 k + poly (k : ℤ) % 144 = poly (k : ℤ) :=
    Int.mul_ediv_add_emod _ _
  have hp : combination (fun k => poly (k : ℤ)) n = 0 := by
    unfold combination poly
    push_cast
    ring
  have hr := rem_combination n
  apply mul_left_cancel₀ (show (144 : ℤ) ≠ 0 by decide)
  simp only [combination] at *
  linear_combination h (n + 12) - 3 * h (n + 11) + 2 * h (n + 10) + h (n + 9) -
    h (n + 7) - 2 * h (n + 6) + 3 * h (n + 5) - h (n + 4) + hp - hr

theorem OMA.solution : type_of% @OMA.S_oeis_a055278.main := by
  let x : PowerSeries ℚ := X
  have h2 : C (2 : ℚ) = (2 : PowerSeries ℚ) := map_natCast _ 2
  have h3 : C (3 : ℚ) = (3 : PowerSeries ℚ) := map_natCast _ 3
  have hden : (1 - x ^ 2) * (1 - x ^ 3) * (1 - x) ^ 3 =
      1 - C 3 * x ^ 1 + C 2 * x ^ 2 + x ^ 3 - x ^ 5 -
        C 2 * x ^ 6 + C 3 * x ^ 7 - x ^ 8 := by
    rw [h2, h3]
    ring
  change (PowerSeries.mk fun n => (A055278 (n + 4) : ℚ)) *
      ((1 - x ^ 2) * (1 - x ^ 3) * (1 - x) ^ 3) = x ^ 3 + x ^ 2 + 1
  rw [hden]
  apply PowerSeries.ext
  intro n
  dsimp only [x]
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub,
    coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_one, coeff_X_pow]
  by_cases hn : n < 8
  · interval_cases n <;> norm_num [A055278]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 8 := ⟨n - 8, by omega⟩
    simp only [if_pos (show 1 ≤ k + 8 by omega), if_pos (show 2 ≤ k + 8 by omega),
      if_pos (show 3 ≤ k + 8 by omega), if_pos (show 5 ≤ k + 8 by omega),
      if_pos (show 6 ≤ k + 8 by omega), if_pos (show 7 ≤ k + 8 by omega),
      if_pos (show 8 ≤ k + 8 by omega), if_neg (show k + 8 ≠ 0 by omega),
      if_neg (show k + 8 ≠ 2 by omega), if_neg (show k + 8 ≠ 3 by omega), add_zero]
    simp only [show k + 8 - 1 + 4 = k + 11 by omega,
      show k + 8 - 2 + 4 = k + 10 by omega, show k + 8 - 3 + 4 = k + 9 by omega,
      show k + 8 - 5 + 4 = k + 7 by omega, show k + 8 - 6 + 4 = k + 6 by omega,
      show k + 8 - 7 + 4 = k + 5 by omega, show k + 8 - 8 + 4 = k + 4 by omega]
    have h := a055278_combination k
    unfold combination at h
    have hq := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at hq
    linarith
