import OMAStatements.S_oeis_a192940

open OMA.S_oeis_a192940 Polynomial

private noncomputable def modulus : ℤ[X] := X ^ 2 - X - 1

private theorem subtrahend_degree : degree ((X : ℤ[X]) + 1) < 2 := by
  rw [← map_one (C : ℤ →+* ℤ[X]), degree_X_add_C]
  decide

private theorem modulus_monic : modulus.Monic := by
  rw [modulus, sub_sub]
  exact monic_X_pow_sub subtrahend_degree

private theorem modulus_degree : modulus.degree = 2 := by
  have h : degree ((X : ℤ[X]) + 1) < degree ((X : ℤ[X]) ^ 2) := by
    rw [degree_X_pow]
    exact subtrahend_degree
  rw [modulus, sub_sub, degree_sub_eq_left_of_degree_lt h, degree_X_pow]
  rfl

private noncomputable def linear (a b : ℤ) : ℤ[X] := C b * X + C a

private theorem linear_mod (a b : ℤ) : linear a b %ₘ modulus = linear a b := by
  apply (modByMonic_eq_self_iff modulus_monic).mpr
  rw [modulus_degree]
  exact degree_linear_lt

private theorem mul_shift_linear_mod (r a b : ℤ) :
    ((X + C r) * linear a b) %ₘ modulus = linear (r * a + b) (a + (r + 1) * b) := by
  rw [← linear_mod (r * a + b) (a + (r + 1) * b)]
  apply modByMonic_eq_of_dvd_sub modulus_monic
  refine ⟨C b, ?_⟩
  simp only [linear, modulus, map_add, map_mul, map_one]
  ring

private def state : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let r := 2 * ((n : ℤ) + 1)
    (r * (state n).1 + (state n).2, (state n).1 + (r + 1) * (state n).2)

private theorem p_step (n : ℕ) :
    p (n + 1) = (X + C (2 * ((n : ℤ) + 1))) * p n := by
  unfold p
  rw [Finset.prod_Icc_succ_top (Nat.succ_pos n)]
  push_cast
  rw [mul_comm]

private theorem p_mod (n : ℕ) :
    p n %ₘ modulus = linear (state n).1 (state n).2 := by
  induction n with
  | zero =>
      simpa [p, state, linear] using linear_mod 1 0
  | succ n ih =>
      let r : ℤ := 2 * ((n : ℤ) + 1)
      have hr : (X + C r) %ₘ modulus = X + C r := by
        simpa [linear] using linear_mod r 1
      rw [p_step, mul_modByMonic, ih, show (X + C (2 * ((n : ℤ) + 1))) %ₘ modulus =
        X + C (2 * ((n : ℤ) + 1)) from hr, mul_shift_linear_mod]
      rfl

private theorem a_eq_state (n : ℕ) : a n = (state n).2 := by
  change (p n %ₘ modulus).coeff 1 = _
  rw [p_mod, linear, coeff_add, coeff_C_mul_X, coeff_C]
  simp

theorem OMA.solution : type_of% @OMA.S_oeis_a192940.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
    a_eq_state, state, Nat.cast_add, Nat.cast_one]
  ring
