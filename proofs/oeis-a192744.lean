import OMAStatements.S_oeis_a192744

open OMA.S_oeis_a192744 Polynomial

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

private theorem mul_X_linear_mod (a b : ℤ) :
    (X * linear a b) %ₘ modulus = linear b (a + b) := by
  rw [← linear_mod b (a + b)]
  apply modByMonic_eq_of_dvd_sub modulus_monic
  refine ⟨C b, ?_⟩
  simp only [linear, modulus, map_add]
  ring

private def state : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => ((state n).2 + ((n + 1).factorial : ℤ), (state n).1 + (state n).2)

private theorem p_mod (n : ℕ) :
    p n %ₘ modulus = linear (state n).1 (state n).2 := by
  induction n with
  | zero =>
      simpa [p, state, linear] using linear_mod 1 0
  | succ n ih =>
      have hX : (X : ℤ[X]) %ₘ modulus = X := by
        simpa [linear] using linear_mod 0 1
      have hC : (C ((n + 1).factorial : ℤ)) %ₘ modulus =
          C ((n + 1).factorial : ℤ) := by
        simpa [linear] using linear_mod ((n + 1).factorial : ℤ) 0
      rw [p, add_modByMonic, mul_modByMonic, hX, ih, mul_X_linear_mod, hC]
      simp [linear, state, map_add, add_assoc]

private theorem a_eq_state (n : ℕ) : a n = (state n).1 := by
  change (p n %ₘ modulus).coeff 0 = _
  rw [p_mod, linear, coeff_add, coeff_C_mul_X, coeff_C]
  simp

private theorem a_step (n : ℕ) :
    a (n + 2) = a (n + 1) + a n + ((n : ℤ) + 1) * ((n + 1).factorial : ℤ) := by
  simp only [a_eq_state, state, Nat.factorial_succ (n + 1), Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a192744.main := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
    have h₀ := a_step k
    have h₁ := a_step (k + 1)
    have h₂ := a_step (k + 2)
    rw [Nat.factorial_succ (k + 2), Nat.factorial_succ (k + 1)] at h₂
    rw [Nat.factorial_succ (k + 1)] at h₁
    simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
      show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega]
    push_cast at *
    linear_combination h₂ - ((k : ℤ) + 5) * h₁ + ((k : ℤ) + 2) * h₀
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
    have h₀ := a_step k
    have h₁ := a_step (k + 1)
    rw [Nat.factorial_succ (k + 1)] at h₁
    simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
      show k + 3 - 3 = k by omega]
    push_cast at *
    linear_combination (-((k : ℤ) + 1)) * h₁ + ((k : ℤ) + 2) ^ 2 * h₀
