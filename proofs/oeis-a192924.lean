import OMAStatements.S_oeis_a192924

open OMA.S_oeis_a192924 Polynomial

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

private theorem mul_Xsq_linear_mod (a b : ℤ) :
    (X ^ 2 * linear a b) %ₘ modulus = linear (a + b) (a + 2 * b) := by
  rw [← linear_mod (a + b) (a + 2 * b)]
  apply modByMonic_eq_of_dvd_sub modulus_monic
  refine ⟨C b * X + C (a + b), ?_⟩
  simp only [linear, modulus, map_add, map_mul, map_ofNat]
  ring

private theorem mul_C_linear_mod (r a b : ℤ) :
    (C r * linear a b) %ₘ modulus = linear (r * a) (r * b) := by
  have h : C r * linear a b = linear (r * a) (r * b) := by
    simp [linear, map_mul, mul_add, mul_assoc]
  rw [h, linear_mod]

private theorem mul_congr_mod {P Q R : ℤ[X]} (h : Q %ₘ modulus = R %ₘ modulus) :
    (P * Q) %ₘ modulus = (P * R) %ₘ modulus := by
  rw [mul_modByMonic P Q, mul_modByMonic P R, h]

private def state : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | n + 2 =>
    let r : ℤ := ((n + 2 : ℕ) : ℤ)
    (r * (state (n + 1)).1 + ((state n).1 + (state n).2),
     r * (state (n + 1)).2 + ((state n).1 + 2 * (state n).2))

private theorem p_mod : ∀ n : ℕ, p n %ₘ modulus = linear (state n).1 (state n).2
  | 0 => by simpa [p, state, linear] using linear_mod 1 0
  | 1 => by simpa [p, state, linear] using linear_mod 0 1
  | n + 2 => by
      have h₁ : p (n + 1) %ₘ modulus =
          linear (state (n + 1)).1 (state (n + 1)).2 %ₘ modulus :=
        (p_mod (n + 1)).trans (linear_mod _ _).symm
      have h₂ : p n %ₘ modulus = linear (state n).1 (state n).2 %ₘ modulus :=
        (p_mod n).trans (linear_mod _ _).symm
      rw [p, add_modByMonic, mul_congr_mod (P := C (((n + 2 : ℕ) : ℤ))) h₁,
        mul_congr_mod (P := (X : ℤ[X]) ^ 2) h₂, mul_C_linear_mod, mul_Xsq_linear_mod]
      simp [state, linear, map_add, add_mul, add_assoc, add_left_comm, add_comm]

private theorem a_eq_state (n : ℕ) : a n = (state n).1 := by
  change (p n %ₘ modulus).coeff 0 = _
  rw [p_mod, linear, coeff_add, coeff_C_mul_X, coeff_C]
  simp

theorem OMA.solution : type_of% @OMA.S_oeis_a192924.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
  simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
    show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega, a_eq_state, state,
    Nat.cast_add, Nat.cast_one]
  ring
