import OMAStatements.S_oeis_a048625
import Mathlib

open OMA.S_oeis_a048625 PowerSeries

private def b : ℕ → ℤ
  | 0 => 4
  | 1 => 6
  | 2 => 9
  | n + 3 => b (n + 2) + b n

private theorem b_increasing (n : ℕ) : 0 < b n ∧ b n < b (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | n
    · decide
    · decide
    · decide
    · have h₁ := ih (n + 2) (by omega)
      have h₂ : b n < b (n + 1) := (ih n (by omega)).2
      change 0 < b (n + 2) + b n ∧ b (n + 2) + b n < b (n + 3) + b (n + 1)
      have h₃ := (ih n (by omega)).1
      rw [show b (n + 3) = b (n + 2) + b n by rfl]
      omega

private def defect (n : ℕ) : ℤ := b (n + 1) ^ 2 - b n * b (n + 2)

private theorem defect_step (n : ℕ) : defect (n + 3) = defect n - defect (n + 1) := by
  unfold defect
  change b (n + 4) ^ 2 - b (n + 3) * b (n + 5) =
    (b (n + 1) ^ 2 - b n * b (n + 2)) - (b (n + 2) ^ 2 - b (n + 1) * b (n + 3))
  rw [show b (n + 5) = b (n + 4) + b (n + 2) by rfl,
    show b (n + 4) = b (n + 3) + b (n + 1) by rfl,
    show b (n + 3) = b (n + 2) + b n by rfl]
  ring

private theorem defect_bounds (n : ℕ) : -b n < 2 * defect n ∧ 2 * defect n ≤ b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | n
    · decide
    · decide
    · decide
    · have h₀ := ih n (by omega)
      have h₁ := ih (n + 1) (by omega)
      have h₂ : b (n + 1) < b (n + 2) := (b_increasing (n + 1)).2
      rw [defect_step, show b (n + 3) = b (n + 2) + b n by rfl]
      omega

private theorem b_round (n : ℕ) :
    ⌈(b (n + 1) : ℚ) ^ 2 / (b n : ℚ) - 1 / 2⌉ = b (n + 2) := by
  apply Int.ceil_eq_iff.mpr
  have hb : (0 : ℚ) < b n := by exact_mod_cast (b_increasing n).1
  obtain ⟨hl, hu⟩ := defect_bounds n
  unfold defect at hl hu
  have hl' : -(b n : ℚ) < 2 * ((b (n + 1) : ℚ) ^ 2 - (b n : ℚ) * (b (n + 2) : ℚ)) := by
    exact_mod_cast hl
  have hu' : 2 * ((b (n + 1) : ℚ) ^ 2 - (b n : ℚ) * (b (n + 2) : ℚ)) ≤ b n := by
    exact_mod_cast hu
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hb]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hb]
    linarith

private theorem a_eq_b (n : ℕ) : a n = b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · rfl
    · rfl
    · change ⌈(a (n + 1) : ℚ) ^ 2 / (a n : ℚ) - 1 / 2⌉ = b (n + 2)
      rw [ih (n + 1) (by omega), ih n (by omega), b_round]

private noncomputable def denom (k : ℕ) : ℚ⟦X⟧ := 1 - C (2 * (k : ℚ) + 1) * X - X ^ 3

private noncomputable def tails (k : ℕ) : ℚ⟦X⟧ := 1 + C 2 * X * (denom k)⁻¹

private theorem denom_const (k : ℕ) : constantCoeff (denom k) = 1 := by simp [denom]

private theorem denom_inv (k : ℕ) : denom k * (denom k)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [denom_const])

private theorem tails_mul_denom (k : ℕ) : tails k * denom k = denom k + C 2 * X := by
  unfold tails
  rw [add_mul, one_mul, mul_assoc, mul_comm ((denom k)⁻¹) (denom k), denom_inv, mul_one]

private theorem tails_ok : TailFamily tails := by
  intro k
  refine ⟨by simp [tails], ?_⟩
  let P : ℚ⟦X⟧ := 1 + X ^ 3 + C (2 * (k : ℚ) + 3) * X
  let B : ℚ⟦X⟧ := X * (C (2 * (k : ℚ) + 1) + X ^ 2)
  change tails k * tails (k + 1) = P * tails (k + 1) - B
  have hu : denom k * denom (k + 1) * ((denom k)⁻¹ * (denom (k + 1))⁻¹) = 1 := by
    calc
      _ = (denom k * (denom k)⁻¹) * (denom (k + 1) * (denom (k + 1))⁻¹) := by ring
      _ = 1 := by rw [denom_inv, denom_inv, mul_one]
  suffices he : (tails k * tails (k + 1)) * (denom k * denom (k + 1)) =
      (P * tails (k + 1) - B) * (denom k * denom (k + 1)) by
    simpa only [mul_assoc, hu, mul_one] using
      congrArg (fun t : ℚ⟦X⟧ => t * ((denom k)⁻¹ * (denom (k + 1))⁻¹)) he
  calc
    _ = (tails k * denom k) * (tails (k + 1) * denom (k + 1)) := by ring
    _ = P * (tails (k + 1) * denom (k + 1)) * denom k - B * (denom k * denom (k + 1)) := by
      rw [tails_mul_denom, tails_mul_denom]
      simp only [denom, P, B, Nat.cast_add, Nat.cast_one, mul_add, add_mul, map_add, map_mul,
        map_one, map_ofNat]
      ring
    _ = _ := by ring

private theorem tails_unique (R : ℕ → ℚ⟦X⟧) (hR : TailFamily R) : R = tails := by
  have hd (n : ℕ) : ∀ k, X ^ n ∣ R k - tails k := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro k
      let P : ℚ⟦X⟧ := 1 + X ^ 3 + C (2 * (k : ℚ) + 3) * X
      obtain ⟨u, hu⟩ : X ∣ P - tails k := by
        rw [X_dvd_iff]
        simp [P, (tails_ok k).1]
      obtain ⟨v, hv⟩ := ih (k + 1)
      have he : (R k - tails k) * R (k + 1) = (P - tails k) * (R (k + 1) - tails (k + 1)) := by
        have h₁ := (hR k).2
        have h₂ := (tails_ok k).2
        dsimp [P]
        linear_combination h₁ - h₂
      have hi := PowerSeries.mul_inv_cancel (R (k + 1)) (by simp [(hR (k + 1)).1])
      refine ⟨u * v * (R (k + 1))⁻¹, ?_⟩
      calc
        _ = ((R k - tails k) * R (k + 1)) * (R (k + 1))⁻¹ := by rw [mul_assoc, hi, mul_one]
        _ = _ := by rw [he, hu, hv, pow_succ]; ring
  funext k
  apply PowerSeries.ext
  intro n
  have h := X_pow_dvd_iff.mp (hd (n + 1) k) n (Nat.lt_succ_self n)
  exact sub_eq_zero.mp (by simpa only [map_sub] using h)

private noncomputable def G : ℚ⟦X⟧ := PowerSeries.mk fun n => (b n : ℚ)

private theorem coeff_shift (F : ℚ⟦X⟧) (i j : ℕ) :
    coeff i (F * X ^ j) = if j ≤ i then coeff (i - j) F else 0 := by
  split_ifs with h
  · conv_lhs => rw [show i = (i - j) + j by omega]
    exact coeff_mul_X_pow F j (i - j)
  · rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_X_pow, if_neg (show p.2 ≠ j by omega), mul_zero]

private theorem G_shift : G * X ^ 6 - G * X ^ 7 - G * X ^ 9 =
    C 4 * X ^ 6 + C 2 * X ^ 7 + C 3 * X ^ 8 := by
  apply PowerSeries.ext
  intro n
  rw [map_sub, map_sub, map_add, map_add]
  rw [coeff_shift G n 6, coeff_shift G n 7, coeff_shift G n 9]
  simp only [coeff_C_mul_X_pow, G, coeff_mk]
  by_cases hn : n < 9
  · interval_cases n <;> norm_num [b]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    simp [show 6 ≤ m + 9 by omega, show 7 ≤ m + 9 by omega, show 9 ≤ m + 9 by omega,
      show m + 9 ≠ 6 by omega, show m + 9 ≠ 7 by omega, show m + 9 ≠ 8 by omega,
      show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega,
      show m + 9 - 9 = m by omega, b]

private theorem G_identity : X ^ 6 * G = (1 / 2 : ℚ) • (tails 0 - 1) -
    (X + X ^ 2 + X ^ 3 + 2 * X ^ 4 + 3 * X ^ 5) := by
  let P : ℚ⟦X⟧ := X + X ^ 2 + X ^ 3 + 2 * X ^ 4 + 3 * X ^ 5
  have h : (X ^ 6 * G + P) * denom 0 = X := by
    calc
      _ = (G * X ^ 6 - G * X ^ 7 - G * X ^ 9) + X - C 4 * X ^ 6 -
          C 2 * X ^ 7 - C 3 * X ^ 8 := by simp [P, denom, map_ofNat]; ring
      _ = _ := by rw [G_shift]; ring
  have h' := congrArg (fun t : ℚ⟦X⟧ => t * (denom 0)⁻¹) h
  simp only [mul_assoc, denom_inv, mul_one] at h'
  unfold tails
  simp only [add_sub_cancel_left, Algebra.smul_def]
  change X ^ 6 * G = C (1 / 2 : ℚ) * (C 2 * X * (denom 0)⁻¹) - P
  have hh : C (1 / 2 : ℚ) * C 2 = (1 : ℚ⟦X⟧) := by rw [← map_mul]; norm_num
  calc
    _ = C (1 / 2 : ℚ) * C 2 * (X ^ 6 * G + P) - P := by rw [hh, one_mul]; ring
    _ = _ := by rw [h']; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a048625.main := by
  refine ⟨?_, tails, tails_ok, tails_unique, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    simp [a_eq_b, b]
  · simpa [G, a_eq_b] using G_identity
