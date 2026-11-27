import OMAStatements.S_oeis_a301933
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.ZMod.Basic

open PowerSeries

namespace HannaParity

private noncomputable def stage (A : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  X + (4 * X - A) * A * d⁄dX ℤ A

private theorem stage_constant {A : ℤ⟦X⟧} (hA : A.constantCoeff = 0) :
    (stage A).constantCoeff = 0 := by
  simp [stage, hA]

private theorem stage_depends_below (n : ℕ) {A B : ℤ⟦X⟧}
    (hA : A.constantCoeff = 0) (hB : B.constantCoeff = 0)
    (h : ∀ i < n, coeff i A = coeff i B) :
    coeff n (stage A) = coeff n (stage B) := by
  simp only [stage, map_add]
  congr 1
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro ik hik
  obtain ⟨ij, k⟩ := ik
  have hsum : ij + k = n := Finset.mem_antidiagonal.mp hik
  simp only [coeff_mul, Finset.sum_mul, coeff_derivative]
  apply Finset.sum_congr rfl
  intro pair hpair
  obtain ⟨i, j⟩ := pair
  have hij : i + j = ij := Finset.mem_antidiagonal.mp hpair
  by_cases hi : i = 0
  · subst i
    simp [coeff_zero_eq_constantCoeff, hA, hB]
  by_cases hj : j = 0
  · subst j
    simp [coeff_zero_eq_constantCoeff, hA, hB]
  have hl : i < n := by omega
  have hr : j < n := by omega
  have hd : k + 1 < n := by omega
  rw [map_sub, map_sub, h i hl, h j hr, h (k + 1) hd]

private noncomputable def approximation : ℕ → ℤ⟦X⟧
  | 0 => 0
  | n + 1 => stage (approximation n)

private theorem approximation_constant (n : ℕ) : (approximation n).constantCoeff = 0 := by
  induction n with
  | zero => simp [approximation]
  | succ n ih => exact stage_constant ih

private theorem approximation_next {n k : ℕ} (h : k < n) :
    coeff k (approximation (n + 1)) = coeff k (approximation n) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    exact stage_depends_below k (approximation_constant (n + 1)) (approximation_constant n)
      (fun i hi => ih (by omega : i < n))

private theorem approximation_stable {k m n : ℕ} (hk : k < m) (hm : m ≤ n) :
    coeff k (approximation n) = coeff k (approximation m) := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rfl
    · exact (approximation_next (by omega : k < n)).trans (ih hk (by omega))

private theorem normalized_solution : ∃ A, OMA.S_oeis_a301933.Defines A := by
  let A : ℤ⟦X⟧ := mk (fun n => coeff n (approximation (n + 1)))
  have hA : A.constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    change coeff 0 (mk _) = 0
    simp [coeff_zero_eq_constantCoeff, approximation_constant]
  have hfixed : stage A = A := by
    ext n
    change coeff n (stage A) = coeff n (mk _)
    rw [coeff_mk]
    apply stage_depends_below n hA (approximation_constant n)
    intro i hi
    change coeff i (mk _) = _
    rw [coeff_mk]
    exact (approximation_stable (Nat.lt_succ_self i) (show i + 1 ≤ n by omega)).symm
  have hone : coeff 1 A = 1 := by
    rw [← hfixed]
    have h := stage_depends_below 1 hA (show (0 : ℤ⟦X⟧).constantCoeff = 0 by simp)
      (fun i hi => by
        have he : i = 0 := by omega
        subst i
        simp [coeff_zero_eq_constantCoeff, hA])
    simpa [stage, coeff_X] using h
  refine ⟨A, hA, hone, ?_⟩
  unfold stage at hfixed
  linear_combination -hfixed

private noncomputable def modTwo : ℤ⟦X⟧ →+* (ZMod 2)⟦X⟧ :=
  PowerSeries.map (Int.castRingHom (ZMod 2))

private theorem modTwo_derivative (A : ℤ⟦X⟧) :
    modTwo (d⁄dX ℤ A) = d⁄dX (ZMod 2) (modTwo A) := by
  ext n
  simp [modTwo, PowerSeries.coeff_derivative, PowerSeries.coeff_map]

private theorem modTwo_X : modTwo (X : ℤ⟦X⟧) = X := by simp [modTwo]

private theorem two_series : (2 : (ZMod 2)⟦X⟧) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (PowerSeries.C (R := ZMod 2)) (show (2 : ZMod 2) = 0 by decide)

private theorem four_series : (4 : (ZMod 2)⟦X⟧) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (PowerSeries.C (R := ZMod 2)) (show (4 : ZMod 2) = 0 by decide)

private theorem second_derivative_zero (A : (ZMod 2)⟦X⟧) :
    d⁄dX (ZMod 2) (d⁄dX (ZMod 2) A) = 0 := by
  ext n
  rw [coeff_derivative, coeff_derivative, map_zero, mul_assoc]
  have hp : ∀ z : ZMod 2, z * (z + 1) = 0 := by decide
  have hz : (↑(n + 1) + 1 : ZMod 2) = ↑n := by
    push_cast
    have h : (2 : ZMod 2) = 0 := by decide
    linear_combination h
  rw [hz, hp, mul_zero]

private theorem reduced_equation {A : ℤ⟦X⟧} (hA : OMA.S_oeis_a301933.Defines A) :
    let Y := modTwo A
    d⁄dX (ZMod 2) Y = 1 ∧ Y + Y ^ 2 = X := by
  let Y := modTwo A
  change d⁄dX (ZMod 2) Y = 1 ∧ Y + Y ^ 2 = X
  have he := congrArg modTwo hA.2.2
  simp only [map_mul, map_add, map_one, modTwo_X, map_ofNat, four_series, zero_mul, add_zero,
    mul_one, modTwo_derivative] at he
  have hw : Y + Y ^ 2 * d⁄dX (ZMod 2) Y = X := by
    change Y * (1 + Y * d⁄dX (ZMod 2) Y) = X at he
    linear_combination he
  have hsqD : d⁄dX (ZMod 2) (Y ^ 2) = 0 := by
    rw [derivative_pow, Nat.cast_ofNat, two_series, zero_mul, zero_mul]
  have hD := congrArg (fun Z => d⁄dX (ZMod 2) Z) hw
  change d⁄dX (ZMod 2) (Y + Y ^ 2 * d⁄dX (ZMod 2) Y) = d⁄dX (ZMod 2) X at hD
  rw [map_add, Derivation.leibniz, hsqD, second_derivative_zero, smul_zero, smul_zero, add_zero,
    add_zero, derivative_X] at hD
  exact ⟨hD, by simpa [hD] using hw⟩

private theorem frobenius_square (A : (ZMod 2)⟦X⟧) :
    A ^ 2 = PowerSeries.expand 2 (by decide) A := by
  have hf : frobenius (ZMod 2) 2 = RingHom.id (ZMod 2) := by
    ext x
    exact (by decide : ∀ x : ZMod 2, frobenius (ZMod 2) 2 x = x) x
  have he := MvPowerSeries.map_frobenius_expand (p := 2) (hp := by decide) (f := A)
  rw [hf, MvPowerSeries.map_id] at he
  exact he.symm

private theorem powers_halving {n : ℕ} (hn : 0 < n) (he : 2 ∣ n) :
    (∃ k : ℕ, n / 2 = 2 ^ k) ↔ ∃ k : ℕ, n = 2 ^ k := by
  obtain ⟨m, rfl⟩ := he
  rw [Nat.mul_div_cancel_left m (by decide : 0 < 2)]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, by rw [pow_succ']⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [pow_succ'] at hk
      exact ⟨k, Nat.eq_of_mul_eq_mul_left (by decide) hk⟩

private theorem coeff_powers {Y : (ZMod 2)⟦X⟧} (hY : Y + Y ^ 2 = X)
    (n : ℕ) (hn : 0 < n) : coeff n Y = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := congrArg (coeff n) hY
    rw [map_add, coeff_X, frobenius_square, coeff_expand] at h
    by_cases h1 : n = 1
    · subst n
      have hs : coeff 1 Y = 1 := by simpa using h
      exact ⟨fun _ => ⟨0, rfl⟩, fun _ => hs⟩
    · by_cases he : 2 ∣ n
      · simp only [if_neg h1, if_pos he] at h
        have equal : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        rw [equal _ _ h]
        have hp : 0 < n / 2 := by
          obtain ⟨m, rfl⟩ := he
          omega
        exact (ih (n / 2) (by omega) hp).trans (powers_halving hn he)
      · simp only [if_neg h1, if_neg he, add_zero] at h
        rw [h]
        simp only [zero_ne_one, false_iff, not_exists]
        intro k hk
        cases k with
        | zero => exact h1 (by simpa using hk)
        | succ k => exact he ⟨2 ^ k, by simpa only [pow_succ'] using hk⟩

private theorem coefficient_parities (A : ℤ⟦X⟧) (hA : OMA.S_oeis_a301933.Defines A)
    (n : ℕ) (hn : 0 < n) :
    (Odd (coeff n A) ↔ ∃ k : ℕ, n = 2^k) ∧
      (Odd (coeff n (A * d⁄dX ℤ A)) ↔ ∃ k : ℕ, n = 2^k) := by
  obtain ⟨hD, hY⟩ := reduced_equation hA
  have hPow := coeff_powers hY n hn
  have mapped_product : modTwo (A * d⁄dX ℤ A) = modTwo A := by
    rw [map_mul, modTwo_derivative, hD, mul_one]
  have hcast (B : ℤ⟦X⟧) : Odd (coeff n B) ↔ coeff n (modTwo B) = 1 := by
    rw [modTwo, coeff_map]
    exact ZMod.intCast_eq_one_iff_odd.symm
  exact ⟨(hcast A).trans hPow, by rw [hcast, mapped_product]; exact hPow⟩

end HannaParity

theorem OMA.solution : type_of% @OMA.S_oeis_a301933.main :=
  ⟨HannaParity.normalized_solution, HannaParity.coefficient_parities⟩
