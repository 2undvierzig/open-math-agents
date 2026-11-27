import OMAStatements.S_oeis_a060903
import Mathlib.NumberTheory.Harmonic.Bounds

namespace DivisorSumBound

open Finset Real

private def σ (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

private theorem harmonic_bound (n : ℕ) : (σ n : ℝ) ≤ n * (1 + log n) := by
  unfold σ
  rw [Nat.cast_sum, ← Nat.sum_div_divisors n (fun d : ℕ => (d : ℝ))]
  have he : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℝ) = (n : ℝ) * ∑ d ∈ n.divisors, (d : ℝ)⁻¹ := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d hd
    have h := Nat.mem_divisors.mp hd
    have hdpos := Nat.pos_of_mem_divisors hd
    rw [Nat.cast_div h.1 (by exact_mod_cast hdpos.ne'), div_eq_mul_inv]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (harmonic_le_one_add_log n)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1⟩
  · intros
    positivity

private theorem small (m : Fin 100) : 12 < m.val → 25 * (σ m.val + 1) ^ 2 ≤ 9 * m.val ^ 3 := by
  have h : ∀ i : Fin 100, 12 < i.val → 25 * (σ i.val + 1) ^ 2 ≤ 9 * i.val ^ 3 := by decide +kernel
  exact h m

private theorem log_bound (n : ℕ) (hn : 100 ≤ n) :
    (n : ℝ) * (1 + log n) + 1 ≤ (3 / 5 : ℝ) * n * √(n : ℝ) := by
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (10 : ℝ) ≤ √(n : ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have h8 : log (8 : ℝ) < 21 / 10 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    linarith only [Real.log_two_lt_d9]
  have hlog := log_le_sub_one_of_pos (div_pos (sqrt_pos.2 (by positivity : (0 : ℝ) < n)) (by norm_num : (0 : ℝ) < 8))
  rw [log_div (by positivity) (by norm_num), log_sqrt (by positivity)] at hlog
  have hgap : 1 + log (n : ℝ) + 1 / 100 ≤ (3 / 5 : ℝ) * √(n : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hgap (show 0 ≤ (n : ℝ) by positivity)
  nlinarith only [hmul, hn']

private theorem principal (n : ℕ) (hn : 12 < n) :
    ((σ n + 1 : ℕ) : ℝ) ≤ (3 / 5 : ℝ) * n * √(n : ℝ) := by
  by_cases hlarge : 100 ≤ n
  · rw [Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (n : ℝ) * (1 + log n) + 1 := by linarith only [harmonic_bound n]
      _ ≤ _ := log_bound n hlarge
  · have h := small ⟨n, by omega⟩ hn
    have hs : (25 : ℝ) * ((σ n + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * (n : ℝ) ^ 3 := by exact_mod_cast h
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
    nlinarith only [hs]

private theorem solution : type_of% @OMA.S_oeis_a060903.main := by
  intro n hn
  have hpi : π ^ 2 ≤ (10 : ℝ) := by
    nlinarith [Real.pi_pos, Real.pi_lt_d2, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr Real.pi_lt_d2.le)]
  have hm : (3 / 5 : ℝ) * n * √(n : ℝ) ≤ 6 * n * √(n : ℝ) / π ^ 2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left hpi (show 0 ≤ (3 / 5 : ℝ) * n * √(n : ℝ) by positivity)
    linarith
  exact Nat.le_floor ((principal n hn).trans hm)

end DivisorSumBound

theorem OMA.solution : type_of% @OMA.S_oeis_a060903.main := DivisorSumBound.solution
