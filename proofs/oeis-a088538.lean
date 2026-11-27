import OMAStatements.S_oeis_a088538
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

namespace HalfAngleIteration

open Filter Topology Real OMA.S_oeis_a088538

private noncomputable def θ (n : ℕ) : ℝ := (π / 4) / 2 ^ n

private theorem θpos (n : ℕ) : 0 < θ n := by unfold θ; positivity

private theorem θlt (n : ℕ) : θ n < π / 2 := by
  have h : θ n ≤ π / 4 := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  linarith [pi_pos]

private theorem sin_pos_θ (n : ℕ) : 0 < sin (θ n) := by
  apply sin_pos_of_pos_of_lt_pi (θpos n)
  linarith [θlt n, pi_pos]

private theorem cos_pos_θ (n : ℕ) : 0 < cos (θ n) := by
  exact cos_pos_of_mem_Ioo ⟨by linarith [θpos n, pi_pos], θlt n⟩

private theorem θhalf (n : ℕ) : θ n = 2 * θ (n + 1) := by
  unfold θ
  rw [pow_succ]
  field_simp

private theorem polar (n : ℕ) :
    u n = Complex.exp ((θ n : ℂ) * Complex.I) / (((2 : ℝ) ^ n * sin (θ n) : ℝ) : ℂ) := by
  induction n with
  | zero =>
    rw [u.eq_1, show θ 0 = π / 4 by simp [θ], pow_zero, one_mul]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.one_re, Complex.I_re, add_zero, Complex.div_ofReal_re,
        Complex.exp_ofReal_mul_I_re, cos_pi_div_four, sin_pi_div_four]
      exact (div_self (by positivity)).symm
    · simp only [Complex.add_im, Complex.one_im, Complex.I_im, zero_add, Complex.div_ofReal_im,
        Complex.exp_ofReal_mul_I_im, sin_pi_div_four]
      exact (div_self (by positivity)).symm
  | succ n ih =>
    have hs := sin_pos_θ (n + 1)
    have hc := cos_pos_θ (n + 1)
    have hd : 0 < (2 : ℝ) ^ n * sin (θ n) := mul_pos (by positivity) (sin_pos_θ n)
    have hnorm : ‖u n‖ = 1 / ((2 : ℝ) ^ n * sin (θ n)) := by
      rw [ih, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hd.le]
    rw [u.eq_2, hnorm, ih, θhalf n, pow_succ]
    apply Complex.ext
    · simp only [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re, Complex.div_ofReal_re,
        Complex.exp_ofReal_mul_I_re, sin_two_mul, cos_two_mul]
      field_simp
      ring
    · simp only [Complex.div_ofNat_im, Complex.add_im, Complex.ofReal_im, add_zero,
        Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im, sin_two_mul]
      field_simp

private theorem real_part (n : ℕ) : (u n).re = (4 / π) * cos (θ n) / sinc (θ n) := by
  rw [polar, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re, sinc_of_ne_zero (θpos n).ne']
  have hs := (sin_pos_θ n).ne'
  have hp := pi_pos.ne'
  unfold θ
  field_simp

private theorem θ_tendsto : Tendsto θ atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  have hh : Tendsto (fun n : ℕ => (π / 4) * (1 / 2 : ℝ) ^ n) atTop (𝓝 ((π / 4) * 0)) :=
    tendsto_const_nhds.mul h
  have he : θ = fun n : ℕ => (π / 4) * (1 / 2 : ℝ) ^ n := by
    funext n
    rw [θ, one_div, inv_pow, div_eq_mul_inv]
  rw [he]
  simpa only [mul_zero] using hh

theorem limit : type_of% @OMA.S_oeis_a088538.main := by
  simp_rw [real_part]
  have hcos := continuous_cos.continuousAt.tendsto.comp θ_tendsto
  have hsinc := continuous_sinc.continuousAt.tendsto.comp θ_tendsto
  have h1 : Tendsto (fun n => (4 / π) * cos (θ n)) atTop (𝓝 ((4 / π) * cos 0)) :=
    tendsto_const_nhds.mul hcos
  have h := h1.div hsinc (by simp)
  change Tendsto (fun n => (4 / π) * cos (θ n) / sinc (θ n)) atTop
    (𝓝 (((4 / π) * cos 0) / sinc 0)) at h
  simpa only [cos_zero, sinc_zero, mul_one, div_one] using h

end HalfAngleIteration

theorem OMA.solution : type_of% @OMA.S_oeis_a088538.main := HalfAngleIteration.limit
