import OMAStatements.S_oeis_a111000

namespace OMA.S_oeis_a111000
open Filter Topology

private noncomputable def z (n : ℕ) : ℝ := (riemannZeta n).re

private lemma summable_tail (n d : ℕ) (hn : 1 < n) :
    Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + d) ^ n) := by
  simpa only [Nat.cast_add] using
    (summable_nat_add_iff d).2 (Real.summable_one_div_nat_pow.2 hn)

private lemma z_difference (n : ℕ) (hn : 1 < n) :
    z n - 1 = ∑' k : ℕ, 1 / ((k : ℝ) + 2) ^ n := by
  have hz : 1 < (n : ℂ).re := by exact_mod_cast hn
  have h : z n = ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ n := by
    unfold z
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
    simp only [Complex.cpow_natCast]
    have hc : (∑' k : ℕ, 1 / ((k : ℂ) + 1) ^ n) =
        Complex.ofReal (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ n) := by
      rw [Complex.ofReal_tsum]
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
        Complex.ofReal_add, Complex.ofReal_natCast]
    rw [hc, Complex.ofReal_re]
  have hs : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ n) := by
    simpa only [Nat.cast_one] using summable_tail n 1 hn
  have hshift (k : ℕ) : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by
    push_cast
    ring
  rw [h, hs.tsum_eq_zero_add]
  simp only [hshift, Nat.cast_zero, zero_add, one_pow, div_one, add_sub_cancel_left]

private lemma z_gt_one (n : ℕ) (hn : 1 < n) : 1 < z n := by
  rw [← sub_pos, z_difference n hn]
  refine (summable_tail n 2 hn).tsum_pos (fun _ ↦ by positivity) 0 (by positivity)

private noncomputable def scaled (n : ℕ) : ℝ := 2 ^ n * (z n - 1)

private lemma scaled_limit : Tendsto scaled atTop (𝓝 1) := by
  have hs (n : ℕ) (hn : 1 < n) (d : ℕ) :
      Summable (fun k : ℕ ↦ (2 / ((k : ℝ) + d)) ^ n) := by
    simpa only [div_eq_mul_inv, mul_pow, inv_pow, one_mul] using
      (summable_tail n d hn).mul_left (2 ^ n)
  have htail : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, (2 / ((k : ℝ) + 3)) ^ n) atTop (𝓝 0) := by
    simpa using
      (tendsto_tsum_of_dominated_convergence
        (f := fun n : ℕ ↦ fun k : ℕ ↦ (2 / ((k : ℝ) + 3)) ^ n)
        (g := fun _ ↦ (0 : ℝ)) (by simpa only [Nat.cast_ofNat] using hs 2 (by decide) 3)
        (fun k ↦ tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by
          apply (div_lt_iff₀ (by positivity)).2
          have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith))
        (eventually_atTop.2 ⟨2, fun n hn k ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          apply pow_le_pow_of_le_one (by positivity) _ hn
          apply (div_le_iff₀ (by positivity)).2
          have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith⟩))
  have hlim : Tendsto (fun n : ℕ ↦ 1 + ∑' k : ℕ, (2 / ((k : ℝ) + 3)) ^ n) atTop (𝓝 1) := by
    simpa using htail.const_add 1
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  unfold scaled
  rw [z_difference n hn, ← tsum_mul_left]
  have hs2 : Summable (fun k : ℕ ↦ (2 / ((k : ℝ) + 2)) ^ n) := by
    simpa only [Nat.cast_ofNat] using hs n hn 2
  have hshift (k : ℕ) : (k : ℝ) + 1 + 2 = (k : ℝ) + 3 := by ring
  have hsum := hs2.tsum_eq_zero_add
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, hshift,
    div_self (by norm_num : (2 : ℝ) ≠ 0), one_pow] at hsum
  rw [← hsum]
  simp only [div_eq_mul_inv, mul_pow, inv_pow, one_mul]

private lemma z_limit : Tendsto z atTop (𝓝 1) := by
  have h := (scaled_limit.mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num))).const_add (1 : ℝ)
  simp only [mul_zero, add_zero] at h
  apply h.congr
  intro n
  unfold scaled
  rw [div_pow]
  have hn : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  ring

private lemma scaled_outer_limit : Tendsto (fun n : ℕ ↦ zz n / 2 ^ n) atTop (𝓝 1) := by
  have hinner : Tendsto (fun n : ℕ ↦ (z n : ℂ)) atTop (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, ?_⟩
    · change Tendsto (Complex.ofReal ∘ z) atTop (𝓝 1)
      simpa only [Complex.ofReal_one] using
        (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.comp z_limit
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
      have h := z_gt_one n hn
      simpa using ne_of_gt h
  have hres : Tendsto (fun n : ℕ ↦ (z n - 1) * zz n) atTop (𝓝 1) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      (riemannZeta_residue_one.comp hinner)
    simpa [Function.comp_def, zz, z, Complex.mul_re] using h
  have hlim := hres.div scaled_limit (by norm_num : (1 : ℝ) ≠ 0)
  simp only [div_one] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  unfold scaled
  have hz : z n - 1 ≠ 0 := sub_ne_zero.mpr (z_gt_one n hn).ne'
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  change (z n - 1) * zz n / (2 ^ n * (z n - 1)) = zz n / 2 ^ n
  field_simp

theorem proof : Tendsto (fun n : ℕ => zz n / zz (n + 1)) atTop (𝓝 (1 / 2)) := by
  have h := (scaled_outer_limit.div (scaled_outer_limit.comp (tendsto_add_atTop_nat 1))
    (by norm_num : (1 : ℝ) ≠ 0)).div_const (2 : ℝ)
  simp only [div_one] at h
  apply h.congr
  intro n
  change zz n / 2 ^ n / (zz (n + 1) / 2 ^ (n + 1)) / 2 = zz n / zz (n + 1)
  rw [div_div_div_eq, pow_succ]
  by_cases hz : zz (n + 1) = 0
  · simp [hz]
  · have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp

end OMA.S_oeis_a111000

theorem OMA.solution : type_of% @OMA.S_oeis_a111000.main :=
  OMA.S_oeis_a111000.proof
