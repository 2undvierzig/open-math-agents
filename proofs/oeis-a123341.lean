import OMAStatements.S_oeis_a123341

open OMA.S_oeis_a123341 Finset Filter

private theorem counting_succ (n : ℕ) :
    (n + 1).primeCounting = n.primeCounting ∨
      (n + 1).primeCounting = n.primeCounting + 1 := by
  rw [← Nat.primesLE_card_eq_primeCounting (n + 1), Nat.primesLE_succ]
  by_cases h : (n + 1).Prime
  · right
    rw [if_pos h, card_insert_of_notMem (Nat.notMem_primesLE n), Nat.primesLE_card_eq_primeCounting]
  · left
    simp [h]

private theorem counting_positive {n : ℕ} (hn : 2 ≤ n) : 1 ≤ n.primeCounting :=
  (show 1 ≤ (2 : ℕ).primeCounting by decide).trans (Nat.monotone_primeCounting hn)

private theorem counting_lt {n : ℕ} (hn : 0 < n) : n.primeCounting < n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      decide
    · rcases counting_succ n with hs | hs <;> rw [show (n + 1).primeCounting = _ from hs] <;>
        have := ih (by omega) <;> omega

private theorem a_unfold (n : ℕ) (hn : 2 ≤ n) :
    a n = ∑ i ∈ range n.primeCounting, a (n - (i + 1)) := by
  rw [a.eq_def, dif_neg (by omega)]

private theorem front (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = a n + ∑ i ∈ range ((n + 1).primeCounting - 1), a (n - (i + 1)) := by
  rw [a_unfold _ (by omega), ← Nat.sub_add_cancel (counting_positive (show 2 ≤ n + 1 by omega)),
    sum_range_succ']
  simp only [show n + 1 - (0 + 1) = n by omega, add_comm]
  congr 1
  apply sum_congr
  · congr 1
    omega
  · intro i hi
    congr 1
    omega

private theorem two_bounds (n : ℕ) (hn : 2 ≤ n) :
    a (n + 1) ≤ 2 * a n ∧ 2 * a n ≤ a (n + 1) + a (n - n.primeCounting) := by
  rw [front n (by omega)]
  rcases counting_succ n with hp | hp
  · rw [hp]
    have h₀ := counting_positive hn
    have h₁ := a_unfold n hn
    rw [← Nat.sub_add_cancel h₀, sum_range_succ] at h₁
    have he : a n = (∑ i ∈ range (n.primeCounting - 1), a (n - (i + 1))) + a (n - n.primeCounting) := by
      simpa only [Nat.sub_add_cancel h₀] using h₁
    omega
  · rw [hp, Nat.add_sub_cancel, ← a_unfold n hn]
    omega

private theorem a_mono : Monotone a := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases h : 1 ≤ n
  · rw [front n h]
    omega
  · have : n = 0 := by omega
    subst n
    simp [a.eq_def]

private theorem a_positive {n : ℕ} (hn : 1 ≤ n) : 0 < a n :=
  (show 0 < a 1 by simp [a.eq_def]).trans_le (a_mono hn)

private theorem doubles (n : ℕ) (hn : 1 ≤ n) : 2 * a n ≤ a (n + 2) := by
  have hf : a (n + 2) = a (n + 1) +
      ∑ i ∈ range ((n + 2).primeCounting - 1), a (n + 1 - (i + 1)) := front (n + 1) (by omega)
  rw [hf]
  have hπ : 1 ≤ (n + 2).primeCounting - 1 := by
    have hp := (show 2 ≤ (3 : ℕ).primeCounting by decide).trans (Nat.monotone_primeCounting (show 3 ≤ n + 2 by omega))
    omega
  have hs : a n ≤ ∑ i ∈ range ((n + 2).primeCounting - 1), a (n + 1 - (i + 1)) := by
    have h := single_le_sum (s := range ((n + 2).primeCounting - 1))
      (f := fun i => a (n + 1 - (i + 1))) (fun _ _ => Nat.zero_le _) (a := 0)
      (mem_range.mpr (by omega))
    simpa using h
  have hm := a_mono (show n ≤ n + 1 by omega)
  omega

private theorem iterated_doubling (n k : ℕ) (hn : 1 ≤ n) : 2 ^ k * a n ≤ a (n + 2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      2 ^ (k + 1) * a n = 2 * (2 ^ k * a n) := by rw [pow_succ]; ring
      _ ≤ 2 * a (n + 2 * k) := Nat.mul_le_mul_left 2 ih
      _ ≤ a (n + 2 * (k + 1)) := by
        simpa only [Nat.mul_succ, Nat.add_assoc] using doubles (n + 2 * k) (by omega)

private theorem a_shift_bound (n : ℕ) (hn : 2 ≤ n) :
    2 ^ (n.primeCounting / 2) * a (n - n.primeCounting) ≤ a n := by
  have hπ := counting_lt (show 0 < n by omega)
  have hd := iterated_doubling (n - n.primeCounting) (n.primeCounting / 2) (by omega)
  exact hd.trans (a_mono (by omega))

open scoped Asymptotics Topology

private theorem counting_log_bound : ∀ᶠ n : ℕ in atTop,
    8 * Real.log ((n : ℝ) + 1) ≤ n.primeCounting := by
  have hlo : (fun x : ℝ => Real.log x ^ (2 : ℕ)) =o[atTop] (fun x : ℝ => x) := by
    simpa only [Real.rpow_two, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 by norm_num))
  have hb := Asymptotics.isLittleO_iff_nat_mul_le.mp hlo 80
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hb, eventually_ge_atTop 4] with n hh hn
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (n : ℝ))),
    abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity)] at hh
  have htwo : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog : 1 ≤ Real.log (n : ℝ) := by
    have hm := Real.log_le_log (show (0 : ℝ) < 4 by norm_num) hnR
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at hm
    norm_num at hm
    linarith
  have hal : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
    have hm := Real.log_le_log (show 0 < (n : ℝ) + 1 by linarith)
      (show (n : ℝ) + 1 ≤ (n : ℝ) ^ (2 : ℕ) by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at hm
  have hc := (div_le_iff₀ (show 0 < Real.log (n : ℝ) by linarith)).mp (Chebyshev.pi_ge n)
  apply le_of_mul_le_mul_right _ (show 0 < Real.log (n : ℝ) by linarith)
  have haux : (8 * Real.log ((n : ℝ) + 1)) * Real.log (n : ℝ) ≤
      16 * Real.log (n : ℝ) ^ (2 : ℕ) := by
    have := mul_le_mul_of_nonneg_right hal (show 0 ≤ Real.log (n : ℝ) by linarith)
    nlinarith
  have hs : Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ (2 : ℕ) := by
    nlinarith [mul_nonneg (show 0 ≤ Real.log (n : ℝ) by linarith)
      (show 0 ≤ Real.log (n : ℝ) - 1 by linarith)]
  norm_num at hh
  calc
    _ ≤ 16 * Real.log (n : ℝ) ^ (2 : ℕ) := haux
    _ ≤ (n : ℝ) / 2 - Real.log ((n : ℝ) + 1) := by linarith
    _ ≤ (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) := by
      have hm := mul_le_mul_of_nonneg_right htwo.le (show 0 ≤ (n : ℝ) by positivity)
      linarith
    _ ≤ _ := hc

private theorem exponent_bound : ∀ᶠ n : ℕ in atTop,
    ((n : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (n.primeCounting / 2 + 1) := by
  filter_upwards [counting_log_bound] with n hn
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := (lt_trans (by norm_num) Real.log_two_gt_d9).le
  have hdiv : (n.primeCounting : ℝ) ≤ 2 * (↑(n.primeCounting / 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show n.primeCounting ≤ 2 * (n.primeCounting / 2 + 1) by omega)
  have h := mul_le_mul_of_nonneg_left hhalf
    (show (0 : ℝ) ≤ ↑(n.primeCounting / 2 + 1 : ℕ) by positivity)
  have he : (2 : ℝ) * Real.log ((n : ℝ) + 1) ≤ ↑(n.primeCounting / 2 + 1 : ℕ) * Real.log 2 := by
    linarith
  calc
    _ = Real.exp ((2 : ℝ) * Real.log ((n : ℝ) + 1)) := by
      have hh := Real.exp_nat_mul (Real.log ((n : ℝ) + 1)) 2
      rw [Real.exp_log (by positivity : 0 < (n : ℝ) + 1)] at hh
      exact_mod_cast hh.symm
    _ ≤ Real.exp (↑(n.primeCounting / 2 + 1 : ℕ) * Real.log 2) := Real.exp_le_exp.mpr he
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2 : ℝ))]

private noncomputable def normalized (n : ℕ) : ℝ := (a n : ℝ) / 2 ^ n

private noncomputable def comparison (n : ℕ) : ℝ := (a n : ℝ) * n / (2 ^ n * ((n : ℝ) + 1))

private theorem normalized_step (n : ℕ) (hn : 2 ≤ n) : normalized (n + 1) ≤ normalized n := by
  have le₁ : (a (n + 1) : ℝ) ≤ 2 * (a n : ℝ) := by exact_mod_cast (two_bounds n hn).1
  unfold normalized
  rw [pow_succ]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right le₁ (show 0 ≤ (2 : ℝ) ^ n by positivity)]

private theorem comparison_le (n : ℕ) : comparison n ≤ normalized n := by
  unfold comparison normalized
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [show 0 ≤ (a n : ℝ) * 2 ^ n by positivity]

private theorem comparison_step (n : ℕ) (hn : 2 ≤ n)
    (hp : ((n : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (n.primeCounting / 2 + 1)) :
    comparison n ≤ comparison (n + 1) := by
  have h₁ : (2 : ℝ) ^ (n.primeCounting / 2) * (a (n - n.primeCounting) : ℝ) ≤ a n := by
    exact_mod_cast a_shift_bound n hn
  have h₂ : 2 * (a n : ℝ) ≤ (a (n + 1) : ℝ) + (a (n - n.primeCounting) : ℝ) := by
    exact_mod_cast (two_bounds n hn).2
  have h₃ : ((n : ℝ) + 1) ^ 2 * (a (n - n.primeCounting) : ℝ) ≤ 2 * (a n : ℝ) := by
    apply (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)).trans
    rw [pow_succ]
    nlinarith
  have h₄ : (a n : ℝ) * n * (2 * ((n : ℝ) + 2)) ≤
      (a (n + 1) : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ ((n : ℝ) + 1) ^ 2 by positivity)]
  unfold comparison
  rw [pow_succ]
  push_cast
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ (2 : ℝ) ^ n by positivity)]

theorem OMA.solution : type_of% @OMA.S_oeis_a123341.main := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp exponent_bound
  let M := max N 2
  have hM : 2 ≤ M := le_max_right _ _
  have hstep (k : ℕ) : comparison (M + k) ≤ comparison (M + (k + 1)) :=
    comparison_step _ (by omega) (hN _ (by dsimp [M] at *; omega))
  have hmon : Monotone (fun k => comparison (M + k)) := monotone_nat_of_le_succ hstep
  have hbound : ∀ᶠ n : ℕ in atTop, comparison M ≤ normalized n := by
    filter_upwards [eventually_ge_atTop M] with n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = M + k := ⟨n - M, by omega⟩
    exact (by simpa using hmon (Nat.zero_le k) : comparison M ≤ comparison (M + k)).trans (comparison_le _)
  have hpos : 0 < comparison M := by
    unfold comparison
    have : 0 < (a M : ℝ) := by exact_mod_cast a_positive (show 1 ≤ M by omega)
    have : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    positivity
  let v := fun n => normalized (n + 2)
  have hv : Antitone v := antitone_nat_of_succ_le fun n => normalized_step (n + 2) (by omega)
  have hl : BddBelow (Set.range v) := ⟨0, fun y ⟨n, hy⟩ => by rw [← hy]; unfold v normalized; positivity⟩
  have ht : Tendsto normalized atTop (𝓝 (iInf v)) :=
    (tendsto_add_atTop_iff_nat 2).mp (tendsto_atTop_ciInf hv hl)
  exact ⟨iInf v, hpos.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds ht hbound), ht⟩
