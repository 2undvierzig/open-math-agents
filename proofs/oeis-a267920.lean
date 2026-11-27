import OMAStatements.S_oeis_a267920

open OMA.S_oeis_a267920 PowerSeries

private theorem state_description (n : ℕ) (x : ℤ) :
    state (n + 1) x = decide (x ≠ (n : ℤ)) := by
  induction n generalizing x with
  | zero =>
    change rule (decide (x - 1 = 0)) (decide (x = 0)) (decide (x + 1 = 0)) =
      decide (x ≠ 0)
    by_cases hl : x - 1 = 0 <;> by_cases hc : x = 0 <;> by_cases hr : x + 1 = 0 <;>
      first | omega | simp [hl, hc, hr, rule, bit]
  | succ n ih =>
    change rule (state (n + 1) (x - 1)) (state (n + 1) x) (state (n + 1) (x + 1)) =
      decide (x ≠ ((n + 1 : ℕ) : ℤ))
    rw [ih, ih, ih]
    push_cast
    by_cases hl : x - 1 = (n : ℤ) <;> by_cases hc : x = (n : ℤ) <;>
      by_cases hr : x + 1 = (n : ℤ) <;>
      first | omega | simp [hl, hc, hr, show x ≠ (n : ℤ) + 1 ↔ ¬ x - 1 = (n : ℤ) by omega, rule, bit]

private def rep : ℕ → ℕ
  | 0 => 0
  | m + 1 => 10 * rep m + 1

private theorem encode_ones (n m : ℕ) (hm : m ≤ 2 * n + 1) :
    encode (state (n + 1)) (-(↑(n + 1) : ℤ)) m = rep m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change 10 * encode (state (n + 1)) (-(↑(n + 1) : ℤ)) m +
      bit (state (n + 1) (-(↑(n + 1) : ℤ) + m)) = 10 * rep m + 1
    rw [ih (by omega), state_description, decide_eq_true (by omega)]
    rfl

private theorem a_rep (n : ℕ) : a (n + 1) = 100 * rep (2 * n + 1) + 1 := by
  unfold a
  rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega]
  change 10 * (10 * encode (state (n + 1)) (-(↑(n + 1) : ℤ)) (2 * n + 1) +
      bit (state (n + 1) (-(↑(n + 1) : ℤ) + ↑(2 * n + 1)))) +
      bit (state (n + 1) (-(↑(n + 1) : ℤ) + ↑(2 * n + 1 + 1))) = 100 * rep (2 * n + 1) + 1
  have h₀ : -(↑(n + 1) : ℤ) + ↑(2 * n + 1) = n := by omega
  have h₁ : -(↑(n + 1) : ℤ) + ↑(2 * n + 1 + 1) ≠ n := by omega
  rw [encode_ones n (2 * n + 1) le_rfl, h₀, state_description, state_description]
  simp only [ne_self_iff_false, decide_false, decide_eq_true h₁, bit, Bool.false_eq_true,
    if_false, if_true]
  ring

private theorem a_step (n : ℕ) : a (n + 2) = 100 * a (n + 1) + 1001 := by
  rw [show a (n + 2) = a ((n + 1) + 1) by rfl, a_rep (n + 1), a_rep n,
    show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega]
  simp only [rep]
  ring

private theorem recurrence (n : ℕ) : (a (n + 3) : ℤ) = 101 * (a (n + 2) : ℤ) -
    100 * (a (n + 1) : ℤ) := by
  have h₀ := a_step n
  have h₁ : a (n + 3) = 100 * a (n + 2) + 1001 := a_step (n + 1)
  omega

private theorem coeff_shift (F : ℤ⟦X⟧) (i j : ℕ) :
    coeff i (F * X ^ j) = if j ≤ i then coeff (i - j) F else 0 := by
  split_ifs with h
  · conv_lhs => rw [show i = (i - j) + j by omega]
    exact coeff_mul_X_pow F j (i - j)
  · rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_X_pow, if_neg (show p.2 ≠ j by omega), mul_zero]

private theorem verified_series : series * ((1 - X) * (1 - 100 * X)) =
    1 + 1000 * X ^ 2 := by
  have hp : series * ((1 - X) * (1 - 100 * X)) =
      series - (series * C 101) * X ^ 1 + (series * C 100) * X ^ 2 := by
    simp only [map_ofNat]
    ring
  rw [hp]
  apply PowerSeries.ext
  intro n
  rw [map_add, map_add, map_sub, coeff_shift (series * C 101), coeff_shift (series * C 100)]
  have hr : (1000 : ℤ⟦X⟧) = C 1000 := by simp
  rw [hr, coeff_C_mul_X_pow]
  simp only [coeff_mul_C, series, coeff_mk]
  have h₀ : a 0 = 1 := by decide
  have h₁ : a 1 = 101 := by decide
  have h₂ : a 2 = 11101 := by decide
  rcases n with _ | _ | _ | n
  · norm_num [h₀, PowerSeries.coeff_one]
  · norm_num [h₀, h₁, PowerSeries.coeff_one]
  · norm_num [h₀, h₁, h₂, PowerSeries.coeff_one]
  · simp [PowerSeries.coeff_one, show n + 3 ≠ 2 by omega,
      show 1 ≤ n + 3 by omega, show 2 ≤ n + 3 by omega,
      show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega, recurrence]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a267920.main := by
  refine ⟨?_, verified_series⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simpa only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega] using recurrence k
