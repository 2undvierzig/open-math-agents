import OMAStatements.S_oeis_a123329

namespace OMA.S_oeis_a123329

open Finset

private def rowTerm (m j : ℕ) : ℤ := (j : ℤ) - 1 - (m % j : ℕ)
private def row (m : ℕ) : ℤ := ∑ j ∈ Icc 1 m, rowTerm m j

private theorem rowTerm_step (m j : ℕ) (hj : 1 ≤ j) :
    rowTerm (m + 1) j = rowTerm m j - 1 + (if j ∣ m + 1 then (j : ℤ) else 0) := by
  by_cases h₁ : j = 1
  · subst j
    simp [rowTerm]
  have hmod : (m + 1) % j = (m % j + 1) % j := by
    rw [Nat.add_mod m 1 j, Nat.mod_eq_of_lt (show 1 < j by omega)]
  have hr : m % j < j := Nat.mod_lt _ (by omega)
  by_cases he : m % j + 1 = j
  · have hz : (m + 1) % j = 0 := by rw [hmod, he, Nat.mod_self]
    simp only [rowTerm, hz, Nat.cast_zero, sub_zero,
      if_pos ((Nat.dvd_iff_mod_eq_zero).mpr hz)]
    omega
  · have hf : (m + 1) % j = m % j + 1 := by
      rw [hmod, Nat.mod_eq_of_lt (show m % j + 1 < j by omega)]
    have hd : ¬ j ∣ m + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, hf]
      omega
    simp only [rowTerm, hf, if_neg hd, add_zero, Nat.cast_add, Nat.cast_one]
    omega

private theorem row_succ (m : ℕ) : row (m + 1) = row m + A001065 (m + 1) := by
  have hprev : ∑ j ∈ Icc 1 (m + 1), rowTerm m j = row m := by
    rw [sum_Icc_succ_top (by omega)]
    simp [row, rowTerm, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
  have hdiv : (Icc 1 (m + 1)).filter (fun j => j ∣ m + 1) = (m + 1).divisors := by
    ext j
    rw [mem_filter, Nat.mem_divisors, mem_Icc]
    have hm : m + 1 ≠ 0 := by omega
    refine ⟨fun h => ⟨h.2, hm⟩, fun h => ?_⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega), Nat.le_of_dvd (by omega) h.1⟩, h.1⟩
  have hc : (∑ _j ∈ Icc 1 (m + 1), (1 : ℤ)) = m + 1 := by
    simp [Nat.card_Icc]
  have hs : (∑ j ∈ Icc 1 (m + 1), if j ∣ m + 1 then (j : ℤ) else 0) =
      (A001065 (m + 1) : ℤ) + (m + 1 : ℕ) := by
    rw [sum_ite, sum_const_zero, add_zero, hdiv]
    unfold A001065
    rw [← Nat.cast_sum, ← Nat.cast_add]
    exact congrArg (fun x : ℕ => (x : ℤ)) (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m + 1))
  unfold row at ⊢
  calc
    (∑ j ∈ Icc 1 (m + 1), rowTerm (m + 1) j) =
        ∑ j ∈ Icc 1 (m + 1), (rowTerm m j - 1 + (if j ∣ m + 1 then (j : ℤ) else 0)) := by
      apply sum_congr rfl
      intro j hj
      exact rowTerm_step m j (mem_Icc.mp hj).1
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, hprev, hc, hs]; simp only [row, Nat.cast_add, Nat.cast_one]; ring

private theorem row_eq (m : ℕ) : row m = A153485 m := by
  induction m with
  | zero => simp [row, A153485]
  | succ m ih =>
    rw [row_succ, ih]
    unfold A153485
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    rfl

private theorem matrix_row (m : ℕ) (j : ℕ) (hj : j ∈ Icc 1 m) :
    (M (m + 1) j : ℤ) - M j (m + 1) = rowTerm m j := by
  have hmem := mem_Icc.mp hj
  simp only [M, rowTerm, Nat.add_sub_cancel,
    Nat.mod_eq_of_lt (show j - 1 < m + 1 by omega)]
  omega

private theorem matrix_total (n : ℕ) (hn : 1 ≤ n) :
    a (n - 1) = ∑ j ∈ Icc 1 n, (A153485 j : ℤ) := by
  unfold a
  rw [show n - 1 + 2 = n + 1 by omega]
  symm
  apply sum_bij (fun i _ => i + 1)
  · intro i hi
    simp only [mem_Icc] at hi ⊢
    omega
  · intro i _ j _ hij
    omega
  · intro i hi
    simp only [mem_Icc] at hi
    refine ⟨i - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro m _
    rw [← row_eq, row, show Ico 1 (m + 1) = Icc 1 m by
      ext j
      simp only [mem_Ico, mem_Icc]
      omega]
    apply sum_congr rfl
    intro j hj
    exact (matrix_row m j hj).symm

private def weighted (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 n, f k * ((n + 1 - k : ℕ) : ℤ)

private theorem weighted_step (f : ℕ → ℤ) (n : ℕ) :
    weighted f (n + 1) = weighted f n + ∑ k ∈ Icc 1 (n + 1), f k := by
  unfold weighted
  rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega) f,
    show n + 1 + 1 - (n + 1) = 1 by omega, Nat.cast_one, mul_one, ← add_assoc,
    ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [show n + 1 + 1 - k = (n + 1 - k) + 1 by
    have := (mem_Icc.mp hk).2
    omega, Nat.cast_add, Nat.cast_one]
  ring

private theorem prefixes (f : ℕ → ℤ) (n : ℕ) :
    (∑ k ∈ Icc 1 n, ∑ j ∈ Icc 1 k, f j) = weighted f n := by
  induction n with
  | zero => simp [weighted]
  | succ n ih => rw [sum_Icc_succ_top (by omega), weighted_step, ih]

private theorem twice_prefix_id (n : ℕ) :
    2 * (∑ k ∈ Icc 1 n, (k : ℤ)) = n * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih, Nat.cast_succ]
    ring

private theorem weighted_id (n : ℕ) : weighted (fun k => (k : ℤ)) n = A000292 n := by
  have hprod : 6 * weighted (fun k => (k : ℤ)) n = n * ((n : ℤ) + 1) * (n + 2) := by
    induction n with
    | zero => simp [weighted]
    | succ n ih =>
      rw [weighted_step, mul_add, ih, Nat.cast_succ]
      have hsum := twice_prefix_id (n + 1)
      push_cast at hsum
      linear_combination 3 * hsum
  have hcast : ((n * (n + 1) * (n + 2) : ℕ) : ℤ) = n * ((n : ℤ) + 1) * (n + 2) := by
    push_cast
    rfl
  rw [← hcast] at hprod
  unfold A000292
  omega

private theorem weighted_sigma (n : ℕ) :
    weighted (fun k => (A001065 k : ℤ)) n = (A175254 n : ℤ) - A000292 n := by
  have hσ (k : ℕ) : (ArithmeticFunction.sigma 1 k : ℤ) = (A001065 k : ℤ) + k := by
    exact_mod_cast (ArithmeticFunction.sigma_one_apply k).trans
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := k))
  calc
    weighted (fun k => (A001065 k : ℤ)) n =
        weighted (fun k => (ArithmeticFunction.sigma 1 k : ℤ)) n -
          weighted (fun k => (k : ℤ)) n := by
      unfold weighted
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      change (A001065 k : ℤ) * _ = (ArithmeticFunction.sigma 1 k : ℤ) * _ - _
      rw [hσ]
      ring
    _ = _ := by
      rw [weighted_id]
      unfold A175254 weighted
      simp only [Nat.cast_sum, Nat.cast_mul]
      congr 1
      apply sum_congr rfl
      intro k hk
      have hk' := (mem_Icc.mp hk).2
      rw [show n + 1 - k = n - k + 1 by omega]

end OMA.S_oeis_a123329

open Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a123329.main := by
  intro n hn
  open OMA.S_oeis_a123329 in
  have htotal := matrix_total n hn
  have hweights :
      (∑ k ∈ Icc 1 n, (A153485 k : ℤ)) = weighted (fun k => (A001065 k : ℤ)) n := by
    simpa [A153485, Nat.cast_sum] using prefixes (fun k => (A001065 k : ℤ)) n
  open OMA.S_oeis_a123329 in
  exact ⟨by simpa [weighted, A000027] using htotal.trans hweights,
    htotal, htotal.trans (hweights.trans (weighted_sigma n))⟩
