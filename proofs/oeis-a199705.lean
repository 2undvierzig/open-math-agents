import OMAStatements.S_oeis_a199705

namespace NeighborDistinctTriples

open Finset OMA.S_oeis_a199705

private noncomputable def slice (n b : ℤ) : Finset ℤ :=
  ((Icc (max (-n) (-n - b)) (min n (n - b))).erase b).erase (-2 * b)

private theorem mem_slice (n b x : ℤ) : x ∈ slice n b ↔
    (-n ≤ x ∧ x ≤ n) ∧ (-n ≤ -x - b ∧ -x - b ≤ n) ∧ x ≠ b ∧ b ≠ -x - b := by
  simp only [slice, mem_erase, mem_Icc, max_le_iff, le_min_iff]
  constructor <;> intro h <;> rcases h with ⟨h₁, h₂, h₃, h₄⟩ <;> omega

private theorem count_slices (n : ℕ) : a n = ∑ b ∈ Icc (-(n : ℤ)) n, (slice n b).card := by
  rw [← Finset.card_sigma]
  unfold a
  apply Finset.card_bij (fun p _ => (⟨p.2.1, p.1⟩ : Σ _ : ℤ, ℤ))
  · rintro ⟨x, b, z⟩ hp
    simp only [mem_filter, mem_product, mem_Icc] at hp
    simp only [mem_sigma, mem_Icc, mem_slice]
    rcases hp with ⟨⟨hx, hb, hz⟩, he, hxb, hbz⟩
    have hz' : z = -x - b := by omega
    exact ⟨hb, hx, hz' ▸ hz, hxb, hz' ▸ hbz⟩
  · rintro ⟨x, b, z⟩ hp ⟨x', b', z'⟩ hp' he
    simp only [mem_filter, mem_product, mem_Icc] at hp hp'
    have hb : b = b' := congrArg Sigma.fst he
    have hx : x = x' := congrArg (fun s : Σ _ : ℤ, ℤ => s.2) he
    subst b'
    subst x'
    have hz : z = z' := by omega
    rw [hz]
  · rintro ⟨b, x⟩ h
    simp only [mem_sigma, mem_Icc, mem_slice] at h
    refine ⟨(x, b, -x - b), ?_, rfl⟩
    rcases h with ⟨hb, hx, hz, hxb, hbz⟩
    simp only [mem_filter, mem_product, mem_Icc]
    exact ⟨⟨hx, hb, hz⟩, by omega, hxb, hbz⟩

private theorem slice_zero (n : ℕ) : (slice n 0).card = 2 * n := by
  have hm : (0 : ℤ) ∈ Icc (-(n : ℤ)) n := by simp
  simp [slice, Finset.card_erase_of_mem hm, Int.card_Icc]
  omega

private theorem slice_neg (n b : ℤ) : (slice n (-b)).card = (slice n b).card := by
  apply Finset.card_bij (fun x _ => -x)
  · intro x hx
    simp only [mem_slice] at hx ⊢
    omega
  · intro x _ y _ h
    omega
  · intro x hx
    refine ⟨-x, ?_, neg_neg x⟩
    simp only [mem_slice] at hx ⊢
    omega

private theorem slice_pos (n b : ℕ) (hb : 0 < b) (hn : b ≤ n) :
    (slice n b).card = 2 * n + 1 - b - if 2 * b ≤ n then 2 else 0 := by
  have hB : (0 : ℤ) ≤ b := by positivity
  have hbn : (b : ℤ) ≤ n := by exact_mod_cast hn
  have hcard : (Icc (-(n : ℤ)) ((n : ℤ) - b)).card = 2 * n + 1 - b := by
    rw [Int.card_Icc]
    omega
  unfold slice
  rw [max_eq_left (by omega), min_eq_right (by omega)]
  by_cases h : 2 * b ≤ n
  · rw [if_pos h]
    have h₁ : (b : ℤ) ∈ Icc (-(n : ℤ)) ((n : ℤ) - b) := by simp only [mem_Icc]; omega
    have h₂ : (-2 * (b : ℤ)) ∈ (Icc (-(n : ℤ)) ((n : ℤ) - b)).erase b := by
      simp only [mem_erase, mem_Icc]
      omega
    rw [card_erase_of_mem h₂, card_erase_of_mem h₁, hcard]
    omega
  · rw [if_neg h, Nat.sub_zero]
    have h₁ : (b : ℤ) ∉ Icc (-(n : ℤ)) ((n : ℤ) - b) := by simp only [mem_Icc]; omega
    have h₂ : (-2 * (b : ℤ)) ∉ Icc (-(n : ℤ)) ((n : ℤ) - b) := by
      simp only [mem_Icc]
      omega
    rw [erase_eq_of_notMem h₁, erase_eq_of_notMem h₂, hcard]

private theorem symmetric_sum (f : ℤ → ℤ) (hs : ∀ b, f (-b) = f b) (n : ℕ) :
    ∑ b ∈ Icc (-(n : ℤ)) n, f b = f 0 + 2 * ∑ b ∈ range n, f ((b : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : Icc (-(n.succ : ℤ)) (n.succ : ℤ) =
        insert (-(n.succ : ℤ)) (insert (n.succ : ℤ) (Icc (-(n : ℤ)) (n : ℤ))) := by
      ext b
      simp only [mem_Icc, mem_insert, Nat.cast_succ]
      omega
    have hn : (n.succ : ℤ) ∉ Icc (-(n : ℤ)) (n : ℤ) := by
      simp only [mem_Icc, Nat.cast_succ]
      omega
    have hm : (-(n.succ : ℤ)) ∉ insert (n.succ : ℤ) (Icc (-(n : ℤ)) (n : ℤ)) := by
      simp only [mem_insert, mem_Icc, Nat.cast_succ]
      omega
    rw [he, sum_insert hm, sum_insert hn, hs, ih, sum_range_succ, Nat.cast_succ]
    ring

private theorem slice_term (n i : ℕ) (hi : i < n) :
    ((slice n ((i : ℤ) + 1)).card : ℤ) = 2 * n - i - (if i < n / 2 then 2 else 0) := by
  rw [← Nat.cast_succ, slice_pos n (i + 1) (by omega) (by omega)]
  by_cases h : i < n / 2
  · rw [if_pos h, if_pos (show 2 * (i + 1) ≤ n by omega)]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  · rw [if_neg h, if_neg (show ¬ 2 * (i + 1) ≤ n by omega), Nat.sub_zero,
      Nat.cast_sub (by omega)]
    push_cast
    ring

private theorem count_formula (n : ℕ) : (a n : ℤ) = 3 * (n : ℤ) ^ 2 + n + 2 * ((n % 2 : ℕ) : ℤ) := by
  rcases n with _ | n
  · have hz : a 0 = 0 := by simp [a]
    norm_num [hz]
  rw [count_slices, Nat.cast_sum, symmetric_sum (fun b => ((slice ((n + 1 : ℕ) : ℤ) b).card : ℤ))
    (fun b => congrArg (fun k : ℕ => (k : ℤ)) (slice_neg ((n + 1 : ℕ) : ℤ) b)) (n + 1), slice_zero]
  have hsum : (∑ i ∈ range (n + 1), ((slice ((n + 1 : ℕ) : ℤ) ((i : ℤ) + 1)).card : ℤ)) =
      ∑ i ∈ range (n + 1), (2 * ((n + 1 : ℕ) : ℤ) - i - if i < (n + 1) / 2 then 2 else 0) := by
    apply sum_congr rfl
    intro i hi
    exact slice_term (n + 1) i (mem_range.mp hi)
  rw [hsum, sum_sub_distrib, sum_sub_distrib]
  have hf : (range (n + 1)).filter (fun i => i < (n + 1) / 2) = range ((n + 1) / 2) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  have htwo : (∑ i ∈ range (n + 1), (if i < (n + 1) / 2 then (2 : ℤ) else 0)) =
      ((n + 1) / 2 : ℕ) * 2 := by
    rw [← sum_filter, hf]
    simp
  have hsumid : (∑ i ∈ range (n + 1), (i : ℤ)) * 2 = ((n : ℤ) + 1) * n := by
    have h := congrArg (fun k : ℕ => (k : ℤ)) (sum_range_id_mul_two (n + 1))
    simpa only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_add,
      Nat.cast_one] using h
  have hparity : (2 : ℤ) * ((n + 1) / 2 : ℕ) + ((n + 1) % 2 : ℕ) = (n : ℤ) + 1 := by
    omega
  rw [htwo]
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ]
  linear_combination -hsumid - 2 * hparity

private theorem count_rat (n : ℕ) : (a n : ℚ) = 3 * (n : ℚ) ^ 2 + n + 2 * ((n % 2 : ℕ) : ℚ) := by
  have h := congrArg ((↑) : ℤ → ℚ) (count_formula n)
  push_cast at h
  exact h

open PowerSeries in
private theorem generating_function :
    PowerSeries.mk (fun n => (a n : ℚ)) =
      (2 * X * (3 + X + 2 * X ^ 2)) * ((1 - X) ^ 3 * (1 + X))⁻¹ := by
  let S := PowerSeries.mk (fun n => (a n : ℚ))
  let D : PowerSeries ℚ := (1 - X) ^ 3 * (1 + X)
  let N : PowerSeries ℚ := 2 * X * (3 + X + 2 * X ^ 2)
  change S = N * D⁻¹
  have hd : S * D = S - (S * X ^ 1) * C 2 + (S * X ^ 3) * C 2 - S * X ^ 4 := by
    dsimp [D]
    simp only [map_ofNat]
    ring
  have hn : N = X ^ 1 * C 6 + X ^ 2 * C 2 + X ^ 3 * C 4 := by
    dsimp [N]
    simp only [map_ofNat]
    ring
  have hm : S * D = N := by
    rw [hd, hn]
    apply PowerSeries.ext
    intro i
    simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', S, coeff_mk, coeff_X_pow]
    by_cases hi : i < 4
    · interval_cases i <;> norm_num [count_rat]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 4 ≤ i by omega)
      subst i
      have h₁ : (4 + k) - 1 = k + 3 := by omega
      have h₂ : (4 + k) - 3 = k + 1 := by omega
      have h₃ : (4 + k) - 4 = k := by omega
      have h₄ : (4 + k) % 2 = k % 2 := by omega
      have h₅ : (k + 3) % 2 = (k + 1) % 2 := by omega
      simp only [if_pos (show 1 ≤ 4 + k by omega), if_pos (show 3 ≤ 4 + k by omega),
        if_pos (show 4 ≤ 4 + k by omega), if_neg (show 4 + k ≠ 1 by omega),
        if_neg (show 4 + k ≠ 2 by omega), if_neg (show 4 + k ≠ 3 by omega), h₁, h₂, h₃,
        count_rat, h₄, h₅, Nat.cast_add, Nat.cast_ofNat]
      ring
  have hD : constantCoeff D ≠ 0 := by simp [D]
  rw [← hm, mul_assoc, PowerSeries.mul_inv_cancel D hD, mul_one]

private theorem solution : type_of% @OMA.S_oeis_a199705.main := by
  refine ⟨generating_function, ?_, ?_⟩
  · intro n _ h
    rw [count_formula, h]
    push_cast
    ring
  · intro n _ h
    rw [count_formula, h]
    push_cast
    ring

end NeighborDistinctTriples

theorem OMA.solution : type_of% @OMA.S_oeis_a199705.main := NeighborDistinctTriples.solution
