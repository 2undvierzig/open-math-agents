import OMAStatements.S_oeis_a097602

namespace SquareGapSequence

open Finset OMA.S_oeis_a097602

private def block (k j : ℕ) : ℕ :=
  if j < 3 then (3 * k + 1) ^ 2 + j * (2 * k + 1)
  else (3 * k + 2) ^ 2 + (j - 3) * (2 * k + 2)

private def model (n : ℕ) : ℕ := block (n / 9) (n % 9)

private def gap (n : ℕ) : ℕ := 2 * (n / 9) + if n % 9 < 3 then 1 else 2

private theorem no_square_between {v r m : ℕ} (hl : r ^ 2 < v)
    (hu : v < (r + 1) ^ 2) : v ≠ m ^ 2 := by
  intro he
  by_cases h : m ≤ r
  · exact (not_lt_of_ge (Nat.pow_le_pow_left h 2)) (he ▸ hl)
  · have hle : r + 1 ≤ m := by omega
    exact (not_lt_of_ge (Nat.pow_le_pow_left hle 2)) (he ▸ hu)

private theorem block_square (k j m : ℕ) (hj : j < 9) :
    block k j = m ^ 2 ↔ (j = 0 ∧ m = 3 * k + 1) ∨ (j = 3 ∧ m = 3 * k + 2) := by
  interval_cases j
  · simp only [block, if_pos (by omega : 0 < 3), zero_mul, add_zero, true_and,
      show (0 : ℕ) ≠ 3 by decide, false_and, or_false]
    constructor
    · intro h
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) h.symm
    · rintro rfl
      rfl
  · simpa [block] using (no_square_between (r := 3 * k + 1) (m := m)
      (v := (3 * k + 1) ^ 2 + (2 * k + 1)) (by nlinarith) (by nlinarith))
  · simpa [block] using (no_square_between (r := 3 * k + 1) (m := m)
      (v := (3 * k + 1) ^ 2 + 2 * (2 * k + 1)) (by nlinarith) (by nlinarith))
  · simp only [block, if_neg (by omega : ¬ 3 < 3), Nat.sub_self, zero_mul, add_zero,
      show (3 : ℕ) ≠ 0 by decide, false_and, true_and, false_or]
    constructor
    · intro h
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) h.symm
    · rintro rfl
      rfl
  · simpa [block] using (no_square_between (r := 3 * k + 2) (m := m)
      (v := (3 * k + 2) ^ 2 + (2 * k + 2)) (by nlinarith) (by nlinarith))
  · simpa [block] using (no_square_between (r := 3 * k + 2) (m := m)
      (v := (3 * k + 2) ^ 2 + 2 * (2 * k + 2)) (by nlinarith) (by nlinarith))
  · simpa [block] using (no_square_between (r := 3 * k + 3) (m := m)
      (v := (3 * k + 2) ^ 2 + 3 * (2 * k + 2)) (by nlinarith) (by nlinarith))
  · simpa [block] using (no_square_between (r := 3 * k + 3) (m := m)
      (v := (3 * k + 2) ^ 2 + 4 * (2 * k + 2)) (by nlinarith) (by nlinarith))
  · simpa [block] using (no_square_between (r := 3 * k + 3) (m := m)
      (v := (3 * k + 2) ^ 2 + 5 * (2 * k + 2)) (by nlinarith) (by nlinarith))

private theorem model_square (n : ℕ) : IsSquare (model n) ↔ n % 9 = 0 ∨ n % 9 = 3 := by
  constructor
  · rintro ⟨m, hm⟩
    have hh := (block_square (n / 9) (n % 9) m (by omega)).mp (by simpa [model, pow_two] using hm)
    exact hh.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  · intro h
    rcases h with h | h
    · refine ⟨3 * (n / 9) + 1, ?_⟩
      simpa [model, pow_two] using (block_square (n / 9) (n % 9) (3 * (n / 9) + 1)
        (by omega)).mpr (Or.inl ⟨h, rfl⟩)
    · refine ⟨3 * (n / 9) + 2, ?_⟩
      simpa [model, pow_two] using (block_square (n / 9) (n % 9) (3 * (n / 9) + 2)
        (by omega)).mpr (Or.inr ⟨h, rfl⟩)

private theorem model_succ (n : ℕ) : model (n + 1) = model n + gap n := by
  by_cases hn : n % 9 = 8
  · have hq : (n + 1) / 9 = n / 9 + 1 := by omega
    have hr : (n + 1) % 9 = 0 := by omega
    simp only [model, gap, hq, hr, hn]
    norm_num [block]
    ring
  · have hq : (n + 1) / 9 = n / 9 := by omega
    have hr : (n + 1) % 9 = n % 9 + 1 := by omega
    rw [model, hq, hr, model, gap]
    have hlt : n % 9 < 8 := by omega
    generalize n % 9 = j at hlt ⊢
    interval_cases j <;> norm_num [block] <;> ring

private theorem gap_succ (n : ℕ) :
    gap (n + 1) = gap n + if (n + 1) % 9 = 0 ∨ (n + 1) % 9 = 3 then 1 else 0 := by
  unfold gap
  split_ifs <;> omega

private theorem count_model (n : ℕ) :
    ((Icc 1 (n + 1)).filter (fun i => IsSquare (model (i - 1)))).card = gap n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have he : Icc 1 (n + 1 + 1) = insert (n + 1 + 1) (Icc 1 (n + 1)) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    have hmem : n + 1 + 1 ∉ (Icc 1 (n + 1)).filter (fun i => IsSquare (model (i - 1))) := by
      simp only [mem_filter, mem_Icc]
      omega
    rw [he, filter_insert, Nat.add_sub_cancel, gap_succ]
    by_cases h : IsSquare (model (n + 1))
    · rw [if_pos h, if_pos ((model_square _).mp h), card_insert_of_notMem hmem, ih]
    · rw [if_neg h, if_neg (mt (model_square _).mpr h), ih, Nat.add_zero]

private theorem actual_model (a : ℕ → ℕ) (ha : IsA097602 a) (n : ℕ) :
    a (n + 1) = model n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [model, block] using ha.1
    | succ n =>
      rw [ha.2 (n + 1) (by omega), model_succ, ih n (by omega), ← count_model]
      congr 1
      apply congrArg Finset.card
      ext i
      simp only [mem_filter]
      by_cases hi : i ∈ Icc 1 (n + 1)
      · have hil := mem_Icc.mp hi
        have he : i - 1 + 1 = i := by omega
        have hm := ih (i - 1) (by omega)
        rw [he] at hm
        simp [hi, hm]
      · simp [hi]

private theorem square_roots : type_of% @OMA.S_oeis_a097602.main := by
  intro a ha m
  constructor
  · rintro ⟨n, hn, he⟩
    have h := actual_model a ha (n - 1)
    rw [show n - 1 + 1 = n by omega, he] at h
    have hm := (block_square ((n - 1) / 9) ((n - 1) % 9) m (by omega)).mp h.symm
    rcases hm with hm | hm <;> omega
  · intro hm
    let k := m / 3
    by_cases h : m % 3 = 1
    · have he : m = 3 * k + 1 := by dsimp [k]; omega
      refine ⟨9 * k + 1, by omega, ?_⟩
      rw [actual_model a ha, model, show (9 * k) / 9 = k by omega,
        show (9 * k) % 9 = 0 by omega, block, if_pos (by decide : 0 < 3), he]
      ring
    · have he : m = 3 * k + 2 := by dsimp [k]; omega
      refine ⟨9 * k + 3 + 1, by omega, ?_⟩
      rw [actual_model a ha, model, show (9 * k + 3) / 9 = k by omega,
        show (9 * k + 3) % 9 = 3 by omega, block, if_neg (by decide : ¬ 3 < 3), he]
      ring

end SquareGapSequence

theorem OMA.solution : type_of% @OMA.S_oeis_a097602.main := SquareGapSequence.square_roots
