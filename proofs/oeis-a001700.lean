import OMAStatements.S_oeis_a001700

namespace HalfIntegerVandermonde

open Polynomial Finset OMA.S_oeis_a001700

private theorem asc_neg (r : ℚ) (k : ℕ) :
    (ascPochhammer ℚ k).eval (-r) = (-1) ^ k * ((k.factorial : ℚ) * Ring.choose r k) := by
  rw [← ascPochhammer_smeval_eq_eval, ascPochhammer_smeval_neg_eq_descPochhammer,
    Ring.descPochhammer_eq_factorial_smul_choose, Units.smul_def, zsmul_eq_mul,
    Int.cast_negOnePow_natCast, nsmul_eq_mul]

private theorem asc_two (k : ℕ) : (ascPochhammer ℚ k).eval 2 = ((k + 1).factorial : ℚ) := by
  simpa [Nat.add_comm 1 k, show (1 : ℚ) + 1 = 2 by norm_num] using
    factorial_mul_ascPochhammer ℚ 1 k

private theorem choose_shift (n k : ℕ) (hk : k ≤ n) :
    ((n.choose k : ℕ) : ℚ) * ((n : ℚ) + 1) =
      ((n + 1).choose (n - k) : ℚ) * ((k : ℚ) + 1) := by
  have he : n.choose k * (n + 1) = (n + 1).choose (k + 1) * (k + 1) :=
    (Nat.choose_mul_succ_eq n k).trans (Nat.choose_succ_right_eq (n + 1) k).symm
  have hsym : (n + 1).choose (k + 1) = (n + 1).choose (n - k) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [hsym] at he
  exact_mod_cast he

private theorem normalize_term (n k : ℕ) (hk : k ≤ n) :
    (ascPochhammer ℚ k).eval (1 / 2) * (ascPochhammer ℚ k).eval (-(n : ℚ)) /
      ((ascPochhammer ℚ k).eval 2 * (k.factorial : ℚ)) =
    (Ring.choose (-(1 / 2) : ℚ) k * ((n + 1).choose (n - k) : ℚ)) / ((n : ℚ) + 1) := by
  rw [show (1 / 2 : ℚ) = -(-(1 / 2)) by ring, asc_neg, asc_neg, Ring.choose_natCast, asc_two,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  have hk' : (k : ℚ) + 1 ≠ 0 := by positivity
  have hs : (-1 : ℚ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  field_simp
  linear_combination
    Ring.choose (-(1 / 2) : ℚ) k *
      ((n.choose k : ℕ) : ℚ) * ((n : ℚ) + 1) * hs +
    Ring.choose (-(1 / 2) : ℚ) k * choose_shift n k hk

private theorem hyp_vandermonde (n : ℕ) :
    hyp n = Ring.choose ((n : ℚ) + 1 / 2) n / ((n : ℚ) + 1) := by
  unfold hyp
  have he : (n : ℚ) + 1 / 2 = -(1 / 2) + ((n + 1 : ℕ) : ℚ) := by push_cast; ring
  rw [he, Ring.add_choose_eq n (Commute.all _ _), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [Ring.choose_natCast]
  exact normalize_term n k (Nat.le_of_lt_succ (mem_range.mp hk))

private theorem half_factorial (n : ℕ) :
    (4 : ℚ) ^ n * (ascPochhammer ℚ n).eval (3 / 2) =
      ((2 * n + 1).factorial : ℚ) / (n.factorial : ℚ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, ascPochhammer_succ_eval, show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega,
      Nat.factorial_succ ((2 * n + 1) + 1), Nat.factorial_succ (2 * n + 1),
      Nat.factorial_succ n]
    rw [mul_mul_mul_comm, ih]
    push_cast
    field_simp
    ring

private theorem ascending_half (n : ℕ) :
    (n.factorial : ℚ) * Ring.choose ((n : ℚ) + 1 / 2) n = (ascPochhammer ℚ n).eval (3 / 2) := by
  rw [← ascPochhammer_smeval_eq_eval, ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Ring.multichoose_eq, nsmul_eq_mul]
  congr 2
  ring

private theorem solution : type_of% @OMA.S_oeis_a001700.main := by
  intro n
  rw [hyp_vandermonde]
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  have hchoose := congrArg (fun k : ℕ => (k : ℚ))
    (Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * n + 1 by omega))
  rw [show 2 * n + 1 - (n + 1) = n by omega, Nat.factorial_succ n] at hchoose
  push_cast at hchoose
  have h := calc
    4 ^ n * ((n.factorial : ℚ) * Ring.choose ((n : ℚ) + 1 / 2) n) =
        4 ^ n * (ascPochhammer ℚ n).eval (3 / 2) := by rw [ascending_half]
    _ = ((2 * n + 1).factorial : ℚ) / n.factorial := half_factorial n
  field_simp at h ⊢
  apply mul_left_cancel₀ (pow_ne_zero 2 hf)
  linear_combination hchoose - h

end HalfIntegerVandermonde

theorem OMA.solution : type_of% @OMA.S_oeis_a001700.main := HalfIntegerVandermonde.solution
