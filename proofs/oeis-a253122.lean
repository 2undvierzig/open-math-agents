import OMAStatements.S_oeis_a253122
import Mathlib

namespace BinaryMedianParity

open OMA.S_oeis_a253122 PowerSeries

private abbrev Counts := ℤ × ℤ × ℤ × ℤ

private def signed (n : ℕ) (x y : Bool) : ℤ :=
  (completions n x y false : ℤ) - completions n x y true

private def vec (n : ℕ) : Counts :=
  (signed n false false, signed n false true, signed n true false, signed n true true)

private def advance (c : Counts) : Counts :=
  (c.1 + c.2.1, c.2.2.1 - c.2.2.2, c.1 - c.2.1, -c.2.2.1 - c.2.2.2)

private def double (c : Counts) : Counts :=
  (2 * c.1, 2 * c.2.1, 2 * c.2.2.1, 2 * c.2.2.2)

private lemma vec_succ (n : ℕ) : vec (n + 1) = advance (vec n) := by
  simp [vec, signed, advance, completions, median]
  omega

private lemma advance_double (c : Counts) : advance (double c) = double (advance c) := by
  simp [advance, double]
  omega

private lemma vec_two (n : ℕ) : vec (n + 2) = double (vec n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change vec ((n + 2) + 1) = double (vec (n + 1))
    rw [vec_succ (n + 2), ih, vec_succ n, advance_double]

private def imbalance (n : ℕ) : ℤ :=
  let c := vec n
  c.1 + c.2.1 + c.2.2.1 + c.2.2.2

private lemma imbalance_two (n : ℕ) : imbalance (n + 2) = 2 * imbalance n := by
  unfold imbalance
  rw [vec_two]
  simp only [double]
  ring

private lemma imbalance_parity (k : ℕ) :
    imbalance (2 * k) = 4 * 2 ^ k ∧ imbalance (2 * k + 1) = 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    constructor
    · rw [show 2 * (k + 1) = 2 * k + 2 by omega, imbalance_two, ih.1, pow_succ]
      ring
    · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, imbalance_two, ih.2, mul_zero]

private lemma unsigned (n : ℕ) (x y : Bool) :
    completions n x y false + completions n x y true = 2 ^ n := by
  induction n generalizing x y with
  | zero => simp [completions]
  | succ n ih =>
    have h00 := ih false false
    have h01 := ih false true
    have h10 := ih true false
    have h11 := ih true true
    cases x <;> cases y <;> simp [completions, median, pow_succ] <;> omega

private lemma add_imbalance (n : ℕ) (hn : 0 < n) :
    2 * (a n : ℤ) = 4 * 2 ^ n + imbalance n := by
  simp only [a, if_neg hn.ne', countedWords, Nat.cast_add, imbalance, vec, signed]
  have h00 : (completions n false false false : ℤ) + completions n false false true = 2 ^ n := by
    exact_mod_cast unsigned n false false
  have h01 : (completions n false true false : ℤ) + completions n false true true = 2 ^ n := by
    exact_mod_cast unsigned n false true
  have h10 : (completions n true false false : ℤ) + completions n true false true = 2 ^ n := by
    exact_mod_cast unsigned n true false
  have h11 : (completions n true true false : ℤ) + completions n true true true = 2 ^ n := by
    exact_mod_cast unsigned n true true
  omega

private lemma closed (n : ℕ) (hn : 0 < n) :
    (a n : ℤ) = 2 ^ (n + 1) + if n % 2 = 0 then 2 ^ (n / 2 + 1) else 0 := by
  have h := add_imbalance n hn
  have hc := imbalance_parity (n / 2)
  by_cases hp : n % 2 = 0
  · have heq : n = 2 * (n / 2) := by omega
    have hd : imbalance n = 4 * 2 ^ (n / 2) := by rw [← heq] at hc; exact hc.1
    simp only [if_pos hp, pow_succ, hd] at h ⊢
    omega
  · have heq : 2 * (n / 2) + 1 = n := by omega
    rw [heq] at hc
    simp only [if_neg hp, pow_succ, hc.2, add_zero] at h ⊢
    omega

private lemma second (n : ℕ) (hn : 0 < n) :
    (a (n + 2) : ℤ) = 2 * a n + 2 ^ (n + 2) := by
  rw [closed (n + 2) (by omega), closed n hn]
  have hm : (n + 2) % 2 = n % 2 := by omega
  have hd : (n + 2) / 2 = n / 2 + 1 := by omega
  rw [hm, hd]
  simp only [show n + 2 + 1 = n + 1 + 2 by omega, pow_add]
  split_ifs <;> ring

private lemma recurrence (n : ℕ) :
    (a (n + 4) : ℤ) - 2 * a (n + 3) - 2 * a (n + 2) + 4 * a (n + 1) = 0 := by
  have h2 := second (n + 2) (by omega)
  have h1 := second (n + 1) (by omega)
  rw [show n + 2 + 2 = n + 4 by omega] at h2
  rw [show n + 1 + 2 = n + 3 by omega] at h1
  rw [h2, h1, show n + 4 = n + 3 + 1 by omega, pow_succ]
  ring

private lemma v0 : a 0 = 0 := by decide
private lemma v1 : a 1 = 4 := by decide
private lemma v2 : a 2 = 12 := by decide
private lemma v3 : a 3 = 16 := by decide

private lemma gf :
    ((1 - 2 * X) * (1 - 2 * X ^ 2) * PowerSeries.mk (fun n => (a n : ℤ)) : PowerSeries ℤ) =
      4 * X * (1 + X - 4 * X ^ 2) := by
  let F : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
  change _ * F = _
  have hmul : (1 - 2 * X) * (1 - 2 * X ^ 2) * F =
      F - C 2 * (X ^ 1 * F) - C 2 * (X ^ 2 * F) + C 4 * (X ^ 3 * F) := by
    simp only [map_ofNat]
    ring
  have hnum : (4 * X * (1 + X - 4 * X ^ 2) : PowerSeries ℤ) =
      C 4 * X ^ 1 + C 4 * X ^ 2 - C 16 * X ^ 3 := by
    simp only [map_ofNat]
    ring
  rw [hmul, hnum]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, F, coeff_mk]
  by_cases hn : 4 ≤ n
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
    simp only [if_pos (show 1 ≤ j + 4 by omega), if_pos (show 2 ≤ j + 4 by omega),
      if_pos (show 3 ≤ j + 4 by omega), if_neg (show j + 4 ≠ 1 by omega),
      if_neg (show j + 4 ≠ 2 by omega), if_neg (show j + 4 ≠ 3 by omega),
      mul_zero, sub_zero, add_zero, show j + 4 - 1 = j + 3 by omega,
      show j + 4 - 2 = j + 2 by omega, show j + 4 - 3 = j + 1 by omega]
    exact recurrence j
  · interval_cases n <;> norm_num [v0, v1, v2, v3]

theorem proof : type_of% @OMA.S_oeis_a253122.main := by
  refine ⟨gf, ?_, ?_⟩
  · intro n hn he
    have h := closed n hn
    simp only [if_pos he] at h
    exact_mod_cast h.trans (add_comm _ _)
  · intro n hn he
    have h := closed n hn
    simp only [if_neg (by omega : n % 2 ≠ 0), add_zero] at h
    exact_mod_cast h

end BinaryMedianParity

theorem OMA.solution : type_of% @OMA.S_oeis_a253122.main := BinaryMedianParity.proof
