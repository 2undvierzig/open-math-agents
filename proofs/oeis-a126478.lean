import OMAStatements.S_oeis_a126478

namespace OMA.A126478Proof

open OMA.S_oeis_a126478 Finset PowerSeries

private abbrev Digit := Fin 10

private abbrev cons {n : ℕ} (u : Digit) (w : Fin n → Digit) : Fin (n + 1) → Digit :=
  @Fin.cons n (fun _ ↦ Digit) u w

private def Path {n : ℕ} (u : Digit) (w : Fin n → Digit) : Prop :=
  ∀ i : Fin n, close (cons u w i.castSucc) (cons u w i.succ)

private instance {n : ℕ} (u : Digit) (w : Fin n → Digit) : Decidable (Path u w) := by
  unfold Path
  infer_instance

private theorem path_cons {n : ℕ} (u v : Digit) (w : Fin n → Digit) :
    Path u (cons v w) ↔ close u v ∧ Path v w := by
  unfold Path
  rw [Fin.forall_fin_succ]
  have hcast (i : Fin n) : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
  simp only [Fin.castSucc_zero, cons, Fin.cons_zero, Fin.cons_succ, hcast]

private def valid (n : ℕ) (w : Fin n → Digit) : Prop :=
  ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → close (w i) (w j)

private instance (n : ℕ) (w : Fin n → Digit) : Decidable (valid n w) := by
  unfold valid
  infer_instance

private theorem path_valid {n : ℕ} (u : Digit) (w : Fin n → Digit) :
    Path u w ↔ valid (n + 1) (cons u w) := by
  unfold Path valid
  constructor
  · intro h i j hij
    let t : Fin n := ⟨i.val, by have := j.isLt; omega⟩
    have hi : t.castSucc = i := Fin.ext rfl
    have hj : t.succ = j := Fin.ext hij.symm
    simpa only [hi, hj] using h t
  · intro h i
    exact h i.castSucc i.succ rfl

private def advance (f : Digit → ℤ) (u : Digit) : ℤ :=
  ∑ v : Digit, if close u v then f v else 0

private def countFrom : ℕ → Digit → ℤ
  | 0, _ => 1
  | n + 1, u => advance (countFrom n) u

private theorem path_count (n : ℕ) (u : Digit) :
    (∑ w : Fin n → Digit, (if Path u w then 1 else 0 : ℤ)) = countFrom n u := by
  induction n generalizing u with
  | zero => simp [Path, countFrom]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ Digit)
    have hs :
        (∑ w : Fin (n + 1) → Digit, (if Path u w then 1 else 0 : ℤ)) =
          ∑ p : Digit × (Fin n → Digit), (if Path u (cons p.1 p.2) then 1 else 0 : ℤ) :=
      (Fintype.sum_equiv e _ _ fun p ↦ rfl).symm
    rw [hs, Fintype.sum_prod_type, countFrom, advance]
    apply sum_congr rfl
    intro v _
    simp only [path_cons]
    by_cases h : close u v
    · simpa only [h, true_and, if_true] using ih v
    · simp only [h, false_and, if_false, sum_const_zero]

private theorem count_total (n : ℕ) : (a (n + 1) : ℤ) = ∑ u : Digit, countFrom n u := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ Digit)
  have hs :
      (∑ w : Fin (n + 1) → Digit, (if valid (n + 1) w then 1 else 0 : ℤ)) =
        ∑ p : Digit × (Fin n → Digit), (if Path p.1 p.2 then 1 else 0 : ℤ) := by
    symm
    apply Fintype.sum_equiv e
    intro p
    simp only [path_valid]
    rfl
  rw [Fintype.sum_prod_type] at hs
  simp_rw [path_count] at hs
  rw [← hs, a]
  exact (Finset.sum_boole _ _).symm

private theorem count_relation (n : ℕ) (u : Digit) :
    countFrom (n + 4) u = 7 * countFrom (n + 3) u - 4 * countFrom (n + 2) u -
      10 * countFrom (n + 1) u + 6 * countFrom n u := by
  induction n generalizing u with
  | zero => fin_cases u <;> decide +kernel
  | succ n ih =>
    change advance (countFrom (n + 4)) u = 7 * advance (countFrom (n + 3)) u -
      4 * advance (countFrom (n + 2)) u - 10 * advance (countFrom (n + 1)) u + 6 * advance (countFrom n) u
    simp only [advance, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    split_ifs
    · exact ih v
    · ring

private theorem initial :
    a 0 = 1 ∧ (a 1 : ℤ) = 10 ∧ (a 2 : ℤ) = 58 ∧ (a 3 : ℤ) = 350 ∧ (a 4 : ℤ) = 2130 := by
  rw [count_total 0, count_total 1, count_total 2, count_total 3]
  decide +kernel

private theorem recurrence (n : ℕ) (hn : 4 < n) :
    (a n : ℤ) = 7 * a (n - 1) - 4 * a (n - 2) - 10 * a (n - 3) + 6 * a (n - 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  rw [show k + 5 - 1 = (k + 3) + 1 by omega, show k + 5 - 2 = (k + 2) + 1 by omega,
    show k + 5 - 3 = (k + 1) + 1 by omega, show k + 5 - 4 = k + 1 by omega]
  rw [count_total (k + 4), count_total (k + 3), count_total (k + 2), count_total (k + 1), count_total k]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun u _ ↦ count_relation k u)

private theorem genfun :
    (PowerSeries.mk (fun n => (a n : ℚ)) * (1 - 7 * X + 4 * X ^ 2 + 10 * X ^ 3 - 6 * X ^ 4) =
      1 + 3 * X - 8 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4) := by
  let F : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
  change F * _ = _
  have lhs : F * (1 - 7 * X + 4 * X ^ 2 + 10 * X ^ 3 - 6 * X ^ 4) =
      F - C 7 * (X ^ 1 * F) + C 4 * (X ^ 2 * F) + C 10 * (X ^ 3 * F) - C 6 * (X ^ 4 * F) := by
    simp only [map_ofNat]
    ring
  have rhs : (1 + 3 * X - 8 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 : PowerSeries ℚ) =
      1 + C 3 * X ^ 1 - C 8 * X ^ 2 - C 6 * X ^ 3 + C 6 * X ^ 4 := by
    simp only [map_ofNat, pow_one]
  rw [lhs, rhs]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_one, F, coeff_mk]
  by_cases hn : 4 < n
  · simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega),
      mul_zero, sub_zero, add_zero]
    have h : (a n : ℚ) = 7 * a (n - 1) - 4 * a (n - 2) - 10 * a (n - 3) + 6 * a (n - 4) := by
      exact_mod_cast recurrence n hn
    linarith
  · obtain ⟨h0, h1, h2, h3, h4⟩ := initial
    have v1 : a 1 = 10 := by exact_mod_cast h1
    have v2 : a 2 = 58 := by exact_mod_cast h2
    have v3 : a 3 = 350 := by exact_mod_cast h3
    have v4 : a 4 = 2130 := by exact_mod_cast h4
    interval_cases n <;> norm_num [h0, v1, v2, v3, v4]

theorem result : type_of% @OMA.S_oeis_a126478.main := ⟨genfun, recurrence⟩

end OMA.A126478Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a126478.main := OMA.A126478Proof.result
