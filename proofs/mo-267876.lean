import OMAStatements.S_mo_267876

open scoped BigOperators

namespace DistanceDifferenceVectors

private theorem abs_sub_sq (a b : ℝ) :
    (|a| - |b|) ^ 2 = min ((a - b) ^ 2) ((a + b) ^ 2) := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, min_eq_left]
    nlinarith [mul_nonneg ha hb]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, sub_neg_eq_add, min_eq_right]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hb]
  · rw [abs_of_nonpos ha, abs_of_nonneg hb, min_eq_right]
    · ring
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hb]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, min_eq_left]
    · ring
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos ha hb]

/-- Reduction to the minimum of two centered quadratic energies.
The Laplacian-spread bound implies the hypothesis for every finite graph. -/
private theorem of_lowerBound (n : ℕ) (f g : Fin n → ℝ)
    (hf : (∑ i, f i) = 0) (hg : (∑ i, g i) = 0) (hdot : 0 ≤ ∑ i, f i * g i)
    (lowerBound : ∀ u v : Fin n → ℝ, (∑ i, u i) = 0 → (∑ i, v i) = 0 →
      min (∑ i, u i ^ 2) (∑ i, v i ^ 2) ≤
        ∑ e ∈ (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)),
          min ((u e.1 - u e.2) ^ 2) ((v e.1 - v e.2) ^ 2)) :
    (∑ i, (f i - g i) ^ 2) ≤
      ∑ e ∈ (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)),
        (|f e.1 - f e.2| - |g e.1 - g e.2|) ^ 2 := by
  let u : Fin n → ℝ := fun i => f i - g i
  let v : Fin n → ℝ := fun i => f i + g i
  have hu : (∑ i, u i) = 0 := by simp [u, Finset.sum_sub_distrib, hf, hg]
  have hv : (∑ i, v i) = 0 := by simp [v, Finset.sum_add_distrib, hf, hg]
  have hnorm : (∑ i, u i ^ 2) ≤ ∑ i, v i ^ 2 := by
    have hdiff : (∑ i, v i ^ 2) - ∑ i, u i ^ 2 = 4 * ∑ i, f i * g i := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [u, v]
      ring
    linarith
  convert lowerBound u v hu hv using 1
  · rw [min_eq_left hnorm]
  · apply Finset.sum_congr rfl
    intro e _
    rw [abs_sub_sq]
    congr 2 <;> dsimp [u, v] <;> ring

private theorem double_mul {n : ℕ} (p q : Fin n → ℝ) :
    (∑ i, ∑ j, p i * q j) = (∑ i, p i) * (∑ j, q j) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

private theorem double_of_upper {n : ℕ} (Q : Fin n → Fin n → ℝ)
    (hcomm : ∀ i j, Q i j = Q j i) (hdiag : ∀ i, Q i i = 0) :
    (∑ i, ∑ j, Q i j) =
      2 * ∑ e ∈ (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)), Q e.1 e.2 := by
  let L : Fin n × Fin n → ℝ := fun e => if e.1 < e.2 then Q e.1 e.2 else 0
  let R : Fin n × Fin n → ℝ := fun e => if e.2 < e.1 then Q e.1 e.2 else 0
  have hsplit (e : Fin n × Fin n) : Q e.1 e.2 = L e + R e := by
    rcases lt_trichotomy e.1 e.2 with h | h | h
    · simp [L, R, h, not_lt_of_gt h]
    · simp [L, R, h, hdiag]
    · simp [L, R, h, not_lt_of_gt h]
  have hflip : (∑ e, R e) = ∑ e, L e := by
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n)) R]
    apply Finset.sum_congr rfl
    intro e _
    change (if e.1 < e.2 then Q e.2 e.1 else 0) =
      if e.1 < e.2 then Q e.1 e.2 else 0
    rw [hcomm e.2 e.1]
  calc
    (∑ i, ∑ j, Q i j) = (∑ e : Fin n × Fin n, Q e.1 e.2) :=
      (Fintype.sum_prod_type (fun e : Fin n × Fin n => Q e.1 e.2)).symm
    _ = ∑ e, (L e + R e) := Finset.sum_congr rfl
      (fun e _ => hsplit e)
    _ = 2 * ∑ e, L e := by rw [Finset.sum_add_distrib, hflip, two_mul]
    _ = _ := by rw [Finset.sum_filter]

private def degreeWeight {n : ℕ} (A : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k, A i k

private def sharedWeight {n : ℕ} (A : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k, A i k * A j k

/-- Expanding the square of each coordinate of the weighted Laplacian gives
an energy with positive and negative contributions. -/
private theorem laplacian_sq {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, A i j = A j i) (z : Fin n → ℝ) :
    2 * (∑ i, (∑ j, A i j * (z i - z j)) ^ 2) =
      ∑ i, ∑ j, (A i j * (degreeWeight A i + degreeWeight A j) -
        sharedWeight A i j) * (z i - z j) ^ 2 := by
  let Q : Fin n → Fin n → ℝ := fun i j => (z i - z j) ^ 2
  have hfirst : (∑ i, ∑ j, ∑ k, A i k * (A i j * Q i j)) =
      ∑ i, ∑ j, degreeWeight A i * (A i j * Q i j) := by
    simp only [degreeWeight, Finset.sum_mul]
  have hsecond : (∑ i, ∑ j, ∑ k, A i j * (A i k * Q i k)) =
      ∑ i, ∑ j, degreeWeight A j * (A i j * Q i j) := by
    calc
      (∑ i, ∑ j, ∑ k, A i j * (A i k * Q i k)) =
          ∑ i, ∑ j, ∑ k, A i k * (A i j * Q i j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, degreeWeight A i * (A i j * Q i j) := hfirst
      _ = ∑ i, ∑ j, degreeWeight A j * (A i j * Q i j) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hA j i]
        dsimp [Q]
        ring
  have hthird : (∑ i, ∑ j, ∑ k, (A i j * A i k) * Q j k) =
      ∑ i, ∑ j, sharedWeight A i j * Q i j := by
    calc
      (∑ i, ∑ j, ∑ k, (A i j * A i k) * Q j k) =
          ∑ j, ∑ i, ∑ k, (A i j * A i k) * Q j k := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, (A i j * A i k) * Q j k := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
      _ = ∑ j, ∑ k, sharedWeight A j k * Q j k := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        rw [sharedWeight, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [hA i j, hA i k]
  have hrow (i : Fin n) :
      2 * (∑ j, A i j * (z i - z j)) ^ 2 =
        (∑ j, ∑ k, A i k * (A i j * Q i j)) +
        (∑ j, ∑ k, A i j * (A i k * Q i k)) -
        (∑ j, ∑ k, (A i j * A i k) * Q j k) := by
    rw [pow_two, ← double_mul (fun j => A i j * (z i - z j)) (fun j => A i j * (z i - z j))]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    dsimp [Q]
    ring
  calc
    _ = ∑ i, 2 * (∑ j, A i j * (z i - z j)) ^ 2 := by rw [Finset.mul_sum]
    _ = (∑ i, ∑ j, ∑ k, A i k * (A i j * Q i j)) +
        (∑ i, ∑ j, ∑ k, A i j * (A i k * Q i k)) -
        (∑ i, ∑ j, ∑ k, (A i j * A i k) * Q j k) := by
      simp only [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = _ := by
      rw [hfirst, hsecond, hthird]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change _ = (_ - _) * Q i j
      ring

private noncomputable def twoStep {n : ℕ} (A : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if A i j = 0 ∧ 0 < sharedWeight A i j then 1 else 0

private theorem twoStep_bound_no_dominating {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, A i j = A j i) (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hnondom : ∀ i j, A i j = 1 → ∃ k, A i k = 0 ∧ A j k = 0)
    (z : Fin n → ℝ) :
    (∑ i, ∑ j, twoStep A i j * (z i - z j) ^ 2) ≤
      ((n : ℝ) - 1) * (∑ i, ∑ j, A i j * (z i - z j) ^ 2) := by
  classical
  have nonneg (i j : Fin n) : 0 ≤ A i j := by
    rcases binary i j with h | h <;> simp [h]
  have hcoef (i j : Fin n) :
      twoStep A i j ≤
        ((n : ℝ) - 1) * A i j -
          (A i j * (degreeWeight A i + degreeWeight A j) - sharedWeight A i j) := by
    rcases binary i j with hzero | hone
    · simp only [hzero, mul_zero, zero_mul, zero_sub, neg_neg, twoStep, true_and]
      by_cases hpos : 0 < sharedWeight A i j
      · rw [if_pos hpos]
        have hcommon : ∃ k, A i k * A j k = 1 := by
          by_contra! hn
          have hz (k : Fin n) : A i k * A j k = 0 := by
            rcases binary i k with hi | hi <;> rcases binary j k with hj | hj <;>
              norm_num [hi, hj]
            exact False.elim (hn k (by simp [hi, hj]))
          simp only [sharedWeight, hz, Finset.sum_const_zero, lt_self_iff_false] at hpos
        obtain ⟨k, hk⟩ := hcommon
        rw [← hk, sharedWeight]
        exact Finset.single_le_sum (fun l _ => mul_nonneg (nonneg i l) (nonneg j l))
          (Finset.mem_univ k)
      · rw [if_neg hpos, sharedWeight]
        exact Finset.sum_nonneg (fun l _ => mul_nonneg (nonneg i l) (nonneg j l))
    · have hunion : degreeWeight A i + degreeWeight A j - sharedWeight A i j ≤ (n : ℝ) - 1 := by
        obtain ⟨k, hik, hjk⟩ := hnondom i j hone
        calc
          degreeWeight A i + degreeWeight A j - sharedWeight A i j =
              ∑ l, (A i l + A j l - A i l * A j l) := by
            simp only [degreeWeight, sharedWeight, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ ≤ ∑ l : Fin n, ((1 : ℝ) - if l = k then 1 else 0) := by
            apply Finset.sum_le_sum
            intro l _
            by_cases hl : l = k
            · simp [hl, hik, hjk]
            · rcases binary i l with hi | hi <;> rcases binary j l with hj | hj <;>
                norm_num [hl, hi, hj]
          _ = _ := by simp [Finset.sum_sub_distrib]
      simp only [twoStep, hone, one_ne_zero, false_and, if_false, mul_one, one_mul]
      linarith
  have hLap := laplacian_sq A hA z
  calc
    _ ≤ ∑ i, ∑ j, (((n : ℝ) - 1) * A i j -
        (A i j * (degreeWeight A i + degreeWeight A j) -
          sharedWeight A i j)) * (z i - z j) ^ 2 :=
      Finset.sum_le_sum (fun i _ =>
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hcoef i j) (sq_nonneg _)))
    _ = ((n : ℝ) - 1) * (∑ i, ∑ j, A i j * (z i - z j) ^ 2) -
        2 * (∑ i, (∑ j, A i j * (z i - z j)) ^ 2) := by
      rw [hLap]
      simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := sub_le_self _ (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _))

private theorem weighted_square_bound {m l A U C : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hA : 0 ≤ A) (hvariance : U ^ 2 ≤ m * A) :
    l * C ^ 2 ≤ (m + l) * (l * A + (U + C) ^ 2) := by
  by_cases hm0 : m = 0
  · subst m
    have hU : U = 0 := by nlinarith [sq_nonneg U]
    simp only [hU, zero_add]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hl hA)) hl
  have hmpos := lt_of_le_of_ne hm (Ne.symm hm0)
  have hK : 0 ≤ m + l := by linarith
  apply (mul_le_mul_iff_right₀ hmpos).mp
  calc
    m * (l * C ^ 2) ≤
        m * (l * C ^ 2) + (m + l) * l * (m * A - U ^ 2) + ((m + l) * U + m * C) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _) |>.trans' (
        le_add_of_nonneg_right (mul_nonneg (mul_nonneg hK hl) (sub_nonneg.mpr hvariance)))
    _ = m * ((m + l) * (l * A + (U + C) ^ 2)) := by ring

/-- The scalar estimate for the subgraph induced by the edges incident to
a dominating pair. Using the translated sum of squares avoids dividing by
the number of common neighbors, which may be zero. -/
private theorem dominating_pair_algebra
    {m l h A B U T Q S L : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (ha0 : 0 ≤ A) (hb0 : 0 ≤ B) (hA : U ^ 2 ≤ m * A) (hB : T ^ 2 ≤ l * B)
    (hQ : 0 ≤ Q) (hShift : 0 ≤ Q + 2 * L * S + h * L ^ 2) :
    0 ≤ l * A + m * B + (U + S - L) ^ 2 + (T + S + (h + 1) * L) ^ 2 +
      (h + m + l + 2) * Q - S ^ 2 + (h * m - 1) * L ^ 2 + 2 * (m + 1) * L * S := by
  by_cases hK0 : m + l = 0
  · have hm0 : m = 0 := by linarith
    have hl0 : l = 0 := by linarith
    have hU : U = 0 := by nlinarith [sq_nonneg U]
    have hT : T = 0 := by nlinarith [sq_nonneg T]
    subst m l U T
    nlinarith [sq_nonneg (S + (h + 1) * L), mul_nonneg (show 0 ≤ h + 2 by linarith) hQ]
  have hK := lt_of_le_of_ne (add_nonneg hm hl) (Ne.symm hK0)
  have hN : 0 ≤ h + m + l + 2 := by linarith
  have ha := weighted_square_bound (C := S - L) hm hl ha0 hA
  have hb := weighted_square_bound (C := S + (h + 1) * L) hl hm hb0 hB
  have hr := mul_nonneg hN (add_nonneg (mul_nonneg hl hQ) (mul_nonneg hm hShift))
  apply (mul_nonneg_iff_of_pos_left hK).mp
  have identity :
      (m + l) * (l * A + m * B + (U + S - L) ^ 2 + (T + S + (h + 1) * L) ^ 2 +
        (h + m + l + 2) * Q - S ^ 2 + (h * m - 1) * L ^ 2 + 2 * (m + 1) * L * S) =
      ((m + l) * (l * A + (U + (S - L)) ^ 2) - l * (S - L) ^ 2) +
      ((l + m) * (m * B + (T + (S + (h + 1) * L)) ^ 2) -
        m * (S + (h + 1) * L) ^ 2) +
      (h + m + l + 2) * (l * Q + m * (Q + 2 * L * S + h * L ^ 2)) := by ring
  rw [identity]
  exact add_nonneg (add_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)) hr

private theorem variance_identity {n : ℕ} (s : Finset (Fin n)) (z : Fin n → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, (z i - z j) ^ 2) =
      2 * (s.card : ℝ) * (∑ i ∈ s, z i ^ 2) - 2 * (∑ i ∈ s, z i) ^ 2 := by
  have expand (i j : Fin n) : (z i - z j) ^ 2 =
      z i ^ 2 + z j ^ 2 - (2 * z i) * z j := by ring
  simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ i ∈ s, ∑ _j ∈ s, z i ^ 2) =
      (s.card : ℝ) * ∑ i ∈ s, z i ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have h2 : (∑ _i ∈ s, ∑ j ∈ s, z j ^ 2) =
      (s.card : ℝ) * ∑ i ∈ s, z i ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
  have h3 : (∑ i ∈ s, ∑ j ∈ s, (2 * z i) * z j) = 2 * (∑ i ∈ s, z i) ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [h1, h2, h3]
  ring

private def radiusTwo {n : ℕ} (A : Fin n → Fin n → ℝ) (i : Fin n) : Prop :=
  ∀ j, i ≠ j → A i j = 1 ∨ 0 < sharedWeight A i j

private noncomputable def badVertices {n : ℕ} (A : Fin n → Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => ¬ radiusTwo A i

/-- Count the vertices whose incident pairs all lie within distance two.
The two-step energy estimate turns the complete-graph variance identity
into a lower bound for the original graph energy. -/
private theorem energy_from_radius {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, A i j = A j i) (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    (z : Fin n → ℝ) (hz : (∑ i, z i) = 0)
    (stepBound : (∑ i, ∑ j, twoStep A i j * (z i - z j) ^ 2) ≤
      ((n : ℝ) - 1) * (∑ i, ∑ j, A i j * (z i - z j) ^ 2)) :
    2 * ((n : ℝ) - (badVertices A).card) *
      (∑ i, z i ^ 2) ≤ (n : ℝ) * (∑ i, ∑ j, A i j * (z i - z j) ^ 2) := by
  classical
  let bad := badVertices A
  change 2 * ((n : ℝ) - bad.card) * _ ≤ _
  have hshared (i j : Fin n) : sharedWeight A i j = sharedWeight A j i := by
    unfold sharedWeight
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  have hstep_sym (i j : Fin n) : twoStep A i j = twoStep A j i := by
    rw [twoStep, twoStep, hA i j, hshared i j]
  have hcoef (i j : Fin n) (hij : i ≠ j) :
      1 ≤ A i j + twoStep A i j + (if i ∈ bad ∧ j ∈ bad then 1 else 0) := by
    have hgood (u v : Fin n) (hn : u ≠ v) (hu : radiusTwo A u) :
        1 ≤ A u v + twoStep A u v := by
      rcases hu v hn with hd | hs
      · simp [twoStep, hd]
      · rcases binary u v with he | he <;> simp [twoStep, he, hs]
    have hnon : 0 ≤ A i j + twoStep A i j := by
      by_cases hp : 0 < sharedWeight A i j <;>
        rcases binary i j with h | h <;> simp [twoStep, h, hp]
    by_cases hi : i ∈ bad
    · by_cases hj : j ∈ bad
      · simp [hi, hj, hnon]
      · have hg : radiusTwo A j := by simpa [bad, badVertices] using hj
        have hab := hgood j i hij.symm hg
        simpa [hi, hj, ← hA i j, ← hstep_sym i j] using hab
    · have hg : radiusTwo A i := by simpa [bad, badVertices] using hi
      simpa [hi] using hgood i j hij hg
  have hpoint (i j : Fin n) :
      (z i - z j) ^ 2 ≤ A i j * (z i - z j) ^ 2 +
        twoStep A i j * (z i - z j) ^ 2 +
        (if i ∈ bad ∧ j ∈ bad then (z i - z j) ^ 2 else 0) := by
    by_cases hij : i = j
    · subst j
      simp
    · have hm := mul_le_mul_of_nonneg_right (hcoef i j hij) (sq_nonneg (z i - z j))
      by_cases hb : i ∈ bad ∧ j ∈ bad
      · simpa [hb, add_mul] using hm
      · simpa [hb, add_mul] using hm
  have hbadSum :
      (∑ i, ∑ j, if i ∈ bad ∧ j ∈ bad then (z i - z j) ^ 2 else 0) =
        ∑ i ∈ bad, ∑ j ∈ bad, (z i - z j) ^ 2 := by
    have sum_if (f : Fin n → ℝ) : (∑ i, if i ∈ bad then f i else 0) =
        ∑ i ∈ bad, f i := by
      have hb : Finset.univ.filter (· ∈ bad) = bad := by ext i; simp
      rw [← Finset.sum_filter (s := Finset.univ) (p := (· ∈ bad)) f, hb]
    calc
      _ = ∑ i, if i ∈ bad then ∑ j ∈ bad, (z i - z j) ^ 2 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ bad <;> simp [hi, sum_if]
      _ = _ := sum_if _
  have hbadUpper : (∑ i ∈ bad, ∑ j ∈ bad, (z i - z j) ^ 2) ≤
      2 * (bad.card : ℝ) * ∑ i, z i ^ 2 := by
    rw [variance_identity]
    have hmono : (∑ i ∈ bad, z i ^ 2) ≤ ∑ i, z i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg (z i))
    have hc : 0 ≤ (bad.card : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hmono (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc),
      sq_nonneg (∑ i ∈ bad, z i)]
  have whole := (variance_identity Finset.univ z)
  simp [hz] at whole
  have he := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ => hpoint i j))
  simp only [Finset.sum_add_distrib, hbadSum, whole] at he
  linarith

private def complement {n : ℕ} (A : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else 1 - A i j

private theorem shared_pos {n : ℕ} (A : Fin n → Fin n → ℝ)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    {i j k : Fin n} (hik : A i k = 1) (hjk : A j k = 1) :
    0 < sharedWeight A i j := by
  unfold sharedWeight
  have h := Finset.single_le_sum
    (s := (Finset.univ : Finset (Fin n))) (f := fun r => A i r * A j r)
    (fun r _ => by
      rcases binary i r with hi | hi <;> rcases binary j r with hj | hj <;> norm_num [hi, hj])
    (Finset.mem_univ k)
  simp only [hik, hjk, mul_one] at h
  linarith

private theorem complement_binary {n : ℕ} (A : Fin n → Fin n → ℝ)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) :
    ∀ i j, complement A i j = 0 ∨ complement A i j = 1 := by
  intro i j
  by_cases h : i = j
  · simp [complement, h]
  · rcases binary i j with hb | hb <;> simp [complement, h, hb]

private theorem complement_radius {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, A i j = A j i) (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    {i : Fin n} (hi : ¬ radiusTwo A i) : radiusTwo (complement A) i := by
  classical
  unfold radiusTwo at hi
  push Not at hi
  obtain ⟨j, hij, ha, hs⟩ := hi
  have hzero : A i j = 0 := (binary i j).resolve_right ha
  intro r hir
  rcases binary i r with h | h
  · exact Or.inl (by simp [complement, hir, h])
  · right
    have hrj : r ≠ j := by
      rintro rfl
      rw [hzero] at h
      norm_num at h
    have hjr : A j r = 0 := by
      apply (binary j r).resolve_right
      intro hjr
      exact (not_lt_of_ge hs) (shared_pos A binary h hjr)
    have hij' : complement A i j = 1 := by simp [complement, hij, hzero]
    have hrj' : complement A r j = 1 := by simp [complement, hrj, hA r j, hjr]
    exact shared_pos (complement A) (complement_binary A binary) hij' hrj'

private theorem card_bad_complement {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, A i j = A j i) (binary : ∀ i j, A i j = 0 ∨ A i j = 1) :
    (badVertices A).card + (badVertices (complement A)).card ≤ n := by
  classical
  have hd : Disjoint (badVertices A) (badVertices (complement A)) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hci
    simp only [badVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hi hci
    exact hci (complement_radius A hA binary hi)
  calc
    _ = (badVertices A ∪ badVertices (complement A)).card :=
      (Finset.card_union_of_disjoint hd).symm
    _ ≤ n := by simpa using Finset.card_le_univ (badVertices A ∪ badVertices (complement A))

private def graphEnergy {n : ℕ} (A : Fin n → Fin n → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * (z i - z j) ^ 2

private def TwoStepBound (n : ℕ) : Prop :=
  ∀ (A : Fin n → Fin n → ℝ), (∀ i j, A i j = A j i) →
    (∀ i j, A i j = 0 ∨ A i j = 1) → (∀ i, A i i = 0) →
    ∀ z, graphEnergy (twoStep A) z ≤ ((n : ℝ) - 1) * graphEnergy A z

private theorem minimum_energy_from_twoStep {n : ℕ} (hstep : TwoStepBound n)
    (u v : Fin n → ℝ) (hu : (∑ i, u i) = 0) (hv : (∑ i, v i) = 0) :
    min (∑ i, u i ^ 2) (∑ i, v i ^ 2) ≤
      ∑ e ∈ (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)),
        min ((u e.1 - u e.2) ^ 2) ((v e.1 - v e.2) ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let Q (i j : Fin n) : ℝ := min ((u i - u j) ^ 2) ((v i - v j) ^ 2)
  let m := min (∑ i, u i ^ 2) (∑ i, v i ^ 2)
  let A (i j : Fin n) : ℝ :=
    if i ≠ j ∧ (u i - u j) ^ 2 ≤ (v i - v j) ^ 2 then 1 else 0
  let C := complement A
  have flip (f : Fin n → ℝ) (i j : Fin n) : (f i - f j) ^ 2 = (f j - f i) ^ 2 := by ring
  have Asymm (i j : Fin n) : A i j = A j i := by
    simp only [A, flip u i j, flip v i j, ne_comm (a := i) (b := j)]
  have Abinary (i j : Fin n) : A i j = 0 ∨ A i j = 1 := by
    dsimp [A]
    split <;> simp
  have Adiag (i : Fin n) : A i i = 0 := by simp [A]
  have Csymm (i j : Fin n) : C i j = C j i := by
    simp only [C, complement, Asymm i j, eq_comm (a := i) (b := j)]
  have Cbinary := complement_binary A Abinary
  have Cdiag (i : Fin n) : C i i = 0 := by simp [C, complement]
  have left := energy_from_radius A Asymm Abinary u hu (hstep A Asymm Abinary Adiag u)
  have right := energy_from_radius C Csymm Cbinary v hv (hstep C Csymm Cbinary Cdiag v)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcard : ((badVertices A).card : ℝ) + (badVertices C).card ≤ n := by
    exact_mod_cast card_bad_complement A Asymm Abinary
  have hcA : 0 ≤ 2 * ((n : ℝ) - (badVertices A).card) := by
    have h : (badVertices A).card ≤ n := by simpa using Finset.card_le_univ (badVertices A)
    have h' : ((badVertices A).card : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have hcC : 0 ≤ 2 * ((n : ℝ) - (badVertices C).card) := by
    have h : (badVertices C).card ≤ n := by simpa using Finset.card_le_univ (badVertices C)
    have h' : ((badVertices C).card : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have hm : 0 ≤ m := le_min (Finset.sum_nonneg fun i _ => sq_nonneg (u i))
    (Finset.sum_nonneg fun i _ => sq_nonneg (v i))
  have L := (mul_le_mul_of_nonneg_left (min_le_left (∑ i, u i ^ 2) (∑ i, v i ^ 2)) hcA).trans left
  have R := (mul_le_mul_of_nonneg_left (min_le_right (∑ i, u i ^ 2) (∑ i, v i ^ 2)) hcC).trans right
  change _ * m ≤ (n : ℝ) * graphEnergy A u at L
  change _ * m ≤ (n : ℝ) * graphEnergy C v at R
  have hsum : graphEnergy A u + graphEnergy C v = ∑ i, ∑ j, Q i j := by
    unfold graphEnergy
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst j
      simp [Q]
    · by_cases hle : (u i - u j) ^ 2 ≤ (v i - v j) ^ 2
      · simp [A, C, complement, hij, hle, Q]
      · simp [A, C, complement, hij, hle, Q, min_eq_right (le_of_not_ge hle)]
  have hsym : ∀ i j, Q i j = Q j i := by
    intro i j
    simp only [Q, flip u i j, flip v i j]
  rw [double_of_upper Q hsym (by intro i; simp [Q])] at hsum
  change m ≤ ∑ e ∈ (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)), Q e.1 e.2
  apply (mul_le_mul_iff_right₀ hn').mp
  have hncard : 0 ≤ ((n : ℝ) - ((badVertices A).card : ℝ) - (badVertices C).card) * m :=
    mul_nonneg (by linarith) hm
  nlinarith [L, R, congrArg (fun x : ℝ => (n : ℝ) * x) hsum]

private def incidentTo {n : ℕ} (i j u v : Fin n) : Prop :=
  u = i ∨ u = j ∨ v = i ∨ v = j

private noncomputable def centerEdges {n : ℕ} (A : Fin n → Fin n → ℝ)
    (i j u v : Fin n) : ℝ := by
  classical
  exact if incidentTo i j u v then A u v else 0

private noncomputable def remainingEdges {n : ℕ} (A : Fin n → Fin n → ℝ)
    (i j u v : Fin n) : ℝ := by
  classical
  exact if incidentTo i j u v then 0 else A u v

private theorem remainingEdges_no_dominating {n : ℕ} (A : Fin n → Fin n → ℝ)
    (i j u v : Fin n) (_ : remainingEdges A i j u v = 1) :
    ∃ k, remainingEdges A i j u k = 0 ∧ remainingEdges A i j v k = 0 := by
  refine ⟨i, ?_, ?_⟩ <;> simp [remainingEdges, incidentTo]

private theorem energy_split_centers {n : ℕ} (A : Fin n → Fin n → ℝ) (i j : Fin n)
    (z : Fin n → ℝ) :
    graphEnergy A z = graphEnergy (centerEdges A i j) z + graphEnergy (remainingEdges A i j) z := by
  unfold graphEnergy
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : incidentTo i j u v <;> simp [centerEdges, remainingEdges, h]

private theorem exists_shared_of_pos {n : ℕ} (A : Fin n → Fin n → ℝ)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) {i j : Fin n}
    (h : 0 < sharedWeight A i j) : ∃ k, A i k = 1 ∧ A j k = 1 := by
  classical
  by_contra! hnone
  have hz (k : Fin n) : A i k * A j k = 0 := by
    rcases binary i k with hi | hi
    · simp [hi]
    · rcases binary j k with hj | hj
      · simp [hj]
      · exact False.elim (hnone k hi hj)
  simp [sharedWeight, hz] at h

private theorem centerEdges_binary {n : ℕ} {A : Fin n → Fin n → ℝ}
    (binary : ∀ u v, A u v = 0 ∨ A u v = 1) (i j u v : Fin n) :
    centerEdges A i j u v = 0 ∨ centerEdges A i j u v = 1 := by
  classical
  by_cases h : incidentTo i j u v <;> simp [centerEdges, h, binary]

private theorem remainingEdges_binary {n : ℕ} {A : Fin n → Fin n → ℝ}
    (binary : ∀ u v, A u v = 0 ∨ A u v = 1) (i j u v : Fin n) :
    remainingEdges A i j u v = 0 ∨ remainingEdges A i j u v = 1 := by
  classical
  by_cases h : incidentTo i j u v <;> simp [remainingEdges, h, binary]

private theorem twoStep_split_centers {n : ℕ} (A : Fin n → Fin n → ℝ)
    (symm : ∀ u v, A u v = A v u) (binary : ∀ u v, A u v = 0 ∨ A u v = 1)
    {i j : Fin n} (edge : A i j = 1) (dom : ∀ k, A i k = 1 ∨ A j k = 1)
    (z : Fin n → ℝ) :
    graphEnergy (twoStep A) z ≤ graphEnergy (twoStep (centerEdges A i j)) z +
      graphEnergy (twoStep (remainingEdges A i j)) z := by
  classical
  let X := centerEdges A i j
  let B := remainingEdges A i j
  have nonneg {C : Fin n → Fin n → ℝ} (u v : Fin n) : 0 ≤ twoStep C u v := by
    unfold twoStep
    split <;> norm_num
  have hxe (u v k : Fin n) (hx : A u k = 1) (hy : A v k = 1)
      (hu : incidentTo i j u k) (hv : incidentTo i j v k) :
      0 < sharedWeight X u v :=
    shared_pos X (centerEdges_binary binary i j) (k := k)
      (by simp [X, centerEdges, hu, hx]) (by simp [X, centerEdges, hv, hy])
  have cover (u v : Fin n) (hne : u ≠ v) (ha : A u v = 0)
      (hs : 0 < sharedWeight A u v) :
      (X u v = 0 ∧ 0 < sharedWeight X u v) ∨ (B u v = 0 ∧ 0 < sharedWeight B u v) := by
    have hzeroX : X u v = 0 := by simp [X, centerEdges, ha]
    have hzeroB : B u v = 0 := by simp [B, remainingEdges, ha]
    have edge' : A j i = 1 := by rw [symm j i, edge]
    have key (r : Fin n) (h : A i r = 0) : A r j = 1 := by
      rw [symm r j]
      exact (dom r).resolve_left (by simp [h])
    have key' (r : Fin n) (h : A j r = 0) : A r i = 1 := by
      rw [symm r i]
      exact (dom r).resolve_right (by simp [h])
    by_cases huv : incidentTo i j u v
    · left
      refine ⟨hzeroX, ?_⟩
      rcases huv with hi | hj | hi | hj
      · subst u
        exact hxe i v j edge (key v ha) (by simp [incidentTo]) (by simp [incidentTo])
      · subst u
        exact hxe j v i edge' (key' v ha) (by simp [incidentTo]) (by simp [incidentTo])
      · subst v
        exact hxe u i j (key u (by rw [symm i u, ha])) edge (by simp [incidentTo])
          (by simp [incidentTo])
      · subst v
        exact hxe u j i (key' u (by rw [symm j u, ha])) edge' (by simp [incidentTo])
          (by simp [incidentTo])
    · obtain ⟨k, huk, hvk⟩ := exists_shared_of_pos A binary hs
      by_cases hk : k = i ∨ k = j
      · exact Or.inl ⟨hzeroX, hxe u v k huk hvk (by simp [incidentTo, hk])
          (by simp [incidentTo, hk])⟩
      · have hu : ¬ incidentTo i j u k := by unfold incidentTo at *; tauto
        have hv : ¬ incidentTo i j v k := by unfold incidentTo at *; tauto
        exact Or.inr ⟨hzeroB, shared_pos B (remainingEdges_binary binary i j) (k := k)
          (by simp [B, remainingEdges, hu, huk]) (by simp [B, remainingEdges, hv, hvk])⟩
  unfold graphEnergy
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  by_cases heq : u = v
  · subst v
    simp
  · have hp : twoStep A u v ≤ twoStep X u v + twoStep B u v := by
      unfold twoStep at *
      split
      · rename_i hs
        rcases cover u v heq hs.1 hs.2 with hX | hB
        · rw [if_pos hX]
          exact le_add_of_nonneg_right (nonneg (C := B) u v)
        · rw [if_pos hB]
          exact le_add_of_nonneg_left (nonneg (C := X) u v)
      · exact add_nonneg (nonneg (C := X) u v) (nonneg (C := B) u v)
    simpa only [add_mul] using mul_le_mul_of_nonneg_right hp (sq_nonneg (z u - z v))

private noncomputable def neighbors {n : ℕ} (A : Fin n → Fin n → ℝ) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => A i j = 1

private theorem mem_neighbors {n : ℕ} {A : Fin n → Fin n → ℝ} {i j : Fin n} :
    j ∈ neighbors A i ↔ A i j = 1 := by
  classical
  simp [neighbors]

private noncomputable def rectMask {n : ℕ} (P Q : Finset (Fin n)) (u v : Fin n) : ℝ :=
  if u ∈ P ∧ v ∈ Q then 1 else 0

private theorem rect_energy {n : ℕ} (P Q : Finset (Fin n)) (z : Fin n → ℝ) :
    graphEnergy (rectMask P Q) z = ∑ u ∈ P, ∑ v ∈ Q, (z u - z v) ^ 2 := by
  classical
  have sum_if (s : Finset (Fin n)) (f : Fin n → ℝ) : (∑ i, if i ∈ s then f i else 0) =
      ∑ i ∈ s, f i := by
    have hb : Finset.univ.filter (· ∈ s) = s := by ext i; simp
    rw [← Finset.sum_filter (s := Finset.univ) (p := (· ∈ s)) f, hb]
  unfold graphEnergy
  calc
    _ = ∑ i, if i ∈ P then ∑ j ∈ Q, (z i - z j) ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ P
      · simp only [hi, if_true, rectMask, true_and, ite_mul, one_mul, zero_mul, sum_if]
      · simp [hi, rectMask]
    _ = _ := sum_if _ _

private theorem rect_energy_flip {n : ℕ} (P Q : Finset (Fin n)) (z : Fin n → ℝ) :
    graphEnergy (rectMask P Q) z = graphEnergy (rectMask Q P) z := by
  simp only [rect_energy]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem center_energy_value {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hs : ∀ u v, A u v = A v u) (hb : ∀ u v, A u v = 0 ∨ A u v = 1)
    (hd : ∀ u, A u u = 0) {i j : Fin n} (edge : A i j = 1) (z : Fin n → ℝ) :
    graphEnergy (centerEdges A i j) z =
      2 * ((∑ k ∈ neighbors A i, (z i - z k) ^ 2) +
        (∑ k ∈ neighbors A j, (z j - z k) ^ 2) - (z i - z j) ^ 2) := by
  classical
  have hij : i ≠ j := by
    rintro rfl
    rw [hd] at edge
    norm_num at edge
  have edge' : A j i = 1 := by rw [hs j i, edge]
  let I := neighbors A i
  let J := neighbors A j
  have val (u v : Fin n) :
      centerEdges A i j u v =
      rectMask {i} I u v + rectMask I {i} u v +
      rectMask {j} J u v + rectMask J {j} u v -
      rectMask {i} {j} u v - rectMask {j} {i} u v := by
    by_cases hui : u = i
    · subst u
      by_cases hvi : v = i
      · subst v
        simp [I, J, centerEdges, incidentTo, rectMask, mem_neighbors, hij, hd]
      · by_cases hvj : v = j
        · subst v
          simp [I, J, centerEdges, incidentTo, rectMask, mem_neighbors, hij, hij.symm, edge, edge', hd]
        · rcases hb i v with h | h <;>
            simp [I, J, centerEdges, incidentTo, rectMask, mem_neighbors, hvi, hvj, hij, hd, h]
    · by_cases huj : u = j
      · subst u
        by_cases hvi : v = i
        · subst v
          simp [I, J, centerEdges, incidentTo, rectMask, mem_neighbors, hij, hij.symm, edge, edge', hd]
        · by_cases hvj : v = j
          · subst v
            simp [I, J, centerEdges, incidentTo, rectMask, mem_neighbors, hij.symm, hd]
          · rcases hb j v with h | h <;>
              simp [I, J, centerEdges, incidentTo, rectMask, mem_neighbors, hvi, hvj, hij.symm, hd, h]
      · by_cases hvi : v = i
        · subst v
          rcases hb i u with h | h <;>
            simp [I, J, centerEdges, incidentTo, rectMask, mem_neighbors, hui, huj, hij,
              hd, hs u i, h]
        · by_cases hvj : v = j
          · subst v
            rcases hb j u with h | h <;>
              simp [I, J, centerEdges, incidentTo, rectMask, mem_neighbors, hui, huj, hij.symm,
                hd, hs u j, h]
          · simp [I, J, centerEdges, incidentTo, rectMask, hui, huj, hvi, hvj]
  have hsum (P : Finset (Fin n)) (u : Fin n) :
      graphEnergy (rectMask {u} P) z = ∑ v ∈ P, (z u - z v) ^ 2 := by
    rw [rect_energy, Finset.sum_singleton]
  have he :
      graphEnergy (centerEdges A i j) z =
        graphEnergy (rectMask {i} I) z + graphEnergy (rectMask I {i}) z +
        graphEnergy (rectMask {j} J) z + graphEnergy (rectMask J {j}) z -
        graphEnergy (rectMask {i} {j}) z - graphEnergy (rectMask {j} {i}) z := by
    unfold graphEnergy
    simp only [val, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [he, rect_energy_flip I {i}, rect_energy_flip J {j}, rect_energy_flip {j} {i}]
  simp only [hsum, Finset.sum_singleton, I, J]
  ring

set_option maxHeartbeats 1000000 in
private theorem center_twoStep_upper {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hs : ∀ u v, A u v = A v u) (hb : ∀ u v, A u v = 0 ∨ A u v = 1)
    (hd : ∀ u, A u u = 0) {i j : Fin n} (edge : A i j = 1) (z : Fin n → ℝ) :
    let I := neighbors A i
    let J := neighbors A j
    let Z := I ∩ J
    graphEnergy (twoStep (centerEdges A i j)) z ≤
      (∑ u ∈ I, ∑ v ∈ I, (z u - z v) ^ 2) +
      (∑ u ∈ J, ∑ v ∈ J, (z u - z v) ^ 2) -
      (∑ u ∈ Z, ∑ v ∈ Z, (z u - z v) ^ 2) -
      2 * (∑ v ∈ Z, (z i - z v) ^ 2) - 2 * (∑ v ∈ Z, (z j - z v) ^ 2) := by
  classical
  let I := neighbors A i
  let J := neighbors A j
  let Z := I ∩ J
  let C := centerEdges A i j
  have hii : i ∉ I := by simp [I, mem_neighbors, hd]
  have hjj : j ∉ J := by simp [J, mem_neighbors, hd]
  have hij : i ≠ j := by
    intro h
    rw [h, hd] at edge
    norm_num at edge
  have edge' : A j i = 1 := by rw [hs j i, edge]
  have hijI : j ∈ I := mem_neighbors.mpr edge
  have hijJ : i ∈ J := mem_neighbors.mpr edge'
  have hiz : i ∉ Z := by simp [Z, hii]
  have hjz : j ∉ Z := by simp [Z, hjj]
  have point (u v : Fin n) (huv : u ≠ v) :
      twoStep C u v ≤ rectMask I I u v + rectMask J J u v - rectMask Z Z u v -
        rectMask {i} Z u v - rectMask Z {i} u v -
        rectMask {j} Z u v - rectMask Z {j} u v := by
    have hcase : u = i ∧ v ∈ Z ∨ v = i ∧ u ∈ Z ∨ u = j ∧ v ∈ Z ∨ v = j ∧ u ∈ Z ∨
        ¬ (u = i ∧ v ∈ Z) ∧ ¬ (v = i ∧ u ∈ Z) ∧ ¬ (u = j ∧ v ∈ Z) ∧
          ¬ (v = j ∧ u ∈ Z) := by tauto
    rcases hcase with ⟨hi, hz⟩ | ⟨hi, hz⟩ | ⟨hj, hz⟩ | ⟨hj, hz⟩ | ⟨hni, hnin, hnj, hnjn⟩
    · subst u
      have hZ := Finset.mem_inter.mp hz
      have hA : A i v = 1 := mem_neighbors.mp hZ.1
      simp [C, centerEdges, incidentTo, twoStep, hA, rectMask, hii, hiz, hij, hijJ, hZ.2, hz]
    · subst v
      have hZ := Finset.mem_inter.mp hz
      have hA : A u i = 1 := by rw [hs u i]; exact mem_neighbors.mp hZ.1
      simp [C, centerEdges, incidentTo, twoStep, hA, rectMask, hii, hiz, hij, hijJ, hZ.2, hz]
    · subst u
      have hZ := Finset.mem_inter.mp hz
      have hA : A j v = 1 := mem_neighbors.mp hZ.2
      simp [C, centerEdges, incidentTo, twoStep, hA, rectMask, hjj, hjz, hij.symm, hijI, hZ.1, hz]
    · subst v
      have hZ := Finset.mem_inter.mp hz
      have hA : A u j = 1 := by rw [hs u j]; exact mem_neighbors.mp hZ.2
      simp [C, centerEdges, incidentTo, twoStep, hA, rectMask, hjj, hjz, hij.symm, hijI, hZ.1, hz]
    · have hn' : ¬ (u ∈ Z ∧ v = i) := by tauto
      have hm' : ¬ (u ∈ Z ∧ v = j) := by tauto
      have hzpair : (u ∈ Z ∧ v ∈ Z) ↔ (u ∈ I ∧ v ∈ I) ∧ (u ∈ J ∧ v ∈ J) := by
        simp only [Z, Finset.mem_inter]
        exact ⟨fun ⟨⟨huI, huJ⟩, ⟨hvI, hvJ⟩⟩ => ⟨⟨huI, hvI⟩, ⟨huJ, hvJ⟩⟩,
          fun ⟨⟨huI, hvI⟩, ⟨huJ, hvJ⟩⟩ => ⟨⟨huI, huJ⟩, ⟨hvI, hvJ⟩⟩⟩
      have hpath (hno : C u v = 0) (hpos : 0 < sharedWeight C u v) :
          (u ∈ I ∧ v ∈ I) ∨ (u ∈ J ∧ v ∈ J) := by
        obtain ⟨k, huk, hvk⟩ := exists_shared_of_pos C (centerEdges_binary hb i j) hpos
        have of_center (x y : Fin n) (h : C x y = 1) : A x y = 1 := by
          by_cases hc : incidentTo i j x y
          · simpa [C, centerEdges, hc] using h
          · simp [C, centerEdges, hc] at h
        by_cases hi : k = i
        · subst k
          exact Or.inl ⟨mem_neighbors.mpr ((hs i u).trans (of_center u i huk)),
            mem_neighbors.mpr ((hs i v).trans (of_center v i hvk))⟩
        · by_cases hj : k = j
          · subst k
            exact Or.inr ⟨mem_neighbors.mpr ((hs j u).trans (of_center u j huk)),
              mem_neighbors.mpr ((hs j v).trans (of_center v j hvk))⟩
          · have hU : u = i ∨ u = j := by
              by_contra! hh
              simp [C, centerEdges, incidentTo, hi, hj, hh.1, hh.2] at huk
            have hV : v = i ∨ v = j := by
              by_contra! hh
              simp [C, centerEdges, incidentTo, hi, hj, hh.1, hh.2] at hvk
            rcases hU with hU | hU <;> rcases hV with hV | hV <;>
              simp [hU, hV, C, centerEdges, incidentTo, edge, edge'] at huv hno
      simp only [rectMask, Finset.mem_singleton, hni, hn', hnj, hm', if_false, sub_zero, hzpair]
      by_cases ha : u ∈ I ∧ v ∈ I
      · by_cases hb' : u ∈ J ∧ v ∈ J <;>
          by_cases hc : C u v = 0 ∧ 0 < sharedWeight C u v <;>
          simp [twoStep, ha, hb', hc]
      · by_cases hb' : u ∈ J ∧ v ∈ J
        · by_cases hc : C u v = 0 ∧ 0 < sharedWeight C u v <;>
            simp [twoStep, ha, hb', hc]
        · have hnd : ¬ (C u v = 0 ∧ 0 < sharedWeight C u v) := by
            intro h
            exact (hpath h.1 h.2).elim ha hb'
          simp [twoStep, ha, hb', hnd]
  have hener :
      graphEnergy (twoStep C) z ≤ graphEnergy (rectMask I I) z +
        graphEnergy (rectMask J J) z - graphEnergy (rectMask Z Z) z -
        graphEnergy (rectMask {i} Z) z - graphEnergy (rectMask Z {i}) z -
        graphEnergy (rectMask {j} Z) z - graphEnergy (rectMask Z {j}) z := by
    unfold graphEnergy
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro v _
    by_cases hu : u = v
    · subst v
      simp
    · simpa only [add_mul, sub_mul] using
        mul_le_mul_of_nonneg_right (point u v hu) (sq_nonneg (z u - z v))
  rw [rect_energy_flip Z {i}, rect_energy_flip Z {j}] at hener
  simp only [rect_energy, Finset.sum_singleton] at hener
  dsimp only
  change graphEnergy (twoStep C) z ≤ _
  linarith

private theorem variance_shift {n : ℕ} (s : Finset (Fin n)) (z : Fin n → ℝ) (a : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, (z i - z j) ^ 2) =
      2 * (s.card : ℝ) * (∑ i ∈ s, (z i - a) ^ 2) - 2 * (∑ i ∈ s, (z i - a)) ^ 2 := by
  rw [← variance_identity s (fun i => z i - a)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem sum_neighbors_partition {n : ℕ} {P Z : Finset (Fin n)} {c : Fin n}
    (hsub : Z ⊆ P) (hc : c ∈ P) (hcz : c ∉ Z) (f : Fin n → ℝ) :
    (∑ k ∈ P, f k) = (∑ k ∈ (P \ Z).erase c, f k) + (∑ k ∈ Z, f k) + f c := by
  classical
  have hc' : c ∈ P \ Z := Finset.mem_sdiff.mpr ⟨hc, hcz⟩
  rw [← Finset.sum_sdiff hsub, ← Finset.sum_erase_add (P \ Z) f hc']
  ring

private theorem center_twoStep_bound {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hs : ∀ u v, A u v = A v u) (hb : ∀ u v, A u v = 0 ∨ A u v = 1)
    (hd : ∀ u, A u u = 0) {i j : Fin n} (edge : A i j = 1)
    (dom : ∀ k, A i k = 1 ∨ A j k = 1) (z : Fin n → ℝ) :
    graphEnergy (twoStep (centerEdges A i j)) z ≤
      ((n : ℝ) - 1) * graphEnergy (centerEdges A i j) z := by
  classical
  let I := neighbors A i
  let J := neighbors A j
  let Z := I ∩ J
  let X := (I \ Z).erase j
  let Y := (J \ Z).erase i
  let m : ℝ := X.card
  let l : ℝ := Y.card
  let h : ℝ := Z.card
  let a (k : Fin n) := z k - z i
  let b (k : Fin n) := z k - z j
  let L := z i - z j
  let A2 := ∑ k ∈ X, a k ^ 2
  let B2 := ∑ k ∈ Y, b k ^ 2
  let Q := ∑ k ∈ Z, a k ^ 2
  let U := ∑ k ∈ X, a k
  let T := ∑ k ∈ Y, b k
  let S := ∑ k ∈ Z, a k
  have hii : i ∉ I := by simp [I, mem_neighbors, hd]
  have hjj : j ∉ J := by simp [J, mem_neighbors, hd]
  have hijI : j ∈ I := mem_neighbors.mpr edge
  have hijJ : i ∈ J := mem_neighbors.mpr ((hs j i).trans edge)
  have hiz : i ∉ Z := by simp [Z, hii]
  have hjz : j ∉ Z := by simp [Z, hjj]
  have hI (f : Fin n → ℝ) : (∑ k ∈ I, f k) = (∑ k ∈ X, f k) + (∑ k ∈ Z, f k) + f j :=
    sum_neighbors_partition Finset.inter_subset_left hijI hjz f
  have hJ (f : Fin n → ℝ) : (∑ k ∈ J, f k) = (∑ k ∈ Y, f k) + (∑ k ∈ Z, f k) + f i :=
    sum_neighbors_partition Finset.inter_subset_right hijJ hiz f
  have hIc : (I.card : ℝ) = m + h + 1 := by simpa [m, h] using hI (fun _ => 1)
  have hJc : (J.card : ℝ) = l + h + 1 := by simpa [l, h] using hJ (fun _ => 1)
  have hU : I ∪ J = Finset.univ := by
    ext k
    simp only [Finset.mem_union, I, J, mem_neighbors, Finset.mem_univ, iff_true]
    exact dom k
  have hn : (n : ℝ) = m + l + h + 2 := by
    have eq := Finset.card_union_add_card_inter I J
    rw [hU, Finset.card_univ, Fintype.card_fin] at eq
    have eq' := congrArg (fun k : ℕ => (k : ℝ)) eq
    push_cast at eq'
    change (n : ℝ) + h = (I.card : ℝ) + J.card at eq'
    linarith
  have hZ1 : (∑ k ∈ Z, b k) = S + h * L := by
    change _ = (∑ k ∈ Z, a k) + (Z.card : ℝ) * L
    calc
      _ = ∑ k ∈ Z, (a k + L) := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp [a, b, L]
        ring
      _ = _ := by simp [Finset.sum_add_distrib, mul_comm]
  have hZ2 : (∑ k ∈ Z, b k ^ 2) = Q + 2 * L * S + h * L ^ 2 := by
    calc
      _ = ∑ k ∈ Z, (a k ^ 2 + 2 * L * a k + L ^ 2) := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp [a, b, L]
        ring
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, Q, S, h]
  have hIa : (∑ k ∈ I, a k) = U + S - L := by
    rw [hI]
    dsimp [U, S, a, L]
    ring
  have hJb : (∑ k ∈ J, b k) = T + S + (h + 1) * L := by
    rw [hJ, hZ1]
    change T + (S + h * L) + L = _
    ring
  have hIa2 : (∑ k ∈ I, a k ^ 2) = A2 + Q + L ^ 2 := by
    rw [hI]
    change A2 + Q + (z j - z i) ^ 2 = _
    dsimp only [L]
    ring
  have hJb2 : (∑ k ∈ J, b k ^ 2) = B2 + (Q + 2 * L * S + h * L ^ 2) + L ^ 2 := by
    rw [hJ, hZ2]
  have hiFlip (P : Finset (Fin n)) :
      (∑ k ∈ P, (z i - z k) ^ 2) = ∑ k ∈ P, a k ^ 2 := by
    apply Finset.sum_congr rfl
    intro k _
    dsimp [a]
    ring
  have hjFlip (P : Finset (Fin n)) :
      (∑ k ∈ P, (z j - z k) ^ 2) = ∑ k ∈ P, b k ^ 2 := by
    apply Finset.sum_congr rfl
    intro k _
    dsimp [b]
    ring
  have hvar (P : Finset (Fin n)) (f : Fin n → ℝ) :
      (∑ k ∈ P, f k) ^ 2 ≤ (P.card : ℝ) * (∑ k ∈ P, f k ^ 2) := by
    have hbasic := Finset.sum_nonneg (s := P)
      (fun k _ => Finset.sum_nonneg (s := P) (fun r _ => sq_nonneg (f k - f r)))
    rw [variance_identity] at hbasic
    linarith
  have hm : 0 ≤ m := by positivity
  have hl : 0 ≤ l := by positivity
  have hh : 0 ≤ h := by positivity
  have hA2 : 0 ≤ A2 := Finset.sum_nonneg (fun k _ => sq_nonneg (a k))
  have hB2 : 0 ≤ B2 := Finset.sum_nonneg (fun k _ => sq_nonneg (b k))
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun k _ => sq_nonneg (a k))
  have htQ : 0 ≤ Q + 2 * L * S + h * L ^ 2 := by
    rw [← hZ2]
    exact Finset.sum_nonneg (fun k _ => sq_nonneg (b k))
  have hAlgebra := dominating_pair_algebra hm hl hh hA2 hB2 (hvar X a) (hvar Y b) hQ htQ
  have hEnergy := center_energy_value A hs hb hd edge z
  change graphEnergy (centerEdges A i j) z =
    2 * ((∑ k ∈ I, (z i - z k) ^ 2) + (∑ k ∈ J, (z j - z k) ^ 2) - L ^ 2) at hEnergy
  rw [hiFlip, hjFlip, hIa2, hJb2] at hEnergy
  have hTwo := center_twoStep_upper A hs hb hd edge z
  change graphEnergy (twoStep (centerEdges A i j)) z ≤
      (∑ u ∈ I, ∑ v ∈ I, (z u - z v) ^ 2) +
      (∑ u ∈ J, ∑ v ∈ J, (z u - z v) ^ 2) -
      (∑ u ∈ Z, ∑ v ∈ Z, (z u - z v) ^ 2) -
      2 * (∑ v ∈ Z, (z i - z v) ^ 2) - 2 * (∑ v ∈ Z, (z j - z v) ^ 2) at hTwo
  rw [variance_shift I z (z i), variance_shift J z (z j), variance_shift Z z (z i),
    hiFlip, hjFlip] at hTwo
  change graphEnergy (twoStep (centerEdges A i j)) z ≤
      (2 * (I.card : ℝ) * (∑ k ∈ I, a k ^ 2) - 2 * (∑ k ∈ I, a k) ^ 2) +
      (2 * (J.card : ℝ) * (∑ k ∈ J, b k ^ 2) - 2 * (∑ k ∈ J, b k) ^ 2) -
      (2 * h * Q - 2 * S ^ 2) - 2 * Q - 2 * (∑ k ∈ Z, b k ^ 2) at hTwo
  rw [hIc, hJc, hIa2, hJb2, hIa, hJb, hZ2] at hTwo
  rw [hn, hEnergy]
  nlinarith only [hTwo, hAlgebra]

private theorem twoStep_bound (n : ℕ) : TwoStepBound n := by
  classical
  intro A hs hb hd z
  by_cases hdom : ∃ i j, A i j = 1 ∧ ∀ k, A i k = 1 ∨ A j k = 1
  · obtain ⟨i, j, he, ha⟩ := hdom
    let B := remainingEdges A i j
    have hflip (u v : Fin n) : incidentTo i j u v ↔ incidentTo i j v u := by
      unfold incidentTo
      tauto
    have hBs (u v : Fin n) : B u v = B v u := by
      simp only [B, remainingEdges, hflip u v, hs u v]
    have hB : graphEnergy (twoStep B) z ≤ ((n : ℝ) - 1) * graphEnergy B z :=
      twoStep_bound_no_dominating B hBs (remainingEdges_binary hb i j)
        (remainingEdges_no_dominating A i j) z
    calc
      _ ≤ graphEnergy (twoStep (centerEdges A i j)) z + graphEnergy (twoStep B) z :=
        twoStep_split_centers A hs hb he ha z
      _ ≤ ((n : ℝ) - 1) * graphEnergy (centerEdges A i j) z +
          ((n : ℝ) - 1) * graphEnergy B z :=
        add_le_add (center_twoStep_bound A hs hb hd he ha z) hB
      _ = _ := by rw [← mul_add, ← energy_split_centers A i j z]
  · refine twoStep_bound_no_dominating A hs hb (fun i j he => ?_) z
    by_contra! hn
    apply hdom
    refine ⟨i, j, he, fun k => ?_⟩
    rcases hb i k with hi | hi
    · exact Or.inr ((hb j k).resolve_left (hn k hi))
    · exact Or.inl hi

/-- The argument uses the finite graph energy estimate of Bocheng Li and Qingzhong Ji
(arXiv:2607.03711), with a direct decomposition for dominating edges. -/
private theorem distance_inequality (n : ℕ) (f g : Fin n → ℝ)
    (hf : (∑ i, f i) = 0) (hg : (∑ i, g i) = 0) (hdot : 0 ≤ ∑ i, f i * g i) :
    (∑ i, (f i - g i) ^ 2) ≤
      ∑ e ∈ (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)),
        (|f e.1 - f e.2| - |g e.1 - g e.2|) ^ 2 :=
  of_lowerBound n f g hf hg hdot (minimum_energy_from_twoStep (twoStep_bound n))

end DistanceDifferenceVectors

theorem OMA.solution : type_of% @OMA.S_mo_267876.main :=
  DistanceDifferenceVectors.distance_inequality
