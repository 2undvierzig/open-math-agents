import OMAStatements.S_oeis_a088212
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace SquareOffsetPrimes

open OMA.S_oeis_a088212

private theorem coprime_residue {u v D : ℕ} (h : u ≡ v [MOD D]) (hc : v.Coprime D) :
    u.Coprime D := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm u D, Nat.gcd_rec,
    show u % D = v % D from h, ← Nat.gcd_rec, Nat.gcd_comm D v]
  exact hc

/-- A prime candidate y in this progression leaves all earlier square offsets composite. -/
private theorem avoid (m j : ℕ) (hj : j ≤ m) :
    ∃ D A : ℕ, 0 < D ∧ A.Coprime D ∧
      ∀ y, D + m ^ 2 < y → y ≡ A [MOD D] →
        ∀ k, 1 < k → k < j → ¬ (y - m ^ 2 + k ^ 2).Prime := by
  induction j with
  | zero =>
    refine ⟨1, 0, by decide, by decide, ?_⟩
    intro y hy hy' k hk hkj
    omega
  | succ j ih =>
    obtain ⟨D, A, hD, hA, hv⟩ := ih (by omega)
    obtain ⟨q, hqbound, hq⟩ := Nat.exists_infinite_primes (max D (m ^ 2) + 1)
    have hDq : D < q := by omega
    have hm2q : m ^ 2 < q := by omega
    let B := m ^ 2 - j ^ 2
    have hj2 : j ^ 2 < m ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
    have hBpos : 0 < B := by dsimp [B]; omega
    have hBq : B < q := by dsimp [B]; omega
    have hco : D.Coprime q := (hq.coprime_iff_not_dvd.mpr
      (fun h => (not_le_of_gt hDq) (Nat.le_of_dvd hD h))).symm
    let C := Nat.chineseRemainder hco A B
    have hBC : B.Coprime q := (hq.coprime_iff_not_dvd.mpr
      (fun h => (not_le_of_gt hBq) (Nat.le_of_dvd hBpos h))).symm
    refine ⟨D * q, C.val, Nat.mul_pos hD hq.pos, ?_, ?_⟩
    · exact Nat.coprime_mul_iff_right.mpr ⟨coprime_residue C.property.1 hA,
        coprime_residue C.property.2 hBC⟩
    · intro y hy hym k hk hkj
      have hd : D ≤ D * q := Nat.le_mul_of_pos_right _ hq.pos
      have hq' : q ≤ D * q := Nat.le_mul_of_pos_left _ hD
      by_cases hkj' : k < j
      · exact hv y (by omega) ((hym.of_mul_right q).trans C.property.1) k hk hkj'
      · have he : k = j := by omega
        subst k
        have hyB : y ≡ B [MOD q] := (hym.of_mul_left D).trans C.property.2
        have hsub : y - m ^ 2 + j ^ 2 = y - B := by dsimp [B]; omega
        rw [hsub]
        intro hprime
        have hdiv : q ∣ y - B := (Nat.modEq_iff_dvd' (show B ≤ y by omega)).mp hyB.symm
        have hlt : q < y - B := by dsimp [B]; omega
        exact hlt.ne ((Nat.dvd_prime_two_le hprime hq.two_le).mp hdiv)

private theorem solution : type_of% @OMA.S_oeis_a088212.main := by
  intro m hm
  obtain ⟨D, A, hD, hA, hv⟩ := avoid m m le_rfl
  obtain ⟨y, hy, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (D + m ^ 2) hD.ne' hA
  let n := y - m ^ 2
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hp' : (n + m ^ 2).Prime := by
    rwa [show n + m ^ 2 = y by dsimp [n]; omega]
  refine ⟨n, hn, ?_⟩
  have hm_mem : m ∈ {k | 1 < k ∧ (n + k ^ 2).Prime} := ⟨hm, hp'⟩
  have h_le : a n ≤ m := Nat.sInf_le hm_mem
  have h_mem : a n ∈ {k | 1 < k ∧ (n + k ^ 2).Prime} := Nat.sInf_mem ⟨m, hm_mem⟩
  by_contra he
  exact hv y hy hmod (a n) h_mem.1 (lt_of_le_of_ne h_le he) h_mem.2

end SquareOffsetPrimes

theorem OMA.solution : type_of% @OMA.S_oeis_a088212.main := SquareOffsetPrimes.solution
