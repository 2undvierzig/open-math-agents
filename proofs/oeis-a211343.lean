import OMAStatements.S_oeis_a211343

namespace OMA.S_oeis_a211343

open Finset

private theorem twice_triangle (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  have h : (k * (k + 1)) % 2 = 0 := by
    rw [Nat.mul_mod]
    by_cases he : k % 2 = 0
    · simp [he]
    · simp [show (k + 1) % 2 = 0 by omega]
  omega

private theorem sum_triangle (k : ℕ) :
    ∑ i ∈ range k, (1 + i) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    have h0 := twice_triangle k
    have h1 := twice_triangle (k + 1)
    have he : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (1 + k) := by ring
    omega

private theorem sum_from (a k : ℕ) (ha : 1 ≤ a) :
    ∑ i ∈ range k, (a + i) = k * (a - 1) + k * (k + 1) / 2 := by
  calc
    (∑ i ∈ range k, (a + i)) = ∑ i ∈ range k, ((a - 1) + (1 + i)) := by
      apply sum_congr rfl
      intro i _
      omega
    _ = _ := by rw [sum_add_distrib, sum_triangle]; simp

private theorem entry_sum (n k : ℕ) (hp : 0 < T n k) :
    ∑ i ∈ range k, (T n k + i) = n := by
  have hc : k * (k + 1) / 2 ≤ n ∧ k ∣ n - k * (k + 1) / 2 := by
    by_contra h
    simp [T, h] at hp
  rw [sum_from _ _ hp, T, if_pos hc]
  have hd := Nat.div_mul_cancel hc.2
  rw [show (n - k * (k + 1) / 2) / k + 1 - 1 =
      (n - k * (k + 1) / 2) / k by simp, mul_comm k, hd]
  omega

private theorem sum_entry (n k a : ℕ) (ha : 1 ≤ a)
    (hs : ∑ i ∈ range k, (a + i) = n) :
    k * (k + 1) / 2 ≤ n ∧ 0 < T n k := by
  rw [sum_from _ _ ha] at hs
  have ht : k * (k + 1) / 2 ≤ n := by omega
  have hd : k ∣ n - k * (k + 1) / 2 := ⟨a - 1, by omega⟩
  exact ⟨ht, by simp [T, ht, hd]⟩

private theorem sum_length (n k a : ℕ) (ha : 1 ≤ a)
    (hs : ∑ i ∈ range k, (a + i) = n) : k ≤ n := by
  rw [← hs]
  have hsum : (∑ i ∈ range k, (1 : ℕ)) ≤ ∑ i ∈ range k, (a + i) :=
    sum_le_sum fun i _ => by omega
  simpa using hsum

private theorem longest (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ A109814 n ∧ A109814 n * (A109814 n + 1) / 2 ≤ n ∧ 0 < T n (A109814 n) ∧
      ∀ k, A109814 n < k → k * (k + 1) / 2 ≤ n → T n k = 0 := by
  let P : ℕ → Prop := fun k => ∃ a < n + 1, 1 ≤ a ∧ ∑ i ∈ range k, (a + i) = n
  have hP : P 1 := ⟨n, by omega, hn, by simp⟩
  have hlong : 1 ≤ A109814 n := Nat.le_findGreatest (P := P) hn hP
  have hlong_prop : P (A109814 n) := Nat.findGreatest_spec (P := P) hn hP
  obtain ⟨a, _, ha, hs⟩ := hlong_prop
  have hm := sum_entry n (A109814 n) a ha hs
  refine ⟨hlong, hm.1, hm.2, fun k hk _ => ?_⟩
  by_contra hne
  have hp : 0 < T n k := Nat.pos_of_ne_zero hne
  have he := entry_sum n k hp
  have hkn := sum_length n k (T n k) hp he
  have hkt : 1 ≤ k := by omega
  have htri : 1 ≤ k * (k + 1) / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    simpa using Nat.mul_le_mul hkt (show 2 ≤ k + 1 by omega)
  have ht : T n k ≤ n := by
    unfold T
    split
    · have hd := Nat.div_le_self (n - k * (k + 1) / 2) k
      omega
    · omega
  have hPk : P k := ⟨T n k, by omega, hp, he⟩
  have hle : k ≤ A109814 n := Nat.le_findGreatest (P := P) hkn hPk
  omega

end OMA.S_oeis_a211343

theorem OMA.solution : type_of% @OMA.S_oeis_a211343.main :=
  ⟨fun n k _ _ _ h => OMA.S_oeis_a211343.entry_sum n k h, OMA.S_oeis_a211343.longest⟩
