import OMAStatements.S_oeis_a387064

open OMA.S_oeis_a387064
open Finset

private theorem earlier_row {p k r j : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hr : r < p ^ k) (hj : j ≤ r) : ¬ p ^ k ∣ r.choose j := by
  intro hd
  have hf := (hp.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hj)).mp hd
  have hl := Nat.factorization_choose_le_log (n := r) (k := j) (p := p)
  have hh : Nat.log p r < k := by
    by_cases hz : r = 0
    · simpa [hz] using hk
    · exact (Nat.log_lt_iff_lt_pow hp.one_lt hz).mpr hr
  omega

private theorem final_row {p k j : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hj : j ≤ p ^ k) : p ^ k ∣ (p ^ k).choose j ↔ ¬ p ∣ j := by
  by_cases hz : j = 0
  · subst j
    simp [hp.ne_one, hk.ne']
  rw [hp.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hj),
    Nat.factorization_choose_prime_pow hp hj hz, hp.dvd_iff_one_le_factorization hz]
  omega

private theorem final_count {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ((range (p ^ k + 1)).filter fun j => p ^ k ∣ (p ^ k).choose j).card = (p ^ k).totient := by
  unfold Nat.totient
  congr 1
  ext j
  simp only [mem_filter, mem_range, Nat.coprime_pow_left_iff hk, hp.coprime_iff_not_dvd]
  constructor
  · rintro ⟨hle, hd⟩
    have hn := (final_row hp hk (Nat.le_of_lt_succ hle)).mp hd
    refine ⟨lt_of_le_of_ne (Nat.le_of_lt_succ hle) ?_, hn⟩
    intro he
    apply hn
    rw [he]
    exact dvd_pow_self p hk.ne'
  · rintro ⟨hlt, hn⟩
    exact ⟨by omega, (final_row hp hk hlt.le).mpr hn⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a387064.main := by
  intro p k hp hk
  unfold a
  rw [sum_eq_single_of_mem (p ^ k) (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [final_count hp hk, Nat.totient_prime_pow hp hk]
    exact Nat.mul_comm _ _
  · intro r hr hne
    have hlt : r < p ^ k := by
      have := mem_range.mp hr
      omega
    rw [card_eq_zero, filter_eq_empty_iff]
    intro j hj
    exact earlier_row hp hk hlt (Nat.le_of_lt_succ (mem_range.mp hj))
