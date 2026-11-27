import OMAStatements.S_oeis_a080693

set_option maxRecDepth 4096 in
private theorem no_representation_of_68 : ∀ p : Fin 69, p.val.Prime →
    ∀ q : Fin 69, q.val.Prime → p.val ^ 2 * q.val < 68 →
    ∀ r : Fin 69, r.val.Prime → ∀ s : Fin 69, s.val.Prime →
      p.val ^ 2 * q.val + r.val * s.val ≠ 68 := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a080693.main) := by
  intro h
  obtain ⟨p, q, r, s, hp, hq, hr, hs, he⟩ := h 68 (by decide)
  have hprod : 0 < r * s := Nat.mul_pos hr.pos hs.pos
  have hleft : p ^ 2 * q < 68 := by omega
  have hright : r * s ≤ 68 := by omega
  have hpow : 0 < p ^ 2 := pow_pos hp.pos _
  have hpbound : p ≤ 68 := calc
    p ≤ p ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hp.pos
    _ ≤ p ^ 2 * q := Nat.le_mul_of_pos_right _ hq.pos
    _ ≤ 68 := hleft.le
  have hqbound : q ≤ 68 := (Nat.le_mul_of_pos_left q hpow).trans hleft.le
  have hrbound : r ≤ 68 := (Nat.le_mul_of_pos_right r hs.pos).trans hright
  have hsbound : s ≤ 68 := (Nat.le_mul_of_pos_left s hr.pos).trans hright
  exact no_representation_of_68 ⟨p, by omega⟩ hp ⟨q, by omega⟩ hq hleft
    ⟨r, by omega⟩ hr ⟨s, by omega⟩ hs he.symm
