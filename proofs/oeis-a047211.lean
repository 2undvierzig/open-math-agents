import OMAStatements.S_oeis_a047211

open OMA.S_oeis_a047211

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a047211.main) := by
  intro h
  have hm : M 1 = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    norm_num [M, Matrix.one_apply]
  have hi : Irreducible (M 1).charpoly := by
    rw [hm, Matrix.charpoly_one]
    simpa using Polynomial.irreducible_X_sub_C (1 : ℚ)
  have hf := (h 1 (by decide)).mp hi
  norm_num at hf
