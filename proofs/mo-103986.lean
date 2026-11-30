import OMAStatements.S_mo_103986

open OMA.S_mo_103986 Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_103986.main := by
  intro bound
  have h : 9513228123 ≤ M 2 23 := by
    have coeff : ((∑ i ∈ range 3, (X : ℕ[X]) ^ i) ^ 23).coeff 23 = 9513228123 := by
      rw [sum_pow_eq_sum_piAntidiag, finsetSum_coeff]
      simp only [← pow_mul, prod_pow_eq_pow_sum, ← Polynomial.C_eq_natCast, Nat.cast_id, coeff_C_mul, coeff_X_pow]
      decide +kernel
    rw [← coeff]
    exact le_sup (f := fun k => ((∑ i ∈ range 3, (X : ℕ[X]) ^ i) ^ 23).coeff k)
      (mem_range.2 (by decide))
  have c : OMA.S_mo_103986.C 2 23 ≤ 3155170590 := by unfold OMA.S_mo_103986.C; decide +kernel
  have b := bound 2 23
  rw [show Nat.choose (2 + 1) ((2 + 1) / 2) = 3 by decide] at b
  omega
