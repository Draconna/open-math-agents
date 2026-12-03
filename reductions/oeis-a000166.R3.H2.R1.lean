import OMAReductions.R_oeis_a000166_R3

/-!
The signed value at index 3 is -2. A prime divisor of n - 3 congruent to
5 or 7 modulo 8 therefore supplies the required witness using Euler's criterion.

The reduction separates a bounded interval from the remaining larger indices.
In the latter case every prime divisor of n - 3 is congruent to 1 or 3 modulo 8.
-/


namespace DerangementRungThree

theorem witness_from_nonsplit {n q : ℕ} (large : 6 < n) (even : Even n)
    (prime : q.Prime) (classes : q % 8 = 5 ∨ q % 8 = 7) (divides : q ∣ n - 3) :
    ∃ s p t : ℕ, 2 * s < n ∧ p.Prime ∧ 2 * t = p - 1 ∧ p ∣ n - s ∧
      ¬ p ∣ numDerangements s ∧
      ((((-1 : ℤ) ^ (n - s)) * (numDerangements s : ℤ) : ℤ) : ZMod p) ^ t ≠ 1 := by
  have qlarge : 2 < q := by
    rcases classes with h | h <;> omega
  have : Fact q.Prime := ⟨prime⟩
  have : Fact (2 < q) := ⟨qlarge⟩
  have qodd : Odd q := prime.odd_of_ne_two (by omega)
  have qmod := Nat.odd_iff.mp qodd
  have modOdd : Odd (n - 3) := Nat.odd_iff.mpr (by
    have parity := Nat.even_iff.mp even
    omega)
  have derangement : numDerangements 3 = 2 := by decide
  have symbol : legendreSym q (-2) = -1 := by
    rw [legendreSym.at_neg_two (p := q) (by omega), ZMod.χ₈'_nat_eq_if_mod_eight]
    rcases classes with h | h <;> simp [qmod, h]
  have evalInt : (((-2 : ℤ) : ZMod q) ^ (q / 2)) = -1 := by
    rw [← legendreSym.eq_pow q (-2), symbol]
    push_cast
    rfl
  refine ⟨3, q, q / 2, by omega, prime, by omega, divides, ?_, ?_⟩
  · rw [derangement]
    intro divTwo
    exact (not_le_of_gt qlarge) (Nat.le_of_dvd (by decide) divTwo)
  · have signed :
        (((-1 : ℤ) ^ (n - 3) * (numDerangements 3 : ℤ) : ℤ) : ZMod q) = -2 := by
      rw [modOdd.neg_one_pow, derangement]
      norm_num
    rw [signed]
    have eval : (-2 : ZMod q) ^ (q / 2) = -1 := by
      simpa only [Int.cast_neg, Int.cast_ofNat] using evalInt
    rw [eval]
    exact ZMod.neg_one_ne_one

end DerangementRungThree

namespace OMA.R_oeis_a000166_R3_H2_R1

/-- Even indices in the bounded interval admit an explicit non-square witness. -/
def H1 : Prop := ∀ n : ℕ, 10000 < n → n ≤ 20000 → Even n →
  ∃ s q t : ℕ, 2 * s < n ∧ q.Prime ∧ 2 * t = q - 1 ∧ q ∣ n - s ∧
    ¬ q ∣ numDerangements s ∧
    ((((-1 : ℤ) ^ (n - s)) * (numDerangements s : ℤ) : ℤ) : ZMod q) ^ t ≠ 1

/-- Remaining even indices after the prime-divisor test at s = 3. -/
def H2 : Prop := ∀ n : ℕ, 20000 < n → Even n →
  (∀ p : ℕ, p.Prime → p % 8 = 5 ∨ p % 8 = 7 → ¬ p ∣ n - 3) →
  ∃ s q t : ℕ, 2 * s < n ∧ q.Prime ∧ 2 * t = q - 1 ∧ q ∣ n - s ∧
    ¬ q ∣ numDerangements s ∧
    ((((-1 : ℤ) ^ (n - s)) * (numDerangements s : ℤ) : ℤ) : ZMod q) ^ t ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a000166_R3.H2 := by
  classical
  intro bounded remaining n large even
  by_cases within : n ≤ 20000
  · exact bounded n large within even
  · by_cases factor : ∃ p : ℕ, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ p ∣ n - 3
    · obtain ⟨p, prime, classes, divides⟩ := factor
      exact DerangementRungThree.witness_from_nonsplit (by omega) even prime classes divides
    · exact remaining n (by omega) even (fun p prime classes divides =>
        factor ⟨p, prime, classes, divides⟩)

end OMA.R_oeis_a000166_R3_H2_R1
