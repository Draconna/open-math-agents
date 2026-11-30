import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Set.Basic
import Mathlib.Order.Interval.Set.Defs

/-!
# A336035: The leftward digit-jump permutation conjecture

Source: https://oeis.org/A336035
Credit: @Draconna

Concatenate the usual decimal writings of the terms. Starting with the
second term, a leading digit d agrees with the digit d+1 positions to
its left in this stream. For example, the leading 1 of the second term 11
is at stream position 3, and its matching digit is at position 1.

Indices of terms in Lean start at zero. The first term, 10, is prescribed.
Lexicographic minimality is among infinite sequences of distinct positive
integers obeying the digit rule, as in the entry. Reversing the preceding
digit stream makes the position d+1 places back its zero-based index d.
-/

namespace OMA.S_oeis_a336035

/-- The reversed decimal stream of the terms at indices strictly below n. -/
def precedingDigits (a : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => Nat.digits 10 (a n) ++ precedingDigits a n

/-- In the little-endian decimal digit list, the final digit is the leading one. -/
def leadingDigit (m : ℕ) : ℕ := (Nat.digits 10 m).getLastD 0

/-- Infinite sequences satisfying the seed, distinctness, and digit conditions. -/
def ObeysRule (a : ℕ → ℕ) : Prop :=
  a 0 = 10 ∧ (∀ n, 0 < a n) ∧ Function.Injective a ∧
    ∀ n, let d := leadingDigit (a (n + 1))
      0 < d ∧ d < 10 ∧ (precedingDigits a (n + 1))[d]? = some d

def LexLe (a b : ℕ → ℕ) : Prop :=
  a = b ∨ ∃ i : ℕ, (∀ j < i, a j = b j) ∧ a i < b i

/-- The lexicographically earliest admissible sequence is a permutation of the positive integers. -/
theorem main : ∃ a : ℕ → ℕ, ObeysRule a ∧
    (∀ b : ℕ → ℕ, ObeysRule b → LexLe a b) ∧ Set.range a = Set.Ioi (0 : ℕ) := by
  sorry

end OMA.S_oeis_a336035
