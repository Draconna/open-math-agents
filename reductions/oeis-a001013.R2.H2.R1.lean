import OMAReductions.R_oeis_a001013_R2

/-!
Remove the known factor (k - 2)! to leave the consecutive product k * (k - 1).
The finite case classifies the possible indices of these consecutive products.
The step excludes 9 and 16 is a product of four copies of 2!.
The remaining case treats indices above the finite cutoff.
-/

namespace JordanPolyaGap

open OMA.S_oeis_a001013

theorem factorialPair_of_witness {k : ℕ} (large : 3 ≤ k)
    (indices : Multiset ℕ) (indexRange : ∀ j ∈ indices, 2 ≤ j ∧ j < k)
    (product : (indices.map Nat.factorial).prod = k.factorial)
    (last : k - 2 ∈ indices) : IsJordanPolya (k * (k - 1)) := by
  let rest := indices.erase (k - 2)
  refine ⟨rest, fun j hj => (indexRange j (Multiset.mem_of_mem_erase hj)).1, ?_⟩
  apply Nat.mul_left_cancel (Nat.factorial_pos (k - 2))
  have partition : (k - 2) ::ₘ rest = indices := Multiset.cons_erase last
  calc
    (k - 2).factorial * (rest.map Nat.factorial).prod =
        (indices.map Nat.factorial).prod := by
      simpa only [Multiset.map_cons, Multiset.prod_cons] using
        congrArg (fun batch : Multiset ℕ => (batch.map Nat.factorial).prod) partition
    _ = k.factorial := product
    _ = (k - 2).factorial * (k * (k - 1)) := by
      have desc : k.descFactorial 2 = k * (k - 1) := by
        simp [Nat.descFactorial_succ, mul_comm]
      rw [← desc, Nat.factorial_mul_descFactorial (by omega)]

theorem factorial_pair_cutoff {bound : ℕ}
    (bounded : ∀ n : ℕ, 5 ≤ n → n ≤ bound → ∀ indices : Multiset ℕ,
      (∀ j ∈ indices, 2 ≤ j) → (indices.map Nat.factorial).prod = n * (n - 1) →
        n = 9 ∨ n = 16)
    (remaining : ∀ n : ℕ, bound < n → IsJordanPolya (n * (n - 1)) → IsJordanPolya n) :
    OMA.R_oeis_a001013_R2.H2 := by
  intro k s large notNine _notTen indexRange product _noPrevious last
  have pair := factorialPair_of_witness large s indexRange product last
  by_cases within : k ≤ bound
  · by_cases four : k = 4
    · subst k
      refine ⟨2 ::ₘ 2 ::ₘ 0, by simp, by decide⟩
    · have notThree : k ≠ 3 := by
        intro three
        subst k
        have impossible := (indexRange 1 last).1
        omega
      obtain ⟨indices, least, equality⟩ := pair
      obtain nine | sixteen := bounded k (by omega) within indices least equality
      · exact (notNine nine).elim
      · subst k
        refine ⟨2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0, by simp, by decide⟩
  · exact remaining k (by omega) pair

end JordanPolyaGap

namespace OMA.R_oeis_a001013_R2_H2_R1

open OMA.S_oeis_a001013

/-- Classification of consecutive factorial products in the bounded interval. -/
def H1 : Prop := ∀ k : ℕ, 5 ≤ k → k ≤ 1000000000000 →
  IsJordanPolya (k * (k - 1)) → k = 9 ∨ k = 16

/-- The consecutive-factor product case beyond the bounded interval. -/
def H2 : Prop := ∀ k : ℕ, 1000000000000 < k →
  IsJordanPolya (k * (k - 1)) → IsJordanPolya k

theorem main : H1 → H2 → OMA.R_oeis_a001013_R2.H2 := by
  intro bounded remaining
  exact JordanPolyaGap.factorial_pair_cutoff
    (fun k lower upper factors least product =>
      bounded k lower upper ⟨factors, least, product⟩) remaining

end OMA.R_oeis_a001013_R2_H2_R1
