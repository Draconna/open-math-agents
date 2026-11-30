import OMAReductions.R_oeis_a343387_R1
import Mathlib.Data.Nat.Bitwise

/-!
For Zhi-Wei Sun's conjecture, encode the finite sumsets as natural-number
bit masks. Shift and union operations build the set of values in three
stages. Lean checks that every bit from zero through one million is set.
The finite certificate uses positive fourth-power indices at most 25.
-/

namespace OMA.R_oeis_a343387_R1_H2_R1

private def mergeMasks (make : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: rest => make i ||| mergeMasks make rest

private theorem mask_origin {make : ℕ → ℕ} {indices : List ℕ} {n : ℕ}
    (hit : (mergeMasks make indices).testBit n = true) :
    ∃ i ∈ indices, (make i).testBit n = true := by
  induction indices with
  | nil => simp [mergeMasks] at hit
  | cons i rest ih =>
    rw [mergeMasks, Nat.testBit_lor, Bool.or_eq_true] at hit
    rcases hit with first | later
    · exact ⟨i, by simp, first⟩
    · obtain ⟨j, mem, flag⟩ := ih later
      exact ⟨j, List.mem_cons_of_mem i mem, flag⟩

private theorem unshift {base offset n : ℕ} (hit : (base <<< offset).testBit n = true) :
    ∃ m : ℕ, n = m+offset ∧ base.testBit m = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hit
  exact ⟨n-offset, by omega, hit.2⟩

private def squareMask (xCount : ℕ) : ℕ :=
  mergeMasks (fun x => 1 <<< (x^2)) (List.range xCount)

private def partialMask (xCount yCount : ℕ) : ℕ :=
  let base := squareMask xCount
  mergeMasks (fun i => base <<< ((i+1)^2/2)) (List.range yCount)

private def fullMask (xCount yCount zCount : ℕ) : ℕ :=
  let base := partialMask xCount yCount
  mergeMasks (fun i => base <<< ((i+1)^4/8)) (List.range zCount)

private theorem mask_sound {xCount yCount zCount n : ℕ}
    (hit : (fullMask xCount yCount zCount).testBit n = true) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x^2 + y^2/2 + z^4/8 = n := by
  obtain ⟨i, _, fast⟩ := mask_origin hit
  obtain ⟨m, eq, hm⟩ := unshift fast
  obtain ⟨j, _, half⟩ := mask_origin hm
  obtain ⟨k, sq, hk⟩ := unshift half
  obtain ⟨x, _, bit⟩ := mask_origin hk
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at bit
  exact ⟨x,j+1,i+1,by omega,by omega,by rw [eq,sq,bit]⟩

private def verify (xCount yCount zCount maximum : ℕ) : Bool :=
  let all := (1 <<< (maximum+1))-1
  decide (fullMask xCount yCount zCount &&& all = all)

private theorem range_sound {xCount yCount zCount maximum : ℕ}
    (checked : verify xCount yCount zCount maximum = true) (n : ℕ) (bounded : n ≤ maximum) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x^2 + y^2/2 + z^4/8 = n := by
  let target := (1 <<< (maximum+1))-1
  have equal : fullMask xCount yCount zCount &&& target = target := of_decide_eq_true checked
  have hit := congrArg (fun m => Nat.testBit m n) equal
  have flag : target.testBit n = true := by
    dsimp [target]
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Nat.lt_succ_of_le bounded)
  rw [Nat.testBit_land, flag, Bool.and_true] at hit
  exact mask_sound hit

set_option maxRecDepth 23000 in
set_option maxHeartbeats 50000000 in
private theorem checked_million : verify 1001 1414 25 1000000 = true := by decide +kernel

private theorem floor_square (y : ℕ) : y^2/2 = 2*(y^2/4) := by
  have remainder : y^2%4 < 2 := by
    rw [Nat.pow_mod]
    exact (show ∀ i : Fin 4, i.val^2%4 < 2 by decide +kernel)
      ⟨y%4,Nat.mod_lt _ (by decide)⟩
  omega

private theorem floor_fourth (z : ℕ) : z^4/8 = 2*(z^4/16) := by
  have remainder : z^4%16 < 8 := by
    rw [Nat.pow_mod]
    exact (show ∀ i : Fin 16, i.val^4%16 < 8 by decide +kernel)
      ⟨z%16,Nat.mod_lt _ (by decide)⟩
  omega

/-- For even integers in the tail, halve the representation and use an even square. -/
def H1 : Prop := ∀ m : ℕ, 500000 < m →
  ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = m

/-- For odd integers in the tail, subtract one and halve the representation. -/
def H2 : Prop := ∀ m : ℕ, 500000 ≤ m →
  ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = m

theorem main : H1 → H2 → OMA.R_oeis_a343387_R1.H2 := by
  intro evenTail oddTail n _
  by_cases small : n ≤ 1000000
  · exact range_sound checked_million n small
  · by_cases ev : n%2 = 0
    · obtain ⟨x,y,z,hy,hz,sum⟩ := evenTail (n/2) (by omega)
      refine ⟨2*x,y,z,hy,hz,?_⟩
      rw [floor_square, floor_fourth, show (2*x)^2 = 2*(2*x^2) by ring]
      omega
    · obtain ⟨x,y,z,hy,hz,sum⟩ := oddTail (n/2) (by omega)
      refine ⟨2*x+1,y,z,hy,hz,?_⟩
      rw [floor_square, floor_fourth, show (2*x+1)^2 = 2*(2*x*(x+1))+1 by ring]
      omega

end OMA.R_oeis_a343387_R1_H2_R1
