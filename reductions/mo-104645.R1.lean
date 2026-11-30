import OMAStatements.S_mo_104645
import Mathlib.Analysis.Matrix.Order

/-!
Completing the square gives the solution of every quadratic case.
A useful strict comparison for this argument is that if A+B is positive
semidefinite and A²−B² is positive definite, then A−B is positive definite.
Evaluate the difference of squares on each eigenvector of A−B. This rules
out the wrong signs of the eigenvalues of any candidate square root.
The remaining questions are existence and uniqueness in degrees at least three.
-/

namespace OMA.R_mo_104645_R1

open Matrix OMA.S_mo_104645
open scoped MatrixOrder

private theorem strict_difference {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (sum : (A+B).PosSemidef)
    (gap : (A^2-B^2).PosDef) : (A-B).PosDef := by
  let D := A-B
  let S := A+B
  have herm : D.IsHermitian := hA.sub hB
  apply herm.posDef_iff_eigenvalues_pos.mpr
  intro i
  let v := WithLp.ofLp (herm.eigenvectorBasis i)
  let ev := herm.eigenvalues i
  have eigen : D *ᵥ v = ev • v := herm.mulVec_eigenvectorBasis i
  have vn : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2
    (herm.eigenvectorBasis.orthonormal.ne_zero i)
  have dt : D.transpose = D := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using herm.eq
  have nonneg : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
    simpa only [star_trivial] using sum.dotProduct_mulVec_nonneg v
  have pos : 0 < v ⬝ᵥ ((A^2-B^2) *ᵥ v) := by
    simpa only [star_trivial] using gap.dotProduct_mulVec_pos vn
  have one : v ⬝ᵥ ((D*S) *ᵥ v) = ev * (v ⬝ᵥ (S *ᵥ v)) := by
    have left : v ᵥ* D = D *ᵥ v := by rw [← Matrix.vecMul_transpose D v,dt]
    rw [← mulVec_mulVec,dotProduct_mulVec,left,eigen,smul_dotProduct] <;> rfl
  have two : v ⬝ᵥ ((S*D) *ᵥ v) = ev * (v ⬝ᵥ (S *ᵥ v)) := by
    rw [← mulVec_mulVec,eigen,Matrix.mulVec_smul,dotProduct_smul]
    rfl
  have identity : D*S+S*D = (A^2-B^2)+(A^2-B^2) := by
    dsimp [D,S]
    noncomm_ring
  have alt := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => v ⬝ᵥ (M *ᵥ v)) identity
  simp only [Matrix.add_mulVec,dotProduct_add,one,two] at alt
  change 0 < ev
  by_contra! small
  have cross := mul_nonpos_of_nonpos_of_nonneg small nonneg
  linarith only [alt,cross,pos]

private theorem linear_formula {d : ℕ}
    (C : Fin 1 → Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    G C X = X-(C 0+C 0) := by
  simp [G]

private theorem linear_unique {d : ℕ}
    (C : Fin 1 → Matrix (Fin d) (Fin d) ℝ) (positive : ∀ i, (C i).PosDef) :
    ∃! X, X.PosDef ∧ G C X = 0 := by
  refine ⟨C 0+C 0,⟨(positive 0).add (positive 0),?_⟩,?_⟩
  · rw [linear_formula,sub_self]
  · intro Y hY
    exact sub_eq_zero.mp (by simpa only [linear_formula] using hY.2)

private theorem quadratic_formula {d : ℕ}
    (C : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    G C X = (X-C 1)^2 - ((C 1)^2+(C 0+C 0)) := by
  simp [G,Fin.sum_univ_two]
  noncomm_ring

private theorem quadratic_unique {d : ℕ}
    (C : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (positive : ∀ i, (C i).PosDef) :
    ∃! X, X.PosDef ∧ G C X = 0 := by
  let A := C 1
  let P := C 0+C 0
  let M := A^2+P
  let S := CFC.sqrt M
  have hA : A.PosDef := positive 1
  have hP : P.PosDef := (positive 0).add (positive 0)
  have hAsq : (A^2).PosSemidef := by
    simpa only [hA.isHermitian.eq,pow_two] using Matrix.posSemidef_conjTranspose_mul_self A
  have hM : M.PosSemidef := hAsq.add hP.posSemidef
  have hS : S.PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have square : S^2 = M := CFC.sq_sqrt M hM.nonneg
  have root : (S+A).PosDef := (by simpa only [add_comm] using hA.add_posSemidef hS)
  refine ⟨S+A,⟨root,?_⟩,?_⟩
  · rw [quadratic_formula]
    change (S+A-A)^2-M=0
    simp only [add_sub_cancel_right,square,sub_self]
  · intro Y proof
    let W := Y-A
    have squareW : W^2 = M := by
      apply sub_eq_zero.mp
      simpa only [quadratic_formula] using proof.2
    have sumW : (W+A).PosSemidef := by simpa [W] using proof.1.posSemidef
    have gapW : (W^2-A^2).PosDef := by
      rw [squareW,show M-A^2=P by dsimp [M]; abel]
      exact hP
    have positiveW : W.PosDef := by
      have stronger := strict_difference (proof.1.isHermitian.sub hA.isHermitian)
        hA.isHermitian sumW gapW
      simpa only [sub_add_cancel] using stronger.add hA
    have same : S = W := (CFC.sqrt_eq_iff M W hM.nonneg positiveW.posSemidef.nonneg).mpr
      (by simpa only [pow_two] using squareW)
    rw [same,show W+A=Y by simp [W]]

/-- Existence in degree at least three. -/
def H1 : Prop := ∀ d n : ℕ, 0 < d → 3 ≤ n →
  ∀ C : Fin n → Matrix (Fin d) (Fin d) ℝ, (∀ i, (C i).PosDef) →
    ∃ X, X.PosDef ∧ G C X = 0

/-- Uniqueness in degree at least three. -/
def H2 : Prop := ∀ d n : ℕ, 0 < d → 3 ≤ n →
  ∀ C : Fin n → Matrix (Fin d) (Fin d) ℝ, (∀ i, (C i).PosDef) →
    ∀ X Y, X.PosDef → Y.PosDef → G C X = 0 → G C Y = 0 → X = Y

theorem main : H1 → H2 → type_of% @OMA.S_mo_104645.main := by
  intro existsHigh uniqueHigh d n hd hn C pos
  by_cases high : 3 ≤ n
  · obtain ⟨X,pX,zX⟩ := existsHigh d n hd high C pos
    exact ⟨X,⟨pX,zX⟩,fun Y hY => uniqueHigh d n hd high C pos Y X hY.1 pX hY.2 zX⟩
  · have kinds : n = 1 ∨ n = 2 := by omega
    rcases kinds with rfl | rfl
    · exact linear_unique C pos
    · exact quadratic_unique C pos

end OMA.R_mo_104645_R1
