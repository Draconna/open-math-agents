import OMAStatements.S_mo_235236
import Mathlib

/-!
A countable sequence of dense open subsets of an uncountable product of
one-point compactifications admits two points in any open cylinder: one
with a coordinate at infinity and one with finite coordinates everywhere.
Choose the values in finitely many new coordinates at each refinement.
A coordinate outside their countable union can still be changed.

For the operator claim, choose an independent sequence of target basis
vectors for each input index under consideration. A finite coordinate
selects one vector and the coordinate at infinity sends the input to
zero. These partial isometries depend continuously on their parameters
in the weak operator topology. The preimage of the basis test is exactly
the non-Borel set constructed above.
-/

open Filter Set Topology Function
open scoped lp ENNReal InnerProductSpace OnePoint

namespace OperatorBorelProduct

private structure Assignment (ι : Type*) where
  domain : Finset ι
  value : ι → ℕ

private def cylinder {ι : Type*} (c : Assignment ι) : Set (ι → OnePoint ℕ) :=
  {x | ∀ i ∈ c.domain, x i = (c.value i : OnePoint ℕ)}

private theorem cylinder_open {ι : Type*} (c : Assignment ι) : IsOpen (cylinder c) := by
  change IsOpen ((c.domain : Set ι).pi (fun i => {(c.value i : OnePoint ℕ)}))
  apply isOpen_set_pi c.domain.finite_toSet
  intro i _
  have hopen : IsOpen ({c.value i} : Set ℕ) := isOpen_discrete _
  simpa using OnePoint.isOpenEmbedding_coe.isOpenMap {c.value i} hopen

private theorem cylinder_nonempty {ι : Type*} (c : Assignment ι) : (cylinder c).Nonempty :=
  ⟨fun i => (c.value i : OnePoint ℕ), by intro i _; rfl⟩

private def Extends {ι : Type*} (c d : Assignment ι) : Prop :=
  c.domain ⊆ d.domain ∧ ∀ i ∈ c.domain, d.value i = c.value i

private theorem extends_trans {ι : Type*} {c d e : Assignment ι}
    (cd : Extends c d) (de : Extends d e) : Extends c e :=
  ⟨cd.1.trans de.1, fun i hi => (de.2 i (cd.1 hi)).trans (cd.2 i hi)⟩

private theorem refine_open {ι : Type*} (c : Assignment ι)
    {U : Set (ι → OnePoint ℕ)} (openU : IsOpen U)
    (overlap : (cylinder c ∩ U).Nonempty) :
    ∃ d : Assignment ι, Extends c d ∧ cylinder d ⊆ U := by
  classical
  obtain ⟨x, hx, xU⟩ := overlap
  obtain ⟨I, W, hw, contained⟩ := isOpen_pi_iff.mp openU x xU
  have pick : ∀ i ∈ I, ∃ k : ℕ, (k : OnePoint ℕ) ∈ W i := by
    intro i hi
    obtain ⟨_, hW, ⟨k, rfl⟩⟩ :=
      OnePoint.denseRange_coe.inter_open_nonempty (W i) (hw i hi).1 ⟨x i,(hw i hi).2⟩
    exact ⟨k,hW⟩
  let newValue (i : ι) : ℕ := if i ∈ c.domain then c.value i
    else if hi : i ∈ I then (pick i hi).choose else 0
  refine ⟨⟨c.domain ∪ I,newValue⟩,⟨?_,?_⟩,?_⟩
  · intro i hi
    exact Finset.mem_union_left _ hi
  · intro i hi
    exact if_pos hi
  · intro y hy
    apply contained
    intro i hi
    have hi' : i ∈ I := hi
    have yi := hy i (Finset.mem_union_right _ hi')
    change y i = (newValue i : OnePoint ℕ) at yi
    rw [yi]
    by_cases old : i ∈ c.domain
    · rw [show newValue i = c.value i from if_pos old, ← hx i old]
      exact (hw i hi').2
    · simp only [newValue, if_neg old, dif_pos hi']
      exact (pick i hi').choose_spec

private theorem refine_dense {ι : Type*} (c : Assignment ι)
    {U : Set (ι → OnePoint ℕ)} (openU : IsOpen U) (denseU : Dense U) :
    ∃ d : Assignment ι, Extends c d ∧ cylinder d ⊆ U :=
  refine_open c openU (by
    exact denseU.inter_open_nonempty _ (cylinder_open c) (cylinder_nonempty c))

private theorem chains_agree {ι : Type*} {seq : ℕ → Assignment ι}
    (chain : ∀ n, Extends (seq n) (seq (n+1))) {a b : ℕ} (le : a ≤ b) :
    Extends (seq a) (seq b) := by
  induction le with
  | refl => exact ⟨fun _ h => h,fun _ _ => rfl⟩
  | step _ ih => exact extends_trans ih (chain _)

private def hitsInfinity {ι : Type*} : Set (ι → OnePoint ℕ) :=
  {x | ∃ i, x i = (OnePoint.infty : OnePoint ℕ)}

private theorem dense_sequence_points {ι : Type*} (uncountable : ¬ Countable ι)
    {U : Set (ι → OnePoint ℕ)} (openU : IsOpen U) (nonemptyU : U.Nonempty)
    (D : ℕ → Set (ι → OnePoint ℕ)) (op : ∀ n, IsOpen (D n)) (dn : ∀ n, Dense (D n)) :
    (∃ x ∈ U, (∀ n, x ∈ D n) ∧ x ∈ hitsInfinity) ∧
    (∃ x ∈ U, (∀ n, x ∈ D n) ∧ x ∉ hitsInfinity) := by
  classical
  obtain ⟨c,_,cU⟩ := refine_open (⟨∅,fun _ => 0⟩ : Assignment ι) openU
    (by simpa [cylinder] using nonemptyU)
  let seq : ℕ → Assignment ι :=
    Nat.rec c (fun n prev => (refine_dense prev (op n) (dn n)).choose)
  have chain (n : ℕ) : Extends (seq n) (seq (n+1)) :=
    (refine_dense (seq n) (op n) (dn n)).choose_spec.1
  have inside (n : ℕ) : cylinder (seq (n+1)) ⊆ D n :=
    (refine_dense (seq n) (op n) (dn n)).choose_spec.2
  have occupied : (⋃ n : ℕ, ((seq n).domain : Set ι)).Countable :=
    Set.countable_iUnion fun n => (seq n).domain.finite_toSet.countable
  obtain ⟨fresh,hfresh⟩ : ∃ i : ι, ∀ n, i ∉ (seq n).domain := by
    by_contra! h
    apply uncountable
    have eq : (⋃ n : ℕ, ((seq n).domain : Set ι)) = Set.univ :=
      Set.eq_univ_of_forall fun i => Set.mem_iUnion.2 (h i)
    rwa [eq, Set.countable_univ_iff] at occupied
  let filled (i : ι) : ℕ := if h : ∃ n, i ∈ (seq n).domain then
    (seq h.choose).value i else 0
  let point : ι → OnePoint ℕ := fun i => filled i
  have fits (n : ℕ) : point ∈ cylinder (seq n) := by
    intro i hi
    let found : ∃ k, i ∈ (seq k).domain := ⟨n,hi⟩
    change (filled i : OnePoint ℕ) = ((seq n).value i : OnePoint ℕ)
    simp only [filled, dif_pos found]
    rcases le_total found.choose n with early | late
    · exact congrArg (fun k : ℕ => (k : OnePoint ℕ)) ((chains_agree chain early).2 i found.choose_spec).symm
    · exact congrArg (fun k : ℕ => (k : OnePoint ℕ)) ((chains_agree chain late).2 i hi)
  let changed := Function.update point fresh (OnePoint.infty : OnePoint ℕ)
  have fitsChanged (n : ℕ) : changed ∈ cylinder (seq n) := by
    intro i hi
    have ne : i ≠ fresh := fun eq => hfresh n (eq ▸ hi)
    simpa only [changed,Function.update_of_ne ne] using fits n i hi
  have hits : changed ∈ hitsInfinity := ⟨fresh,Function.update_self _ _ _⟩
  have misses : point ∉ hitsInfinity := by
    rintro ⟨i,hi⟩
    exact OnePoint.coe_ne_infty (filled i) hi
  exact ⟨⟨changed,cU (fitsChanged 0),fun n => inside n (fitsChanged (n+1)),hits⟩,
    ⟨point,cU (fits 0),fun n => inside n (fits (n+1)),misses⟩⟩

theorem infinity_not_borel {ι : Type*} (uncountable : ¬ Countable ι) :
    ¬ @MeasurableSet (ι → OnePoint ℕ) (borel (ι → OnePoint ℕ)) hitsInfinity := by
  classical
  borelize (ι → OnePoint ℕ)
  intro measurable
  obtain ⟨U,openU,agree⟩ := measurable.residualEq_isOpen
  have agrees : {x | x ∈ hitsInfinity ↔ x ∈ U} ∈ residual (ι → OnePoint ℕ) := by
    filter_upwards [agree] with x hx
    exact iff_of_eq hx
  obtain ⟨S,op,dn,ct,covered⟩ := mem_residual_iff.mp agrees
  let T : Set (Set (ι → OnePoint ℕ)) := insert Set.univ S
  have ctT : T.Countable := ct.insert _
  obtain ⟨D,hrange⟩ := ctT.exists_eq_range ⟨Set.univ,Set.mem_insert _ _⟩
  have dmem (n : ℕ) : D n ∈ T := hrange ▸ Set.mem_range_self n
  have dopen (n : ℕ) : IsOpen (D n) := by
    rcases Set.mem_insert_iff.mp (dmem n) with eq | hs
    · rw [eq]; exact isOpen_univ
    · exact op _ hs
  have ddense (n : ℕ) : Dense (D n) := by
    rcases Set.mem_insert_iff.mp (dmem n) with eq | hs
    · rw [eq]; exact dense_univ
    · exact dn _ hs
  have matching {x : ι → OnePoint ℕ} (every : ∀ n, x ∈ D n) :
      x ∈ hitsInfinity ↔ x ∈ U := by
    apply covered
    apply Set.mem_sInter.2
    intro s hs
    have inT : s ∈ T := Set.mem_insert_of_mem _ hs
    obtain ⟨n,rfl⟩ := Set.mem_range.1 (hrange.symm ▸ inT)
    exact every n
  by_cases nonemptyU : U.Nonempty
  · obtain ⟨_,⟨x,hU,allD,misses⟩⟩ := dense_sequence_points uncountable openU nonemptyU D dopen ddense
    exact misses ((matching allD).2 hU)
  · obtain ⟨⟨x,_,allD,hits⟩,_⟩ := dense_sequence_points uncountable isOpen_univ
      Set.univ_nonempty D dopen ddense
    exact nonemptyU ⟨x,(matching allD).1 hits⟩

end OperatorBorelProduct

namespace OperatorBorelTransfer

private noncomputable abbrev Coordinates (ι : Type*) := lp (fun _ : ι => ℂ) 2

private noncomputable def copied {A I : Type*} (s t : A ↪ I)
    (x : Coordinates I) (i : I) : ℂ :=
  Function.extend t (fun a => x (s a)) (fun _ => 0) i

private theorem copied_target {A I : Type*} (s t : A ↪ I) (x : Coordinates I) (a : A) :
    copied s t x (t a) = x (s a) :=
  t.injective.extend_apply _ _ _

private theorem copied_outside {A I : Type*} (s t : A ↪ I) (x : Coordinates I) {i : I}
    (out : i ∉ Set.range t) : copied s t x i = 0 :=
  Function.extend_apply' _ _ _ out

private theorem positive_two : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private theorem copied_hasSum {A I : Type*} (s t : A ↪ I) (x : Coordinates I) :
    HasSum (fun i => ‖copied s t x i‖ ^ (2 : ℝ≥0∞).toReal)
      (∑' a, ‖x (s a)‖ ^ (2 : ℝ≥0∞).toReal) := by
  have summable : Summable (fun i => ‖x i‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp x).summable positive_two
  have sub : Summable (fun a => ‖x (s a)‖ ^ (2 : ℝ≥0∞).toReal) :=
    summable.comp_injective s.injective
  apply (t.injective.hasSum_iff (fun i out => by simp [copied_outside s t x out])).mp
  simpa only [Function.comp_def,copied_target] using sub.hasSum

private noncomputable def copyLp {A I : Type*} (s t : A ↪ I) (x : Coordinates I) :
    Coordinates I :=
  ⟨copied s t x,memℓp_gen (copied_hasSum s t x).summable⟩

private theorem copyLp_norm_le {A I : Type*} (s t : A ↪ I) (x : Coordinates I) :
    ‖copyLp s t x‖ ≤ ‖x‖ := by
  apply lp.norm_le_of_tsum_le positive_two (norm_nonneg _)
  rw [lp.norm_rpow_eq_tsum positive_two]
  change (∑' i, ‖copied s t x i‖ ^ (2 : ℝ≥0∞).toReal) ≤ _
  rw [(copied_hasSum s t x).tsum_eq]
  have summable : Summable (fun i => ‖x i‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp x).summable positive_two
  exact (summable.comp_injective s.injective).tsum_le_tsum_of_inj s s.injective
    (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (fun _ => le_rfl) summable

private noncomputable def copyLinear {A I : Type*} (s t : A ↪ I) :
    Coordinates I →ₗ[ℂ] Coordinates I where
  toFun := copyLp s t
  map_add' := by
    intro x y
    ext i
    change copied s t (x+y) i = copied s t x i + copied s t y i
    by_cases located : i ∈ Set.range t
    · obtain ⟨a,rfl⟩ := located
      simp [copied_target]
    · simp [copied_outside s t _ located]
  map_smul' := by
    intro r x
    ext i
    change copied s t (r • x) i = r • copied s t x i
    by_cases located : i ∈ Set.range t
    · obtain ⟨a,rfl⟩ := located
      simp [copied_target]
    · simp [copied_outside s t _ located]

private noncomputable def copyContinuous {A I : Type*} (s t : A ↪ I) :
    Coordinates I →L[ℂ] Coordinates I :=
  (copyLinear s t).mkContinuous 1 (fun x => by
    change ‖copyLp s t x‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using copyLp_norm_le s t x)

private theorem copy_single_in {A I : Type*} [DecidableEq I] (s t : A ↪ I) (a : A) :
    copyContinuous s t (lp.single 2 (s a) (1 : ℂ)) = lp.single (E := fun _ : I => ℂ) 2 (t a) (1 : ℂ) := by
  ext i
  change copied s t (lp.single 2 (s a) (1 : ℂ)) i = lp.single (E := fun _ : I => ℂ) 2 (t a) (1 : ℂ) i
  by_cases located : i ∈ Set.range t
  · obtain ⟨b,rfl⟩ := located
    rw [copied_target]
    by_cases same : b = a
    · subst b
      simp [lp.single_apply]
    · have hs : s b ≠ s a := fun eq => same (s.injective eq)
      have ht : t b ≠ t a := fun eq => same (t.injective eq)
      simp [lp.single_apply,hs,ht]
  · rw [copied_outside s t _ located]
    have diff : t a ≠ i := fun eq => located ⟨a,eq⟩
    simp [lp.single_apply,diff]

private theorem copy_single_out {A I : Type*} [DecidableEq I] (s t : A ↪ I)
    (i : I) (out : i ∉ Set.range s) :
    copyContinuous s t (lp.single 2 i (1 : ℂ)) = 0 := by
  ext k
  change copied s t (lp.single 2 i (1 : ℂ)) k = 0
  by_cases located : k ∈ Set.range t
  · obtain ⟨a,rfl⟩ := located
    rw [copied_target]
    have diff : s a ≠ i := fun eq => out ⟨a,eq⟩
    simp [lp.single_apply,diff]
  · exact copied_outside s t _ located

end OperatorBorelTransfer

open OMA.S_mo_235236

namespace OperatorBorelTransfer

private abbrev Parameters {ι : Type*} (J : Set ι) := J → OnePoint ℕ

private def Active {ι : Type*} {J : Set ι} (f : Parameters J) :=
  {pair : J × ℕ // f pair.1 = (pair.2 : OnePoint ℕ)}

private def inputSlot {ι : Type*} {J : Set ι} (f : Parameters J) : Active f ↪ ι where
  toFun a := a.val.1.val
  inj' := by
    intro a b same
    have eqIndex : a.val.1 = b.val.1 := Subtype.ext same
    have eqOnePoint : (a.val.2 : OnePoint ℕ) = b.val.2 :=
      a.prop.symm.trans ((congrArg f eqIndex).trans b.prop)
    exact Subtype.ext (Prod.ext eqIndex (OnePoint.coe_injective eqOnePoint))

private def outputSlot {ι : Type*} {J : Set ι} (slots : J × ℕ ↪ ι)
    (f : Parameters J) : Active f ↪ ι :=
  ⟨fun a => slots a.val, fun _ _ eq => Subtype.ext (slots.injective eq)⟩

private noncomputable def frame {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) {J : Set ι} (slots : J × ℕ ↪ ι) (f : Parameters J) :
    Operators H :=
  e.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((copyContinuous (inputSlot f) (outputSlot slots f)).comp
      e.repr.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem frame_contracts {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) {J : Set ι} (slots : J × ℕ ↪ ι) (f : Parameters J) (x : H) :
    ‖frame e slots f x‖ ≤ ‖x‖ := by
  change ‖e.repr.symm (copyLp (inputSlot f) (outputSlot slots f) (e.repr x))‖ ≤ ‖x‖
  rw [e.repr.symm.norm_map,← e.repr.norm_map x]
  exact copyLp_norm_le _ _ _

private theorem frame_here {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) {J : Set ι} (slots : J × ℕ ↪ ι)
    (f : Parameters J) (j : J) (n : ℕ) (picked : f j = (n : OnePoint ℕ)) :
    frame e slots f (e j.val) = e (slots (j,n)) := by
  classical
  let a : Active f := ⟨(j,n),picked⟩
  change e.repr.symm (copyContinuous (inputSlot f) (outputSlot slots f) (e.repr (e j.val))) = _
  rw [e.repr_self]
  have one := copy_single_in (inputSlot f) (outputSlot slots f) a
  change copyContinuous (inputSlot f) (outputSlot slots f) (lp.single 2 j.val (1 : ℂ)) =
    lp.single 2 (slots (j,n)) (1 : ℂ) at one
  rw [one,e.repr_symm_single]

private theorem frame_missing {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) {J : Set ι} (slots : J × ℕ ↪ ι)
    (f : Parameters J) (i : ι) (absent : ∀ j : J, j.val = i → f j = (OnePoint.infty : OnePoint ℕ)) :
    frame e slots f (e i) = 0 := by
  classical
  have out : i ∉ Set.range (inputSlot f) := by
    rintro ⟨a,h⟩
    exact OnePoint.coe_ne_infty a.val.2 (a.prop.symm.trans (absent a.val.1 h))
  change e.repr.symm (copyContinuous (inputSlot f) (outputSlot slots f) (e.repr (e i))) = 0
  rw [e.repr_self,copy_single_out _ _ _ out,map_zero]

private theorem coordinate_zero {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) (y : H) :
    Tendsto (fun i => e.repr y i) cofinite (𝓝 0) := by
  have sq : Tendsto (fun i => ‖e.repr y i‖ ^ (2 : ℕ)) cofinite (𝓝 (0 : ℝ)) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      ((lp.memℓp (e.repr y)).summable positive_two).tendsto_cofinite_zero
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  filter_upwards [(Metric.tendsto_nhds.mp sq) (ε^2) (by positivity)] with i small
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at small
  rw [dist_zero_right]
  nlinarith [norm_nonneg (e.repr y i)]

private theorem basis_coeff_continuous {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) {J : Set ι} (slots : J × ℕ ↪ ι) (i : ι) (y : H) :
    Continuous (fun f : Parameters J => inner ℂ (frame e slots f (e i)) y) := by
  classical
  by_cases hi : i ∈ J
  · let j : J := ⟨i,hi⟩
    let component (point : OnePoint ℕ) : ℂ :=
      point.elim 0 (fun n => e.repr y (slots (j,n)))
    have componentContinuous : Continuous component := by
      apply (OnePoint.continuous_iff_from_nat component).mpr
      have inj : Function.Injective (fun n : ℕ => slots (j,n)) :=
        fun a b eq => (Prod.mk.inj (slots.injective eq)).2
      simpa only [← Nat.cofinite_eq_atTop,component,Function.comp_def,OnePoint.elim_infty,OnePoint.elim_some] using
        (coordinate_zero e y).comp inj.tendsto_cofinite
    have equation : (fun f : Parameters J => inner ℂ (frame e slots f (e i)) y) =
        (fun f : Parameters J => component (f j)) := by
      funext f
      rcases eq_or_ne (f j) (OnePoint.infty : OnePoint ℕ) with empty | notEmpty
      · rw [frame_missing e slots f i (fun k eq => by
          have same : k = j := Subtype.ext eq
          simpa only [same] using empty),empty,inner_zero_left]
        rfl
      · obtain ⟨n,hn⟩ := OnePoint.ne_infty_iff_exists.mp notEmpty
        change inner ℂ (frame e slots f (e j.val)) y = component (f j)
        rw [frame_here e slots f j n hn.symm,← e.repr_apply_apply,← hn]
        rfl
    rw [equation]
    exact componentContinuous.comp (continuous_apply j)
  · have equation : (fun f : Parameters J => inner ℂ (frame e slots f (e i)) y) =
        (fun _ : Parameters J => (0 : ℂ)) := by
      funext f
      rw [frame_missing e slots f i (fun j eq => (hi (eq ▸ j.prop)).elim),inner_zero_left]
    rw [equation]
    exact continuous_const

private theorem span_coeff_continuous {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) {J : Set ι} (slots : J × ℕ ↪ ι) (y : H)
    {x : H} (member : x ∈ Submodule.span ℂ (Set.range e)) :
    Continuous (fun f : Parameters J => inner ℂ (frame e slots f x) y) := by
  induction member using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact basis_coeff_continuous e slots i y
  | zero =>
      simpa only [map_zero,inner_zero_left] using
        (continuous_const : Continuous (fun _ : Parameters J => (0 : ℂ)))
  | add x z _ _ cx cz =>
      convert cx.add cz using 1
      funext f
      simp only [map_add,inner_add_left,Pi.add_apply]
  | smul c x _ cx =>
      have constant : Continuous (fun _ : Parameters J => (starRingEnd ℂ) c) := continuous_const
      convert constant.mul cx using 1
      funext f
      simp only [map_smul,inner_smul_left,Pi.mul_apply]

private theorem coefficients_continuous
    {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) {J : Set ι} (slots : J × ℕ ↪ ι) (x y : H) :
    Continuous (fun f : Parameters J => inner ℂ (frame e slots f x) y) := by
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε,hε,eu⟩ := Metric.mem_uniformity_dist.mp hu
  have dense : Dense (Submodule.span ℂ (Set.range e) : Set H) := by
    rw [dense_iff_closure_eq]
    have equality := congrArg (fun S : Submodule ℂ H => (S : Set H)) e.dense_span
    rw [Submodule.topologicalClosure_coe] at equality
    rw [equality]
    ext w
    simp
  obtain ⟨z,hz,belongs⟩ := Metric.dense_iff.mp dense x (ε/(‖y‖+1))
    (div_pos hε (by positivity))
  have distance : ‖x-z‖ < ε/(‖y‖+1) := by
    rw [← dist_eq_norm,dist_comm]
    exact hz
  refine ⟨_,span_coeff_continuous e slots y belongs,fun f => eu ?_⟩
  change dist (inner ℂ (frame e slots f x) y) (inner ℂ (frame e slots f z) y) < ε
  rw [dist_eq_norm,← inner_sub_left,← map_sub]
  calc
    ‖inner ℂ (frame e slots f (x-z)) y‖ ≤ ‖frame e slots f (x-z)‖ * ‖y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x-z‖ * (‖y‖+1) := mul_le_mul (frame_contracts e slots f _) (by linarith)
      (norm_nonneg _) (norm_nonneg _)
    _ < ε := (lt_div_iff₀ (by positivity)).mp distance

theorem frame_weakly_continuous
    {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) {J : Set ι} (slots : J × ℕ ↪ ι) :
    @Continuous (Parameters J) (Operators H) inferInstance (weakOperatorTopology H) (frame e slots) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun xy => coefficients_continuous e slots xy.1 xy.2

end OperatorBorelTransfer

namespace OperatorBorelApplication

open OMA.S_mo_235236 OperatorBorelTransfer
open scoped Cardinal

private theorem strong_open {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) (J : Set ι) :
    @IsOpen (Operators H) (strongOperatorTopology H) (basisTest e J) := by
  letI : TopologicalSpace (Operators H) := strongOperatorTopology H
  change IsOpen (basisTest e J)
  have shape : basisTest e J =
      ⋃ j : J, {T : Operators H | ‖T (e j.val)‖ < 1} := by
    ext T
    simp [basisTest]
  rw [shape]
  apply isOpen_iUnion
  intro j
  have evaluation : Continuous (fun T : Operators H => T (e j.val)) :=
    (continuous_apply (e j.val)).comp continuous_induced_dom
  exact isOpen_lt evaluation.norm continuous_const

private theorem slot_embedding {ι : Type} (J : Set ι) (large : ¬ Countable J) :
    Nonempty (J × ℕ ↪ ι) := by
  haveI : Infinite J := by
    by_contra! finite
    letI : Finite J := finite
    exact large inferInstance
  have aux : Cardinal.mk J ≤ Cardinal.mk ι := Cardinal.mk_le_of_injective Subtype.val_injective
  apply (Cardinal.le_def (J × ℕ) ι).mp
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat, Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk J)]
  exact aux

private theorem test_preimage
    {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) {J : Set ι} (slots : J × ℕ ↪ ι) :
    (frame e slots) ⁻¹' basisTest e J = OperatorBorelProduct.hitsInfinity := by
  classical
  ext f
  change (∃ i ∈ J, ‖frame e slots f (e i)‖ < 1) ↔ ∃ j : J, f j = (OnePoint.infty : OnePoint ℕ)
  constructor
  · rintro ⟨i,hi,small⟩
    let j : J := ⟨i,hi⟩
    refine ⟨j,?_⟩
    by_contra nonempty
    obtain ⟨n,hn⟩ := OnePoint.ne_infty_iff_exists.mp nonempty
    change ‖frame e slots f (e j.val)‖ < 1 at small
    rw [frame_here e slots f j n hn.symm,e.orthonormal.norm_eq_one] at small
    exact (lt_irrefl _ small)
  · rintro ⟨j,hj⟩
    refine ⟨j.val,j.prop,?_⟩
    rw [frame_missing e slots f j.val (fun k eq => by
      have same : k = j := Subtype.ext eq
      simpa only [same] using hj),norm_zero]
    norm_num

end OperatorBorelApplication

theorem OMA.solution : type_of% @OMA.S_mo_235236.main := by
  intro ι H _ _ _ e J large _
  refine ⟨OperatorBorelApplication.strong_open e J,?_⟩
  obtain ⟨slots⟩ := OperatorBorelApplication.slot_embedding J large
  letI : TopologicalSpace (Operators H) := weakOperatorTopology H
  letI : MeasurableSpace (Operators H) := borel (Operators H)
  letI : BorelSpace (Operators H) := ⟨rfl⟩
  borelize (J → OnePoint ℕ)
  change ¬ MeasurableSet (basisTest e J)
  intro measurable
  have continuous := OperatorBorelTransfer.frame_weakly_continuous e slots
  have preimage := continuous.measurable measurable
  rw [OperatorBorelApplication.test_preimage] at preimage
  exact OperatorBorelProduct.infinity_not_borel large preimage
