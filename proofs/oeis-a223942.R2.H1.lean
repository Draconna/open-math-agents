import OMAReductions.R_oeis_a223942_R2

namespace A223942FiniteRoots

private def candidates : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,53]

private def residue (q e p : ℕ) : ℕ :=
  q^(e%64)*(q^(e/64))^64 % p

private theorem residue_eq (q e p : ℕ) : residue q e p = q^e % p := by
  unfold residue
  rw [← pow_mul, ← pow_add, Nat.mul_comm (e/64), Nat.mod_add_div]

private def witness (p q : ℕ) : Bool :=
  decide (q.Prime ∧ q ≠ p ∧ q^2 ≤ 7*p) &&
    (p-1).primeFactorsList.all (fun r => residue q ((p-1)/r) p != 1%p)

private theorem sound {p q : ℕ} (hp : p.Prime) (checked : witness p q = true) :
    ∃ x : ℕ, x.Prime ∧ x ≠ p ∧ orderOf (x : ZMod p) = p-1 ∧ x^2 ≤ 7*p := by
  simp only [witness, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    bne_iff_ne, residue_eq] at checked
  obtain ⟨⟨hq,distinct,bound⟩,tests⟩ := checked
  let : Fact p.Prime := ⟨hp⟩
  have nonzero : (q : ZMod p) ≠ 0 := by
    intro zero
    have cases := (Nat.dvd_prime hq).mp ((ZMod.natCast_eq_zero_iff q p).mp zero)
    exact distinct (cases.resolve_left hp.ne_one).symm
  have pLarge := hp.two_le
  refine ⟨q,hq,distinct,?_,bound⟩
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one nonzero)
  intro r hr divides equal
  have member := (Nat.mem_primeFactorsList (by omega : p-1 ≠ 0)).mpr ⟨hr,divides⟩
  exact tests r member ((ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by simpa using equal))

private def check (p : ℕ) : Bool :=
  p < 2 || [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53].any
    (fun d => d<p && p%d == 0) || candidates.any (witness p)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked : (List.range 2792).all check = true := by decide +kernel

theorem exactStep : OMA.R_oeis_a223942_R2.H1 := by
  intro p primeP bound
  have passes := (List.all_eq_true.mp checked) p (List.mem_range.mpr (by omega))
  simp only [check, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    beq_iff_eq] at passes
  rcases passes with (small | ⟨d,member,proper,divides⟩) | ⟨q,_,verified⟩
  · have lower := primeP.two_le
    omega
  · have lower : 1 < d := by simp at member; omega
    exact False.elim ((Nat.prime_def_lt'.mp primeP).2 d lower proper (Nat.dvd_of_mod_eq_zero divides))
  · exact sound primeP verified

end A223942FiniteRoots

theorem OMA.solution : OMA.R_oeis_a223942_R2.H1 := A223942FiniteRoots.exactStep

