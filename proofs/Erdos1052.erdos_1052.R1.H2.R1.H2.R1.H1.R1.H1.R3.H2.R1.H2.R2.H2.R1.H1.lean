import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
The exponent class four modulo eight forces 313 from the 137089 shift.
The ordinary support then has abundance strictly above two.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private theorem not_repeated_below {S : Finset ℕ}
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (admissible : ∏ z ∈ S, ((z : ℚ) + 1) / (z - 2 - (S.card : ℚ)) ≤ 2101 / 2097)
    {p : ℕ} (low : p < 400) : p ∉ S := by
  intro pm
  have gap (z : ℕ) (zm : z ∈ S) : (S.card : ℚ) + 3 ≤ z := by
    exact_mod_cast size z zm
  have pos (z : ℕ) (zm : z ∈ S) : (0 : ℚ) < z - 2 - (S.card : ℚ) := by
    linarith [gap z zm]
  have factor (z : ℕ) (zm : z ∈ S) : (1 : ℚ) ≤ (z + 1) / (z - 2 - (S.card : ℚ)) := by
    rw [le_div_iff₀ (pos z zm)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have single := Finset.prod_le_prod_of_subset_of_one_le
    (f := fun z : ℕ => ((z : ℚ) + 1) / (z - 2 - (S.card : ℚ)))
    (Finset.singleton_subset_iff.mpr pm)
    (fun z zm => zero_le_one.trans (factor z (Finset.singleton_subset_iff.mpr pm zm)))
    (fun z zm _ => factor z zm)
  have h := single.trans admissible
  rw [Finset.prod_singleton, div_le_iff₀ (pos p pm)] at h
  have lowQ : (p : ℚ) < 400 := by exact_mod_cast low
  linarith [Nat.cast_nonneg (α := ℚ) S.card]

private def core : Finset ℕ := {3, 5, 7, 19, 31, 223, 313}

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R2_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ S hS size adm _ h3 h5 h7 h19 _ _ _ h31 _ h223 _ repeated _ _ _ he
  exfalso
  have n0 : n ≠ 0 := hn.2.ne'
  obtain ⟨rp, _, rsq⟩ := (hS 137089).mp repeated
  have rd : 137089 ∣ n := (dvd_pow_self 137089 (by norm_num : 2 ≠ 0)).trans rsq
  have shift : (137089 : ℕ) ^ 4 + 1 ∣ 137089 ^ n.factorization 137089 + 1 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R2_H2_R1.layer (by simpa using he)
  have step : 313 ∣ (137089 : ℕ) ^ 4 + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    decide +kernel
  have h313prod := step.trans (shift.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R2_H2_R1.ufac hn rp rd))
  have p313 : Nat.Prime 313 := by norm_num
  have h313 : 313 ∣ n := (p313.dvd_mul.mp h313prod).resolve_left (by norm_num)
  have enter (p : ℕ) (prime : p.Prime) (p2 : p ≠ 2) (pd : p ∣ n) (lo : p < 400) :
      p ∈ n.primeFactors ∧ n.factorization p = 1 := by
    refine ⟨Nat.mem_primeFactors.mpr ⟨prime, pd, n0⟩, ?_⟩
    have hpos := prime.factorization_pos_of_dvd n0 pd
    have hsmall := not_repeated_below (fun r rm => (size r rm).2) adm lo
    have no : ¬ 2 ≤ n.factorization p := fun h =>
      hsmall ((hS p).mpr ⟨prime, p2, (prime.pow_dvd_iff_le_factorization n0).mpr h⟩)
    exact le_antisymm (le_of_not_gt no) (Nat.succ_le_of_lt hpos)
  have support : ∀ p ∈ core, p ∈ n.primeFactors ∧ n.factorization p = 1 := by
    intro p pm
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact enter 3 (by norm_num) (by norm_num) h3 (by norm_num)
    · exact enter 5 (by norm_num) (by norm_num) h5 (by norm_num)
    · exact enter 7 (by norm_num) (by norm_num) h7 (by norm_num)
    · exact enter 19 (by norm_num) (by norm_num) h19 (by norm_num)
    · exact enter 31 (by norm_num) (by norm_num) h31 (by norm_num)
    · exact enter 223 (by norm_num) (by norm_num) h223 (by norm_num)
    · exact enter 313 p313 (by norm_num) h313 (by norm_num)
  have sub : core ⊆ n.primeFactors := fun p pm => (support p pm).1
  have leftCore : ∏ p ∈ core, (1 + p ^ n.factorization p) = 8642887680 := by
    calc
      _ = ∏ p ∈ core, (1 + p) := Finset.prod_congr rfl fun p pm => by
        rw [(support p pm).2, pow_one]
      _ = _ := by decide +kernel
  have rightCore : ∏ p ∈ core, p ^ n.factorization p = 4316719155 := by
    calc
      _ = ∏ p ∈ core, p := Finset.prod_congr rfl fun p pm => by rw [(support p pm).2, pow_one]
      _ = _ := by decide +kernel
  let tail := ∏ p ∈ n.primeFactors \ core, p ^ n.factorization p
  let tail' := ∏ p ∈ n.primeFactors \ core, (1 + p ^ n.factorization p)
  have ht : tail ≤ tail' := Finset.prod_le_prod' fun p _ => Nat.le_add_left _ _
  have htpos : 0 < tail := Finset.prod_pos fun p pm =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp pm).1).pos _
  have nEq : n = tail * 4316719155 := by
    have h := prod_primeFactors_pow_self n0
    rw [← Finset.prod_sdiff sub, rightCore] at h
    exact h.symm
  have twoEq : tail' * 8642887680 = 2 * n := by
    have h := prod_eq_two_mul hn
    rw [← Finset.prod_sdiff sub, leftCore] at h
    exact h
  have contradiction : 2 * n < 2 * n := by
    calc
      _ = tail * (2 * 4316719155) :=
        (congrArg (fun k : ℕ => 2 * k) nEq).trans (mul_left_comm _ _ _)
      _ < tail * 8642887680 := Nat.mul_lt_mul_of_pos_left (by norm_num) htpos
      _ ≤ tail' * 8642887680 := Nat.mul_le_mul_right _ ht
      _ = _ := twoEq
  exact (lt_irrefl _ contradiction).elim

