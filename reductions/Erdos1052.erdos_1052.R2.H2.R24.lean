import OMAReductions.R_Erdos1052_erdos_1052_R2
import Mathlib

/-!
# Erdős 1052 with two uncancelled simple primes

If all but two simple primes can be cancelled, the binary numerator
divides a fixed denominator times those two primes. Three factors
larger than that denominator are impossible. Factoring the binary
numerator along odd divisors of its exponent leaves at most two odd
prime factors in a sufficiently large exponent. If there are two,
the binary part itself has a bounded Fermat value.

The core product expansion is reused from the one-residual-prime proof.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R24

open Finset

private theorem cancel_prime_dvd {D Q A B : ℕ} (hQ : 0 < Q)
    (h : A * B ∣ D * Q) (hQA : Q ∣ A) : B ∣ D := by
  obtain ⟨j, hj⟩ := hQA
  obtain ⟨k, hk⟩ := h
  refine ⟨j * k, Nat.eq_of_mul_eq_mul_right hQ ?_⟩
  calc
    D * Q = (A * B) * k := hk
    _ = (B * (j * k)) * Q := by rw [hj]; ring

private theorem two_factors_exceed_one {D Q A B : ℕ} (hD : 0 < D)
    (hQ : Q.Prime) (hA : D < A) (hB : D < B) (h : A * B ∣ D * Q) : False := by
  by_cases hQA : Q ∣ A
  · exact (not_le_of_gt hB) (Nat.le_of_dvd hD (cancel_prime_dvd hQ.pos h hQA))
  · have hAD := (hQ.coprime_iff_not_dvd.mpr hQA).symm.dvd_of_dvd_mul_right
      ((dvd_mul_right A B).trans h)
    exact (not_le_of_gt hA) (Nat.le_of_dvd hD hAD)

theorem three_factors_exceed_two {D Q R A B C : ℕ} (hD : 0 < D)
    (hQ : Q.Prime) (hR : R.Prime) (hA : D < A) (hB : D < B) (hC : D < C)
    (h : A * B * C ∣ D * Q * R) : False := by
  have h' : A * (B * C) ∣ (D * R) * Q := by simpa [mul_assoc, mul_left_comm, mul_comm] using h
  by_cases hQA : Q ∣ A
  · exact two_factors_exceed_one hD hR hB hC (cancel_prime_dvd hQ.pos h' hQA)
  by_cases hQB : Q ∣ B
  · have hb : B * (A * C) ∣ (D * R) * Q := by simpa [mul_left_comm] using h'
    exact two_factors_exceed_one hD hR hA hC (cancel_prime_dvd hQ.pos hb hQB)
  have hQAB : ¬ Q ∣ A * B := fun hd => (hQ.dvd_mul.mp hd).elim hQA hQB
  have hab : A * B ∣ (D * R) * Q :=
    (dvd_mul_right (A * B) C).trans (by simpa [mul_right_comm] using h)
  have hab' := (hQ.coprime_iff_not_dvd.mpr hQAB).symm.dvd_of_dvd_mul_right hab
  exact two_factors_exceed_one hD hR hA hB hab'

private theorem odd_power_cofactor {D x r : ℕ} (hD : D ≤ x) (hx : 2 ≤ x)
    (hr : Odd r) (hr1 : 1 < r) : ∃ V : ℕ, x ^ r + 1 = (x + 1) * V ∧ D < V := by
  obtain ⟨V, eq⟩ := hr.nat_add_dvd_pow_add_pow (x := x) (y := 1)
  rw [one_pow] at eq
  refine ⟨V, eq, ?_⟩
  by_contra! hv
  have hr3 : 3 ≤ r := by obtain ⟨k, hk⟩ := hr; omega
  have hx2 : x + 1 ≤ x ^ 2 := by nlinarith
  have hlow : x ^ 3 ≤ x ^ r := pow_le_pow_right₀ (by omega) hr3
  have hhigh : (x + 1) * V ≤ x ^ 3 := calc
    _ ≤ (x + 1) * x := Nat.mul_le_mul_left _ (hv.trans hD)
    _ ≤ x ^ 2 * x := Nat.mul_le_mul_right _ hx2
    _ = x ^ 3 := by ring
  omega

theorem small_base_of_two_odd_factors {D Q R m p q : ℕ} (hD : 0 < D)
    (hQ : Q.Prime) (hR : R.Prime) (hm : 0 < m)
    (hp : Odd p) (hq : Odd q) (hp1 : 1 < p) (hq1 : 1 < q)
    (h : 2 ^ (m * p * q) + 1 ∣ D * Q * R) : 2 ^ m + 1 ≤ D := by
  by_contra! hlarge
  have hx : 2 ≤ (2 : ℕ) ^ m := by
    simpa using (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (show 1 ≤ m by omega))
  have hy : (2 : ℕ) ^ m ≤ 2 ^ (m * p) := by
    exact pow_le_pow_right₀ (by decide) (by nlinarith)
  obtain ⟨V, hV, hv⟩ := odd_power_cofactor (show D ≤ 2 ^ m by omega) hx hp hp1
  obtain ⟨W, hW, hw⟩ := odd_power_cofactor (show D ≤ 2 ^ (m * p) from (by omega : D ≤ 2 ^ m).trans hy)
    (hx.trans hy) hq hq1
  rw [← pow_mul] at hV hW
  rw [hW, hV] at h
  exact three_factors_exceed_two hD hQ hR hlarge hv hw h

private theorem min_odd_factor_ne_two {n : ℕ} (hn : Odd n) : n.minFac ≠ 2 := by
  intro eq
  have hd : 2 ∣ n := eq ▸ n.minFac_dvd
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := hn
  omega

theorem exponent_shape_with_two_primes {D Q R A : ℕ} (hD : 0 < D)
    (hQ : Q.Prime) (hR : R.Prime) (hA : D ^ 3 < A)
    (h : 2 ^ A + 1 ∣ D * Q * R) :
    (∃ e : ℕ, A = 2 ^ e) ∨
    (∃ e p : ℕ, p.Prime ∧ p ≠ 2 ∧ A = 2 ^ e * p) ∨
    ∃ e p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧
      A = 2 ^ e * p * q ∧ 2 ^ (2 ^ e) + 1 ≤ D := by
  have hpos : 0 < A := by omega
  obtain ⟨e, u, hu, hex⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
  by_cases hu1 : u = 1
  · exact Or.inl ⟨e, by simpa [hu1] using hex⟩
  let p := u.minFac
  have hp : p.Prime := Nat.minFac_prime hu1
  have hp2 : p ≠ 2 := min_odd_factor_ne_two hu
  obtain ⟨v, hv⟩ : p ∣ u := u.minFac_dvd
  have hvodd : Odd v := by
    apply (Nat.odd_mul.mp (hv ▸ hu)).2
  by_cases hv1 : v = 1
  · exact Or.inr (Or.inl ⟨e, p, hp, hp2, by simpa [hv, hv1] using hex⟩)
  let q := v.minFac
  have hq : q.Prime := Nat.minFac_prime hv1
  have hq2 : q ≠ 2 := min_odd_factor_ne_two hvodd
  obtain ⟨w, hw⟩ : q ∣ v := v.minFac_dvd
  by_cases hw1 : w = 1
  · have heq : A = 2 ^ e * p * q := by simpa [hv, hw, hw1, mul_assoc] using hex
    refine Or.inr (Or.inr ⟨e, p, q, hp, hq, hp2, hq2, heq, ?_⟩)
    apply small_base_of_two_odd_factors hD hQ hR (by positivity : 0 < 2 ^ e)
      (hp.odd_of_ne_two hp2) (hq.odd_of_ne_two hq2) hp.one_lt hq.one_lt
    simpa [← heq] using h
  have hwpos : 0 < w := by
    by_contra! hz
    have he : w = 0 := by omega
    simp [he] at hw
    have hvpos : 0 < v := hvodd.pos
    omega
  have hwgt : 1 < w := by omega
  have hwv : w ∣ v := ⟨q, by simpa [mul_comm] using hw⟩
  have hvu : v ∣ u := ⟨p, by simpa [mul_comm] using hv⟩
  have hqw : q ≤ w := Nat.minFac_le_of_dvd hwgt hwv
  have hpw : p ≤ w := Nat.minFac_le_of_dvd hwgt (hwv.trans hvu)
  let m := 2 ^ e * w
  have hm : 0 < m := by dsimp [m]; positivity
  have hmw : w ≤ m := by
    have hb : 1 ≤ (2 : ℕ) ^ e := Nat.succ_le_of_lt (by positivity)
    dsimp [m]
    nlinarith
  have heq : A = m * p * q := by rw [hex, hv, hw]; dsimp [m]; ring
  have hmD : D < m := by
    by_contra! hmD
    have hpD := hpw.trans (hmw.trans hmD)
    have hqD := hqw.trans (hmw.trans hmD)
    have ha : A ≤ D ^ 3 := by
      rw [heq, pow_succ, pow_succ, pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul hmD hpD) hqD
    omega
  have lim := small_base_of_two_odd_factors hD hQ hR hm
    (hp.odd_of_ne_two hp2) (hq.odd_of_ne_two hq2) hp.one_lt hq.one_lt (by simpa [← heq] using h)
  have hpow : m < (2 : ℕ) ^ m := Nat.lt_two_pow_self
  omega

private abbrev coreProduct (c : ℕ) : ℕ :=
  ∏ p ∈ c.primeFactors,(1+p^c.factorization p)

private theorem coreProduct_pos (c : ℕ) : 0 < coreProduct c :=
  Finset.prod_pos fun _ _ => by positivity

theorem core_expansion {c a : ℕ} (oddC : Odd c) (positive : 0 < a) :
    (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p)) =
      (2^a+1)*coreProduct c := by
  have nc : c≠0 := by obtain ⟨t,eq⟩ := oddC; omega
  have noTwo : ¬ 2 ∣ c := by
    intro h
    have zero := Nat.dvd_iff_mod_eq_zero.mp h
    have one := Nat.odd_iff.mp oddC
    omega
  have twoOutside : 2 ∉ c.primeFactors :=
    fun h => noTwo (Nat.dvd_of_mem_primeFactors h)
  have twoPow : (2 : ℕ)^a≠0 := by positivity
  have expanded := Nat.factorization_mul twoPow nc
  have cTwo := Nat.factorization_eq_zero_of_not_dvd noTwo
  have exponentOfTwo : (2^a*c).factorization 2=a := by
    rw [expanded,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,cTwo,add_zero]
  have otherExponents (p : ℕ) (hp : p∈c.primeFactors) :
      (2^a*c).factorization p=c.factorization p := by
    have notTwo : p≠2 := fun eq => twoOutside (eq ▸ hp)
    have ev := Nat.Prime.factorization_pow (k := a) Nat.prime_two
    rw [expanded,Finsupp.add_apply,ev,Finsupp.single_eq_of_ne notTwo,zero_add]
  rw [Nat.primeFactors_mul twoPow nc,Nat.primeFactors_prime_pow positive.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert twoOutside,exponentOfTwo]
  unfold coreProduct
  rw [Nat.add_comm 1]
  congr 1
  apply Finset.prod_congr rfl
  exact fun p hp => by rw [otherExponents p hp]

private abbrev AdmissibleSupport (c a : ℕ) (S : Finset ℕ) : Prop :=
  let b := 2^a*c
  let u := ∏ q ∈ b.primeFactors,(1+q^b.factorization q)
  4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
    (∀ p ∈ S,p.Prime ∧ ¬ p ∣ b) ∧
    u*(∏ p ∈ S,(1+p))=(2*b)*(∏ p ∈ S,p)

private abbrev TwoPrimeCancellation (c : ℕ) (S F : Finset ℕ) (Q R : ℕ) : Prop :=
  F ⊆ S ∧ F ⊆ Icc 3 c ∧ Q ∈ S \ F ∧ R ∈ (S \ F).erase Q ∧
    (∏ p ∈ ((S \ F).erase Q).erase R, p) ∣ (∏ p ∈ S \ F, (p + 1))

private theorem residual_pair_divisibility {c a Q R : ℕ} {S F : Finset ℕ}
    (oddC : Odd c) (aPos : 0 < a) (unitary : AdmissibleSupport c a S)
    (cancellation : TwoPrimeCancellation c S F Q R) :
    2 ^ a + 1 ∣ (c * (∏ p ∈ F, p)) * Q * R := by
  obtain ⟨fS, _, hQ, hR, divProd⟩ := cancellation
  obtain ⟨_, _, primes, eq⟩ := unitary
  let T := ((S \ F).erase Q).erase R
  let P := ∏ p ∈ T, p
  let Fn := ∏ p ∈ F, (p + 1)
  let Fd := ∏ p ∈ F, p
  obtain ⟨W, hW⟩ := divProd
  change (∏ p ∈ S \ F, (p + 1)) = P * W at hW
  have tPos : 0 < P := prod_pos fun p hp =>
    (primes p ((erase_subset _ _).trans ((erase_subset _ _).trans sdiff_subset) hp)).1.pos
  have numerator : (∏ p ∈ S, (p + 1)) = Fn * (P * W) := by
    rw [← prod_sdiff (f := fun p => p + 1) fS, hW]
    change P * W * Fn = Fn * (P * W)
    ring
  have denominator : (∏ p ∈ S, p) = Fd * (Q * R * P) := by
    rw [← prod_sdiff (f := fun p : ℕ => p) fS,
      ← prod_erase_mul (S \ F) (fun p : ℕ => p) hQ,
      ← prod_erase_mul ((S \ F).erase Q) (fun p : ℕ => p) hR]
    change P * R * Q * Fd = Fd * (Q * R * P)
    ring
  change (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) at eq
  rw [core_expansion oddC aPos] at eq
  simp only [Nat.add_comm 1] at eq
  rw [numerator, denominator] at eq
  have rest : (2 : ℕ) ^ (a + 1) * ((c * Fd) * Q * R) =
      (2 ^ a + 1) * (coreProduct c * Fn * W) := by
    apply Nat.eq_of_mul_eq_mul_right tPos
    rw [pow_succ']
    linear_combination -eq
  have oddX : Odd ((2 : ℕ) ^ a + 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero aPos.ne'
    exact ⟨2 ^ k, by rw [pow_succ']⟩
  have cop := (Nat.coprime_two_right.mpr oddX).pow_right (a + 1)
  change 2 ^ a + 1 ∣ (c * Fd) * Q * R
  exact cop.dvd_of_dvd_mul_left ⟨_, rest⟩

private abbrev constantBound (c : ℕ) : ℕ :=
  c * (∏ p ∈ Icc 3 c, p)

private theorem denominator_bound {c : ℕ} {F : Finset ℕ} (hF : F ⊆ Icc 3 c) :
    c * (∏ p ∈ F, p) ≤ constantBound c := by
  apply Nat.mul_le_mul_left c
  exact prod_le_prod_of_subset_of_one_le hF (fun _ _ => Nat.zero_le _)
    (fun p hp _ => by have := (mem_Icc.mp hp).1; omega)

/-- Cases whose simple prime factors cannot be cancelled down to two. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | 5 ≤ a ∧ ∃ S, AdmissibleSupport c a S ∧
      ∀ F Q R, ¬ TwoPrimeCancellation c S F Q R}.Finite

/-- Cases with cancellation to two simple primes and a power-of-two exponent. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | 5 ≤ a ∧ ∃ S F Q R, AdmissibleSupport c a S ∧
      TwoPrimeCancellation c S F Q R ∧ ∃ e : ℕ, a = 2 ^ e}.Finite

/-- Cases with cancellation to two simple primes and one odd prime factor in the exponent. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | 5 ≤ a ∧ ∃ S F Q R, AdmissibleSupport c a S ∧
      TwoPrimeCancellation c S F Q R ∧ ∃ e p : ℕ,
        p.Prime ∧ p ≠ 2 ∧ a = 2 ^ e * p}.Finite

/-- Cases with two odd prime factors in the exponent and bounded power-of-two part. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | 5 ≤ a ∧ ∃ S F Q R, AdmissibleSupport c a S ∧
      TwoPrimeCancellation c S F Q R ∧ ∃ e p q : ℕ,
        p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧
        a = 2 ^ e * p * q ∧ 2 ^ (2 ^ e) + 1 ≤ c * (∏ p ∈ F, p)}.Finite

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  classical
  intro neither powers scaled doubled c oddC powerful
  let B := constantBound c
  refine ((((neither c oddC powerful).union (powers c oddC powerful)).union
    (scaled c oddC powerful)).union (doubled c oddC powerful)).union (Set.finite_Iic (B ^ 3))
    |>.subset ?_
  intro a h
  change 5 ≤ a ∧ ∃ S, AdmissibleSupport c a S at h
  obtain ⟨large, S, unitary⟩ := h
  by_cases small : a ≤ B ^ 3
  · exact Or.inr small
  by_cases hc : ∃ F Q R, TwoPrimeCancellation c S F Q R
  · obtain ⟨F, Q, R, cancel⟩ := hc
    let D := c * (∏ p ∈ F, p)
    have dBound : D ≤ B := denominator_bound cancel.2.1
    have dCube : D ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left dBound 3
    have qPrime : Q.Prime := (unitary.2.2.1 Q (mem_sdiff.mp cancel.2.2.1).1).1
    have rPrime : R.Prime := (unitary.2.2.1 R (mem_sdiff.mp (mem_erase.mp cancel.2.2.2.1).2).1).1
    have cPos := oddC.pos
    have dPos : 0 < D := Nat.mul_pos cPos (prod_pos fun p hp => by
      have h := (mem_Icc.mp (cancel.2.1 hp)).1
      omega)
    have qd : 2 ^ a + 1 ∣ D * Q * R := residual_pair_divisibility oddC (by omega) unitary cancel
    rcases exponent_shape_with_two_primes dPos qPrime rPrime (by omega) qd with pure | one | two
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨large, S, F, Q, R, unitary, cancel, pure⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨large, S, F, Q, R, unitary, cancel, one⟩))
    · exact Or.inl (Or.inr ⟨large, S, F, Q, R, unitary, cancel, two⟩)
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨large, S, unitary, fun F Q R hh => hc ⟨F, Q, R, hh⟩⟩)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R24
