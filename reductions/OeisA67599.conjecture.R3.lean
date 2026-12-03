import FormalConjectures.OEIS.«67599»
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree

/-! # An arithmetic criterion for a fixed point of the decimal prime-factor encoding

The forward direction decomposes a fixed point by its greatest prime factor.
The arithmetic condition handles every positive exponent of that prime.
Earlier reductions by ArtemCherbaev and SHIN09-git treated explicit two- and
three-prime cases. The proof below works for any number of distinct primes.
-/


/- Decimal prime-factor encodings cannot have a fixed point supported on one prime
or with every exponent equal to one. -/

namespace PrimeFactorEncoding

open OeisA67599

private theorem encoded_prime_power {p e : ℕ} (prime : p.Prime) (positive : 0 < e) :
    a (p^e) = p * 10^(Nat.digits 10 e).length + e := by
  have powLarge : 2 ≤ p^e := calc
    2 ≤ p := prime.two_le
    _ = p^1 := by simp
    _ ≤ p^e := Nat.pow_le_pow_right prime.pos positive
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  rw [a, if_neg (not_lt_of_ge powLarge), prime.primeFactorsList_pow]
  have one (j : ℕ) : (List.replicate j.succ p).dedup = [p] := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.replicate_succ, List.dedup_cons_of_mem]
      · exact ih
      · simp [List.replicate_succ]
  rw [one k]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_cons, List.foldl_nil,
    List.count_replicate_self, concatenateNats, zero_mul, zero_add]

private theorem powers_dominate_digits (e : ℕ) (large : 8 ≤ e) :
    11*e ≤ (2 : ℕ)^(e-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 8 + k.succ - 1 = (8 + k - 1) + 1 by omega, pow_succ]
    omega

theorem prime_power_not_fixed {p e : ℕ} (prime : p.Prime) (positive : 0 < e) :
    a (p^e) ≠ p^e := by
  rw [encoded_prime_power prime positive]
  intro fixed
  have divides : p ∣ e := by
    have hp : p ∣ p^e := dvd_pow_self _ positive.ne'
    have subtract := Nat.dvd_sub hp (dvd_mul_right p (10^(Nat.digits 10 e).length))
    rwa [← fixed, Nat.add_sub_cancel_left] at subtract
  by_cases large : 8 ≤ e
  · have upper := Nat.base_pow_length_digits_le 10 e (by decide) positive.ne'
    have decay := powers_dominate_digits e large
    have pp : (2 : ℕ)^(e-1) ≤ p^(e-1) := Nat.pow_le_pow_left prime.two_le _
    have multiply := Nat.mul_le_mul_left p (decay.trans pp)
    rw [← pow_succ', show e-1+1=e by omega, ← fixed] at multiply
    have small := Nat.mul_le_mul_left p upper
    have hp := prime.two_le
    nlinarith
  · have pSmall := Nat.le_of_dvd positive divides
    have hp := prime.two_le
    interval_cases e <;> interval_cases p <;> revert fixed <;> decide

private lemma append_prime_ge (seed p : ℕ) :
    seed*p ≤ concatenateNats (concatenateNats seed p) 1 := by
  have h : p < (10 : ℕ)^(Nat.digits 10 p).length := Nat.lt_base_pow_length_digits (by decide)
  have mul := Nat.mul_le_mul_left seed h.le
  simp only [concatenateNats, show (Nat.digits 10 1).length = 1 by decide, pow_one]
  omega

private lemma fold_prime_blocks_ge (primes : List ℕ) (seed : ℕ) :
    seed*primes.prod ≤ (primes.flatMap fun p => [p,1]).foldl concatenateNats seed := by
  induction primes generalizing seed with
  | nil => simp
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, List.prod_cons]
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right rest.prod (append_prime_ge seed p)).trans
      (ih (concatenateNats (concatenateNats seed p) 1))

theorem squarefree_lt_encoding {n : ℕ} (large : 2 ≤ n) (sq : Squarefree n) : n < a n := by
  let primes := n.primeFactorsList
  have noDuplicates : primes.Nodup := sq.nodup_primeFactorsList
  have product : primes.prod = n := Nat.prod_primeFactorsList (by omega)
  have expand : primes.flatMap (fun p => [p, n.primeFactorsList.count p]) =
      primes.flatMap (fun p => [p,1]) := by
    apply List.flatMap_congr
    intro p member
    rw [List.count_eq_one_of_mem noDuplicates member]
  rw [a, if_neg (not_lt_of_ge large)]
  change n < (primes.dedup.flatMap (fun p => [p, n.primeFactorsList.count p])).foldl concatenateNats 0
  rw [noDuplicates.dedup, expand]
  cases equality : primes with
  | nil => simp [equality] at product; omega
  | cons p rest =>
    rw [equality, List.prod_cons] at product
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have base : p < concatenateNats (concatenateNats 0 p) 1 := by
      simp only [concatenateNats, zero_mul, zero_add,
        show (Nat.digits 10 1).length = 1 by decide, pow_one]
      omega
    have productPositive : 0 < rest.prod := by
      by_contra! absent
      have zero : rest.prod = 0 := by omega
      simp [zero] at product
      omega
    rw [← product]
    exact (Nat.mul_lt_mul_of_pos_right base productPositive).trans_le
      (fold_prime_blocks_ge rest (concatenateNats (concatenateNats 0 p) 1))

end PrimeFactorEncoding

/- The decimal encoding after adjoining a new greatest prime factor, and the exact size
and divisibility restrictions when its exponent is one. -/

namespace PrimeFactorEncoding

open OeisA67599

theorem encoding_mul_greatest_prime_power {c p e : ℕ} (core : 2 ≤ c)
    (prime : p.Prime) (positive : 0 < e)
    (greatest : ∀ q ∈ c.primeFactorsList, q < p) :
    a (c*p^e) = concatenateNats (concatenateNats (a c) p) e := by
  have sorted : (c.primeFactorsList ++ List.replicate e p).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨(Nat.primeFactorsList_sorted c).pairwise,
      List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    intro q hq r hr
    have eq := (List.mem_replicate.mp hr).2
    exact eq.symm ▸ (greatest q hq).le
  have perm := Nat.perm_primeFactorsList_mul (a := c) (b := p^e) (by omega)
    (pow_ne_zero _ prime.ne_zero)
  rw [prime.primeFactorsList_pow] at perm
  have factors : (c*p^e).primeFactorsList = c.primeFactorsList ++ List.replicate e p :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂)
      (Nat.primeFactorsList_sorted (c*p^e)).pairwise sorted perm
  have disjoint : List.Disjoint c.primeFactorsList (List.replicate e p) := by
    intro q hq hr
    exact (Nat.ne_of_lt (greatest q hq)) (List.mem_replicate.mp hr).2
  have outside : p ∉ c.primeFactorsList := fun h => (lt_irrefl p) (greatest p h)
  have newCount : (c.primeFactorsList ++ List.replicate e p).count p = e := by
    have zero : c.primeFactorsList.count p = 0 := List.count_eq_zero.mpr outside
    simp only [List.count_append, zero, List.count_replicate_self, zero_add]
  have samePrefix :
      c.primeFactorsList.dedup.flatMap
        (fun q => [q, (c.primeFactorsList ++ List.replicate e p).count q]) =
        c.primeFactorsList.dedup.flatMap (fun q => [q, c.primeFactorsList.count q]) := by
    apply List.flatMap_congr
    intro q hq
    have unequal := Nat.ne_of_lt (greatest q (List.mem_dedup.mp hq))
    simp [List.count_append, List.count_replicate, Ne.symm unequal]
  have whole : 2 ≤ c*p^e := core.trans (by
    simpa using Nat.mul_le_mul_left c (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero e prime.ne_zero)))
  rw [a, if_neg (not_lt_of_ge whole), factors, disjoint.dedup_append,
    List.replicate_dedup positive.ne']
  dsimp only
  rw [List.flatMap_append, samePrefix, List.foldl_append]
  rw [a, if_neg (not_lt_of_ge core)]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_cons,
    List.foldl_nil, newCount]

theorem greatest_prime_once_equation {c p : ℕ} (core : 2 ≤ c) (prime : p.Prime)
    (greatest : ∀ q ∈ c.primeFactorsList, q < p) (fixed : a (c*p) = c*p) :
    (c-10)*p = (10*a c)*10^(Nat.digits 10 p).length+1 := by
  have expand := encoding_mul_greatest_prime_power core prime (e := 1) (by decide) greatest
  rw [pow_one, fixed] at expand
  simp only [concatenateNats, show (Nat.digits 10 1).length = 1 by decide, pow_one] at expand
  rw [Nat.sub_mul, expand]
  ring_nf
  omega

theorem greatest_prime_once_restrictions {c p : ℕ} (core : 2 ≤ c) (prime : p.Prime)
    (greatest : ∀ q ∈ c.primeFactorsList, q < p) (fixed : a (c*p) = c*p) :
    10*a c < c-10 ∧ c-10 ≤ 100*a c ∧ Nat.Coprime (c-10) (10*a c) := by
  have equation := greatest_prime_once_equation core prime greatest fixed
  have low : p < (10 : ℕ)^(Nat.digits 10 p).length := Nat.lt_base_pow_length_digits (by decide)
  have high := Nat.base_pow_length_digits_le 10 p (by decide) prime.ne_zero
  refine ⟨?_,?_,?_⟩
  · by_contra! fails
    have first := Nat.mul_le_mul_right p fails
    have second := Nat.mul_le_mul_left (10*a c) low.le
    omega
  · by_contra! fails
    have first := Nat.mul_le_mul_right p (show 100*a c+1 ≤ c-10 from fails)
    have second := Nat.mul_le_mul_left (10*a c) high
    have hp := prime.two_le
    nlinarith
  · apply Nat.dvd_one.mp
    have oneSide := dvd_mul_of_dvd_left (Nat.gcd_dvd_left (c-10) (10*a c)) p
    have otherSide := dvd_mul_of_dvd_left (Nat.gcd_dvd_right (c-10) (10*a c))
      (10^(Nat.digits 10 p).length)
    rw [equation] at oneSide
    have difference := Nat.dvd_sub oneSide otherSide
    simpa using difference

end PrimeFactorEncoding

/- The fixed-point conjecture is equivalent to an arithmetic condition on the
greatest prime factor and the encoding of the complementary part. -/

namespace PrimeFactorEncoding

open OeisA67599
open scoped Nat

theorem fixed_point_iff_greatest_prime :
    (∃ n : ℕ, 2 ≤ n ∧ a n = n) ↔
      ∃ c p e : ℕ, 2 ≤ c ∧ p.Prime ∧ 0 < e ∧
        (∀ q ∈ c.primeFactorsList, q < p) ∧
        (a c * 10^(Nat.digits 10 p).length + p) * 10^(Nat.digits 10 e).length + e =
          c*p^e := by
  constructor
  · rintro ⟨n, large, fixed⟩
    have nNonzero : n ≠ 0 := by omega
    have nonempty : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    let p := n.primeFactors.max' nonempty
    have member : p ∈ n.primeFactors := Finset.max'_mem _ _
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp member
    let c := ordCompl[p] n
    let e := n.factorization p
    have positive : 0 < e := prime.factorization_pos_of_dvd nNonzero divides
    have equation : c*p^e = n := by
      simpa [c,e,mul_comm] using Nat.ordProj_mul_ordCompl_eq_self n p
    have core : 2 ≤ c := by
      by_contra! small
      have cPos : 0 < c := Nat.ordCompl_pos p (by omega)
      have isOne : c = 1 := by omega
      rw [isOne, one_mul] at equation
      exact prime_power_not_fixed prime positive (equation.symm ▸ fixed)
    have greatest : ∀ q ∈ c.primeFactorsList, q < p := by
      intro q qMem
      have qPrime := Nat.prime_of_mem_primeFactorsList qMem
      have qDiv := (Nat.mem_primeFactorsList_iff_dvd (by omega : c ≠ 0) qPrime).mp qMem
      have qMemN : q ∈ n.primeFactors :=
        qPrime.mem_primeFactors (qDiv.trans (Nat.ordCompl_dvd n p)) nNonzero
      have below : q ≤ p := Finset.le_max' _ _ qMemN
      have distinct : q ≠ p := by
        intro eq
        have forbidden : ¬ p ∣ c := Nat.not_dvd_ordCompl prime nNonzero
        rw [eq] at qDiv
        exact forbidden qDiv
      exact lt_of_le_of_ne below distinct
    refine ⟨c,p,e,core,prime,positive,greatest,?_⟩
    have expand := encoding_mul_greatest_prime_power core prime positive greatest
    rw [equation, fixed] at expand
    simpa only [concatenateNats, equation] using expand.symm
  · rintro ⟨c,p,e,core,prime,positive,greatest,condition⟩
    refine ⟨c*p^e,core.trans ?_,?_⟩
    · simpa using Nat.mul_le_mul_left c (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero e prime.ne_zero))
    · rw [encoding_mul_greatest_prime_power core prime positive greatest]
      simpa only [concatenateNats] using condition

end PrimeFactorEncoding

namespace OMA.R_OeisA67599_conjecture_R3

open OeisA67599

/-- Adding a greatest prime power appends that prime and its exponent. -/
def H1 : Prop :=
  ∀ c p e : ℕ, 2 ≤ c → p.Prime → 0 < e → (∀ q ∈ c.primeFactorsList, q < p) →
    a (c*p^e) = (a c * 10^(Nat.digits 10 p).length + p) * 10^(Nat.digits 10 e).length + e

/-- An arithmetic certificate for the greatest prime and its complementary prefix. -/
def H2 : Prop :=
  ∃ c p e : ℕ, 2 ≤ c ∧ p.Prime ∧ 0 < e ∧
    (∀ q ∈ c.primeFactorsList, q < p) ∧
    (a c * 10^(Nat.digits 10 p).length + p) * 10^(Nat.digits 10 e).length + e = c*p^e

theorem characterization : H1 := by
  intro c p e core prime positive greatest
  simpa only [concatenateNats] using
    PrimeFactorEncoding.encoding_mul_greatest_prime_power core prime positive greatest

theorem arithmetic_equivalence : (type_of% @OeisA67599.conjecture) ↔ H2 :=
  PrimeFactorEncoding.fixed_point_iff_greatest_prime

theorem main : H1 → H2 → type_of% @OeisA67599.conjecture := by
  intro encode
  rintro ⟨c,p,e,core,prime,positive,greatest,certificate⟩
  refine ⟨c*p^e,core.trans ?_,(encode c p e core prime positive greatest).trans certificate⟩
  simpa using Nat.mul_le_mul_left c (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero e prime.ne_zero))

end OMA.R_OeisA67599_conjecture_R3
