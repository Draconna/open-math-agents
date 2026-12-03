import OMAStatements.S_oeis_a188342
import Mathlib.NumberTheory.Bertrand

-- A squarefree primitive abundant witness exists at every count at least five.
-- A missing prime q can displace a larger factor r when p*r <= q*(p+r+1).
-- The same bound permits a direct replacement when a larger squarefree prime remains.
-- With several repeats, an exact interval excludes every cheaper prime replacement.

namespace MinimalPrimitiveAbundant

open Finset OMA.S_oeis_a188342

theorem primitive_iff_prime_removals {n : ℕ} (hn : 0 < n) :
    PrimAbundant n ↔ n.Abundant ∧ ∀ p ∈ n.primeFactors, ¬ (n / p).Abundant := by
  constructor
  · rintro ⟨abundant, primitive⟩
    refine ⟨abundant, fun p hp => primitive (n / p) ?_⟩
    have pr := Nat.prime_of_mem_primeFactors hp
    have dp := Nat.dvd_of_mem_primeFactors hp
    exact Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd dp, Nat.div_lt_self hn pr.one_lt⟩
  · rintro ⟨abundant, removals⟩
    refine ⟨abundant, fun d hd dab => ?_⟩
    obtain ⟨dvd, less⟩ := Nat.mem_properDivisors.mp hd
    obtain ⟨c, sum⟩ := dvd
    have cne : c ≠ 1 := by intro one; simp [one] at sum; omega
    obtain ⟨p, pr, pd⟩ := Nat.exists_prime_and_dvd cne
    obtain ⟨k, ck⟩ := pd
    have nEq : n = d * k * p := by rw [sum, ck]; ring
    have divEq : n / p = d * k := Nat.div_eq_of_eq_mul_right pr.pos (by simpa only [mul_comm p (d * k)] using nEq)
    have hp : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨pr, ⟨d*k, by rw [nEq, mul_comm]⟩, hn.ne'⟩
    have positive : n / p ≠ 0 := by
      rw [divEq]
      intro zero
      rw [zero, zero_mul] at nEq
      omega
    have ds : d ∣ n / p := by rw [divEq]; exact dvd_mul_right d k
    exact removals p hp (dab.of_dvd ds positive)

end MinimalPrimitiveAbundant

namespace MinimalPrimitiveAbundant

open Finset OMA.S_oeis_a188342

lemma powerSum_succ (p e : ℕ) : (∑ j ∈ range ((e + 1) + 1), p ^ j) = (∑ j ∈ range (e + 1), p ^ j) + p ^ (e + 1) := by
  exact sum_range_succ _ _

theorem powerSum_saturated_eq {p : ℕ} (hp : 0 < p) (e : ℕ) :
    (p - 1) * (∑ j ∈ range (e + 1), p ^ j) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp [Nat.sub_add_cancel hp]
  | succ e ih =>
    rw [powerSum_succ]
    calc
      _ = (p - 1) * (∑ j ∈ range (e + 1), p ^ j) + 1 + (p - 1) * p ^ (e + 1) := by ring
      _ = p ^ (e + 1) + (p - 1) * p ^ (e + 1) := by rw [ih]
      _ = (1 + (p - 1)) * p ^ (e + 1) := by ring
      _ = _ := by
        rw [add_comm 1, Nat.sub_add_cancel hp]
        exact (pow_succ' p (e + 1)).symm

end MinimalPrimitiveAbundant

namespace MinimalPrimitiveAbundant

open Finset OMA.S_oeis_a188342

theorem power_le_powerSum (p e : ℕ) : p ^ e ≤ (∑ j ∈ range (e + 1), p ^ j) := by
  exact single_le_sum (f := fun j : ℕ => p ^ j) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_self e))

end MinimalPrimitiveAbundant

namespace MinimalPrimitiveAbundant

open Finset OMA.S_oeis_a188342

theorem prime_power_ratio_lower {p e : ℕ} (positive : 0 < e) :
    p ^ e * (p + 1) ≤ (∑ j ∈ range (e + 1), p ^ j) * p := by
  cases e with
  | zero => omega
  | succ e =>
    rw [powerSum_succ]
    calc
      _ = (p ^ e + p ^ (e + 1)) * p := by rw [pow_succ' p e]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right (power_le_powerSum p e) _)

end MinimalPrimitiveAbundant

open Finset ArithmeticFunction
open scoped sigma

namespace MinimalPrimitiveAbundant

theorem prime_set_product {S : Finset ℕ} (all : ∀ p ∈ S, p.Prime) :
    Squarefree (S.prod id) ∧ (S.prod id).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have pp := all p (mem_insert_self _ _)
    have tail (q : ℕ) (hq : q ∈ S) := all q (mem_insert_of_mem hq)
    obtain ⟨square, factors⟩ := ih tail
    have pos : 0 < S.prod id := prod_pos fun q hq => (tail q hq).pos
    have notDvd : ¬ p ∣ S.prod id := by
      intro pd
      have e : p ∈ (S.prod id).primeFactors := Nat.mem_primeFactors.mpr ⟨pp, pd, pos.ne'⟩
      exact hp (factors ▸ e)
    have cp : p.Coprime (S.prod id) := (pp.coprime_iff_not_dvd).mpr notDvd
    rw [prod_insert hp, id]
    refine ⟨(Nat.squarefree_mul cp).mpr ⟨pp.squarefree, square⟩, ?_⟩
    rw [Nat.primeFactors_mul pp.ne_zero pos.ne', pp.primeFactors, factors, singleton_union]

theorem sigma_of_prime_set {S : Finset ℕ} (all : ∀ p ∈ S, p.Prime) :
    (∑ d ∈ (S.prod id).divisors, d) = ∏ p ∈ S, (p + 1) := by
  have cp : (S : Set ℕ).Pairwise fun p q => (id p).Coprime (id q) := by
    intro p hp q hq ne
    exact (Nat.coprime_primes (all p hp) (all q hq)).mpr ne
  have signal :
      σ 1 (S.prod id) = ∏ p ∈ S, σ 1 p :=
    (isMultiplicative_sigma (k := 1)).map_prod id S cp
  rw [sigma_apply] at signal
  simp only [pow_one] at signal
  rw [signal]
  apply prod_congr rfl
  intro p hp
  have h := sigma_apply_prime_pow (k := 1) (i := 1) (all p hp)
  simpa [Finset.sum_range_succ, add_comm] using h

theorem primitive_prime_set {S : Finset ℕ} (all : ∀ p ∈ S, p.Prime)
    (hAb : 2 * S.prod id < ∏ p ∈ S, (p + 1))
    (hRem : ∀ p ∈ S, (∏ q ∈ S.erase p, (q + 1)) ≤ 2 * (S.erase p).prod id) :
    OMA.S_oeis_a188342.PrimAbundant (S.prod id) := by
  have pos : 0 < S.prod id := prod_pos fun p hp => (all p hp).pos
  rw [primitive_iff_prime_removals pos, (prime_set_product all).2]
  refine ⟨?_, ?_⟩
  · rw [Nat.abundant_iff_sum_divisors, sigma_of_prime_set all]
    exact hAb
  · intro p hp
    have divide : S.prod id / p = (S.erase p).prod id := by
      apply Nat.div_eq_of_eq_mul_right (all p hp).pos
      rw [mul_comm]
      simpa only [id] using (prod_erase_mul S id hp).symm
    rw [divide, Nat.abundant_iff_sum_divisors, sigma_of_prime_set fun q hq => all q (mem_of_mem_erase hq)]
    exact not_lt_of_ge (hRem p hp)

end MinimalPrimitiveAbundant

namespace MinimalPrimitiveAbundant

open Finset ArithmeticFunction
open scoped sigma

theorem max_prime_enough {S : Finset ℕ} {p : ℕ}
    (primes : ∀ q ∈ S, q.Prime) (inS : p ∈ S) (largest : ∀ q ∈ S, q ≤ p)
    (above : 2 * S.prod id < ∏ q ∈ S, (q + 1))
    (after : (∏ q ∈ S.erase p, (q + 1)) ≤ 2 * (S.erase p).prod id) :
    OMA.S_oeis_a188342.PrimAbundant (S.prod id) := by
  apply primitive_prime_set primes above
  let N := S.prod id
  let A := ∏ r ∈ S, (r + 1)
  have terms (q : ℕ) (hq : q ∈ S) :
      (S.erase q).prod id * q = N ∧ (∏ r ∈ S.erase q, (r + 1)) * (q + 1) = A := by
    exact ⟨prod_erase_mul S id hq, prod_erase_mul S (fun r => r + 1) hq⟩
  have top : A * p ≤ 2 * N * (p + 1) := by
    rw [← (terms p inS).1, ← (terms p inS).2]
    calc
      _ = (∏ r ∈ S.erase p, (r + 1)) * (p * (p + 1)) := by ring
      _ ≤ (2 * (S.erase p).prod id) * (p * (p + 1)) := Nat.mul_le_mul_right _ after
      _ = _ := by ring
  intro q hq
  have cross : q * (p + 1) ≤ p * (q + 1) := by
    have le := largest q hq
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm q p, Nat.add_le_add_iff_left, le]
  have lower : A * q ≤ 2 * N * (q + 1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p + 1 by omega)
    calc
      _ = A * (q * (p + 1)) := by ring
      _ ≤ A * (p * (q + 1)) := Nat.mul_le_mul_left _ cross
      _ = (A * p) * (q + 1) := by ring
      _ ≤ (2 * N * (p + 1)) * (q + 1) := Nat.mul_le_mul_right _ top
      _ = _ := by ring
  rw [← (terms q hq).1, ← (terms q hq).2] at lower
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (show 0 < q + 1 by omega) (primes q hq).pos)
  convert lower using 1 <;> ring

theorem sum_with_extra_prime_power {S : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (primes : ∀ q ∈ S, q.Prime) (fresh : p ∉ S) (e : ℕ) :
    (∑ d ∈ (S.prod id * p ^ e).divisors, d) = (∏ q ∈ S, (q + 1)) * (∑ j ∈ range (e + 1), p ^ j) := by
  have pos : 0 < S.prod id := prod_pos fun q hq => (primes q hq).pos
  have cp : (S.prod id).Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro pd
    have pin := Nat.mem_primeFactors.mpr ⟨hp, pd, pos.ne'⟩
    exact fresh ((prime_set_product primes).2 ▸ pin)
  have mult := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (cp.pow_right e)
  have primeSum := sigma_apply_prime_pow (k := 1) (i := e) hp
  simp only [sigma_apply, pow_one] at mult
  rw [mult, sigma_of_prime_set primes]
  apply congrArg ((∏ q ∈ S, (q + 1)) * ·)
  simpa only [sigma_apply, pow_one, mul_one] using primeSum

lemma ordered_swap_gain_upper {p q r : ℚ} (qp : 2 * q ≥ p) (qr : q < r)
    (rq : r ≤ p) (qpos : 0 < q) :
    (r - q) / (q * (r + 1)) ≤ 1 / p := by
  have rpos := qpos.trans qr
  have ppos := rpos.trans_le rq
  have denom : 0 < q * (r + 1) := by positivity
  apply (div_le_div_iff₀ denom ppos).2
  have h₁ := mul_le_mul_of_nonneg_right (by linarith : p - q ≤ q) rpos.le
  have h₂ := mul_le_mul_of_nonneg_left rq qpos.le
  exact (by nlinarith : (r - q) * p ≤ 1 * (q * (r + 1)))

lemma ordered_swap_gain_lower {p q r : ℚ} (large : 2 < p) (apart : 2 ≤ r - q)
    (rq : r ≤ p) (qpos : 0 < q) :
    1 / (p * p - 1) < (r - q) / (q * (r + 1)) := by
  have qrp : q ≤ p := by linarith
  have rpos : 0 < r := by linarith
  have ppos : 0 < p := by linarith
  have dp : 0 < p * p - 1 := by nlinarith
  have dq : 0 < q * (r + 1) := by positivity
  have scale : q * (r + 1) ≤ p * (p + 1) :=
    mul_le_mul qrp (by linarith) (by positivity) ppos.le
  have gap : p * (p + 1) < 2 * (p * p - 1) := by
    have nz := mul_pos (show 0 < p - 2 by linarith) (show 0 < p + 1 by positivity)
    nlinarith
  apply (div_lt_div_iff₀ dp dq).2
  have high := mul_le_mul_of_nonneg_right apart dp.le
  linarith

lemma ordered_swap_factor {q r : ℚ} (qpos : 0 < q) (rpos : 0 ≤ r) :
    r * (q + 1) / (q * (r + 1)) = 1 + (r - q) / (q * (r + 1)) := by
  field_simp
  ring

end MinimalPrimitiveAbundant

namespace MinimalPrimitiveAbundant

open Finset OMA.S_oeis_a188342

theorem sole_repeated_prime_brackets {S : Finset ℕ} {p e : ℕ}
    (ps : p.Prime) (primes : ∀ q ∈ S, q.Prime) (fresh : p ∉ S) (repeated : 2 ≤ e)
    (primitive : PrimAbundant (S.prod id * p ^ e)) :
    2 * S.prod id * (p - 1) < (∏ q ∈ S, (q + 1)) * p ∧
      (∏ q ∈ S, (q + 1)) * (p + 1) ≤ 2 * S.prod id * p := by
  let x := S.prod id
  let y := ∏ q ∈ S, (q + 1)
  have x0 : 0 < x := prod_pos fun q hq => (primes q hq).pos
  have n0 : 0 < x * p ^ e := Nat.mul_pos x0 (Nat.pow_pos ps.pos)
  have y0 : 0 < y := prod_pos fun q hq => Nat.succ_pos q
  have above : 2 * (x * p ^ e) < y * (∑ j ∈ range (e + 1), p ^ j) := by
    have initial := Nat.abundant_iff_sum_divisors.mp primitive.1
    rw [sum_with_extra_prime_power ps primes fresh] at initial
    exact initial
  have p1 : 0 < p - 1 := Nat.sub_pos_of_lt ps.one_lt
  have first : 2*x*(p - 1) < y*p := by
    have sat := powerSum_saturated_eq ps.pos e
    have satLe : (p - 1) * (∑ j ∈ range (e + 1), p ^ j) ≤ p * p ^ e := by
      rw [pow_succ'] at sat
      omega
    apply Nat.lt_of_mul_lt_mul_right
    calc
      (2*x*(p - 1)) * p ^ e = 2 * (x * p ^ e) * (p - 1) := by ring
      _ < y * (∑ j ∈ range (e + 1), p ^ j) * (p - 1) := Nat.mul_lt_mul_of_pos_right above p1
      _ = y * ((p - 1) * (∑ j ∈ range (e + 1), p ^ j)) := by ring
      _ ≤ y * (p * p ^ e) := Nat.mul_le_mul_left _ satLe
      _ = (y*p) * p ^ e := by ring
  have prev : 1 ≤ e - 1 := by omega
  have step : e - 1 + 1 = e := Nat.sub_add_cancel (by omega)
  have factor : x * p ^ e = (x * p ^ (e - 1)) * p := by
    conv_lhs => rw [← step, pow_succ]
    ring
  have pDvd : p ∣ x * p ^ e := ⟨x * p ^ (e - 1), by rw [factor, mul_comm]⟩
  have pIn := Nat.mem_primeFactors.mpr ⟨ps, pDvd, n0.ne'⟩
  have quotient : (x * p ^ e) / p = x * p ^ (e - 1) :=
    Nat.div_eq_of_eq_mul_right ps.pos (by rw [factor, mul_comm])
  have non := ((primitive_iff_prime_removals n0).mp primitive).2 p pIn
  rw [quotient, Nat.abundant_iff_sum_divisors, sum_with_extra_prime_power ps primes fresh, not_lt] at non
  have second : y * (p + 1) ≤ 2*x*p := by
    have h := prime_power_ratio_lower (p := p) prev
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos ps.pos (n := e - 1))
    calc
      _ = y * (p ^ (e - 1) * (p + 1)) := by ring
      _ ≤ y * ((∑ j ∈ range ((e - 1) + 1), p ^ j) * p) := Nat.mul_le_mul_left _ h
      _ = (y * (∑ j ∈ range ((e - 1) + 1), p ^ j)) * p := by ring
      _ ≤ (2 * (x * p ^ (e - 1))) * p := Nat.mul_le_mul_right _ non
      _ = _ := by ring
  exact ⟨first, second⟩

theorem substitute_prime_above_squarefree_core {S : Finset ℕ} {p e q : ℕ}
    (ps : p.Prime) (primes : ∀ r ∈ S, r.Prime) (fresh : p ∉ S) (repeated : 2 ≤ e)
    (primitive : PrimAbundant (S.prod id * p ^ e))
    (qp : q.Prime) (below : q < p) (tops : ∀ r ∈ S, r < q) :
    PrimAbundant ((insert q S).prod id) ∧
      ((insert q S).prod id) < S.prod id * p ^ e ∧
      (insert q S).card = S.card + 1 := by
  let x := S.prod id
  let y := ∏ r ∈ S, (r + 1)
  have hr := sole_repeated_prime_brackets ps primes fresh repeated primitive
  have qNew : q ∉ S := fun h => (lt_irrefl q) (tops q h)
  have pp : 0 < p - 1 := Nat.sub_pos_of_lt ps.one_lt
  have q0 : 0 < q := qp.pos
  have x0 : 0 < x := prod_pos fun r hr => (primes r hr).pos
  have smallerBase : q ≤ p - 1 := by omega
  have cp : p * q ≤ (p - 1) * (q + 1) := by
    rw [show p = (p - 1) + 1 by omega, add_mul, mul_add, one_mul, mul_one]
    have eq : (p - 1 + 1) - 1 = p - 1 := by omega
    rw [eq]
    omega
  have full : 2*x*q < y*(q+1) := by
    apply Nat.lt_of_mul_lt_mul_right
    calc
      (2*x*q)*(p-1) = (2*x*(p-1))*q := by ring
      _ < (y*p)*q := Nat.mul_lt_mul_of_pos_right hr.1 q0
      _ = y*(p*q) := by ring
      _ ≤ y*((p-1)*(q+1)) := Nat.mul_le_mul_left _ cp
      _ = (y*(q+1))*(p-1) := by ring
  have core : y ≤ 2*x := by
    apply Nat.le_of_mul_le_mul_right _ ps.pos
    exact (Nat.mul_le_mul_left y (Nat.le_succ p)).trans hr.2
  have allInsert (r : ℕ) (h : r ∈ insert q S) : r.Prime := by
    rcases mem_insert.mp h with rfl | h
    · exact qp
    · exact primes r h
  have largest (r : ℕ) (h : r ∈ insert q S) : r ≤ q := by
    rcases mem_insert.mp h with rfl | h
    · exact le_rfl
    · exact (tops r h).le
  have pPow : p ≤ p ^ e := by
    simpa only [pow_one] using Nat.pow_le_pow_right ps.pos (show 1 ≤ e by omega)
  refine ⟨max_prime_enough allInsert (mem_insert_self _ _) largest ?_ ?_, ?_, card_insert_of_notMem qNew⟩
  · rw [prod_insert qNew, prod_insert qNew, id]
    calc
      2 * (q * x) = 2 * x * q := by ring
      _ < y * (q+1) := full
      _ = (q+1) * y := by ring
  · rw [erase_insert qNew]
    exact core
  · rw [prod_insert qNew, id, mul_comm q x]
    exact Nat.mul_lt_mul_of_pos_left (below.trans_le pPow) x0

end MinimalPrimitiveAbundant

namespace MinimalPrimitiveAbundant

open Finset OMA.S_oeis_a188342

theorem gap_swap_ratio {p q r z : ℚ}
    (large : 2 < p) (q0 : 0 < q) (close : p*r ≤ q*(p+r+1)) (gap : 2 ≤ r-q) (below : r ≤ p)
    (lo : 2*(p-1)/p < z) (hi : z ≤ 2*p/(p+1)) :
    2 < (z * (r*(q+1)/(q*(r+1)))) * ((p+1)/p) ∧
      z * (r*(q+1)/(q*(r+1))) ≤ 2 := by
  have p0 : 0 < p := by linarith
  have r0 : 0 < r := by linarith
  let gain := r*(q+1)/(q*(r+1))
  have g0 : 0 < gain := by dsimp [gain]; positivity
  have pGap : 0 < p-1 := by linarith
  have a0 : 0 < 2*(p-1)/p := by positivity
  have b0 : 0 < (p+1)/p := by positivity
  have plus : 1 + 1/(p*p-1) = p*p/(p*p-1) := by
    have pp : 0 < p*p-1 := by nlinarith
    calc
      _ = (p*p-1)/(p*p-1) + 1/(p*p-1) := by rw [div_self pp.ne']
      _ = ((p*p-1) + 1)/(p*p-1) := (add_div _ _ _).symm
      _ = _ := by congr 1; ring
  have gLo : p*p/(p*p-1) < gain := by
    have gt := ordered_swap_gain_lower large gap below q0
    dsimp only [gain]
    rw [ordered_swap_factor q0 r0.le, ← plus]
    linarith
  have gHi : gain ≤ (p+1)/p := by
    have balance : p*(r-q) ≤ q*(r+1) := by nlinarith only [close]
    have le : (r-q)/(q*(r+1)) ≤ 1/p := by
      apply (div_le_div_iff₀ (by positivity) p0).2
      simpa only [mul_comm (r-q) p, one_mul] using balance
    dsimp only [gain]
    rw [ordered_swap_factor q0 r0.le, add_div, div_self p0.ne']
    linarith
  constructor
  · have p1 : 0 < p*p-1 := by nlinarith
    calc
      2 = (2*(p-1)/p) * (p*p/(p*p-1)) * ((p+1)/p) := by
        rw [div_mul_div_comm, div_mul_div_comm]
        symm
        apply (div_eq_iff (mul_ne_zero (mul_ne_zero p0.ne' p1.ne') p0.ne')).2
        ring
      _ < (2*(p-1)/p) * gain * ((p+1)/p) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left gLo a0) b0
      _ < (z * gain) * ((p+1)/p) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right lo g0) b0
  · calc
      _ ≤ (2*p/(p+1))*((p+1)/p) :=
        mul_le_mul hi gHi g0.le (by positivity)
      _ = 2 := by field_simp

theorem gap_swap_inequalities {x y p q r : ℕ}
    (x0 : 0 < x) (y0 : 0 < y) (large : 2 < p) (q0 : 0 < q)
    (close : p*r ≤ q*(p+r+1)) (gap : q+2 ≤ r) (below : r ≤ p)
    (lo : 2*(x*r)*(p-1) < (y*(r+1))*p)
    (hi : (y*(r+1))*(p+1) ≤ 2*(x*r)*p) :
    2*(x*q*p) < y*(q+1)*(p+1) ∧ y*(q+1) ≤ 2*x*q := by
  have X : (0 : ℚ) < x := by exact_mod_cast x0
  have Y : (0 : ℚ) < y := by exact_mod_cast y0
  have P : (2 : ℚ) < p := by exact_mod_cast large
  have Q : (0 : ℚ) < q := by exact_mod_cast q0
  have R : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  have p0 : (0 : ℚ) < p := by linarith
  let z : ℚ := (y * (r+1))/(x*r)
  have zLo : 2*((p:ℚ)-1)/p < z := by
    apply (div_lt_div_iff₀ p0 (by positivity : 0 < (x:ℚ)*r)).2
    have casted : ((2*(x*r)*(p-1):ℕ):ℚ) < ((y*(r+1))*p:ℕ) := by exact_mod_cast lo
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)] at casted
    nlinarith only [casted]
  have zHi : z ≤ 2*(p:ℚ)/(p+1) := by
    apply (div_le_div_iff₀ (by positivity : 0 < (x:ℚ)*r) (by positivity : (0:ℚ) < p+1)).2
    have casted : ((y*(r+1)*(p+1):ℕ):ℚ) ≤ ((2*(x*r)*p:ℕ):ℚ) := by exact_mod_cast hi
    push_cast at casted
    nlinarith only [casted]
  have adj : (p:ℚ)*r ≤ (q:ℚ)*(p+r+1) := by exact_mod_cast close
  have lowG : (2:ℚ) ≤ (r:ℚ)-(q:ℚ) := by
    have h : (q:ℚ)+2 ≤ (r:ℚ) := by exact_mod_cast gap
    linarith
  have highG : (r:ℚ) ≤ p := by exact_mod_cast below
  obtain ⟨above, after⟩ := gap_swap_ratio P Q adj lowG highG zLo zHi
  have adjusted : z * ((r:ℚ)*(q+1)/(q*(r+1))) = (y:ℚ)*(q+1)/((x:ℚ)*q) := by
    dsimp [z]
    field_simp
  rw [adjusted, div_mul_div_comm] at above
  rw [adjusted] at after
  have ab : (2:ℚ)*((x:ℚ)*q*p) < (y:ℚ)*(q+1)*(p+1) :=
    (lt_div_iff₀ (by positivity)).mp above
  have de : (y:ℚ)*(q+1) ≤ (2:ℚ)*((x:ℚ)*q) :=
    (div_le_iff₀ (by positivity)).mp after
  exact ⟨by exact_mod_cast ab, by exact_mod_cast (show (y:ℚ)*(q+1) ≤ 2*x*q by linarith only [de])⟩

end MinimalPrimitiveAbundant

namespace MinimalPrimitiveAbundant

open Finset OMA.S_oeis_a188342

theorem missing_prime_gives_smaller_primitive {S : Finset ℕ} {p e q : ℕ}
    (pp : p.Prime) (pOdd : Odd p) (primes : ∀ r ∈ S, r.Prime ∧ Odd r)
    (largest : ∀ r ∈ S, r < p) (repeated : 2 ≤ e)
    (primitive : PrimAbundant (S.prod id * p ^ e))
    (qp : q.Prime) (qOdd : Odd q) (fresh : q ∉ S) (below : q < p)
    (swap : (∀ r ∈ S, r < q) ∨ ∃ r ∈ S, q < r ∧ p*r ≤ q*(p+r+1)) :
    ∃ U : Finset ℕ, (∀ r ∈ U, r.Prime ∧ Odd r) ∧ U.card = S.card + 1 ∧
      PrimAbundant (U.prod id) ∧ U.prod id < S.prod id * p ^ e := by
  have pNew : p ∉ S := fun hp => (lt_irrefl p) (largest p hp)
  have allPrime (r : ℕ) (h : r ∈ S) : r.Prime := (primes r h).1
  rcases swap with tops | ⟨r, hr, qr, close⟩
  · obtain ⟨prim, smaller, card⟩ :=
      substitute_prime_above_squarefree_core pp allPrime pNew repeated primitive qp below tops
    refine ⟨insert q S, ?_, card, prim, smaller⟩
    intro r hr
    rcases mem_insert.mp hr with rfl | old
    · exact ⟨qp, qOdd⟩
    · exact primes r old
  · let T := S.erase r
    let x := T.prod id
    let y : ℕ := ∏ v ∈ T, (v + 1)
    have x0 : 0 < x := prod_pos fun v hv => (allPrime v (mem_of_mem_erase hv)).pos
    have y0 : 0 < y := prod_pos fun v hv => Nat.succ_pos v
    have xEq : x*r = S.prod id := prod_erase_mul S id hr
    have yEq : y*(r+1) = ∏ v ∈ S, (v+1) := prod_erase_mul S (·+1) hr
    have pBig : 2 < p := by
      have ps := pp.two_le
      obtain ⟨z, zOdd⟩ := pOdd
      omega
    have difference : q+2 ≤ r := by
      obtain ⟨a, ha⟩ := qOdd
      obtain ⟨b, hb⟩ := (primes r hr).2
      omega
    obtain ⟨lo, hi⟩ := sole_repeated_prime_brackets pp allPrime pNew repeated primitive
    rw [← xEq, ← yEq] at lo hi
    obtain ⟨abundant, deficient⟩ :=
      gap_swap_inequalities x0 y0 pBig qp.pos close difference (largest r hr).le lo hi
    have tq : q ∉ T := fun h => fresh (mem_of_mem_erase h)
    have tp : p ∉ insert q T := by
      intro h
      rcases mem_insert.mp h with eq | old
      · omega
      · exact pNew (mem_of_mem_erase old)
    let U := insert p (insert q T)
    have uPrimes (v : ℕ) (hv : v ∈ U) : v.Prime ∧ Odd v := by
      rcases mem_insert.mp hv with rfl | rest
      · exact ⟨pp, pOdd⟩
      · rcases mem_insert.mp rest with rfl | old
        · exact ⟨qp, qOdd⟩
        · exact primes v (mem_of_mem_erase old)
    have uLargest (v : ℕ) (hv : v ∈ U) : v ≤ p := by
      rcases mem_insert.mp hv with rfl | rest
      · exact le_rfl
      · rcases mem_insert.mp rest with rfl | old
        · exact below.le
        · exact (largest v (mem_of_mem_erase old)).le
    have uCard : U.card = S.card + 1 := by
      rw [show U = insert p (insert q T) from rfl, card_insert_of_notMem tp, card_insert_of_notMem tq,
        show T.card = S.card - 1 from card_erase_of_mem hr]
      have hNonempty : S.Nonempty := ⟨r, hr⟩
      have h := Finset.card_pos.mpr hNonempty
      omega
    have uProduct : U.prod id = x*q*p := by
      rw [show U = insert p (insert q T) from rfl, prod_insert tp, prod_insert tq]
      change p * (q * x) = x * q * p
      ring
    have uSigma : (∏ v ∈ U, (v+1)) = y*(q+1)*(p+1) := by
      simp only [U, prod_insert tp, prod_insert tq]
      dsimp only [y]
      ring
    have after : (∏ v ∈ U.erase p, (v+1)) ≤ 2 * (U.erase p).prod id := by
      rw [show U.erase p = insert q T from erase_insert tp, prod_insert tq, prod_insert tq, id]
      calc
        (q+1)*y = y*(q+1) := by ring
        _ ≤ 2*x*q := deficient
        _ = 2*(q*x) := by ring
    refine ⟨U, uPrimes, uCard, max_prime_enough (fun v hv => (uPrimes v hv).1) (mem_insert_self _ _) uLargest ?_ after, ?_⟩
    · rwa [uProduct, uSigma]
    · rw [uProduct, ← xEq]
      have pPow : p ≤ p ^ e := by
        simpa only [pow_one] using Nat.pow_le_pow_right pp.pos (show 1 ≤ e by omega)
      calc
        _ = x * (q*p) := by ring
        _ < x * (r*p) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right qr pp.pos) x0
        _ ≤ x * (r*p^e) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ pPow)
        _ = _ := by ring

end MinimalPrimitiveAbundant

namespace MinimalPrimitiveAbundant

open Finset OMA.S_oeis_a188342

theorem replace_smaller_repeated_prime {S : Finset ℕ} {p e q r : ℕ}
    (pp : p.Prime) (primes : ∀ t ∈ S, t.Prime) (pNew : p ∉ S) (repeated : 2 ≤ e)
    (old : PrimAbundant (S.prod id * p^e)) (qp : q.Prime) (qNew : q ∉ S)
    (below : q < p) (rIn : r ∈ S) (largest : ∀ t ∈ S, t ≤ r)
    (qBelow : q ≤ r) (close : p*r ≤ q*(p+r+1)) :
    PrimAbundant ((insert q S).prod id) ∧
      (insert q S).prod id < S.prod id * p^e ∧ (insert q S).card = S.card + 1 := by
  let X := S.prod id
  let Y := ∏ s ∈ S, (s+1)
  let T := S.erase r
  let x := T.prod id
  let y := ∏ s ∈ T, (s+1)
  have X0 : 0 < X := prod_pos fun s hs => (primes s hs).pos
  have Xeq : x*r = X := prod_erase_mul S id rIn
  have Yeq : y*(r+1) = Y := prod_erase_mul S (·+1) rIn
  obtain ⟨lo, hi⟩ := sole_repeated_prime_brackets pp primes pNew repeated old
  change 2*X*(p-1) < Y*p at lo
  change Y*(p+1) ≤ 2*X*p at hi
  have mult : p*q ≤ (p-1)*(q+1) := by
    conv_lhs => rw [show p = (p-1)+1 by omega, add_mul, one_mul]
    rw [mul_add, mul_one]
    omega
  have abundant : 2*X*q < Y*(q+1) := by
    apply Nat.lt_of_mul_lt_mul_right
    calc
      (2*X*q)*(p-1) = (2*X*(p-1))*q := by ring
      _ < (Y*p)*q := Nat.mul_lt_mul_of_pos_right lo qp.pos
      _ = Y*(p*q) := by ring
      _ ≤ Y*((p-1)*(q+1)) := Nat.mul_le_mul_left _ mult
      _ = (Y*(q+1))*(p-1) := by ring
  have enough : (q+1)*(r*p) ≤ q*((r+1)*(p+1)) := by
    calc
      _ = q*r*p+r*p := by ring
      _ ≤ q*r*p+q*(p+r+1) :=
        Nat.add_le_add_left (by simpa only [Nat.mul_comm r p] using close) _
      _ = _ := by ring
  have deficient : y*(q+1) ≤ 2*x*q := by
    rw [← Xeq, ← Yeq] at hi
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (primes r rIn).pos pp.pos)
    calc
      (y*(q+1))*(r*p) = y*((q+1)*(r*p)) := by ring
      _ ≤ y*(q*((r+1)*(p+1))) := Nat.mul_le_mul_left _ enough
      _ = (y*(r+1)*(p+1))*q := by ring
      _ ≤ (2*(x*r)*p)*q := Nat.mul_le_mul_right _ hi
      _ = (2*x*q)*(r*p) := by ring
  have qt : q ∉ T := fun h => qNew (mem_of_mem_erase h)
  have distinct : q ≠ r := fun eq => qNew (eq ▸ rIn)
  have erase : (insert q S).erase r = insert q T := by
    ext t
    by_cases eq : t = q
    · subst t
      simp [T, distinct]
    · simp [T, eq]
  have all (t : ℕ) (ht : t ∈ insert q S) : t.Prime := by
    rcases mem_insert.mp ht with rfl | rest
    · exact qp
    · exact primes t rest
  have top (t : ℕ) (ht : t ∈ insert q S) : t ≤ r := by
    rcases mem_insert.mp ht with rfl | rest
    · exact qBelow
    · exact largest t rest
  have pPow : p ≤ p^e := by
    simpa only [pow_one] using Nat.pow_le_pow_right pp.pos (show 1 ≤ e by omega)
  refine ⟨max_prime_enough all (mem_insert_of_mem rIn) top ?_ ?_, ?_, card_insert_of_notMem qNew⟩
  · rw [prod_insert qNew, prod_insert qNew, id]
    change 2*(q*X) < (q+1)*Y
    nlinarith only [abundant]
  · rw [erase, prod_insert qt, prod_insert qt, id]
    change (q+1)*y ≤ 2*(q*x)
    nlinarith only [deficient]
  · rw [prod_insert qNew, id, mul_comm q (S.prod id)]
    exact Nat.mul_lt_mul_of_pos_left (below.trans_le pPow) X0

end MinimalPrimitiveAbundant

namespace MinimalPrimitiveAbundant

open Real

theorem two_bertrand_real_bound {x : ℝ} (large : 1024 ≤ x) :
    2 * x * x * (2 * x) ^ √(2 * x) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
  have x0 : 0 < x := by linarith
  have x1 : 1 ≤ x := by linarith
  have nd : 512 ≤ x / 2 := by linarith
  have bd := Bertrand.real_main_inequality nd
  have bd2 := mul_le_mul bd bd (by positivity) (by positivity)
  have root : √(2 * x) ≤ (3 / 2 : ℝ) * √x := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg x)
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have base : 2 * x ≤ x ^ (5 / 4 : ℝ) := by
    have h : (2 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
      have pow16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        calc
          _ = ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
            norm_num
          _ = (2 : ℝ) ^ (4 * (1 / 4 : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
          _ = _ := by rw [show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]
      rw [← pow16]
      exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add x0, Real.rpow_one, mul_comm 2 x]
    exact mul_le_mul_of_nonneg_left h x0.le
  have growth : (2 * x) ^ √(2 * x) ≤ x ^ ((15 / 8 : ℝ) * √x) := by
    calc
      _ ≤ (x ^ (5 / 4 : ℝ)) ^ √(2 * x) :=
        Real.rpow_le_rpow (by positivity) base (Real.sqrt_nonneg _)
      _ = x ^ ((5 / 4 : ℝ) * √(2 * x)) := (Real.rpow_mul x0.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have room : 8 ≤ x ^ ((1 / 8 : ℝ) * √x) := by
    have sr : (32 : ℝ) ≤ √x := (Real.le_sqrt (by norm_num) x0.le).2 (by norm_num; exact large)
    calc
      8 ≤ x := by linarith
      _ = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have extra : 8 * (2 * x) ^ √(2 * x) ≤ x ^ (2 * √x) := by
    calc
      _ ≤ x ^ ((1 / 8 : ℝ) * √x) * x ^ ((15 / 8 : ℝ) * √x) :=
        mul_le_mul room growth (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add x0]; congr 1; ring
  have original :
      (x / 2) ^ (2 : ℕ) * x ^ (2 * √x) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
    have twoHalves : (2 : ℝ) * (x / 2) = x := by ring
    rw [twoHalves] at bd2
    calc
      _ = (x / 2 * x ^ √x * 4 ^ (x / 3)) * (x / 2 * x ^ √x * 4 ^ (x / 3)) := by
        rw [show 2 * √x = √x + √x by ring, Real.rpow_add x0,
          show 2 * x / 3 = x / 3 + x / 3 by ring, Real.rpow_add (by norm_num : 0 < (4 : ℝ))]
        ring
      _ ≤ 4 ^ (x / 2) * 4 ^ (x / 2) := bd2
      _ = _ := by rw [← Real.rpow_add (by norm_num : 0 < (4 : ℝ))]; congr 1; ring
  calc
    _ = (x / 2) ^ (2 : ℕ) * (8 * (2 * x) ^ √(2 * x)) * 4 ^ (2 * x / 3) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left extra (by positivity)) (by positivity)).trans original

theorem two_bertrand_nat_bound {n : ℕ} (large : 1024 ≤ n) :
    n * (2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
  rw [← @Nat.cast_le ℝ]
  simp only [Nat.cast_mul, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_ofNat]
  refine _root_.trans ?_ (two_bertrand_real_bound (by exact_mod_cast large))
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have lead : (n : ℝ) * (2 * (n : ℝ)) = 2 * (n : ℝ) * (n : ℝ) := by ring
  rw [lead]
  have hPow : (2 * (n : ℝ)) ^ (Nat.sqrt (2 * n) : ℝ) ≤ (2 * (n : ℝ)) ^ √(2 * (n : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    exact_mod_cast Real.nat_sqrt_le_real_sqrt
  have hFour : (4 : ℝ) ^ ((2 * n / 3 : ℕ) : ℝ) ≤ 4 ^ (2 * (n : ℝ) / 3) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact Nat.cast_div_le.trans (by norm_cast)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hPow (by positivity)) hFour (by positivity) (by positivity)

end MinimalPrimitiveAbundant

namespace MinimalPrimitiveAbundant

open Finset Nat


private theorem centralBinom_le_of_unique_high (n p : ℕ) (nLarge : 2 < n)
    (pBig : n < p) (pFits : p ≤ 2 * n)
    (unique : ∀ q : ℕ, q.Prime → n < q → q ≤ 2 * n → q = p) :
    n.centralBinom ≤ (2 * n) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) := by
  have n0 : 0 < n := (Nat.zero_le _).trans_lt nLarge
  have n2 : 1 ≤ 2 * n := Nat.mul_pos (by decide) n0
  let f (q : ℕ) := q ^ n.centralBinom.factorization q
  let R := Finset.range (2 * n / 3 + 1)
  have pOutside : p ∉ R := by
    have slack := Nat.div_le_self (2 * n) 3
    have small : 2 * n / 3 ≤ n := by omega
    simp only [R, Finset.mem_range, Nat.lt_succ_iff, not_le]
    exact small.trans_lt pBig
  have largeEnough : ∏ q ∈ insert p R, f q = ∏ q ∈ Finset.range (2 * n + 1), f q := by
    apply Finset.prod_subset
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | rest
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le pFits)
      · have : q ≤ 2 * n / 3 := by simpa only [R, Finset.mem_range, Nat.lt_succ_iff] using rest
        exact Finset.mem_range.mpr (by omega)
    · intro q qr missing
      have qFits := Nat.lt_succ_iff.mp (Finset.mem_range.mp qr)
      have neither : q ≠ p ∧ 2 * n / 3 < q := by
        simpa [R, Finset.mem_range, Nat.lt_succ_iff] using missing
      unfold f
      by_cases pp : q.Prime
      · have qSmall : q ≤ n := by
          by_contra! large
          exact neither.1 (unique q pp large qFits)
        have gap : 2 * n < 3 * q := by omega
        rw [factorization_centralBinom_of_two_mul_self_lt_three_mul nLarge qSmall gap, pow_zero]
      · rw [factorization_eq_zero_of_not_prime n.centralBinom pp, pow_zero]
  have value : n.centralBinom = f p * ∏ q ∈ R, f q := by
    rw [← Finset.prod_insert pOutside, largeEnough]
    exact n.prod_pow_factorization_centralBinom.symm
  have smallProduct : ∏ q ∈ R, f q ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    let S := R.filter Nat.Prime
    have eq : ∏ x ∈ S, f x = ∏ x ∈ R, f x := by
      refine Finset.prod_filter_of_ne fun q _ h => ?_
      contrapose h
      dsimp only [f]
      rw [factorization_eq_zero_of_not_prime n.centralBinom h, pow_zero]
    rw [← eq, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun q _ => (?_ : f q ≤ 2 * n)).trans ?_
      · exact pow_factorization_choose_le (Nat.mul_pos (by decide) n0)
      have count : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) :=
        by rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2 ((Finset.card_le_card fun q hq => ?_).trans count.le)
      obtain ⟨hPrime, hSmall⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hPrime).2.one_lt.le, hSmall⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun q hq => (?_ : f q ≤ q)).trans ?_
      · obtain ⟨hPrime, hSmall⟩ := Finset.mem_filter.mp hq
        refine (pow_right_mono₀ (Finset.mem_filter.mp hPrime).2.one_lt.le ?_).trans (pow_one q).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp (not_le.mp hSmall))
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun q hq _ => (Finset.mem_filter.mp hq).2.one_lt.le
  rw [value]
  exact Nat.mul_le_mul (pow_factorization_choose_le (Nat.mul_pos (by decide) n0)) smallProduct

theorem two_primes_after_large (n : ℕ) (large : 1024 ≤ n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ p < q ∧ q ≤ 2 * n := by
  by_contra fail
  obtain ⟨p, hp, pLarge, pBound⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have unique (q : ℕ) (hq : q.Prime) (qLarge : n < q) (qBound : q ≤ 2 * n) : q = p := by
    rcases lt_trichotomy q p with h | h | h
    · exact (fail ⟨q, p, hq, hp, qLarge, h, pBound⟩).elim
    · exact h
    · exact (fail ⟨p, q, hp, hq, pLarge, h, qBound⟩).elim
  have hi := centralBinom_le_of_unique_high n p (by omega) pLarge pBound unique
  have lo := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have upper := Nat.mul_le_mul_left n hi
  rw [← mul_assoc n (2 * n)] at upper
  have scaled : n * ((2 * n) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3))) ≤ 4 ^ n := by
    simpa only [Nat.mul_assoc] using two_bertrand_nat_bound large
  exact (not_lt_of_ge (upper.trans (by simpa only [Nat.mul_assoc] using scaled))) lo

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem two_primes_after (n : ℕ) (start : 6 ≤ n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ p < q ∧ q ≤ 2 * n := by
  by_cases large : 1024 ≤ n
  · exact two_primes_after_large n large
  · have finite : n < 1024 := by omega
    by_cases through6 : n ≤ 6
    · exact ⟨7, 11, by decide, by decide, by omega, by decide, by omega⟩
    by_cases through10 : n ≤ 10
    · exact ⟨11, 13, by decide, by decide, by omega, by decide, by omega⟩
    by_cases through16 : n ≤ 16
    · exact ⟨17, 19, by decide, by decide, by omega, by decide, by omega⟩
    by_cases through28 : n ≤ 28
    · exact ⟨29, 31, by decide, by decide, by omega, by decide, by omega⟩
    by_cases through46 : n ≤ 46
    · exact ⟨47, 53, by decide, by decide, by omega, by decide, by omega⟩
    by_cases through82 : n ≤ 82
    · exact ⟨83, 89, by decide, by decide, by omega, by decide, by omega⟩
    by_cases through156 : n ≤ 156
    · exact ⟨157, 163, by decide, by decide, by omega, by decide, by omega⟩
    by_cases through310 : n ≤ 310
    · exact ⟨311, 313, by decide, by decide, by omega, by decide, by omega⟩
    by_cases through616 : n ≤ 616
    · exact ⟨617, 619, by decide, by decide, by omega, by decide, by omega⟩
    exact ⟨1229, 1231, by decide, by decide, by omega, by decide, by omega⟩

end MinimalPrimitiveAbundant

namespace MinimalPrimitiveAbundant

open Finset OMA.S_oeis_a188342

private lemma odd_prod_of_odd_set {S : Finset ℕ} (odd : ∀ p ∈ S, Odd p) : Odd (S.prod id) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, id]
    exact (odd p (mem_insert_self _ _)).mul (ih fun q hq => odd q (mem_insert_of_mem hq))

private lemma four_dvd_sigma_of_odd_set {S : Finset ℕ} (size : 2 ≤ S.card)
    (odd : ∀ p ∈ S, Odd p) : 4 ∣ ∏ p ∈ S, (p + 1) := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have c := Finset.card_erase_of_mem hp
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase p).card)
  have two (r : ℕ) (hr : r ∈ S) : 2 ∣ r + 1 := by
    obtain ⟨a, ha⟩ := odd r hr
    exact ⟨a + 1, by omega⟩
  have p2 := two p hp
  have q2 := two q (mem_of_mem_erase hq)
  have tail : 2 ∣ ∏ r ∈ S.erase p, (r + 1) :=
    q2.trans (dvd_prod_of_mem (fun r => r + 1) hq)
  have both := Nat.mul_dvd_mul tail p2
  rw [prod_erase_mul S (fun r => r + 1) hp] at both
  exact both

theorem deficient_of_nonabundant_odd_support {S : Finset ℕ} (size : 2 ≤ S.card)
    (odd : ∀ p ∈ S, Odd p) (notAb : (∏ p ∈ S, (p + 1)) ≤ 2 * S.prod id) :
    (∏ p ∈ S, (p + 1)) < 2 * S.prod id := by
  obtain ⟨a, ha⟩ := odd_prod_of_odd_set odd
  obtain ⟨b, hb⟩ := four_dvd_sigma_of_odd_set size odd
  omega

theorem extend_squarefree_support {S : Finset ℕ} (size : 5 ≤ S.card)
    (all : ∀ p ∈ S, p.Prime ∧ Odd p) (primitive : PrimAbundant (S.prod id)) :
    ∃ U : Finset ℕ, U.card = S.card + 1 ∧
      (∀ p ∈ U, p.Prime ∧ Odd p) ∧ PrimAbundant (U.prod id) := by
  let nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
  let p := S.max' nonempty
  let E := S.erase p
  let x := E.prod id
  let y : ℕ := ∏ q ∈ E, (q + 1)
  have belongs : p ∈ S := Finset.max'_mem _ _
  have largest (q : ℕ) (hq : q ∈ S) : q ≤ p := Finset.le_max' _ _ hq
  have xP : x * p = S.prod id := prod_erase_mul S id belongs
  have yP : y * (p + 1) = ∏ q ∈ S, (q + 1) := prod_erase_mul S (· + 1) belongs
  have ep : p ∉ E := notMem_erase p S
  have ce : E.card = S.card - 1 := card_erase_of_mem belongs
  have ePrime (q : ℕ) (hq : q ∈ E) : q.Prime ∧ Odd q := all q (mem_of_mem_erase hq)
  have p6 : 6 ≤ p := by
    by_contra! small
    have inside : S ⊆ ({1, 3, 5} : Finset ℕ) := by
      intro q hq
      have lp := largest q hq
      obtain ⟨v, hv⟩ := (all q hq).2
      simp only [mem_insert, mem_singleton]
      omega
    have capped := card_le_card inside
    have ct : ({1, 3, 5} : Finset ℕ).card = 3 := by decide
    omega
  have ppos : 0 < p := (all p belongs).1.pos
  have p1 : 1 < p := by omega
  have x0 : 0 < x := prod_pos fun q hq => (ePrime q hq).1.pos
  have y0 : 0 < y := prod_pos fun _ _ => Nat.succ_pos _
  have product0 : 0 < S.prod id := prod_pos fun q hq => (all q hq).1.pos
  have whole : 2 * (x * p) < y * (p + 1) := by
    rw [xP, yP, ← sigma_of_prime_set (fun q hq => (all q hq).1)]
    exact (Nat.abundant_iff_sum_divisors.mp primitive.1)
  have after : y ≤ 2 * x := by
    have removed := ((primitive_iff_prime_removals product0).mp primitive).2
      p (by rwa [(prime_set_product (fun q hq => (all q hq).1)).2])
    have quotient : S.prod id / p = x :=
      Nat.div_eq_of_eq_mul_right ppos (by rw [← xP, mul_comm])
    rw [quotient, Nat.abundant_iff_sum_divisors, sigma_of_prime_set (fun q hq => (ePrime q hq).1), not_lt] at removed
    exact removed
  have strictly : y < 2 * x := deficient_of_nonabundant_odd_support (by omega) (fun q hq => (ePrime q hq).2) after
  let deficit := 2 * x - y
  have dpos : 0 < deficit := Nat.sub_pos_of_lt strictly
  have sumD : y + deficit = 2 * x := Nat.add_sub_of_le after
  have cross : p * deficit < y := by
    rw [show 2 * (x * p) = (2 * x) * p by ring, ← sumD] at whole
    nlinarith only [whole]
  let cut := y / deficit
  have cp : p ≤ cut := (Nat.le_div_iff_mul_le dpos).mpr cross.le
  obtain ⟨q, r, qPrime, rPrime, qCut, sep, rCut⟩ := two_primes_after cut (p6.trans cp)
  have pq : p < q := cp.trans_lt qCut
  have pr : p < r := pq.trans sep
  have qNew : q ∉ E := fun h => (not_le_of_gt pq) (largest q (mem_of_mem_erase h))
  have rNew : r ∉ insert q E := by
    intro h
    rcases mem_insert.mp h with eq | old
    · omega
    · exact (not_le_of_gt pr) (largest r (mem_of_mem_erase old))
  let U := insert r (insert q E)
  have UPrime (v : ℕ) (hv : v ∈ U) : v.Prime ∧ Odd v := by
    rcases mem_insert.mp hv with rfl | other
    · exact ⟨rPrime, rPrime.odd_of_ne_two (by omega)⟩
    · rcases mem_insert.mp other with rfl | old
      · exact ⟨qPrime, qPrime.odd_of_ne_two (by omega)⟩
      · exact ePrime _ old
  have UCard : U.card = S.card + 1 := by
    rw [show U = insert r (insert q E) from rfl, card_insert_of_notMem rNew, card_insert_of_notMem qNew, ce]
    omega
  have rf : r * deficit ≤ 2 * y := by
    apply (Nat.mul_le_mul_right deficit rCut).trans
    have base : cut * deficit ≤ y := Nat.div_mul_le_self _ _
    simpa only [mul_assoc] using Nat.mul_le_mul_left 2 base
  have qf : y < q * deficit := (Nat.div_lt_iff_lt_mul dpos).mp qCut
  have er : U.erase r = insert q E := erase_insert rNew
  have prodU : U.prod id = r * (q * x) := by
    simp [U, prod_insert rNew, prod_insert qNew, x]
  have sigU : (∏ v ∈ U, (v + 1)) = (r + 1) * ((q + 1) * y) := by
    simp [U, prod_insert rNew, prod_insert qNew, y]
  have rMax (v : ℕ) (hv : v ∈ U) : v ≤ r := by
    rcases mem_insert.mp hv with eq | rest
    · omega
    · rcases mem_insert.mp rest with eq | old
      · omega
      · exact ((largest v (mem_of_mem_erase old)).trans pr.le)
  refine ⟨U, UCard, UPrime, max_prime_enough (fun v hv => (UPrime v hv).1) (mem_insert_self _ _) rMax ?_ ?_⟩
  · rw [prodU, sigU, show 2 * (r * (q * x)) = (2 * x) * q * r by ring]
    have cross := Nat.mul_le_mul_right q rf
    have order := Nat.mul_le_mul_right y sep.le
    rw [← sumD]
    nlinarith only [cross, order, y0]
  · rw [er, prod_insert qNew, prod_insert qNew, id]
    change (q + 1) * y ≤ 2 * (q * x)
    rw [show 2 * (q * x) = q * (2 * x) by ring, ← sumD]
    nlinarith only [qf]

theorem squarefree_support_every_count (k : ℕ) (size : 5 ≤ k) :
    ∃ S : Finset ℕ, S.card = k ∧ (∀ p ∈ S, p.Prime ∧ Odd p) ∧ PrimAbundant (S.prod id) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le size
  induction j with
  | zero =>
    let S : Finset ℕ := {3, 5, 7, 11, 13}
    have all : ∀ p ∈ S, p.Prime ∧ Odd p := by decide
    exact ⟨S, by decide, all, primitive_prime_set (fun p hp => (all p hp).1) (by decide) (by decide)⟩
  | succ j ih =>
    obtain ⟨S, size, all, abundant⟩ := ih (by omega)
    obtain ⟨U, grew, more, primitive⟩ := extend_squarefree_support (by omega) all abundant
    exact ⟨U, by omega, more, primitive⟩

theorem squarefree_primitive_exists (k : ℕ) (size : 5 ≤ k) :
    ∃ n : ℕ, Odd n ∧ PrimAbundant n ∧ n.primeFactors.card = k ∧ Squarefree n := by
  obtain ⟨S, count, all, primitive⟩ := squarefree_support_every_count k size
  obtain ⟨square, factors⟩ := prime_set_product (fun p hp => (all p hp).1)
  exact ⟨S.prod id, odd_prod_of_odd_set (fun p hp => (all p hp).2), primitive,
    by rw [factors, count], square⟩

end MinimalPrimitiveAbundant

namespace MinimalPrimitiveAbundant

open Finset ArithmeticFunction OMA.S_oeis_a188342
open scoped sigma


theorem sigma_removal_balance {n p : ℕ} (positive : 0 < n) (pr : p.Prime) (dvd : p ∣ n) :
    σ 1 (n/p) * p * ((∑ i ∈ range (n.factorization p), p ^ (i+1))+1) = σ 1 n * (∑ i ∈ range (n.factorization p), p ^ (i+1)) := by
  let e := n.factorization p
  let m := ordCompl[p] n
  have epos : 0 < e := pr.factorization_pos_of_dvd positive.ne' dvd
  have splitN : p^e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have eEq : e-1+1 = e := by omega
  have power : p^e = p^(e-1)*p :=
    (congrArg (fun k : ℕ => p^k) eEq.symm).trans (pow_succ p (e-1))
  have divN : n/p = p^(e-1) * m := by
    apply Nat.div_eq_of_eq_mul_right pr.pos
    calc
      n = p^e * m := splitN.symm
      _ = p * (p^(e-1) * m) := by rw [power]; ring
  have cp : p.Coprime m := Nat.coprime_ordCompl pr positive.ne'
  have sigmaN : σ 1 n = (∑ j ∈ range (e + 1), p ^ j) * σ 1 m := by
    conv_lhs => rw [← splitN]
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (cp.pow_left e)]
    rw [sigma_one_apply_prime_pow pr]
  have sigmaD : σ 1 (n/p) = (∑ j ∈ range ((e-1) + 1), p ^ j) * σ 1 m := by
    rw [divN, (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (cp.pow_left (e-1))]
    rw [sigma_one_apply_prime_pow pr]
  have W : (∑ j ∈ range (e + 1), p ^ j) = (∑ i ∈ range (n.factorization p), p ^ (i+1))+1 := by
    simp only [e, Finset.sum_range_succ', pow_zero]
  have W' : p * (∑ j ∈ range ((e-1) + 1), p ^ j) = (∑ i ∈ range (n.factorization p), p ^ (i+1)) := by
    rw [eEq, mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [pow_succ, mul_comm]
  rw [sigmaN, sigmaD, W, ← W']
  ring

end MinimalPrimitiveAbundant

namespace MinimalPrimitiveAbundant

open Finset ArithmeticFunction OMA.S_oeis_a188342
open scoped sigma


theorem primitive_abundant_prime_interval {x q : ℕ} (x0 : 0 < x) (qp : q.Prime)
    (qc : q.Coprime x) (nonabundant : σ 1 x ≤ 2*x) :
    let δ := 2*x - σ 1 x
    let W := x.primeFactors.sup (fun r => ∑ i ∈ range (x.factorization r), r ^ (i+1))
    PrimAbundant (x*q) ↔ δ*q < σ 1 x ∧ (σ 1 x)*W ≤ q*(δ*W + 2*x) := by
  dsimp only
  let δ := 2*x - σ 1 x
  let W := x.primeFactors.sup (fun r => ∑ i ∈ range (x.factorization r), r ^ (i+1))
  change PrimAbundant (x*q) ↔ δ*q < σ 1 x ∧ (σ 1 x)*W ≤ q*(δ*W+2*x)
  have balance : δ + σ 1 x = 2*x := Nat.sub_add_cancel nonabundant
  have sigmaPrime : σ 1 q = q+1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm 1 q] using
      (sigma_one_apply_prime_pow (i := 1) qp)
  have sigmaAppend {y : ℕ} (coprime : q.Coprime y) :
      σ 1 (y*q) = σ 1 y*(q+1) := by
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime coprime.symm, sigmaPrime]
  have factors : (x*q).primeFactors = insert q x.primeFactors := by
    rw [Nat.primeFactors_mul x0.ne' qp.ne_zero, qp.primeFactors]
    ext t
    simp
  have newAbove : (x*q).Abundant ↔ δ*q < σ 1 x := by
    rw [Nat.abundant_iff_sum_divisors, ← sigma_one_apply, sigmaAppend qc, ← mul_assoc,
      ← balance, Nat.mul_add, Nat.add_mul, mul_one]
    omega
  have newRemoval : ¬ (x*q/q).Abundant := by
    rw [Nat.div_eq_of_eq_mul_right qp.pos (mul_comm x q), Nat.abundant_iff_sum_divisors,
      ← sigma_one_apply, not_lt]
    exact nonabundant
  have oldRemoval (r : ℕ) (hr : r ∈ x.primeFactors) :
      ¬ (x*q/r).Abundant ↔ σ 1 x*(∑ i ∈ range (x.factorization r), r ^ (i+1)) ≤ q*(δ*(∑ i ∈ range (x.factorization r), r ^ (i+1))+2*x) := by
    have rp := Nat.prime_of_mem_primeFactors hr
    have rd := Nat.dvd_of_mem_primeFactors hr
    let w := (∑ i ∈ range (x.factorization r), r ^ (i+1))
    have rDiv : x*q/r = (x/r)*q := by
      apply Nat.div_eq_of_eq_mul_right rp.pos
      calc
        x*q = ((x/r)*r)*q := by rw [Nat.div_mul_cancel rd]
        _ = r*((x/r)*q) := by ring
    rw [rDiv, Nat.abundant_iff_sum_divisors, ← sigma_one_apply, not_lt,
      sigmaAppend (qc.coprime_dvd_right (Nat.div_dvd_of_dvd rd))]
    change σ 1 (x/r)*(q+1) ≤ 2*((x/r)*q) ↔ σ 1 x*w ≤ q*(δ*w+2*x)
    have left :
        (σ 1 (x/r)*(q+1))*(r*(w+1)) = σ 1 x*w*(q+1) := by
      calc
        _ = (σ 1 (x/r)*r*(w+1))*(q+1) := by ring
        _ = _ := by rw [sigma_removal_balance x0 rp rd]
    have right :
        (2*((x/r)*q))*(r*(w+1)) = 2*x*q*(w+1) := by
      calc
        _ = 2*((x/r)*r)*q*(w+1) := by ring
        _ = _ := by rw [Nat.div_mul_cancel rd]
    have scaled :
        σ 1 (x/r)*(q+1) ≤ 2*((x/r)*q) ↔ σ 1 x*w*(q+1) ≤ 2*x*q*(w+1) := by
      rw [← left, ← right]
      exact ⟨fun h => Nat.mul_le_mul_right _ h, fun h =>
        Nat.le_of_mul_le_mul_right h (Nat.mul_pos rp.pos (Nat.succ_pos w))⟩
    rw [scaled]
    have shifted : 2*x*q*(w+1) = (σ 1 x*w)*q + q*(δ*w+2*x) := by
      calc
        2*x*q*(w+1) = 2*x*w*q+q*(2*x) := by ring
        _ = (δ+σ 1 x)*w*q+q*(2*x) := by rw [balance]
        _ = _ := by ring
    rw [shifted, Nat.mul_add, mul_one]
    omega
  have monotone {w : ℕ} (le : w ≤ W) (bound : σ 1 x*W ≤ q*(δ*W+2*x)) :
      σ 1 x*w ≤ q*(δ*w+2*x) := by
    by_cases small : σ 1 x ≤ q*δ
    · calc
        σ 1 x*w ≤ (q*δ)*w := Nat.mul_le_mul_right _ small
        _ ≤ q*(δ*w+2*x) := by rw [Nat.mul_add, Nat.mul_assoc]; exact Nat.le_add_right _ _
    · let a := σ 1 x - q*δ
      have sum : σ 1 x = a + q*δ := (Nat.sub_add_cancel (by omega)).symm
      rw [sum, Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at bound ⊢
      have intermediate : a*W ≤ q*(2*x) := by omega
      have lower := (Nat.mul_le_mul_left a le).trans intermediate
      omega
  rw [primitive_iff_prime_removals (Nat.mul_pos x0 qp.pos), newAbove]
  constructor
  · rintro ⟨above, removals⟩
    refine ⟨above, ?_⟩
    by_cases nonempty : x.primeFactors.Nonempty
    · obtain ⟨r, hr, largest⟩ := exists_mem_eq_sup x.primeFactors nonempty (fun r => ∑ i ∈ range (x.factorization r), r ^ (i+1))
      have rIn : r ∈ (x*q).primeFactors := factors ▸ mem_insert_of_mem hr
      change W = (∑ i ∈ range (x.factorization r), r ^ (i+1)) at largest
      rw [largest]
      exact (oldRemoval r hr).mp (removals r rIn)
    · have zero : W = 0 := by simp [W, not_nonempty_iff_eq_empty.mp nonempty]
      simp [zero]
  · rintro ⟨above, maximum⟩
    refine ⟨above, fun r hr => ?_⟩
    rw [factors] at hr
    rcases mem_insert.mp hr with eq | old
    · subst r
      exact newRemoval
    · exact (oldRemoval r old).mpr (monotone (le_sup (f := fun r => ∑ i ∈ range (x.factorization r), r ^ (i+1)) old) maximum)

end MinimalPrimitiveAbundant

namespace MinimalPrimitiveAbundant

open Finset ArithmeticFunction OMA.S_oeis_a188342
open scoped sigma

theorem minimum_excludes_new_prime_interval {n p q : ℕ} (oddN : Odd n) (primitive : PrimAbundant n)
    (minimal : ¬ ∃ m < n, Odd m ∧ PrimAbundant m ∧ m.primeFactors.card = n.primeFactors.card)
    (pIn : p ∈ n.primeFactors) (qp : q.Prime) (oddQ : Odd q)
    (fresh : q ∉ n.primeFactors) (smaller : q < p^n.factorization p) :
    let x := ordCompl[p] n
    let δ := 2*x - σ 1 x
    let W := x.primeFactors.sup (fun r => ∑ i ∈ range (x.factorization r), r ^ (i+1))
    σ 1 x ≤ δ*q ∨ q*(δ*W+2*x) < σ 1 x*W := by
  dsimp only
  let x := ordCompl[p] n
  let e := n.factorization p
  have pp := Nat.prime_of_mem_primeFactors pIn
  have n0 := (Nat.mem_primeFactors.mp pIn).2.2
  have e0 : 0 < e := pp.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors pIn)
  have split : p^e*x = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have x0 : 0 < x := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact n0 (by rw [← split, zero, mul_zero])
  have xDvd : x ∣ n := ⟨p^e, by rw [← split, mul_comm]⟩
  have old : x < n := by
    rw [← split]
    have power : 1 < p^e := one_lt_pow₀ pp.one_lt e0.ne'
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right power x0
  have sigmaX : σ 1 x ≤ 2*x := by
    have deficient := primitive.2 x (Nat.mem_properDivisors.mpr ⟨xDvd,old⟩)
    rwa [Nat.abundant_iff_sum_divisors, ← sigma_one_apply, not_lt] at deficient
  have pCoprime : p.Coprime x := Nat.coprime_ordCompl pp n0
  have qCoprime : q.Coprime x := by
    apply qp.coprime_iff_not_dvd.mpr
    intro dvd
    exact fresh (Nat.mem_primeFactors.mpr ⟨qp,dvd.trans xDvd,n0⟩)
  have qNot : q ∉ x.primeFactors := fun h =>
    (qp.coprime_iff_not_dvd.mp qCoprime) (Nat.dvd_of_mem_primeFactors h)
  have pNot : p ∉ x.primeFactors := fun h =>
    (pp.coprime_iff_not_dvd.mp pCoprime) (Nat.dvd_of_mem_primeFactors h)
  have oldFactors : n.primeFactors = insert p x.primeFactors := by
    rw [← split, Nat.primeFactors_mul (pow_ne_zero _ pp.ne_zero) x0.ne',
      Nat.primeFactors_prime_pow e0.ne' pp, singleton_union]
  have newFactors : (x*q).primeFactors = insert q x.primeFactors := by
    rw [Nat.primeFactors_mul x0.ne' qp.ne_zero, qp.primeFactors, union_comm, singleton_union]
  have count : (x*q).primeFactors.card = n.primeFactors.card := by
    rw [newFactors, oldFactors, card_insert_of_notMem qNot, card_insert_of_notMem pNot]
  have oddX : Odd x := by
    apply Nat.not_even_iff_odd.mp
    intro even
    exact (Nat.not_even_iff_odd.mpr oddN) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp even).trans xDvd))
  have less : x*q < n := by
    rw [← split, mul_comm (p^e) x]
    exact Nat.mul_lt_mul_of_pos_left smaller x0
  have notFix : ¬ PrimAbundant (x*q) :=
    fun h => minimal ⟨x*q, less, oddX.mul oddQ, h, count⟩
  have exactInterval := primitive_abundant_prime_interval x0 qp qCoprime sigmaX
  dsimp only at exactInterval
  rw [exactInterval] at notFix
  push Not at notFix
  exact or_iff_not_imp_left.mpr fun h => notFix (Nat.lt_of_not_ge h)

end MinimalPrimitiveAbundant

namespace OMA.R_oeis_a188342_R1

open Finset OMA.S_oeis_a188342 MinimalPrimitiveAbundant

private theorem prime_mem_information {n : ℕ} (oddN : Odd n)
    {p : ℕ} (mem : p ∈ n.primeFactors) : p.Prime ∧ Odd p ∧ 0 < n.factorization p := by
  obtain ⟨pp, dvd, n0⟩ := Nat.mem_primeFactors.mp mem
  refine ⟨pp, pp.odd_of_ne_two ?_, pp.factorization_pos_of_dvd n0 dvd⟩
  rintro rfl
  exact (Nat.not_even_iff_odd.mpr oddN) (even_iff_two_dvd.mpr dvd)

private lemma prod_odd {S : Finset ℕ} (all : ∀ p ∈ S, Odd p) : Odd (S.prod id) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, id]
    exact (all p (mem_insert_self _ _)).mul (ih fun q hq => all q (mem_insert_of_mem hq))

def H1 : Prop :=
  ∀ n : ℕ, Odd n → PrimAbundant n → 5 ≤ n.primeFactors.card →
    (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧
      1 < n.factorization p ∧ 1 < n.factorization q) →
    (∀ p ∈ n.primeFactors, 1 < n.factorization p →
      ∀ q : ℕ, q.Prime → Odd q → q ∉ n.primeFactors → q < p ^ n.factorization p →
      let x := ordCompl[p] n
      let δ := 2*x - ArithmeticFunction.sigma 1 x
      let W := x.primeFactors.sup (fun r => ∑ i ∈ range (x.factorization r), r ^ (i+1))
      ArithmeticFunction.sigma 1 x ≤ δ*q ∨
        q*(δ*W+2*x) < ArithmeticFunction.sigma 1 x*W) →
    ∃ m < n, Odd m ∧ PrimAbundant m ∧ m.primeFactors.card = n.primeFactors.card

def H2 : Prop :=
  ∀ n p r : ℕ, Odd n → PrimAbundant n → 5 ≤ n.primeFactors.card →
    p ∈ n.primeFactors → 1 < n.factorization p →
    (∀ q ∈ n.primeFactors, q ≠ p → n.factorization q = 1) →
    r ∈ n.primeFactors → p < r → (∀ t ∈ n.primeFactors, t ≤ r) →
    (∀ q : ℕ, q.Prime → Odd q → q < p → p*r ≤ q*(p+r+1) → q ∈ n.primeFactors) →
    ∃ m < n, Odd m ∧ PrimAbundant m ∧ m.primeFactors.card = n.primeFactors.card

def H3 : Prop :=
  ∀ n p : ℕ, Odd n → PrimAbundant n → 5 ≤ n.primeFactors.card →
    p ∈ n.primeFactors → 1 < n.factorization p →
    (∀ q ∈ n.primeFactors, q ≠ p → n.factorization q = 1) →
    (∀ q ∈ n.primeFactors, q ≤ p) →
    (∀ q : ℕ, q.Prime → Odd q → q < p → q ∉ n.primeFactors →
      (∃ r ∈ n.primeFactors, q < r ∧ r < p) ∧
      ∀ r ∈ n.primeFactors, q < r → r < p → q*(p+r+1) < p*r) →
    ∃ m < n, Odd m ∧ PrimAbundant m ∧ m.primeFactors.card = n.primeFactors.card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a188342.main := by
  intro twoRepeated smallerRepeated farExchange k kLarge
  let candidates : Set ℕ :=
    {n | Odd n ∧ PrimAbundant n ∧ n.primeFactors.card = k}
  obtain ⟨m, oddM, primitiveM, cardM, _⟩ := squarefree_primitive_exists k kLarge
  have A : a k ∈ candidates := Nat.sInf_mem ⟨m, oddM, primitiveM, cardM⟩
  let n := a k
  have oddN : Odd n := A.1
  have primitiveN : PrimAbundant n := A.2.1
  have countN : n.primeFactors.card = k := A.2.2
  have n0 : n ≠ 0 := by
    obtain ⟨j, hj⟩ := oddN
    omega
  have largeN : 5 ≤ n.primeFactors.card := countN ▸ kLarge
  have no_smaller : ¬ ∃ m < n, Odd m ∧ PrimAbundant m ∧ m.primeFactors.card = n.primeFactors.card := by
    rintro ⟨m, below, oddM, primitiveM, cardM⟩
    have included : m ∈ candidates := ⟨oddM, primitiveM, cardM.trans countN⟩
    exact (not_lt_of_ge (Nat.sInf_le included)) below
  by_contra nonSq
  change ¬ Squarefree n at nonSq
  rw [Nat.squarefree_iff_prime_squarefree] at nonSq
  push Not at nonSq
  obtain ⟨p, pp, sqDvd⟩ := nonSq
  have pIn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨pp, (dvd_mul_right p p).trans sqDvd, n0⟩
  have pRep : 1 < n.factorization p :=
    (pp.pow_dvd_iff_le_factorization n0).mp (by simpa only [pow_two] using sqDvd)
  have unique (q : ℕ) (hq : q ∈ n.primeFactors) (ne : q ≠ p) :
      n.factorization q = 1 := by
    have pos := (prime_mem_information oddN hq).2.2
    by_contra! notOne
    have more : 1 < n.factorization q := by omega
    apply no_smaller (twoRepeated n oddN primitiveN largeN
      ⟨p, pIn, q, hq, ne.symm, pRep, more⟩ ?_)
    intro r hr _ s sp so fresh smaller
    exact minimum_excludes_new_prime_interval oddN primitiveN no_smaller hr sp so fresh smaller
  let S := n.primeFactors.erase p
  have card : S.card + 1 = n.primeFactors.card := by
    rw [show S.card = n.primeFactors.card - 1 from card_erase_of_mem pIn]
    omega
  have form : n = S.prod id * p ^ n.factorization p := by
    calc
      n = ∏ r ∈ n.primeFactors, r ^ n.factorization r := by
        rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self n0]
      _ = (∏ r ∈ S, r ^ n.factorization r) * p ^ n.factorization p := by
        symm
        exact prod_erase_mul _ _ pIn
      _ = _ := by
        congr 1
        apply prod_congr rfl
        intro r hr
        rw [unique r (mem_of_mem_erase hr) (ne_of_mem_erase hr), pow_one, id]
  have all (r : ℕ) (hr : r ∈ S) : r.Prime ∧ Odd r := by
    have t := prime_mem_information oddN (mem_of_mem_erase hr)
    exact ⟨t.1,t.2.1⟩
  have shaped : PrimAbundant (S.prod id * p ^ n.factorization p) := form ▸ primitiveN
  have rejectSet {U : Finset ℕ} (uAll : ∀ t ∈ U, t.Prime ∧ Odd t) (uCard : U.card = S.card + 1)
      (uPrim : PrimAbundant (U.prod id)) (smaller : U.prod id < S.prod id * p ^ n.factorization p) :
      False := by
    have sup := (prime_set_product fun r hr => (uAll r hr).1).2
    apply no_smaller
    refine ⟨U.prod id, ?_, prod_odd (fun r hr => (uAll r hr).2), uPrim, ?_⟩
    · rwa [← form] at smaller
    · rw [sup, uCard, card]
  have largest (t : ℕ) (hT : t ∈ n.primeFactors) : t ≤ p := by
    by_contra! larger
    have tIn : t ∈ S := mem_erase.mpr ⟨larger.ne', hT⟩
    let r := S.max' ⟨t,tIn⟩
    have rIn : r ∈ S := max'_mem _ _
    have pBelow : p < r := larger.trans_le (le_max' S t tIn)
    have rLargest (q : ℕ) (hQ : q ∈ n.primeFactors) : q ≤ r := by
      by_cases eq : q = p
      · exact eq ▸ pBelow.le
      · exact le_max' S q (mem_erase.mpr ⟨eq,hQ⟩)
    have forced (q : ℕ) (qp : q.Prime) (oddQ : Odd q) (below : q < p)
        (close : p*r ≤ q*(p+r+1)) : q ∈ n.primeFactors := by
      by_contra missing
      have qNew : q ∉ S := fun h => missing (mem_of_mem_erase h)
      obtain ⟨uPrim, uSmaller, uCount⟩ := replace_smaller_repeated_prime
        pp (fun q h => (all q h).1) (notMem_erase _ _) pRep shaped qp qNew below rIn
        (fun q h => rLargest q (mem_of_mem_erase h)) (below.trans pBelow).le close
      have uAll (q' : ℕ) (h : q' ∈ insert q S) : q'.Prime ∧ Odd q' := by
        rcases mem_insert.mp h with rfl | rest
        · exact ⟨qp,oddQ⟩
        · exact all q' rest
      exact rejectSet uAll uCount uPrim uSmaller
    exact no_smaller (smallerRepeated n p r oddN primitiveN largeN pIn pRep unique
      (mem_of_mem_erase rIn) pBelow rLargest forced)
  have missingFar (q : ℕ) (qp : q.Prime) (oddQ : Odd q) (below : q < p)
      (missing : q ∉ n.primeFactors) :
      (∃ r ∈ n.primeFactors, q < r ∧ r < p) ∧
      ∀ r ∈ n.primeFactors, q < r → r < p → q*(p+r+1) < p*r := by
    have biggest (r : ℕ) (hr : r ∈ S) : r < p :=
      lt_of_le_of_ne (largest r (mem_of_mem_erase hr)) (ne_of_mem_erase hr)
    have blocked :
        ¬ ((∀ r ∈ S, r < q) ∨ ∃ r ∈ S, q < r ∧ p*r ≤ q*(p+r+1)) := by
      intro allowed
      obtain ⟨U, uAll, uCard, uPrim, smaller⟩ := missing_prime_gives_smaller_primitive
        pp (prime_mem_information oddN pIn).2.1 all biggest pRep shaped qp oddQ
        (fun h => missing (mem_of_mem_erase h)) below allowed
      exact rejectSet uAll uCard uPrim smaller
    constructor
    · by_contra! absent
      apply blocked
      left
      intro r hr
      have le : r ≤ q := by
        by_contra! above
        exact (not_le_of_gt (biggest r hr)) (absent r (mem_of_mem_erase hr) above)
      exact lt_of_le_of_ne le (fun eq => missing (eq ▸ mem_of_mem_erase hr))
    · intro r hr above rp
      by_contra! close
      exact blocked (.inr ⟨r, mem_erase.mpr ⟨rp.ne, hr⟩, above, close⟩)
  exact no_smaller (farExchange n p oddN primitiveN largeN pIn pRep unique largest missingFar)

end OMA.R_oeis_a188342_R1
