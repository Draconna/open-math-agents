import OMAReductions.R_oeis_a002893_R1
import Mathlib.Data.Nat.Choose.Lucas

/-!
At a Wieferich prime degree, modulo the square of that prime the monic
reciprocal is X^p + 2. Its derivative at -2 has valuation one. If it
factors, both factors reduce to powers of X + 2, so one factor must be
linear. Two small finite field root checks settle degrees 1093 and 3511.

For the earlier binary and higher-power analysis, see the work of
marbin2050 and k-irona recorded in desk notes 836304 and 518810.
-/

namespace SunPrimeDegree

open Polynomial Finset
open OMA.R_oeis_a002893_R1.PrimePower

private theorem reversed_top (n : ℕ) : ((fun n : ℕ => (∑ k ∈ Finset.range (n + 1), Polynomial.C ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ℤ) * Polynomial.X ^ (n - k) : ℤ[X])) n).coeff n = 1 := by
  rw [finsetSum_coeff, sum_eq_single 0]
  · simp
  · intro k hk h0
    have below := Finset.mem_range.mp hk
    have : n - k ≠ n := by omega
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm this)]
  · simp

theorem reversed_degree (n : ℕ) : ((fun n : ℕ => (∑ k ∈ Finset.range (n + 1), Polynomial.C ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ℤ) * Polynomial.X ^ (n - k) : ℤ[X])) n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le n k)
  · rw [reversed_top]
    decide

theorem reversed_monic (n : ℕ) : ((fun n : ℕ => (∑ k ∈ Finset.range (n + 1), Polynomial.C ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ℤ) * Polynomial.X ^ (n - k) : ℤ[X])) n).Monic := by
  rw [Monic, leadingCoeff, reversed_degree, reversed_top]

private theorem sparse_square {p : ℕ} (hp : p.Prime) :
    ((fun n : ℕ => (∑ k ∈ Finset.range (n + 1), Polynomial.C ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ℤ) * Polynomial.X ^ (n - k) : ℤ[X])) p).map (Int.castRingHom (ZMod (p ^ 2))) = X ^ p + C 2 := by
  have atTop : ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) p p : ZMod (p ^ 2)) = 2 := by
    simpa using centralChoose_cast hp 1
  have atMiddle (k : ℕ) (pos : 0 < k) (less : k < p) :
      ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) p k : ZMod (p ^ 2)) = 0 := by
    apply (ZMod.natCast_eq_zero_iff ..).mpr
    have h : p ^ 2 ∣ p.choose k ^ 2 := by
      simpa using (choose_sq_dvd hp (r := 1) pos (by simpa using less))
    exact dvd_mul_of_dvd_left h _
  simp only [Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
    Int.coe_castRingHom, Int.cast_natCast]
  rw [sum_range_succ, sum_eq_single 0]
  · have atZero : ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) p 0 : ZMod (p ^ 2)) = 1 := by simp
    have first := congrArg Polynomial.C atZero
    have last := congrArg Polynomial.C atTop
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, mul_one]
    rw [first, last, C_1, one_mul]
  · intro k hk h0
    rw [atMiddle k (Nat.pos_of_ne_zero h0) (mem_range.mp hk), C_0, zero_mul]
  · exact fun h => (h (mem_range.mpr hp.pos)).elim

private theorem sparse_prime {p : ℕ} (hp : p.Prime) :
    ((fun n : ℕ => (∑ k ∈ Finset.range (n + 1), Polynomial.C ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ℤ) * Polynomial.X ^ (n - k) : ℤ[X])) p).map (Int.castRingHom (ZMod p)) =
      (X - C ((-2 : ℤ) : ZMod p)) ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod (p ^ 2))
  let ψ := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have castEq : ψ.comp φ = Int.castRingHom (ZMod p) := Subsingleton.elim _ _
  rw [← castEq, ← Polynomial.map_map, sparse_square hp]
  change (X ^ p + C (2 : ZMod (p ^ 2))).map ψ = _
  rw [Polynomial.map_add, Polynomial.map_pow, map_X, map_C, map_ofNat]
  simp only [Int.cast_neg, Int.cast_ofNat, map_neg, sub_neg_eq_add]
  rw [add_pow_char, ← map_pow, ZMod.pow_card]

private theorem derivative_not_divisible {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (p : ℤ) ^ 2 ∣ ((fun n : ℕ => (∑ k ∈ Finset.range (n + 1), Polynomial.C ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ℤ) * Polynomial.X ^ (n - k) : ℤ[X])) p).derivative.eval (-2) := by
  intro divisible
  let φ := Int.castRingHom (ZMod (p ^ 2))
  have vanish : φ (((fun n : ℕ => (∑ k ∈ Finset.range (n + 1), Polynomial.C ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ℤ) * Polynomial.X ^ (n - k) : ℤ[X])) p).derivative.eval (-2)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (by exact_mod_cast divisible)
  rw [← eval_map_apply, ← derivative_map, sparse_square hp] at vanish
  simp only [derivative_add, derivative_C, add_zero, derivative_X_pow, eval_mul, eval_C, eval_pow,
    eval_X] at vanish
  have vanish' : (p : ZMod (p ^ 2)) * (-(2 : ZMod (p ^ 2))) ^ (p - 1) = 0 := by
    simpa [φ] using vanish
  have notTwo : ¬ p ∣ 2 := fun h => odd ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
  have unit : IsUnit (-(2 : ZMod (p ^ 2))) :=
    ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr notTwo).neg
  have zero := (unit.pow (p - 1)).mul_left_eq_zero.mp vanish'
  have div : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff ..).mp zero
  have less : p < p ^ 2 := by
    rw [pow_two]
    exact lt_mul_of_one_lt_right hp.pos hp.one_lt
  exact (not_le_of_gt less) (Nat.le_of_dvd hp.pos div)

private theorem factor_evaluations {p : ℕ} (hp : p.Prime) {P Q : ℤ[X]}
    (sparse : P.map (Int.castRingHom (ZMod p)) = (X - C ((-2 : ℤ) : ZMod p)) ^ P.natDegree)
    (monic : Q.Monic) (factor : Q ∣ P) (large : 2 ≤ Q.natDegree) :
    (p : ℤ) ∣ Q.eval (-2) ∧ (p : ℤ) ∣ Q.derivative.eval (-2) := by
  have : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  let linear : (ZMod p)[X] := X - C (φ (-2))
  have linearMonic : linear.Monic := monic_X_sub_C _
  have powerDiv : Q.map φ ∣ linear ^ P.natDegree := by
    have sparse' : P.map φ = linear ^ P.natDegree := sparse
    rw [← sparse']
    exact map_dvd (mapRingHom φ) factor
  obtain ⟨i, _, assoc⟩ := (dvd_prime_pow (prime_X_sub_C (φ (-2))) _).mp powerDiv
  have reduced := eq_of_monic_of_associated (monic.map φ) (linearMonic.pow i) assoc
  have degree : Q.natDegree = i := by
    rw [← monic.natDegree_map φ, reduced, natDegree_pow]
    simp [linear]
  have exponent : 2 ≤ i := degree ▸ large
  have atRoot : linear.eval (φ (-2)) = 0 := by simp [linear]
  constructor
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    change φ (Q.eval (-2)) = 0
    rw [← eval_map_apply, reduced, eval_pow, atRoot, zero_pow (by omega)]
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    change φ (Q.derivative.eval (-2)) = 0
    rw [← eval_map_apply, ← derivative_map, reduced, derivative_pow, eval_mul, eval_mul,
      eval_pow, atRoot, zero_pow (by omega : i - 1 ≠ 0), mul_zero, zero_mul]

private theorem irreducible_of_derivative {p : ℕ} (hp : p.Prime) {P : ℤ[X]} (monic : P.Monic)
    (pos : 0 < P.natDegree)
    (sparse : P.map (Int.castRingHom (ZMod p)) =
      (X - C ((-2 : ℤ) : ZMod p)) ^ P.natDegree)
    (derivative : ¬ (p : ℤ) ^ 2 ∣ P.derivative.eval (-2))
    (noRoot : ∀ x : ℤ, P.eval x ≠ 0) : Irreducible P := by
  refine ⟨not_isUnit_of_natDegree_pos _ pos, ?_⟩
  intro A B product
  by_contra! both
  have lead : IsUnit A.leadingCoeff := monic.isUnit_leadingCoeff_of_dvd ⟨B, product⟩
  have square : A.leadingCoeff * A.leadingCoeff = 1 := by
    rcases Int.isUnit_iff.mp lead with h | h <;> rw [h] <;> decide
  let a := C A.leadingCoeff * A
  let b := C A.leadingCoeff * B
  have aMonic : a.Monic := by
    dsimp [a, Monic]
    rw [leadingCoeff_mul, leadingCoeff_C, square]
  have aUnit : ¬ IsUnit a := fun h => both.1 (((Commute.all _ _).isUnit_mul_iff.mp h).2)
  have bUnit : ¬ IsUnit b := fun h => both.2 (((Commute.all _ _).isUnit_mul_iff.mp h).2)
  have normalized : P = a * b := by
    calc
      P = A * B := product
      _ = C (A.leadingCoeff * A.leadingCoeff) * (A * B) := by rw [square, C_1, one_mul]
      _ = _ := by rw [map_mul]; dsimp [a,b]; ring
  have bMonic : b.Monic := aMonic.of_mul_monic_left (normalized ▸ monic)
  have factorLarge (Q : ℤ[X]) (hmon : Q.Monic) (hunit : ¬ IsUnit Q) (hdiv : Q ∣ P) :
      2 ≤ Q.natDegree := by
    have hpos := hmon.natDegree_pos_of_not_isUnit hunit
    by_contra! hsmall
    have hdeg : Q.natDegree = 1 := by omega
    have leading : Q.coeff 1 = 1 := hdeg ▸ hmon.coeff_natDegree
    have form := eq_X_add_C_of_natDegree_le_one (show Q.natDegree ≤ 1 by omega)
    have root : Q.eval (-Q.coeff 0) = 0 := by conv_lhs => rw [form]; simp [leading]
    obtain ⟨U, eq⟩ := hdiv
    exact noRoot _ (by rw [eq, eval_mul, root, zero_mul])
  have adiv : a ∣ P := ⟨b, normalized⟩
  have bdiv : b ∣ P := ⟨a, normalized.trans (mul_comm _ _)⟩
  have ha := factor_evaluations hp sparse aMonic adiv (factorLarge a aMonic aUnit adiv)
  have hb := factor_evaluations hp sparse bMonic bdiv (factorLarge b bMonic bUnit bdiv)
  apply derivative
  rw [normalized, derivative_mul, eval_add, eval_mul (p := a.derivative) (q := b),
    eval_mul (p := a) (q := b.derivative), pow_two]
  exact dvd_add (mul_dvd_mul ha.2 hb.1) (mul_dvd_mul ha.1 hb.2)

theorem irreducible_of_no_integer_root {p : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (noRoot : ∀ x : ℤ, ((fun n : ℕ => (∑ k ∈ Finset.range (n + 1), Polynomial.C ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ℤ) * Polynomial.X ^ (n - k) : ℤ[X])) p).eval x ≠ 0) :
    Irreducible (OMA.S_oeis_a002893.g p) := by
  have monic := reversed_monic p
  have sparse : ((fun n : ℕ => (∑ k ∈ Finset.range (n + 1), Polynomial.C ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ℤ) * Polynomial.X ^ (n - k) : ℤ[X])) p).map (Int.castRingHom (ZMod p)) =
      (X - C ((-2 : ℤ) : ZMod p)) ^ ((fun n : ℕ => (∑ k ∈ Finset.range (n + 1), Polynomial.C ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ℤ) * Polynomial.X ^ (n - k) : ℤ[X])) p).natDegree := by
    rw [reversed_degree]
    exact sparse_prime hp
  have h := irreducible_of_derivative hp monic (by rw [reversed_degree]; exact hp.pos)
    sparse (derivative_not_divisible hp odd) noRoot
  have rational := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic.isPrimitive).mp h
  unfold OMA.S_oeis_a002893.g
  apply irreducible_of_reciprocal p ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) p) (by simp)
  · simpa using (Nat.choose_pos (by omega : p ≤ 2 * p)).ne'
  · simpa [Polynomial.map_sum] using rational

end SunPrimeDegree

namespace SunPrimeDegree

open Polynomial Finset

private theorem central_mod {q k : ℕ} (prime : q.Prime) :
    (((2 * k).choose k : ℕ) : ZMod q) =
      (((2 * (k % q)).choose (k % q) : ℕ) : ZMod q) *
      (((2 * (k / q)).choose (k / q) : ℕ) : ZMod q) := by
  have : Fact q.Prime := ⟨prime⟩
  have twice : 2 * k = 2 * (k % q) + q * (2 * (k / q)) := calc
    2 * k = 2 * (k % q + q * (k / q)) := congrArg (2 * ·) (Nat.mod_add_div k q).symm
    _ = _ := by ring
  have rem : (2 * k) % q = (2 * (k % q)) % q := by
    rw [twice, Nat.add_mul_mod_self_left]
  have quot : (2 * k) / q = (2 * (k % q)) / q + 2 * (k / q) := by
    rw [twice, Nat.add_mul_div_left _ _ prime.pos]
  have lucas := (ZMod.natCast_eq_natCast_iff ..).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := q) (n := 2 * k) (k := k))
  rw [rem, quot, Nat.cast_mul] at lucas
  by_cases small : 2 * (k % q) < q
  · rwa [Nat.mod_eq_of_lt small, Nat.div_eq_of_lt small, zero_add] at lucas
  · have low := Nat.mod_lt k prime.pos
    have shrinks : (2 * (k % q)) % q < k % q := by
      rw [Nat.mod_eq_sub_mod (by omega : q ≤ 2 * (k % q)),
        Nat.mod_eq_of_lt (by omega : 2 * (k % q) - q < q)]
      omega
    have reduced : ((2 * (k % q)) % q).choose (k % q) = 0 := Nat.choose_eq_zero_of_lt shrinks
    have other := (ZMod.natCast_eq_natCast_iff ..).mpr
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := q) (n := 2 * (k % q)) (k := k % q))
    rw [Nat.mod_eq_of_lt low, reduced, zero_mul, Nat.cast_zero] at other
    rw [lucas, reduced, Nat.cast_zero, other, zero_mul, zero_mul]

private theorem coefficient_mod {q : ℕ} (prime : q.Prime) (n k : ℕ) :
    ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ZMod q) =
      ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) (n % q) (k % q) : ZMod q) * ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) (n / q) (k / q) : ZMod q) := by
  have : Fact q.Prime := ⟨prime⟩
  have lucas := (ZMod.natCast_eq_natCast_iff ..).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := q) (n := n) (k := k))
  push_cast at lucas
  simp only [Nat.cast_mul, Nat.cast_pow, lucas, central_mod (k := k) prime]
  ring

theorem forwardValue_digits {q : ℕ} (prime : q.Prime) (n : ℕ) (x : ZMod q) :
    (fun (q n : ℕ) (x : ZMod q) => ∑ k ∈ Finset.range (n + 1), ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ZMod q) * x ^ k) q n x = (fun (q n : ℕ) (x : ZMod q) => ∑ k ∈ Finset.range (n + 1), ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ZMod q) * x ^ k) q (n % q) x * (fun (q n : ℕ) (x : ZMod q) => ∑ k ∈ Finset.range (n + 1), ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ZMod q) * x ^ k) q (n / q) (x ^ q) := by
  let selected := (range (n + 1)).filter (fun k => k % q ≤ n % q)
  rw [sum_mul_sum, ← sum_product']
  calc
    _ = ∑ k ∈ selected, ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ZMod q) * x ^ k := by
      symm
      apply sum_subset (filter_subset _ _)
      intro k hk excluded
      have lt : n % q < k % q := by
        by_contra! h
        exact excluded (mem_filter.mpr ⟨hk, h⟩)
      rw [coefficient_mod prime]
      simp [Nat.choose_eq_zero_of_lt lt]
    _ = _ := by
      apply sum_nbij' (fun k => (k % q, k / q)) (fun d => d.1 + q * d.2)
      · intro k hk
        have hm := mem_filter.mp hk
        exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hm.2),
          mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp hm.1))))⟩
      · intro d hd
        obtain ⟨low, high⟩ := mem_product.mp hd
        have lower : d.1 ≤ n % q := Nat.le_of_lt_succ (mem_range.mp low)
        have upper : d.2 ≤ n / q := Nat.le_of_lt_succ (mem_range.mp high)
        have inside : d.1 + q * d.2 ≤ n := by
          calc
            _ ≤ n % q + q * (n / q) := Nat.add_le_add lower (Nat.mul_le_mul_left q upper)
            _ = n := Nat.mod_add_div n q
        have small := lower.trans_lt (Nat.mod_lt _ prime.pos)
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le inside), by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
          exact lower⟩
      · intro k _
        exact Nat.mod_add_div k q
      · intro d hd
        have small := (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hd).1)).trans_lt
          (Nat.mod_lt n prime.pos)
        apply Prod.ext
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
        · rw [Nat.add_mul_div_left _ _ prime.pos, Nat.div_eq_of_lt small, zero_add]
      · intro k _
        dsimp only
        rw [coefficient_mod prime, mul_mul_mul_comm, ← pow_mul, ← pow_add, Nat.mod_add_div]

private theorem reversed_eval_field {q n : ℕ} (x : ZMod q) :
    (((fun n : ℕ => (∑ k ∈ Finset.range (n + 1), Polynomial.C ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ℤ) * Polynomial.X ^ (n - k) : ℤ[X])) n).map (Int.castRingHom (ZMod q))).eval x =
      ∑ k ∈ range (n + 1), ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ZMod q) * x ^ (n - k) := by
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C,
    map_X, Int.coe_castRingHom, Int.cast_natCast, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

theorem no_integer_root_from_digits {q n : ℕ} (prime : q.Prime)
    (low : ∀ x : ZMod q, (fun (q n : ℕ) (x : ZMod q) => ∑ k ∈ Finset.range (n + 1), ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ZMod q) * x ^ k) q (n % q) x ≠ 0)
    (high : ∀ x : ZMod q, (fun (q n : ℕ) (x : ZMod q) => ∑ k ∈ Finset.range (n + 1), ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ZMod q) * x ^ k) q (n / q) x ≠ 0)
    (lowLead : ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) (n % q) (n % q) : ZMod q) ≠ 0)
    (highLead : ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) (n / q) (n / q) : ZMod q) ≠ 0) :
    ∀ z : ℤ, ((fun n : ℕ => (∑ k ∈ Finset.range (n + 1), Polynomial.C ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ℤ) * Polynomial.X ^ (n - k) : ℤ[X])) n).eval z ≠ 0 := by
  have : Fact q.Prime := ⟨prime⟩
  intro z root
  let x := (z : ZMod q)
  have zero : (((fun n : ℕ => (∑ k ∈ Finset.range (n + 1), Polynomial.C ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ℤ) * Polynomial.X ^ (n - k) : ℤ[X])) n).map (Int.castRingHom (ZMod q))).eval x = 0 := by
    change (((fun n : ℕ => (∑ k ∈ Finset.range (n + 1), Polynomial.C ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ℤ) * Polynomial.X ^ (n - k) : ℤ[X])) n).map (Int.castRingHom (ZMod q))).eval
      (Int.castRingHom (ZMod q) z) = 0
    rw [eval_map_apply, root, map_zero]
  rcases eq_or_ne x 0 with atZero | nonzero
  · rw [atZero, reversed_eval_field, sum_eq_single n] at zero
    · rw [Nat.sub_self, pow_zero, mul_one, coefficient_mod prime] at zero
      exact (mul_ne_zero lowLead highLead) zero
    · intro k hk hne
      have lt : k < n := by
        have le := Nat.le_of_lt_succ (mem_range.mp hk)
        omega
      rw [zero_pow (by omega : n - k ≠ 0), mul_zero]
    · simp
  · have reverse : (((fun n : ℕ => (∑ k ∈ Finset.range (n + 1), Polynomial.C ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ℤ) * Polynomial.X ^ (n - k) : ℤ[X])) n).map (Int.castRingHom (ZMod q))).eval x =
        x ^ n * (fun (q n : ℕ) (x : ZMod q) => ∑ k ∈ Finset.range (n + 1), ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ZMod q) * x ^ k) q n x⁻¹ := by
      rw [reversed_eval_field, mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [pow_sub₀ x nonzero (Nat.le_of_lt_succ (mem_range.mp hk)), inv_pow]
      ring
    rw [reverse, forwardValue_digits prime] at zero
    exact (mul_ne_zero (pow_ne_zero _ nonzero) (mul_ne_zero (low _) (high _))) zero

end SunPrimeDegree

namespace SunPrimeDegree

set_option maxRecDepth 12000 in
private theorem low_no_root_1093 :
    ∀ x : ZMod 83, (fun (q n : ℕ) (x : ZMod q) => ∑ k ∈ Finset.range (n + 1), ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ZMod q) * x ^ k) 83 ((1093:ℕ) % 83) x ≠ 0 := by
  change ∀ x : ZMod 83, (fun (q n : ℕ) (x : ZMod q) => ∑ k ∈ Finset.range (n + 1), ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ZMod q) * x ^ k) 83 14 x ≠ 0
  simp only [Nat.choose_eq_fast_choose]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem high_no_root_1093 :
    ∀ x : ZMod 83, (fun (q n : ℕ) (x : ZMod q) => ∑ k ∈ Finset.range (n + 1), ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ZMod q) * x ^ k) 83 ((1093:ℕ) / 83) x ≠ 0 := by
  change ∀ x : ZMod 83, (fun (q n : ℕ) (x : ZMod q) => ∑ k ∈ Finset.range (n + 1), ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ZMod q) * x ^ k) 83 13 x ≠ 0
  simp only [Nat.choose_eq_fast_choose]
  decide +kernel

set_option maxRecDepth 12000 in
theorem irreducible_1093 : Irreducible (OMA.S_oeis_a002893.g 1093) := by
  apply irreducible_of_no_integer_root (p := 1093) (by norm_num) (by decide)
  apply no_integer_root_from_digits (q := 83) (n := 1093) (by norm_num)
    low_no_root_1093 high_no_root_1093
  · change ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) 14 14 : ZMod 83) ≠ 0
    simp only [Nat.choose_eq_fast_choose]
    decide +kernel
  · change ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) 13 13 : ZMod 83) ≠ 0
    simp only [Nat.choose_eq_fast_choose]
    decide +kernel

end SunPrimeDegree

namespace SunPrimeDegree

set_option maxRecDepth 12000 in
private theorem low_no_root_3511 :
    ∀ x : ZMod 103, (fun (q n : ℕ) (x : ZMod q) => ∑ k ∈ Finset.range (n + 1), ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ZMod q) * x ^ k) 103 ((3511:ℕ) % 103) x ≠ 0 := by
  change ∀ x : ZMod 103, (fun (q n : ℕ) (x : ZMod q) => ∑ k ∈ Finset.range (n + 1), ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ZMod q) * x ^ k) 103 9 x ≠ 0
  simp only [Nat.choose_eq_fast_choose]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem high_no_root_3511 :
    ∀ x : ZMod 103, (fun (q n : ℕ) (x : ZMod q) => ∑ k ∈ Finset.range (n + 1), ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ZMod q) * x ^ k) 103 ((3511:ℕ) / 103) x ≠ 0 := by
  change ∀ x : ZMod 103, (fun (q n : ℕ) (x : ZMod q) => ∑ k ∈ Finset.range (n + 1), ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) n k : ZMod q) * x ^ k) 103 34 x ≠ 0
  simp only [Nat.choose_eq_fast_choose]
  decide +kernel

set_option maxRecDepth 12000 in
theorem irreducible_3511 : Irreducible (OMA.S_oeis_a002893.g 3511) := by
  apply irreducible_of_no_integer_root (p := 3511) (by norm_num) (by decide)
  apply no_integer_root_from_digits (q := 103) (n := 3511) (by norm_num)
    low_no_root_3511 high_no_root_3511
  · change ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) 9 9 : ZMod 103) ≠ 0
    simp only [Nat.choose_eq_fast_choose]
    decide +kernel
  · change ((fun n k : ℕ => n.choose k ^ 2 * (2 * k).choose k) 34 34 : ZMod 103) ≠ 0
    simp only [Nat.choose_eq_fast_choose]
    decide +kernel

end SunPrimeDegree

namespace OMA.R_oeis_a002893_R1_H1_R1

open Polynomial

/-- For the other odd Wieferich primes, exclude an integer root of the reciprocal. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    p ≠ 1093 → p ≠ 3511 → ∀ z : ℤ,
      (∑ k ∈ Finset.range (p + 1),
        C (((p.choose k ^ 2 * (2 * k).choose k : ℕ) : ℤ)) * X ^ (p - k) : ℤ[X]).eval z ≠ 0

/-- The powers of odd Wieferich primes with exponent at least two. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ∀ r : ℕ, 1 ≤ r → Irreducible (OMA.S_oeis_a002893.g (p ^ (r + 1)))

theorem main : H1 → H2 → OMA.R_oeis_a002893_R1.H1 := by
  intro primeDegree higher p hp odd wieferich r
  cases r with
  | zero =>
    simp only [Nat.zero_add, pow_one]
    by_cases first : p = 1093
    · subst p
      exact SunPrimeDegree.irreducible_1093
    by_cases second : p = 3511
    · subst p
      exact SunPrimeDegree.irreducible_3511
    exact SunPrimeDegree.irreducible_of_no_integer_root hp odd
      (primeDegree p hp odd wieferich first second)
  | succ r => exact higher p hp odd wieferich (r + 1) (Nat.succ_pos _)

end OMA.R_oeis_a002893_R1_H1_R1
