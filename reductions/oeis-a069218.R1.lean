import OMAStatements.S_oeis_a069218

/-!
# A069218: Reduce divergence to ruling out returns

A small term forces its adjacent state into a finite box. An injective orbit
visits each such box only finitely often. A return propagates forward and
can therefore be checked on the tail. We separate short returns, which admit
a coefficient bound and a finite backward certificate, from longer returns.

Source: https://oeis.org/A069218
-/
open OMA.S_oeis_a069218

namespace OMA.R_oeis_a069218_R1

private abbrev State := ℕ × ℕ

private def good (p : State) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧ p.1 < 3 * p.2 ∧ p.1.Coprime p.2

private instance (p : State) : Decidable (good p) := by
  unfold good Nat.Coprime
  infer_instance

private def advance (p : State) : State := (p.2, step (p.2 + p.1))

private theorem step_cases (s : ℕ) :
    s = step s ∨ s = 2 * step s ∨ s = 3 * step s := by
  unfold step
  by_cases h₃ : 3 ∣ s
  · simp only [if_pos h₃]
    exact Or.inr (Or.inr (Nat.mul_div_cancel' h₃).symm)
  by_cases h₂ : 2 ∣ s
  · simp only [if_neg h₃, if_pos h₂]
    exact Or.inr (Or.inl (Nat.mul_div_cancel' h₂).symm)
  · simp [h₃, h₂]

private theorem advance_good {p : State} (hp : good p) : good (advance p) := by
  rcases p with ⟨x, y⟩
  rcases hp with ⟨hx, hy, _, hcop⟩
  have hcases := step_cases (y + x)
  have hbound : y < 3 * step (y + x) := by
    rcases hcases with h | h | h <;> omega
  have hdiv : step (y + x) ∣ y + x := by
    rcases hcases with h | h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨2, by omega⟩
    · exact ⟨3, by omega⟩
  have hsum : y.Coprime (y + x) := by
    simpa [Nat.Coprime] using hcop.symm
  have hpos : 0 < step (y + x) := by omega
  exact ⟨hy, hpos, hbound, hsum.coprime_dvd_right hdiv⟩

private def orbit : ℕ → State
  | 0 => (1, 8)
  | n + 1 => advance (orbit n)

private theorem orbit_good (n : ℕ) : good (orbit n) := by
  induction n with
  | zero => decide
  | succ n ih => exact advance_good ih

private theorem orbit_eq (n : ℕ) : orbit n = (a (n + 1), a (n + 2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change advance (orbit n) = _
    rw [ih]
    rfl

private def divisor (s : ℕ) : ℕ :=
  if 3 ∣ s then 3 else if 2 ∣ s then 2 else 1

private theorem divisor_le (s : ℕ) : divisor s ≤ 3 := by
  unfold divisor
  split
  · omega
  · split <;> omega

private theorem step_scaled (s : ℕ) : step s * divisor s = s := by
  unfold step divisor
  by_cases h₃ : 3 ∣ s
  · simp only [if_pos h₃]
    exact Nat.div_mul_cancel h₃
  by_cases h₂ : 2 ∣ s
  · simp only [if_neg h₃, if_pos h₂]
    exact Nat.div_mul_cancel h₂
  · simp [h₃, h₂]

private def walk (p : State) : ℕ → State
  | 0 => p
  | n + 1 => advance (walk p n)

private theorem walk_orbit (i k : ℕ) : walk (orbit i) k = orbit (i + k) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg advance ih

private structure Transfer where
  ax : ℕ
  ay : ℕ
  bx : ℕ
  by_ : ℕ
  scale : ℕ

private def transfer (p : State) : ℕ → Transfer
  | 0 => ⟨1, 0, 0, 1, 1⟩
  | n + 1 =>
    let m := transfer p n
    let q := walk p n
    let d := divisor (q.2 + q.1)
    ⟨d * m.bx, d * m.by_, m.ax + m.bx, m.ay + m.by_, d * m.scale⟩

private theorem transfer_spec (p : State) (n : ℕ) :
    let q := walk p n
    let m := transfer p n
    q.1 * m.scale = m.ax * p.1 + m.ay * p.2 ∧
    q.2 * m.scale = m.bx * p.1 + m.by_ * p.2 := by
  induction n with
  | zero => simp [walk, transfer]
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih
    let q := walk p n
    let m := transfer p n
    let d := divisor (q.2 + q.1)
    change q.2 * (d * m.scale) = (d * m.bx) * p.1 + (d * m.by_) * p.2 ∧
      step (q.2 + q.1) * (d * m.scale) = (m.ax + m.bx) * p.1 + (m.ay + m.by_) * p.2
    change q.1 * m.scale = _ at h₁
    change q.2 * m.scale = _ at h₂
    constructor
    · calc
        _ = d * (q.2 * m.scale) := by ring
        _ = _ := by rw [h₂]; ring
    · calc
        _ = (step (q.2 + q.1) * d) * m.scale := by ring
        _ = (q.2 + q.1) * m.scale := by rw [show step (q.2 + q.1) * d = _ from step_scaled _]
        _ = _ := by rw [add_mul, h₁, h₂]; ring

private def upperCoefficients : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => let p := upperCoefficients n; (3 * p.2, p.1 + p.2)

private theorem transfer_bound (p : State) (n : ℕ) :
    (transfer p n).ax ≤ (upperCoefficients n).1 ∧
    (transfer p n).bx ≤ (upperCoefficients n).2 := by
  induction n with
  | zero => simp [transfer, upperCoefficients]
  | succ n ih =>
    change divisor ((walk p n).2 + (walk p n).1) * (transfer p n).bx ≤
      3 * (upperCoefficients n).2 ∧
      (transfer p n).ax + (transfer p n).bx ≤ (upperCoefficients n).1 + (upperCoefficients n).2
    exact ⟨Nat.mul_le_mul (divisor_le _) ih.2, Nat.add_le_add ih.1 ih.2⟩

private theorem transfer_pos (p : State) (n : ℕ) :
    0 < (transfer p n).ax + (transfer p n).bx := by
  induction n with
  | zero => simp [transfer]
  | succ n ih =>
    change 0 < divisor ((walk p n).2 + (walk p n).1) * (transfer p n).bx +
      ((transfer p n).ax + (transfer p n).bx)
    omega

private theorem second_le_of_return {p : State} (hp : good p) {n : ℕ} (hn : 0 < n)
    (hret : walk p n = p) : p.2 ≤ (upperCoefficients n).2 := by
  have hs := (transfer_spec p n).2
  rw [hret] at hs
  let m := transfer p n
  have hm : 0 < m.bx := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact transfer_pos p k
  have hd : p.2 ∣ m.bx * p.1 := by
    have h : p.2 ∣ m.bx * p.1 + m.by_ * p.2 := hs ▸ Nat.dvd_mul_right p.2 m.scale
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_left p.2 m.by_)).mpr h
  have h := hp.2.2.2.symm.dvd_of_dvd_mul_right hd
  exact (Nat.le_of_dvd hm h).trans (transfer_bound p n).2

private theorem shift_equal {i j : ℕ} (he : orbit i = orbit j) (k : ℕ) :
    orbit (i + k) = orbit (j + k) := by
  induction k with
  | zero => exact he
  | succ k ih => exact congrArg advance ih

private theorem tendsto_of_injective (hi : Function.Injective orbit) :
    Filter.Tendsto a Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro B
  let small : Set ℕ := {n | (orbit n).2 < B}
  have hfinite : small.Finite := by
    apply ((Set.finite_Iio (3 * B)).prod (Set.finite_Iio B)).of_injOn ?_ hi.injOn
    intro n hn
    change (orbit n).1 < 3 * B ∧ (orbit n).2 < B
    exact ⟨(orbit_good n).2.2.1.trans (Nat.mul_lt_mul_of_pos_left hn (by decide)), hn⟩
  obtain ⟨K, hK⟩ := hfinite.bddAbove
  filter_upwards [Filter.eventually_ge_atTop (K + 3)] with n hn
  by_contra! hsmall
  have hindex : n - 2 + 2 = n := by omega
  have hmem : n - 2 ∈ small := by
    change (orbit (n - 2)).2 < B
    rwa [orbit_eq, hindex]
  have hbound := hK hmem
  omega

/-- The trajectory at large indices never returns after one through five steps. -/
def H1 : Prop :=
  ∀ i n : ℕ, 15 ≤ i → 0 < n → n ≤ 5 →
    (a (i + n + 1), a (i + n + 2)) ≠ (a (i + 1), a (i + 2))

/-- The trajectory at large indices never returns after more than five steps. -/
def H2 : Prop :=
  ∀ i n : ℕ, 15 ≤ i → 5 < n →
    (a (i + n + 1), a (i + n + 2)) ≠ (a (i + 1), a (i + 2))

theorem second_le_of_short_return {i n : ℕ} (hpos : 0 < n) (hlen : n ≤ 5)
    (he : (a (i + n + 1), a (i + n + 2)) = (a (i + 1), a (i + 2))) : a (i + 2) ≤ 19 := by
  have hret : walk (orbit i) n = orbit i := by
    rw [walk_orbit]
    simpa only [orbit_eq] using he
  have hsmall := second_le_of_return (orbit_good i) hpos hret
  rw [orbit_eq] at hsmall
  refine hsmall.trans ?_
  interval_cases n <;> decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069218.main := by
  intro short long
  apply tendsto_of_injective
  have noForward (i j : ℕ) (hij : i < j) : orbit i ≠ orbit j := by
    intro equal
    let n := j - i
    have he := shift_equal equal 15
    have hj : j + 15 = (i + 15) + n := by dsimp [n]; omega
    rw [hj] at he
    simp only [orbit_eq] at he
    by_cases hn : n ≤ 5
    · exact short (i + 15) n (by omega) (by dsimp [n]; omega) hn he.symm
    · exact long (i + 15) n (by omega) (by omega) he.symm
  intro i j he
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (noForward i j lt he).elim
  · exact eq
  · exact (noForward j i gt he.symm).elim

end OMA.R_oeis_a069218_R1
