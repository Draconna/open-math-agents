import OMAReductions.R_oeis_a185104_R1

/-!
Swapping any digit into the units place preserves at least two significant
digits. Thus every digit of a term is 1, 3, 7, or 9. A 23-digit word with
this property and value at most the 23-digit repunit is that repunit.
The remaining finite searches are grouped by length.
-/

namespace OMA.R_oeis_a185104_R1_H3_R1

open OMA.S_oeis_a185104

private def AllowedWord (l : List ℕ) : Prop :=
  ∀ d ∈ l, d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9

private def PrimeSwaps (l : List ℕ) : Prop :=
  ∀ i j : Fin l.length,
    (Nat.ofDigits 10 (List.ofFn fun k => l.get (Equiv.swap i j k))).Prime

private theorem prime_units {m : ℕ} (hm : m.Prime) (large : 10 ≤ m) :
    m % 10 = 1 ∨ m % 10 = 3 ∨ m % 10 = 7 ∨ m % 10 = 9 := by
  have two : m % 2 ≠ 0 := by
    intro h
    rcases hm.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  have five : m % 5 ≠ 0 := by
    intro h
    rcases hm.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  omega

private theorem ofDigits_pos_at {l : List ℕ} {i : ℕ} (inside : i < l.length)
    (nonzero : 0 < l[i]) : 10 ^ i ≤ Nat.ofDigits 10 l := by
  induction l generalizing i with
  | nil => simp at inside
  | cons d ds ih =>
    cases i with
    | zero =>
      rw [pow_zero, Nat.ofDigits_cons]
      simpa using (show 1 ≤ d + 10 * Nat.ofDigits 10 ds by
        have hd : 0 < d := by simpa using nonzero
        omega)
    | succ i =>
      have before : i < ds.length := by simpa using inside
      have h := ih before (by simpa using nonzero)
      rw [Nat.ofDigits_cons, pow_succ']
      omega

private theorem ofFn_units {l : List ℕ} {a : Fin l.length → ℕ}
    (nonempty : 0 < l.length) (small : a ⟨0, nonempty⟩ < 10) :
    Nat.ofDigits 10 (List.ofFn a) % 10 = a ⟨0, nonempty⟩ := by
  have h : 0 < (List.ofFn a).length := by simpa using nonempty
  rw [Nat.ofDigits_mod_eq_head!, List.head!_eq_getElem!, getElem!_pos (c := List.ofFn a) (i := 0) h,
    List.getElem_ofFn]
  exact Nat.mod_eq_of_lt small

theorem allowed_of_term {n : ℕ} (large : 3911 < n) (term : IsTerm n) :
    AllowedWord (Nat.digits 10 n) := by
  let s := Nat.digits 10 n
  have len : 2 ≤ s.length := term.2.1
  have low : 10 ≤ n := by omega
  let zeroIdx : Fin s.length := ⟨0, by omega⟩
  let lastIdx : Fin s.length := ⟨s.length - 1, by omega⟩
  have different : lastIdx ≠ zeroIdx := by
    intro eq
    have := congrArg Fin.val eq
    change s.length - 1 = 0 at this
    omega
  have digitSmall (i : Fin s.length) : s.get i < 10 :=
    Nat.digits_lt_base (by decide) (List.get_mem _ _)
  have unit : s.get zeroIdx = n % 10 := by
    calc
      s.get zeroIdx = (Nat.ofDigits 10 s) % 10 := by
        rw [Nat.ofDigits_mod_eq_head!, List.head!_eq_getElem!, getElem!_pos (c := s) (i := 0)
          (by omega : 0 < s.length)]
        change s.get zeroIdx = s.get zeroIdx % 10
        exact (Nat.mod_eq_of_lt (digitSmall zeroIdx)).symm
      _ = n % 10 := by rw [Nat.ofDigits_digits]
  have firstPos : 0 < s.get zeroIdx := by
    rw [unit]
    rcases prime_units term.1 low with h | h | h | h <;> omega
  have lastPos : 0 < s.get lastIdx := by
    apply Nat.pos_of_ne_zero
    have h := Nat.getLast_digit_ne_zero 10 (show n ≠ 0 by omega)
    rw [List.getLast_eq_getElem] at h
    exact h
  intro d hd
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hd
  let moved (k : Fin s.length) := s.get (Equiv.swap i zeroIdx k)
  have lastDigit : 0 < moved lastIdx := by
    by_cases eq : lastIdx = i
    · unfold moved
      rw [eq, Equiv.swap_apply_left]
      exact firstPos
    · unfold moved
      rw [Equiv.swap_apply_of_ne_of_ne eq different]
      exact lastPos
  have inside : lastIdx.val < (List.ofFn moved).length := by simpa only [List.length_ofFn] using lastIdx.isLt
  have valueLarge : 10 ≤ Nat.ofDigits 10 (List.ofFn moved) := by
    have pos : 0 < (List.ofFn moved)[lastIdx.val]'inside := by
      rw [List.getElem_ofFn]
      exact lastDigit
    have highIndex : 1 ≤ lastIdx.val := by change 1 ≤ s.length - 1; omega
    have highValue : 10 ≤ 10 ^ lastIdx.val := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) highIndex
    exact highValue.trans (ofDigits_pos_at inside pos)
  have primeMoved : (Nat.ofDigits 10 (List.ofFn moved)).Prime := term.2.2 i zeroIdx
  have movedZero : moved ⟨0, by omega⟩ = s.get i := by
    change s.get (Equiv.swap i zeroIdx zeroIdx) = s.get i
    rw [Equiv.swap_apply_right]
  have small : moved ⟨0, by omega⟩ < 10 := movedZero ▸ digitSmall i
  change s.get i = d at hi
  have m := prime_units primeMoved valueLarge
  rw [ofFn_units (by omega : 0 < s.length) small, movedZero, hi] at m
  exact m

private theorem min_ofDigits (l : List ℕ) (digits : AllowedWord l) :
    Nat.ofDigits 10 (List.replicate l.length 1) ≤ Nat.ofDigits 10 l := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    have hd : 1 ≤ d := by
      rcases digits d (by simp) with h | h | h | h <;> omega
    have ht := ih (fun x hx => digits x (by simp [hx]))
    simp only [List.length_cons, List.replicate_succ, Nat.ofDigits_cons]
    omega

/-- Words of length four through nine. -/
def H1 : Prop := ∀ l : List ℕ, 4 ≤ l.length → l.length ≤ 9 → AllowedWord l →
  3911 < Nat.ofDigits 10 l → PrimeSwaps l → ∃ k, Nat.ofDigits 10 l = repunit k

/-- Words of length ten through fourteen. -/
def H2 : Prop := ∀ l : List ℕ, 10 ≤ l.length → l.length ≤ 14 → AllowedWord l →
  3911 < Nat.ofDigits 10 l → PrimeSwaps l → ∃ k, Nat.ofDigits 10 l = repunit k

/-- Words of length fifteen through eighteen. -/
def H3 : Prop := ∀ l : List ℕ, 15 ≤ l.length → l.length ≤ 18 → AllowedWord l →
  3911 < Nat.ofDigits 10 l → PrimeSwaps l → ∃ k, Nat.ofDigits 10 l = repunit k

/-- Words of length nineteen through twenty-two. -/
def H4 : Prop := ∀ l : List ℕ, 19 ≤ l.length → l.length ≤ 22 → AllowedWord l →
  3911 < Nat.ofDigits 10 l → PrimeSwaps l → ∃ k, Nat.ofDigits 10 l = repunit k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a185104_R1.H3 := by
  intro a b c d n lower upper term
  let l := Nat.digits 10 n
  have four : 4 ≤ l.length := Nat.succ_le_of_lt
    ((Nat.lt_digits_length_iff (b := 10) (k := 3) (by decide) n).2 (by omega))
  have top : l.length ≤ 23 := (Nat.digits_length_le_iff (by decide) n).2
    (upper.trans_lt (by decide : repunit 23 < 10 ^ 23))
  have allowed := allowed_of_term lower term
  have value : Nat.ofDigits 10 l = n := Nat.ofDigits_digits 10 n
  have gt : 3911 < Nat.ofDigits 10 l := by simpa only [value] using lower
  have prime : PrimeSwaps l := term.2.2
  by_cases atTop : l.length = 23
  · refine ⟨23, upper.antisymm ?_⟩
    have minValue := min_ofDigits l allowed
    rwa [atTop, show Nat.ofDigits 10 (List.replicate 23 1) = repunit 23 by decide, value] at minValue
  rw [← value]
  by_cases small : l.length ≤ 9
  · exact a l four small allowed gt prime
  by_cases middle : l.length ≤ 14
  · exact b l (by omega) middle allowed gt prime
  by_cases large : l.length ≤ 18
  · exact c l (by omega) large allowed gt prime
  exact d l (by omega) (by omega) allowed gt prime

end OMA.R_oeis_a185104_R1_H3_R1

