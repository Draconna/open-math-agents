import OMAStatements.S_oeis_a383249

open OMA.S_oeis_a383249

private theorem last_digit (n : ℕ) : lastDigit n = n % 10 := by
  rcases Nat.eq_zero_or_pos n with rfl | positive
  · rfl
  · rw [lastDigit, Nat.digits_def' (by decide) positive, List.headD_cons]

/-- A sufficiently long decimal string of twos connects any two admissible values. -/
private theorem connector (B : ℕ) : ∃ b, B < b ∧ admissible b ∧
    (∀ n, admissible n → follows n b) ∧ ∀ n, follows b n := by
  let b := Nat.ofDigits 10 (List.replicate (B+1) 2)
  have grows (k : ℕ) : k ≤ Nat.ofDigits 10 (List.replicate k 2) := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, Nat.ofDigits_cons]; omega
  have digits : Nat.digits 10 b = List.replicate (B+1) 2 :=
    Nat.digits_ofDigits 10 (by decide) _ (by simp) (by simp)
  have first : firstDigit b = 2 := by
    rw [firstDigit, digits, List.reverse_replicate, List.replicate_succ]; rfl
  have last : lastDigit b = 2 := by rw [lastDigit, digits, List.replicate_succ]; rfl
  refine ⟨b, grows (B+1), ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← last_digit, last]; decide
  · rw [digits, List.reverse_replicate]
    exact List.isChain_replicate_of_rel _ (by simp [digitStep])
  · intro n allowed
    have noOne := allowed.1
    simp only [follows, first, digitStep, last_digit]
    omega
  · simp [follows, last, digitStep]

theorem OMA.solution : type_of% @OMA.S_oeis_a383249.main := by
  have used (n : ℕ) : (state n).1 = (Finset.range (n+1)).image a := by
    induction n with
    | zero => simp [state, a]
    | succ n previous =>
      change insert (a (n+1)) (state n).1 = _
      rw [Finset.range_add_one, Finset.image_insert, previous]
  have choose (n : ℕ) (previous : admissible (a n)) :
      0 < a (n+1) ∧ admissible (a (n+1)) ∧ a (n+1) ∉ (state n).1 ∧
        follows (a n) (a (n+1)) := by
    obtain ⟨b, large, good, incoming, _⟩ := connector ((state n).1.sup id)
    exact Nat.sInf_mem (s := {v | 0 < v ∧ admissible v ∧ v ∉ (state n).1 ∧ follows (a n) v})
      ⟨b, by omega, good, fun mem => (not_le_of_gt large) (Finset.le_sup (f := id) mem),
        incoming _ previous⟩
  have available (n : ℕ) : admissible (a n) := by
    induction n with
    | zero => simp [a, state, admissible]
    | succ n previous => exact (choose n previous).2.1
  have step (n : ℕ) := choose n (available n)
  have distinct {i j : ℕ} (earlier : i < j) (eq : a i = a j) : False := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact (step k).2.2.1 (by
      rw [used]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr earlier, eq⟩)
  have injective : Function.Injective a := by
    intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact (distinct h eq).elim
    · exact h
    · exact (distinct h eq.symm).elim
  have next_le {n m : ℕ} (positive : 0 < m) (good : admissible m)
      (omitted : ¬ ∃ i, a i = m) (allowed : follows (a n) m) : a (n+1) ≤ m :=
    Nat.sInf_le (s := {v | 0 < v ∧ admissible v ∧ v ∉ (state n).1 ∧ follows (a n) v})
      ⟨positive, good, fun has => by
        rw [used] at has
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp has
        exact omitted ⟨i, hi⟩, allowed⟩
  have injectiveNext : Function.Injective (fun n => a (n+1)) := injective.comp Nat.succ_injective
  have hit {b : ℕ} (positive : 0 < b) (good : admissible b)
      (incoming : ∀ n, admissible n → follows n b) : ∃ i, a i = b := by
    by_contra omitted
    exact (Set.infinite_range_of_injective injectiveNext) ((Set.finite_Iic b).subset
      (Set.range_subset_iff.mpr fun n => next_le positive good omitted (incoming _ (available n))))
  have mem_range (m : ℕ) : (∃ n, a n = m) ↔ admissible m := by
    refine ⟨fun ⟨n, eq⟩ => eq ▸ available n, fun good => ?_⟩
    by_contra omitted
    have positive : 0 < m := Nat.pos_of_ne_zero (fun eq => omitted ⟨0, eq.symm⟩)
    have finite : {n | a (n+1) ≤ m}.Finite := (Set.finite_Iic m).preimage injectiveNext.injOn
    obtain ⟨B, bounded⟩ := (finite.image a).bddAbove
    obtain ⟨b, large, admissibleB, incoming, outgoing⟩ := connector B
    obtain ⟨i, eq⟩ := hit (by omega) admissibleB incoming
    have small : a (i+1) ≤ m := next_le positive good omitted (by rw [eq]; exact outgoing m)
    exact (not_le_of_gt large) (bounded ⟨i, small, eq⟩)
  intro m
  rw [mem_range]
  rcases Nat.eq_zero_or_pos m with rfl | positive
  · simp [admissible, inEntry]
  simp only [admissible, inEntry, positive, true_and,
    List.isChain_iff_forall_rel_of_append_cons_cons, digitStep]
  constructor
  · intro fails
    by_contra lacks
    push Not at lacks
    exact fails ⟨lacks.1, fun d e s t eq odd => lacks.2 d e ⟨s,t,by simp [eq]⟩ odd⟩
  · rintro (one | ⟨d,e,⟨s,t,eq⟩,odd,ordered⟩) ⟨notOne,chain⟩
    · exact notOne one
    · exact (not_lt_of_ge ordered) (chain (a := d) (b := e) (l₁ := s) (l₂ := t)
        (by rw [← eq]; simp) odd)
