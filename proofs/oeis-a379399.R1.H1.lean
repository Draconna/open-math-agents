import OMAReductions.R_oeis_a379399_R1

/-!
Each part of a cube partition of 455 is one of the seven positive cubes
up to 455. A bounded enumeration of its multiplicities gives exactly
four multisets with sum 455 and cardinality at most nine.
-/

private def enumerateSplits : List ℕ → ℕ → ℕ → List (Multiset ℕ)
  | [], n, _ => if n = 0 then [0] else []
  | c :: cs, n, k => (List.range (k + 1)).flatMap fun j =>
      if j * c ≤ n then
        (enumerateSplits cs (n - j * c) (k - j)).map fun m => Multiset.replicate j c + m
      else []

private theorem enumeration_correct {cs : List ℕ} {n k : ℕ} {m : Multiset ℕ} :
    m ∈ enumerateSplits cs n k ↔
      m.sum = n ∧ m.card ≤ k ∧ ∀ x ∈ m, x ∈ cs := by
  induction cs generalizing n k m with
  | nil =>
      constructor
      · intro hm
        by_cases hn : n = 0
        · subst n
          simp [enumerateSplits] at hm
          subst m
          simp
        · simp [enumerateSplits, hn] at hm
      · rintro ⟨hsum, _, hs⟩
        have he : m = 0 := Multiset.eq_zero_iff_forall_notMem.mpr (by simpa using hs)
        subst m
        simp only [Multiset.sum_zero] at hsum
        subst n
        simp [enumerateSplits]
  | cons c cs ih =>
      constructor
      · intro hh
        rw [enumerateSplits, List.mem_flatMap] at hh
        obtain ⟨j, hj, hval⟩ := hh
        have hjk : j ≤ k := by simpa [List.mem_range, Nat.lt_succ_iff] using hj
        by_cases hjn : j * c ≤ n
        · simp only [if_pos hjn, List.mem_map] at hval
          obtain ⟨rest, hrest, rfl⟩ := hval
          obtain ⟨hm, hc, hs⟩ := ih.mp hrest
          refine ⟨?_, ?_, ?_⟩
          · simp only [Multiset.sum_add, Multiset.sum_replicate, Nat.nsmul_eq_mul, hm]
            omega
          · simp only [Multiset.card_add, Multiset.card_replicate]
            omega
          · intro x hx
            rcases Multiset.mem_add.mp hx with hfirst | htail
            · exact List.mem_cons.mpr (Or.inl (Multiset.eq_of_mem_replicate hfirst))
            · exact List.mem_cons.mpr (Or.inr (hs x htail))
        · simp [hjn] at hval
      · rintro ⟨hSum, hCard, hSupport⟩
        let j := m.count c
        let rest := m.filter (· ≠ c)
        have hSplit : Multiset.replicate j c + rest = m := by
          simpa only [j, rest, Multiset.filter_eq'] using Multiset.filter_add_not (· = c) m
        have he : j * c + rest.sum = n := by
          have eq := congrArg Multiset.sum hSplit
          simpa only [Multiset.sum_add, Multiset.sum_replicate, Nat.nsmul_eq_mul, hSum] using eq
        have hSlots : j + rest.card ≤ k := by
          have eq := congrArg Multiset.card hSplit
          simp only [Multiset.card_add, Multiset.card_replicate] at eq
          omega
        have inRest : ∀ x ∈ rest, x ∈ cs := by
          intro x hx
          have ⟨hm, hn⟩ := Multiset.mem_filter.mp hx
          exact (List.mem_cons.mp (hSupport x hm)).resolve_left hn
        have small : j * c ≤ n := by omega
        rw [enumerateSplits, List.mem_flatMap]
        refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
        rw [if_pos small, List.mem_map]
        exact ⟨rest, ih.mpr ⟨by omega, by omega, inRest⟩, hSplit⟩

private def cubes455 : List ℕ := [1, 8, 27, 64, 125, 216, 343]

private theorem part_in_cubes455 (p : Nat.Partition 455) {x : ℕ} (hx : x ∈ p.parts)
    (hc : ∃ l : ℕ, x = l ^ 3) : x ∈ cubes455 := by
  obtain ⟨l, rfl⟩ := hc
  have hpos : 0 < l := by
    have := p.parts_pos hx
    by_contra! h
    have hl : l = 0 := by omega
    simp [hl] at this
  have hsmall : l ≤ 7 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left (by omega : 8 ≤ l) 3
    have hbound := p.le_of_mem_parts hx
    norm_num at hpow
    omega
  interval_cases l <;> decide

private theorem cubes455_are_positive_cubes {x : ℕ} (hx : x ∈ cubes455) :
    0 < x ∧ ∃ l : ℕ, x = l ^ 3 := by
  simp only [cubes455, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, 1, by decide⟩
  · exact ⟨by decide, 2, by decide⟩
  · exact ⟨by decide, 3, by decide⟩
  · exact ⟨by decide, 4, by decide⟩
  · exact ⟨by decide, 5, by decide⟩
  · exact ⟨by decide, 6, by decide⟩
  · exact ⟨by decide, 7, by decide⟩

set_option maxRecDepth 9000 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_oeis_a379399_R1.H1 := by
  let admissible : Set (Nat.Partition 455) :=
    {p | p.parts.card ≤ 9 ∧ ∀ x ∈ p.parts, ∃ l : ℕ, x = l ^ 3}
  change admissible.ncard = 4
  have image_eq : Nat.Partition.parts '' admissible =
      ((enumerateSplits cubes455 455 9).toFinset : Set (Multiset ℕ)) := by
    ext m
    simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨p, ⟨hcard, hcube⟩, rfl⟩
      exact enumeration_correct.mpr ⟨p.parts_sum, hcard, fun x hx => part_in_cubes455 p hx (hcube x hx)⟩
    · intro hm
      obtain ⟨hSum, hCard, hSupport⟩ := enumeration_correct.mp hm
      let p : Nat.Partition 455 := ⟨m, fun hx => (cubes455_are_positive_cubes (hSupport _ hx)).1, hSum⟩
      exact ⟨p, ⟨hCard, fun x hx => (cubes455_are_positive_cubes (hSupport x hx)).2⟩, rfl⟩
  rw [← Set.ncard_image_of_injective admissible (@Nat.Partition.ext 455), image_eq, Set.ncard_coe_finset]
  decide +kernel
