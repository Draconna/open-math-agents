import OMAReductions.R_mo_490051_R1

open Finset

theorem OMA.solution : OMA.R_mo_490051_R1.H1 := by
  classical
  intro n F _ _ unionClosed ⟨B, hB, k, hk, disjointFromB⟩
  refine ⟨k, ?_⟩
  let avoiding := F.filter (fun A => k ∉ A)
  let containing := F.filter (fun A => k ∈ A)
  let joinB (A : Finset (Fin n)) := A ∪ B

  have disjoint_of_mem {A : Finset (Fin n)} (hA : A ∈ avoiding) : Disjoint A B :=
    disjointFromB A (mem_filter.mp hA).1 (mem_filter.mp hA).2
  have recover {A : Finset (Fin n)} (hA : A ∈ avoiding) : joinB A \ B = A := by
    ext x
    simp only [joinB, mem_sdiff, mem_union]
    constructor
    · rintro ⟨hx | hx, hb⟩
      · exact hx
      · exact (hb hx).elim
    · intro hx
      exact ⟨Or.inl hx, fun hb => disjoint_left.mp (disjoint_of_mem hA) hx hb⟩
  have inj : Set.InjOn joinB (↑avoiding : Set (Finset (Fin n))) := by
    intro A hA C hC h
    rw [← recover hA, ← recover hC, h]
  have image_sub : avoiding.image joinB ⊆ containing := by
    intro C hC
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hC
    exact mem_filter.mpr ⟨unionClosed A (mem_filter.mp hA).1 B hB, mem_union.mpr (Or.inr hk)⟩

  calc
    ∑ A ∈ avoiding, (A.card + 1) ≤ ∑ A ∈ avoiding, (joinB A).card := by
      apply sum_le_sum
      intro A hA
      change A.card + 1 ≤ (A ∪ B).card
      rw [card_union_of_disjoint (disjoint_of_mem hA)]
      exact Nat.add_le_add_left (card_pos.mpr ⟨k, hk⟩) _
    _ = ∑ C ∈ avoiding.image joinB, C.card := (sum_image inj).symm
    _ ≤ ∑ C ∈ containing, C.card :=
      sum_le_sum_of_subset_of_nonneg image_sub (fun C _ _ => Nat.zero_le C.card)
