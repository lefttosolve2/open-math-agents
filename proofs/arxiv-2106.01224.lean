import OMAStatements.S_arxiv_2106_01224

namespace OMA.P_arxiv_2106_01224
open OMA.S_arxiv_2106_01224

theorem memL {α : Type*} {S A : Set (Set α)} (hS : Blocks S) (hA : A ⊆ S) {s : Set α}
    (hs : s ∈ S) : s ∈ A ↔ ∃ x ∈ s, x ∈ ⋃₀ A := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hS.1 s hs
    exact ⟨x, hx, Set.mem_sUnion.2 ⟨s, h, hx⟩⟩
  · rintro ⟨x, hx, hxA⟩
    obtain ⟨t, ht, hxt⟩ := Set.mem_sUnion.1 hxA
    by_cases hst : s = t
    · rwa [hst]
    · exact absurd hxt (Set.disjoint_left.1 (hS.2 s hs t (hA ht) hst) hx)

theorem inj {α : Type*} {S A B : Set (Set α)} (hS : Blocks S) (hA : A ⊆ S) (hB : B ⊆ S)
    (h : ⋃₀ A = ⋃₀ B) : A = B := by
  ext s
  constructor
  · intro hs
    have hsS := hA hs
    rw [memL hS hB hsS, ← h, ← memL hS hA hsS]
    exact hs
  · intro hs
    have hsS := hB hs
    rw [memL hS hA hsS, h, ← memL hS hB hsS]
    exact hs

theorem sUnion_diff' {α : Type*} {S B C : Set (Set α)} (hS : Blocks S) (hB : B ⊆ S)
    (hC : C ⊆ S) : ⋃₀ (B \ C) = ⋃₀ B \ ⋃₀ C := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, ⟨hsB, hsC⟩, hxs⟩ := Set.mem_sUnion.1 hx
    refine ⟨Set.mem_sUnion.2 ⟨s, hsB, hxs⟩, fun hxC => ?_⟩
    obtain ⟨t, htC, hxt⟩ := Set.mem_sUnion.1 hxC
    have hst : s ≠ t := fun h => hsC (h ▸ htC)
    exact Set.disjoint_left.1 (hS.2 s (hB hsB) t (hC htC) hst) hxs hxt
  · rintro ⟨hxB, hnot⟩
    obtain ⟨s, hsB, hxs⟩ := Set.mem_sUnion.1 hxB
    exact Set.mem_sUnion.2 ⟨s, ⟨hsB, fun hsC => hnot (Set.mem_sUnion.2 ⟨s, hsC, hxs⟩)⟩, hxs⟩

end OMA.P_arxiv_2106_01224

open OMA.P_arxiv_2106_01224 OMA.S_arxiv_2106_01224 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_01224.main := by
  intro α
  refine ⟨fun S A B C hS hA hB hC => ⟨?_, ?_, ?_⟩, fun s t => ?_, fun S T => ?_⟩
  · rw [← Set.sUnion_union]
    exact ⟨inj hS hA (Set.union_subset hB hC), congrArg _⟩
  · rw [← sUnion_diff' hS hB hC]
    exact ⟨inj hS hA (Set.sdiff_subset.trans hB), congrArg _⟩
  · exact not_congr ⟨inj hS hA hB, congrArg _⟩
  · ext u
    constructor
    · rintro ⟨hsub, hmeet, a, b, rfl⟩
      have pair_meet : ∀ r : Set α, (({a, b} : Set α) ∩ r).Nonempty → a ∈ r ∨ b ∈ r := by
        rintro r ⟨y, hy, hyr⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · exact Or.inl hyr
        · exact Or.inr hyr
      have h1 := pair_meet s (hmeet s (Set.mem_insert s {t}))
      have h2 := pair_meet t (hmeet t (Set.mem_insert_of_mem s (Set.mem_singleton t)))
      have ha := hsub (Set.mem_insert a {b})
      have hb := hsub (Set.mem_insert_of_mem a (Set.mem_singleton b))
      simp only [Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union] at ha hb
      have key : (a ∈ s ∧ b ∈ t) ∨ (b ∈ s ∧ a ∈ t) := by tauto
      rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact ⟨a, k1, b, k2, rfl⟩
      · exact ⟨b, k1, a, k2, Set.pair_comm a b⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      refine ⟨?_, ?_, a, b, rfl⟩
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact Set.mem_sUnion.2 ⟨s, Set.mem_insert _ _, ha⟩
        · exact Set.mem_sUnion.2 ⟨t, Set.mem_insert_of_mem _ (Set.mem_singleton t), hb⟩
      · intro r hr
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
        rcases hr with rfl | rfl
        · exact ⟨a, Set.mem_insert _ _, ha⟩
        · exact ⟨b, Set.mem_insert_of_mem _ (Set.mem_singleton b), hb⟩
  · ext u
    constructor
    · intro h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      obtain ⟨s, hs, has⟩ := Set.mem_sUnion.1 ha
      obtain ⟨t, ht, hbt⟩ := Set.mem_sUnion.1 hb
      exact Set.mem_sUnion.2 ⟨UnorderedProduct s t, ⟨s, hs, t, ht, rfl⟩, a, has, b, hbt, rfl⟩
    · intro h
      obtain ⟨X, ⟨s, hs, t, ht, rfl⟩, hu⟩ := Set.mem_sUnion.1 h
      obtain ⟨a, has, b, hbt, rfl⟩ := hu
      exact ⟨a, Set.mem_sUnion.2 ⟨s, hs, has⟩, b, Set.mem_sUnion.2 ⟨t, ht, hbt⟩, rfl⟩
