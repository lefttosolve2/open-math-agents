import OMAStatements.S_arxiv_2106_01224

namespace OMA.S_arxiv_2106_01224

private theorem point_block {α : Type*} {S A : Set (Set α)}
    (hS : Blocks S) (hA : A ⊆ S) {a : α} {s : Set α} (hs : s ∈ S) (ha : a ∈ s) :
    a ∈ ⋃₀ A ↔ s ∈ A := by
  constructor
  · intro h
    obtain ⟨t, ht, hat⟩ := Set.mem_sUnion.mp h
    have e : s = t := by
      by_contra hne
      exact (Set.disjoint_left.mp (hS.2 s hs t (hA ht) hne)) ha hat
    rwa [e]
  · exact fun h => Set.mem_sUnion.mpr ⟨s, h, ha⟩

private theorem union_eq_iff {α : Type*} {S A B : Set (Set α)}
    (hS : Blocks S) (hA : A ⊆ S) (hB : B ⊆ S) :
    ⋃₀ A = ⋃₀ B ↔ A = B := by
  refine ⟨fun he => Set.Subset.antisymm ?_ ?_, fun h => congrArg Set.sUnion h⟩
  · intro s hs
    obtain ⟨a, ha⟩ := hS.1 s (hA hs)
    apply (point_block hS hB (hA hs) ha).mp
    rw [← he]
    exact Set.mem_sUnion.mpr ⟨s, hs, ha⟩
  · intro s hs
    obtain ⟨a, ha⟩ := hS.1 s (hB hs)
    apply (point_block hS hA (hB hs) ha).mp
    rw [he]
    exact Set.mem_sUnion.mpr ⟨s, hs, ha⟩

private theorem union_diff {α : Type*} {S B C : Set (Set α)}
    (hS : Blocks S) (hB : B ⊆ S) (hC : C ⊆ S) :
    ⋃₀ (B \ C) = (⋃₀ B) \ (⋃₀ C) := by
  ext a
  constructor
  · intro ha
    obtain ⟨s, ⟨hs, hn⟩, has⟩ := Set.mem_sUnion.mp ha
    exact ⟨Set.mem_sUnion.mpr ⟨s, hs, has⟩,
      fun h => hn ((point_block hS hC (hB hs) has).mp h)⟩
  · rintro ⟨ha, hn⟩
    obtain ⟨s, hs, has⟩ := Set.mem_sUnion.mp ha
    exact Set.mem_sUnion.mpr ⟨s, ⟨hs, fun h => hn (Set.mem_sUnion.mpr ⟨s, h, has⟩)⟩, has⟩

private theorem pair_identity {α : Type*} (s t : Set α) :
    IntersectingPairs {s, t} = UnorderedProduct s t := by
  ext u
  constructor
  · rintro ⟨hsub, hmeet, a, b, rfl⟩
    have meets (r : Set α) (hr : r ∈ ({s, t} : Set (Set α))) : a ∈ r ∨ b ∈ r := by
      obtain ⟨c, hc, hcr⟩ := hmeet r hr
      rcases (show c = a ∨ c = b from by simpa using hc) with rfl | rfl
      · exact Or.inl hcr
      · exact Or.inr hcr
    have both (c : α) (hc : c ∈ ({a, b} : Set α)) : c ∈ s ∨ c ∈ t := by
      simpa using hsub hc
    have hA := both a (by simp)
    have hB := both b (by simp)
    have hswap : ({a, b} : Set α) = {b, a} := by ext z; simp [or_comm]
    change ∃ x ∈ s, ∃ y ∈ t, ({a, b} : Set α) = {x, y}
    rcases meets s (by simp) with hsa | hsb <;>
      rcases meets t (by simp) with hta | htb <;>
      rcases hA with ha | ha <;> rcases hB with hb | hb <;>
      first | exact ⟨a, ‹a ∈ s›, b, ‹b ∈ t›, rfl⟩
            | exact ⟨b, ‹b ∈ s›, a, ‹a ∈ t›, hswap⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨?_, ?_, a, b, rfl⟩
    · intro c hc
      rcases (show c = a ∨ c = b from by simpa using hc) with rfl | rfl
      · exact Set.mem_sUnion.mpr ⟨s, by simp, ha⟩
      · exact Set.mem_sUnion.mpr ⟨t, by simp, hb⟩
    · intro r hr
      rcases (show r = s ∨ r = t from by simpa using hr) with rfl | rfl
      · exact ⟨a, by simp, ha⟩
      · exact ⟨b, by simp, hb⟩

private theorem distributive {α : Type*} (S T : Set (Set α)) :
    UnorderedProduct (⋃₀ S) (⋃₀ T) = ProductUnion S T := by
  ext u
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨s, hs, ha⟩ := Set.mem_sUnion.mp ha
    obtain ⟨t, ht, hb⟩ := Set.mem_sUnion.mp hb
    exact Set.mem_sUnion.mpr ⟨UnorderedProduct s t, ⟨s, hs, t, ht, rfl⟩, a, ha, b, hb, rfl⟩
  · intro h
    obtain ⟨_, ⟨s, hs, t, ht, rfl⟩, a, ha, b, hb, rfl⟩ := Set.mem_sUnion.mp h
    exact ⟨a, Set.mem_sUnion.mpr ⟨s, hs, ha⟩, b, Set.mem_sUnion.mpr ⟨t, ht, hb⟩, rfl⟩

end OMA.S_arxiv_2106_01224

open OMA.S_arxiv_2106_01224 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_01224.main := by
  intro α
  refine ⟨?_, pair_identity, distributive⟩
  intro S A B C hS hA hB hC
  have hUnion : B ∪ C ⊆ S := Set.union_subset hB hC
  have hDiff : B \ C ⊆ S := fun _ h => hB h.1
  exact ⟨by rw [← Set.sUnion_union]; exact union_eq_iff hS hA hUnion,
    by rw [← union_diff hS hB hC]; exact union_eq_iff hS hA hDiff,
    (union_eq_iff hS hA hB).not⟩
