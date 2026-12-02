import OMAStatements.S_arxiv_2407_17965
import Mathlib

/-!
Proof of arxiv-2407.17965. The set `{x | ∃ a b ∈ S, a ≤ x ≤ b}` is order-convex and contains
`S`, so `S ⊆ hull S ⊆` this set. In a finite poset every element of `S` lies below a maximal
element of `S`; if that maximal element `m` is unique, it is the greatest element of `S`, and
then of `hull S`, so it is the unique maximal element of `hull S`. Minimal elements are dual.
-/

open OMA.S_arxiv_2407_17965

namespace OMA.P_arxiv_2407_17965

theorem sub_hull {P : Type} [PartialOrder P] (S : Set P) : S ⊆ hull S :=
  fun _ hx => Set.mem_sInter.2 fun _ hT => hT.1 hx

theorem hull_sub {P : Type} [PartialOrder P] (S : Set P) :
    hull S ⊆ {x | ∃ a ∈ S, ∃ b ∈ S, a ≤ x ∧ x ≤ b} := by
  intro x hx
  apply Set.mem_sInter.1 hx
  refine ⟨fun y hy => ⟨y, hy, y, hy, le_rfl, le_rfl⟩, ⟨fun a ha b hb y hy => ?_⟩⟩
  obtain ⟨a₁, ha₁, -, -, h1, -⟩ := ha
  obtain ⟨-, -, b₂, hb₂, -, h2⟩ := hb
  exact ⟨a₁, ha₁, b₂, hb₂, h1.trans hy.1, hy.2.trans h2⟩

end OMA.P_arxiv_2407_17965

open OMA.P_arxiv_2407_17965 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_17965.main := by
  intro P _ _ S
  have hfin : S.Finite := Set.toFinite S
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm, huniq⟩
    have hgr : ∀ s ∈ S, s ≤ m := by
      intro s hs
      obtain ⟨m', hsm', hm'⟩ := hfin.exists_le_maximal hs
      rw [huniq m' hm'] at hsm'
      exact hsm'
    have hgr' : ∀ x ∈ hull S, x ≤ m := by
      intro x hx
      obtain ⟨-, -, b, hb, -, hxb⟩ := hull_sub S hx
      exact hxb.trans (hgr b hb)
    refine ⟨m, ⟨sub_hull S hm.1, fun y _ _ => hgr' y ‹_›⟩, fun m' hm' => ?_⟩
    exact le_antisymm (hgr' m' hm'.1) (hm'.2 (sub_hull S hm.1) (hgr' m' hm'.1))
  · rintro ⟨m, hm, huniq⟩
    have hgr : ∀ s ∈ S, m ≤ s := by
      intro s hs
      obtain ⟨m', hsm', hm'⟩ := hfin.exists_le_minimal hs
      rw [huniq m' hm'] at hsm'
      exact hsm'
    have hgr' : ∀ x ∈ hull S, m ≤ x := by
      intro x hx
      obtain ⟨a, ha, -, -, hax, -⟩ := hull_sub S hx
      exact (hgr a ha).trans hax
    refine ⟨m, ⟨sub_hull S hm.1, fun y _ _ => hgr' y ‹_›⟩, fun m' hm' => ?_⟩
    exact le_antisymm (hm'.2 (sub_hull S hm.1) (hgr' m' hm'.1)) (hgr' m' hm'.1)
