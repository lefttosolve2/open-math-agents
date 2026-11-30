import OMAStatements.S_arxiv_2206_04152
import Mathlib

namespace OMA.P_arxiv_2206_04152

lemma word (G : Type) [Group G] (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    ∃ l : List G, (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = g := by
  have hg : g ∈ (Subgroup.closure (S : Set G)).toSubmonoid := by
    rw [hS]; exact Subgroup.mem_top g
  rw [Subgroup.closure_toSubmonoid] at hg
  obtain ⟨l, hl, hp⟩ := Submonoid.exists_list_of_mem_closure hg
  refine ⟨l, fun x hx => ?_, hp⟩
  rcases hl x hx with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa using h)

end OMA.P_arxiv_2206_04152

open OMA.P_arxiv_2206_04152 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_04152.main := by
  intro G _ A₁ S₀ S₁ _ hS₀ _ hfi
  have : Finite (G ⧸ A₁) := Subgroup.finite_quotient_of_finiteIndex
  have : Fintype (G ⧸ A₁) := Fintype.ofFinite _
  choose wd hwd hwp using fun c : G ⧸ A₁ => word G S₀ hS₀ c.out
  refine ⟨Finset.univ.sup (fun c => (wd c).length), fun v w => ?_⟩
  set c : G ⧸ A₁ := QuotientGroup.mk (v⁻¹ * w)
  refine ⟨wd c, hwd c, Finset.le_sup (f := fun c => (wd c).length) (Finset.mem_univ c), ?_⟩
  have hc : (QuotientGroup.mk c.out : G ⧸ A₁) = QuotientGroup.mk (v⁻¹ * w) := by
    simp [c]
  rw [QuotientGroup.eq] at hc
  refine ⟨(v⁻¹ * w)⁻¹ * c.out, ?_, ?_⟩
  · have := A₁.inv_mem hc
    simpa using this
  · rw [hwp c]; group
