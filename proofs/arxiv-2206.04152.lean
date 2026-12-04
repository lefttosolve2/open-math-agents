import OMAStatements.S_arxiv_2206_04152
import Mathlib

namespace P2206

lemma word {G : Type} [Group G] (s : Set G) (x : G) (h : x ∈ Subgroup.closure s) :
    ∃ l : List G, (∀ y ∈ l, y ∈ s ∨ y⁻¹ ∈ s) ∧ l.prod = x := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact ⟨[x], by simp [hx], by simp⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l1, h1, p1⟩ := hx
    obtain ⟨l2, h2, p2⟩ := hy
    refine ⟨l1 ++ l2, fun z hz => ?_, by rw [List.prod_append, p1, p2]⟩
    rcases List.mem_append.mp hz with h | h
    · exact h1 z h
    · exact h2 z h
  | inv x _ hx =>
    obtain ⟨l, h1, p1⟩ := hx
    refine ⟨(l.map (fun z => z⁻¹)).reverse, fun z hz => ?_, by rw [← p1, List.prod_inv_reverse]⟩
    rw [List.mem_reverse, List.mem_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    rcases h1 u hu with h | h
    · right; simpa using h
    · left; exact h

end P2206

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_04152.main := by
  intro G _ A₁ S₀ S₁ _ hS0 _ hfi
  classical
  haveI : Finite (G ⧸ A₁) := Subgroup.finite_quotient_of_finiteIndex
  haveI : Fintype (G ⧸ A₁) := Fintype.ofFinite _
  have hw : ∀ g : G, ∃ l : List G, (∀ y ∈ l, y ∈ (S₀ : Set G) ∨ y⁻¹ ∈ (S₀ : Set G)) ∧ l.prod = g :=
    fun g => P2206.word _ g (by rw [hS0]; exact Subgroup.mem_top g)
  let L : G ⧸ A₁ → List G := fun q => Classical.choose (hw (Quotient.out q))
  have hL : ∀ q, (∀ y ∈ L q, y ∈ (S₀ : Set G) ∨ y⁻¹ ∈ (S₀ : Set G)) ∧ (L q).prod = Quotient.out q :=
    fun q => Classical.choose_spec (hw (Quotient.out q))
  refine ⟨Finset.univ.sup (fun q => (L q).length), fun v w => ?_⟩
  let q : G ⧸ A₁ := QuotientGroup.mk (v⁻¹ * w)
  refine ⟨L q, fun x hx => by simpa using (hL q).1 x hx,
    Finset.le_sup (f := fun q => (L q).length) (Finset.mem_univ q), ?_⟩
  have hq : (QuotientGroup.mk (Quotient.out q) : G ⧸ A₁) = QuotientGroup.mk (v⁻¹ * w) :=
    Quotient.out_eq' q
  rw [QuotientGroup.eq] at hq
  refine ⟨w⁻¹ * v * Quotient.out q, ?_, ?_⟩
  · have := A₁.inv_mem hq
    simpa [mul_assoc] using this
  · rw [(hL q).2]; group

