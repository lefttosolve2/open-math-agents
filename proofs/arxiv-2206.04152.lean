import OMAStatements.S_arxiv_2206_04152
import Mathlib

namespace OMA.S_arxiv_2206_04152

lemma exists_word_of_mem_closure {G : Type*} [Group G] (S₀ : Finset G) {g : G}
    (hg : g ∈ Subgroup.closure (S₀ : Set G)) :
    ∃ l : List G, (∀ x ∈ l, x ∈ S₀ ∨ x⁻¹ ∈ S₀) ∧ l.prod = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    exact ⟨[x], fun y hy => by rw [List.mem_singleton.mp hy]; exact Or.inl hx, by simp⟩
  | one =>
    exact ⟨[], by simp, rfl⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨lx, hlx, hpx⟩ := ihx
    obtain ⟨ly, hly, hpy⟩ := ihy
    refine ⟨lx ++ ly, ?_, by rw [List.prod_append, hpx, hpy]⟩
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact hlx z h
    · exact hly z h
  | inv x _ ihx =>
    obtain ⟨lx, hlx, hpx⟩ := ihx
    refine ⟨(lx.map (·⁻¹)).reverse, ?_, ?_⟩
    · intro z hz
      rw [List.mem_reverse, List.mem_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rcases hlx y hy with h | h
      · exact Or.inr (by simpa using h)
      · exact Or.inl h
    · rw [← hpx]
      have hrev : ∀ l : List G, (l.map (·⁻¹)).reverse.prod = l.prod⁻¹ := by
        intro l
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
            List.prod_nil, mul_one, mul_inv_rev]
          rw [ih]
      exact hrev lx

lemma solution_aux :
    ∀ (G : Type) [Group G] (A₁ : Subgroup G) (S₀ S₁ : Finset G),
      S₁ ⊆ S₀ → Subgroup.closure (S₀ : Set G) = ⊤ → Subgroup.closure (S₁ : Set G) = A₁ →
      A₁.FiniteIndex →
      ∃ N : ℕ, ∀ v w : G, ∃ l : List G, (∀ x ∈ l, x ∈ S₀ ∨ x⁻¹ ∈ S₀) ∧ l.length ≤ N ∧
        ∃ a ∈ A₁, v * l.prod = w * a := by
  intro G _ A₁ S₀ _ _ hgen _ hfi
  classical
  have : A₁.FiniteIndex := hfi
  have : Finite (G ⧸ A₁) := Subgroup.finite_quotient_of_finiteIndex
  have : Fintype (G ⧸ A₁) := Fintype.ofFinite (G ⧸ A₁)
  have hrep : ∀ q : G ⧸ A₁, ∃ l : List G,
      (∀ x ∈ l, x ∈ S₀ ∨ x⁻¹ ∈ S₀) ∧ (QuotientGroup.mk l.prod : G ⧸ A₁) = q := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg : g ∈ Subgroup.closure (S₀ : Set G) := by rw [hgen]; trivial
    obtain ⟨l, hl, hprod⟩ := exists_word_of_mem_closure S₀ hg
    exact ⟨l, hl, by rw [hprod]⟩
  choose lw hlw_mem hlw_mk using hrep
  refine ⟨Finset.univ.sup (fun q : G ⧸ A₁ => (lw q).length), ?_⟩
  intro v w
  set q : G ⧸ A₁ := QuotientGroup.mk (v⁻¹ * w)
  refine ⟨lw q, hlw_mem q, Finset.le_sup (f := fun q : G ⧸ A₁ => (lw q).length) (Finset.mem_univ q), ?_⟩
  have hmk : (QuotientGroup.mk (lw q).prod : G ⧸ A₁) = QuotientGroup.mk (v⁻¹ * w) := hlw_mk q
  rw [QuotientGroup.eq] at hmk
  have ha : w⁻¹ * v * (lw q).prod ∈ A₁ := by
    have hinv : ((lw q).prod⁻¹ * (v⁻¹ * w))⁻¹ ∈ A₁ := A₁.inv_mem hmk
    simpa [mul_assoc] using hinv
  refine ⟨w⁻¹ * v * (lw q).prod, ha, ?_⟩
  group

end OMA.S_arxiv_2206_04152

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_04152.main := OMA.S_arxiv_2206_04152.solution_aux
