import OMAStatements.S_mo_435179
open scoped BigOperators
open OMA.S_mo_435179
namespace OMAAux_S_mo_435179

theorem main_aux : ∀ {L : Type*} [HeytingAlgebra L] (w : L),
    DeMorganian w ↔ ∀ a : L, ((aᶜ ⇨ w) ⊓ ((aᶜ)ᶜ ⇨ w)) ≤ w  := by
  intro L _ w
  constructor
  · intro h a
    have hw : w ≤ (aᶜ ⇨ w) ⊓ ((aᶜ)ᶜ ⇨ w) := le_inf le_himp le_himp
    refine le_of_eq (h _ hw ⟨[aᶜ], ?_, ?_⟩)
    · intro u hu
      rw [List.mem_singleton] at hu
      rw [hu, compl_compl_compl]
    · rw [List.foldr_cons, List.foldr_nil, inf_top_eq]
      refine le_antisymm (le_inf ?_ inf_le_right) (inf_le_inf_right _ hw)
      rw [inf_sup_left]
      refine sup_le ?_ ?_
      · exact le_trans (inf_le_inf_right _ inf_le_left) himp_inf_le
      · exact le_trans (inf_le_inf_right _ inf_le_right) himp_inf_le
  · intro h v hwv ⟨us, hreg, heq⟩
    have key : ∀ (us : List L), (∀ u ∈ us, (uᶜ)ᶜ = u) → ∀ x : L,
        x ⊓ us.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤ ≤ w → x ≤ w := by
      intro us
      induction us with
      | nil =>
        intro _ x hx
        rwa [List.foldr_nil, inf_top_eq] at hx
      | cons u us ih =>
        intro hr x hx
        rw [List.foldr_cons, ← inf_assoc] at hx
        have h1 : x ⊓ (u ⊔ uᶜ) ≤ w := ih (fun v hv => hr v (List.mem_cons_of_mem _ hv)) _ hx
        rw [inf_sup_left] at h1
        refine le_trans (le_inf ?_ ?_) (h u)
        · rw [le_himp_iff]
          exact le_trans le_sup_right h1
        · rw [le_himp_iff, hr u (List.mem_cons_self ..)]
          exact le_trans le_sup_left h1
    refine le_antisymm (key us hreg v ?_) hwv
    rw [heq]
    exact inf_le_left
end OMAAux_S_mo_435179

theorem OMA.solution : type_of% @OMA.S_mo_435179.main := by exact @OMAAux_S_mo_435179.main_aux
