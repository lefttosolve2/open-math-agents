import OMAStatements.S_mo_435179
import Mathlib

namespace OMA.S_mo_435179

theorem sol : type_of% @main := by
  intro L _ w
  constructor
  · intro h a
    have hw : w ≤ (aᶜ ⇨ w) ⊓ (aᶜᶜ ⇨ w) := le_inf le_himp le_himp
    refine le_of_eq (h _ hw ⟨[aᶜ], by simp [compl_compl_compl], le_antisymm ?_ (inf_le_inf_right _ hw)⟩)
    simp only [List.foldr, inf_top_eq]
    refine le_inf ?_ inf_le_right
    rw [inf_sup_left]
    refine sup_le ?_ ?_
    · rw [← le_himp_iff]; exact inf_le_left
    · rw [← le_himp_iff]; exact inf_le_right
  · rintro h v hwv ⟨us, hreg, heq⟩
    have key : ∀ us : List L, (∀ u ∈ us, (uᶜ)ᶜ = u) → ∀ x : L,
        x ⊓ us.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤ ≤ w → x ≤ w := by
      intro us
      induction us with
      | nil => intro _ x hx; simpa using hx
      | cons u us ih =>
        intro hr x hx
        have hu : uᶜᶜ = u := hr u (by simp)
        have h1 : x ⊓ (u ⊔ uᶜ) ≤ w :=
          ih (fun u' hu' => hr u' (by simp [hu'])) _ (by simpa [inf_assoc] using hx)
        calc x ≤ (uᶜ ⇨ w) ⊓ (uᶜᶜ ⇨ w) := by
              rw [hu]; refine le_inf ?_ ?_
              · rw [le_himp_iff]; exact le_trans (inf_le_inf_left _ le_sup_right) h1
              · rw [le_himp_iff]; exact le_trans (inf_le_inf_left _ le_sup_left) h1
          _ ≤ w := h u
    exact le_antisymm (key us hreg v (by rw [heq]; exact inf_le_left)) hwv

end OMA.S_mo_435179

theorem OMA.solution : type_of% @OMA.S_mo_435179.main := OMA.S_mo_435179.sol
