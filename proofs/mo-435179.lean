import OMAStatements.S_mo_435179
import Mathlib
open OMA.S_mo_435179

theorem OMA.solution : type_of% @OMA.S_mo_435179.main := by
  intro L _ w
  constructor
  · intro hD a
    set t := (aᶜ ⇨ w) ⊓ ((aᶜ)ᶜ ⇨ w) with ht
    have h1 : t ⊓ aᶜ ≤ w := by
      calc t ⊓ aᶜ ≤ (aᶜ ⇨ w) ⊓ aᶜ := inf_le_inf_right _ inf_le_left
        _ ≤ w := himp_inf_le
    have h2 : t ⊓ aᶜᶜ ≤ w := by
      calc t ⊓ aᶜᶜ ≤ (aᶜᶜ ⇨ w) ⊓ aᶜᶜ := inf_le_inf_right _ inf_le_right
        _ ≤ w := himp_inf_le
    have h3 : t ⊓ (aᶜᶜ ⊔ aᶜ) ≤ w := by
      rw [inf_sup_left]; exact sup_le h2 h1
    have hv := hD (w ⊔ t) le_sup_left ⟨[aᶜᶜ], by simp, by
      simp only [List.foldr_cons, List.foldr_nil, inf_top_eq, compl_compl_compl]
      apply le_antisymm
      · rw [inf_sup_right]
        exact sup_le le_rfl (le_inf h3 inf_le_right)
      · exact inf_le_inf_right _ le_sup_left⟩
    exact le_sup_right.trans hv.le
  · intro H v hwv ⟨us, hreg, hEq⟩
    have gen : ∀ (us : List L), (∀ u ∈ us, uᶜᶜ = u) → ∀ v : L,
        v ⊓ us.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤ ≤ w → v ≤ w := by
      intro us
      induction us with
      | nil => intro _ v h; simpa using h
      | cons u us ih =>
        intro hr v h
        refine ih (fun x hx => hr x (List.mem_cons_of_mem _ hx)) v ?_
        set D := us.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤ with hD
        simp only [List.foldr_cons] at h
        have hu := hr u (List.mem_cons_self ..)
        have e1 : (v ⊓ D) ⊓ uᶜ ≤ w :=
          le_trans (le_inf (inf_le_left.trans inf_le_left)
            (le_inf (inf_le_right.trans le_sup_right) (inf_le_left.trans inf_le_right))) h
        have e2 : (v ⊓ D) ⊓ u ≤ w :=
          le_trans (le_inf (inf_le_left.trans inf_le_left)
            (le_inf (inf_le_right.trans le_sup_left) (inf_le_left.trans inf_le_right))) h
        have f1 : v ⊓ D ≤ uᶜ ⇨ w := le_himp_iff.2 e1
        have f2 : v ⊓ D ≤ uᶜᶜ ⇨ w := le_himp_iff.2 (by rw [hu]; exact e2)
        exact (le_inf f1 f2).trans (H u)
    have hle : v ≤ w := gen us hreg v (by rw [hEq]; exact inf_le_left)
    exact le_antisymm hle hwv
