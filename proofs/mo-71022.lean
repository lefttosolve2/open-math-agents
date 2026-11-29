import OMAStatements.S_mo_71022
import Mathlib

open OMA.S_mo_71022

namespace OMA.S_mo_71022.Aux

theorem nd (a b : List ℕ) : ¬ List.Disjoint a b ↔ ∃ x ∈ a, x ∈ b := by
  unfold List.Disjoint
  constructor
  · intro h; by_contra hc; exact h (fun x h1 h2 => hc ⟨x, h1, h2⟩)
  · rintro ⟨x, h1, h2⟩ h; exact h h1 h2

theorem ent_iff (w : List ℕ) :
    Entangled w ↔ ∀ i ∈ Finset.range (w.length + 1), 0 < i → i < w.length →
      ∃ x ∈ w.take i, x ∈ w.drop i := by
  constructor
  · intro h i hi h0 h1
    rw [← nd]
    refine h (w.take i) (w.drop i) ?_ ?_ (List.take_append_drop i w).symm
    · intro e; have := congrArg List.length e; simp only [List.length_take, List.length_drop, List.length_nil] at this; omega
    · intro e; have := congrArg List.length e; simp only [List.length_take, List.length_drop, List.length_nil] at this; omega
  · intro h u v hu hv hw
    subst hw
    have hl : 0 < u.length := List.length_pos_iff.mpr hu
    have hl2 : 0 < v.length := List.length_pos_iff.mpr hv
    have := h u.length (Finset.mem_range.mpr (by simp)) hl (by simp; omega)
    rw [nd]
    simpa using this

theorem not_ent_of (w : List ℕ)
    (h : ∃ i ∈ Finset.range (w.length + 1), 0 < i ∧ i < w.length ∧
      ∀ x ∈ w.take i, x ∉ w.drop i) : ¬ Entangled w := by
  rw [ent_iff]
  intro h2
  obtain ⟨i, hi, h0, h1, hd⟩ := h
  obtain ⟨x, hx, hx2⟩ := h2 i hi h0 h1
  exact hd x hx hx2

end OMA.S_mo_71022.Aux

theorem OMA.solution : type_of% @OMA.S_mo_71022.main := by
  refine ⟨⟨by unfold IsWord; decide +kernel, OMA.S_mo_71022.Aux.not_ent_of _ (by decide +kernel)⟩,
    ⟨by unfold IsWord; decide +kernel, OMA.S_mo_71022.Aux.not_ent_of _ (by decide +kernel)⟩,
    ⟨by unfold IsWord; decide +kernel, ?_⟩, ⟨by unfold IsWord; decide +kernel, ?_⟩⟩
  · rw [OMA.S_mo_71022.Aux.ent_iff]; decide +kernel
  · rw [OMA.S_mo_71022.Aux.ent_iff]; decide +kernel
