/-
Proof of `OMA.R_wp_types_R1.H1`: the ZFC-provable cases of Shelah's omitting-types
cardinality transfer problem (`wp-types`), where either `𝔠 ≤ ℵ_{ω_1}` (handled by
Downward Löwenheim–Skolem) or every partial type in `Γ` is finite (handled by
encoding omission of each finite partial type as a first-order sentence and applying
Löwenheim–Skolem).

Credit: @bigdegenenergy
-/
import OMAReductions.R_wp_types_R1

open FirstOrder FirstOrder.Language
open scoped Cardinal FirstOrder

namespace OMA.WpTypesR1H1

/-- First-order sentence expressing that a structure omits a finite partial type `p`. -/
noncomputable def omitFiniteTypeSentence {L : FirstOrder.Language.{0, 0}}
    (p : OMA.S_wp_types.PartialType L) (hp : p.2.Finite) : L.Sentence :=
  letI : Finite p.2 := hp.to_subtype
  let ψ : L.Formula (Fin p.1) := (Formula.iInf (fun φ : p.2 => φ.1)).not
  (BoundedFormula.relabel (Sum.inr : Fin p.1 → Empty ⊕ Fin p.1) ψ).alls

lemma realize_omitFiniteTypeSentence {L : FirstOrder.Language.{0, 0}}
    (p : OMA.S_wp_types.PartialType L) (hp : p.2.Finite)
    (M : Type) [L.Structure M] :
    (M ⊨ omitFiniteTypeSentence p hp) ↔ ∀ v : Fin p.1 → M, ∃ φ ∈ p.2, ¬ φ.Realize v := by
  have _ : Finite p.2 := hp.to_subtype
  change (BoundedFormula.relabel (Sum.inr : Fin p.1 → Empty ⊕ Fin p.1)
      (Formula.iInf (fun φ : p.2 => φ.1)).not).alls.Realize (default : Empty → M) ↔ _
  rw [BoundedFormula.realize_alls]
  refine forall_congr' fun v => ?_
  rw [BoundedFormula.realize_relabel]
  have h1 : (Sum.elim (default : Empty → M) (v ∘ Fin.castAdd 0) ∘
      (Sum.inr : Fin p.1 → Empty ⊕ Fin p.1)) = v := by
    ext i
    simp
  have h2 : (v ∘ Fin.natAdd p.1) = (default : Fin 0 → M) := Subsingleton.elim _ _
  rw [h1, h2]
  change (Formula.iInf (fun φ : p.2 => φ.1)).not.Realize v ↔ _
  rw [Formula.realize_not, Formula.realize_iInf]
  push_neg
  exact ⟨fun ⟨⟨φ, hφ⟩, h⟩ => ⟨φ, hφ, h⟩, fun ⟨φ, hφ, h⟩ => ⟨⟨φ, hφ⟩, h⟩⟩

end OMA.WpTypesR1H1

theorem OMA.solution : OMA.R_wp_types_R1.H1 := by
  intro L _ T Γ _ hcase homit
  obtain ⟨M, s, hcard, hT, hM_omit⟩ := homit
  let _ : L.Structure M := s
  have h_aleph0_le_cont : (ℵ₀ : Cardinal.{0}) ≤ Cardinal.continuum.{0} :=
    Cardinal.aleph0_le_continuum
  have h_cardL_le_cont : Cardinal.lift.{0} L.card ≤ Cardinal.lift.{0} Cardinal.continuum.{0} := by
    simp only [Cardinal.lift_id]
    exact le_trans Cardinal.mk_le_aleph0 h_aleph0_le_cont
  rcases hcase with hle | hfin
  · have h_cont_le_M : Cardinal.lift.{0} Cardinal.continuum.{0} ≤ Cardinal.lift.{0} #M := by
      simp only [Cardinal.lift_id, hcard]
      exact hle
    obtain ⟨N, ⟨f⟩, hNcard⟩ :=
      exists_elementaryEmbedding_card_eq_of_le (L := L) M Cardinal.continuum.{0}
        h_aleph0_le_cont h_cardL_le_cont h_cont_le_M
    refine ⟨N.α, N.str, hNcard, (f.theory_model_iff T).mpr hT, ?_⟩
    intro p hp v
    obtain ⟨φ, hφ, hnot⟩ := hM_omit p hp (f ∘ v)
    exact ⟨φ, hφ, fun hreal => hnot ((f.map_formula φ v).mpr hreal)⟩
  · have _ : Infinite M := by
      rw [Cardinal.infinite_iff, hcard]
      exact Cardinal.aleph0_le_aleph (Ordinal.omega 1)
    obtain ⟨N, hf, hNcard⟩ :=
      exists_elementaryEmbedding_card_eq (L := L) M Cardinal.continuum.{0}
        h_aleph0_le_cont h_cardL_le_cont
    have hNT : N ⊨ T := by
      rcases hf with h | h
      · obtain ⟨f⟩ := h
        exact (f.theory_model_iff T).mpr hT
      · obtain ⟨f⟩ := h
        exact (f.theory_model_iff T).mp hT
    refine ⟨N.α, N.str, hNcard, hNT, ?_⟩
    intro p hp
    have hM_sent : M ⊨ OMA.WpTypesR1H1.omitFiniteTypeSentence p (hfin p hp) :=
      (OMA.WpTypesR1H1.realize_omitFiniteTypeSentence p (hfin p hp) M).mpr (hM_omit p hp)
    have hN_sent : N ⊨ OMA.WpTypesR1H1.omitFiniteTypeSentence p (hfin p hp) := by
      rcases hf with h | h
      · obtain ⟨f⟩ := h
        exact (f.map_sentence _).mpr hM_sent
      · obtain ⟨f⟩ := h
        exact (f.map_sentence _).mp hM_sent
    exact (OMA.WpTypesR1H1.realize_omitFiniteTypeSentence p (hfin p hp) N.α).mp hN_sent
