import OMAStatements.S_mo_78416
import Mathlib

theorem Y78416_finrank (n : ℕ) : Module.finrank ℂ (OMA.S_mo_78416.Square n) = n * n := by
  simp [OMA.S_mo_78416.Square, Module.finrank_matrix]

theorem OMA.solution : type_of% @OMA.S_mo_78416.main := by
  intro n G _ _ _ _ ρ _ _ P _ _ _
  set v := OMA.S_mo_78416.orbit ρ P with hv
  constructor
  · intro hspan
    obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℂ (Set.range v)
    rw [hspan] at hbspan
    let bas := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan])
    haveI : Finite b := Module.Finite.finite_basis bas
    have hcard : Nat.card b = n * n := by
      rw [← Y78416_finrank n, Module.finrank_eq_nat_card_basis bas]
    let e : b ≃ Fin (n * n) := (Finite.equivFin b).trans (finCongr hcard)
    have hmem : ∀ i, ((e.symm i : b) : OMA.S_mo_78416.Square n) ∈ Set.range v := fun i => hbsub (e.symm i).2
    let g : Fin (n * n) → G := fun i => (hmem i).choose
    have hg : ∀ i, v (g i) = (e.symm i : b) := fun i => (hmem i).choose_spec
    refine ⟨g, ?_⟩
    rw [Matrix.det_gram_ne_zero_iff_linearIndependent]
    have h1 : LinearIndependent ℂ (fun i => ((e.symm i : b) : OMA.S_mo_78416.Square n)) :=
      hbli.comp _ e.symm.injective
    have h2 := h1.map' (OMA.S_mo_78416.coordinates n).toLinearMap (OMA.S_mo_78416.coordinates n).ker
    have hfun : (fun i => OMA.S_mo_78416.coordinates n (v (g i))) =
        (OMA.S_mo_78416.coordinates n).toLinearMap ∘ fun i => ((e.symm i : b) : OMA.S_mo_78416.Square n) := by
      funext i
      simp only [Function.comp_apply, LinearEquiv.coe_coe]
      rw [← hg i]
    rw [hfun]
    exact h2
  · rintro ⟨g, hg⟩
    rw [Matrix.det_gram_ne_zero_iff_linearIndependent] at hg
    have hli : LinearIndependent ℂ (fun i => v (g i)) :=
      LinearIndependent.of_comp (OMA.S_mo_78416.coordinates n).toLinearMap hg
    have htop := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, Y78416_finrank])
    rw [eq_top_iff, ← htop]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨g i, rfl⟩
