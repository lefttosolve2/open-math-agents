import OMAStatements.S_arxiv_2309_16187
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16187.main := by
  intro n hn
  have hsurj : Function.Surjective (OMA.S_arxiv_2309_16187.augmentation n) := by
    intro z
    refine ⟨Pi.single ⟨0, hn⟩ z, ?_⟩
    change ∑ i, (Pi.single (⟨0, hn⟩ : Fin n) z : Fin n → ℤ) i = z
    simp
  have hfin : Module.finrank ℤ (OMA.S_arxiv_2309_16187.augmentation n).ker = n - 1 := by
    have h1 := (OMA.S_arxiv_2309_16187.augmentation n).ker.finrank_quotient_add_finrank
    have h2 : Module.finrank ℤ
        ((Fin n → ℤ) ⧸ (OMA.S_arxiv_2309_16187.augmentation n).ker) = 1 := by
      rw [LinearEquiv.finrank_eq
        ((OMA.S_arxiv_2309_16187.augmentation n).quotKerEquivOfSurjective hsurj)]
      exact Module.finrank_self ℤ
    rw [h2, Module.finrank_fin_fun] at h1
    omega
  let b : Module.Basis (Fin (n - 1)) ℤ (OMA.S_arxiv_2309_16187.augmentation n).ker :=
    Module.finBasisOfFinrankEq ℤ _ hfin
  have e : Module.Dual ℤ (OMA.S_arxiv_2309_16187.augmentation n).ker ≃ₗ[ℤ] (Fin (n - 1) → ℤ) :=
    b.toDualEquiv.symm.trans b.equivFun
  exact ⟨⟨e⟩, by rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]⟩
