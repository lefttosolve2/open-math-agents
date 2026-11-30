import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1
import Mathlib

lemma exists_galois_involution {K F : Type*} [Field K] [Field F] [Algebra K F]
    [FiniteDimensional K F] [IsGalois K F]
    (hdeg : Module.finrank K F = 2) {d : K} (hd : ¬IsSquare d) {t : F}
    (ht2 : t ^ 2 = algebraMap K F d) :
    ∃ σ : F ≃ₐ[K] F, (∀ x, σ (σ x) = x) ∧ σ t = -t ∧
      (∀ x : F, σ x = x ↔ x ∈ Set.range (algebraMap K F)) := by
  classical
  have hcard : Nat.card (F ≃ₐ[K] F) = 2 := by
    rw [IsGalois.card_aut_eq_finrank K F, hdeg]
  have : Finite (F ≃ₐ[K] F) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (F ≃ₐ[K] F) := Fintype.ofFinite (F ≃ₐ[K] F)
  have hfcard : Fintype.card (F ≃ₐ[K] F) = 2 := by
    rw [← Nat.card_eq_fintype_card, hcard]
  have hne_triv : ∃ σ : F ≃ₐ[K] F, σ ≠ 1 := by
    by_contra h
    push Not at h
    have hsub : Subsingleton (F ≃ₐ[K] F) := ⟨fun a b => by rw [h a, h b]⟩
    have := (Fintype.card_le_one_iff_subsingleton (α := F ≃ₐ[K] F)).mpr hsub
    omega
  obtain ⟨σ, hσne⟩ := hne_triv
  have hall : ∀ f : F ≃ₐ[K] F, f = 1 ∨ f = σ := by
    let pair : Finset (F ≃ₐ[K] F) := {1, σ}
    have hpair : pair.card = 2 := Finset.card_pair hσne.symm
    have huniv : pair = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hpair, hfcard])
    intro f
    have hf : f ∈ pair := by rw [huniv]; exact Finset.mem_univ f
    simpa [pair] using hf
  have hσ2 : σ * σ = 1 := by
    rcases hall (σ * σ) with h | h
    · exact h
    · exfalso
      exact hσne (mul_left_cancel (a := σ) (h.trans (mul_one σ).symm))
  have hinv : ∀ x : F, σ (σ x) = x := fun x => by
    change (σ * σ) x = x
    rw [hσ2]
    rfl
  have hfix : ∀ x : F, σ x = x ↔ x ∈ Set.range (algebraMap K F) := by
    intro x
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    constructor
    · intro hx f
      rcases hall f with rfl | rfl
      · rfl
      · exact hx
    · intro hx
      exact hx σ
  have hσt : σ t = -t := by
    have hsq : (σ t) ^ 2 = t ^ 2 := by
      rw [← map_pow, ht2, AlgEquiv.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exfalso
      obtain ⟨s, hs⟩ := (hfix t).mp h
      apply hd
      refine ⟨s, ?_⟩
      apply (algebraMap K F).injective
      rw [map_mul, hs, ← sq, ht2]
    · exact h
  exact ⟨σ, hinv, hσt, hfix⟩

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1.H2 := by
  intro E _ d K _ _ _ hd hK ⟨r,hr⟩
  letI : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have hn : ¬ IsSquare (d : ℚ) := by
    rintro ⟨a, ha⟩
    have hneg : (d : ℚ) < 0 := by exact_mod_cast hd
    nlinarith [sq_nonneg a]
  obtain ⟨σ, _, hs, _⟩ := exists_galois_involution hK hn (by simpa only [map_intCast] using hr)
  exact OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3.rank_quadratic_extension E d hd hK r hr σ.toAlgHom hs
