import OMAStatements.S_mo_330654
import Mathlib.RingTheory.Trace.Defs
open OMA.S_mo_330654

namespace OMAHelper

theorem exists_over {G : Type*} [Group G] [Finite G] (hc : ∀ a b : G, a * b = b * a)
    (H : Subgroup G) (p : ℕ) [Fact p.Prime] (hp : p ∣ H.index) :
    ∃ K : Subgroup G, H ≤ K ∧ p * K.index = H.index := by
  have : H.Normal := ⟨fun n hn g => by rw [hc g n, mul_inv_cancel_right]; exact hn⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ H) p hp
  refine ⟨(Subgroup.zpowers x).comap (QuotientGroup.mk' H), ?_, ?_⟩
  · intro h hh
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff h).mpr hh]
    exact Subgroup.one_mem _
  · rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective H)]
    rw [← hx, ← Nat.card_zpowers, Subgroup.card_mul_index]
    rfl

theorem comb {G : Type*} [Group G] [Finite G] (hc : ∀ a b : G, a * b = b * a)
    (f : Subgroup G → ℕ) (hpos : ∀ H, 0 < f H)
    (hmono : ∀ H₁ H₂ : Subgroup G, H₁ ≤ H₂ → f H₁ ∣ f H₂)
    (hdeg : ∀ H₁ H₂ : Subgroup G, H₁ ≤ H₂ → f H₂ * H₂.index ∣ H₁.index * f H₁) :
    ∀ N, ∀ H : Subgroup G, H.index = N → ∀ e, f H ∣ e → e ∣ f ⊤ → ∃ K, f K = e := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro H hN e h1 h2
  by_cases heq : f H = e
  · exact ⟨H, heq⟩
  obtain ⟨c, rfl⟩ := h1
  have hc1 : c ≠ 1 := by rintro rfl; simp at heq
  obtain ⟨p, hp, hpc⟩ := Nat.exists_prime_and_dvd hc1
  have := Fact.mk hp
  have hdvd : p ∣ H.index := by
    have h0 := hdeg H ⊤ le_top
    rw [Subgroup.index_top, mul_one] at h0
    have h4 : f H * p ∣ H.index * f H := (mul_dvd_mul_left _ hpc).trans (h2.trans h0)
    rw [mul_comm (H.index)] at h4
    exact Nat.dvd_of_mul_dvd_mul_left (hpos H) h4
  obtain ⟨K, hHK, hK⟩ := exists_over hc H p hdvd
  have hKpos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hlt : K.index < N := by rw [← hN, ← hK]; nlinarith [hp.two_le]
  have h3 : f K ∣ p * f H := by
    have h0 := hdeg H K hHK
    rw [← hK, mul_comm (f K), mul_comm p, mul_assoc] at h0
    exact Nat.dvd_of_mul_dvd_mul_left hKpos h0
  obtain ⟨a, ha⟩ := hmono H K hHK
  have hap : a ∣ p := by
    rw [ha, mul_comm p] at h3
    exact Nat.dvd_of_mul_dvd_mul_left (hpos H) h3
  refine ih K.index hlt K rfl (f H * c) ?_ h2
  rcases (Nat.dvd_prime hp).mp hap with rfl | rfl
  · rw [ha, mul_one]; exact Dvd.intro c rfl
  · rw [ha]; exact mul_dvd_mul_left _ hpc

theorem trl {E₁ E₂ : Type} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    [FiniteDimensional E₁ E₂] (d : ℕ) (M : Matrix (Fin d) (Fin d) E₂) :
    (Matrix.reindexAlgEquiv E₁ E₁ finProdFinEquiv (Matrix.compAlgEquiv (Fin d) (Fin (Module.finrank E₁ E₂)) E₁ E₁ ((Algebra.leftMulMatrix (Module.finBasis E₁ E₂)).mapMatrix M))).trace = Algebra.trace E₁ E₂ M.trace := by
  simp only [Matrix.trace, Algebra.trace_eq_matrix_trace (Module.finBasis E₁ E₂), map_sum]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp [Matrix.coe_reindexAlgEquiv, Matrix.compAlgEquiv_apply, Matrix.sum_apply]
  exact Finset.sum_comm

theorem restr {G : Type} [Group G] [Fintype G] {E₁ E₂ : Type} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    [FiniteDimensional E₁ E₂] (χ : G → E₁) (k : ℕ)
    (hk : k ∈ RealizableMult (algebraMap E₁ E₂ ∘ χ)) : Module.finrank E₁ E₂ * k ∈ RealizableMult χ := by
  obtain ⟨hk0, d, ρ, hρ⟩ := hk
  set n := Module.finrank E₁ E₂ with hn_def
  have hn : 0 < n := Module.finrank_pos
  let ψ : Matrix (Fin d) (Fin d) E₂ →* Matrix (Fin (d*n)) (Fin (d*n)) E₁ :=
    ((Matrix.reindexAlgEquiv E₁ E₁ finProdFinEquiv).toAlgHom.comp
      ((Matrix.compAlgEquiv (Fin d) (Fin n) E₁ E₁).toAlgHom.comp (Algebra.leftMulMatrix (Module.finBasis E₁ E₂)).mapMatrix)).toRingHom.toMonoidHom
  have htr : ∀ M, (ψ M).trace = Algebra.trace E₁ E₂ M.trace := fun M => trl d M
  refine ⟨Nat.mul_pos hn hk0, d*n, ψ.comp ρ, ?_⟩
  have key : ∀ g : G, (ψ (ρ g)).trace * χ g⁻¹ = Algebra.trace E₁ E₂ ((ρ g).trace * (algebraMap E₁ E₂ ∘ χ) g⁻¹) := by
    intro g
    rw [htr, Function.comp_apply, mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_comm]
  simp only [MonoidHom.comp_apply, key]
  rw [← map_sum, hρ, ← map_natCast (algebraMap E₁ E₂), Algebra.trace_algebraMap]
  push_cast; ring

theorem ext {G : Type} [Group G] [Fintype G] {E₁ E₂ : Type} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (χ : G → E₁) : RealizableMult χ ⊆ RealizableMult (algebraMap E₁ E₂ ∘ χ) := by
  rintro k ⟨hk0, d, ρ, hρ⟩
  refine ⟨hk0, d, (algebraMap E₁ E₂).mapMatrix.toMonoidHom.comp ρ, ?_⟩
  have key : ∀ g : G, (((algebraMap E₁ E₂).mapMatrix.toMonoidHom.comp ρ) g).trace * (algebraMap E₁ E₂ ∘ χ) g⁻¹
      = algebraMap E₁ E₂ ((ρ g).trace * χ g⁻¹) := by
    intro g
    simp [Matrix.trace, map_sum]
  simp only [key]
  rw [← map_sum, hρ, map_natCast]

end OMAHelper

theorem OMA.solution : type_of% @OMA.S_mo_330654.main := by
  refine ⟨fun G _ _ E₁ E₂ _ _ _ _ χ => ⟨OMAHelper.ext χ, OMAHelper.restr χ, ?_⟩, ?_⟩
  · intro m₁ m₂ h1 h2 hm₁ hm₂
    have hm1 : m₁ ∈ RealizableMult χ := (h1 m₁).mpr ⟨hm₁, dvd_refl _⟩
    refine ⟨((h2 m₁).mp (OMAHelper.ext χ hm1)).2, ?_⟩
    have hm2 : m₂ ∈ RealizableMult (algebraMap E₁ E₂ ∘ χ) := (h2 m₂).mpr ⟨hm₂, dvd_refl _⟩
    exact ((h1 _).mp (OMAHelper.restr χ m₂ hm2)).2
  · intro K L _ _ _ _ _ hc m hpos htop hmono hdeg m' hm'
    have hidx : ∀ H : Subgroup (L ≃ₐ[K] L),
        Module.finrank K (IntermediateField.fixedField H) = H.index := by
      intro H
      have h1 := Module.finrank_mul_finrank K (IntermediateField.fixedField H) L
      rw [IntermediateField.finrank_fixedField_eq_card, ← IsGalois.card_aut_eq_finrank K L,
        ← Subgroup.card_mul_index H, mul_comm] at h1
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
    obtain ⟨H, hH⟩ := OMAHelper.comb hc (fun H => m (IntermediateField.fixedField H))
      (fun H => hpos _)
      (fun H₁ H₂ h => hmono _ _ (IntermediateField.fixedField_antitone h))
      (fun H₁ H₂ h => by
        have := hdeg _ _ (IntermediateField.fixedField_antitone h)
        rwa [hidx, hidx] at this)
      _ ⊥ rfl m' (by simp [htop]) (by simpa using hm')
    exact ⟨_, hH⟩
