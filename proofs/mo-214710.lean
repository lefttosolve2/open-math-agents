import OMAStatements.S_mo_214710
import Mathlib

namespace OMA.W255

open OMA.S_mo_214710

noncomputable def phi {n : ℕ} {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (ρ : Equiv.Perm (Fin n) →* (M ≃ₗ[K] M)) : (Word n →₀ M) →ₗ[K] M :=
  Finsupp.lsum K (fun w : Word n =>
    if h : Function.Bijective w then ((ρ (Equiv.ofBijective w h)) : M →ₗ[K] M) else 0)

theorem phi_single {n : ℕ} {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (ρ : Equiv.Perm (Fin n) →* (M ≃ₗ[K] M)) (w : Word n) (a : M) :
    phi ρ (Finsupp.single w a) =
      (if h : Function.Bijective w then ((ρ (Equiv.ofBijective w h)) : M →ₗ[K] M) else 0) a := by
  simp [phi]

theorem rel_le {n : ℕ} {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (ρ : Equiv.Perm (Fin n) →* (M ≃ₗ[K] M)) : relations ρ ≤ LinearMap.ker (phi ρ) := by
  unfold relations
  rw [Submodule.span_le]
  rintro z ⟨w, g, a, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, phi_single]
  by_cases hw : Function.Bijective w
  · have hwg : Function.Bijective (w ∘ g) := hw.comp g.bijective
    rw [dif_pos hwg, dif_pos hw, sub_eq_zero]
    have : Equiv.ofBijective (w ∘ g) hwg = Equiv.ofBijective w hw * g := by
      ext x; rfl
    rw [this, map_mul]
    rfl
  · have hwg : ¬ Function.Bijective (w ∘ g) := by
      intro h
      apply hw
      have : w = (w ∘ g) ∘ g.symm := by ext x; simp
      rw [this]; exact h.comp g.symm.bijective
    rw [dif_neg hwg, dif_neg hw]; simp

theorem term_eq {n : ℕ} {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (ρ : Equiv.Perm (Fin n) →* (M ≃ₗ[K] M)) (g : Equiv.Perm (Fin n)) (a : M) :
    term ρ (⇑g) a = term ρ id (ρ g a) := by
  unfold term
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Submodule.mkQ_apply]
  rw [Submodule.Quotient.eq]
  apply Submodule.subset_span
  exact ⟨id, g, a, rfl⟩

end OMA.W255

open OMA.S_mo_214710 OMA.W255 in
theorem OMA.solution : type_of% @OMA.S_mo_214710.main := by
  intro n K M _ _ _ ρ
  refine ⟨term ρ id, ?_, ?_, fun g a => (term_eq ρ g a).symm⟩
  · intro a b hab
    have key : ∀ c : M, ((relations ρ).liftQ (phi ρ) (rel_le ρ)) (term ρ id c) = c := by
      intro c
      unfold term
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Submodule.mkQ_apply,
        Submodule.liftQ_apply, phi_single]
      have hb : Function.Bijective (id : Fin n → Fin n) := Function.bijective_id
      rw [dif_pos hb]
      have : Equiv.ofBijective (id : Fin n → Fin n) hb = 1 := by ext x; rfl
      rw [this, map_one]
      rfl
    rw [← key a, ← key b, hab]
  · apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      unfold multilinearPart
      apply Submodule.subset_span
      refine ⟨1, a, ?_⟩
      rw [term_eq]; simp
    · unfold multilinearPart
      rw [Submodule.span_le]
      rintro _ ⟨g, a, rfl⟩
      rw [term_eq]
      exact ⟨ρ g a, rfl⟩
