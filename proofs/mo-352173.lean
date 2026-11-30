import OMAStatements.S_mo_352173
import Mathlib

open OMA.S_mo_352173

namespace OMA.P352173

/-- `x ↦ e^{k x}` as a one-dimensional representation of the additive reals. -/
noncomputable def ρk (k : ℝ) : Representation ℂ (Multiplicative ℝ) ℂ where
  toFun g := ((Real.exp (k * Multiplicative.toAdd g) : ℝ) : ℂ) • LinearMap.id
  map_one' := by
    ext; simp
  map_mul' a b := by
    ext
    simp [toAdd_mul, mul_add, Real.exp_add, mul_comm]

lemma ρk_apply (k : ℝ) (g : Multiplicative ℝ) (v : ℂ) :
    ρk k g v = ((Real.exp (k * Multiplicative.toAdd g) : ℝ) : ℂ) * v := rfl

noncomputable def obj (k : ℝ) : CRep (Multiplicative ℝ) := { V := ℂ, ρ := ρk k }

lemma irr (ρ : Representation ℂ (Multiplicative ℝ) ℂ) : ρ.IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · have h' := congrArg Subrepresentation.toSubmodule h
    exact (bot_ne_top : (⊥ : Submodule ℂ ℂ) ≠ ⊤) h'
  · rcases Ideal.eq_bot_or_top W.toSubmodule with h | h
    · left; exact Subrepresentation.ext h
    · right; exact Subrepresentation.ext h

lemma isIrrep (k : ℝ) : IsIrrep (obj k) := ⟨inferInstanceAs (FiniteDimensional ℂ ℂ), irr _⟩

/-- The set `U = {x ↦ e^{k x} : k ∈ ℕ}`. -/
def U : Set (CRep (Multiplicative ℝ)) := Set.range fun k : ℕ => obj (k : ℝ)

lemma closed (k l : ℕ) : Iso (tensor (obj k) (obj l))
    (dsum (fun _ : Fin 1 => obj ((k + l : ℕ) : ℝ))) := by
  let e : TensorProduct ℂ ℂ ℂ ≃ₗ[ℂ] DirectSum (Fin 1) (fun _ => ℂ) :=
    (TensorProduct.lid ℂ ℂ).trans (DirectSum.lid ℂ ℂ (Fin 1)).symm
  refine ⟨Representation.Equiv.mk e fun g => ?_⟩
  apply TensorProduct.ext'
  intro (x : ℂ) (y : ℂ)
  show e (TensorProduct.map (ρk k g) (ρk l g) (x ⊗ₜ y)) =
    DirectSum.lmap (fun _ => ρk ((k + l : ℕ) : ℝ) g) (e (x ⊗ₜ y))
  rw [TensorProduct.map_tmul]
  simp only [e, LinearEquiv.trans_apply, TensorProduct.lid_tmul, DirectSum.lid_symm_apply,
    DirectSum.lmap_lof, ρk_apply, smul_eq_mul]
  congr 1
  push_cast
  simp only [add_mul, Complex.exp_add]
  ring

lemma trace_obj (k : ℝ) (g : Multiplicative ℝ) :
    χ (obj k) g = ((Real.exp (k * Multiplicative.toAdd g) : ℝ) : ℂ) := by
  show LinearMap.trace ℂ ℂ (((Real.exp (k * Multiplicative.toAdd g) : ℝ) : ℂ) • LinearMap.id) = _
  rw [map_smul, LinearMap.trace_id, Module.finrank_self]
  simp

end OMA.P352173

open OMA.P352173 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352173.main) := by
  intro h
  have hne : OMA.P352173.U.Nonempty := ⟨obj ((0 : ℕ) : ℝ), 0, rfl⟩
  have hirr : ∀ π ∈ OMA.P352173.U, IsIrrep π := by
    rintro _ ⟨k, rfl⟩; exact isIrrep _
  have hcl : ∀ π ∈ OMA.P352173.U, ∀ μ ∈ OMA.P352173.U, ∃ (m : ℕ) (ν : Fin m → CRep _),
      (∀ i, ν i ∈ OMA.P352173.U) ∧ Iso (tensor π μ) (dsum ν) := by
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    exact ⟨1, fun _ => obj ((k + l : ℕ) : ℝ), fun _ => ⟨k + l, rfl⟩, closed k l⟩
  have hiff := h (Multiplicative ℝ) OMA.P352173.U hne hirr hcl
  -- `U` is proper: `x ↦ e^{-x}` is isomorphic to no member of `U`
  have hprop : ∃ π : CRep (Multiplicative ℝ), IsIrrep π ∧ ∀ σ ∈ OMA.P352173.U, ¬ Iso π σ := by
    refine ⟨obj (-1), isIrrep _, ?_⟩
    rintro _ ⟨k, rfl⟩ ⟨f⟩
    let F : ℂ ≃ₗ[ℂ] ℂ := f.toLinearEquiv
    have h1 : F (ρk (-1) (Multiplicative.ofAdd (1 : ℝ)) 1) =
        ρk (k : ℝ) (Multiplicative.ofAdd (1 : ℝ)) (F 1) :=
      congrArg (fun L => L (1 : ℂ)) (f.toIntertwiningMap.isIntertwining' (Multiplicative.ofAdd 1))
    have hinj : F 1 ≠ 0 := by
      intro h0
      exact one_ne_zero (F.injective (h0.trans (map_zero F).symm))
    rw [ρk_apply, ρk_apply, mul_one, show ((Real.exp (-1 * Multiplicative.toAdd
      (Multiplicative.ofAdd (1 : ℝ))) : ℝ) : ℂ) = ((Real.exp (-1 * Multiplicative.toAdd
      (Multiplicative.ofAdd (1 : ℝ))) : ℝ) : ℂ) • (1 : ℂ) by simp, map_smul, smul_eq_mul] at h1
    have h2 := mul_right_cancel₀ hinj h1
    have h3 : Real.exp (-1 * Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℝ))) =
        Real.exp ((k : ℝ) * Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℝ))) := by
      exact_mod_cast h2
    rw [Real.exp_eq_exp] at h3
    simp only [toAdd_ofAdd, mul_one] at h3
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  obtain ⟨g, hg, hχ⟩ := hiff.mp hprop
  have := hχ (obj ((1 : ℕ) : ℝ)) ⟨1, rfl⟩
  rw [trace_obj, trace_obj] at this
  simp only [toAdd_one, mul_zero, Real.exp_zero] at this
  have h2 : Real.exp (((1 : ℕ) : ℝ) * Multiplicative.toAdd g) = 1 := by exact_mod_cast this
  rw [Real.exp_eq_one_iff] at h2
  apply hg
  have : Multiplicative.toAdd g = 0 := by simpa using h2
  exact this
