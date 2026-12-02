import OMAStatements.S_mo_352173
import Mathlib

namespace W236_352173
open OMA.S_mo_352173

abbrev G := Multiplicative ℤ

noncomputable def ρ0 (u : ℂˣ) : Representation ℂ G ℂ :=
       { toFun := fun g => ((u ^ (Multiplicative.toAdd g) : ℂˣ) : ℂ) • LinearMap.id
         map_one' := by ext; simp
         map_mul' := by
           intro a b; ext
           simp [zpow_add, mul_comm] }

lemma ρ0_apply (u : ℂˣ) (g : G) (x : ℂ) :
    ρ0 u g x = ((u ^ (Multiplicative.toAdd g) : ℂˣ) : ℂ) * x := rfl

noncomputable def rep (u : ℂˣ) : CRep G where
  V := ℂ
  ρ := ρ0 u

lemma rep_apply (u : ℂˣ) (g : G) (x : ℂ) :
    (rep u).ρ g x = ((u ^ (Multiplicative.toAdd g) : ℂˣ) : ℂ) * x := rfl

lemma irr (u : ℂˣ) : IsIrrep (rep u) := by
  refine ⟨(inferInstance : FiniteDimensional ℂ ℂ), ?_⟩
  show IsSimpleOrder (Subrepresentation (rep u).ρ)
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro h
    have := congrArg Subrepresentation.toSubmodule h
    exact (bot_ne_top (α := Submodule ℂ ℂ)) this
  · intro S
    have h0 : ∀ T : Submodule ℂ ℂ, T = ⊥ ∨ T = ⊤ := fun T => eq_bot_or_eq_top (α := Ideal ℂ) T
    rcases h0 S.toSubmodule with h | h
    · left; exact Subrepresentation.ext h
    · right; exact Subrepresentation.ext h

lemma chi_rep (u : ℂˣ) (g : G) : χ (rep u) g = ((u ^ (Multiplicative.toAdd g) : ℂˣ) : ℂ) := by
  show LinearMap.trace ℂ ℂ (((u ^ (Multiplicative.toAdd g) : ℂˣ) : ℂ) • LinearMap.id) = _
  simp

lemma iso_coef {u v : ℂˣ} (h : Iso (rep u) (rep v)) : (u : ℂ) = v := by
  obtain ⟨e⟩ := h
  have h1 := LinearMap.congr_fun (e.isIntertwining' (Multiplicative.ofAdd 1)) (1 : ℂ)
  let f : ℂ →ₗ[ℂ] ℂ := e.toLinearEquiv.toLinearMap
  change f (((u ^ (1 : ℤ) : ℂˣ) : ℂ) * 1) = ((v ^ (1 : ℤ) : ℂˣ) : ℂ) * f 1 at h1
  simp only [zpow_one] at h1
  have hf1 : f 1 ≠ 0 := by
    intro h0
    let g : ℂ ≃ₗ[ℂ] ℂ := e.toLinearEquiv
    have : g (1 : ℂ) = g 0 := by
      rw [map_zero]; exact h0
    exact one_ne_zero (g.injective this)
  have hx : f ((u : ℂ) * 1) = (u : ℂ) * f 1 := by
    have := f.map_smul (u : ℂ) 1
    simpa using this
  rw [hx] at h1
  exact mul_right_cancel₀ hf1 h1

noncomputable def E : TensorProduct ℂ ℂ ℂ ≃ₗ[ℂ] DirectSum (Fin 1) (fun _ => ℂ) :=
  (TensorProduct.lid ℂ ℂ).trans (DirectSum.lid ℂ ℂ (Fin 1)).symm

lemma key (u v : ℂˣ) (g : G) (x y : ℂ) :
    E (TensorProduct.map (ρ0 u g) (ρ0 v g) (x ⊗ₜ y)) =
      DirectSum.lmap (fun _ => ρ0 (u*v) g) (E (x ⊗ₜ y)) := by
  simp only [E, TensorProduct.map_tmul, LinearEquiv.trans_apply, DirectSum.lid_symm_apply,
    TensorProduct.lid_tmul, DirectSum.lmap_lof, ρ0_apply, smul_eq_mul, Units.val_mul, mul_zpow]
  congr 1
  push_cast
  ring

lemma clos (u v : ℂˣ) : Iso (tensor (rep u) (rep v)) (dsum (fun _ : Fin 1 => rep (u * v))) := by
  refine ⟨Representation.Equiv.mk E ?_⟩
  intro g
  apply TensorProduct.ext'
  intro x y
  exact key u v g x y

end W236_352173

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352173.main) := by
  intro h
  let two : ℂˣ := Units.mk0 2 two_ne_zero
  have htwo : ∀ n : ℤ, ((two ^ n : ℂˣ) : ℂ) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by
    intro n; push_cast [two, Units.val_zpow_eq_zpow_val]; rfl
  let U : Set (OMA.S_mo_352173.CRep W236_352173.G) :=
    Set.range (fun n : ℤ => W236_352173.rep (two ^ n))
  have hmain := h W236_352173.G U ⟨_, ⟨0, rfl⟩⟩
    (by rintro _ ⟨n, rfl⟩; exact W236_352173.irr _)
    (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨1, fun _ => W236_352173.rep (two ^ a * two ^ b),
        fun _ => ⟨a + b, by simp only [zpow_add]⟩, W236_352173.clos _ _⟩)
  have hL : ∃ π : OMA.S_mo_352173.CRep W236_352173.G, OMA.S_mo_352173.IsIrrep π ∧
      ∀ σ ∈ U, ¬ OMA.S_mo_352173.Iso π σ := by
    refine ⟨W236_352173.rep (-1), W236_352173.irr _, ?_⟩
    rintro _ ⟨n, rfl⟩ hiso
    have h1 := W236_352173.iso_coef hiso
    rw [htwo] at h1
    have h2 := congrArg Complex.re h1
    simp only [Units.val_neg, Units.val_one, Complex.neg_re, Complex.one_re,
      Complex.ofReal_re] at h2
    have : (0 : ℝ) < 2 ^ n := zpow_pos (by norm_num) n
    linarith
  obtain ⟨g, hg1, hg⟩ := hmain.mp hL
  have h3 := hg (W236_352173.rep two) ⟨1, by simp⟩
  rw [W236_352173.chi_rep, W236_352173.chi_rep, htwo, htwo] at h3
  have h4 : (2 : ℝ) ^ (Multiplicative.toAdd g) = 2 ^ (Multiplicative.toAdd (1 : W236_352173.G)) :=
    Complex.ofReal_injective h3
  have h5 := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h4
  exact hg1 (by simpa using h5)
