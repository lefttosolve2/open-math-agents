import OMAStatements.S_mo_251956
import Mathlib
namespace OMA.X_mo_251956

theorem common_eig {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] (F : Set (Module.End ℂ V)) (hc : ∀ f ∈ F, ∀ g ∈ F, f * g = g * f) :
    ∃ v : V, v ≠ 0 ∧ ∀ f ∈ F, ∃ μ : ℂ, f v = μ • v := by
  classical
  let P : Submodule ℂ V → Prop := fun W => W ≠ ⊥ ∧ ∀ f ∈ F, ∀ w ∈ W, f w ∈ W
  have hex : ∃ d, ∃ W, P W ∧ Module.finrank ℂ W = d :=
    ⟨_, ⊤, ⟨top_ne_bot, fun _ _ _ _ => Submodule.mem_top⟩, rfl⟩
  obtain ⟨W, ⟨hW0, hWinv⟩, hWd⟩ := Nat.find_spec hex
  have hmin : ∀ W', P W' → Module.finrank ℂ W ≤ Module.finrank ℂ W' := fun W' hW' =>
    hWd ▸ Nat.find_min' hex ⟨W', hW', rfl⟩
  have hscalar : ∀ f ∈ F, ∃ μ : ℂ, ∀ w ∈ W, f w = μ • w := by
    intro f hf
    haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW0
    let fW : Module.End ℂ W := f.restrict (hWinv f hf)
    obtain ⟨μ, hμ⟩ : ∃ c, Module.End.HasEigenvalue fW c := Module.End.exists_eigenvalue fW
    obtain ⟨⟨w0, hw0W⟩, hw0⟩ := hμ.exists_hasEigenvector
    have hfw0 : f w0 = μ • w0 := by
      have := Module.End.mem_eigenspace_iff.mp hw0.1
      exact congrArg Subtype.val this
    have hw0ne : w0 ≠ 0 := fun h => hw0.2 (Subtype.ext h)
    let E : Submodule ℂ V := W ⊓ LinearMap.ker (f - μ • LinearMap.id)
    have hmemE : ∀ w, w ∈ E ↔ w ∈ W ∧ f w = μ • w := by
      intro w
      simp only [E, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    have hE : P E := by
      refine ⟨fun h => hw0ne ?_, fun g hg w hw => ?_⟩
      · have : w0 ∈ E := (hmemE w0).mpr ⟨hw0W, hfw0⟩
        rw [h] at this
        exact (Submodule.mem_bot ℂ).mp this
      · rw [hmemE] at hw ⊢
        refine ⟨hWinv g hg w hw.1, ?_⟩
        have h1 : f (g w) = g (f w) := by
          rw [← Module.End.mul_apply, hc f hf g hg, Module.End.mul_apply]
        rw [h1, hw.2, map_smul]
    have hle : E ≤ W := inf_le_left
    have hEq : E = W := Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle) (hmin E hE))
    refine ⟨μ, fun w hw => ?_⟩
    have : w ∈ E := hEq ▸ hw
    exact ((hmemE w).mp this).2
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  refine ⟨w, hw0, fun f hf => ?_⟩
  obtain ⟨μ, h⟩ := hscalar f hf
  exact ⟨μ, h w hw⟩

end OMA.X_mo_251956

open OMA.X_mo_251956 in
theorem OMA.solution : type_of% @OMA.S_mo_251956.main := by
  intro n hn G hfin hcomm hfree
  classical
  haveI : Nontrivial (Fin n → ℂ) := by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  let F : Set (Module.End ℂ (Fin n → ℂ)) :=
    {f | ∃ a ∈ G, f = Matrix.toLin' ((a : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)}
  obtain ⟨v, hv0, hv⟩ := common_eig F (by
    rintro f ⟨a, ha, rfl⟩ g ⟨b, hb, rfl⟩
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul,
      ← Units.val_mul, ← Units.val_mul, hcomm a ha b hb])
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  have heig : ∀ a : G, ∃ μ : ℂ,
      ((a : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).mulVec v = μ • v := by
    intro a
    obtain ⟨μ, hμ⟩ := hv _ ⟨a, a.2, rfl⟩
    exact ⟨μ, by rw [← Matrix.toLin'_apply]; exact hμ⟩
  let mat : G → Matrix (Fin n) (Fin n) ℂ := fun a =>
    ((a : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  let c : G → ℂ := fun a => Classical.choose (heig a)
  have hc : ∀ a, (mat a).mulVec v = c a • v := fun a => Classical.choose_spec (heig a)
  have hcancel : ∀ x y : ℂ, x • v = y • v → x = y := by
    intro x y h
    have := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hi this
  let χ : G →* ℂ :=
    { toFun := c
      map_one' := by
        apply hcancel
        rw [← hc, one_smul]
        exact Matrix.one_mulVec v
      map_mul' := by
        intro a b
        apply hcancel
        rw [← hc]
        change (mat a * mat b).mulVec v = _
        rw [← Matrix.mulVec_mulVec, hc b, Matrix.mulVec_smul, hc a, smul_smul, mul_comm] }
  apply isCyclic_of_injective_ringHom χ
  rw [injective_iff_map_eq_one]
  intro a ha
  by_contra hne
  have ha1 : (a : Matrix.GeneralLinearGroup (Fin n) ℂ) ≠ 1 := fun h => hne (Subtype.ext h)
  obtain ⟨u, hu⟩ := hfree _ a.2 ha1
  have hfix : (mat a).mulVec v = v := by
    rw [hc a]
    have : c a = 1 := ha
    rw [this, one_smul]
  have hzero : (mat a - 1).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, hfix, Matrix.one_mulVec, sub_self]
  apply hv0
  calc v = (u⁻¹.val * u.val).mulVec v := by
        rw [Units.inv_mul, Matrix.one_mulVec]
    _ = u⁻¹.val.mulVec (u.val.mulVec v) := by
        rw [Matrix.mulVec_mulVec]
    _ = 0 := by
        rw [hu]
        exact (congrArg _ hzero).trans (Matrix.mulVec_zero _)
