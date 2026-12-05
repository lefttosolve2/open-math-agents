import OMAStatements.S_mo_251956
import Mathlib
open OMA.S_mo_251956
namespace OMAAux_S_mo_251956

theorem main_aux :
    ∀ (n : ℕ), 0 < n → ∀ (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)), Finite G →
      (∀ a ∈ G, ∀ b ∈ G, a * b = b * a) →
      (∀ A ∈ G, A ≠ 1 → IsUnit ((A : Matrix (Fin n) (Fin n) ℂ) - 1)) →
      IsCyclic G  := by
  intro n hn G hfin hcomm hfree
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let T : G → Module.End ℂ (Fin n → ℂ) := fun g =>
    Matrix.toLin' ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  have hTmul : ∀ g h : G, T (g * h) = T g * T h := by
    intro g h
    simp only [T, Subgroup.coe_mul, Units.val_mul, Matrix.toLin'_mul]
    rfl
  have hTcomm : ∀ (g h : G) (v : Fin n → ℂ), T g (T h v) = T h (T g v) := by
    intro g h v
    have e : g * h = h * g := Subtype.ext (hcomm _ g.2 _ h.2)
    have := congrArg (fun f : Module.End ℂ (Fin n → ℂ) => f v) ((hTmul g h).symm.trans (e ▸ hTmul h g))
    exact this
  set P : Submodule ℂ (Fin n → ℂ) → Prop := fun V => V ≠ ⊥ ∧ ∀ g, ∀ v ∈ V, T g v ∈ V with hP
  have hex : ∃ d : ℕ, ∃ V, P V ∧ Module.finrank ℂ V = d := by
    refine ⟨_, ⊤, ⟨?_, fun _ _ _ => Submodule.mem_top⟩, rfl⟩
    exact top_ne_bot
  classical
  obtain ⟨V, hV, hVd⟩ := Nat.find_spec hex
  have hmin : ∀ W : Submodule ℂ (Fin n → ℂ), P W → W ≤ V → W = V := by
    intro W hW hle
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [hVd]
    exact Nat.find_min' hex ⟨W, hW, rfl⟩
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.2 hV.1
  have hscalar : ∀ g : G, ∃ c : ℂ, ∀ v ∈ V, T g v = c • v := by
    intro g
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((T g).restrict (hV.2 g))
    obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
    refine ⟨c, ?_⟩
    set W : Submodule ℂ (Fin n → ℂ) := V ⊓ Module.End.eigenspace (T g) c with hW
    have hWP : P W := by
      constructor
      · intro h0
        have h1 : (w : Fin n → ℂ) ∈ W := by
          refine ⟨w.2, Module.End.mem_eigenspace_iff.2 ?_⟩
          exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hw.1)
        rw [h0, Submodule.mem_bot] at h1
        exact hw.2 (Subtype.ext h1)
      · intro k v hv
        refine ⟨hV.2 k v hv.1, Module.End.mem_eigenspace_iff.2 ?_⟩
        rw [hTcomm, Module.End.mem_eigenspace_iff.1 hv.2, map_smul]
    have := hmin W hWP inf_le_left
    intro v hv
    rw [← this] at hv
    exact Module.End.mem_eigenspace_iff.1 hv.2
  choose χ hχ using hscalar
  obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV.1
  have huniq : ∀ a b : ℂ, a • v = b • v → a = b := fun a b h => smul_left_injective ℂ hv0 h
  have hT1 : T 1 v = v := by simp [T]
  let φ : G →* ℂ :=
    { toFun := χ
      map_one' := huniq _ _ (by rw [← hχ 1 v hvV, hT1, one_smul])
      map_mul' := fun g h => huniq _ _ (by
        rw [← hχ (g * h) v hvV, hTmul, Module.End.mul_apply, hχ h v hvV, map_smul, hχ g v hvV,
          smul_smul, mul_comm]) }
  have hinj : Function.Injective φ := by
    intro g h e
    have hker : ∀ k : G, φ k = 1 → k = 1 := by
      intro k hk
      by_contra hne
      have hk' : (k : Matrix.GeneralLinearGroup (Fin n) ℂ) ≠ 1 := fun h => hne (Subtype.ext h)
      obtain ⟨u, hu⟩ := hfree _ k.2 hk'
      have hAv : T k v = v := by
        rw [hχ k v hvV]
        change φ k • v = v
        rw [hk, one_smul]
      have h0 : (u : Matrix (Fin n) (Fin n) ℂ).mulVec v = 0 := by
        rw [hu, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
        exact hAv
      have : v = 0 := by
        have h2 := congrArg (fun w => ((u⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ).mulVec w) h0
        simpa [Matrix.mulVec_mulVec] using h2
      exact hv0 this
    have h1 : φ (g * h⁻¹) = 1 := by
      rw [map_mul, e, ← map_mul, mul_inv_cancel, map_one]
    exact mul_inv_eq_one.1 (hker _ h1)
  exact isCyclic_of_subgroup_isDomain φ hinj
end OMAAux_S_mo_251956

theorem OMA.solution : type_of% @OMA.S_mo_251956.main := by exact @OMAAux_S_mo_251956.main_aux
