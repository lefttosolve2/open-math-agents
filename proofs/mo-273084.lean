import OMAStatements.S_mo_273084
import Mathlib

open OMA.S_mo_273084

theorem OMA.solution : type_of% @OMA.S_mo_273084.main := by
  intro Γ _ n ρ hss N hN hnorm huni
  let W : Submodule ℂ (V n) :=
    { carrier := {v | ∀ u ∈ N, ((u : GenLin n) : E n) v = v}
      add_mem' := by
        intro a b ha hb u hu
        rw [map_add, ha u hu, hb u hu]
      zero_mem' := by
        intro u hu
        exact map_zero _
      smul_mem' := by
        intro c a ha u hu
        rw [map_smul, ha u hu] }
  have hWmem : ∀ v, v ∈ W ↔ ∀ u ∈ N, ((u : GenLin n) : E n) v = v := fun v => Iff.rfl
  have hrange : ∀ γ, InClosure ρ (ρ γ) := fun γ p hp => hp γ
  have hWinv : Invariant (Set.range ρ) W := by
    rintro g ⟨γ, rfl⟩ v hv
    refine (hWmem _).2 ?_
    intro u hu
    obtain ⟨w, hwN, hwe⟩ : ∃ w ∈ N, ρ γ * w = u * ρ γ :=
      ⟨_, hnorm _ (hrange γ⁻¹) u hu, by rw [map_inv]; group⟩
    have h1 := (hWmem v).1 hv w hwN
    have h3 := congrArg (fun x : GenLin n => ((x : E n) v)) hwe
    simp only [Units.val_mul, Module.End.mul_apply] at h3
    rw [h1] at h3
    exact h3.symm
  obtain ⟨U, hWU, hUinv⟩ := hss W hWinv
  have hUcl : ∀ g : GenLin n, InClosure ρ g → ∀ v ∈ U, (g : E n) v ∈ U := by
    intro g hg v hv
    by_contra hgv
    obtain ⟨φ, hφ1, hφ2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hgv inferInstance
    have hφU : ∀ x ∈ U, φ x = 0 := fun x hx =>
      (Submodule.eq_bot_iff _).1 hφ2 _ (Submodule.mem_map_of_mem hx)
    let l : Module.Dual ℂ (E n) := φ.comp (LinearMap.applyₗ v)
    have h4 := hg (MvPolynomial.X l) (by
      intro γ
      simp only [MvPolynomial.eval_X]
      exact hφU _ (hUinv _ ⟨γ, rfl⟩ v hv))
    simp only [MvPolynomial.eval_X] at h4
    exact hφ1 h4
  have hUbot : U = ⊥ := by
    by_contra hU
    obtain ⟨r, F, hF0, hFr, hmono, hact⟩ := huni
    have hex : ∃ i, F i ⊓ U ≠ ⊥ := ⟨r, by rw [hFr, top_inf_eq]; exact hU⟩
    classical
    have hmin := @Nat.find_min _ _ hex
    have hspec := Nat.find_spec hex
    rcases hi : Nat.find hex with _ | i
    · rw [hi, hF0, bot_inf_eq] at hspec
      exact hspec rfl
    · rw [hi] at hspec
      have hprev : F i ⊓ U = ⊥ := by
        by_contra hne
        exact hmin (m := i) (by omega) hne
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hspec
      have hvF := (Submodule.mem_inf.1 hv).1
      have hvU := (Submodule.mem_inf.1 hv).2
      have hvW : v ∈ W := by
        refine (hWmem v).2 ?_
        intro u hu
        have h1 : (u : E n) v - v ∈ F i ⊓ U :=
          Submodule.mem_inf.2 ⟨hact i u hu v hvF, U.sub_mem (hUcl u (hN u hu) v hvU) hvU⟩
        rw [hprev, Submodule.mem_bot, sub_eq_zero] at h1
        exact h1
      have h5 : v ∈ W ⊓ U := Submodule.mem_inf.2 ⟨hvW, hvU⟩
      rw [hWU.inf_eq_bot, Submodule.mem_bot] at h5
      exact hv0 h5
  have hWtop : W = ⊤ := by
    have h6 := hWU.sup_eq_top
    rw [hUbot, sup_bot_eq] at h6
    exact h6
  rw [Subgroup.eq_bot_iff_forall]
  intro u hu
  apply Units.ext
  apply LinearMap.ext
  intro v
  have hv : v ∈ W := by rw [hWtop]; exact Submodule.mem_top
  have h7 := (hWmem v).1 hv u hu
  simpa using h7
