import OMAStatements.S_mo_273084
import Mathlib

open OMA.S_mo_273084

private theorem extendInv {Γ : Type*} [Group Γ] {n : ℕ} {ρ : Γ →* GenLin n}
    {W : Submodule ℂ (V n)} (h : Invariant (Set.range ρ) W) : Invariant {g | InClosure ρ g} W := by
  classical
  intro g hg v hv
  by_contra hh
  obtain ⟨f, hne, hf⟩ := Submodule.exists_le_ker_of_notMem hh
  let l : Module.Dual ℂ (E n) := f.comp (LinearMap.applyₗ v)
  have H := hg (MvPolynomial.X l) (by
    intro γ
    simpa [l] using (show f ((ρ γ : E n) v) = 0 from hf (h _ ⟨γ,rfl⟩ v hv)))
  exact hne (by simpa [l] using H)

private def fixed {n : ℕ} (N : Subgroup (GenLin n)) : Submodule ℂ (V n) where
  carrier := {v | ∀ u ∈ N, (u : E n) v = v}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy u hu; simp [hx u hu, hy u hu]
  smul_mem' := by intro a x hx u hu; simp [hx u hu]

theorem OMA.solution : type_of% @OMA.S_mo_273084.main := by
  intro Γ _ n ρ hss N hN hn hu
  classical
  have img (γ : Γ) : InClosure ρ (ρ γ) := fun _ h => h γ
  have hfix : Invariant (Set.range ρ) (fixed N) := by
    rintro _ ⟨γ,rfl⟩ v hv u hu
    have hcon := hn _ (img γ⁻¹) u hu
    rw [map_inv, inv_inv] at hcon
    have eq := hv _ hcon
    have eq' := congrArg (fun w => (ρ γ : E n) w) eq
    change (((ρ γ * ((ρ γ)⁻¹ * u * ρ γ) : GenLin n) : E n) v) = _ at eq'
    simpa [← mul_assoc] using eq'
  obtain ⟨U, hc, hU⟩ := hss _ hfix
  have hUN := extendInv hU
  obtain ⟨r,F,h0,hr,_,hF⟩ := hu
  have vanish (i : ℕ) : ∀ v ∈ U, v ∈ F i → v = 0 := by
    induction i with
    | zero => simpa [h0]
    | succ i ih =>
      intro v hv hvi
      have fixedv : v ∈ fixed N := by
        intro u hu
        apply sub_eq_zero.mp
        exact ih _ (U.sub_mem (hUN u (hN u hu) v hv) hv) (hF i u hu v hvi)
      exact Submodule.disjoint_def.mp hc.disjoint v fixedv hv
  have Ub : U = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    exact vanish r v hv (by rw [hr]; trivial)
  have ht : fixed N = ⊤ := by simpa [Ub] using hc.sup_eq_top
  apply le_antisymm _ bot_le
  intro u h
  rw [Subgroup.mem_bot]
  apply Units.ext
  apply LinearMap.ext
  intro v
  have hv : v ∈ fixed N := by rw [ht]; trivial
  exact hv u h
