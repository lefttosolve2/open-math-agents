import OMAStatements.S_mo_273084

-- Problem: Monodromy group from semisimple local system is reductive
-- Upstream: formal-conjectures statements/mo-273084.lean:0 (declaration OMA.S_mo_273084.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_273084

private lemma invariant_inClosure {n : ℕ} {Γ : Type*} [Group Γ] (ρ : Γ →* GenLin n)
    (W : Submodule ℂ (V n)) (hW : Invariant (Set.range ρ) W) :
    ∀ g, InClosure ρ g → ∀ v ∈ W, (g : E n) v ∈ W := by
  intro g hg v hv
  by_contra hnot
  obtain ⟨W', hcompl⟩ := exists_isCompl W
  let p : V n →ₗ[ℂ] W' := W'.projectionOnto W hcompl.symm
  have hp_zero : ∀ w ∈ W, p w = 0 := fun w hw =>
    Submodule.projectionOnto_apply_right hcompl.symm ⟨w, hw⟩
  have hmem_sup : (g : E n) v ∈ W ⊔ W' := by
    rw [hcompl.sup_eq_top]
    trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem_sup
  have hpw : p ((g : E n) v) = ⟨b, hb⟩ := by
    rw [← hab, map_add, hp_zero a ha, zero_add]
    exact Submodule.projectionOnto_apply_left hcompl.symm ⟨b, hb⟩
  have hb_ne : b ≠ 0 := by
    intro hb0
    apply hnot
    rw [← hab, hb0, add_zero]
    exact ha
  have hi_ex : ∃ i : Fin n, b i ≠ 0 := by
    by_contra hall
    apply hb_ne
    funext i
    by_contra hi
    exact hall ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hi_ex
  let φ : Module.Dual ℂ (V n) := (LinearMap.proj i).comp (W'.subtype.comp p)
  let L : Module.Dual ℂ (E n) :=
    { toFun := fun T => φ (T v)
      map_add' := fun T1 T2 => by simp
      map_smul' := fun c T => by simp }
  have hvan : ∀ γ, MvPolynomial.eval (fun l => l (ρ γ : E n)) (MvPolynomial.X L) = 0 := by
    intro γ
    rw [MvPolynomial.eval_X]
    change φ ((ρ γ : E n) v) = 0
    have hinv : (ρ γ : E n) v ∈ W := hW (ρ γ) ⟨γ, rfl⟩ v hv
    change (W'.subtype (p ((ρ γ : E n) v))) i = 0
    rw [hp_zero _ hinv]
    simp
  have hzero : MvPolynomial.eval (fun l => l (g : E n)) (MvPolynomial.X L) = 0 :=
    hg (MvPolynomial.X L) hvan
  rw [MvPolynomial.eval_X] at hzero
  change (W'.subtype (p ((g : E n) v))) i = 0 at hzero
  rw [hpw] at hzero
  exact hi hzero

theorem OMA.solution : type_of% @OMA.S_mo_273084.main := by
  intro Γ _ n ρ hss N hNcl hNnorm hNunip
  let fix : Submodule ℂ (V n) :=
    { carrier := {v : V n | ∀ u ∈ N, (u : E n) v = v}
      add_mem' := fun {x y} hx hy u hu => by rw [map_add, hx u hu, hy u hu]
      zero_mem' := fun u _ => map_zero _
      smul_mem' := fun c {x} hx u hu => by rw [map_smul, hx u hu] }
  have hfix_inv : Invariant (Set.range ρ) fix := by
    rintro _ ⟨γ, rfl⟩ v hv u hu
    have hcl_inv : InClosure ρ (ρ γ⁻¹) := fun p hp => hp γ⁻¹
    have hconj : ρ γ⁻¹ * u * (ρ γ⁻¹)⁻¹ ∈ N := hNnorm (ρ γ⁻¹) hcl_inv u hu
    have hv' : ((ρ γ⁻¹ * u * (ρ γ⁻¹)⁻¹ : GenLin n) : E n) v = v := hv _ hconj
    have hstep : ((ρ γ * (ρ γ⁻¹ * u * (ρ γ⁻¹)⁻¹) : GenLin n) : E n) v = (ρ γ : E n) v := by
      rw [Units.val_mul, Module.End.mul_apply, hv']
    have hgrp : ρ γ * (ρ γ⁻¹ * u * (ρ γ⁻¹)⁻¹) = u * ρ γ := by
      rw [map_inv, inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [hgrp, Units.val_mul, Module.End.mul_apply] at hstep
    exact hstep
  obtain ⟨U, hcompl, hUinv⟩ := hss fix hfix_inv
  have hU_N : ∀ u ∈ N, ∀ v ∈ U, (u : E n) v ∈ U := fun u hu =>
    invariant_inClosure ρ U hUinv u (hNcl u hu)
  obtain ⟨r, F, hF0, hFr, _, hFstep⟩ := hNunip
  have hUF : ∀ k, U ⊓ F k = ⊥ := by
    intro k
    induction k with
    | zero => rw [hF0, inf_bot_eq]
    | succ k ih =>
      rw [eq_bot_iff]
      intro v hv
      have hvU : v ∈ U := hv.1
      have hvF : v ∈ F (k + 1) := hv.2
      have hv_fix : v ∈ fix := by
        intro u hu
        have hsub_U : (u : E n) v - v ∈ U := U.sub_mem (hU_N u hu v hvU) hvU
        have hsub_F : (u : E n) v - v ∈ F k := hFstep k u hu v hvF
        have hsub_bot : (u : E n) v - v ∈ U ⊓ F k := ⟨hsub_U, hsub_F⟩
        rw [ih, Submodule.mem_bot] at hsub_bot
        exact sub_eq_zero.mp hsub_bot
      have hv_both : v ∈ fix ⊓ U := ⟨hv_fix, hvU⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hv_both
      exact hv_both
  have hU_bot : U = ⊥ := by
    have := hUF r
    rwa [hFr, inf_top_eq] at this
  have hfix_top : fix = ⊤ := by
    have h := hcompl.sup_eq_top
    rwa [hU_bot, sup_bot_eq] at h
  rw [eq_bot_iff]
  intro u hu
  rw [Subgroup.mem_bot]
  apply Units.ext
  apply LinearMap.ext
  intro v
  have hv : v ∈ fix := by rw [hfix_top]; trivial
  exact hv u hu
