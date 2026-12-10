import OMAStatements.S_mo_431140
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Algebra.Field.ZMod

namespace OMA.P_mo_431140

open OMA.S_mo_431140
open scoped TensorProduct

/-! ## Part 1: Universal Duality Retraction -/

private theorem part1_proof : part1_dual_eval_retract := by
  intro R M _ _ _
  ext φ m
  rfl

/-! ## Helpers for Part 2: `TensorPower` Multiplicativity & Reflexivity of f.g. Projective Modules -/

private noncomputable def tensorPowerSuccEquiv
    (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (p : ℕ) :
    TensorPower R (p + 1) M ≃ₗ[R] (TensorPower R p M ⊗[R] M) :=
  (TensorPower.mulEquiv (R := R) (M := M) (n := p) (m := 1)).symm.trans
    (TensorProduct.congr (LinearEquiv.refl R _) (PiTensorProduct.subsingletonEquiv (0 : Fin 1)))

private noncomputable def tensorPowerMulEquiv
    (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (p : ℕ) :
    ∀ q : ℕ, TensorPower R q (TensorPower R p M) ≃ₗ[R] TensorPower R (p * q) M
  | 0 =>
      (TensorPower.algebraMap₀ (R := R) (M := TensorPower R p M)).symm.trans
        (TensorPower.algebraMap₀ (R := R) (M := M))
  | q + 1 =>
      (tensorPowerSuccEquiv R (TensorPower R p M) q).trans
        ((TensorProduct.congr (tensorPowerMulEquiv R M p q) (LinearEquiv.refl R _)).trans
          ((TensorPower.mulEquiv (R := R) (M := M) (n := p * q) (m := p)).trans
            (TensorPower.cast R M (by ring))))

private theorem fg_projective_retract_fin
    {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ∃ (m : ℕ) (α : (Fin m → R) →ₗ[R] M) (β : M →ₗ[R] (Fin m → R)),
      α.comp β = LinearMap.id := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let α : (Fin (Fintype.card s) → R) →ₗ[R] M :=
    { toFun := fun v => ∑ i : Fin (Fintype.card s), v i • (e i : M)
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hα_surj : Function.Surjective α := by
    intro x
    have hx : x ∈ Submodule.span R (s : Set M) := by rw [hs]; trivial
    rw [Finsupp.mem_span_iff_linearCombination] at hx
    rcases hx with ⟨c, rfl⟩
    refine ⟨fun i => c (e i), ?_⟩
    change ∑ i : Fin (Fintype.card s), c (e i) • (e i : M) = Finsupp.linearCombination R Subtype.val c
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    · exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    · intro _; exact zero_smul R _
  obtain ⟨β, hβ⟩ := Module.projective_lifting_property α LinearMap.id hα_surj
  exact ⟨Fintype.card s, α, β, hβ⟩

private noncomputable def finEvalEquiv (R : Type) [CommRing R] (m : ℕ) :
    (Fin m → R) ≃ₗ[R] Module.Dual R (Module.Dual R (Fin m → R)) :=
  Module.evalEquiv R (Fin m → R)

private theorem fg_projective_eval_bijective
    {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    Function.Bijective (Module.Dual.eval R M) := by
  rcases fg_projective_retract_fin (R := R) (M := M) with ⟨m, α, β, hαβ⟩
  have hcomp_dd : α.dualMap.dualMap.comp β.dualMap.dualMap = LinearMap.id := by
    ext Φ φ
    change Φ (β.dualMap (α.dualMap φ)) = Φ φ
    congr 1
    ext x
    change φ (α (β x)) = φ x
    rw [show α (β x) = x from LinearMap.congr_fun hαβ x]
  have hnat_α : ∀ v : Fin m → R,
      Module.Dual.eval R M (α v) = α.dualMap.dualMap (Module.Dual.eval R (Fin m → R) v) := by
    intro v; ext φ; rfl
  have hnat_β : ∀ x : M,
      β.dualMap.dualMap (Module.Dual.eval R M x) = Module.Dual.eval R (Fin m → R) (β x) := by
    intro x; ext φ; rfl
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have h1 : Module.Dual.eval R (Fin m → R) (β x) = Module.Dual.eval R (Fin m → R) (β y) := by
      rw [← hnat_β x, ← hnat_β y, hxy]
    have h2 : β x = β y := (finEvalEquiv R m).injective h1
    calc x = α (β x) := (LinearMap.congr_fun hαβ x).symm
      _ = α (β y) := by rw [h2]
      _ = y := LinearMap.congr_fun hαβ y
  · intro Φ
    let v : Fin m → R := (finEvalEquiv R m).symm (β.dualMap.dualMap Φ)
    refine ⟨α v, ?_⟩
    rw [hnat_α v]
    have hv : Module.Dual.eval R (Fin m → R) v = β.dualMap.dualMap Φ :=
      (finEvalEquiv R m).apply_symm_apply _
    rw [hv]
    exact LinearMap.congr_fun hcomp_dd Φ

private noncomputable def fgProjectiveEvalEquiv
    (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    M ≃ₗ[R] Module.Dual R (Module.Dual R M) :=
  LinearEquiv.ofBijective (Module.Dual.eval R M) fg_projective_eval_bijective

private noncomputable def finTensorFinEquiv (R : Type) [CommRing R] (a b : ℕ) :
    ((Fin a → R) ⊗[R] (Fin b → R)) ≃ₗ[R] (Fin a × Fin b → R) := by
  let fwd0 : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin a × Fin b → R) :=
    { toFun := fun f =>
        { toFun := fun g p => f p.1 * g p.2
          map_add' := fun g₁ g₂ => by ext p; simp [mul_add]
          map_smul' := fun r g => by ext p; simp [mul_left_comm] }
      map_add' := fun f₁ f₂ => LinearMap.ext fun g => funext fun p => by
        change (f₁ p.1 + f₂ p.1) * g p.2 = f₁ p.1 * g p.2 + f₂ p.1 * g p.2
        ring
      map_smul' := fun r f => LinearMap.ext fun g => funext fun p => by
        change (r * f p.1) * g p.2 = r * (f p.1 * g p.2)
        ring }
  let fwd : ((Fin a → R) ⊗[R] (Fin b → R)) →ₗ[R] (Fin a × Fin b → R) :=
    TensorProduct.lift fwd0
  let bwd : (Fin a × Fin b → R) →ₗ[R] ((Fin a → R) ⊗[R] (Fin b → R)) :=
    { toFun := fun h => ∑ p : Fin a × Fin b,
        h p • (Pi.single (M := fun _ : Fin a => R) p.1 (1 : R) ⊗ₜ[R]
               Pi.single (M := fun _ : Fin b => R) p.2 (1 : R))
      map_add' := fun h₁ h₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r h => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · refine LinearMap.ext fun h => funext fun q => ?_
    change (fwd (∑ p : Fin a × Fin b,
      h p • (Pi.single (M := fun _ : Fin a => R) p.1 (1 : R) ⊗ₜ[R]
             Pi.single (M := fun _ : Fin b => R) p.2 (1 : R)))) q = h q
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ p : Fin a × Fin b,
        (fwd (h p • (Pi.single (M := fun _ : Fin a => R) p.1 (1 : R) ⊗ₜ[R]
                     Pi.single (M := fun _ : Fin b => R) p.2 (1 : R)))) q =
          if q = p then h p else 0 := by
      intro p
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      change h p * (Pi.single (M := fun _ : Fin a => R) p.1 (1 : R) q.1 *
                    Pi.single (M := fun _ : Fin b => R) p.2 (1 : R) q.2) = _
      by_cases hqp : q = p
      · subst hqp; simp
      · have hor : q.1 ≠ p.1 ∨ q.2 ≠ p.2 := by
          by_contra hboth
          push Not at hboth
          exact hqp (Prod.ext hboth.1 hboth.2)
        rcases hor with h1 | h2
        · simp [h1, hqp]
        · simp [h2, hqp]
    simp_rw [hterm]
    simp
  · apply TensorProduct.ext'
    intro f g
    change ∑ p : Fin a × Fin b,
      (f p.1 * g p.2) • (Pi.single (M := fun _ : Fin a => R) p.1 (1 : R) ⊗ₜ[R]
                         Pi.single (M := fun _ : Fin b => R) p.2 (1 : R)) = f ⊗ₜ[R] g
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin a,
        ∑ j : Fin b, (f i * g j) •
          (Pi.single (M := fun _ : Fin a => R) i (1 : R) ⊗ₜ[R]
           Pi.single (M := fun _ : Fin b => R) j (1 : R)) =
        (f i • Pi.single (M := fun _ : Fin a => R) i (1 : R)) ⊗ₜ[R] g := by
      intro i
      have ht : ∀ j : Fin b,
          (f i * g j) • (Pi.single (M := fun _ : Fin a => R) i (1 : R) ⊗ₜ[R]
                         Pi.single (M := fun _ : Fin b => R) j (1 : R)) =
          (f i • Pi.single (M := fun _ : Fin a => R) i (1 : R)) ⊗ₜ[R]
            (g j • Pi.single (M := fun _ : Fin b => R) j (1 : R)) := by
        intro j
        rw [mul_smul, ← TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
      simp_rw [ht, ← TensorProduct.tmul_sum]
      congr 1
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    simp_rw [hinner, ← TensorProduct.sum_tmul]
    congr 1
    ext i
    simp [Finset.sum_apply, Pi.single_apply]

private theorem fg_projective_tensor
    {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] :
    Module.Finite R (M ⊗[R] N) ∧ Module.Projective R (M ⊗[R] N) := by
  rcases fg_projective_retract_fin (R := R) (M := M) with ⟨a, αM, βM, hM⟩
  rcases fg_projective_retract_fin (R := R) (M := N) with ⟨b, αN, βN, hN⟩
  let e := finTensorFinEquiv R a b
  let α : (Fin a × Fin b → R) →ₗ[R] (M ⊗[R] N) :=
    (TensorProduct.map αM αN).comp e.symm.toLinearMap
  let β : (M ⊗[R] N) →ₗ[R] (Fin a × Fin b → R) :=
    e.toLinearMap.comp (TensorProduct.map βM βN)
  have hsplit : α.comp β = LinearMap.id := by
    apply TensorProduct.ext'
    intro m n
    change TensorProduct.map αM αN (e.symm (e (TensorProduct.map βM βN (m ⊗ₜ[R] n)))) = m ⊗ₜ[R] n
    rw [e.symm_apply_apply]
    change αM (βM m) ⊗ₜ[R] αN (βN n) = m ⊗ₜ[R] n
    rw [show αM (βM m) = m from LinearMap.congr_fun hM m,
        show αN (βN n) = n from LinearMap.congr_fun hN n]
  exact ⟨Module.Finite.of_surjective α
      (Function.RightInverse.surjective (fun x => LinearMap.congr_fun hsplit x)),
    Module.Projective.of_split β α hsplit⟩

private theorem fg_projective_tensorPower
    {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ∀ p : ℕ, Module.Finite R (TensorPower R p M) ∧ Module.Projective R (TensorPower R p M)
  | 0 => by
      let e := (TensorPower.algebraMap₀ (R := R) (M := M)).symm
      exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩
  | p + 1 => by
      have ⟨_, _⟩ := fg_projective_tensorPower (R := R) (M := M) p
      have ⟨_, _⟩ := fg_projective_tensor (R := R) (M := TensorPower R p M) (N := M)
      let e := (tensorPowerSuccEquiv R M p).symm
      exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩

private theorem part2_proof : part2_fg_projective_reflexive_power_mul := by
  intro R M _ _ _ _ _ p q
  have ⟨_, _⟩ := fg_projective_tensorPower (R := R) (M := M) p
  have ⟨_, _⟩ := fg_projective_tensorPower (R := R) (M := M) (p * q)
  let ep : TensorPower R p M ≃ₗ[R] ReflexiveTensorPower R M p :=
    fgProjectiveEvalEquiv R (TensorPower R p M)
  have : Module.Finite R (ReflexiveTensorPower R M p) := Module.Finite.equiv ep
  have : Module.Projective R (ReflexiveTensorPower R M p) := Module.Projective.of_equiv ep
  have ⟨_, _⟩ := fg_projective_tensorPower (R := R) (M := ReflexiveTensorPower R M p) q
  let e1 : ReflexiveTensorPower R (ReflexiveTensorPower R M p) q ≃ₗ[R]
      TensorPower R q (ReflexiveTensorPower R M p) :=
    (fgProjectiveEvalEquiv R (TensorPower R q (ReflexiveTensorPower R M p))).symm
  let e2 : TensorPower R q (ReflexiveTensorPower R M p) ≃ₗ[R]
      TensorPower R q (TensorPower R p M) :=
    PiTensorProduct.congr (fun _ => ep.symm)
  let e3 : TensorPower R q (TensorPower R p M) ≃ₗ[R] TensorPower R (p * q) M :=
    tensorPowerMulEquiv R M p q
  let e4 : TensorPower R (p * q) M ≃ₗ[R] ReflexiveTensorPower R M (p * q) :=
    fgProjectiveEvalEquiv R (TensorPower R (p * q) M)
  exact ⟨e1.trans (e2.trans (e3.trans e4))⟩

/-! ## Part 3: Arbitrary f.g. Modules (with Torsion) over a PID -/

private theorem torsion_quot_isTorsionFree
    (R M : Type) [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] :
    Module.IsTorsionFree R (M ⧸ Submodule.torsion R M) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro r x hrx
  by_cases hr : r = 0
  · exact Or.inl hr
  · right
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hrx
    rcases hrx with ⟨⟨s, hs⟩, hsm⟩
    rw [Submodule.Quotient.mk_eq_zero]
    have hr_nzd : r ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_ne_zero.mpr hr
    refine ⟨⟨s * r, mul_mem hs hr_nzd⟩, ?_⟩
    change (s * r) • m = 0
    rw [mul_smul]
    exact hsm

private theorem dual_tensorPower_torsion_quot_equiv
    {R M : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (p : ℕ) :
    Nonempty
      (ReflexiveTensorPower R M p ≃ₗ[R]
        ReflexiveTensorPower R (M ⧸ Submodule.torsion R M) p) := by
  let T := Submodule.torsion R M
  let F := M ⧸ T
  let π : M →ₗ[R] F := T.mkQ
  have : Module.IsTorsionFree R F := torsion_quot_isTorsionFree R M
  have : Module.Free R F := Module.free_of_finite_type_torsion_free'
  have : Module.Projective R F := inferInstance
  obtain ⟨ι, hπι⟩ := Module.projective_lifting_property π LinearMap.id T.mkQ_surjective
  have hdiff_tors : ∀ m : M, m - ι (π m) ∈ T := by
    intro m
    rw [← Submodule.Quotient.mk_eq_zero]
    change π (m - ι (π m)) = 0
    rw [map_sub, show π (ι (π m)) = π m from LinearMap.congr_fun hπι (π m), sub_self]
  let πp : TensorPower R p M →ₗ[R] TensorPower R p F := PiTensorProduct.map (fun _ => π)
  let ιp : TensorPower R p F →ₗ[R] TensorPower R p M := PiTensorProduct.map (fun _ => ι)
  have hπp_ιp : πp.comp ιp = LinearMap.id := by
    apply PiTensorProduct.ext
    ext f
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
      πp, ιp, PiTensorProduct.map_tprod]
    congr 1
    ext i
    exact LinearMap.congr_fun hπι (f i)
  have hvanish : ∀ (φ : Module.Dual R (TensorPower R p M)) (f : Fin p → M) (i₀ : Fin p),
      f i₀ ∈ T → φ (PiTensorProduct.tprod R f) = 0 := by
    intro φ f i₀ hi₀
    rcases hi₀ with ⟨⟨r, hr⟩, hrf⟩
    have hr0 : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hr
    have hrf' : r • f i₀ = 0 := hrf
    have hsmul : r • PiTensorProduct.tprod R f = 0 := by
      calc r • PiTensorProduct.tprod R f
          = PiTensorProduct.tprod R (Function.update f i₀ (r • f i₀)) := by
              rw [MultilinearMap.map_update_smul, Function.update_eq_self]
        _ = PiTensorProduct.tprod R (Function.update f i₀ 0) := by rw [hrf']
        _ = 0 := MultilinearMap.map_coord_zero _ i₀ (Function.update_self i₀ 0 f)
    have h0 : r * φ (PiTensorProduct.tprod R f) = 0 := by
      rw [← smul_eq_mul, ← map_smul, hsmul, map_zero]
    exact (mul_eq_zero.mp h0).resolve_left hr0
  have hfactor : ∀ (φ : Module.Dual R (TensorPower R p M)),
      φ = (φ.comp ιp).comp πp := by
    intro φ
    apply PiTensorProduct.ext
    ext f
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      πp, ιp, PiTensorProduct.map_tprod]
    have hstep : ∀ (k : ℕ), k ≤ p →
        φ (PiTensorProduct.tprod R f) =
          φ (PiTensorProduct.tprod R (fun i : Fin p =>
            if i.val < k then ι (π (f i)) else f i)) := by
      intro k hk
      induction k with
      | zero =>
        simp
      | succ k ih =>
        rw [ih (Nat.le_of_succ_le hk)]
        let i₀ : Fin p := ⟨k, hk⟩
        let g : Fin p → M := fun i => if i.val < k then ι (π (f i)) else f i
        have hgi₀ : g i₀ = f i₀ := by simp [g, i₀]
        have hg_split : g = Function.update g i₀ (ι (π (f i₀)) + (f i₀ - ι (π (f i₀)))) := by
          ext j
          by_cases hj : j = i₀
          · subst hj; simp [hgi₀]
          · simp [Function.update_of_ne hj]
        have hg_next : Function.update g i₀ (ι (π (f i₀))) =
            (fun i : Fin p => if i.val < k + 1 then ι (π (f i)) else f i) := by
          ext j
          by_cases hj : j = i₀
          · subst hj; simp [i₀]
          · have hne : j.val ≠ k := fun h => hj (Fin.ext h)
            simp only [Function.update_of_ne hj, g, Nat.lt_succ_iff, le_iff_lt_or_eq, hne, or_false]
        change φ (PiTensorProduct.tprod R g) = _
        conv_lhs => rw [hg_split]
        rw [MultilinearMap.map_update_add, map_add, hg_next]
        have ht0 : φ (PiTensorProduct.tprod R
            (Function.update g i₀ (f i₀ - ι (π (f i₀))))) = 0 := by
          apply hvanish φ _ i₀
          simp [hdiff_tors]
        rw [ht0, add_zero]
    have hfull := hstep p (le_refl p)
    simpa using hfull
  have hdual_bij : Function.Bijective πp.dualMap := by
    refine ⟨?_, ?_⟩
    · intro ψ₁ ψ₂ hψ
      refine LinearMap.ext fun y => ?_
      have h1 := LinearMap.congr_fun hψ (ιp y)
      change ψ₁ (πp (ιp y)) = ψ₂ (πp (ιp y)) at h1
      rwa [show πp (ιp y) = y from LinearMap.congr_fun hπp_ιp y] at h1
    · intro φ
      exact ⟨φ.comp ιp, (hfactor φ).symm⟩
  let eDual : Module.Dual R (TensorPower R p F) ≃ₗ[R] Module.Dual R (TensorPower R p M) :=
    LinearEquiv.ofBijective πp.dualMap hdual_bij
  exact ⟨eDual.dualMap⟩

private theorem part3_proof : part3_pid_fg_module_reflexive_power_mul := by
  intro R M _ _ _ _ _ _ p q
  let F := M ⧸ Submodule.torsion R M
  have : Module.IsTorsionFree R F := torsion_quot_isTorsionFree R M
  have : Module.Free R F := Module.free_of_finite_type_torsion_free'
  have : Module.Projective R F := inferInstance
  rcases dual_tensorPower_torsion_quot_equiv (R := R) (M := M) p with ⟨ep⟩
  rcases dual_tensorPower_torsion_quot_equiv (R := R) (M := M) (p * q) with ⟨epq⟩
  rcases part2_proof R F p q with ⟨eF⟩
  let eLift : ReflexiveTensorPower R (ReflexiveTensorPower R M p) q ≃ₗ[R]
      ReflexiveTensorPower R (ReflexiveTensorPower R F p) q :=
    (PiTensorProduct.congr (fun _ => ep)).dualMap.dualMap
  exact ⟨eLift.trans (eF.trans epq.symm)⟩

/-! ## Part 4: Counterexample for Infinite-Dimensional `ℕ →₀ ZMod 2` over `ZMod 2` -/

private theorem card_lt_card_dual_zmod2
    {U : Type} [AddCommGroup U] [Module (ZMod 2) U] [Infinite U] :
    Cardinal.mk U < Cardinal.mk (Module.Dual (ZMod 2) U) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let b := Module.Free.chooseBasis (ZMod 2) U
  let ι := Module.Free.ChooseBasisIndex (ZMod 2) U
  have hinf_ι : Infinite ι := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Finite ι := hfin
    have : Finite (ι →₀ ZMod 2) := Finite.of_equiv (ι → ZMod 2) Finsupp.equivFunOnFinite.symm
    have : Finite U := Finite.of_equiv (ι →₀ ZMod 2) b.repr.symm.toEquiv
    exact not_finite U
  have hcard_U : Cardinal.mk U = Cardinal.mk ι := by
    rw [Cardinal.mk_congr b.repr.toEquiv]
    have h1 : Cardinal.mk (ι →₀ ZMod 2) ≤ Cardinal.mk ι := by
      have hinj : Function.Injective (fun f : ι →₀ ZMod 2 => f.support) := by
        intro f g hfg
        ext i
        have hiff : f i ≠ 0 ↔ g i ≠ 0 := by
          simpa only [Finsupp.mem_support_iff] using Finset.ext_iff.mp hfg i
        have hzmod2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
          fin_cases x
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hzmod2 (f i) with hf | hf <;> rcases hzmod2 (g i) with hg | hg <;> simp_all
      exact (Cardinal.mk_le_of_injective hinj).trans_eq (Cardinal.mk_finset_of_infinite ι)
    have h2 : Cardinal.mk ι ≤ Cardinal.mk (ι →₀ ZMod 2) :=
      Cardinal.mk_le_of_injective (f := fun i : ι => Finsupp.single i (1 : ZMod 2))
        (fun i j hij => by
          have h := Finsupp.ext_iff.mp hij i
          simp only [Finsupp.single_eq_same] at h
          by_contra hne
          rw [Finsupp.single_eq_of_ne hne] at h
          exact one_ne_zero h)
    exact le_antisymm h1 h2
  have hdual_equiv : Module.Dual (ZMod 2) U ≃ (ι → ZMod 2) :=
    (b.constr (ZMod 2)).symm.toEquiv
  have hcard_dual : Cardinal.mk (Module.Dual (ZMod 2) U) = 2 ^ Cardinal.mk ι := by
    rw [Cardinal.mk_congr hdual_equiv, Cardinal.mk_pi]
    simp [Cardinal.prod_const]
  rw [hcard_U, hcard_dual]
  exact Cardinal.cantor (Cardinal.mk ι)

private theorem part4_proof : part4_infinite_dim_counterexample := by
  intro ⟨e⟩
  let M := ℕ →₀ ZMod 2
  let e1 : TensorPower (ZMod 2) 1 M ≃ₗ[ZMod 2] M :=
    PiTensorProduct.subsingletonEquiv (0 : Fin 1)
  let eM1 : ReflexiveTensorPower (ZMod 2) M 1 ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Module.Dual (ZMod 2) M) :=
    e1.dualMap.dualMap
  let eL : ReflexiveTensorPower (ZMod 2) (ReflexiveTensorPower (ZMod 2) M 1) 1 ≃ₗ[ZMod 2]
      Module.Dual (ZMod 2) (Module.Dual (ZMod 2) (ReflexiveTensorPower (ZMod 2) M 1)) :=
    (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).dualMap.dualMap
  have he_dd : Nonempty
      (Module.Dual (ZMod 2) (Module.Dual (ZMod 2) (ReflexiveTensorPower (ZMod 2) M 1)) ≃ₗ[ZMod 2]
        ReflexiveTensorPower (ZMod 2) M 1) :=
    ⟨eL.symm.trans (e.trans (by simpa using LinearEquiv.refl (ZMod 2) _))⟩
  have hinf_M : Infinite M :=
    Infinite.of_injective (fun n : ℕ => Finsupp.single n (1 : ZMod 2))
      (fun a b hab => by
        have h := Finsupp.ext_iff.mp hab a
        simp only [Finsupp.single_eq_same] at h
        by_contra hne
        rw [Finsupp.single_eq_of_ne hne] at h
        exact one_ne_zero h)
  have heval_inj : Function.Injective (Module.Dual.eval (ZMod 2) M) := by
    intro x y hxy
    ext n
    have h := LinearMap.congr_fun hxy (Finsupp.lapply n)
    exact h
  have hinf_dd : Infinite (Module.Dual (ZMod 2) (Module.Dual (ZMod 2) M)) :=
    Infinite.of_injective (Module.Dual.eval (ZMod 2) M) heval_inj
  have : Infinite (ReflexiveTensorPower (ZMod 2) M 1) :=
    Infinite.of_injective eM1.symm eM1.symm.injective
  have h1 : Cardinal.mk (ReflexiveTensorPower (ZMod 2) M 1) <
      Cardinal.mk (Module.Dual (ZMod 2) (ReflexiveTensorPower (ZMod 2) M 1)) :=
    card_lt_card_dual_zmod2
  have : Infinite (Module.Dual (ZMod 2) (ReflexiveTensorPower (ZMod 2) M 1)) := by
    rw [← Cardinal.aleph0_le_mk_iff]
    exact (Cardinal.aleph0_le_mk _).trans h1.le
  have h2 : Cardinal.mk (Module.Dual (ZMod 2) (ReflexiveTensorPower (ZMod 2) M 1)) <
      Cardinal.mk (Module.Dual (ZMod 2) (Module.Dual (ZMod 2) (ReflexiveTensorPower (ZMod 2) M 1))) :=
    card_lt_card_dual_zmod2
  rcases he_dd with ⟨eFinal⟩
  have hcard_eq := Cardinal.mk_congr eFinal.toEquiv
  exact ne_of_lt (h1.trans h2) hcard_eq.symm

end OMA.P_mo_431140

theorem OMA.solution : type_of% @OMA.S_mo_431140.main :=
  ⟨OMA.P_mo_431140.part1_proof,
   OMA.P_mo_431140.part2_proof,
   OMA.P_mo_431140.part3_proof,
   OMA.P_mo_431140.part4_proof⟩
