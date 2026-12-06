import OMAStatements.S_mo_387230

namespace OMA.P_mo_387230

open OMA.S_mo_387230
open Polynomial

private lemma aeval_eigenvector {V : Type*} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (e : V → M) (A : Module.End ℝ M) (c : V → ℝ) (hA : ∀ i, A (e i) = c i • e i)
    (Q : ℝ[X]) (i : V) :
    Polynomial.aeval A Q (e i) = Q.eval (c i) • e i := by
  induction Q using Polynomial.induction_on with
  | C a =>
    simp [Polynomial.aeval_C, Module.algebraMap_end_apply]
  | add p q hp hq =>
    simp [map_add, LinearMap.add_apply, hp, hq, add_smul]
  | monomial n a ih =>
    have hpow : Polynomial.C a * Polynomial.X ^ (n + 1) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by ring
    rw [hpow, map_mul]
    change Polynomial.aeval A (Polynomial.C a * Polynomial.X ^ n)
      (Polynomial.aeval A Polynomial.X (e i)) = _
    rw [Polynomial.aeval_X, hA i, map_smul, ih, smul_smul]
    congr 1
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring

private noncomputable def funcOp {V : Type*} [Fintype V] {M : Type*} [AddCommGroup M]
    [Module ℝ M] (φ : ℝ → ℝ) (A : Module.End ℝ M) (c : V → ℝ) : Module.End ℝ M :=
  Polynomial.aeval A (Lagrange.interpolate (Finset.univ.image c) id φ)

private lemma funcOp_apply {V : Type*} [Fintype V] {M : Type*} [AddCommGroup M] [Module ℝ M]
    (e : V → M) (φ : ℝ → ℝ) (A : Module.End ℝ M) (c : V → ℝ) (hA : ∀ i, A (e i) = c i • e i)
    (i : V) :
    funcOp φ A c (e i) = φ (c i) • e i := by
  classical
  rw [funcOp, aeval_eigenvector e A c hA]
  congr 1
  exact Lagrange.eval_interpolate_at_node (v := id) φ (Set.injOn_id _)
    (Finset.mem_image_of_mem c (Finset.mem_univ i))

private lemma linearMap_eq_of_eq_on_span {V : Type*} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (e : V → M) (hspan : Submodule.span ℝ (Set.range e) = ⊤) (f g : M →ₗ[ℝ] M)
    (h : ∀ i, f (e i) = g (e i)) : f = g := by
  ext x
  have hx : x ∈ Submodule.span ℝ (Set.range e) := by rw [hspan]; trivial
  refine Submodule.span_induction (p := fun y _ => f y = g y) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    exact h i
  · simp
  · intro x y _ _ hfx hfy
    simp [hfx, hfy]
  · intro a x _ hfx
    simp [hfx]

private lemma projectiveAction_conj {d : ℕ} {ι : Type*} (v : ι → Space d)
    (T : Homogeneous d ≃ₗ[ℝ] Homogeneous d) (hT : ∀ i, 0 < (T (lift (v i))).1)
    (σ : Equiv.Perm ι) :
    ProjectiveAction (fun i => project (T (lift (v i)))) σ ↔ ProjectiveAction v σ := by
  have hray : ∀ i, T (lift (v i)) = (T (lift (v i))).1 • lift (project (T (lift (v i)))) := by
    intro i
    have hi : (T (lift (v i))).1 ≠ 0 := (hT i).ne'
    apply Prod.ext
    · simp [lift, smul_eq_mul]
    · funext k
      simp only [lift] at hi
      simp only [lift, project, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hi, one_mul]
  have hinv : ∀ j : ι,
      T.symm (lift (project (T (lift (v j))))) = (T (lift (v j))).1⁻¹ • lift (v j) := by
    intro j
    have h1 := congrArg T.symm (hray j)
    rw [T.symm_apply_apply, map_smul] at h1
    have h2 := congrArg (fun z => (T (lift (v j))).1⁻¹ • z) h1
    rw [smul_smul, inv_mul_cancel₀ (hT j).ne', one_smul] at h2
    exact h2.symm
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨T.trans (g.trans T.symm), fun i => ?_⟩
    obtain ⟨a, ha, hga⟩ := hg i
    refine ⟨(T (lift (v i))).1 * a * (T (lift (v (σ i)))).1⁻¹,
      mul_pos (mul_pos (hT i) ha) (inv_pos.mpr (hT (σ i))), ?_⟩
    calc
      (T.trans (g.trans T.symm)) (lift (v i))
        = T.symm (g (T (lift (v i)))) := rfl
      _ = T.symm (g ((T (lift (v i))).1 • lift (project (T (lift (v i)))))) := by
            rw [← hray i]
      _ = (T (lift (v i))).1 • T.symm (g (lift (project (T (lift (v i)))))) := by
            simp [map_smul]
      _ = (T (lift (v i))).1 • T.symm (a • lift (project (T (lift (v (σ i)))))) := by
            rw [hga]
      _ = ((T (lift (v i))).1 * a) • T.symm (lift (project (T (lift (v (σ i)))))) := by
            simp [map_smul, smul_smul]
      _ = ((T (lift (v i))).1 * a * (T (lift (v (σ i)))).1⁻¹) • lift (v (σ i)) := by
            rw [hinv (σ i), smul_smul]
  · rintro ⟨g, hg⟩
    refine ⟨T.symm.trans (g.trans T), fun i => ?_⟩
    obtain ⟨a, ha, hga⟩ := hg i
    refine ⟨(T (lift (v i))).1⁻¹ * a * (T (lift (v (σ i)))).1,
      mul_pos (mul_pos (inv_pos.mpr (hT i)) ha) (hT (σ i)), ?_⟩
    calc
      (T.symm.trans (g.trans T)) (lift (project (T (lift (v i)))))
        = T (g (T.symm (lift (project (T (lift (v i))))))) := rfl
      _ = T (g ((T (lift (v i))).1⁻¹ • lift (v i))) := by rw [hinv i]
      _ = ((T (lift (v i))).1⁻¹ * a) • T (lift (v (σ i))) := by
            simp [map_smul, hga, smul_smul]
      _ = ((T (lift (v i))).1⁻¹ * a * (T (lift (v (σ i)))).1) •
            lift (project (T (lift (v (σ i))))) := by
            conv_lhs => rw [hray (σ i), smul_smul]

/-- For every convex polytope `P ⊆ ℝ^d`, lifts the finite subgroup `G` of projective
vertex-ray permutations to a linear group action on the span `S` of vertex rays via an
explicit logarithmic 2-cocycle coboundary over `ℝ`, averages the first-coordinate functional
over `G` to obtain a `G`-invariant positive hyperplane slicing `S`, and transforms that
hyperplane and `G`-barycenter to `{1} × ℝ^d` and `(1, 0)`. -/
theorem solution_main : type_of% @OMA.S_mo_387230.main := by
  classical
  intro d P ⟨s, hsP⟩
  let V := P.extremePoints ℝ
  have hV_sub : V ⊆ (s : Set (Space d)) := by
    dsimp [V]
    rw [hsP]
    exact extremePoints_convexHull_subset
  have hV_fin : V.Finite := s.finite_toSet.subset hV_sub
  have : Finite V := hV_fin.to_subtype
  have : Fintype V := Fintype.ofFinite V
  have hP_comp : IsCompact P := by
    rw [hsP]
    exact s.finite_toSet.isCompact_convexHull ℝ
  have hP_conv : Convex ℝ P := by
    rw [hsP]
    exact convex_convexHull ℝ (s : Set (Space d))
  have hP_hull : P = convexHull ℝ V := by
    have hcl := closure_convexHull_extremePoints hP_comp hP_conv
    have hclosed : IsClosed (convexHull ℝ V) := (hV_fin.isCompact_convexHull ℝ).isClosed
    rw [hclosed.closure_eq] at hcl
    exact hcl.symm
  by_cases hV_emp : IsEmpty V
  · refine ⟨LinearEquiv.refl ℝ (Homogeneous d), ?_, ?_⟩
    · intro x hx
      rw [hP_hull] at hx
      have hV_eq : V = ∅ := Set.isEmpty_coe_sort.mp hV_emp
      simp [hV_eq] at hx
    · intro σ
      have hσ : σ = 1 := Subsingleton.elim σ 1
      subst hσ
      constructor
      · intro _; exact ⟨LinearEquiv.refl ℝ (Space d), fun i => (hV_emp.false i).elim⟩
      · intro _; exact ⟨LinearEquiv.refl ℝ (Homogeneous d), fun i => (hV_emp.false i).elim⟩
  rw [not_isEmpty_iff] at hV_emp
  have : Nonempty V := hV_emp
  let e : V → Homogeneous d := fun v => lift v.val
  let S : Submodule ℝ (Homogeneous d) := Submodule.span ℝ (Set.range e)
  let eS : V → ↥S := fun v => ⟨e v, Submodule.subset_span ⟨v, rfl⟩⟩
  have heS_ne : ∀ i : V, eS i ≠ 0 := by
    intro i h0
    have h1 := congrArg (fun z : ↥S => z.val.1) h0
    simp [eS, e, lift] at h1
  have hS_span : Submodule.span ℝ (Set.range eS) = ⊤ := by
    rw [Submodule.eq_top_iff']
    rintro ⟨y, hy⟩
    refine Submodule.span_induction (p := fun z (hz : z ∈ S) =>
        (⟨z, hz⟩ : ↥S) ∈ Submodule.span ℝ (Set.range eS)) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨v, rfl⟩
      exact Submodule.subset_span ⟨v, rfl⟩
    · exact Submodule.zero_mem _
    · intro x y hx hy hfx hfy
      exact Submodule.add_mem _ hfx hfy
    · intro a x hx hfx
      exact Submodule.smul_mem _ a hfx
  let G : Subgroup (Equiv.Perm V) :=
    { carrier := {σ | ProjectiveAction (fun v : V => v.val) σ}
      one_mem' := ⟨LinearEquiv.refl ℝ (Homogeneous d), fun i => ⟨1, one_pos, by simp⟩⟩
      mul_mem' := by
        rintro σ τ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
        refine ⟨g₂.trans g₁, fun i => ?_⟩
        obtain ⟨a₂, ha₂, hga₂⟩ := hg₂ i
        obtain ⟨a₁, ha₁, hga₁⟩ := hg₁ (τ i)
        refine ⟨a₂ * a₁, mul_pos ha₂ ha₁, ?_⟩
        change g₁ (g₂ (lift i.val)) = (a₂ * a₁) • lift ((σ * τ) i).val
        rw [hga₂, map_smul, hga₁, smul_smul]
        rfl
      inv_mem' := by
        rintro σ ⟨g, hg⟩
        refine ⟨g.symm, fun i => ?_⟩
        obtain ⟨a, ha, hga⟩ := hg (σ⁻¹ i)
        refine ⟨a⁻¹, inv_pos.mpr ha, ?_⟩
        dsimp only
        have hσi : σ (σ⁻¹ i) = i := by simp
        have h1 := congrArg (fun z => a⁻¹ • g.symm z) hga
        dsimp only at h1
        rw [g.symm_apply_apply, hσi, map_smul, smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at h1
        exact h1.symm }
  have : Fintype G := Fintype.ofFinite G
  have hg₀_ex : ∀ σ : G, ∃ (g : ↥S ≃ₗ[ℝ] ↥S) (a : V → ℝ),
      ∀ i : V, 0 < a i ∧ g (eS i) = a i • eS (σ.1 i) := by
    intro σ
    obtain ⟨g, hg⟩ := σ.2
    choose a ha hga using hg
    have hgS : ∀ z ∈ S, g z ∈ S := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨i, rfl⟩
        change g (lift i.val) ∈ S
        rw [hga i]
        exact S.smul_mem (a i) (Submodule.subset_span ⟨σ.1 i, rfl⟩)
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact S.add_mem hx hy
      · intro r x _ hx; rw [map_smul]; exact S.smul_mem r hx
    have hginvS : ∀ z ∈ S, g.symm z ∈ S := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨i, rfl⟩
        have h1 := congrArg g.symm (hga (σ.1⁻¹ i))
        rw [g.symm_apply_apply, map_smul, show σ.1 (σ.1⁻¹ i) = i from Equiv.apply_symm_apply _ i] at h1
        have h2 : g.symm (lift i.val) = (a (σ.1⁻¹ i))⁻¹ • lift (σ.1⁻¹ i).val := by
          rw [h1, smul_smul, inv_mul_cancel₀ (ha _).ne', one_smul]
        change g.symm (lift i.val) ∈ S
        rw [h2]
        exact S.smul_mem _ (Submodule.subset_span ⟨σ.1⁻¹ i, rfl⟩)
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact S.add_mem hx hy
      · intro r x _ hx; rw [map_smul]; exact S.smul_mem r hx
    let gS : ↥S ≃ₗ[ℝ] ↥S :=
      { toFun := fun x => ⟨g x.val, hgS x.val x.2⟩
        map_add' := fun x y => Subtype.ext (g.map_add x.val y.val)
        map_smul' := fun r x => Subtype.ext (g.map_smul r x.val)
        invFun := fun x => ⟨g.symm x.val, hginvS x.val x.2⟩
        left_inv := fun x => Subtype.ext (g.symm_apply_apply x.val)
        right_inv := fun x => Subtype.ext (g.apply_symm_apply x.val) }
    refine ⟨gS, a, fun i => ⟨ha i, Subtype.ext (hga i)⟩⟩
  choose g₀ a₀ hg₀ using hg₀_ex
  let h : G → G → Module.End ℝ ↥S := fun σ τ =>
    ((g₀ σ).toLinearMap.comp (g₀ τ).toLinearMap).comp (g₀ (σ * τ)).symm.toLinearMap
  let c : G → G → V → ℝ := fun σ τ i =>
    (a₀ (σ * τ) ((σ * τ).1⁻¹ i))⁻¹ * a₀ τ ((σ * τ).1⁻¹ i) * a₀ σ (σ.1⁻¹ i)
  have hc_pos : ∀ σ τ i, 0 < c σ τ i := fun σ τ i =>
    mul_pos (mul_pos (inv_pos.mpr (hg₀ (σ * τ) _).1) (hg₀ τ _).1) (hg₀ σ _).1
  have hh_apply : ∀ σ τ i, h σ τ (eS i) = c σ τ i • eS i := by
    intro σ τ i
    let j := (σ * τ).1⁻¹ i
    have h1 : (g₀ (σ * τ)).symm (eS i) = (a₀ (σ * τ) j)⁻¹ • eS j := by
      have hj := (hg₀ (σ * τ) j).2
      have hij : (σ * τ).1 j = i := Equiv.apply_symm_apply (σ * τ).1 i
      rw [hij] at hj
      have h2 := congrArg (g₀ (σ * τ)).symm hj
      rw [(g₀ (σ * τ)).symm_apply_apply, map_smul] at h2
      rw [h2, smul_smul, inv_mul_cancel₀ (hg₀ (σ * τ) j).1.ne', one_smul]
    have hτj : τ.1 j = σ.1⁻¹ i := by
      dsimp [j]
      change (τ.1 * (σ.1 * τ.1)⁻¹) i = σ.1⁻¹ i
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    have hσi : σ.1 (σ.1⁻¹ i) = i := Equiv.apply_symm_apply σ.1 i
    calc
      h σ τ (eS i) = g₀ σ (g₀ τ ((g₀ (σ * τ)).symm (eS i))) := rfl
      _ = g₀ σ (g₀ τ ((a₀ (σ * τ) j)⁻¹ • eS j)) := by rw [h1]
      _ = (a₀ (σ * τ) j)⁻¹ • g₀ σ (g₀ τ (eS j)) := by simp only [map_smul]
      _ = ((a₀ (σ * τ) j)⁻¹ * a₀ τ j) • g₀ σ (eS (σ.1⁻¹ i)) := by
            rw [(hg₀ τ j).2, hτj, map_smul, smul_smul]
      _ = ((a₀ (σ * τ) j)⁻¹ * a₀ τ j * a₀ σ (σ.1⁻¹ i)) • eS i := by
            rw [(hg₀ σ (σ.1⁻¹ i)).2, hσi, smul_smul]
      _ = c σ τ i • eS i := rfl
  let conj : G → Module.End ℝ ↥S →ₗ[ℝ] Module.End ℝ ↥S := fun σ =>
    { toFun := fun k => (g₀ σ).toLinearMap.comp (k.comp (g₀ σ).symm.toLinearMap)
      map_add' := fun k₁ k₂ => LinearMap.ext fun x => by simp
      map_smul' := fun r k => LinearMap.ext fun x => by simp }
  have hconj_eig : ∀ (σ : G) (k : Module.End ℝ ↥S) (lam : V → ℝ),
      (∀ i, k (eS i) = lam i • eS i) →
      ∀ i, conj σ k (eS i) = lam (σ.1⁻¹ i) • eS i := by
    intro σ k lam hk i
    have hσi : σ.1 (σ.1⁻¹ i) = i := Equiv.apply_symm_apply σ.1 i
    have h1 : (g₀ σ).symm (eS i) = (a₀ σ (σ.1⁻¹ i))⁻¹ • eS (σ.1⁻¹ i) := by
      have hi := (hg₀ σ (σ.1⁻¹ i)).2
      rw [hσi] at hi
      have h2 := congrArg (g₀ σ).symm hi
      rw [(g₀ σ).symm_apply_apply, map_smul] at h2
      rw [h2, smul_smul, inv_mul_cancel₀ (hg₀ σ (σ.1⁻¹ i)).1.ne', one_smul]
    change g₀ σ (k ((g₀ σ).symm (eS i))) = lam (σ.1⁻¹ i) • eS i
    rw [h1, map_smul, hk (σ.1⁻¹ i), map_smul, map_smul, (hg₀ σ (σ.1⁻¹ i)).2,
      hσi, smul_smul, smul_smul]
    congr 1
    have hane : a₀ σ (σ.1⁻¹ i) ≠ 0 := (hg₀ σ (σ.1⁻¹ i)).1.ne'
    field_simp
  have hcocycle_mul : ∀ σ τ υ : G,
      (h σ τ).comp (h (σ * τ) υ) = (conj σ (h τ υ)).comp (h σ (τ * υ)) := by
    intro σ τ υ
    have hs : ∀ x : ↥S,
        ((h σ τ).comp (h (σ * τ) υ)) (g₀ (σ * τ * υ) x) =
          ((conj σ (h τ υ)).comp (h σ (τ * υ))) (g₀ (σ * τ * υ) x) := by
      intro x
      change h σ τ (h (σ * τ) υ (g₀ ((σ * τ) * υ) x)) =
        g₀ σ (h τ υ ((g₀ σ).symm (h σ (τ * υ) (g₀ (σ * τ * υ) x))))
      have ha : ∀ a b y, h a b (g₀ (a * b) y) = g₀ a (g₀ b y) := fun a b y => by
        change g₀ a (g₀ b ((g₀ (a * b)).symm (g₀ (a * b) y))) = g₀ a (g₀ b y)
        rw [(g₀ (a * b)).symm_apply_apply]
      rw [ha (σ * τ) υ x, ha σ τ (g₀ υ x), show σ * τ * υ = σ * (τ * υ) from mul_assoc σ τ υ,
        ha σ (τ * υ) x, (g₀ σ).symm_apply_apply, ha τ υ x]
    apply LinearMap.ext
    intro x
    have hsurj := hs ((g₀ (σ * τ * υ)).symm x)
    rw [(g₀ (σ * τ * υ)).apply_symm_apply] at hsurj
    exact hsurj
  let L : G → G → Module.End ℝ ↥S := fun σ τ => funcOp Real.log (h σ τ) (c σ τ)
  have hL_apply : ∀ σ τ i, L σ τ (eS i) = Real.log (c σ τ i) • eS i :=
    fun σ τ i => funcOp_apply eS Real.log (h σ τ) (c σ τ) (hh_apply σ τ) i
  have hL_cocycle : ∀ σ τ υ : G, L σ τ + L (σ * τ) υ = L σ (τ * υ) + conj σ (L τ υ) := by
    intro σ τ υ
    refine linearMap_eq_of_eq_on_span eS hS_span _ _ fun i => ?_
    have heq := congrArg (fun M : Module.End ℝ ↥S => M (eS i)) (hcocycle_mul σ τ υ)
    simp only [LinearMap.comp_apply, hh_apply, hconj_eig σ (h τ υ) (c τ υ) (hh_apply τ υ) i,
      map_smul, smul_smul] at heq
    have hce : c (σ * τ) υ i * c σ τ i = c σ (τ * υ) i * c τ υ (σ.1⁻¹ i) :=
      smul_left_injective ℝ (heS_ne i) heq
    have hlog : Real.log (c σ τ i) + Real.log (c (σ * τ) υ i) =
        Real.log (c σ (τ * υ) i) + Real.log (c τ υ (σ.1⁻¹ i)) := by
      rw [← Real.log_mul (hc_pos σ τ i).ne' (hc_pos (σ * τ) υ i).ne',
        ← Real.log_mul (hc_pos σ (τ * υ) i).ne' (hc_pos τ υ _).ne', mul_comm (c σ τ i), hce]
    simp only [LinearMap.add_apply, hL_apply,
      hconj_eig σ (L τ υ) (fun j => Real.log (c τ υ j)) (hL_apply τ υ) i, ← add_smul, hlog]
  let nG : ℝ := (Fintype.card G : ℝ)
  have hnG_pos : 0 < nG := Nat.cast_pos.mpr Fintype.card_pos
  let f : G → Module.End ℝ ↥S := fun σ => nG⁻¹ • ∑ υ : G, L σ υ
  let b : G → V → ℝ := fun σ i => nG⁻¹ * ∑ υ : G, Real.log (c σ υ i)
  have hf_apply : ∀ σ i, f σ (eS i) = b σ i • eS i := by
    intro σ i
    simp only [f, b, LinearMap.smul_apply, LinearMap.sum_apply, hL_apply, ← Finset.sum_smul,
      smul_smul]
  have hf_cob : ∀ σ τ : G, L σ τ = f σ + conj σ (f τ) - f (σ * τ) := by
    intro σ τ
    have hsum : ∑ υ : G, (L σ τ + L (σ * τ) υ) = ∑ υ : G, (L σ (τ * υ) + conj σ (L τ υ)) :=
      Finset.sum_congr rfl fun υ _ => hL_cocycle σ τ υ
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, ← map_sum] at hsum
    have hshift : ∑ υ : G, L σ (τ * υ) = ∑ υ : G, L σ υ :=
      Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun υ => rfl
    rw [hshift] at hsum
    have hsum' := congrArg (fun M : Module.End ℝ ↥S => nG⁻¹ • M) hsum
    simp only [smul_add, smul_smul, ← map_smul (conj σ)] at hsum'
    rw [show nG⁻¹ * (Fintype.card G : ℝ) = 1 from inv_mul_cancel₀ hnG_pos.ne', one_smul] at hsum'
    change L σ τ + f (σ * τ) = f σ + conj σ (f τ) at hsum'
    refine linearMap_eq_of_eq_on_span eS hS_span _ _ fun i => ?_
    have hi := congrArg (fun M : Module.End ℝ ↥S => M (eS i)) hsum'
    simp only [LinearMap.add_apply, LinearMap.sub_apply] at hi ⊢
    exact eq_sub_of_add_eq hi
  let E : G → Module.End ℝ ↥S := fun σ => funcOp Real.exp (-f σ) (fun i => -b σ i)
  have hE_apply : ∀ σ i, E σ (eS i) = Real.exp (-b σ i) • eS i := fun σ i =>
    funcOp_apply eS Real.exp (-f σ) (fun j => -b σ j)
      (fun j => by simp [hf_apply, neg_smul]) i
  let ρ₀ : G → Module.End ℝ ↥S := fun σ => (E σ).comp (g₀ σ).toLinearMap
  have hρ₀_mul : ∀ σ τ : G, ρ₀ σ ∘ₗ ρ₀ τ = ρ₀ (σ * τ) := by
    intro σ τ
    refine linearMap_eq_of_eq_on_span eS hS_span _ _ fun i => ?_
    change E σ (g₀ σ (E τ (g₀ τ (eS i)))) = E (σ * τ) (g₀ (σ * τ) (eS i))
    have hleft : E σ (g₀ σ (E τ (g₀ τ (eS i)))) =
        (a₀ τ i * a₀ σ (τ.1 i) *
          Real.exp (-b τ (τ.1 i) - b σ ((σ * τ).1 i))) • eS ((σ * τ).1 i) := by
      rw [(hg₀ τ i).2, map_smul, hE_apply τ (τ.1 i), map_smul, map_smul,
        map_smul (g₀ σ), (hg₀ σ (τ.1 i)).2, map_smul, map_smul,
        hE_apply σ (σ.1 (τ.1 i)), smul_smul, smul_smul, smul_smul]
      change _ = _ • eS (σ.1 (τ.1 i))
      congr 1
      have hexp : Real.exp (-b τ (τ.1 i)) * Real.exp (-b σ (σ.1 (τ.1 i))) =
          Real.exp (-b τ (τ.1 i) - b σ ((σ * τ).1 i)) := by
        rw [← Real.exp_add]
        congr 1
      calc
        _ = (a₀ τ i * a₀ σ (τ.1 i)) *
            (Real.exp (-b τ (τ.1 i)) * Real.exp (-b σ (σ.1 (τ.1 i)))) := by ring
        _ = _ := by rw [hexp]
    let j := (σ * τ).1 i
    have hcob_j : Real.log (c σ τ j) = b σ j + b τ (σ.1⁻¹ j) - b (σ * τ) j := by
      have h1 := congrArg (fun M : Module.End ℝ ↥S => M (eS j)) (hf_cob σ τ)
      simp only [LinearMap.sub_apply, LinearMap.add_apply, hL_apply, hf_apply,
        hconj_eig σ (f τ) (b τ) (hf_apply τ) j, ← add_smul, ← sub_smul] at h1
      exact smul_left_injective ℝ (heS_ne j) h1
    have hσj : σ.1⁻¹ j = τ.1 i := by
      dsimp [j]
      change σ.1⁻¹ (σ.1 (τ.1 i)) = τ.1 i
      exact Equiv.symm_apply_apply σ.1 (τ.1 i)
    rw [hσj] at hcob_j
    have hcoeff : a₀ τ i * a₀ σ (τ.1 i) * Real.exp (-b τ (τ.1 i) - b σ j) =
        a₀ (σ * τ) i * Real.exp (-b (σ * τ) j) := by
      have hcval : c σ τ j = (a₀ (σ * τ) i)⁻¹ * a₀ τ i * a₀ σ (τ.1 i) := by
        have hj1 : (σ * τ).1⁻¹ j = i := Equiv.symm_apply_apply (σ * τ).1 i
        have hσj' : σ.1⁻¹ j = τ.1 i := hσj
        change (a₀ (σ * τ) ((σ * τ).1⁻¹ j))⁻¹ * a₀ τ ((σ * τ).1⁻¹ j) * a₀ σ (σ.1⁻¹ j) = _
        rw [hj1, hσj']
      have hcexp : c σ τ j = Real.exp (b σ j + b τ (τ.1 i) - b (σ * τ) j) := by
        rw [← hcob_j, Real.exp_log (hc_pos σ τ j)]
      rw [hcval] at hcexp
      have ha_ne : a₀ (σ * τ) i ≠ 0 := (hg₀ (σ * τ) i).1.ne'
      calc
        a₀ τ i * a₀ σ (τ.1 i) * Real.exp (-b τ (τ.1 i) - b σ j)
          = a₀ (σ * τ) i * ((a₀ (σ * τ) i)⁻¹ * a₀ τ i * a₀ σ (τ.1 i)) *
              Real.exp (-b τ (τ.1 i) - b σ j) := by
                field_simp
        _ = a₀ (σ * τ) i * Real.exp (b σ j + b τ (τ.1 i) - b (σ * τ) j) *
              Real.exp (-b τ (τ.1 i) - b σ j) := by rw [hcexp]
        _ = a₀ (σ * τ) i * (Real.exp (b σ j + b τ (τ.1 i) - b (σ * τ) j) *
              Real.exp (-b τ (τ.1 i) - b σ j)) := by ring
        _ = a₀ (σ * τ) i * Real.exp (-b (σ * τ) j) := by
              rw [← Real.exp_add]
              congr 2
              ring
    rw [hleft, hcoeff]
    change _ = E (σ * τ) (g₀ (σ * τ) (eS i))
    rw [(hg₀ (σ * τ) i).2, map_smul, hE_apply (σ * τ) ((σ * τ).1 i), smul_smul]
  have hρ₀_one : ρ₀ 1 = LinearMap.id := by
    refine linearMap_eq_of_eq_on_span eS hS_span _ _ fun i => ?_
    have hL1 : L 1 1 = f 1 := by
      have hcob1 := hf_cob 1 1
      have hconj1 : conj 1 (f 1) = f 1 := by
        refine linearMap_eq_of_eq_on_span eS hS_span _ _ fun j => ?_
        rw [hconj_eig 1 (f 1) (b 1) (hf_apply 1) j, hf_apply 1 j]
        rfl
      rw [hconj1, mul_one] at hcob1
      rw [hcob1]
      exact add_sub_cancel_right (f 1) (f 1)
    have hb1 : b 1 i = Real.log (a₀ 1 i) := by
      have h1 := congrArg (fun M : Module.End ℝ ↥S => M (eS i)) hL1
      rw [hL_apply, hf_apply] at h1
      have heq := smul_left_injective ℝ (heS_ne i) h1
      have hc1 : c 1 1 i = a₀ 1 i := by
        have h11 : (1 * 1 : G) = 1 := mul_one 1
        have h1i : (1 : G).1⁻¹ i = i := by
          calc
            (1 : G).1⁻¹ i = (1 : G).1⁻¹ ((1 : G).1 i) := rfl
            _ = i := Equiv.symm_apply_apply (1 : G).1 i
        change (a₀ (1 * 1) ((1 * 1 : G).1⁻¹ i))⁻¹ * a₀ 1 ((1 * 1 : G).1⁻¹ i) *
            a₀ 1 ((1 : G).1⁻¹ i) = a₀ 1 i
        rw [h11, h1i, inv_mul_cancel₀ (hg₀ 1 i).1.ne', one_mul]
      rw [hc1] at heq
      exact heq.symm
    change E 1 (g₀ 1 (eS i)) = eS i
    have h1g : (1 : G).1 i = i := rfl
    rw [(hg₀ 1 i).2, h1g, map_smul, hE_apply 1 i, smul_smul, hb1, Real.exp_neg,
      Real.exp_log (hg₀ 1 i).1, mul_inv_cancel₀ (hg₀ 1 i).1.ne', one_smul]
  let ρ : G →* (↥S ≃ₗ[ℝ] ↥S) :=
    { toFun := fun σ =>
        { toFun := ρ₀ σ
          map_add' := (ρ₀ σ).map_add
          map_smul' := (ρ₀ σ).map_smul
          invFun := ρ₀ σ⁻¹
          left_inv := fun x => by
            change (ρ₀ σ⁻¹ ∘ₗ ρ₀ σ) x = x
            rw [hρ₀_mul, inv_mul_cancel, hρ₀_one, LinearMap.id_apply]
          right_inv := fun x => by
            change (ρ₀ σ ∘ₗ ρ₀ σ⁻¹) x = x
            rw [hρ₀_mul, mul_inv_cancel, hρ₀_one, LinearMap.id_apply] }
      map_one' := LinearEquiv.ext fun x => by
        change ρ₀ 1 x = x
        rw [hρ₀_one, LinearMap.id_apply]
      map_mul' := fun σ τ => LinearEquiv.ext fun x => by
        change ρ₀ (σ * τ) x = ρ₀ σ (ρ₀ τ x)
        rw [← hρ₀_mul]
        rfl }
  let α : G → V → ℝ := fun σ i => a₀ σ i * Real.exp (-b σ (σ.1 i))
  have hα_pos : ∀ σ i, 0 < α σ i := fun σ i =>
    mul_pos (hg₀ σ i).1 (Real.exp_pos _)
  have hρ_apply : ∀ σ i, ρ σ (eS i) = α σ i • eS (σ.1 i) := by
    intro σ i
    change E σ (g₀ σ (eS i)) = α σ i • eS (σ.1 i)
    rw [(hg₀ σ i).2, map_smul, hE_apply σ (σ.1 i), smul_smul]
  let pi1 : ↥S →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ (Space d)).comp S.subtype
  let ell : ↥S →ₗ[ℝ] ℝ := ∑ σ : G, pi1.comp (ρ σ).toLinearMap
  have hell_inv : ∀ σ : G, ∀ y : ↥S, ell (ρ σ y) = ell y := by
    intro σ y
    simp only [ell, LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
    change pi1 (ρ τ (ρ σ y)) = pi1 (ρ (τ * σ) y)
    rw [map_mul]
    rfl
  have hell_pos : ∀ i : V, 0 < ell (eS i) := by
    intro i
    simp only [ell, LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine Finset.sum_pos (fun σ _ => ?_) Finset.univ_nonempty
    rw [hρ_apply, map_smul, smul_eq_mul]
    have hpi : pi1 (eS (σ.1 i)) = 1 := rfl
    rw [hpi, mul_one]
    exact hα_pos σ i
  let p_raw : ↥S := ∑ i : V, ∑ σ : G, ρ σ (eS i)
  have hp_raw_inv : ∀ τ : G, ρ τ p_raw = p_raw := by
    intro τ
    simp only [p_raw, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    change ρ τ (ρ σ (eS i)) = ρ (τ * σ) (eS i)
    rw [map_mul]
    rfl
  have hell_praw : 0 < ell p_raw := by
    simp only [p_raw, map_sum, hell_inv]
    refine Finset.sum_pos (fun i _ => Finset.sum_pos (fun _ _ => hell_pos i)
      Finset.univ_nonempty) Finset.univ_nonempty
  let p₀ : ↥S := (ell p_raw)⁻¹ • p_raw
  have hp₀_ell : ell p₀ = 1 := by
    simp only [p₀, map_smul, smul_eq_mul, inv_mul_cancel₀ hell_praw.ne']
  have hp₀_inv : ∀ τ : G, ρ τ p₀ = p₀ := fun τ => by
    simp only [p₀, map_smul, hp_raw_inv]
  let K : Submodule ℝ ↥S := LinearMap.ker ell
  have hK_mem : ∀ y : ↥S, y - ell y • p₀ ∈ K := fun y => by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hp₀_ell, mul_one, sub_self]
  obtain ⟨W, hSW⟩ := S.exists_isCompl
  have : FiniteDimensional ℝ (Homogeneous d) := inferInstance
  have : FiniteDimensional ℝ ↥S := inferInstance
  have : FiniteDimensional ℝ ↥K := inferInstance
  have : FiniteDimensional ℝ ↥W := inferInstance
  have : Module.Free ℝ ↥K := Module.Free.of_divisionRing ℝ ↥K
  have : Module.Free ℝ ↥W := Module.Free.of_divisionRing ℝ ↥W
  have hell_range : LinearMap.range ell = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    exact ⟨r • p₀, by simp [hp₀_ell]⟩
  have hfin_K : 1 + Module.finrank ℝ K = Module.finrank ℝ ↥S := by
    have h := LinearMap.finrank_range_add_finrank_ker ell
    rw [hell_range, finrank_top, Module.finrank_self] at h
    exact h
  have hfin_SW : Module.finrank ℝ ↥S + Module.finrank ℝ ↥W = 1 + d := by
    have h1 := (S.prodEquivOfIsCompl W hSW).finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fin_fun] at h1
    exact h1
  have hfin_KW : Module.finrank ℝ (↥K × ↥W) = Module.finrank ℝ (Space d) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
    omega
  let ψ : (↥K × ↥W) ≃ₗ[ℝ] Space d := LinearEquiv.ofFinrankEq _ _ hfin_KW
  let T_aux : (↥S × ↥W) ≃ₗ[ℝ] Homogeneous d :=
    { toFun := fun sw => (ell sw.1, ψ (⟨sw.1 - ell sw.1 • p₀, hK_mem sw.1⟩, sw.2))
      map_add' := fun x y => by
        apply Prod.ext
        · simp [map_add]
        · change ψ (⟨(x.1 + y.1) - ell (x.1 + y.1) • p₀, hK_mem (x.1 + y.1)⟩, x.2 + y.2) =
            ψ (⟨x.1 - ell x.1 • p₀, hK_mem x.1⟩, x.2) +
            ψ (⟨y.1 - ell y.1 • p₀, hK_mem y.1⟩, y.2)
          rw [← ψ.map_add]
          congr 1
          apply Prod.ext
          · apply Subtype.ext
            change (x.1 + y.1) - ell (x.1 + y.1) • p₀ =
              (x.1 - ell x.1 • p₀) + (y.1 - ell y.1 • p₀)
            rw [map_add, add_smul]
            abel
          · rfl
      map_smul' := fun r x => by
        apply Prod.ext
        · simp [map_smul, smul_eq_mul]
        · change ψ (⟨r • x.1 - ell (r • x.1) • p₀, hK_mem (r • x.1)⟩, r • x.2) =
            r • ψ (⟨x.1 - ell x.1 • p₀, hK_mem x.1⟩, x.2)
          rw [← ψ.map_smul]
          congr 1
          apply Prod.ext
          · apply Subtype.ext
            change r • x.1 - ell (r • x.1) • p₀ = r • (x.1 - ell x.1 • p₀)
            rw [map_smul, smul_eq_mul, mul_smul, smul_sub]
          · rfl
      invFun := fun cv => (cv.1 • p₀ + (ψ.symm cv.2).1.val, (ψ.symm cv.2).2)
      left_inv := fun ⟨s₀, w₀⟩ => by
        apply Prod.ext
        · simp only [ψ.symm_apply_apply]
          abel
        · simp [ψ.symm_apply_apply]
      right_inv := fun ⟨c₀, v₀⟩ => by
        have hk : ell (ψ.symm v₀).1.val = 0 := LinearMap.mem_ker.mp (ψ.symm v₀).1.2
        have hsub : (c₀ • p₀ + (ψ.symm v₀).1.val) -
            ell (c₀ • p₀ + (ψ.symm v₀).1.val) • p₀ = (ψ.symm v₀).1.val := by
          simp [map_add, map_smul, hp₀_ell, hk]
        have hpair : (⟨(c₀ • p₀ + (ψ.symm v₀).1.val) -
            ell (c₀ • p₀ + (ψ.symm v₀).1.val) • p₀,
            hK_mem (c₀ • p₀ + (ψ.symm v₀).1.val)⟩, (ψ.symm v₀).2) = ψ.symm v₀ := by
          apply Prod.ext
          · apply Subtype.ext
            exact hsub
          · rfl
        apply Prod.ext
        · simp [map_add, map_smul, hp₀_ell, hk]
        · change ψ (⟨(c₀ • p₀ + (ψ.symm v₀).1.val) -
            ell (c₀ • p₀ + (ψ.symm v₀).1.val) • p₀,
            hK_mem (c₀ • p₀ + (ψ.symm v₀).1.val)⟩, (ψ.symm v₀).2) = v₀
          rw [hpair, ψ.apply_symm_apply] }
  let T : Homogeneous d ≃ₗ[ℝ] Homogeneous d :=
    (S.prodEquivOfIsCompl W hSW).symm.trans T_aux
  have hT_S : ∀ y : ↥S, T y.val = (ell y, ψ (⟨y - ell y • p₀, hK_mem y⟩, 0)) := by
    intro y
    have hsw : (S.prodEquivOfIsCompl W hSW).symm y.val = (y, 0) := by
      apply (S.prodEquivOfIsCompl W hSW).injective
      rw [(S.prodEquivOfIsCompl W hSW).apply_symm_apply]
      change y.val = y.val + (0 : ↥W).val
      simp
    change T_aux ((S.prodEquivOfIsCompl W hSW).symm y.val) = _
    rw [hsw]
    rfl
  have hT_pos : ∀ x ∈ P, 0 < (T (lift x)).1 := by
    have hconv : Convex ℝ {x : Space d | 0 < (T (lift x)).1} := by
      intro x hx y hy a b ha hb hab
      have hlift : lift (a • x + b • y) = a • lift x + b • lift y := by
        apply Prod.ext <;> simp [lift, hab]
      change 0 < (T (lift (a • x + b • y))).1
      rw [hlift, map_add, map_smul, map_smul]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp only [zero_add] at hab
        subst hab
        simpa using hy
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb (le_of_lt hy))
    rw [hP_hull]
    refine convexHull_min (fun v hv => ?_) hconv
    change 0 < (T (lift v)).1
    have hT := hT_S (eS ⟨v, hv⟩)
    change T (lift v) = _ at hT
    rw [hT]
    exact hell_pos ⟨v, hv⟩
  refine ⟨T, hT_pos, fun σ => ?_⟩
  constructor
  · intro hproj
    have hσG : σ ∈ G := (projectiveAction_conj (fun v : V => v.val) T
      (fun v => hT_pos v.val (extremePoints_subset v.2)) σ).mp hproj
    let gS : ↥S ≃ₗ[ℝ] ↥S := ρ ⟨σ, hσG⟩
    have hK_pres : ∀ y ∈ K, gS y ∈ K := by
      intro y hy
      rw [LinearMap.mem_ker] at hy ⊢
      rw [hell_inv, hy]
    let gK : ↥K ≃ₗ[ℝ] ↥K :=
      { toFun := fun y => ⟨gS y.val, hK_pres y.val y.2⟩
        map_add' := fun x y => Subtype.ext (gS.map_add x.val y.val)
        map_smul' := fun r x => Subtype.ext (gS.map_smul r x.val)
        invFun := fun y =>
          ⟨(ρ ⟨σ, hσG⟩⁻¹) y.val, by
            rw [LinearMap.mem_ker, hell_inv]
            exact y.2⟩
        left_inv := fun y => Subtype.ext <| by
          change (ρ₀ ⟨σ, hσG⟩⁻¹ ∘ₗ ρ₀ ⟨σ, hσG⟩) y.val = y.val
          rw [hρ₀_mul, inv_mul_cancel, hρ₀_one, LinearMap.id_apply]
        right_inv := fun y => Subtype.ext <| by
          change (ρ₀ ⟨σ, hσG⟩ ∘ₗ ρ₀ ⟨σ, hσG⟩⁻¹) y.val = y.val
          rw [hρ₀_mul, mul_inv_cancel, hρ₀_one, LinearMap.id_apply] }
    let g : Space d ≃ₗ[ℝ] Space d :=
      ψ.symm.trans ((gK.prodCongr (LinearEquiv.refl ℝ ↥W)).trans ψ)
    refine ⟨g, fun i => ?_⟩
    have hTe : ∀ j : V, project (T (lift j.val)) =
        (ell (eS j))⁻¹ • ψ (⟨eS j - ell (eS j) • p₀, hK_mem (eS j)⟩, 0) := by
      intro j
      have h := hT_S (eS j)
      change T (lift j.val) = (ell (eS j), ψ (⟨eS j - ell (eS j) • p₀, hK_mem (eS j)⟩, 0)) at h
      simp [project, h]
    have hα_ell : ell (eS i) = α ⟨σ, hσG⟩ i * ell (eS (σ i)) := by
      calc
        ell (eS i) = ell (gS (eS i)) := (hell_inv ⟨σ, hσG⟩ (eS i)).symm
        _ = ell (α ⟨σ, hσG⟩ i • eS (σ i)) := by rw [hρ_apply ⟨σ, hσG⟩ i]
        _ = α ⟨σ, hσG⟩ i * ell (eS (σ i)) := by rw [map_smul, smul_eq_mul]
    dsimp only
    rw [hTe i, hTe (σ i), map_smul]
    have hg_val : g (ψ (⟨eS i - ell (eS i) • p₀, hK_mem (eS i)⟩, 0)) =
        α ⟨σ, hσG⟩ i • ψ (⟨eS (σ i) - ell (eS (σ i)) • p₀, hK_mem (eS (σ i))⟩, 0) := by
      dsimp [g]
      rw [ψ.symm_apply_apply]
      change ψ (gK ⟨eS i - ell (eS i) • p₀, hK_mem (eS i)⟩, (LinearEquiv.refl ℝ ↥W) 0) = _
      rw [← map_smul]
      congr 1
      apply Prod.ext
      · apply Subtype.ext
        change gS (eS i - ell (eS i) • p₀) = α ⟨σ, hσG⟩ i • (eS (σ i) - ell (eS (σ i)) • p₀)
        rw [map_sub, map_smul, hρ_apply ⟨σ, hσG⟩ i, hp₀_inv ⟨σ, hσG⟩, hα_ell, smul_sub]
        conv_rhs => rw [smul_smul]
      · simp
    rw [hg_val, smul_smul, hα_ell]
    congr 1
    have ha : α ⟨σ, hσG⟩ i ≠ 0 := (hα_pos ⟨σ, hσG⟩ i).ne'
    have he : ell (eS (σ i)) ≠ 0 := (hell_pos (σ i)).ne'
    field_simp
  · rintro ⟨g, hg⟩
    refine ⟨LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) g, fun i => ⟨1, one_pos, ?_⟩⟩
    apply Prod.ext
    · simp [lift]
    · change g (project (T (lift i.val))) = 1 • project (T (lift (σ i).val))
      rw [hg i, one_smul]

end OMA.P_mo_387230

theorem OMA.solution : type_of% @OMA.S_mo_387230.main :=
  OMA.P_mo_387230.solution_main
