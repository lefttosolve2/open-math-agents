import OMAStatements.S_mo_387230

open OMA.S_mo_387230

open scoped BigOperators

private theorem inverse_on_rays {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    {v : ι → V} {σ : Equiv.Perm ι} {g : V ≃ₗ[ℝ] V} {a : ι → ℝ}
    (h : ∀ i, g (v i) = Real.exp (a i) • v (σ i)) (i : ι) :
    g.symm (v i) = Real.exp (-a (σ.symm i)) • v (σ.symm i) := by
  apply g.injective
  rw [g.apply_symm_apply, map_smul, h, σ.apply_symm_apply, smul_smul,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

private noncomputable def rayPermutations {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (v : ι → V) : Subgroup (Equiv.Perm ι) where
  carrier := {σ | ∃ (g : V ≃ₗ[ℝ] V) (a : ι → ℝ),
    ∀ i, g (v i) = Real.exp (a i) • v (σ i)}
  one_mem' := ⟨LinearEquiv.refl ℝ V, fun _ => 0, by simp⟩
  mul_mem' := by
    rintro σ τ ⟨g, a, hg⟩ ⟨h, b, hh⟩
    refine ⟨h.trans g, fun i => b i + a (τ i), fun i => ?_⟩
    rw [LinearEquiv.trans_apply, hh, map_smul, hg, Real.exp_add, mul_smul]
    rfl
  inv_mem' := by
    rintro σ ⟨g, a, hg⟩
    exact ⟨g.symm, fun i => -a (σ.symm i), inverse_on_rays hg⟩

private theorem map_eigenvalues {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    {v : ι → V} (g : Module.End ℝ V) {a : ι → ℝ}
    (h : ∀ i, g (v i) = a i • v i) (f : ℝ → ℝ) :
    ∃ k : Module.End ℝ V, ∀ i, k (v i) = f (a i) • v i := by
  classical
  let nodes := Finset.univ.image a
  let p := Lagrange.interpolate nodes id f
  refine ⟨Polynomial.aeval g p, fun i => ?_⟩
  have hi : a i ∈ nodes := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hp : p.eval (a i) = f (a i) :=
    Lagrange.eval_interpolate_at_node f (fun _ _ _ _ he => he) hi
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul (p := p) (h i), hp]

/-- Positive rescaling makes all realizable vertex permutations linear on the lifts. -/
private theorem normalize_rays {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (v : ι → V) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
      ∀ σ : rayPermutations v, ∃ L : Module.End ℝ V,
        ∀ i, L (c i • v i) = c (σ.1 i) • v (σ.1 i) := by
  classical
  let G := rayPermutations v
  letI : Fintype G := Fintype.ofFinite G
  have existsLift (σ : G) :
      ∃ (g : V ≃ₗ[ℝ] V) (a : ι → ℝ), ∀ i, g (v i) = Real.exp (a i) • v (σ.1 i) :=
    σ.2
  choose g a ha using existsLift
  let n : ℝ := Fintype.card G
  have hn : n ≠ 0 := by
    change (Fintype.card G : ℝ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  let b (i : ι) : ℝ := (∑ τ : G, a τ i) / n
  refine ⟨fun i => Real.exp (-b i), fun i => Real.exp_pos _, fun σ => ?_⟩
  -- The chosen lifts of τ and σ compose to a lift of τ * σ up to a map fixing every ray.
  let k (τ : G) (i : ι) : ℝ := a σ i + a τ (σ.1 i) - a (τ * σ) i
  have kernelLift (τ : G) : ∃ L : Module.End ℝ V, ∀ i, L (v i) = k τ i • v i := by
    let D : V ≃ₗ[ℝ] V := ((g σ).trans (g τ)).trans (g (τ * σ)).symm
    have hD (i : ι) : D (v i) = Real.exp (k τ i) • v i := by
      apply (g (τ * σ)).injective
      change (g (τ * σ)) ((g (τ * σ)).symm (g τ (g σ (v i)))) =
        (g (τ * σ)) (Real.exp (k τ i) • v i)
      rw [LinearEquiv.apply_symm_apply, ha σ, map_smul, ha τ, map_smul, ha (τ * σ),
        smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add]
      change Real.exp (a σ i + a τ (σ.1 i)) • v (τ.1 (σ.1 i)) =
        Real.exp (k τ i + a (τ * σ) i) • v (τ.1 (σ.1 i))
      rw [show k τ i + a (τ * σ) i = a σ i + a τ (σ.1 i) by dsimp [k]; ring]
    obtain ⟨L, hL⟩ := map_eigenvalues D.toLinearMap hD Real.log
    exact ⟨L, fun i => by rw [hL, Real.log_exp]⟩
  choose D hD using kernelLift
  -- Interpolation lets us average the logarithms of the scale factors as eigenvalues.
  let A : Module.End ℝ V := n⁻¹ • ∑ τ : G, D τ
  have hA (i : ι) : A (v i) = (a σ i + b (σ.1 i) - b i) • v i := by
    change (n⁻¹ • ∑ τ : G, D τ) (v i) = _
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, hD, ← Finset.sum_smul, smul_smul]
    have hsum : (∑ τ : G, a (τ * σ) i) = ∑ τ : G, a τ i :=
      Equiv.sum_comp (Equiv.mulRight σ) (fun τ => a τ i)
    simp only [k, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hsum]
    congr 1
    dsimp [b]
    field_simp
    rfl
  obtain ⟨B, hB⟩ := map_eigenvalues A hA (fun t => Real.exp (-t))
  refine ⟨(g σ).toLinearMap.comp B, fun i => ?_⟩
  simp only [LinearMap.comp_apply, map_smul, hB, LinearEquiv.coe_coe, ha, smul_smul,
    ← Real.exp_add]
  rw [show -b i + (-(a σ i + b (σ.1 i) - b i) + a σ i) = -b (σ.1 i) by ring]


private theorem extend_permutation {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (v : ι → V) (σ : Equiv.Perm ι) (f g : Module.End ℝ V)
    (hf : ∀ i, f (v i) = v (σ i)) (hg : ∀ i, g (v i) = v (σ.symm i)) :
    ∃ e : V ≃ₗ[ℝ] V, ∀ i, e (v i) = v (σ i) := by
  let W := Submodule.span ℝ (Set.range v)
  have hv (i : ι) : v i ∈ W := Submodule.subset_span ⟨i, rfl⟩
  have hW : W.map f ≤ W := (Submodule.map_span_le ..).mpr (by
    rintro _ ⟨i, rfl⟩
    rw [hf]
    exact hv _)
  let fW : W →ₗ[ℝ] W := f.restrict (fun x hx => hW (Submodule.mem_map_of_mem hx))
  have hinv : W ≤ LinearMap.ker (g.comp f - LinearMap.id) := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    change g (f (v i)) - v i = 0
    rw [hf, hg, σ.symm_apply_apply, sub_self])
  have hleft (x : W) : g (f x) = x := sub_eq_zero.mp (hinv x.property)
  have hinj : Function.Injective fW := by
    intro x y hxy
    have hxy' := congrArg (fun z : W => g z) hxy
    change g (f x) = g (f y) at hxy'
    exact Subtype.ext ((hleft x).symm.trans (hxy'.trans (hleft y)))
  let eW := LinearEquiv.ofBijective fW ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨U, hU⟩ := W.exists_isCompl
  let D := W.prodEquivOfIsCompl U hU
  let e := (D.symm.trans (eW.prodCongr (LinearEquiv.refl ℝ U))).trans D
  refine ⟨e, fun i => ?_⟩
  have hD (j : ι) : D (⟨v j, hv j⟩, 0) = v j := by simp [D]
  have hWe : eW ⟨v i, hv i⟩ = ⟨v (σ i), hv (σ i)⟩ := Subtype.ext (hf i)
  conv_lhs => rw [← hD i]
  change D (eW (D.symm (D (⟨v i, hv i⟩, 0))).1, (D.symm (D (⟨v i, hv i⟩, 0))).2) = _
  rw [D.symm_apply_apply, hWe, hD]

private theorem project_smul {d : ℕ} {a : ℝ} (ha : a ≠ 0) (x : Homogeneous d) :
    project (a • x) = project x := by
  change (a * x.1)⁻¹ • (a • x.2) = x.1⁻¹ • x.2
  rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha, mul_one]

private theorem choose_chart {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → Space d) :
    ∃ T : Homogeneous d ≃ₗ[ℝ] Homogeneous d,
      (∀ i, 0 < (T (lift (x i))).1) ∧
      ∀ σ : rayPermutations (lift ∘ x),
        LinearAction (fun i => project (T (lift (x i)))) σ.1 := by
  classical
  let G := rayPermutations (lift ∘ x)
  letI : Fintype G := Fintype.ofFinite G
  obtain ⟨c, hc, existsMap⟩ := normalize_rays (lift ∘ x)
  let w (i : ι) := c i • lift (x i)
  have hw (i : ι) : 0 < (w i).1 := by simpa [w, lift, smul_eq_mul] using hc i
  have existsMap' (σ : G) : ∃ L : Module.End ℝ (Homogeneous d),
      ∀ i, L (w i) = w (σ.1 i) := existsMap σ
  choose L hL using existsMap'
  let v := ∑ i, w i
  let fst := LinearMap.fst ℝ ℝ (Space d)
  let snd := LinearMap.snd ℝ ℝ (Space d)
  let h : Homogeneous d →ₗ[ℝ] ℝ := ∑ σ : G, fst.comp (L σ)
  have hv : 0 < v.1 := by
    change 0 < fst (∑ i, w i)
    rw [map_sum]
    exact Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hpos (i : ι) : 0 < h (w i) := by
    simp only [h, LinearMap.sum_apply, LinearMap.comp_apply, hL]
    exact Finset.sum_pos (fun σ _ => hw (σ.1 i)) Finset.univ_nonempty
  have hvh : 0 < h v := by
    rw [show v = ∑ i, w i by rfl, map_sum]
    exact Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  have hperm (σ : G) (i : ι) : h (w (σ.1 i)) = h (w i) := by
    simp only [h, LinearMap.sum_apply, LinearMap.comp_apply, hL]
    exact Equiv.sum_comp (Equiv.mulRight σ) (fun τ : G => fst (w (τ.1 i)))
  have hLv (σ : G) : L σ v = v := by
    simp only [v, map_sum, hL]
    exact Equiv.sum_comp σ.1 w
  -- The new chart uses h as its denominator and takes the common fixed ray through v as its origin.
  let q : Homogeneous d →ₗ[ℝ] Space d := snd - fst.smulRight (v.1⁻¹ • v.2)
  have hsplit (z : Homogeneous d) : (0, q z) = z - (z.1 * v.1⁻¹) • v := by
    apply Prod.ext
    · change (0 : ℝ) = z.1 - (z.1 * v.1⁻¹) * v.1
      rw [mul_assoc, inv_mul_cancel₀ hv.ne', mul_one, sub_self]
    · change z.2 - z.1 • (v.1⁻¹ • v.2) = z.2 - (z.1 * v.1⁻¹) • v.2
      rw [smul_smul]
  have hqv : q v = 0 := by
    have eq := hsplit v
    rw [mul_inv_cancel₀ hv.ne', one_smul, sub_self] at eq
    exact congrArg Prod.snd eq
  let t := h.prod q
  have ht : Function.Injective t := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hz' : t z = 0 := hz
    have hhz : h z = 0 := congrArg Prod.fst hz'
    have hqz : q z = 0 := congrArg Prod.snd hz'
    have hzv : z = (z.1 * v.1⁻¹) • v := by
      apply sub_eq_zero.mp
      rw [← hsplit, hqz]
      rfl
    have hcoef : (z.1 * v.1⁻¹) * h v = 0 := by
      have eq := congrArg h hzv
      rw [map_smul, smul_eq_mul, hhz] at eq
      exact eq.symm
    rw [hzv, (mul_eq_zero.mp hcoef).resolve_right hvh.ne', zero_smul]
  let T := LinearEquiv.ofBijective t ⟨ht, LinearMap.injective_iff_surjective.mp ht⟩
  have htpos (i : ι) : 0 < (T (lift (x i))).1 := by
    change 0 < h (lift (x i))
    have hp := hpos i
    change 0 < h (c i • lift (x i)) at hp
    rw [map_smul, smul_eq_mul] at hp
    exact pos_of_mul_pos_right hp (hc i).le
  let y (i : ι) := project (T (lift (x i)))
  have hy (i : ι) : y i = (h (w i))⁻¹ • q (w i) := by
    change project (T (lift (x i))) = _
    rw [← project_smul (hc i).ne', ← map_smul]
    rfl
  let f (σ : G) : Module.End ℝ (Space d) :=
    q.comp ((L σ).comp (LinearMap.inr ℝ ℝ (Space d)))
  have hf (σ : G) (i : ι) : f σ (q (w i)) = q (w (σ.1 i)) := by
    change q (L σ (0, q (w i))) = _
    rw [hsplit, map_sub, hL, map_smul, hLv, map_sub]
    simp only [map_smul, hqv, smul_zero, sub_zero]
  have hyf (σ : G) (i : ι) : f σ (y i) = y (σ.1 i) := by
    rw [hy i, hy (σ.1 i), map_smul, hf, hperm σ i]
  refine ⟨T, htpos, fun σ => ?_⟩
  exact extend_permutation y σ.1 (f σ) (f σ⁻¹) (hyf σ) (hyf σ⁻¹)


private theorem lift_project {d : ℕ} (z : Homogeneous d) (hz : z.1 ≠ 0) :
    z.1 • lift (project z) = z := by
  apply Prod.ext
  · change z.1 * 1 = z.1
    exact mul_one _
  · change z.1 • (z.1⁻¹ • z.2) = z.2
    rw [smul_smul, mul_inv_cancel₀ hz, one_smul]

private theorem pullback_action {d : ℕ} {ι : Type*} (x : ι → Space d)
    (T : Homogeneous d ≃ₗ[ℝ] Homogeneous d) (hT : ∀ i, 0 < (T (lift (x i))).1)
    {σ : Equiv.Perm ι} (h : ProjectiveAction (fun i => project (T (lift (x i)))) σ) :
    σ ∈ rayPermutations (lift ∘ x) := by
  let y (i : ι) := project (T (lift (x i)))
  let a (i : ι) := (T (lift (x i))).1
  have ha (i : ι) : 0 < a i := hT i
  have hLift (i : ι) : a i • lift (y i) = T (lift (x i)) :=
    lift_project _ (ha i).ne'
  obtain ⟨g, hg⟩ := h
  choose b hb hgb using hg
  let c (i : ι) := a i * b i / a (σ i)
  refine ⟨(T.trans g).trans T.symm, fun i => Real.log (c i), fun i => ?_⟩
  rw [Real.exp_log (div_pos (mul_pos (ha i) (hb i)) (ha (σ i)))]
  apply T.injective
  rw [LinearEquiv.trans_apply, T.apply_symm_apply, LinearEquiv.trans_apply, map_smul]
  change g (T (lift (x i))) = c i • T (lift (x (σ i)))
  calc
    _ = g (a i • lift (y i)) := congrArg g (hLift i).symm
    _ = (a i * b i) • lift (y (σ i)) := by rw [map_smul, hgb i, smul_smul]
    _ = c i • (a (σ i) • lift (y (σ i))) := by
      rw [smul_smul, div_mul_cancel₀ _ (ha (σ i)).ne']
    _ = _ := congrArg (fun z => c i • z) (hLift (σ i))

private theorem linear_is_projective {d : ℕ} {ι : Type*} {y : ι → Space d}
    {σ : Equiv.Perm ι} (h : LinearAction y σ) : ProjectiveAction y σ := by
  obtain ⟨e, he⟩ := h
  refine ⟨(LinearEquiv.refl ℝ ℝ).prodCongr e, fun i => ⟨1, one_pos, ?_⟩⟩
  simp [lift, he]

private theorem chart_positive_on_hull {d : ℕ} (T : Homogeneous d ≃ₗ[ℝ] Homogeneous d)
    {s : Set (Space d)} (h : ∀ x ∈ s, 0 < (T (lift x)).1) :
    ∀ x ∈ convexHull ℝ s, 0 < (T (lift x)).1 := by
  let Q : Set (Space d) := {x | 0 < (T (lift x)).1}
  have hQ : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab
    change 0 < (T (lift (a • x + b • y))).1
    have hadd : lift (a • x + b • y) = a • lift x + b • lift y := by
      apply Prod.ext
      · change (1 : ℝ) = a * 1 + b * 1
        simpa using hab.symm
      · rfl
    rw [hadd, map_add, map_smul, map_smul]
    change 0 < a * (T (lift x)).1 + b * (T (lift y)).1
    change 0 < (T (lift x)).1 at hx
    change 0 < (T (lift y)).1 at hy
    by_cases ha' : 0 < a
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos (by linarith) hy)
  exact fun x hx => convexHull_min h hQ hx

theorem OMA.solution : type_of% @OMA.S_mo_387230.main := by
  classical
  intro d P hP
  obtain ⟨s, hs⟩ := hP
  have hfinite : (P.extremePoints ℝ).Finite := by
    rw [hs]
    exact s.finite_toSet.subset extremePoints_convexHull_subset
  have hHull : convexHull ℝ (P.extremePoints ℝ) = P := by
    have hcomp : IsCompact P := hs ▸ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hconv : Convex ℝ P := hs ▸ convex_convexHull ℝ (s : Set (Space d))
    have h := closure_convexHull_extremePoints hcomp hconv
    rwa [(hfinite.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at h
  letI : Fintype (P.extremePoints ℝ) := hfinite.fintype
  by_cases h : Nonempty (P.extremePoints ℝ)
  · letI := h
    let x : P.extremePoints ℝ → Space d := Subtype.val
    obtain ⟨T, hT, hAct⟩ := choose_chart x
    refine ⟨T, ?_, fun σ => ⟨fun hg => ?_, linear_is_projective⟩⟩
    · rw [← hHull]
      exact chart_positive_on_hull T (fun z hz => hT ⟨z, hz⟩)
    · exact hAct ⟨σ, pullback_action x T hT hg⟩
  · refine ⟨LinearEquiv.refl ℝ (Homogeneous d), by simp [lift],
      fun σ => ⟨fun _ => ⟨LinearEquiv.refl ℝ (Space d), fun i => (h ⟨i⟩).elim⟩,
        linear_is_projective⟩⟩
