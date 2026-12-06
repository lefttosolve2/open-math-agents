import OMAStatements.S_mo_339483

open Filter OMA.S_mo_339483
open scoped Topology BigOperators

private lemma graph_deriv {m n : ℕ} {φ : Model m → Model n} {x : Model m}
    (hφ : DifferentiableAt ℝ φ x) :
    HasFDerivAt (graphMap φ) ((ContinuousLinearMap.id ℝ (Model m)).prod (fderiv ℝ φ x)) x :=
  (hasFDerivAt_id x).prodMk hφ.hasFDerivAt

private lemma pair_split {m n : ℕ} (D : (Model m × Model n) →L[ℝ] Model n)
    (u : Model m) (w : Model n) : D (u, w) = D (u, 0) + D (0, w) := by
  have h : (u, w) = ((u, 0) : Model m × Model n) + (0, w) := by simp
  conv_lhs => rw [h, map_add]

private lemma apply_const {m n : ℕ} {φ : Model m → Model n} {x v : Model m}
    (hφ : DifferentiableAt ℝ (fderiv ℝ φ) x) :
    HasFDerivAt (fun y => (v, fderiv ℝ φ y v))
      ((0 : Model m →L[ℝ] Model m).prod ((fderiv ℝ (fderiv ℝ φ) x).flip v)) x := by
  have ht := hφ.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hh : HasFDerivAt (fun y => fderiv ℝ φ y v)
      ((fderiv ℝ (fderiv ℝ φ) x).flip v) x := by simpa only [ContinuousLinearMap.comp_zero, zero_add] using ht
  exact (hasFDerivAt_const v x).prodMk hh

private lemma derivatives {m n : ℕ} (G : Model m × Model n → Model n)
    (φ : Model m → Model n) (x : Model m)
    (hG : ContDiff ℝ 2 G) (hφ : ContDiff ℝ 2 φ)
    (hz : ∀ᶠ y in 𝓝 x, G (graphMap φ y) = 0) (v : Model m) :
    fderiv ℝ G (graphMap φ x) (v, fderiv ℝ φ x v) = 0 ∧
    fderiv ℝ G (graphMap φ x) (0, fderiv ℝ (fderiv ℝ φ) x v v) +
      fderiv ℝ (fderiv ℝ G) (graphMap φ x) (v, fderiv ℝ φ x v) (v, fderiv ℝ φ x v) = 0 := by
  have hg₁ := hG.differentiable (by decide)
  have hφ₁ := hφ.differentiable (by decide)
  have hg₂ : Differentiable ℝ (fderiv ℝ G) :=
    (hG.fderiv_right (m := 1) (by decide)).differentiable_one
  have hφ₂ : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by decide)).differentiable_one
  have hc : (fun y : Model m => G (graphMap φ y)) =ᶠ[𝓝 x] (fun _ => 0) := hz
  have hd : (fun y => fderiv ℝ G (graphMap φ y) (v, fderiv ℝ φ y v)) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hc.fderiv (𝕜 := ℝ)] with y hy
    have h := ((hg₁ (graphMap φ y)).hasFDerivAt.comp y (graph_deriv (hφ₁ y))).fderiv
    have h0 : fderiv ℝ (fun z : Model m => G (graphMap φ z)) y = 0 := by
      exact hy.trans (hasFDerivAt_const (0 : Model n) y).fderiv
    exact DFunLike.congr_fun (h.symm.trans h0) v
  refine ⟨hd.eq_of_nhds, ?_⟩
  have ht := ((hg₂ (graphMap φ x)).hasFDerivAt.comp x (graph_deriv (hφ₁ x))).clm_apply
    (apply_const (v := v) (hφ₂ x))
  have hz' := hd.fderiv_eq (𝕜 := ℝ)
  have he := ht.fderiv
  simp only [Function.comp_apply] at he
  rw [he, (hasFDerivAt_const (0 : Model n) x).fderiv] at hz'
  exact DFunLike.congr_fun hz' v

theorem OMA.solution : type_of% @OMA.S_mo_339483.main := by
  intro m n G φ x A ΓM ΓN hG hφ hz hA
  let D := fderiv ℝ G (graphMap φ x)
  have hsplit (u : Model m) (w : Model n) : D (u, w) = D (u, 0) + A w := by
    rw [pair_split D, hA w]
  have hfirst (v : Model m) : D (v, 0) + A (fderiv ℝ φ x v) = 0 := by
    rw [← hsplit]
    exact (derivatives G φ x hG hφ hz v).1
  have hv (v : Model m) : fderiv ℝ φ x v = velocity D A v := by
    apply A.injective
    rw [velocity, map_neg, A.apply_symm_apply]
    exact eq_neg_of_add_eq_zero_right (hfirst v)
  have ht : A (tension φ ΓM ΓN x) = -criterion G (graphMap φ x) A ΓM ΓN := by
    unfold tension criterion
    rw [map_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    let e : Model m := axis i
    let b := fderiv ℝ φ x e
    have h₂ := (derivatives G φ x hG hφ hz e).2
    change D (0, fderiv ℝ (fderiv ℝ φ) x e e) +
      fderiv ℝ (fderiv ℝ G) (graphMap φ x) (e,b) (e,b) = 0 at h₂
    rw [hA] at h₂
    have hM := hfirst (ΓM e e)
    change A (fderiv ℝ (fderiv ℝ φ) x e e + ΓN b b - fderiv ℝ φ x (ΓM e e)) =
      -(fderiv ℝ (fderiv ℝ G) (graphMap φ x) (e, velocity D A e) (e, velocity D A e) -
        D (ΓM e e, ΓN (velocity D A e) (velocity D A e)))
    rw [← hv, hsplit, map_sub, map_add]
    rw [eq_neg_of_add_eq_zero_left h₂, eq_neg_of_add_eq_zero_right hM]
    abel
  constructor
  · intro h
    rw [h, map_zero] at ht
    exact neg_eq_zero.mp ht.symm
  · intro h
    apply A.injective
    simpa [h] using ht
