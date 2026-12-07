import OMAReductions.R_mo_13394_R1
import Mathlib

namespace A9Pietsch

private lemma le_of_sq_le {a b D : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D) (h : a ^ 2 ≤ D * b ^ 2) :
    a ≤ (D + 1) * b := by
  by_contra hlt; push Not at hlt
  have h1 : 0 ≤ (D + 1) * b := mul_nonneg (by linarith) hb
  nlinarith [sq_nonneg (D * b), sq_nonneg b, mul_nonneg hD (sq_nonneg b)]

private abbrev Ball (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] := {f : X →L[ℝ] ℝ // ‖f‖ ≤ 1}
private abbrev BCF (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  BoundedContinuousFunction (Ball X) ℝ

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma ball_abs_le (t : Ball X) (x : X) : |t.1 x| ≤ ‖x‖ := by
  have h := t.1.le_opNorm x
  rw [Real.norm_eq_abs] at h
  exact h.trans (by nlinarith [t.2, norm_nonneg x])

private noncomputable def ev2 (x y : X) : BCF X :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Ball X => t.1 x * t.1 y) (by fun_prop)
    (‖x‖ * ‖y‖) fun t => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (ball_abs_le t x) (ball_abs_le t y) (abs_nonneg _) (norm_nonneg _)

private noncomputable def evl (t : Ball X) : BCF X →ₗ[ℝ] ℝ where
  toFun g := g t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def one1 (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : BCF X :=
  BoundedContinuousFunction.const (Ball X) (1 : ℝ)

private abbrev Pset (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Set (BCF X) :=
  {g | ∃ ε : ℝ, 0 < ε ∧ ∀ t, ε ≤ g t}

private lemma Pset_convex : Convex ℝ (Pset X) := by
  rintro g ⟨ε₁, hε₁, h1⟩ k ⟨ε₂, hε₂, h2⟩ a b ha hb hab
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t => ?_⟩
  show min ε₁ ε₂ ≤ a * g t + b * k t
  have e : min ε₁ ε₂ = a * min ε₁ ε₂ + b * min ε₁ ε₂ := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left ((min_le_left ε₁ ε₂).trans (h1 t)) ha,
    mul_le_mul_of_nonneg_left ((min_le_right ε₁ ε₂).trans (h2 t)) hb]

private lemma Pset_isOpen : IsOpen (Pset X) := by
  rw [Metric.isOpen_iff]
  rintro g ⟨ε, hε, h1⟩
  refine ⟨ε / 2, half_pos hε, fun k hk => ⟨ε / 2, half_pos hε, fun t => ?_⟩⟩
  have hd : |k t - g t| ≤ dist k g := by simpa [Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist (f := k) (g := g) t
  have h3 := abs_le.mp (hd.trans (Metric.mem_ball.mp hk).le)
  linarith [h1 t, h3.1]

end

private lemma factor_core (V Y : Type) [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (c : PreInnerProductSpace.Core ℝ V) (L : V →ₗ[ℝ] Y) {D : ℝ} (hD : 0 ≤ D)
    (hL : ∀ v, ‖L v‖ ^ 2 ≤ D * c.inner v v) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (j : V →ₗ[ℝ] H) (p : H →L[ℝ] Y),
      DenseRange j ∧ (∀ v, p (j v) = L v) ∧ ∀ v, ‖j v‖ ^ 2 = c.inner v v := by
  let _ : SeminormedAddCommGroup V := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ) (c := c)
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore c
  have hn : ∀ v : V, ‖v‖ ^ 2 = c.inner v v := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ)
  let Lc : V →L[ℝ] Y := L.mkContinuous (D + 1) fun v => le_of_sq_le (norm_nonneg _) hD (by rw [hn]; exact hL v)
  let e : V →L[ℝ] UniformSpace.Completion V := UniformSpace.Completion.toComplL
  have he1 : DenseRange e := UniformSpace.Completion.denseRange_coe
  have he2 : IsUniformInducing e := UniformSpace.Completion.isUniformInducing_coe V
  exact ⟨UniformSpace.Completion V, inferInstance, inferInstance, inferInstance, e.toLinearMap, Lc.extend e,
    he1, ContinuousLinearMap.extend_eq Lc he1 he2, fun v => by show ‖(v : UniformSpace.Completion V)‖ ^ 2 = _; rw [UniformSpace.Completion.norm_coe, hn]⟩

theorem pietsch_core (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (L : X →L[ℝ] Y)
    (C : ℝ) (hC : 0 < C)
    (hsum : ∀ (ι : Type) (s : Finset ι) (x : ι → X) (M : ℝ), 0 ≤ M →
      (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ i ∈ s, (f (x i)) ^ 2 ≤ M) →
        ∑ i ∈ s, ‖L (x i)‖ ^ 2 ≤ C * M) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (q : X →L[ℝ] H) (p : H →L[ℝ] Y), DenseRange q ∧ L = p.comp q ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type) (s : Finset ι) (x : ι → X) (M : ℝ), 0 ≤ M →
        (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ i ∈ s, (f (x i)) ^ 2 ≤ M) →
          ∑ i ∈ s, ‖q (x i)‖ ^ 2 ≤ K * M := by
  let gfam (ι : Type) (s : Finset ι) (x : ι → X) : BCF X :=
    ∑ i ∈ s, (‖L (x i)‖ ^ 2 • one1 X - C • ev2 (x i) (x i))
  let Sset : Set (BCF X) := {g | ∃ (ι : Type) (s : Finset ι) (x : ι → X), g = gfam ι s x}
  have S_smul : ∀ {r : ℝ}, 0 ≤ r → ∀ {g}, g ∈ Sset → r • g ∈ Sset := by
    rintro r hr _ ⟨ι, s, x, rfl⟩
    refine ⟨ι, s, fun i => Real.sqrt r • x i, ?_⟩
    simp only [gfam, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by
      ext t
      show r * (‖L (x i)‖ ^ 2 * 1 - C * (t.1 (x i) * t.1 (x i))) =
        ‖L (Real.sqrt r • x i)‖ ^ 2 * 1 - C * (t.1 (Real.sqrt r • x i) * t.1 (Real.sqrt r • x i))
      have h3 : ‖L (Real.sqrt r • x i)‖ ^ 2 = r * ‖L (x i)‖ ^ 2 := by
        rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr]
      rw [h3, map_smul, smul_eq_mul]
      linear_combination (C * (t.1 (x i) * t.1 (x i))) * Real.mul_self_sqrt hr
  have S_conv : Convex ℝ Sset := by
    intro g hg k hk a b ha hb _
    obtain ⟨ι₁, s₁, x₁, h1⟩ := S_smul ha hg
    obtain ⟨ι₂, s₂, x₂, h2⟩ := S_smul hb hk
    refine ⟨ι₁ ⊕ ι₂, s₁.disjSum s₂, Sum.elim x₁ x₂, ?_⟩
    rw [h1, h2]; simp only [gfam, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]
  have hdisj : Disjoint (Pset X) Sset := by
    rw [Set.disjoint_left]
    rintro _ ⟨ε, hε, h1⟩ ⟨ι, s, x, rfl⟩
    have key : ∀ t : Ball X, ε ≤ (∑ i ∈ s, ‖L (x i)‖ ^ 2) - C * ∑ i ∈ s, (t.1 (x i)) ^ 2 := fun t => by
      have h := h1 t
      change ε ≤ evl t (gfam ι s x) at h
      rw [map_sum] at h
      have he : ∑ i ∈ s, evl t (‖L (x i)‖ ^ 2 • one1 X - C • ev2 (x i) (x i)) =
          (∑ i ∈ s, ‖L (x i)‖ ^ 2) - C * ∑ i ∈ s, (t.1 (x i)) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by show ‖L (x i)‖ ^ 2 * 1 - C * (t.1 (x i) * t.1 (x i)) = _; ring
      linarith
    have h0 : ε ≤ ∑ i ∈ s, ‖L (x i)‖ ^ 2 := by simpa using key ⟨0, by simp⟩
    have hle := hsum ι s x (((∑ i ∈ s, ‖L (x i)‖ ^ 2) - ε) / C) (div_nonneg (by linarith) hC.le) fun f hf => by
      rw [le_div_iff₀ hC]; linarith [key ⟨f, hf⟩]
    rw [mul_div_cancel₀ _ hC.ne'] at hle; linarith
  obtain ⟨f, u, hfP, hfS⟩ := geometric_hahn_banach_open (Pset_convex (X := X)) Pset_isOpen S_conv hdisj
  have hu : u ≤ 0 := by simpa using hfS 0 ⟨Empty, ∅, Empty.elim, by simp [gfam]⟩
  have hfone : (0 : ℝ) < -(f (one1 X)) := by linarith [hfP _ (⟨1, one_pos, fun _ => le_refl 1⟩ : one1 X ∈ Pset X)]
  have hS0 : ∀ b ∈ Sset, 0 ≤ f b := fun b hb => by
    by_contra hcon; have hneg : f b < 0 := not_le.mp hcon
    have hr : 0 ≤ u / f b + 1 := by linarith [div_nonneg_of_nonpos hu hneg.le]
    have h := hfS _ (S_smul hr hb); rw [map_smul, smul_eq_mul] at h
    have : (u / f b + 1) * f b = u + f b := by rw [add_mul, one_mul, div_mul_cancel₀ u hneg.ne]
    linarith
  have hpos : ∀ g : BCF X, (∀ t, 0 ≤ g t) → f g ≤ 0 := fun g hg => by
    by_contra hcon; have hfg : 0 < f g := not_le.mp hcon
    set ε := f g / (2 * -(f (one1 X)))
    have hε : 0 < ε := div_pos hfg (by linarith)
    have hmul : ε * (2 * -(f (one1 X))) = f g := div_mul_cancel₀ _ (by linarith : (0 : ℝ) < 2 * -(f (one1 X))).ne'
    have h := hfP (g + ε • one1 X) ⟨ε, hε, fun t => by show ε ≤ g t + ε * 1; linarith [hg t]⟩
    rw [map_add, map_smul, smul_eq_mul] at h; linarith
  let c : PreInnerProductSpace.Core ℝ X :=
    { inner := fun x y => -(f (ev2 x y))
      conj_inner_symm := fun x y => by
        show -(f (ev2 y x)) = -(f (ev2 x y))
        rw [show ev2 y x = ev2 x y from by ext t; exact mul_comm _ _]
      re_inner_nonneg := fun x => by
        show 0 ≤ -(f (ev2 x x))
        linarith [hpos (ev2 x x) fun t => mul_self_nonneg (t.1 x)]
      add_left := fun x y z => by
        have : ev2 (x + y) z = ev2 x z + ev2 y z := by
          ext t; show t.1 (x + y) * t.1 z = t.1 x * t.1 z + t.1 y * t.1 z; rw [map_add]; ring
        show -(f (ev2 (x + y) z)) = -(f (ev2 x z)) + -(f (ev2 y z))
        rw [this, map_add]; ring
      smul_left := fun x y r => by
        have : ev2 (r • x) y = r • ev2 x y := by
          ext t; show t.1 (r • x) * t.1 y = r * (t.1 x * t.1 y); rw [map_smul, smul_eq_mul]; ring
        show -(f (ev2 (r • x) y)) = r * -(f (ev2 x y))
        rw [this, map_smul, smul_eq_mul]; ring }
  have hL : ∀ v : X, ‖(L : X →ₗ[ℝ] Y) v‖ ^ 2 ≤ C / -(f (one1 X)) * c.inner v v := fun v => by
    have h := hS0 (‖L v‖ ^ 2 • one1 X - C • ev2 v v) ⟨Unit, {()}, fun _ => v, by simp [gfam]⟩
    simp only [map_sub, map_smul, smul_eq_mul] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hfone]; change ‖L v‖ ^ 2 * -(f (one1 X)) ≤ C * -(f (ev2 v v)); linarith
  obtain ⟨H, instH1, instH2, instH3, j, p, hdense, hpj, hnorm⟩ :=
    factor_core X Y c L.toLinearMap (div_nonneg hC.le hfone.le) hL
  have hN2 : ∀ (ι : Type) (s : Finset ι) (x : ι → X) (M : ℝ),
      (∀ t : Ball X, ∑ i ∈ s, (t.1 (x i)) ^ 2 ≤ M) →
      ∑ i ∈ s, -(f (ev2 (x i) (x i))) ≤ -(f (one1 X)) * M := fun ι s x M hM => by
    have h := hpos (M • one1 X - ∑ i ∈ s, ev2 (x i) (x i)) fun t => by
      show 0 ≤ M * 1 - evl t (∑ i ∈ s, ev2 (x i) (x i))
      rw [map_sum]
      have : ∑ i ∈ s, evl t (ev2 (x i) (x i)) = ∑ i ∈ s, (t.1 (x i)) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by show t.1 (x i) * t.1 (x i) = _; ring
      linarith [hM t]
    simp only [map_sub, map_smul, map_sum, smul_eq_mul] at h
    rw [Finset.sum_neg_distrib]; linarith
  let q : X →L[ℝ] H := j.mkContinuous (-(f (one1 X)) + 1) fun x =>
    le_of_sq_le (norm_nonneg _) hfone.le (by
      rw [hnorm]
      have := hN2 Unit {()} (fun _ => x) (‖x‖ ^ 2) fun t => by
        simp only [Finset.sum_singleton]
        have h := abs_le.mp (ball_abs_le t x)
        nlinarith [mul_nonneg (sub_nonneg.2 h.2) (by linarith [h.1] : (0 : ℝ) ≤ ‖x‖ + t.1 x)]
      exact (by simpa using this : -(f (ev2 x x)) ≤ -(f (one1 X)) * ‖x‖ ^ 2))
  exact ⟨H, instH1, instH2, instH3, q, p, hdense, ContinuousLinearMap.ext fun x => (hpj x).symm,
    -(f (one1 X)), hfone.le, fun ι s x M _ hx =>
      (le_of_eq (Finset.sum_congr rfl fun i _ => hnorm (x i))).trans (hN2 ι s x M fun t => hx t.1 t.2)⟩

end A9Pietsch

theorem OMA.solution : OMA.R_mo_13394_R1.H2 := fun X Y _ _ _ _ _ _ L ⟨C, hC, hsum⟩ =>
  A9Pietsch.pietsch_core X Y L (C + 1) (by linarith) fun ι s x M hM hf =>
    (hsum ι s x M hM hf).trans (mul_le_mul_of_nonneg_right (by linarith) hM)
