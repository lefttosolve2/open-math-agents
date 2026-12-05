import OMAStatements.S_mo_418206
import Mathlib

open Filter Topology

/-- In a real inner product space, a weak limit of a net in the unit ball that stays at
distance at least 3/5 from the net has norm at most 4/5. -/
lemma OMA.aux1 {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (I : Type) [Preorder I] [IsDirectedOrder I] [Nonempty I] (u : I → X) (x : X)
    (hu : ∀ i, ‖u i‖ ≤ 1)
    (hw : Tendsto (fun i => inner ℝ x (u i)) atTop (𝓝 (inner ℝ x x)))
    (hd : ∀ i, (3 / 5 : ℝ) ≤ ‖u i - x‖) : ‖x‖ ≤ 4 / 5 := by
  have hb : ∀ i, inner ℝ x (u i) ≤ (16 / 25 + ‖x‖ ^ 2) / 2 := by
    intro i
    have h1 : ‖u i‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x (u i - x) + ‖u i - x‖ ^ 2 := by
      rw [← norm_add_sq_real, add_sub_cancel]
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at h1
    have h2 : ‖u i‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u i), hu i]
    have h3 : (9 / 25 : ℝ) ≤ ‖u i - x‖ ^ 2 := by nlinarith [hd i]
    linarith
  have h4 := le_of_tendsto' hw hb
  rw [real_inner_self_eq_norm_sq] at h4
  nlinarith [norm_nonneg x]

abbrev OMA.Hsp : Type := lp (fun _ : ℕ => ℝ) 2

noncomputable def OMA.eb (i : ℕ) : OMA.Hsp := lp.single 2 i (1 : ℝ)

lemma OMA.eb_orthonormal : Orthonormal ℝ OMA.eb := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold OMA.eb
  rw [lp.inner_single_left]
  simp [Pi.single_apply]

lemma OMA.eb_weak (φ : OMA.Hsp →L[ℝ] ℝ) :
    Tendsto (fun i => φ (OMA.eb i)) atTop (𝓝 0) := by
  have hφ : ∀ z, φ z = inner ℝ ((InnerProductSpace.toDual ℝ OMA.Hsp).symm φ) z :=
    fun z => (InnerProductSpace.toDual_symm_apply).symm
  have hs := OMA.eb_orthonormal.inner_products_summable
    (x := (InnerProductSpace.toDual ℝ OMA.Hsp).symm φ)
  have ht := hs.tendsto_atTop_zero
  have h2 : Tendsto (fun i => Real.sqrt (‖inner ℝ (OMA.eb i)
      ((InnerProductSpace.toDual ℝ OMA.Hsp).symm φ)‖ ^ 2)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp ht
    rwa [Real.sqrt_zero] at this
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (h2.congr fun i => ?_)
  rw [Real.sqrt_sq (norm_nonneg _), hφ, real_inner_comm]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418206.main) := by
  rintro ⟨b, a, hb0, hb1, ha, h⟩
  have key := h OMA.Hsp (Metric.closedBall 0 1) subset_rfl
    (by rw [(convex_closedBall (0 : OMA.Hsp) 1).convexHull_eq, Metric.isClosed_closedBall.closure_eq])
    (3 / 5) (1 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL : OMA.S_mo_418206.NetCondition (Metric.closedBall (0 : OMA.Hsp) 1) (3 / 5) (1 / 5) := by
    intro I _ _ _ u x hu hw hd
    have h1 := OMA.aux1 I u x (fun i => by simpa using hu i)
      (by simpa using hw (innerSL ℝ x)) hd
    linarith
  have hR := key.mp hL
  have he := OMA.eb_orthonormal
  obtain ⟨x, hxdef⟩ : ∃ x : OMA.Hsp, x = (4 / 5 : ℝ) • OMA.eb 0 := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : ℕ → OMA.Hsp, u = fun i => x + (3 / 5 : ℝ) • OMA.eb (i + 1) :=
    ⟨_, rfl⟩
  have hx : ‖x‖ = 4 / 5 := by
    rw [hxdef, norm_smul, he.1]; norm_num
  have hu : ∀ i, u i ∈ Metric.closedBall (0 : OMA.Hsp) 1 := by
    intro i
    rw [mem_closedBall_zero_iff]
    have h1 : ‖u i‖ ^ 2 = 1 := by
      rw [hudef]
      simp only
      rw [norm_add_sq_real, hx, norm_smul, he.1, hxdef, inner_smul_left, inner_smul_right,
        he.2 (by omega : (0 : ℕ) ≠ i + 1)]
      norm_num
    nlinarith [norm_nonneg (u i)]
  have hd : ∀ i, b * (3 / 5) ≤ ‖u i - x‖ := by
    intro i
    have h1 : u i - x = (3 / 5 : ℝ) • OMA.eb (i + 1) := by rw [hudef]; simp
    rw [h1, norm_smul, he.1]
    norm_num
    nlinarith
  have hw : ∀ φ : OMA.Hsp →L[ℝ] ℝ, Tendsto (fun i => φ (u i)) atTop (𝓝 (φ x)) := by
    intro φ
    have h3 : Tendsto (fun i : ℕ => φ x + (3 / 5) * φ (OMA.eb (i + 1))) atTop
        (𝓝 (φ x + (3 / 5) * 0)) :=
      (((OMA.eb_weak φ).comp (tendsto_add_atTop_nat 1)).const_mul (3 / 5)).const_add (φ x)
    rw [hudef]
    simpa [map_add, map_smul] using h3
  have h5 := hR ℕ u x hu hw hd
  rw [hx] at h5
  linarith
