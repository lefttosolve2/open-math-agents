import OMAStatements.S_mo_478453

open MeasureTheory Set Filter Topology OMA.S_mo_478453

private lemma affine_convexOn (l : Plane →L[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ univ (fun x => l x + c) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
  dsimp only
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith

private lemma affineMax_convexOn (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) (n : ℕ) :
    ConvexOn ℝ univ (affineMax l c n) := by
  induction n with
  | zero => exact affine_convexOn (l 0) (c 0)
  | succ n ih =>
    have hlin := affine_convexOn (l (n + 1)) (c (n + 1))
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [affineMax]
    exact max_le
      ((ih.2 (mem_univ x) (mem_univ y) ha hb hab).trans
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
                    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
      ((hlin.2 (mem_univ x) (mem_univ y) ha hb hab).trans
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
                    (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)))

private lemma affine_linearGrowth (l : Plane →L[ℝ] ℝ) (c : ℝ) :
    LinearGrowth (fun x => l x + c) := by
  refine ⟨‖l‖ + |c|, by positivity, fun x => ?_⟩
  have h1 : |l x| ≤ ‖l‖ * ‖x‖ := by
    simpa [Real.norm_eq_abs] using l.le_opNorm x
  have h2 : |l x + c| ≤ |l x| + |c| := abs_add_le _ _
  have h3 : 0 ≤ ‖l‖ := norm_nonneg l
  have h4 : 0 ≤ |c| := abs_nonneg c
  have h5 : 0 ≤ ‖x‖ := norm_nonneg x
  nlinarith

private lemma affineMax_linearGrowth (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) (n : ℕ) :
    LinearGrowth (affineMax l c n) := by
  induction n with
  | zero => exact affine_linearGrowth (l 0) (c 0)
  | succ n ih =>
    rcases ih with ⟨C₁, hC₁, h1⟩
    rcases affine_linearGrowth (l (n + 1)) (c (n + 1)) with ⟨C₂, hC₂, h2⟩
    refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun x => ?_⟩
    simp only [affineMax]
    have h1' : |affineMax l c n x| ≤ max C₁ C₂ * (1 + ‖x‖) :=
      (h1 x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h2' : |l (n + 1) x + c (n + 1)| ≤ max C₁ C₂ * (1 + ‖x‖) :=
      (h2 x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rcases le_total (affineMax l c n x) (l (n + 1) x + c (n + 1)) with hle | hle
    · rw [max_eq_right hle]; exact h2'
    · rw [max_eq_left hle]; exact h1'

private lemma affineMax_continuous (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) (n : ℕ) :
    Continuous (affineMax l c n) := by
  induction n with
  | zero => exact (l 0).continuous.add continuous_const
  | succ n ih => exact ih.max ((l (n + 1)).continuous.add continuous_const)

private lemma le_affineMax (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (x : Plane) : l k x + c k ≤ affineMax l c n x := by
  induction n with
  | zero =>
    have hk : k = 0 := Nat.le_zero.mp hkn
    subst hk
    exact le_rfl
  | succ n ih =>
    rcases Nat.of_le_succ hkn with hle | rfl
    · exact (ih hle).trans (le_max_left _ _)
    · exact le_max_right _ _

private lemma affineMax_le (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) (f : Plane → ℝ)
    (h : ∀ k x, l k x + c k ≤ f x) (n : ℕ) (x : Plane) :
    affineMax l c n x ≤ f x := by
  induction n with
  | zero => exact h 0 x
  | succ n ih => exact max_le ih (h (n + 1) x)

private lemma exists_support_functional {f : Plane → ℝ} (hf : ConvexOn ℝ univ f)
    (hcont : Continuous f) (x₀ : Plane) :
    ∃ l : Plane →L[ℝ] ℝ, ∀ x : Plane, f x₀ + l (x - x₀) ≤ f x := by
  let t : Set (Plane × ℝ) := {p | f p.1 < p.2}
  have ht_open : IsOpen t := isOpen_lt (hcont.comp continuous_fst) continuous_snd
  have ht_conv : Convex ℝ t := by
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab
    change f (a • x₁ + b • x₂) < a * y₁ + b * y₂
    have h1 : f x₁ < y₁ := h₁
    have h2 : f x₂ < y₂ := h₂
    have hle : f (a • x₁ + b • x₂) ≤ a * f x₁ + b * f x₂ :=
      hf.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · have hlt1 : a * f x₁ < a * y₁ := mul_lt_mul_of_pos_left h1 ha'
      have hle2 : b * f x₂ ≤ b * y₂ := mul_le_mul_of_nonneg_left h2.le hb
      linarith
  have hdisj : (x₀, f x₀) ∉ t := fun h => lt_irrefl (f x₀) h
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open ht_conv ht_open hdisj
  have hpos : 0 < φ (0, 1) := by
    have hmem : (x₀, f x₀ + 1) ∈ t := by
      change f x₀ < f x₀ + 1
      linarith
    have hlt := hφ (x₀, f x₀ + 1) hmem
    have hdecomp : (x₀, f x₀ + 1) = (x₀, f x₀) + (0, 1) := Prod.ext (by simp) (by simp)
    rw [hdecomp, map_add] at hlt
    linarith
  refine ⟨(-(φ (0, 1))⁻¹) • (φ.comp (ContinuousLinearMap.inl ℝ Plane ℝ)), fun x => ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have hmem : (x, f x + ε) ∈ t := by
    change f x < f x + ε
    linarith
  have hlt := hφ (x, f x + ε) hmem
  have hdecomp : (x, f x + ε) - (x₀, f x₀) = (x - x₀, 0) + (f x + ε - f x₀) • (0, 1) :=
    Prod.ext (by simp) (by simp)
  have hsub : 0 < φ (x - x₀, 0) + (f x + ε - f x₀) * φ (0, 1) := by
    have h0 : 0 < φ ((x, f x + ε) - (x₀, f x₀)) := by
      rw [map_sub]
      linarith
    rw [hdecomp, map_add, map_smul, smul_eq_mul] at h0
    exact h0
  have hmul : 0 < (φ (0, 1))⁻¹ * (φ (x - x₀, 0) + (f x + ε - f x₀) * φ (0, 1)) :=
    mul_pos (inv_pos.mpr hpos) hsub
  have hsimp : (φ (0, 1))⁻¹ * (φ (x - x₀, 0) + (f x + ε - f x₀) * φ (0, 1)) =
      (φ (0, 1))⁻¹ * φ (x - x₀, 0) + (f x + ε - f x₀) := by
    field_simp [ne_of_gt hpos]
  rw [hsimp] at hmul
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, smul_eq_mul]
  linarith

private lemma support_functional_bound {f : Plane → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ x, |f x| ≤ C * (1 + ‖x‖)) {x₀ : Plane} {l : Plane →L[ℝ] ℝ}
    (hsupp : ∀ x, f x₀ + l (x - x₀) ≤ f x) :
    ∀ v : Plane, |l v| ≤ C * ‖v‖ := by
  have hle : ∀ v : Plane, l v ≤ C * ‖v‖ := by
    intro v
    by_contra hgt
    push Not at hgt
    set δ : ℝ := l v - C * ‖v‖ with hδ_def
    have hδ : 0 < δ := sub_pos.mpr hgt
    set M : ℝ := max 1 ((C * (1 + ‖x₀‖) - f x₀) / δ + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hM_ge : (C * (1 + ‖x₀‖) - f x₀) / δ + 1 ≤ M := le_max_right _ _
    have h1 : f x₀ + l ((x₀ + M • v) - x₀) ≤ f (x₀ + M • v) := hsupp (x₀ + M • v)
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h1
    have h2 : f (x₀ + M • v) ≤ C * (1 + ‖x₀ + M • v‖) := (le_abs_self _).trans (hgrowth _)
    have h3 : ‖x₀ + M • v‖ ≤ ‖x₀‖ + M * ‖v‖ := by
      calc ‖x₀ + M • v‖ ≤ ‖x₀‖ + ‖M • v‖ := norm_add_le _ _
        _ = ‖x₀‖ + M * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hM_pos.le]
    have h4 : C * (1 + ‖x₀ + M • v‖) ≤ C * (1 + ‖x₀‖ + M * ‖v‖) :=
      mul_le_mul_of_nonneg_left (by linarith) hC
    have h5 : M * δ ≤ C * (1 + ‖x₀‖) - f x₀ := by
      rw [hδ_def]
      nlinarith
    have h6 : C * (1 + ‖x₀‖) - f x₀ < M * δ := by
      have := (div_lt_iff₀ hδ).mp (show (C * (1 + ‖x₀‖) - f x₀) / δ < M by linarith)
      linarith
    linarith
  intro v
  rw [abs_le]
  refine ⟨?_, hle v⟩
  have hneg := hle (-v)
  rw [map_neg, norm_neg] at hneg
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_478453.main := by
  intro μ ν _ _ hμ hν
  constructor
  · intro hconv l c n
    exact hconv (affineMax l c n) (affineMax_convexOn l c n) (affineMax_linearGrowth l c n)
  · intro haff f hf hgrowth
    rcases hgrowth with ⟨C, hC, hCg⟩
    have hcont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
    obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq Plane
    have hsupp_ex : ∀ k : ℕ, ∃ l : Plane →L[ℝ] ℝ, ∀ x : Plane, f (q k) + l (x - q k) ≤ f x :=
      fun k => exists_support_functional hf hcont (q k)
    choose l hl using hsupp_ex
    let c : ℕ → ℝ := fun k => f (q k) - l k (q k)
    have hle_f : ∀ k x, l k x + c k ≤ f x := by
      intro k x
      have hk := hl k x
      rw [map_sub] at hk
      dsimp only [c]
      linarith
    have hl_bound : ∀ k v, |l k v| ≤ C * ‖v‖ := fun k =>
      support_functional_bound hC hCg (hl k)
    have hpointwise : ∀ x : Plane, Tendsto (fun n => affineMax l c n x) atTop (𝓝 (f x)) := by
      intro x
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hcont_x⟩ := Metric.continuous_iff.mp hcont x (ε / 2) (half_pos hε)
      let δ : ℝ := min δ₁ (ε / (2 * (C + 1)))
      have hδ : 0 < δ := lt_min hδ₁ (div_pos hε (by linarith))
      obtain ⟨N, hqN⟩ := Metric.denseRange_iff.mp hq x δ hδ
      refine ⟨N, fun n hn => ?_⟩
      have hdist1 : dist (q N) x < δ₁ := by
        rw [dist_comm]
        exact lt_of_lt_of_le hqN (min_le_left _ _)
      have hdist2 : ‖x - q N‖ < ε / (2 * (C + 1)) := by
        rw [← dist_eq_norm]
        exact lt_of_lt_of_le hqN (min_le_right _ _)
      have hfN : |f (q N) - f x| < ε / 2 := by
        simpa [Real.dist_eq] using hcont_x (q N) hdist1
      have hlN : |l N (x - q N)| ≤ C * ‖x - q N‖ := hl_bound N (x - q N)
      have hCmul : C * ‖x - q N‖ < ε / 2 := by
        have hlt1 : C * ‖x - q N‖ ≤ (C + 1) * ‖x - q N‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        have hlt2 : (C + 1) * ‖x - q N‖ < (C + 1) * (ε / (2 * (C + 1))) :=
          mul_lt_mul_of_pos_left hdist2 (by linarith)
        have heq : (C + 1) * (ε / (2 * (C + 1))) = ε / 2 := by
          field_simp [show (C + 1 : ℝ) ≠ 0 by linarith]
        linarith
      have hup : affineMax l c n x ≤ f x := affineMax_le l c f hle_f n x
      have hlo : l N x + c N ≤ affineMax l c n x := le_affineMax l c hn x
      have hlin_eq : l N x + c N = f (q N) + l N (x - q N) := by
        dsimp only [c]
        rw [map_sub]
        ring
      rw [hlin_eq] at hlo
      rw [Real.dist_eq, abs_lt]
      have hfN' := abs_lt.mp hfN
      have hlN' := abs_le.mp hlN
      constructor <;> linarith
    let bound : Plane → ℝ := fun x => (C + ‖l 0‖ + |c 0|) * (1 + ‖x‖)
    have hbound_le : ∀ n x, ‖affineMax l c n x‖ ≤ bound x := by
      intro n x
      rw [Real.norm_eq_abs, abs_le]
      have hup : affineMax l c n x ≤ f x := affineMax_le l c f hle_f n x
      have hlo : l 0 x + c 0 ≤ affineMax l c n x := le_affineMax l c (Nat.zero_le n) x
      have hfx : f x ≤ C * (1 + ‖x‖) := (le_abs_self _).trans (hCg x)
      have hl0 : |l 0 x| ≤ ‖l 0‖ * ‖x‖ := by
        simpa [Real.norm_eq_abs] using (l 0).le_opNorm x
      have hl0' := abs_le.mp hl0
      have hc0' := neg_abs_le (c 0)
      have hnn1 : 0 ≤ ‖l 0‖ := norm_nonneg _
      have hnn2 : 0 ≤ |c 0| := abs_nonneg _
      have hnn3 : 0 ≤ ‖x‖ := norm_nonneg _
      dsimp only [bound]
      constructor <;> nlinarith
    have hbound_μ : Integrable bound μ :=
      ((integrable_const (1 : ℝ)).add hμ).const_mul (C + ‖l 0‖ + |c 0|)
    have hbound_ν : Integrable bound ν :=
      ((integrable_const (1 : ℝ)).add hν).const_mul (C + ‖l 0‖ + |c 0|)
    have hlim_μ : Tendsto (fun n => ∫ x, affineMax l c n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
      tendsto_integral_of_dominated_convergence bound
        (fun n => (affineMax_continuous l c n).aestronglyMeasurable)
        hbound_μ
        (fun n => Eventually.of_forall (hbound_le n))
        (Eventually.of_forall hpointwise)
    have hlim_ν : Tendsto (fun n => ∫ x, affineMax l c n x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) :=
      tendsto_integral_of_dominated_convergence bound
        (fun n => (affineMax_continuous l c n).aestronglyMeasurable)
        hbound_ν
        (fun n => Eventually.of_forall (hbound_le n))
        (Eventually.of_forall hpointwise)
    exact le_of_tendsto_of_tendsto' hlim_μ hlim_ν (fun n => haff l c n)
