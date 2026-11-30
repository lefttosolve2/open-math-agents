import OMAStatements.S_mo_165154
import Mathlib

open Set Filter Metric
open scoped Topology
open OMA.S_mo_165154

namespace OMA_mo_165154

private lemma costs_nonempty_iff {n m : ℕ} (K : ConvexCone ℝ (Coord n))
    (A : Coord n →ₗ[ℝ] Coord m) (c : Coord n →ₗ[ℝ] ℝ) (y : Coord m) :
    (costs K A c y).Nonempty ↔ y ∈ A '' (K : Set (Coord n)) := by
  constructor
  · rintro ⟨v, x, hx, hAx, _⟩
    exact ⟨x, hx, hAx⟩
  · rintro ⟨x, hx, hAx⟩
    exact ⟨c x, x, hx, hAx, rfl⟩

private lemma bddBelow_of_ball {n m : ℕ} (K : ConvexCone ℝ (Coord n))
    (A : Coord n →ₗ[ℝ] Coord m) (c : Coord n →ₗ[ℝ] ℝ) {b : Coord m} {r : ℝ}
    (hball : Metric.ball b r ⊆ A '' (K : Set (Coord n)))
    (hbdd : BddBelow (costs K A c b)) :
    ∀ y ∈ Metric.ball b r, BddBelow (costs K A c y) := by
  intro y hy
  obtain ⟨L, hL⟩ := hbdd
  let z : Coord m := (2 : ℝ) • b - y
  have hz_ball : z ∈ Metric.ball b r := by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have hzb : z - b = -(y - b) := by
      ext i
      simp [z]
      ring
    rw [hzb, norm_neg]
    exact hy
  obtain ⟨xz, hxz, hAxz⟩ := hball hz_ball
  refine ⟨2 * L - c xz, ?_⟩
  rintro v ⟨x, hx, hAx, rfl⟩
  have hsum : x + xz ∈ K := K.add_mem hx hxz
  have hhalf : (1 / 2 : ℝ) • (x + xz) ∈ K := K.smul_mem (by norm_num) hsum
  have hA_half : A ((1 / 2 : ℝ) • (x + xz)) = b := by
    rw [map_smul, map_add, hAx, hAxz]
    ext i
    simp [z]
  have hmem : c ((1 / 2 : ℝ) • (x + xz)) ∈ costs K A c b :=
    ⟨(1 / 2 : ℝ) • (x + xz), hhalf, hA_half, rfl⟩
  have hle : L ≤ c ((1 / 2 : ℝ) • (x + xz)) := hL hmem
  rw [map_smul, map_add] at hle
  simp only [smul_eq_mul] at hle
  linarith

private lemma convexOn_val {n m : ℕ} (K : ConvexCone ℝ (Coord n))
    (A : Coord n →ₗ[ℝ] Coord m) (c : Coord n →ₗ[ℝ] ℝ) {b : Coord m} {r : ℝ}
    (hball : Metric.ball b r ⊆ A '' (K : Set (Coord n)))
    (hbdd : BddBelow (costs K A c b)) :
    ConvexOn ℝ (Metric.ball b r) (fun y => sInf (costs K A c y)) := by
  refine ⟨convex_ball b r, ?_⟩
  intro y₁ hy₁ y₂ hy₂ t₁ t₂ ht₁ ht₂ ht12
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · have ht₂1 : t₂ = 1 := by linarith
    subst ht₂1
    simp
  rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
  · have ht₁1 : t₁ = 1 := by linarith
    subst ht₁1
    simp
  have hy12 : t₁ • y₁ + t₂ • y₂ ∈ Metric.ball b r :=
    convex_ball b r hy₁ hy₂ ht₁ ht₂ ht12
  have hne₁ : (costs K A c y₁).Nonempty := (costs_nonempty_iff K A c y₁).mpr (hball hy₁)
  have hne₂ : (costs K A c y₂).Nonempty := (costs_nonempty_iff K A c y₂).mpr (hball hy₂)
  have hbdd12 : BddBelow (costs K A c (t₁ • y₁ + t₂ • y₂)) := bddBelow_of_ball K A c hball hbdd _ hy12
  -- Show sInf (costs (t₁ y₁ + t₂ y₂)) ≤ t₁ * v₁ + t₂ * v₂ for all v₁ ∈ costs y₁, v₂ ∈ costs y₂
  have hpair : ∀ v₁ ∈ costs K A c y₁, ∀ v₂ ∈ costs K A c y₂,
      sInf (costs K A c (t₁ • y₁ + t₂ • y₂)) ≤ t₁ * v₁ + t₂ * v₂ := by
    rintro v₁ ⟨x₁, hx₁, hAx₁, rfl⟩ v₂ ⟨x₂, hx₂, hAx₂, rfl⟩
    have hx12 : t₁ • x₁ + t₂ • x₂ ∈ K :=
      K.add_mem (K.smul_mem ht₁_pos hx₁) (K.smul_mem ht₂_pos hx₂)
    have hAx12 : A (t₁ • x₁ + t₂ • x₂) = t₁ • y₁ + t₂ • y₂ := by
      rw [map_add, map_smul, map_smul, hAx₁, hAx₂]
    have hmem : t₁ * c x₁ + t₂ * c x₂ ∈ costs K A c (t₁ • y₁ + t₂ • y₂) := by
      refine ⟨t₁ • x₁ + t₂ • x₂, hx12, hAx12, ?_⟩
      rw [map_add, map_smul, map_smul]
      simp [smul_eq_mul]
    exact csInf_le hbdd12 hmem
  -- Take infimum over v₂ then v₁
  have h1 : ∀ v₁ ∈ costs K A c y₁,
      (sInf (costs K A c (t₁ • y₁ + t₂ • y₂)) - t₁ * v₁) / t₂ ≤ sInf (costs K A c y₂) := by
    intro v₁ hv₁
    refine le_csInf hne₂ fun v₂ hv₂ => ?_
    rw [div_le_iff₀ ht₂_pos]
    linarith [hpair v₁ hv₁ v₂ hv₂]
  have h2 : (sInf (costs K A c (t₁ • y₁ + t₂ • y₂)) - t₂ * sInf (costs K A c y₂)) / t₁ ≤
      sInf (costs K A c y₁) := by
    refine le_csInf hne₁ fun v₁ hv₁ => ?_
    rw [div_le_iff₀ ht₁_pos]
    have := h1 v₁ hv₁
    rw [div_le_iff₀ ht₂_pos] at this
    linarith
  rw [div_le_iff₀ ht₁_pos] at h2
  simp only [smul_eq_mul]
  linarith

private lemma convexOn_continuousAt_of_ball {m : ℕ} {f : Coord m → ℝ} {b : Coord m} {r : ℝ}
    (hr : 0 < r) (hf : ConvexOn ℝ (Metric.ball b r) f) : ContinuousAt f b := by
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hcb_sub : Metric.closedBall b δ ⊆ Metric.ball b r :=
    Metric.closedBall_subset_ball (by dsimp [δ]; linarith)
  -- Corners of the L∞ cube of radius δ around b
  let corner : (Fin m → Bool) → Coord m := fun σ i => b i + if σ i then δ else -δ
  have hcorner_mem : ∀ σ, corner σ ∈ Metric.ball b r := by
    intro σ
    apply hcb_sub
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hδ.le]
    intro i
    simp only [Pi.sub_apply, corner, add_sub_cancel_left]
    cases σ i <;> simp [abs_of_pos hδ]
  -- Upper bound M on the corners (and b)
  let M : ℝ := max (f b) ((Finset.univ : Finset (Fin m → Bool)).sup' Finset.univ_nonempty (fun σ => f (corner σ)))
  have hM_fb : f b ≤ M := le_max_left _ _
  have hM_corner : ∀ σ, f (corner σ) ≤ M := fun σ =>
    le_trans (Finset.le_sup' (f := fun σ => f (corner σ)) (Finset.mem_univ σ)) (le_max_right _ _)
  -- Every y ∈ closedBall b δ is a convex combination of corners, so f y ≤ M
  have hbound : ∀ y ∈ Metric.closedBall b δ, f y ≤ M := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hδ.le] at hy
    let w : (Fin m → Bool) → ℝ := fun σ =>
      ∏ i : Fin m, if σ i then (1 + (y i - b i) / δ) / 2 else (1 - (y i - b i) / δ) / 2
    have hw_nonneg : ∀ σ, 0 ≤ w σ := by
      intro σ
      refine Finset.prod_nonneg fun i _ => ?_
      have hi : |y i - b i| ≤ δ := by simpa [Pi.sub_apply, Real.norm_eq_abs] using hy i
      have hdiv : |y i - b i| / δ ≤ 1 := (div_le_one hδ).mpr hi
      have hle1 : (y i - b i) / δ ≤ 1 := by
        calc (y i - b i) / δ ≤ |y i - b i| / δ := by gcongr; exact le_abs_self _
          _ ≤ 1 := hdiv
      have hge1 : -1 ≤ (y i - b i) / δ := by
        have := neg_le_of_abs_le hi
        rw [le_div_iff₀ hδ]
        linarith
      cases σ i <;> simp <;> linarith
    have hw_sum : ∑ σ : Fin m → Bool, w σ = 1 := by
      have hps := (Fintype.prod_sum (fun (i : Fin m) (bi : Bool) =>
        if bi then (1 + (y i - b i) / δ) / 2 else (1 - (y i - b i) / δ) / 2)).symm
      rw [hps]
      refine Finset.prod_eq_one fun i _ => ?_
      simp [Fintype.sum_bool]
      ring
    have hw_comb : ∑ σ : Fin m → Bool, w σ • corner σ = y := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, corner]
      have hsplit : ∑ σ : Fin m → Bool, w σ * (b j + if σ j then δ else -δ) =
          (∑ σ : Fin m → Bool, w σ) * b j + ∑ σ : Fin m → Bool, w σ * (if σ j then δ else -δ) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        ring
      rw [hsplit, hw_sum, one_mul]
      have hterm : ∑ σ : Fin m → Bool, w σ * (if σ j then δ else -δ) = y j - b j := by
        let F : Fin m → Bool → ℝ := fun i bi =>
          (if bi then (1 + (y i - b i) / δ) / 2 else (1 - (y i - b i) / δ) / 2) *
          (if i = j then (if bi then δ else -δ) else 1)
        have hrew : ∀ σ : Fin m → Bool, w σ * (if σ j then δ else -δ) = ∏ i : Fin m, F i (σ i) := by
          intro σ
          dsimp [w, F]
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_eq_single j]
          · simp
          · intro i _ hij; simp [hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        simp_rw [hrew]
        rw [(Fintype.prod_sum F).symm]
        rw [Finset.prod_eq_single j]
        · simp [F]
          field_simp [hδ.ne']
          ring
        · intro i _ hij
          simp [F, hij]
          ring
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      rw [hterm]
      ring
    have hle := hf.map_sum_le (t := Finset.univ) (w := w) (p := corner)
      (fun σ _ => hw_nonneg σ) hw_sum (fun σ _ => hcorner_mem σ)
    rw [hw_comb] at hle
    calc f y ≤ ∑ σ : Fin m → Bool, w σ • f (corner σ) := hle
      _ ≤ ∑ σ : Fin m → Bool, w σ * M := by
        refine Finset.sum_le_sum fun σ _ => ?_
        simp only [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hM_corner σ) (hw_nonneg σ)
      _ = M := by rw [← Finset.sum_mul, hw_sum, one_mul]
  -- Now prove ContinuousAt f b via the Lipschitz bound on ball b δ
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C : ℝ := M - f b + 1
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨min δ (ε * δ / C), lt_min hδ (by positivity), ?_⟩
  intro y hy
  have hyδ : dist y b < δ := lt_of_lt_of_le hy (min_le_left _ _)
  have hyC : dist y b < ε * δ / C := lt_of_lt_of_le hy (min_le_right _ _)
  rw [Real.dist_eq]
  by_cases hyb : y = b
  · subst hyb; simpa using hε
  have hnorm_pos : 0 < ‖y - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyb)
  have hnorm_lt : ‖y - b‖ < δ := by rwa [← dist_eq_norm]
  let t : ℝ := ‖y - b‖ / δ
  have ht_pos : 0 < t := div_pos hnorm_pos hδ
  have ht_lt1 : t < 1 := (div_lt_one hδ).mpr hnorm_lt
  -- Upper bound: y = (1 - t) • b + t • z with z ∈ closedBall b δ
  let z : Coord m := b + t⁻¹ • (y - b)
  have hz_mem : z ∈ Metric.closedBall b δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hzb : z - b = t⁻¹ • (y - b) := by simp [z]
    rw [hzb, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    dsimp [t]
    field_simp [hδ.ne', hnorm_pos.ne']
    exact le_rfl
  have hy_eq : y = (1 - t) • b + t • z := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, z]
    field_simp [ht_pos.ne']
    ring
  have hfy_le : f y - f b ≤ t * (M - f b) := by
    have hconv := hf.2 (Metric.mem_ball_self hr) (hcb_sub hz_mem) (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring)
    rw [← hy_eq] at hconv
    simp only [smul_eq_mul] at hconv
    have hfz : f z ≤ M := hbound z hz_mem
    nlinarith
  -- Lower bound: b = (1 / (1 + t)) • y + (t / (1 + t)) • w with w ∈ closedBall b δ
  let w' : Coord m := b - t⁻¹ • (y - b)
  have hw'_mem : w' ∈ Metric.closedBall b δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hwb : w' - b = -(t⁻¹ • (y - b)) := by ext i; simp [w']
    rw [hwb, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    dsimp [t]
    field_simp [hδ.ne', hnorm_pos.ne']
    exact le_rfl
  have hb_eq : b = (1 / (1 + t)) • y + (t / (1 + t)) • w' := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, w']
    have h1t : (1 + t) ≠ 0 := by linarith
    field_simp [ht_pos.ne', h1t]
    ring
  have hfb_le : f b - f y ≤ t * (M - f b) := by
    have h1t_pos : 0 < 1 + t := by linarith
    have hconv := hf.2 (hcb_sub (Metric.ball_subset_closedBall hyδ)) (hcb_sub hw'_mem)
      (by positivity : 0 ≤ 1 / (1 + t)) (by positivity : 0 ≤ t / (1 + t))
      (by field_simp [h1t_pos.ne'])
    rw [← hb_eq] at hconv
    simp only [smul_eq_mul] at hconv
    have hfw' : f w' ≤ M := hbound w' hw'_mem
    have hmul : (1 + t) * f b ≤ f y + t * f w' := by
      have := mul_le_mul_of_nonneg_left hconv h1t_pos.le
      have h1 : (1 + t) * (1 / (1 + t) * f y + t / (1 + t) * f w') = f y + t * f w' := by
        field_simp [h1t_pos.ne']
      linarith
    nlinarith
  rw [abs_lt]
  have htC : t * (M - f b) < ε := by
    have h1 : t * C < ε := by
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hδ]
      rw [lt_div_iff₀ hC] at hyC
      rw [dist_eq_norm] at hyC
      linarith
    have h2 : t * (M - f b) ≤ t * C := by
      dsimp [C]
      nlinarith
    linarith
  constructor <;> linarith

end OMA_mo_165154

theorem OMA.solution : type_of% @OMA.S_mo_165154.main := by
  intro n m K _selfDual A c b hne hbdd
  constructor
  · intro hb_int
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hb_int
    obtain ⟨r, hr, hball⟩ := hb_int
    refine ⟨?_, ?_⟩
    · refine Filter.mem_of_superset (Metric.ball_mem_nhds b hr) fun y hy => ?_
      exact ⟨(OMA_mo_165154.costs_nonempty_iff K A c y).mpr (hball hy),
        OMA_mo_165154.bddBelow_of_ball K A c hball hbdd y hy⟩
    · exact OMA_mo_165154.convexOn_continuousAt_of_ball hr
        (OMA_mo_165154.convexOn_val K A c hball hbdd)
  · rintro ⟨hev, _⟩
    rw [mem_interior_iff_mem_nhds]
    exact hev.mono fun y hy => (OMA_mo_165154.costs_nonempty_iff K A c y).mp hy.1
