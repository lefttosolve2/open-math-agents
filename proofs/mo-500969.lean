import OMAStatements.S_mo_500969
import Mathlib

namespace OMA.MO500969

open MeasureTheory Filter Topology BoundedContinuousFunction


theorem arctan_gap (b a M : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (haM : a ≤ M) :
    a - b ≤ (1 + M ^ 2) * (Real.arctan a - Real.arctan b) := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  · obtain ⟨c, hc, hd⟩ := exists_deriv_eq_slope Real.arctan h
      Real.continuous_arctan.continuousOn Real.differentiable_arctan.differentiableOn
    rw [Real.deriv_arctan] at hd
    have hc0 : 0 ≤ c := le_trans hb hc.1.le
    have hcM : c ≤ M := le_trans hc.2.le haM
    have hc2 : c ^ 2 ≤ M ^ 2 := by nlinarith
    have hpos : 0 < a - b := sub_pos.mpr h
    have h1 : Real.arctan a - Real.arctan b = (a - b) / (1 + c ^ 2) := by
      field_simp at hd ⊢
      linarith
    rw [h1, mul_div_assoc']
    rw [le_div_iff₀ (by positivity)]
    nlinarith

/-- `H` with the weak topology `σ(H, H*)`. -/
def Hw (H : Type) : Type := H

instance (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : TopologicalSpace (Hw H) :=
  (⨅ ℓ : H →L[ℝ] ℝ, TopologicalSpace.induced ℓ inferInstance : TopologicalSpace H)

theorem proj_weak (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] [V.HasOrthogonalProjection] :
    Continuous (fun x : Hw H => V.starProjection (x : H)) := by
  let b := stdOrthonormalBasis ℝ V
  have key : ∀ x, V.starProjection x = ∑ i, inner ℝ (b i : H) x • (b i : H) := by
    intro x
    rw [b.starProjection_eq_sum_rankOne]
    simp [InnerProductSpace.rankOne_apply]
  have e : (fun x : Hw H => V.starProjection (x : H)) =
      fun x : Hw H => ∑ i, inner ℝ (b i : H) (x : H) • (b i : H) :=
    funext key
  rw [e]
  refine continuous_finsetSum _ (fun i _ => Continuous.smul ?_ continuous_const)
  exact continuous_iInf_dom (i := innerSL ℝ (b i : H)) continuous_induced_dom

theorem exists_proj (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] :
    ∃ P : ℕ → H → H, (∀ n, Continuous (P n)) ∧
      (∀ n, Continuous (fun x : Hw H => P n (x : H))) ∧
      (∀ n x, ‖P n x‖ ≤ ‖x‖) ∧ (∀ n x, ‖x - P n x‖ ^ 2 = ‖x‖ ^ 2 - ‖P n x‖ ^ 2) ∧
      (∀ x, Filter.Tendsto (fun n => P n x) Filter.atTop (nhds x)) := by
  let V : ℕ → Submodule ℝ H := fun n =>
    Submodule.span ℝ (TopologicalSpace.denseSeq H '' (Set.Iio n))
  have hfd : ∀ n, FiniteDimensional ℝ (V n) := fun n =>
    FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio n).image _)
  have hop : ∀ n, (V n).HasOrthogonalProjection := fun n => by
    have := FiniteDimensional.complete ℝ (V n)
    infer_instance
  refine ⟨fun n => (V n).starProjection, fun n => (V n).starProjection.continuous,
    fun n => proj_weak H (V n), fun n x => (V n).norm_starProjection_apply_le x, ?_, ?_⟩
  · intro n x
    have h1 := Submodule.norm_sq_eq_add_norm_sq_starProjection x (V n)
    rw [Submodule.starProjection_orthogonal_val] at h1
    change ‖x - (V n).starProjection x‖ ^ 2 = ‖x‖ ^ 2 - ‖(V n).starProjection x‖ ^ 2
    linarith
  · intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq H).exists_dist_lt x hε
    refine ⟨k + 1, fun n hn => ?_⟩
    have hmem : TopologicalSpace.denseSeq H k ∈ V n :=
      Submodule.subset_span ⟨k, by simpa using hn, rfl⟩
    have h2 : ‖x - (V n).starProjection x‖ ≤ ‖x - TopologicalSpace.denseSeq H k‖ := by
      rw [Submodule.starProjection_minimal]
      exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
        (⟨TopologicalSpace.denseSeq H k, hmem⟩ : V n)
    change dist ((V n).starProjection x) x < ε
    rw [dist_comm, dist_eq_norm]
    rw [dist_eq_norm] at hk
    exact lt_of_le_of_lt h2 hk


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The cutoff profile: `0` on `[0, R]`, `1` on `[R + 1, ∞)`. -/
noncomputable def θ (R s : ℝ) : ℝ := min 1 (max 0 (s - R))

theorem θ_nonneg (R s : ℝ) : 0 ≤ θ R s := le_min zero_le_one (le_max_left _ _)

theorem θ_le_one (R s : ℝ) : θ R s ≤ 1 := min_le_left _ _

theorem θ_mono (R : ℝ) {s s' : ℝ} (h : s ≤ s') : θ R s ≤ θ R s' :=
  min_le_min le_rfl (max_le_max le_rfl (by linarith))

theorem θ_eq_one (R : ℝ) {s : ℝ} (h : R + 1 ≤ s) : θ R s = 1 := by
  unfold θ
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

theorem θ_lip (R : ℝ) {b a : ℝ} (hab : b ≤ a) : θ R a - θ R b ≤ a - b := by
  unfold θ
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem θ_gap (R b a : ℝ) (hR : 0 ≤ R) (hb : 0 ≤ b) (hab : b ≤ a) :
    θ R a - θ R b ≤ (1 + (R + 1) ^ 2) * (Real.arctan a - Real.arctan b) := by
  have hmono : Real.arctan b ≤ Real.arctan a := Real.arctan_strictMono.monotone hab
  by_cases h : R + 1 ≤ b
  · rw [θ_eq_one R h, θ_eq_one R (le_trans h hab)]
    have : 0 ≤ (1 + (R + 1) ^ 2) * (Real.arctan a - Real.arctan b) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hmono)
    linarith
  · rw [not_le] at h
    have hb' : b ≤ min a (R + 1) := le_min hab h.le
    have e1 : θ R a = θ R (min a (R + 1)) := by
      rcases le_total a (R + 1) with h1 | h1
      · rw [min_eq_left h1]
      · rw [min_eq_right h1, θ_eq_one R h1, θ_eq_one R le_rfl]
    have e2 := θ_lip R hb'
    have e3 := arctan_gap b (min a (R + 1)) (R + 1) hb hb' (min_le_right _ _)
    have e4 : Real.arctan (min a (R + 1)) ≤ Real.arctan a :=
      Real.arctan_strictMono.monotone (min_le_left _ _)
    have e5 : (1 + (R + 1) ^ 2) * (Real.arctan (min a (R + 1)) - Real.arctan b) ≤
        (1 + (R + 1) ^ 2) * (Real.arctan a - Real.arctan b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-- The cutoff function `x ↦ θ R ‖x‖`. -/
noncomputable def ψ (R : ℝ) : H →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : H => θ R ‖x‖)
    (continuous_const.min (continuous_const.max (continuous_norm.sub continuous_const))) 1
    (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (θ_nonneg _ _)]
      exact θ_le_one _ _)

/-- The function `x ↦ arctan ‖x‖`. -/
noncomputable def Farc : H →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : H => Real.arctan ‖x‖)
    (Real.continuous_arctan.comp continuous_norm) (Real.pi / 2)
    (fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)

theorem ψ_apply (R : ℝ) (x : H) : ψ R x = θ R ‖x‖ := rfl

theorem Farc_apply (x : H) : (Farc : H →ᵇ ℝ) x = Real.arctan ‖x‖ := rfl

theorem pos_mono (Λ : (H →ᵇ ℝ) →ₗ[ℝ] ℝ) (hpos : ∀ g : H →ᵇ ℝ, (∀ x, 0 ≤ g x) → 0 ≤ Λ g)
    {u v : H →ᵇ ℝ} (h : ∀ x, u x ≤ v x) : Λ u ≤ Λ v := by
  have h1 := hpos (v - u) (fun x => by
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply]
    linarith [h x])
  rw [map_sub] at h1
  linarith

theorem core_ineq (Λ : (H →ᵇ ℝ) →ₗ[ℝ] ℝ) (hpos : ∀ g : H →ᵇ ℝ, (∀ x, 0 ≤ g x) → 0 ≤ Λ g)
    (P : H → H) (hP : Continuous P) (hle : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hpy : ∀ x, ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 - ‖P x‖ ^ 2)
    (g : H →ᵇ ℝ) (K B : ℝ) (hK : 0 ≤ K) (hLip : ∀ x y, |g x - g y| ≤ K * ‖x - y‖)
    (hB : ∀ x, |g x| ≤ B) (R η : ℝ) (hR : 0 ≤ R) (hη : 0 < η) :
    |Λ g - Λ (g.compContinuous ⟨P, hP⟩)| ≤
      η * Λ (BoundedContinuousFunction.const H 1) +
        (K ^ 2 * (R + 1) * (1 + (R + 1) ^ 2) / (2 * η)) *
          (Λ Farc - Λ (Farc.compContinuous ⟨P, hP⟩)) + 2 * B * Λ (ψ R) := by
  set C : ℝ := K ^ 2 * (R + 1) * (1 + (R + 1) ^ 2) / (2 * η) with hC
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hCη : C * (2 * η) = K ^ 2 * (R + 1) * (1 + (R + 1) ^ 2) := by
    rw [hC]; field_simp
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  let W : H →ᵇ ℝ := η • BoundedContinuousFunction.const H (1 : ℝ) +
    C • (Farc - Farc.compContinuous ⟨P, hP⟩) + (2 * B) • ψ R
  have hW : ∀ x, W x = η + C * (Real.arctan ‖x‖ - Real.arctan ‖P x‖) + 2 * B * θ R ‖x‖ := by
    intro x
    simp [W, ψ_apply, Farc_apply]
  have hpt : ∀ x, |g x - g (P x)| ≤ W x := by
    intro x
    rw [hW]
    have hmono : Real.arctan ‖P x‖ ≤ Real.arctan ‖x‖ := Real.arctan_strictMono.monotone (hle x)
    have hΔ : 0 ≤ C * (Real.arctan ‖x‖ - Real.arctan ‖P x‖) :=
      mul_nonneg hC0 (sub_nonneg.mpr hmono)
    by_cases h : R + 1 ≤ ‖x‖
    · rw [θ_eq_one R h]
      have h1 : |g x - g (P x)| ≤ |g x| + |g (P x)| := abs_sub _ _
      have h2 := hB x
      have h3 := hB (P x)
      linarith
    · rw [not_le] at h
      have hθ : 0 ≤ 2 * B * θ R ‖x‖ := mul_nonneg (by positivity) (θ_nonneg _ _)
      set t : ℝ := K * ‖x - P x‖ with ht
      have ht0 : 0 ≤ t := mul_nonneg hK (norm_nonneg _)
      have ht1 : |g x - g (P x)| ≤ t := hLip x (P x)
      have hgap := arctan_gap ‖P x‖ ‖x‖ (R + 1) (norm_nonneg _) (hle x) h.le
      have hb0 : 0 ≤ ‖P x‖ := norm_nonneg _
      have ha0 : 0 ≤ ‖x‖ := norm_nonneg _
      have hsq : t ^ 2 = K ^ 2 * (‖x‖ ^ 2 - ‖P x‖ ^ 2) := by
        rw [ht, mul_pow, hpy]
      have h5 : ‖x‖ ^ 2 - ‖P x‖ ^ 2 ≤
          2 * (R + 1) * ((1 + (R + 1) ^ 2) * (Real.arctan ‖x‖ - Real.arctan ‖P x‖)) := by
        have h6 : ‖x‖ ^ 2 - ‖P x‖ ^ 2 = (‖x‖ - ‖P x‖) * (‖x‖ + ‖P x‖) := by ring
        have h7 : ‖x‖ + ‖P x‖ ≤ 2 * (R + 1) := by linarith [hle x]
        have h8 : 0 ≤ ‖x‖ - ‖P x‖ := sub_nonneg.mpr (hle x)
        calc ‖x‖ ^ 2 - ‖P x‖ ^ 2 = (‖x‖ - ‖P x‖) * (‖x‖ + ‖P x‖) := h6
          _ ≤ (‖x‖ - ‖P x‖) * (2 * (R + 1)) := mul_le_mul_of_nonneg_left h7 h8
          _ ≤ ((1 + (R + 1) ^ 2) * (Real.arctan ‖x‖ - Real.arctan ‖P x‖)) * (2 * (R + 1)) :=
            mul_le_mul_of_nonneg_right hgap (by positivity)
          _ = _ := by ring
      have h9 : t ^ 2 ≤ 4 * η * (C * (Real.arctan ‖x‖ - Real.arctan ‖P x‖)) := by
        rw [hsq]
        have h10 : K ^ 2 * (‖x‖ ^ 2 - ‖P x‖ ^ 2) ≤ K ^ 2 *
            (2 * (R + 1) * ((1 + (R + 1) ^ 2) * (Real.arctan ‖x‖ - Real.arctan ‖P x‖))) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
        have h11 : K ^ 2 * (2 * (R + 1) *
            ((1 + (R + 1) ^ 2) * (Real.arctan ‖x‖ - Real.arctan ‖P x‖))) =
            4 * η * (C * (Real.arctan ‖x‖ - Real.arctan ‖P x‖)) := by
          have : 4 * η * (C * (Real.arctan ‖x‖ - Real.arctan ‖P x‖)) =
              2 * (C * (2 * η)) * (Real.arctan ‖x‖ - Real.arctan ‖P x‖) := by ring
          rw [this, hCη]
          ring
        linarith
      have h12 : 4 * η * t ≤ 4 * η * (η + C * (Real.arctan ‖x‖ - Real.arctan ‖P x‖)) := by
        nlinarith [sq_nonneg (t - 2 * η)]
      have h13 : t ≤ η + C * (Real.arctan ‖x‖ - Real.arctan ‖P x‖) :=
        le_of_mul_le_mul_left h12 (by positivity)
      linarith
  have hΛW : Λ W = η * Λ (BoundedContinuousFunction.const H 1) +
      C * (Λ Farc - Λ (Farc.compContinuous ⟨P, hP⟩)) + 2 * B * Λ (ψ R) := by
    simp only [W, map_add, map_smul, map_sub, smul_eq_mul]
  rw [← hΛW, abs_le]
  constructor
  · have h1 : Λ (g.compContinuous ⟨P, hP⟩ - g) ≤ Λ W := pos_mono Λ hpos (fun x => by
      have := (abs_le.mp (hpt x)).1
      simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply,
        BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
      linarith)
    rw [map_sub] at h1
    linarith
  · have h1 : Λ (g - g.compContinuous ⟨P, hP⟩) ≤ Λ W := pos_mono Λ hpos (fun x => by
      have := (abs_le.mp (hpt x)).2
      simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply,
        BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
      linarith)
    rw [map_sub] at h1
    linarith

theorem lip_case (L M : (H →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hLpos : ∀ g : H →ᵇ ℝ, (∀ x, 0 ≤ g x) → 0 ≤ L g)
    (hMpos : ∀ g : H →ᵇ ℝ, (∀ x, 0 ≤ g x) → 0 ≤ M g)
    (P : ℕ → H → H) (hP : ∀ n, Continuous (P n)) (hle : ∀ n x, ‖P n x‖ ≤ ‖x‖)
    (hpy : ∀ n x, ‖x - P n x‖ ^ 2 = ‖x‖ ^ 2 - ‖P n x‖ ^ 2)
    (hLM : ∀ n (u : H →ᵇ ℝ),
      L (u.compContinuous ⟨P n, hP n⟩) = M (u.compContinuous ⟨P n, hP n⟩))
    (h1 : L (BoundedContinuousFunction.const H 1) = 1)
    (h1' : M (BoundedContinuousFunction.const H 1) = 1)
    (hF : L Farc = M Farc)
    (hε : Tendsto (fun n => M Farc - M ((Farc : H →ᵇ ℝ).compContinuous ⟨P n, hP n⟩))
      atTop (𝓝 0))
    (hψ : ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 ≤ R ∧ M (ψ R) ≤ δ)
    (g : H →ᵇ ℝ) (K B : ℝ) (hK : 0 ≤ K) (hLip : ∀ x y, |g x - g y| ≤ K * ‖x - y‖)
    (hB : ∀ x, |g x| ≤ B) : L g = M g := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  refine eq_of_abs_sub_le_all (fun ε hε0 => ?_)
  set δ : ℝ := ε / (3 + 4 * B) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδε : (3 + 4 * B) * δ = ε := by rw [hδ]; field_simp
  obtain ⟨R, hR, hMψ⟩ := hψ δ hδ0
  set C₁ : ℝ := K ^ 2 * (R + 1) * (1 + (R + 1) ^ 2) / (2 * δ) with hC₁
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  set C₂ : ℝ := 1 + (R + 1) ^ 2 with hC₂
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hD : 0 < 2 * C₁ + 2 * B * C₂ + 1 := by positivity
  obtain ⟨n, hn⟩ :=
    ((tendsto_order.1 hε).2 (δ / (2 * C₁ + 2 * B * C₂ + 1)) (by positivity)).exists
  set e : ℝ := M Farc - M ((Farc : H →ᵇ ℝ).compContinuous ⟨P n, hP n⟩) with he
  have he0 : 0 ≤ e := by
    have h := pos_mono M hMpos (u := (Farc : H →ᵇ ℝ).compContinuous ⟨P n, hP n⟩) (v := Farc)
      (fun x => by
        simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
          Farc_apply]
        exact Real.arctan_strictMono.monotone (hle n x))
    rw [he]; linarith
  have heL : L Farc - L ((Farc : H →ᵇ ℝ).compContinuous ⟨P n, hP n⟩) = e := by
    rw [hF, hLM]
  have hDe : (2 * C₁ + 2 * B * C₂ + 1) * e < δ := by
    rw [lt_div_iff₀ hD] at hn; linarith
  have i1 := core_ineq L hLpos (P n) (hP n) (hle n) (hpy n) g K B hK hLip hB R δ hR hδ0
  have i2 := core_ineq M hMpos (P n) (hP n) (hle n) (hpy n) g K B hK hLip hB R δ hR hδ0
  rw [h1, heL, ← hC₁] at i1
  rw [h1', ← he, ← hC₁] at i2
  have i3 : L (ψ R) - L ((ψ R : H →ᵇ ℝ).compContinuous ⟨P n, hP n⟩) ≤ C₂ * e := by
    have h := pos_mono L hLpos (u := ψ R - (ψ R : H →ᵇ ℝ).compContinuous ⟨P n, hP n⟩)
      (v := C₂ • (Farc - (Farc : H →ᵇ ℝ).compContinuous ⟨P n, hP n⟩)) (fun x => by
        simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_smul,
          Pi.sub_apply, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
          ψ_apply, Farc_apply, smul_eq_mul]
        exact θ_gap R _ _ hR (norm_nonneg _) (hle n x))
    rw [map_sub, map_smul, map_sub, heL, smul_eq_mul] at h
    exact h
  have i4 : M ((ψ R : H →ᵇ ℝ).compContinuous ⟨P n, hP n⟩) ≤ M (ψ R) :=
    pos_mono M hMpos (fun x => by
      simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, ψ_apply]
      exact θ_mono R (hle n x))
  rw [hLM] at i3
  have i5 : L (ψ R) ≤ δ + C₂ * e := by linarith
  have hgn := hLM n g
  have tri : |L g - M g| ≤ |L g - L (g.compContinuous ⟨P n, hP n⟩)| +
      |M g - M (g.compContinuous ⟨P n, hP n⟩)| := by
    rw [hgn]
    have h := abs_sub_le (L g) (M (g.compContinuous ⟨P n, hP n⟩)) (M g)
    rw [abs_sub_comm (M (g.compContinuous ⟨P n, hP n⟩)) (M g)] at h
    exact h
  have hBψL : 2 * B * L (ψ R) ≤ 2 * B * (δ + C₂ * e) :=
    mul_le_mul_of_nonneg_left i5 (by positivity)
  have hBψM : 2 * B * M (ψ R) ≤ 2 * B * δ := mul_le_mul_of_nonneg_left hMψ (by positivity)
  linarith

theorem exists_lip_approx (g : H →ᵇ ℝ) :
    ∃ G : ℕ → (H →ᵇ ℝ), (∀ k x, G k x ≤ g x) ∧ (∀ k x, |G k x| ≤ ‖g‖) ∧
      (∀ (k : ℕ) (x y : H), |G k x - G k y| ≤ (k : ℝ) * ‖x - y‖) ∧
      (∀ x, Tendsto (fun k => G k x) atTop (𝓝 (g x))) := by
  set B : ℝ := ‖g‖ with hBdef
  have hgB : ∀ x, |g x| ≤ B := fun x => by
    have h := g.norm_coe_le_norm x
    rwa [Real.norm_eq_abs] at h
  let raw : ℕ → H → ℝ := fun k x => ⨅ y : H, (g y + (k : ℝ) * ‖x - y‖)
  have hbdd : ∀ (k : ℕ) (x : H),
      BddBelow (Set.range fun y : H => g y + (k : ℝ) * ‖x - y‖) := by
    intro k x
    refine ⟨-B, ?_⟩
    rintro _ ⟨y, rfl⟩
    have h1 := (abs_le.mp (hgB y)).1
    have h2 : 0 ≤ (k : ℝ) * ‖x - y‖ := by positivity
    change -B ≤ g y + (k : ℝ) * ‖x - y‖
    linarith
  have hlow : ∀ k x, -B ≤ raw k x := by
    intro k x
    refine le_ciInf (fun y => ?_)
    have h1 := (abs_le.mp (hgB y)).1
    have h2 : 0 ≤ (k : ℝ) * ‖x - y‖ := by positivity
    linarith
  have hup : ∀ k x, raw k x ≤ g x := by
    intro k x
    have h := ciInf_le (hbdd k x) x
    simpa using h
  have hlip1 : ∀ k x x', raw k x ≤ raw k x' + (k : ℝ) * ‖x - x'‖ := by
    intro k x x'
    rw [← sub_le_iff_le_add]
    refine le_ciInf (fun y => ?_)
    have h1 : raw k x ≤ g y + (k : ℝ) * ‖x - y‖ := ciInf_le (hbdd k x) y
    have h2 : ‖x - y‖ ≤ ‖x - x'‖ + ‖x' - y‖ := norm_sub_le_norm_sub_add_norm_sub x x' y
    have h3 : (k : ℝ) * ‖x - y‖ ≤ (k : ℝ) * (‖x - x'‖ + ‖x' - y‖) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
    linarith
  have hlip : ∀ k x y, |raw k x - raw k y| ≤ (k : ℝ) * ‖x - y‖ := by
    intro k x y
    rw [abs_sub_le_iff]
    constructor
    · linarith [hlip1 k x y]
    · have h := hlip1 k y x
      rw [norm_sub_rev] at h
      linarith
  have hcont : ∀ k, Continuous (raw k) := by
    intro k
    have h : LipschitzWith (k : NNReal) (raw k) := LipschitzWith.of_dist_le_mul (fun x y => by
      rw [Real.dist_eq, dist_eq_norm]
      simpa using hlip k x y)
    exact h.continuous
  have habs : ∀ k x, |raw k x| ≤ B := fun k x => by
    rw [abs_le]
    exact ⟨hlow k x, le_trans (hup k x) (abs_le.mp (hgB x)).2⟩
  refine ⟨fun k => BoundedContinuousFunction.ofNormedAddCommGroup (raw k) (hcont k) B
    (fun x => by rw [Real.norm_eq_abs]; exact habs k x),
    fun k x => hup k x, fun k x => habs k x, fun k x y => hlip k x y, ?_⟩
  intro x
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨d, hd, hcontx⟩ := Metric.continuous_iff.mp g.continuous x (ε / 2) (by positivity)
  refine ⟨⌈2 * B / d⌉₊, fun k hk => ?_⟩
  have hkd : 2 * B ≤ (k : ℝ) * d := by
    have h1 : 2 * B / d ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hk)
    rwa [div_le_iff₀ hd] at h1
  have hge : g x - ε / 2 ≤ raw k x := by
    refine le_ciInf (fun y => ?_)
    by_cases hy : dist y x < d
    · have h1 := hcontx y hy
      rw [Real.dist_eq] at h1
      have h2 := (abs_lt.mp h1).1
      have h3 : 0 ≤ (k : ℝ) * ‖x - y‖ := by positivity
      linarith
    · rw [not_lt, dist_comm, dist_eq_norm] at hy
      have h1 := (abs_le.mp (hgB y)).1
      have h2 := (abs_le.mp (hgB x)).2
      have h3 : (k : ℝ) * d ≤ (k : ℝ) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg k)
      linarith
  have hle' := hup k x
  change dist (raw k x) (g x) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.MO500969

open OMA.MO500969 MeasureTheory Filter Topology BoundedContinuousFunction in
theorem OMA.solution : type_of% @OMA.S_mo_500969.main := by
  intro H _ _ _ _ _ _ _ L μ _ hpos hweak hf g
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  obtain ⟨P, hP, hPw, hle, hpy, hlim⟩ := exists_proj H
  let M : (H →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∫ x, u x ∂μ
      map_add' := fun u v => by
        simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
        exact integral_add (u.integrable μ) (v.integrable μ)
      map_smul' := fun c u => by
        simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c _ }
  have hMdef : ∀ u : H →ᵇ ℝ, M u = ∫ x, u x ∂μ := fun u => rfl
  have hMpos : ∀ u : H →ᵇ ℝ, (∀ x, 0 ≤ u x) → 0 ≤ M u := fun u hu => integral_nonneg hu
  let Ll : (H →ᵇ ℝ) →ₗ[ℝ] ℝ := L.toLinearMap
  have hLl : ∀ u, Ll u = L u := fun u => rfl
  have hLlpos : ∀ u : H →ᵇ ℝ, (∀ x, 0 ≤ u x) → 0 ≤ Ll u := hpos
  have hLM : ∀ n (u : H →ᵇ ℝ),
      Ll (u.compContinuous ⟨P n, hP n⟩) = M (u.compContinuous ⟨P n, hP n⟩) := by
    intro n u
    exact hweak _
      (show Continuous (fun x : Hw H => u (P n (x : H))) from u.continuous.comp (hPw n))
  have h1 : Ll (BoundedContinuousFunction.const H 1) = 1 := by
    have h := hweak (BoundedContinuousFunction.const H 1)
      (show Continuous (fun _ : Hw H => (1 : ℝ)) from continuous_const)
    rw [hLl, h]
    simp
  have h1' : M (BoundedContinuousFunction.const H 1) = 1 := by
    rw [hMdef]
    simp
  have hF : Ll Farc = M Farc := hf Farc (fun x => rfl)
  have hε : Tendsto (fun n => M Farc - M ((Farc : H →ᵇ ℝ).compContinuous ⟨P n, hP n⟩))
      atTop (𝓝 0) := by
    have h : Tendsto (fun n => ∫ x, Real.arctan ‖P n x‖ ∂μ) atTop
        (𝓝 (∫ x, Real.arctan ‖x‖ ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => Real.pi / 2) (fun n => ?_)
        (integrable_const _) (fun n => ?_) ?_
      · exact (Real.continuous_arctan.comp (hP n).norm).aestronglyMeasurable
      · exact Filter.Eventually.of_forall (fun x => by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
      · exact Filter.Eventually.of_forall (fun x =>
          (Real.continuous_arctan.tendsto _).comp ((continuous_norm.tendsto _).comp (hlim x)))
    have h3 : ∀ n, M ((Farc : H →ᵇ ℝ).compContinuous ⟨P n, hP n⟩) =
        ∫ x, Real.arctan ‖P n x‖ ∂μ := fun n => rfl
    have h4 : M (Farc : H →ᵇ ℝ) = ∫ x, Real.arctan ‖x‖ ∂μ := rfl
    simp only [h3, h4]
    simpa using (tendsto_const_nhds (x := ∫ x, Real.arctan ‖x‖ ∂μ)).sub h
  have hψ : ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 ≤ R ∧ M (ψ R) ≤ δ := by
    intro δ hδ
    have h : Tendsto (fun k : ℕ => ∫ x, θ (k : ℝ) ‖x‖ ∂μ) atTop (𝓝 (∫ _ : H, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
        (integrable_const _) (fun k => ?_) ?_
      · exact (ψ (k : ℝ) : H →ᵇ ℝ).continuous.aestronglyMeasurable
      · exact Filter.Eventually.of_forall (fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (θ_nonneg _ _)]
          exact θ_le_one _ _)
      · refine Filter.Eventually.of_forall (fun x => ?_)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with k hk
        have hxk : ‖x‖ ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hk)
        unfold θ
        rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    rw [integral_zero] at h
    obtain ⟨k, hk⟩ := ((tendsto_order.1 h).2 δ hδ).exists
    exact ⟨k, Nat.cast_nonneg k, le_of_lt hk⟩
  have key : ∀ u : H →ᵇ ℝ, M u ≤ L u := by
    intro u
    obtain ⟨G, hGle, hGB, hGlip, hGlim⟩ := exists_lip_approx u
    have h : Tendsto (fun k => ∫ x, G k x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖u‖)
        (fun k => (G k).continuous.aestronglyMeasurable) (integrable_const _)
        (fun k => Filter.Eventually.of_forall (fun x => by
          rw [Real.norm_eq_abs]
          exact hGB k x))
        (Filter.Eventually.of_forall hGlim)
    refine le_of_tendsto' h (fun k => ?_)
    have e1 : Ll (G k) = M (G k) :=
      lip_case Ll M hLlpos hMpos P hP hle hpy hLM h1 h1' hF hε hψ (G k) k ‖u‖
        (Nat.cast_nonneg k) (hGlip k) (hGB k)
    have e2 : Ll (G k) ≤ Ll u := pos_mono Ll hLlpos (hGle k)
    change M (G k) ≤ L u
    rw [← e1]
    exact e2
  have h2 := key g
  have h3 := key (-g)
  rw [hMdef] at h2 h3
  simp only [map_neg, BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg] at h3
  linarith
