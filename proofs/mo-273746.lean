import OMAStatements.S_mo_273746
import Mathlib

-- Problem: mo-273746
-- Upstream: https://mathoverflow.net/questions/273746
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux273746
open OMA.S_mo_273746 Metric Filter Set

abbrev P2 := EuclideanSpace ℝ (Fin 2)

def S : Set P2 := {p | 0 ≤ p 1 ∧ p 1 ≤ 1}

abbrev X : Type := S

noncomputable def clamp (b : ℝ) : ℝ := max 0 (min b 1)

theorem clamp_mem (b : ℝ) : 0 ≤ clamp b ∧ clamp b ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem clamp_of (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) : clamp b = b := by
  unfold clamp; rw [min_eq_left h1, max_eq_right h0]

theorem clamp_lip (s t : ℝ) : |clamp s - clamp t| ≤ |s - t| := by
  unfold clamp
  have h1 := le_abs_self (s - t)
  have h2 := neg_abs_le (s - t)
  rw [abs_le]
  constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

noncomputable def pt (a b : ℝ) : X :=
  ⟨WithLp.toLp 2 ![a, clamp b], by
    simp only [S, Set.mem_ofPred_eq]
    exact clamp_mem b⟩

def c0 (x : X) : ℝ := x.1 0
def c1 (x : X) : ℝ := x.1 1

theorem c0_pt (a b : ℝ) : c0 (pt a b) = a := rfl
theorem c1_pt (a b : ℝ) : c1 (pt a b) = clamp b := rfl

theorem c1_mem (x : X) : 0 ≤ c1 x ∧ c1 x ≤ 1 := x.2

theorem ext' (x y : X) (h0 : c0 x = c0 y) (h1 : c1 x = c1 y) : x = y := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem dist_X (x y : X) : dist x y = √((c0 x - c0 y) ^ 2 + (c1 x - c1 y) ^ 2) := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs]
  rfl

theorem dist_lo (x y : X) : |c0 x - c0 y| ≤ dist x y := by
  rw [dist_X]; exact Real.abs_le_sqrt (by nlinarith)

theorem dist_hi (x y : X) : dist x y ≤ |c0 x - c0 y| + 1 := by
  rw [dist_X, Real.sqrt_le_iff]
  have := c1_mem x; have := c1_mem y
  refine ⟨by positivity, ?_⟩
  have ha := abs_nonneg (c0 x - c0 y)
  have hs := sq_abs (c0 x - c0 y)
  nlinarith

noncomputable def g (w x y : ℝ) : ℝ := (|x - w| + |y - w| - |x - y|) / 2

theorem line4 (w x y z : ℝ) : g w x z ≤ g w x y ∨ g w y z ≤ g w x y := by
  unfold g
  rcases abs_cases (x - w) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (z - w) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases (x - z) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases (y - w) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
  rcases abs_cases (y - z) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
  rcases abs_cases (x - y) with ⟨h6, _⟩ | ⟨h6, _⟩ <;>
  rw [h1, h2, h3, h4, h5, h6] <;>
  first | (left; linarith) | (right; linarith)

theorem gp_lo (w x y : X) : g (c0 w) (c0 x) (c0 y) - 1 / 2 ≤ gromovProduct w x y := by
  unfold gromovProduct g
  have := dist_lo x w; have := dist_lo y w; have := dist_hi x y
  linarith

theorem gp_hi (w x y : X) : gromovProduct w x y ≤ g (c0 w) (c0 x) (c0 y) + 1 := by
  unfold gromovProduct g
  have := dist_hi x w; have := dist_hi y w; have := dist_lo x y
  linarith

theorem hyp : IsHyperbolic X 3 := by
  intro w x y z
  have a1 := gp_hi w x z; have a2 := gp_hi w y z; have a3 := gp_lo w x y
  rcases line4 (c0 w) (c0 x) (c0 y) (c0 z) with h | h
  · have := min_le_left (gromovProduct w x z) (gromovProduct w y z); linarith
  · have := min_le_right (gromovProduct w x z) (gromovProduct w y z); linarith

noncomputable def seg (x y : X) (s : ℝ) : X :=
  pt (c0 x + s / dist x y * (c0 y - c0 x)) (c1 x + s / dist x y * (c1 y - c1 x))

theorem geod : IsGeodesicSpace X := by
  intro x y
  by_cases hd : dist x y = 0
  · have hxy : x = y := dist_eq_zero.1 hd
    subst hxy
    refine ⟨fun _ => x, rfl, rfl, ?_⟩
    intro s hs t ht
    rw [hd] at hs ht
    have : s = 0 := le_antisymm hs.2 hs.1
    have : t = 0 := le_antisymm ht.2 ht.1
    simp [*]
  have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
  have hc1 : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      clamp (c1 x + τ * (c1 y - c1 x)) = c1 x + τ * (c1 y - c1 x) := by
    intro τ h0 h1
    have := c1_mem x; have := c1_mem y
    apply clamp_of <;> nlinarith
  refine ⟨seg x y, ?_, ?_, ?_⟩
  · apply ext'
    · simp [seg, c0_pt]
    · rw [seg, c1_pt, zero_div, zero_mul, add_zero]; exact clamp_of _ (c1_mem x).1 (c1_mem x).2
  · apply ext'
    · simp only [seg, c0_pt]; rw [div_self hd]; ring
    · rw [seg, c1_pt, div_self hd]
      rw [show c1 x + 1 * (c1 y - c1 x) = c1 y by ring]
      exact clamp_of _ (c1_mem y).1 (c1_mem y).2
  · intro s hs t ht
    have hs0 : 0 ≤ s / dist x y := div_nonneg hs.1 hpos.le
    have hs1 : s / dist x y ≤ 1 := (div_le_one hpos).2 hs.2
    have ht0 : 0 ≤ t / dist x y := div_nonneg ht.1 hpos.le
    have ht1 : t / dist x y ≤ 1 := (div_le_one hpos).2 ht.2
    rw [dist_X, seg, seg, c0_pt, c0_pt, c1_pt, c1_pt, hc1 _ hs0 hs1, hc1 _ ht0 ht1]
    have key : (c0 x + s / dist x y * (c0 y - c0 x) - (c0 x + t / dist x y * (c0 y - c0 x))) ^ 2
        + (c1 x + s / dist x y * (c1 y - c1 x) - (c1 x + t / dist x y * (c1 y - c1 x))) ^ 2
        = ((s - t) / dist x y) ^ 2 * ((c0 x - c0 y) ^ 2 + (c1 x - c1 y) ^ 2) := by ring
    rw [key, Real.sqrt_mul (sq_nonneg _), ← dist_X, Real.sqrt_sq_eq_abs, abs_div,
      abs_of_pos hpos, div_mul_cancel₀ _ hd]

noncomputable def r (t : ℝ) : X := pt t 0

theorem ray : IsGeodesicRay r := by
  intro s t _ _
  rw [dist_X, r, r, c0_pt, c0_pt, c1_pt, c1_pt, sub_self, zero_pow two_ne_zero, add_zero,
    Real.sqrt_sq_eq_abs]

theorem busemann_eq (x : X) : busemann r x = -c0 x := by
  apply Tendsto.limUnder_eq
  have hd : ∀ t, dist x (r t) = √((c0 x - t) ^ 2 + (c1 x) ^ 2) := by
    intro t; rw [dist_X, r, c0_pt, c1_pt, clamp_of 0 le_rfl zero_le_one, sub_zero]
  have hlim : Tendsto (fun t : ℝ => -c0 x + (t - c0 x)⁻¹) atTop (nhds (-c0 x)) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-c0 x) tendsto_id))
    simpa [sub_eq_add_neg] using this.const_add (-c0 x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop (c0 x)] with t ht
    rw [hd]
    have : |c0 x - t| ≤ √((c0 x - t) ^ 2 + c1 x ^ 2) := Real.abs_le_sqrt (by nlinarith)
    rw [abs_of_neg (by linarith)] at this
    linarith
  · filter_upwards [eventually_gt_atTop (c0 x)] with t ht
    rw [hd]
    have hA : 0 < t - c0 x := by linarith
    have hm := c1_mem x
    have : √((c0 x - t) ^ 2 + c1 x ^ 2) ≤ (t - c0 x) + (t - c0 x)⁻¹ := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hi : (t - c0 x) * (t - c0 x)⁻¹ = 1 := mul_inv_cancel₀ hA.ne'
      have : 0 ≤ ((t - c0 x)⁻¹) ^ 2 := sq_nonneg _
      nlinarith
    linarith

theorem horosphere_eq : horosphere r = {x | c0 x = 0} := by
  ext x; simp [horosphere, busemann_eq]

theorem horoball_eq : horoball r = {x | 0 ≤ c0 x} := by
  ext x; simp [horoball, busemann_eq]

noncomputable def π (x : X) : X := pt 0 (c1 x)

theorem proj : IsNearestProj (horosphere r) π := by
  intro x
  rw [horosphere_eq]
  refine ⟨by simp [π, c0_pt], ?_⟩
  intro h hh hne
  simp only [Set.mem_ofPred_eq] at hh
  have hc : clamp (c1 x) = c1 x := clamp_of _ (c1_mem x).1 (c1_mem x).2
  have h1 : c1 h ≠ c1 x := by
    intro e; apply hne; apply ext'
    · rw [hh, π, c0_pt]
    · rw [e, π, c1_pt, hc]
  rw [dist_X, dist_X, π, c0_pt, c1_pt, hc, hh, sub_self, zero_pow two_ne_zero, add_zero]
  apply Real.sqrt_lt_sqrt (sq_nonneg _)
  have : 0 < (c1 x - c1 h) ^ 2 := by
    have : c1 x - c1 h ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    positivity
  linarith

noncomputable def γ (t : ℝ) : X := pt (-1) t

theorem dist_γ (s t : ℝ) : dist (γ s) (γ t) = |clamp s - clamp t| := by
  rw [dist_X, γ, γ, c0_pt, c0_pt, c1_pt, c1_pt, sub_self, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq_eq_abs]

theorem γ_lip : LipschitzWith 1 γ := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_γ, NNReal.coe_one, one_mul, Real.dist_eq]
  exact clamp_lip s t

theorem γ_far (t : ℝ) : γ t ∉ horoball r ∧ 1 ≤ infDist (γ t) (horosphere r) := by
  refine ⟨by rw [horoball_eq]; simp [γ, c0_pt], ?_⟩
  rw [horosphere_eq, le_infDist ⟨pt 0 0, by simp [c0_pt]⟩]
  intro h hh
  simp only [Set.mem_ofPred_eq] at hh
  have := dist_lo (γ t) h
  rw [γ, c0_pt, hh] at this
  norm_num at this
  exact this

theorem πγ01 : dist ((π ∘ γ) 0) ((π ∘ γ) 1) = 1 := by
  simp only [Function.comp, π, γ, c1_pt]
  rw [dist_X, c0_pt, c0_pt, c1_pt, c1_pt, clamp_of 0 le_rfl zero_le_one,
    clamp_of 1 zero_le_one le_rfl, clamp_of 0 le_rfl zero_le_one, clamp_of 1 zero_le_one le_rfl]
  norm_num

theorem γ01 : dist (γ 0) (γ 1) = 1 := by
  rw [dist_γ, clamp_of 0 le_rfl zero_le_one, clamp_of 1 zero_le_one le_rfl]; norm_num

theorem var_γ : eVariationOn γ (Icc 0 1) ≤ 1 := by
  have h1 := (γ_lip.lipschitzOnWith (s := Set.univ)).comp_eVariationOn_le
    (g := id) (s := Icc (0 : ℝ) 1) (Set.mapsTo_univ _ _)
  have h2 : eVariationOn (id : ℝ → ℝ) (Icc 0 1) ≤ 1 := by
    have := (monotoneOn_id (s := Icc (0 : ℝ) 1)).eVariationOn_eq
      (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [Set.inter_self] at this
    rw [this]; simp
  calc eVariationOn γ (Icc 0 1) = eVariationOn (γ ∘ id) (Icc 0 1) := rfl
    _ ≤ (1 : NNReal) * eVariationOn id (Icc 0 1) := h1
    _ ≤ 1 := by simpa using h2

theorem var_πγ : 1 ≤ eVariationOn (π ∘ γ) (Icc 0 1) := by
  have := eVariationOn.edist_le (π ∘ γ) (x := 0) (y := 1) (s := Icc (0 : ℝ) 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rw [edist_dist, πγ01, ENNReal.ofReal_one] at this
  exact this

end OMA.Aux273746

open OMA.Aux273746 OMA.S_mo_273746 in
theorem OMA.solution : type_of% @OMA.S_mo_273746.main := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨α, hα, hk⟩ := h X 3 hyp geod r ray π proj
    have := hk 1 one_pos γ γ_lip.continuous.continuousOn (fun t _ => γ_far t)
    have hlt : ENNReal.ofReal (Real.exp (-(α * 1))) < 1 := by
      rw [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]; linarith
    have := this.trans (mul_le_mul' le_rfl var_γ)
    rw [mul_one] at this
    exact absurd (var_πγ.trans this) (not_le.2 hlt)
  · obtain ⟨α, hα, hk⟩ := h X 3 hyp geod r ray π proj
    have := hk 1 one_pos γ γ_lip.continuous.continuousOn (fun t _ => γ_far t)
    have h01 : dist (π (γ 0)) (π (γ 1)) = 1 := πγ01
    rw [h01, γ01, mul_one] at this
    have : 1 < Real.exp (α * 1) := Real.one_lt_exp_iff.2 (by linarith)
    linarith
