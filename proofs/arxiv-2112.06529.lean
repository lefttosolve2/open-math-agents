import OMAStatements.S_arxiv_2112_06529
import Mathlib

-- Lemma 3.3 of arXiv:2112.06529. With u = s^(p-1) and r = (q-1)/(p-1) > 1 the function is the secant
-- slope (1 - u^r)/(1 - u) of the strictly convex map x -> x^r through 1, hence strictly increasing.
-- It lies between 1 and r by u^r < u and Bernoulli; every value in between is attained by the
-- intermediate value theorem, since the slope tends to r at 1.

namespace OMA.Proof_arxiv_2112_06529

open Set Filter Topology OMA.S_arxiv_2112_06529

theorem main_proof : ∀ p q : ℝ, 1 < p → p < q →
    StrictMonoOn (h p q) (Set.Ioo 0 1) ∧
      Set.BijOn (h p q) (Set.Ioo 0 1) (Set.Ioo 1 ((q - 1) / (p - 1))) := by
  intro p q hp hpq
  have ha : 0 < p - 1 := by linarith
  have hr : 1 < (q - 1) / (p - 1) := by rw [one_lt_div ha]; linarith
  have hq : q - 1 = (p - 1) * ((q - 1) / (p - 1)) := by field_simp
  generalize (q - 1) / (p - 1) = r at hr hq ⊢
  have key : ∀ s ∈ Ioo (0 : ℝ) 1,
      h p q s = (1 - (s ^ (p - 1)) ^ r) / (1 - s ^ (p - 1)) := by
    intro s hs
    unfold h
    rw [hq, Real.rpow_mul hs.1.le]
  have hu : ∀ s ∈ Ioo (0 : ℝ) 1, s ^ (p - 1) ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨Real.rpow_pos_of_pos hs.1 _, Real.rpow_lt_one hs.1.le hs.2 ha⟩
  have hconv := strictConvexOn_rpow hr
  have hmono : StrictMonoOn (h p q) (Ioo 0 1) := by
    intro s hs t ht hst
    rw [key s hs, key t ht]
    have h1 := hu s hs
    have h2 := hu t ht
    have hlt : s ^ (p - 1) < t ^ (p - 1) := Real.rpow_lt_rpow hs.1.le hst ha
    have := hconv.secant_strict_mono (a := 1) (x := s ^ (p - 1)) (y := t ^ (p - 1)) (by simp)
      (mem_Ici.2 h1.1.le) (mem_Ici.2 h2.1.le) h1.2.ne h2.2.ne hlt
    simp only [Real.one_rpow] at this
    rw [← neg_sub (1 : ℝ) ((s ^ (p - 1)) ^ r), ← neg_sub (1 : ℝ) (s ^ (p - 1)), neg_div_neg_eq,
      ← neg_sub (1 : ℝ) ((t ^ (p - 1)) ^ r), ← neg_sub (1 : ℝ) (t ^ (p - 1)), neg_div_neg_eq]
      at this
    exact this
  refine ⟨hmono, ?_, hmono.injOn, ?_⟩
  · intro s hs
    obtain ⟨u0, u1⟩ := hu s hs
    rw [key s hs]
    generalize s ^ (p - 1) = u at u0 u1
    have hd : 0 < 1 - u := by linarith
    constructor
    · rw [lt_div_iff₀ hd]
      have : u ^ r < u ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_gt u0 u1 hr
      rw [Real.rpow_one] at this
      linarith
    · rw [div_lt_iff₀ hd]
      have := one_add_mul_self_lt_rpow_one_add (s := u - 1) (p := r) (by linarith) (by linarith) hr
      rw [add_sub_cancel] at this
      nlinarith
  · intro y hy
    -- the slope of x ^ r at 1 tends to r
    have hder : HasDerivAt (fun x : ℝ => x ^ r) (r * (1 : ℝ) ^ (r - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    rw [Real.one_rpow, mul_one, hasDerivAt_iff_tendsto_slope] at hder
    have hev : ∀ᶠ u in 𝓝[<] (1 : ℝ), y < slope (fun x : ℝ => x ^ r) 1 u :=
      (hder.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_lt hx))).eventually
        (lt_mem_nhds hy.2)
    have hIoo : ∀ᶠ u in 𝓝[<] (1 : ℝ), u ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
    obtain ⟨u1, hu1, hu1'⟩ := (hev.and hIoo).exists
    set φ : ℝ → ℝ := fun u => 1 - u ^ r - y * (1 - u) with hφ
    have hcont : ContinuousOn φ (Icc 0 u1) :=
      (((continuous_const.sub (Real.continuous_rpow_const (by linarith))).sub
        (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn
    have h0 : φ 0 < 0 := by
      simp only [hφ, Real.zero_rpow (by linarith : r ≠ 0)]
      linarith [hy.1]
    have h1 : 0 < φ u1 := by
      simp only [hφ]
      rw [slope_def_field, Real.one_rpow, ← neg_sub (1 : ℝ) (u1 ^ r), ← neg_sub (1 : ℝ) u1,
        neg_div_neg_eq, lt_div_iff₀ (by linarith [hu1'.2])] at hu1
      linarith
    obtain ⟨u, hu0, hφu⟩ := intermediate_value_Ioo hu1'.1.le hcont ⟨h0, h1⟩
    have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0.1, hu0.2.trans hu1'.2⟩
    have hs : u ^ (p - 1)⁻¹ ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.rpow_pos_of_pos hu01.1 _, Real.rpow_lt_one hu01.1.le hu01.2 (inv_pos.2 ha)⟩
    refine ⟨u ^ (p - 1)⁻¹, hs, ?_⟩
    rw [key _ hs, ← Real.rpow_mul hu01.1.le, inv_mul_cancel₀ ha.ne', Real.rpow_one,
      div_eq_iff (by linarith [hu01.2])]
    simp only [hφ] at hφu
    linarith

end OMA.Proof_arxiv_2112_06529

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_06529.main :=
  OMA.Proof_arxiv_2112_06529.main_proof
