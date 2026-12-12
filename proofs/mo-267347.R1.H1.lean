import OMAReductions.R_mo_267347_R1

-- Credit: @para1lel
-- Reflecting one normal across the other doubles the angle and the area of
-- an acute lune. Iterating this observation controls the error for all angles.

open OMA.S_mo_267347 (Space Sphere cap)
open Set MeasureTheory Real
open scoped RealInnerProductSpace Pointwise InnerProductSpace

namespace SphericalLune
noncomputable section

variable {n : ℕ}

abbrev σ (n : ℕ) : Measure (Sphere n) := (volume : Measure (Space n)).toSphere

def hemi (x : Space n) : Set (Sphere n) := {z | 0 ≤ ⟪(z : Space n), x⟫}

def wedge (x y : Space n) : Set (Sphere n) :=
  {z | 0 ≤ ⟪(z : Space n), x⟫ ∧ ⟪(z : Space n), y⟫ < 0}

def area (x y : Space n) := (σ n).real (wedge x y)

lemma measurable_wedge (x y : Space n) : MeasurableSet (wedge x y) := by
  change MeasurableSet (hemi x ∩ {z : Sphere n | ⟪(z : Space n), y⟫ < 0})
  unfold hemi
  apply MeasurableSet.inter
  · exact measurableSet_le measurable_const (continuous_subtype_val.inner continuous_const).measurable
  · exact measurableSet_lt (continuous_subtype_val.inner continuous_const).measurable measurable_const

lemma equator_null (y : Space n) (hy : ‖y‖ = 1) :
    (σ n).real {z : Sphere n | ⟪(z : Space n), y⟫ = 0} = 0 := by
  have hS : MeasurableSet {z : Sphere n | ⟪(z : Space n), y⟫ = 0} :=
    measurableSet_eq_fun (continuous_subtype_val.inner continuous_const).measurable measurable_const
  have hne : (ℝ ∙ y)ᗮ ≠ ⊤ := by
    intro h
    have hmem : y ∈ (ℝ ∙ y)ᗮ := h ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq, hy] at hmem
    norm_num at hmem
  have hsub : Ioo (0 : ℝ) 1 • (Subtype.val '' {z : Sphere n | ⟪(z : Space n), y⟫ = 0}) ⊆
      ((ℝ ∙ y)ᗮ : Set (Space n)) := by
    rintro _ ⟨r, _, _, ⟨z, hz, rfl⟩, rfl⟩
    change ⟪(z : Space n), y⟫ = 0 at hz
    exact Submodule.smul_mem _ _ (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      ((real_inner_comm _ _).trans hz))
  rw [measureReal_def, σ, Measure.toSphere_apply' _ hS,
    measure_mono_null hsub (Measure.addHaar_submodule volume _ hne), mul_zero, ENNReal.toReal_zero]

lemma supplement (x y : Space n) (hy : ‖y‖ = 1) :
    area x y + area x (-y) = (σ n).real (hemi x) := by
  have hdis : Disjoint (wedge x y) (wedge x (-y)) := by
    rw [Set.disjoint_left]
    intro z h h'
    have ht := h'.2
    rw [inner_neg_right] at ht
    exact (not_lt_of_ge (neg_lt_zero.mp ht).le) h.2
  have hu : wedge x y ∪ wedge x (-y) =
      hemi x \ {z : Sphere n | ⟪(z : Space n), y⟫ = 0} := by
    ext z
    simp only [wedge, hemi, mem_union, mem_ofPred_eq, mem_sdiff, inner_neg_right, neg_lt_zero]
    rw [← and_or_left, ← ne_iff_lt_or_gt]
  rw [area, area, ← measureReal_union hdis (measurable_wedge _ _), hu,
    measureReal_sdiff_null (equator_null _ hy)]

-- The radial cone defining spherical area commutes with orthogonal maps.
lemma invariant (R : Space n ≃ₗᵢ[ℝ] Space n) (x y : Space n) :
    area (R x) (R y) = area x y := by
  have hpre : R ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' wedge (R x) (R y))) =
      Ioo (0 : ℝ) 1 • (Subtype.val '' wedge x y) := by
    ext z
    constructor
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, he⟩
      let v : Sphere n := ⟨R.symm u, by simp⟩
      have hv : R (v : Space n) = u := R.apply_symm_apply _
      refine ⟨r, hr, (v : Space n), ⟨v, ?_, rfl⟩, R.injective ?_⟩
      · change 0 ≤ ⟪(u : Space n), R x⟫ ∧ ⟪(u : Space n), R y⟫ < 0 at hu
        rw [← hv, R.inner_map_map, R.inner_map_map] at hu
        exact hu
      · rw [map_smul, hv]; exact he
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
      let v : Sphere n := ⟨R u, by simp⟩
      refine ⟨r, hr, (v : Space n), ⟨v, ?_, rfl⟩, (map_smul R _ _).symm⟩
      change 0 ≤ ⟪R (u : Space n), R x⟫ ∧ ⟪R (u : Space n), R y⟫ < 0
      rw [R.inner_map_map, R.inner_map_map]
      exact hu
  unfold area
  rw [measureReal_def, measureReal_def, σ, Measure.toSphere_apply' _ (measurable_wedge _ _),
    Measure.toSphere_apply' _ (measurable_wedge _ _), ← hpre,
    R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding]

lemma swap (x y : Space n) (h : ‖x‖ = ‖y‖) : area y x = area x y := by
  have hx := Submodule.reflection_sub h
  have hy : (ℝ ∙ (x-y))ᗮ.reflection y = x := by
    calc
      _ = (ℝ ∙ (x-y))ᗮ.reflection ((ℝ ∙ (x-y))ᗮ.reflection x) := congrArg _ hx.symm
      _ = x := Submodule.reflection_reflection _ _
  simpa only [hx, hy] using invariant (ℝ ∙ (x-y))ᗮ.reflection x y

lemma reflect (x y : Space n) (hy : ‖y‖ = 1) :
    area ((2 * ⟪x, y⟫) • y - x) y = area x y := by
  have h := invariant (ℝ ∙ y).reflection x y
  have hy' : (ℝ ∙ y).reflection y = y :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  rw [hy', Submodule.reflection_singleton_apply, hy, real_inner_comm x y] at h
  simpa [mul_smul, two_smul] using h

lemma double (x y : Space n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (a : ℝ) (hxy : ⟪x, y⟫ = cos a) (hp : 0 < cos a) :
    ∃ z : Space n, ‖z‖ = 1 ∧ ⟪x, z⟫ = cos (2*a) ∧ area x z = 2 * area x y := by
  let z := (2 * ⟪x, y⟫) • y - x
  have hz : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), ← real_inner_self_eq_norm_sq]
    simp only [z, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hy, real_inner_comm x y]
    ring
  refine ⟨z, hz, ?_, ?_⟩
  · unfold z
    rw [inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hx, hxy, cos_two_mul]
    ring
  have he (u : Space n) : ⟪u, z⟫ = 2*cos a*⟪u, y⟫ - ⟪u, x⟫ := by
    simp only [z, inner_sub_right, real_inner_smul_right, hxy]
  have hdis : Disjoint (wedge x y) (wedge y z) :=
    Set.disjoint_left.mpr fun _ h h' => not_lt_of_ge h'.1 h.2
  have hu : wedge x z = wedge x y ∪ wedge y z := by
    ext u
    simp only [mem_union, wedge, mem_ofPred_eq, he]
    have hc : 0 < 2*cos a := by positivity
    constructor
    · rintro ⟨hx', hz'⟩
      rcases lt_or_ge ⟪(u : Space n), y⟫ 0 with h|h
      · exact Or.inl ⟨hx', h⟩
      · exact Or.inr ⟨h, hz'⟩
    · rintro (⟨hx', hy'⟩|⟨hy', hz'⟩)
      · exact ⟨hx', sub_neg.mpr ((mul_neg_of_pos_of_neg hc hy').trans_le hx')⟩
      · exact ⟨(mul_nonneg hc.le hy').trans (sub_neg.mp hz').le, hz'⟩
  have hh : area x z = area x y + area y z := by
    rw [area, hu, measureReal_union hdis (measurable_wedge _ _)]
    rfl
  rw [hh, swap z y (hz.trans hy.symm), show area z y = area x y from reflect x y hy, two_mul]

lemma right_angle (x y : Space n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ⟪x, y⟫ = 0) :
    area x y = (π / 2 / π) * (σ n).real (hemi x) := by
  have hr := reflect y x hx
  rw [real_inner_comm x y, h, mul_zero, zero_smul, zero_sub,
    swap x (-y) (by rw [norm_neg, hy, hx]), swap x y (hx.trans hy.symm)] at hr
  rw [← supplement x y hy, hr, show π/2/π = 1/2 by field_simp]
  ring

-- At an acute angle a reflection doubles the error. At an obtuse angle,
-- first pass to the supplement, which only changes its sign. The error
-- stays bounded by the entire hemisphere, even after arbitrarily many steps.
lemma error_bound (x : Space n) (hx : ‖x‖ = 1) (k : ℕ) (y : Space n) (hy : ‖y‖ = 1)
    (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ π) (hxy : ⟪x, y⟫ = cos a) :
    2^k * |area x y - a / π * (σ n).real (hemi x)| ≤ (σ n).real (hemi x) := by
  induction k generalizing y a with
  | zero =>
    rw [pow_zero, one_mul]
    have hm : area x y ≤ (σ n).real (hemi x) := measureReal_mono (fun _ h => h.1)
    have hh : 0 ≤ (σ n).real (hemi x) := measureReal_nonneg
    have hl := mul_le_mul_of_nonneg_right ((div_le_one pi_pos).mpr hb) hh
    have hp : 0 ≤ area x y := measureReal_nonneg
    rw [abs_le]
    constructor
    · linarith
    · exact (sub_le_self _ (mul_nonneg (div_nonneg ha pi_pos.le) hh)).trans hm
  | succ k ih =>
    have acute (v : Space n) (hv : ‖v‖ = 1) (b : ℝ) (h0 : 0 ≤ b) (h1 : b < π/2)
        (hd : ⟪x, v⟫ = cos b) :
        2^(k+1) * |area x v - b / π * (σ n).real (hemi x)| ≤ (σ n).real (hemi x) := by
      have hc : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
      obtain ⟨z, hz, he, hA⟩ := double x v hx hv b hd hc
      have ht := ih z hz (2*b) (by positivity) (by linarith) he
      rw [hA, show (2*b) / π * (σ n).real (hemi x) = 2*(b/π*(σ n).real (hemi x)) by ring,
        ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_assoc, ← pow_succ] at ht
      exact ht
    rcases lt_trichotomy a (π / 2) with h | h | h
    · exact acute y hy a ha h hxy
    · subst a
      rw [cos_pi_div_two] at hxy
      rw [right_angle x y hx hy hxy, sub_self, abs_zero, mul_zero]
      exact measureReal_nonneg
    · have ht := acute (-y) (by rwa [norm_neg]) (π-a) (by linarith) (by linarith)
        (by rw [inner_neg_right, cos_pi_sub, hxy])
      have he : area x (-y) - (π-a) / π * (σ n).real (hemi x) =
          -(area x y - a / π * (σ n).real (hemi x)) := by
        rw [sub_div, div_self pi_ne_zero, sub_mul, one_mul]
        linarith only [supplement x y hy]
      rwa [he, abs_neg] at ht

lemma area_formula (x y : Space n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ π) (hxy : ⟪x, y⟫ = cos a) :
    area x y = a / π * (σ n).real (hemi x) := by
  by_contra h
  have hp := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt
    ((σ n).real (hemi x) / |area x y - a / π * (σ n).real (hemi x)|) (by norm_num : (1 : ℝ) < 2)
  exact (not_lt_of_ge (error_bound x hx k y hy a ha hb hxy)) ((div_lt_iff₀ hp).mp hk)

end
end SphericalLune

open SphericalLune

theorem OMA.solution : OMA.R_mo_267347_R1.H1 := by
  intro n x y a ha hb hxy
  have hx : ‖(x : Space n)‖ = 1 := by simp
  have hy : ‖(y : Space n)‖ = 1 := by simp
  have hc : cap x (π / 2) = hemi (x : Space n) := by rw [cap, cos_pi_div_two]; rfl
  rw [hc]
  change σ n (wedge (x : Space n) (y : Space n)) = ENNReal.ofReal (a/π) * σ n (hemi (x : Space n))
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  exact area_formula _ _ hx hy a ha.le hb.le hxy
