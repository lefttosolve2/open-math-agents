import OMAStatements.S_mo_306030
import Mathlib

namespace W237b

open Filter Topology

noncomputable def T (a0 a1 a2 a3 a4 t : ℝ) : ℝ :=
  a0 + a1 * Real.cos t + a2 * Real.sin t + a3 * Real.cos t ^ 2 + a4 * (Real.cos t * Real.sin t)

lemma hasDerivAt_T (a0 a1 a2 a3 a4 t : ℝ) :
    HasDerivAt (T a0 a1 a2 a3 a4)
      (a1 * (-Real.sin t) + a2 * Real.cos t + a3 * (2 * Real.cos t * (-Real.sin t))
        + a4 * (-Real.sin t * Real.sin t + Real.cos t * Real.cos t)) t := by
  have h1 := Real.hasDerivAt_cos t
  have h2 := Real.hasDerivAt_sin t
  have := ((((hasDerivAt_const t a0).add (h1.const_mul a1)).add (h2.const_mul a2)).add
    ((h1.pow 2).const_mul a3)).add ((h1.mul h2).const_mul a4)
  unfold T
  refine this.congr_deriv ?_
  norm_num

noncomputable def Qf (x y c s : ℝ) : ℝ := ((-34:ℝ)/5)*x^2*c^3 + ((-6:ℝ)/5)*x^2*c^2*s + ((43:ℝ)/10)*x^2*c^2 + (20:ℝ)*x^2*c*s + ((397:ℝ)/10)*x^2*c + ((11:ℝ)/10)*x^2*s^2 + ((33:ℝ)/5)*x^2*s + ((194:ℝ)/5)*x^2 + ((-3:ℝ)/5)*x*y*c^3 + ((-31:ℝ)/5)*x*y*c^2*s + ((-1159:ℝ)/50)*x*y*c^2 + ((-6083:ℝ)/500)*x*y*c*s + ((-2791:ℝ)/100)*x*y*c + ((17:ℝ)/5)*x*y*s^2 + ((-6689:ℝ)/250)*x*y*s + ((-1313:ℝ)/250)*x*y + ((37:ℝ)/5)*y^2*c^3 + ((37:ℝ)/5)*y^2*c^2*s + ((3147:ℝ)/500)*y^2*c^2 + ((1627:ℝ)/250)*y^2*c*s + ((-1147:ℝ)/500)*y^2*c + ((27:ℝ)/5)*y^2*s^2 + ((57:ℝ)/500)*y^2*s + ((-21:ℝ)/125)*y^2

lemma Qf_nonneg (x y c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : 0 ≤ Qf x y c s := by
  have e : Qf x y c s = (((239557:ℝ)/12000) * (((-12452:ℝ)/239557)*x*c^2 + ((61860:ℝ)/239557)*x*c*s + ((176720:ℝ)/239557)*x*c + ((39600:ℝ)/239557)*x*s + (1:ℝ)*x + ((-74250:ℝ)/239557)*y*c^2 + ((-21870:ℝ)/239557)*y*c*s + ((-69026:ℝ)/239557)*y*c + ((-80274:ℝ)/239557)*y*s + ((-5205:ℝ)/239557)*y)^2 + ((13169471249:ℝ)/1437342000) * (((325207100:ℝ)/1197224659)*x*c^2 + ((5152414425:ℝ)/13169471249)*x*c*s + (1:ℝ)*x*c + ((3464865990:ℝ)/13169471249)*x*s + ((-2694075581:ℝ)/13169471249)*y*c^2 + ((-17703168981:ℝ)/26338942498)*y*c*s + ((-4102397485:ℝ)/13169471249)*y*c + ((1324238523:ℝ)/13169471249)*y*s + ((193765973:ℝ)/13169471249)*y)^2 + ((2964266216085907:ℝ)/158033654988000) * (((-1338666969296250:ℝ)/2964266216085907)*x*c^2 + ((525945716127020:ℝ)/2964266216085907)*x*c*s + (1:ℝ)*x*s + ((1230325612016859:ℝ)/2964266216085907)*y*c^2 + ((-730720126187786:ℝ)/2964266216085907)*y*c*s + ((450441143458818:ℝ)/2964266216085907)*y*c + ((58656298045737:ℝ)/2964266216085907)*y*s + ((-1051282036963458:ℝ)/2964266216085907)*y)^2 + ((22434264187268108327:ℝ)/35571194593030884000) * ((1:ℝ)*x*c^2 + ((28356946989441336720:ℝ)/22434264187268108327)*x*c*s + ((6636799641241874243:ℝ)/22434264187268108327)*y*c^2 + ((2701488651464972184:ℝ)/22434264187268108327)*y*c*s + ((-4103041472975039074:ℝ)/22434264187268108327)*y*c + ((-146087939918535093:ℝ)/22434264187268108327)*y*s + ((-1559372026979551322:ℝ)/22434264187268108327)*y)^2 + ((229991272976000070278041:ℝ)/269211170247217299924000) * ((1:ℝ)*x*c*s + ((34443005095372558375386:ℝ)/229991272976000070278041)*y*c^2 + ((23593821140976864791488:ℝ)/229991272976000070278041)*y*c*s + ((-13636301028799894543041:ℝ)/229991272976000070278041)*y*c + ((-44700624786410332373426:ℝ)/229991272976000070278041)*y*s + ((-27061800635647196525232:ℝ)/229991272976000070278041)*y)^2 + ((30827491386401101385846827:ℝ)/137994763785600042166824600) * (((-9540058068990263792969984:ℝ)/30827491386401101385846827)*y*c^2 + ((-65537817005767973514298251:ℝ)/616549827728022027716936540)*y*c*s + ((-30431764174760134043495654:ℝ)/154137456932005506929234135)*y*c + ((1367330991217078690957980:ℝ)/30827491386401101385846827)*y*s + (1:ℝ)*y)^2 + ((346591020678280790037603214871:ℝ)/1849649483184066083150809620000) * (((-19789871886948341462825094280:ℝ)/346591020678280790037603214871)*y*c^2 + ((11143062622369824058209901821:ℝ)/346591020678280790037603214871)*y*c*s + (1:ℝ)*y*c + ((-1957938935435139192234153810:ℝ)/346591020678280790037603214871)*y*s)^2 + ((1034555661358240226835891826788721:ℝ)/4159092248139369480451238578452000) * (((-176278844453719220448567051444330:ℝ)/1034555661358240226835891826788721)*y*c^2 + ((-292623161095043195711258255960455:ℝ)/1034555661358240226835891826788721)*y*c*s + (1:ℝ)*y*s)^2 + ((2282195439533583211064344719782921729:ℝ)/12414667936298882722030701921464652000) * ((1:ℝ)*y*c^2 + ((494896152856475179789735359236939175:ℝ)/2282195439533583211064344719782921729)*y*c*s)^2 + ((35618105160493371147615474270385575588487:ℝ)/109545381097611994131088546549580242992000) * ((1:ℝ)*y*c*s)^2) + (c ^ 2 + s ^ 2 - 1) * (((-62233:ℝ)/12000)*x^2*c^2 + ((-1537:ℝ)/150)*x^2*c + ((-226043:ℝ)/12000)*x^2 + ((14067:ℝ)/2000)*x*y*c^2 + ((24053:ℝ)/1500)*x*y*c + ((8769:ℝ)/2000)*x*y + ((-69839:ℝ)/12000)*y^2*c^2 + ((189:ℝ)/500)*y^2*c + ((33323:ℝ)/12000)*y^2) := by
    unfold Qf; ring
  have h0 : c ^ 2 + s ^ 2 - 1 = 0 := by linarith
  rw [e, h0, zero_mul, add_zero]
  positivity

lemma tri_bound (a0 a1 a2 a3 a4 M t : ℝ)
    (hM : |a0| + |a1| + |a2| + |a3| + |a4| ≤ M) : |T a0 a1 a2 a3 a4 t| ≤ M := by
  have hc := Real.abs_cos_le_one t
  have hs := Real.abs_sin_le_one t
  have hcs : |Real.cos t * Real.sin t| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (Real.cos t), abs_nonneg (Real.sin t)]
  have hc2 : |Real.cos t ^ 2| ≤ 1 := by
    rw [abs_pow]; nlinarith [abs_nonneg (Real.cos t)]
  unfold T
  calc |a0 + a1 * Real.cos t + a2 * Real.sin t + a3 * Real.cos t ^ 2 + a4 * (Real.cos t * Real.sin t)|
      ≤ |a0| + |a1 * Real.cos t| + |a2 * Real.sin t| + |a3 * Real.cos t ^ 2|
          + |a4 * (Real.cos t * Real.sin t)| := by
        have := abs_add_le (a0 + a1 * Real.cos t + a2 * Real.sin t + a3 * Real.cos t ^ 2)
          (a4 * (Real.cos t * Real.sin t))
        have := abs_add_le (a0 + a1 * Real.cos t + a2 * Real.sin t) (a3 * Real.cos t ^ 2)
        have := abs_add_le (a0 + a1 * Real.cos t) (a2 * Real.sin t)
        have := abs_add_le a0 (a1 * Real.cos t)
        linarith
    _ ≤ |a0| + |a1| + |a2| + |a3| + |a4| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul]
        have := mul_le_mul_of_nonneg_left hc (abs_nonneg a1)
        have := mul_le_mul_of_nonneg_left hs (abs_nonneg a2)
        have := mul_le_mul_of_nonneg_left hc2 (abs_nonneg a3)
        have := mul_le_mul_of_nonneg_left hcs (abs_nonneg a4)
        linarith
    _ ≤ M := hM

noncomputable def W (x y : ℝ) (t : ℝ) : ℝ :=
  x ^ 2 * T ((-97:ℝ)/5) ((2:ℝ)/5) ((-7:ℝ)/2) ((12:ℝ)/5) ((-11:ℝ)/10) t + 2 * (x * y) * T ((13:ℝ)/5) ((11:ℝ)/2) ((39:ℝ)/5) (-1:ℝ) ((-17:ℝ)/10) t + y ^ 2 * T ((42:ℝ)/5) ((-3:ℝ)/10) ((93:ℝ)/10) ((-47:ℝ)/10) ((-27:ℝ)/5) t

lemma W_le (x y t : ℝ) : W x y t ≤ 60 * (x ^ 2 + y ^ 2) := by
  have h1 := abs_le.mp (tri_bound ((-97:ℝ)/5) ((2:ℝ)/5) ((-7:ℝ)/2) ((12:ℝ)/5) ((-11:ℝ)/10) 30 t (by norm_num [abs_of_pos, abs_of_neg]))
  have h2 := abs_le.mp (tri_bound ((13:ℝ)/5) ((11:ℝ)/2) ((39:ℝ)/5) (-1:ℝ) ((-17:ℝ)/10) 30 t (by norm_num [abs_of_pos, abs_of_neg]))
  have h3 := abs_le.mp (tri_bound ((42:ℝ)/5) ((-3:ℝ)/10) ((93:ℝ)/10) ((-47:ℝ)/10) ((-27:ℝ)/5) 30 t (by norm_num [abs_of_pos, abs_of_neg]))
  unfold W
  nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0:ℝ) ≤ 30 - T ((-97:ℝ)/5) ((2:ℝ)/5) ((-7:ℝ)/2) ((12:ℝ)/5) ((-11:ℝ)/10) t),
    mul_nonneg (sq_nonneg y) (by linarith : (0:ℝ) ≤ 30 - T ((42:ℝ)/5) ((-3:ℝ)/10) ((93:ℝ)/10) ((-47:ℝ)/10) ((-27:ℝ)/5) t),
    mul_nonneg (sq_nonneg (x - y)) (by linarith : (0:ℝ) ≤ 30 + T ((13:ℝ)/5) ((11:ℝ)/2) ((39:ℝ)/5) (-1:ℝ) ((-17:ℝ)/10) t),
    mul_nonneg (sq_nonneg (x + y)) (by linarith : (0:ℝ) ≤ 30 - T ((13:ℝ)/5) ((11:ℝ)/2) ((39:ℝ)/5) (-1:ℝ) ((-17:ℝ)/10) t)]

lemma W_zero (r : ℝ) : W r r 0 = r ^ 2 := by
  unfold W T; simp; ring

theorem disproof_aux : ¬ (∀ (γ ω : ℝ), 0 < γ → 0 < ω →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a b : ℝ), |a| < δ → |b| < δ →
      ∃ x₁ x₂ : ℝ → ℝ, x₁ 0 = a ∧ x₂ 0 = b ∧ OMA.S_mo_306030.solves γ ω x₁ x₂ ∧
        Tendsto x₁ atTop (𝓝 0) ∧ Tendsto x₂ atTop (𝓝 0)) := by
  intro h
  obtain ⟨δ, hδ, H⟩ := h (1 / 100) 1 (by norm_num) (by norm_num)
  have hr : |δ / 2| < δ := by rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨x1, x2, h10, h20, hs, t1, t2⟩ := H (δ / 2) (δ / 2) hr hr
  unfold OMA.S_mo_306030.solves at hs
  simp only [one_mul] at hs
  let V : ℝ → ℝ := fun t => W (x1 t) (x2 t) t
  let D : ℝ → ℝ := fun t => Qf (x1 t) (x2 t) (Real.cos t) (Real.sin t)
  have hV : ∀ t, 0 ≤ t → HasDerivAt V (D t) t := by
    intro t ht
    obtain ⟨hx, hy⟩ := hs t ht
    have := (((hx.pow 2).mul (hasDerivAt_T ((-97:ℝ)/5) ((2:ℝ)/5) ((-7:ℝ)/2) ((12:ℝ)/5) ((-11:ℝ)/10) t)).add
      (((hx.mul hy).const_mul 2).mul (hasDerivAt_T ((13:ℝ)/5) ((11:ℝ)/2) ((39:ℝ)/5) (-1:ℝ) ((-17:ℝ)/10) t))).add
      ((hy.pow 2).mul (hasDerivAt_T ((42:ℝ)/5) ((-3:ℝ)/10) ((93:ℝ)/10) ((-47:ℝ)/10) ((-27:ℝ)/5) t))
    refine this.congr_deriv ?_
    simp only [D, Qf, T]
    norm_num
    ring
  have hcont : ContinuousOn V (Set.Ici 0) := fun t ht =>
    (hV t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn V (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Ici 0) hcont
    · intro t ht
      rw [interior_Ici] at ht
      exact (hV t (le_of_lt ht)).hasDerivWithinAt
    · intro t _
      exact Qf_nonneg _ _ _ _ (by rw [Real.cos_sq_add_sin_sq])
  have hV0 : V 0 = (δ / 2) ^ 2 := by
    simp only [V]; rw [h10, h20, W_zero]
  have hpos : 0 < (δ / 2) ^ 2 := by positivity
  have hsum : Tendsto (fun t => 60 * (x1 t ^ 2 + x2 t ^ 2)) atTop (𝓝 0) := by
    have := ((t1.pow 2).add (t2.pow 2)).const_mul 60
    simpa using this
  obtain ⟨t, ht1, ht2⟩ := ((hsum.eventually (gt_mem_nhds hpos)).and (eventually_ge_atTop 0)).exists
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht2) ht2
  have hle := W_le (x1 t) (x2 t) t
  simp only [V] at this hV0
  linarith

end W237b

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306030.main) := W237b.disproof_aux
