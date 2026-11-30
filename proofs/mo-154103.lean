import OMAStatements.S_mo_154103

namespace OMAAux154103

open Set Function Real OMA.S_mo_154103
open scoped Interval

abbrev Speed := Set.Icc (1 : ℝ) 2
abbrev X := Speed × Circle

noncomputable def rotation : Flow ℝ X where
  toFun t x := (x.1, Circle.exp ((x.1 : ℝ) * t) * x.2)
  cont' := by
    change Continuous (fun tx : ℝ × X =>
      (tx.2.1, Circle.exp ((tx.2.1 : ℝ) * tx.1) * tx.2.2))
    exact continuous_fst.comp continuous_snd |>.prodMk
      ((Circle.exp.continuous.comp ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd)).mul continuous_fst)).mul
        (continuous_snd.comp continuous_snd))
  map_add' t u x := by
    change (x.1, Circle.exp ((x.1 : ℝ) * (t + u)) * x.2) =
      (x.1, Circle.exp ((x.1 : ℝ) * t) * (Circle.exp ((x.1 : ℝ) * u) * x.2))
    simp only [mul_add, Circle.exp_add, mul_assoc]
  map_zero' x := by
    change (x.1, Circle.exp ((x.1 : ℝ) * 0) * x.2) = x
    simp

theorem rotationAngle (t : ℝ) (x : X) :
    (rotation t x).2 = Circle.exp ((x.1 : ℝ) * t + Complex.arg (x.2 : ℂ)) := by
  simp [rotation, Circle.exp_add]

theorem phaseDist (a b : ℝ) :
    dist (Circle.exp a) (Circle.exp b) = dist (Circle.exp (a - b)) 1 := by
  rw [Circle.exp_sub]
  let z : ℂ := Circle.exp a
  let w : ℂ := Circle.exp b
  change dist z w = dist (z / w) 1
  have hw : ‖w‖ = 1 := Circle.norm_coe _
  have hw0 : w ≠ 0 := Circle.coe_ne_zero _
  rw [dist_eq_norm, dist_eq_norm, ← div_self hw0, ← sub_div, norm_div, hw, div_one]

theorem phasePi : dist (Circle.exp π) 1 = 2 := by
  change dist ((Circle.exp π : Circle) : ℂ) (1 : ℂ) = 2
  rw [Circle.coe_exp, Complex.exp_pi_mul_I, dist_eq_norm]
  norm_num

theorem phaseNegPi : dist (Circle.exp (-π)) 1 = 2 := by
  change dist ((Circle.exp (-π) : Circle) : ℂ) (1 : ℂ) = 2
  rw [Circle.coe_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
    dist_eq_norm]
  norm_num

theorem boundedPhase (g : ℝ → ℝ) (hg : Continuous g) (hg0 : g 0 = 0)
    (hc : ∀ t : ℝ, dist (Circle.exp (g t)) 1 ≤ 1 / 2) (t : ℝ) : |g t| < π := by
  by_contra! h
  have hr : π ∈ [[|g 0|, |g t|]] := by
    rw [hg0, abs_zero, uIcc_of_le (abs_nonneg (g t))]
    exact ⟨pi_pos.le, h⟩
  obtain ⟨u, -, hu⟩ := intermediate_value_uIcc (hg.abs.continuousOn
    (s := [[0, t]])) hr
  change |g u| = π at hu
  have hd := hc u
  rw [← abs_of_pos pi_pos] at hu
  rcases abs_eq_abs.mp hu with hp | hn
  · rw [hp, phasePi] at hd
    norm_num at hd
  · rw [hn, phaseNegPi] at hd
    norm_num at hd

theorem surjTime (x : X) (s : ℝ → ℝ) (hs : Continuous s) (hs0 : s 0 = 0)
    (hclose : ∀ t, dist (rotation t x) (rotation (s t) x) ≤ 1 / 2) :
    Surjective s := by
  let v : ℝ := x.1
  have hv : 1 ≤ v := x.1.2.1
  have hphase (t : ℝ) : dist (Circle.exp (v * (t - s t))) 1 ≤ 1 / 2 := by
    have hd := (max_le_iff.mp (hclose t)).2
    rw [rotationAngle, rotationAngle, phaseDist] at hd
    have he : (x.1 : ℝ) * t + Complex.arg (x.2 : ℂ) -
        ((x.1 : ℝ) * s t + Complex.arg (x.2 : ℂ)) = v * (t - s t) := by
      dsimp [v]
      ring
    rw [he] at hd
    exact hd
  have hb (t : ℝ) : |t - s t| < π := by
    have h := boundedPhase (fun t => v * (t - s t)) (continuous_const.mul (continuous_id.sub hs))
      (by simp [hs0]) hphase t
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ v)] at h
    have hn := abs_nonneg (t - s t)
    nlinarith
  intro r
  let a := r - (π + 1)
  let b := r + (π + 1)
  have ha := (abs_lt.mp (hb a)).1
  have hb' := (abs_lt.mp (hb b)).2
  have hab : a ≤ b := by dsimp [a, b]; linarith [pi_pos]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hab hs.continuousOn
    (show r ∈ Icc (s a) (s b) from ⟨by dsimp [a] at ha; linarith, by dsimp [b] at hb'; linarith⟩)
  exact ⟨t, ht⟩

theorem printedKH : KatokHasselblattAsQuoted rotation := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro x y s hs hs0 hself hcross
  have hsame : (x.1 : ℝ) = (y.1 : ℝ) := by
    by_contra hne
    let r := (π - Complex.arg (x.2 : ℂ) + Complex.arg (y.2 : ℂ)) /
      ((x.1 : ℝ) - (y.1 : ℝ))
    have hd : dist (rotation r x).2 (rotation r y).2 ≤ 1 := by
      obtain ⟨t, ht⟩ := surjTime x s hs hs0 hself r
      have hx := (max_le_iff.mp (hself t)).2
      have hy := (max_le_iff.mp (hcross t)).2
      rw [ht] at hx hy
      linarith [dist_triangle_left (rotation r x).2 (rotation r y).2 (rotation t x).2]
    rw [rotationAngle, rotationAngle, phaseDist] at hd
    have he : (x.1 : ℝ) * r + Complex.arg (x.2 : ℂ) -
        ((y.1 : ℝ) * r + Complex.arg (y.2 : ℂ)) = π := by
      have hr : r * ((x.1 : ℝ) - (y.1 : ℝ)) =
          π - Complex.arg (x.2 : ℂ) + Complex.arg (y.2 : ℂ) :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
      linarith [mul_sub r (x.1 : ℝ) (y.1 : ℝ), mul_comm r (x.1 : ℝ), mul_comm r (y.1 : ℝ)]
    rw [he, phasePi] at hd
    norm_num at hd
  have hv : 0 < (x.1 : ℝ) := lt_of_lt_of_le (by norm_num) x.1.2.1
  let r := (Complex.arg (y.2 : ℂ) - Complex.arg (x.2 : ℂ)) / (x.1 : ℝ)
  refine ⟨r, Prod.ext (Subtype.ext hsame.symm) ?_⟩
  rw [rotationAngle]
  have he : (x.1 : ℝ) * r + Complex.arg (x.2 : ℂ) = Complex.arg (y.2 : ℂ) := by
    rw [mul_comm, show r * (x.1 : ℝ) =
      Complex.arg (y.2 : ℂ) - Complex.arg (x.2 : ℂ) from div_mul_cancel₀ _ hv.ne']
    ring
  rw [he, Circle.exp_arg]

theorem notBW : ¬ BowenWalters rotation := by
  intro h
  obtain ⟨δ, hδ, h⟩ := h 1 (by norm_num)
  let e : ℝ := min (δ / 2) (1 / 2)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have heδ : e ≤ δ := (min_le_left _ _).trans (by linarith)
  have heb : e ≤ 1 / 2 := min_le_right _ _
  let x : X := (⟨1, by constructor <;> norm_num⟩, 1)
  let y : X := (⟨1 + e, by constructor <;> linarith⟩, 1)
  let s : ℝ → ℝ := fun t => t / (1 + e)
  have hv : 1 + e ≠ 0 := by linarith
  obtain ⟨t, -, ht⟩ := h x y s (continuous_id.div_const _) (zero_div _) (by
    intro t
    change max (dist (1 : ℝ) (1 + e))
      (dist (Circle.exp (1 * t) * 1) (Circle.exp ((1 + e) * s t) * 1)) ≤ δ
    have hs' : (1 + e) * s t = t := by
      dsimp [s]
      rw [mul_comm, div_mul_cancel₀ _ hv]
    rw [one_mul, hs']
    simp only [dist_self, max_le_iff, Real.dist_eq]
    constructor
    · rw [show 1 - (1 + e) = -e by ring, abs_neg, abs_of_pos he]
      exact heδ
    · exact hδ.le)
  have hspeed : 1 + e = 1 :=
    congrArg (fun z : X => (z.1 : ℝ)) ht
  linarith

theorem bwImpliesKH {Y : Type} [MetricSpace Y] (φ : Flow ℝ Y) :
    BowenWalters φ → KatokHasselblattAsQuoted φ := by
  intro hb
  obtain ⟨δ, hδ, hc⟩ := hb 1 (by norm_num)
  refine ⟨δ, hδ, fun x y s hs hs0 _ hy => ?_⟩
  obtain ⟨t, _, ht⟩ := hc x y s hs hs0 hy
  exact ⟨t, ht⟩

end OMAAux154103

open OMA.S_mo_154103 OMAAux154103

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154103.main) := by
  intro h
  exact notBW ((h X rotation).mpr printedKH)
