import OMAStatements.S_mo_350163

open OMA.S_mo_350163

namespace OMA.P_mo_350163

theorem mul_bounds {a b c d : ℝ} (h : a ≤ b ∧ b ≤ c ∨ c ≤ b ∧ b ≤ a) :
    min (d * a) (d * c) ≤ d * b ∧ d * b ≤ max (d * a) (d * c) := by
  by_cases hd : 0 ≤ d
  · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_left h₁ hd),
        (mul_le_mul_of_nonneg_left h₂ hd).trans (le_max_right ..)⟩
    · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonneg_left h₁ hd),
        (mul_le_mul_of_nonneg_left h₂ hd).trans (le_max_left ..)⟩
  · have hd' : d ≤ 0 := le_of_lt (lt_of_not_ge hd)
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_left h₂ hd'),
        (mul_le_mul_of_nonpos_left h₁ hd').trans (le_max_left ..)⟩
    · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonpos_left h₂ hd'),
        (mul_le_mul_of_nonpos_left h₁ hd').trans (le_max_right ..)⟩

theorem term_bounds (a k : Fin 4 → ℝ) (i : Fin 4) {L U x : ℝ}
    (hL : 0 < L) (hx : x ∈ Set.Icc L U) :
    min (term a k i L) (term a k i U) ≤ term a k i x ∧
      term a k i x ≤ max (term a k i L) (term a k i U) := by
  apply mul_bounds
  have hxpos := hL.trans_le hx.1
  by_cases hk : 0 ≤ k i - 1
  · exact Or.inl ⟨Real.rpow_le_rpow hL.le hx.1 hk,
      Real.rpow_le_rpow hxpos.le hx.2 hk⟩
  · have hk' : k i - 1 ≤ 0 := le_of_lt (lt_of_not_ge hk)
    exact Or.inr ⟨Real.rpow_le_rpow_of_nonpos hxpos hx.2 hk',
      Real.rpow_le_rpow_of_nonpos hL hx.1 hk'⟩

theorem clamp_bound {L U r z : ℝ} (hr : r ∈ Set.Icc L U) :
    |max L (min U z) - r| ≤ |z - r| := by
  have hz := abs_le.mp (le_refl |z - r|)
  have hnonneg := abs_nonneg (z - r)
  apply abs_le.mpr
  constructor
  · have hmin : r - |z - r| ≤ min U z :=
      le_min (by linarith [hr.2]) (by linarith [hz.1])
    have h := hmin.trans (le_max_right L (min U z))
    linarith
  · have hmax : max L (min U z) ≤ r + |z - r| :=
      max_le (by linarith [hr.1]) ((min_le_right U z).trans (by linarith [hz.2]))
    linarith

end OMA.P_mo_350163

open OMA.P_mo_350163

theorem OMA.solution : type_of% @OMA.S_mo_350163.main := by
  intro a k e L U q hL hLU hq hq1 hvalL hvalU hlow hupp
  have hd (x : ℝ) (hx : x ∈ Set.Icc L U) :
      HasDerivAt (value a k e) (∑ i, term a k i x) x := by
    have hterms (i : Fin 4) :
        HasDerivAt (fun y : ℝ => a i * y ^ k i) (term a k i x) x := by
      have hp : HasDerivAt (fun y : ℝ => y ^ k i) (k i * x ^ (k i - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl (hL.trans_le hx.1).ne')
      simpa only [term, mul_assoc] using hp.const_mul (a i)
    change HasDerivAt (fun y : ℝ => (∑ i, a i * y ^ k i) + e) (∑ i, term a k i x) x
    exact
      (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterms i)).add_const e
  have hc : ContinuousOn (value a k e) (Set.Icc L U) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hroot⟩ := intermediate_value_Icc hLU hc
    (show (0 : ℝ) ∈ Set.Icc (value a k e L) (value a k e U) from ⟨hvalL, hvalU⟩)
  let g (x : ℝ) := x - value a k e x
  have hg (x : ℝ) (hx : x ∈ Set.Icc L U) :
      HasDerivWithinAt g (1 - ∑ i, term a k i x) (Set.Icc L U) x :=
    (HasDerivAt.sub (hasDerivAt_id' x) (hd x hx)).hasDerivWithinAt
  have hb (x : ℝ) (hx : x ∈ Set.Icc L U) : ‖1 - ∑ i, term a k i x‖ ≤ q := by
    have hl := hlow.trans (Finset.sum_le_sum fun i _ => (term_bounds a k i hL hx).1)
    have hu := (Finset.sum_le_sum fun i _ => (term_bounds a k i hL hx).2).trans hupp
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hgr : g r = r := by simp [g, hroot]
  have hdist (x : ℝ) (hx : x ∈ Set.Icc L U) : |g x - r| ≤ q * |x - r| := by
    have h := (convex_Icc L U).norm_image_sub_le_of_norm_hasDerivWithin_le hg hb hr hx
    simpa only [Real.norm_eq_abs, hgr] using h
  have hstep (x : ℝ) : step a k e L U x ∈ Set.Icc L U :=
    ⟨le_max_left .., max_le hLU (min_le_left ..)⟩
  have hstepdist (x : ℝ) (hx : x ∈ Set.Icc L U) :
      |step a k e L U x - r| ≤ q * |x - r| :=
    (clamp_bound (z := g x) hr).trans (hdist x hx)
  refine ⟨r, hr, hroot, ?_, ?_⟩
  · intro y hy hyroot
    by_contra hne
    have hpos : 0 < |y - r| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have h := hdist y hy
    simp only [g, hyroot, sub_zero] at h
    exact (not_lt_of_ge h) (by simpa using mul_lt_mul_of_pos_right hq1 hpos)
  · intro x hx n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hstep _, (hstepdist _ ih.1).trans ?_⟩
      calc
        q * |(step a k e L U)^[n] x - r| ≤ q * (q ^ n * |x - r|) :=
          mul_le_mul_of_nonneg_left ih.2 hq
        _ = q ^ (n + 1) * |x - r| := by rw [pow_succ]; ring
