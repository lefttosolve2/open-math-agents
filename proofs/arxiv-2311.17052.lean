import OMAStatements.S_arxiv_2311_17052

open Set OMA.S_arxiv_2311_17052

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17052.main := by
  intro lam hl
  let q := Real.sqrt lam
  let s := 1+q
  let y := 1/s
  have hq : 0 < q := Real.sqrt_pos.mpr hl
  have hq2 : q^2 = lam := Real.sq_sqrt hl.le
  have hs : 1 < s := by dsimp [s]; linarith
  have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨one_div_pos.mpr (by linarith), one_div_lt_one_div_of_lt zero_lt_one hs |>.trans_eq (by norm_num)⟩
  have hyS : s*y = 1 := by dsimp [y]; field_simp
  let F (x : ℝ) := lam / (1-x) + 1/x
  have hv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : v lam x = F x := by
    have hL : L (-x) = 1 / (1-x) := by
      unfold L
      simp_rw [← Real.exp_add, show ∀ z : ℝ, -(-x)*z + -z = (x-1)*z by intro z; ring]
      rw [integral_exp_mul_Ioi (by linarith [hx.2])]
      have hx' : x-1 ≠ 0 := by linarith [hx.2]
      simp
      field_simp [hx', (sub_pos.mpr hx.2).ne']
      ring
    unfold v F
    rw [hL]
    field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
    ring
  have hform (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      F x - s^2 = (1-s*x)^2 / (x*(1-x)) := by
    unfold F
    field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
    rw [← hq2]
    dsimp [s]
    ring
  have hm (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : s^2 ≤ F x := by
    apply sub_nonneg.mp
    rw [hform x hx]
    exact div_nonneg (sq_nonneg _) (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le))
  have heq (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : F x = s^2 ↔ x = y := by
    rw [← sub_eq_zero, hform x hx, div_eq_zero_iff, or_iff_left (mul_ne_zero hx.1.ne' (sub_pos.mpr hx.2).ne'),
      pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)]
    constructor
    · intro h
      apply (eq_div_iff (show s ≠ 0 by linarith)).mpr
      linarith
    · rintro rfl
      linarith
  refine ⟨hv, ?_, ?_, ?_⟩
  · exact ⟨⟨y,hy,(hv y hy).trans ((heq y hy).mpr rfl)⟩,
      fun u ⟨x,hx,hu⟩ => hu ▸ (hv x hx) ▸ hm x hx⟩
  · intro x hx
    rw [hv x hx]
    exact heq x hx
  · intro w hw
    change s^2 ≤ w at hw
    let u := 1+w-lam
    let D := u^2-4*w
    let d := Real.sqrt D
    let z := (u-d)/(2*w)
    change z ∈ Ioc 0 y ∧ _
    have hw0 : 0 < w := (sq_pos_of_pos (by linarith : 0 < s)).trans_le hw
    have hu : 0 < u := by
      dsimp [u,s] at *
      nlinarith
    have hD : 0 ≤ D := by
      have h₂ : (1-q)^2 ≤ w := by dsimp [s] at hw; nlinarith
      have e : D = (w-s^2)*(w-(1-q)^2) := by
        dsimp [D,u,s]
        rw [← hq2]
        ring
      rw [e]
      exact mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr h₂)
    have hd : d^2 = D := Real.sq_sqrt hD
    have hd0 : 0 ≤ d := Real.sqrt_nonneg _
    have hdu : d < u := (Real.sqrt_lt hD hu.le).mpr (by dsimp [D]; linarith)
    have hz : 0 < z := div_pos (sub_pos.mpr hdu) (by positivity)
    have quad (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
        F x - w = (w*x^2-u*x+1) / (x*(1-x)) := by
      unfold F u
      field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
      ring
    have hQy : w*y^2-u*y+1 ≤ 0 := by
      have e := quad y hy
      rw [(heq y hy).mpr rfl] at e
      have hh : (w*y^2-u*y+1)/(y*(1-y)) ≤ 0 := e ▸ sub_nonpos.mpr hw
      simpa using (div_le_iff₀ (mul_pos hy.1 (sub_pos.mpr hy.2))).mp hh
    have hz_y : z ≤ y := by
      apply (div_le_iff₀ (by positivity : 0 < 2*w)).mpr
      have hsq : (u-2*w*y)^2 ≤ d^2 := by
        dsimp [D] at hd
        nlinarith only [hd, mul_nonpos_of_nonneg_of_nonpos hw0.le hQy]
      have hle : u-2*w*y ≤ d := le_of_pow_le_pow_left₀ two_ne_zero hd0 hsq
      linarith
    have hzI : z ∈ Ioo (0 : ℝ) 1 := ⟨hz,hz_y.trans_lt hy.2⟩
    have hFz : F z = w := by
      apply sub_eq_zero.mp
      rw [quad z hzI]
      suffices hh : w*z^2-u*z+1 = 0 by rw [hh, zero_div]
      dsimp [z]
      field_simp [hw0.ne']
      dsimp [D] at hd
      linear_combination hd
    have anti : StrictAntiOn F (Ioc 0 y) := by
      intro a ha b hb hab
      have ha' : a < 1 := ha.2.trans_lt hy.2
      have hb' : b < 1 := hb.2.trans_lt hy.2
      have hₐ : q*a < 1-a := by
        have e := mul_lt_mul_of_pos_left (hab.trans_le hb.2) (show 0 < s by linarith)
        rw [hyS] at e
        dsimp [s] at e
        linarith
      have hᵦ : q*b ≤ 1-b := by
        have e := mul_le_mul_of_nonneg_left hb.2 (show 0 ≤ s by linarith)
        rw [hyS] at e
        dsimp [s] at e
        linarith
      have hmul : lam*a*b < (1-a)*(1-b) := by
        rw [← hq2]
        have t := mul_lt_mul hₐ hᵦ (mul_pos hq hb.1) (by linarith : 0 ≤ 1-a)
        nlinarith only [t]
      unfold F
      have hdiff : lam/(1-a)+1/a - (lam/(1-b)+1/b) =
          (b-a)*((1-a)*(1-b)-lam*a*b)/(a*b*(1-a)*(1-b)) := by
        field_simp [ha.1.ne', hb.1.ne', (sub_pos.mpr ha').ne', (sub_pos.mpr hb').ne']
        ring
      apply sub_pos.mp
      rw [hdiff]
      exact div_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hmul)) (mul_pos (mul_pos (mul_pos ha.1 hb.1) (sub_pos.mpr ha')) (sub_pos.mpr hb'))
    refine ⟨⟨hz,hz_y⟩, ?_⟩
    intro x hx
    change v lam x = w ↔ x = z
    rw [hv x ⟨hx.1,hx.2.trans_lt hy.2⟩, ← hFz]
    exact ⟨anti.injOn hx ⟨hz,hz_y⟩, fun h => congrArg F h⟩
