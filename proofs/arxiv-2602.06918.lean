import OMAStatements.S_arxiv_2602_06918

/-!
# Convex lineability in copula and quasi-copula sets

Source https://arxiv.org/abs/2602.06918

Section 4 asks about convex spaceability of the individual copula classes
described in Sections 3.1 and 3.4. In the first conjunct the paper indexes
the Hausdorff dimension by r and uses the support of the invariant copula
of T_r to prescribe the dimension. In the second conjunct the sharp
exponents are finite, with larger test exponents including infinity.
-/

namespace OMA.S_arxiv_2602_06918
open Set
open scoped NNReal Topology

private theorem min_first (a b a₁ a₂ b₁ b₂ : ℝ)
    (_hab : a ≤ b) (haa : a₁ ≤ a₂) (hbb : b₁ ≤ b₂)
    (h₁ : b₁ - a₁ ≤ b - a) (h₂ : b₂ - a₂ ≤ b - a)
    (h : b₁ - a₁ ≤ b₂ - a₂) :
    min b b₁ - min a a₁ ≤ min b b₂ - min a a₂ := by
  simp only [min_def]
  split_ifs <;> linarith

private theorem min_second (c d a₁ a₂ b₁ b₂ : ℝ)
    (_hcd : c ≤ d) (h₁ : b₁ - a₁ ≤ b₂ - a₂)
    (h₂ : a₁ ≤ b₁) (_h₃ : a₂ ≤ b₂)
    (ha : a₂ - a₁ ≤ d - c) (hb : b₂ - b₁ ≤ d - c) :
    min c b₁ - min c a₁ ≤ min d b₂ - min d a₂ := by
  simp only [min_def]
  split_ifs <;> linarith

private theorem min_lipschitz {a b c d κ : ℝ} (h₁ : |a-b| ≤ κ) (h₂ : |c-d| ≤ κ) :
    |min a c - min b d| ≤ κ := by
  rw [abs_le] at *
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

private theorem max_lipschitz {a b c d κ : ℝ} (h₁ : |a-b| ≤ κ) (h₂ : |c-d| ≤ κ) :
    |max a c - max b d| ≤ κ := by
  rw [abs_le] at *
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

private theorem convex_step (f : ℝ → ℝ) (hf : ConvexOn ℝ univ f)
    {a b x y : ℝ} (hab : a ≤ b) (hxy : x ≤ y) :
    f (b+x) + f (a+y) ≤ f (a+x) + f (b+y) := by
  let D := b - a + (y - x)
  by_cases hD : D = 0
  · have hba : a = b := by dsimp [D] at hD; linarith
    subst b
    simp
  have hDpos : 0 < D := lt_of_le_of_ne (by dsimp [D]; linarith) (Ne.symm hD)
  let w := (b-a)/D
  let v := (y-x)/D
  have hw : 0 ≤ w := div_nonneg (by linarith) hDpos.le
  have hv : 0 ≤ v := div_nonneg (by linarith) hDpos.le
  have hsum : w + v = 1 := by
    dsimp [w,v]
    rw [← add_div, div_self hD]
  have hfirst : v * (a+x) + w * (b+y) = b+x := by
    dsimp [v,w,D] at *
    field_simp
    ring
  have hsecond : w * (a+x) + v * (b+y) = a+y := by
    dsimp [v,w,D] at *
    field_simp
    ring
  have hA := hf.2 (mem_univ (a+x)) (mem_univ (b+y)) hv hw (by linarith)
  have hB := hf.2 (mem_univ (a+x)) (mem_univ (b+y)) hw hv hsum
  simp only [smul_eq_mul] at hA hB
  rw [hfirst] at hA
  rw [hsecond] at hB
  calc
    f (b+x) + f (a+y) ≤ (v*f (a+x) + w*f (b+y)) + (w*f (a+x) + v*f (b+y)) :=
      add_le_add hA hB
    _ = f (a+x) + f (b+y) := by linear_combination (f (a+x) + f (b+y)) * hsum

noncomputable def profile (a b t : ℝ) : ℝ :=
  max 0 (max (1 + a*(t-2)) (3/4 + b*(t-2)))

private theorem profile_mono {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Monotone (profile a b) := by
  intro x y hxy
  apply max_le_max le_rfl
  exact max_le_max (by nlinarith) (by nlinarith)

private theorem profile_diff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a)
    (x y : ℝ) : |profile a b x - profile a b y| ≤ a * |x-y| := by
  apply max_lipschitz (by simp; positivity)
  apply max_lipschitz
  · rw [show (1+a*(x-2))-(1+a*(y-2)) = a*(x-y) by ring, abs_mul, abs_of_nonneg ha]
  · rw [show (3/4+b*(x-2))-(3/4+b*(y-2)) = b*(x-y) by ring, abs_mul, abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_right hba (abs_nonneg _)

private theorem profile_convex (a b : ℝ) : ConvexOn ℝ univ (profile a b) := by
  apply (convexOn_const (0 : ℝ) convex_univ).sup
  apply ConvexOn.sup <;> refine ⟨convex_univ, ?_⟩ <;>
    intro x _ y _ r s _ _ hrs <;> simp only [smul_eq_mul] <;>
    first | exact le_of_eq (by linear_combination (2*a-1) * hrs) |
      exact le_of_eq (by linear_combination (2*b-3/4) * hrs)

noncomputable def curve (a b : ℝ) : CDF where
  toFun x := min (x.2 : ℝ) (min (x.1 : ℝ) (profile a b ((x.1 : ℝ) + x.2)))
  continuous_toFun := by unfold profile; fun_prop

private theorem curve_copula {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1)
    (hb : 0 ≤ b) (hba : b ≤ a) : Copula (curve a b) := by
  have hn (t : ℝ) : 0 ≤ profile a b t := le_max_left _ _
  have hh {x y : ℝ} (hxy : x ≤ y) :
      profile a b y - profile a b x ≤ y - x := by
    have h := le_abs_self (profile a b y - profile a b x)
    refine h.trans ((profile_diff ha0 hb hba y x).trans ?_)
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hxy) ha
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hx := x.property.1
    constructor <;> simp [curve, left, min_eq_right hx, min_eq_left (hn _),
      le_min hx (hn _)]
  · intro x
    have hx := x.property.2
    have hval : (x : ℝ) ≤ profile a b (1 + x) := by
      refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
      nlinarith
    have hval' : (x : ℝ) ≤ profile a b (x + 1) := by simpa [add_comm] using hval
    constructor
    · change min (x : ℝ) (min 1 (profile a b (1 + x))) = x
      exact min_eq_left (le_min hx hval)
    · change min (1 : ℝ) (min (x : ℝ) (profile a b (x + 1))) = x
      rw [min_eq_left hval', min_eq_right hx]
  · intro x₁ x₂ y₁ y₂ hx hy
    let H (x y : ℝ) := min x (profile a b (x+y))
    change min (y₁ : ℝ) (H x₂ y₁) + min (y₂ : ℝ) (H x₁ y₂) ≤
      min (y₁ : ℝ) (H x₁ y₁) + min (y₂ : ℝ) (H x₂ y₂)
    have hx' : (x₁ : ℝ) ≤ x₂ := hx
    have hy' : (y₁ : ℝ) ≤ y₂ := hy
    have hm {x y : ℝ} (h : x ≤ y) (z : ℝ) : H x z ≤ H y z :=
      min_le_min h (profile_mono ha0 hb (add_le_add_left h _))
    have hd (x : ℝ) : H x y₂ - H x y₁ ≤ y₂ - y₁ := by
      dsimp [H]
      have h := hh (add_le_add_right hy' x)
      simp only [min_def]
      split_ifs <;> linarith
    have hstep := convex_step _ (profile_convex a b) hx' hy'
    have hdiff : H x₂ y₁ - H x₁ y₁ ≤ H x₂ y₂ - H x₁ y₂ :=
      min_first _ _ _ _ _ _ hx'
        (profile_mono ha0 hb (add_le_add_right hy' _))
        (profile_mono ha0 hb (add_le_add_right hy' _))
        (by have h := hh (add_le_add_left hx' (y₁ : ℝ)); linarith)
        (by have h := hh (add_le_add_left hx' (y₂ : ℝ)); linarith)
        (by linarith)
    have ht := min_second _ _ _ _ _ _ hy' hdiff (hm hx' _) (hm hx' _) (hd _) (hd _)
    linarith


noncomputable def slope (p : ℝ) : ℝ := 2 ^ p⁻¹ / 2

private theorem slope_bounds {p : ℝ} (hp : 1 ≤ p) :
    1/2 < slope p ∧ slope p ≤ 1 := by
  have hpos : 0 < p := by linarith
  have hzero : 0 < p⁻¹ := inv_pos.mpr hpos
  have hone : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have hl := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hzero
  have hu := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hone
  rw [Real.rpow_zero] at hl
  rw [Real.rpow_one] at hu
  unfold slope
  constructor <;> linarith

private theorem coord_bounds {p dx dy : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ dx) (hy : 0 ≤ dy) :
    dx ≤ (dx^p + dy^p)^p⁻¹ ∧ dy ≤ (dx^p + dy^p)^p⁻¹ ∧
    slope p * (dx + dy) ≤ (dx^p + dy^p)^p⁻¹ := by
  have hpos : 0 < p := by linarith
  have hpinv : 0 ≤ p⁻¹ := (inv_pos.mpr hpos).le
  have hx' : 0 ≤ dx^p := Real.rpow_nonneg hx _
  have hy' : 0 ≤ dy^p := Real.rpow_nonneg hy _
  constructor
  · calc
      dx = (dx^p)^p⁻¹ := (Real.rpow_rpow_inv hx hpos.ne').symm
      _ ≤ (dx^p+dy^p)^p⁻¹ := Real.rpow_le_rpow hx' (le_add_of_nonneg_right hy') hpinv
  constructor
  · calc
      dy = (dy^p)^p⁻¹ := (Real.rpow_rpow_inv hy hpos.ne').symm
      _ ≤ (dx^p+dy^p)^p⁻¹ := Real.rpow_le_rpow hy' (le_add_of_nonneg_left hx') hpinv
  have h := (convexOn_rpow hp).2 (show dx ∈ Ici 0 from hx) (show dy ∈ Ici 0 from hy)
    (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have hmid : ((dx+dy)/2)^p ≤ (dx^p+dy^p)/2 := by
    rw [show (dx+dy)/2 = (1/2)*dx+(1/2)*dy by ring]
    linarith
  have hmid' := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) p) hmid hpinv
  rw [Real.rpow_rpow_inv (by positivity) hpos.ne', Real.div_rpow (by positivity) (by norm_num)] at hmid'
  unfold slope
  have htwo : 0 < (2 : ℝ)^p⁻¹ := Real.rpow_pos_of_pos (by norm_num) _
  have hmid'' := (le_div_iff₀ htwo).mp hmid'
  linarith [show 2^p⁻¹/2*(dx+dy)=(dx+dy)/2 * 2^p⁻¹ by ring]

private theorem curve_lip {p b : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b) (hba : b ≤ slope p) :
    Lip p (curve (slope p) b) := by
  intro x y
  have ha : 0 ≤ slope p := by have := (slope_bounds hp).1; linarith
  let dx := |(x.1 : ℝ)-y.1|
  let dy := |(x.2 : ℝ)-y.2|
  obtain ⟨h₁,h₂,h⟩ := coord_bounds hp (abs_nonneg ((x.1 : ℝ)-y.1))
    (abs_nonneg ((x.2 : ℝ)-y.2))
  change |min (x.2 : ℝ) (min (x.1 : ℝ) _) - min (y.2 : ℝ) (min (y.1 : ℝ) _)| ≤ _
  apply min_lipschitz h₂
  apply min_lipschitz h₁
  calc
    |profile (slope p) b ((x.1 : ℝ)+x.2) - profile (slope p) b ((y.1 : ℝ)+y.2)| ≤
      slope p * |((x.1 : ℝ)+x.2)-((y.1 : ℝ)+y.2)| := profile_diff ha hb hba _ _
    _ ≤ slope p * (dx+dy) := by
      apply mul_le_mul_of_nonneg_left _ ha
      have hab := abs_add_le ((x.1 : ℝ)-y.1) ((x.2 : ℝ)-y.2)
      rw [show ((x.1 : ℝ)+x.2)-((y.1 : ℝ)+y.2) = ((x.1 : ℝ)-y.1)+((x.2 : ℝ)-y.2) by ring]
      exact hab
    _ ≤ lp p x y := h

noncomputable def sevenEighths : UnitI := ⟨7/8, by constructor <;> norm_num⟩

def phase (p : ℝ) : Set CDF :=
  {F | Copula F ∧ Lip p F ∧ F (sevenEighths,sevenEighths) = 1-slope p/4}

private theorem curve_anchor {p b : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b) :
    curve (slope p) b (sevenEighths,sevenEighths) = 1-slope p/4 := by
  obtain ⟨ha₁,ha₂⟩ := slope_bounds hp
  change min (7/8 : ℝ) (min (7/8 : ℝ) (profile (slope p) b (7/8+7/8))) = _
  unfold profile
  rw [max_eq_left (by linarith : 3/4+b*(7/8+7/8-2) ≤ 1+slope p*(7/8+7/8-2)),
    max_eq_right (by linarith : 0 ≤ 1+slope p*(7/8+7/8-2)),
    min_eq_right (by linarith : 1+slope p*(7/8+7/8-2) ≤ 7/8),
    min_eq_right (by linarith : 1+slope p*(7/8+7/8-2) ≤ 7/8)]
  ring

private theorem anchor_sharp {p : ℝ} (hp : 1 ≤ p) : phase p ⊆ sharpClass p := by
  intro F hF
  obtain ⟨hc,hl,hF⟩ : Copula F ∧ Lip p F ∧
      F (sevenEighths,sevenEighths) = 1-slope p/4 := hF
  refine ⟨hc,hl,?_,?_⟩
  · intro q hq hpq
    have hpos : 0 < p := by linarith
    have hqpos : 0 < q := hpos.trans hq
    have h := hpq (right,right) (sevenEighths,sevenEighths)
    have hr : F (right,right) = 1 := (hc.2.1 right).1
    rw [hr, hF] at h
    have ha : 0 ≤ slope p / 4 := by have := (slope_bounds hp).1; linarith
    rw [show 1 - (1 - slope p/4) = slope p/4 by ring, abs_of_nonneg ha] at h
    unfold lp at h
    change slope p/4 ≤ (|1-(7/8 : ℝ)|^q + |1-(7/8 : ℝ)|^q)^q⁻¹ at h
    norm_num only [show (1 : ℝ) - 7/8 = 1/8 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 1/8)] at h
    rw [← two_mul, Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _),
      Real.rpow_rpow_inv (by norm_num) hqpos.ne'] at h
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ)<2)
      (one_div_lt_one_div_of_lt hpos hq)
    rw [one_div,one_div] at hlt
    unfold slope at h
    linarith
  · intro hInf
    have h := hInf (right,right) (sevenEighths,sevenEighths)
    have hr : F (right,right) = 1 := (hc.2.1 right).1
    rw [hr,hF] at h
    change |1-(1-slope p/4)| ≤ max |1-(7/8 : ℝ)| |1-(7/8 : ℝ)| at h
    rw [max_self] at h
    norm_num at h
    have ha := (slope_bounds hp).1
    linarith [(abs_le.mp h).2]


private theorem copula_closed : IsClosed {F : CDF | Copula F} := by
  have h1 : IsClosed {F : CDF | ∀ x : UnitI, F (left,x) = 0 ∧ F (x,left) = 0} := by
    simp only [ofPred_forall, ofPred_and]
    exact isClosed_iInter fun x => (isClosed_eq (continuous_eval_const _) continuous_const).inter
      (isClosed_eq (continuous_eval_const _) continuous_const)
  have h2 : IsClosed {F : CDF | ∀ x : UnitI, F (right,x) = x.val ∧ F (x,right) = x.val} := by
    simp only [ofPred_forall, ofPred_and]
    exact isClosed_iInter fun x => (isClosed_eq (continuous_eval_const _) continuous_const).inter
      (isClosed_eq (continuous_eval_const _) continuous_const)
  have h3 : IsClosed {F : CDF | ∀ a b c d : UnitI, a ≤ b → c ≤ d →
    F (b,c) + F (a,d) ≤ F (a,c) + F (b,d)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

private theorem phase_closed (p : ℝ) : IsClosed (phase p) := by
  have h4 : IsClosed {F : CDF | Lip p F} := by
    simp only [Lip, ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  have h5 : IsClosed {F : CDF | F (sevenEighths,sevenEighths) = 1-slope p/4} :=
    isClosed_eq (continuous_eval_const _) continuous_const
  exact copula_closed.inter (h4.inter h5)

private theorem copula_convex : Convex ℝ {F : CDF | Copula F} := by
  intro F hF G hG a b ha hb hab
  obtain ⟨hF0,hF1,hFr⟩ := hF
  obtain ⟨hG0,hG1,hGr⟩ := hG
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨hF0₁,hF0₂⟩ := hF0 x
    obtain ⟨hG0₁,hG0₂⟩ := hG0 x
    constructor <;> simp [hF0₁,hF0₂,hG0₁,hG0₂]
  · intro x
    obtain ⟨hF1₁,hF1₂⟩ := hF1 x
    obtain ⟨hG1₁,hG1₂⟩ := hG1 x
    constructor <;> simp [hF1₁,hF1₂,hG1₁,hG1₂, ← add_mul, hab]
  · intro x y z w hxy hzw
    have hf := hFr x y z w hxy hzw
    have hg := hGr x y z w hxy hzw
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hf), mul_nonneg hb (sub_nonneg.mpr hg)]
private theorem phase_convex (p : ℝ) : Convex ℝ (phase p) := by
  intro F hF G hG a b ha hb hab
  obtain ⟨hFc, hFl,hFa⟩ := hF
  obtain ⟨hGc, hGl,hGa⟩ := hG
  refine ⟨copula_convex hFc hGc ha hb hab, ?_, ?_⟩
  · intro x y
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [show a * F x + b * G x - (a * F y + b * G y) =
      a*(F x - F y) + b*(G x - G y) by ring]
    calc
      |a*(F x - F y) + b*(G x - G y)| ≤ |a*(F x - F y)| + |b*(G x - G y)| := abs_add_le _ _
      _ ≤ a*lp p x y+b*lp p x y := by
        simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_left (hFl x y) ha)
          (mul_le_mul_of_nonneg_left (hGl x y) hb)
      _ = lp p x y := by rw [← add_mul, hab, one_mul]
  · simp [hFa,hGa,← add_mul,hab]

noncomputable def cutoff (a : ℝ) (n : ℕ) : ℝ :=
  (2 - a⁻¹) * (1 - 1 / (n + 2 : ℝ))

private theorem cutoff_bounds {a : ℝ} (ha : 1/2 < a) (n : ℕ) :
    0 < cutoff a n ∧ cutoff a n < 2 - a⁻¹ := by
  have hap : 0 < a := by linarith
  have ha' : 0 < 2 - a⁻¹ := by
    apply sub_pos.mpr
    rw [← one_div]
    exact (div_lt_iff₀ hap).2 (by linarith)
  have hden : (1 : ℝ) < (n : ℝ) + 2 := by
    have h : (0 : ℝ) ≤ n := by positivity
    linarith
  have hfrac := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hden
  rw [div_one] at hfrac
  have hfrac' : 0 < 1 / ((n : ℝ) + 2) := by positivity
  exact ⟨mul_pos ha' (by linarith), mul_lt_of_lt_one_right ha' (by linarith)⟩

private theorem cutoff_mono {a : ℝ} (ha : 1/2 < a) : StrictMono (cutoff a) := by
  intro n m hnm
  have ha' := (cutoff_bounds ha n).1.trans (cutoff_bounds ha n).2
  unfold cutoff
  apply mul_lt_mul_of_pos_left _ ha'
  have hm : (n : ℝ)+2 < (m : ℝ)+2 := by exact_mod_cast Nat.add_lt_add_right hnm 2
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) hm) 1

noncomputable def secondary (a : ℝ) (n : ℕ) : ℝ := (3/4) / (2 - cutoff a n)

private theorem secondary_bounds {a : ℝ} (ha : 1/2 < a) (n : ℕ) :
    0 < secondary a n ∧ secondary a n ≤ a := by
  have hap : 0 < a := by linarith
  have hi := (cutoff_bounds ha n).2
  have hpos : 0 < 2 - cutoff a n := by linarith [inv_pos.mpr hap]
  refine ⟨div_pos (by norm_num) hpos, ?_⟩
  apply (div_le_iff₀ hpos).2
  have h := mul_lt_mul_of_pos_left (show a⁻¹ < 2-cutoff a n by linarith) hap
  rw [mul_inv_cancel₀ hap.ne'] at h
  linarith

private theorem profile_zero_iff {a : ℝ} (ha : 1/2 < a) (n : ℕ) (t : ℝ) :
    profile a (secondary a n) t = 0 ↔ t ≤ cutoff a n := by
  have hap : 0 < a := by linarith
  have hb := (secondary_bounds ha n).1
  have hi := (cutoff_bounds ha n).2
  have htwo : 0 < 2-cutoff a n := by linarith [inv_pos.mpr hap]
  have hrewrite : 3/4 + secondary a n * (t-2) = secondary a n * (t-cutoff a n) := by
    unfold secondary
    field_simp
    ring
  unfold profile
  rw [hrewrite, max_eq_left_iff, max_le_iff, show secondary a n * (t - cutoff a n) ≤ 0 ↔ t - cutoff a n ≤ 0 from
      ⟨fun h => nonpos_of_mul_nonpos_right h hb, fun h => mul_nonpos_of_nonneg_of_nonpos hb.le h⟩, sub_nonpos]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have hlt := mul_lt_mul_of_pos_left (show t-2 < -a⁻¹ by linarith) hap
  rw [mul_neg, mul_inv_cancel₀ hap.ne'] at hlt
  linarith

private theorem probe (a : ℝ) (ha : 1/2 < a) (n : ℕ) :
    ∃ x : Square, (0 : ℝ) < curve a (secondary a n) x ∧
      ∀ m, n < m → curve a (secondary a m) x = 0 := by
  let t := (cutoff a n + cutoff a (n+1))/4
  have htn := (cutoff_bounds ha n).1
  have htn1 := (cutoff_bounds ha (n+1)).1
  have hpos : 0 < t := by dsimp [t]; positivity
  have hlt : t < 1 := by
    dsimp [t]
    linarith [(cutoff_bounds ha n).2, (cutoff_bounds ha (n+1)).2,
      inv_pos.mpr (show 0 < a by linarith)]
  let u : UnitI := ⟨t, hpos.le, hlt.le⟩
  refine ⟨(u,u), ?_, ?_⟩
  · change 0 < min t (min t (profile a (secondary a n) (t+t)))
    have hs : cutoff a n < t+t := by
      dsimp [t]
      linarith [cutoff_mono ha (Nat.lt_succ_self n)]
    have hp : 0 < profile a (secondary a n) (t+t) :=
      lt_of_le_of_ne (le_max_left _ _) (Ne.symm fun h =>
        not_le_of_gt hs ((profile_zero_iff ha n _).1 h))
    exact lt_min hpos (lt_min hpos hp)
  · intro m hm
    change min t (min t (profile a (secondary a m) (t+t))) = 0
    have hprefix : t+t ≤ cutoff a (n+1) := by
      dsimp [t]
      linarith [cutoff_mono ha (Nat.lt_succ_self n)]
    have hle := hprefix.trans ((cutoff_mono ha).monotone hm)
    rw [(profile_zero_iff ha m _).2 hle, min_eq_right hpos.le, min_eq_right hpos.le]

private theorem curves_independent {a : ℝ} (ha : 1/2 < a) :
    LinearIndependent ℝ (fun n => curve a (secondary a n)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum i hi
  by_contra hn
  let T := s.filter fun j => c j ≠ 0
  have hT : T.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi,hn⟩⟩
  let n := T.min' hT
  have hnT := Finset.min'_mem T hT
  have hns : n ∈ s := (Finset.mem_filter.1 hnT).1
  have hn0 : c n ≠ 0 := (Finset.mem_filter.1 hnT).2
  obtain ⟨x,hx,hx'⟩ := probe a ha n
  have hs := congrArg (fun F : CDF => F x) hsum
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    ContinuousMap.zero_apply] at hs
  have heq : ∑ j ∈ s, c j * curve a (secondary a j) x =
      c n * curve a (secondary a n) x := by
    apply Finset.sum_eq_single_of_mem n hns
    intro j hj hjn
    by_cases hj0 : c j = 0
    · simp [hj0]
    have hjT : j ∈ T := Finset.mem_filter.2 ⟨hj,hj0⟩
    have hnj := lt_of_le_of_ne (T.min'_le _ hjT) (Ne.symm hjn)
    simp [hx' j hnj]
  exact (mul_ne_zero hn0 hx.ne') (heq.symm.trans hs)

/-- The sharp finite-exponent Lipschitz copula classes are convex spaceable. -/
theorem sharp_spaceable (p : ℝ) (hp : 1 ≤ p) : Spaceable (sharpClass p) := by
  obtain ⟨ha,ha'⟩ := slope_bounds hp
  have ha0 : 0 ≤ slope p := by linarith
  refine ⟨phase p, phase_closed p, phase_convex p, anchor_sharp hp,
    fun n => curve (slope p) (secondary (slope p) n), curves_independent ha, ?_⟩
  intro n
  obtain ⟨hb,hba⟩ := secondary_bounds ha n
  exact ⟨curve_copula ha0 ha' hb.le hba, curve_lip hp hb.le hba, curve_anchor hp hb.le⟩

private theorem rectangleMass_nonneg {F : CDF} (hF : Copula F)
    {x y : Square} (hxy : x ≤ y) : 0 ≤ rectangleMass x y F := by
  have h := hF.2.2 x.1 y.1 x.2 y.2 hxy.1 hxy.2
  change 0 ≤ F y + F x - F (x.1,y.2) - F (y.1,x.2)
  linarith

private theorem rectangleMass_continuous (x y : Square) : Continuous (rectangleMass x y) := by
  change Continuous (fun F : CDF => F y + F x - F (x.1,y.2) - F (y.1,x.2))
  fun_prop

/-- Closed convex slice obtained by keeping all null rectangles of one copula
and requiring half of its mass on every rectangle. -/
def anchoredSupport (F₀ : CDF) : Set CDF :=
  {F | Copula F ∧ ∀ x y : Square, x ≤ y →
    (rectangleMass x y F₀ = 0 → rectangleMass x y F = 0) ∧
      rectangleMass x y F₀ ≤ 2 * rectangleMass x y F}

private theorem anchoredSupport_closed (F₀ : CDF) : IsClosed (anchoredSupport F₀) := by
  change IsClosed ({F : CDF | Copula F} ∩ {F : CDF | ∀ x y : Square, x ≤ y →
    (rectangleMass x y F₀ = 0 → rectangleMass x y F = 0) ∧
      rectangleMass x y F₀ ≤ 2 * rectangleMass x y F})
  apply copula_closed.inter
  simp only [ofPred_forall, ofPred_and]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ => ?_
  exact (isClosed_iInter fun _ => isClosed_eq (rectangleMass_continuous x y) continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul (rectangleMass_continuous x y)))

private theorem anchoredSupport_convex (F₀ : CDF) : Convex ℝ (anchoredSupport F₀) := by
  intro F hF G hG a b ha hb hab
  refine ⟨copula_convex hF.1 hG.1 ha hb hab, ?_⟩
  intro x y hxy
  obtain ⟨hF0,hF2⟩ := hF.2 x y hxy
  obtain ⟨hG0,hG2⟩ := hG.2 x y hxy
  simp only [map_add, map_smul, smul_eq_mul]
  constructor
  · intro h0
    simp [hF0 h0,hG0 h0]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hF2), mul_nonneg hb (sub_nonneg.mpr hG2),
      congrArg (fun t : ℝ => t * rectangleMass x y F₀) hab]

/-- Rectangular null sets determine the support of a bivariate copula measure. -/
def SameNullRectangles (F G : CDF) : Prop :=
  ∀ x y : Square, x ≤ y → (rectangleMass x y F = 0 ↔ rectangleMass x y G = 0)

private theorem anchoredSupport_sameNull {F₀ F : CDF} (hF : F ∈ anchoredSupport F₀)
    (h₀ : Copula F₀) : SameNullRectangles F F₀ := by
  intro x y hxy
  obtain ⟨h1,h2⟩ := hF.2 x y hxy
  refine ⟨fun h => ?_,h1⟩
  have hn := rectangleMass_nonneg h₀ hxy
  linarith

private theorem copula_independent_anchor {F₀ : CDF} {F : ℕ → CDF}
    (h₀ : Copula F₀) (hF : ∀ n, Copula (F n)) (hI : LinearIndependent ℝ F) :
    LinearIndependent ℝ (fun n => (1/2 : ℝ) • F₀ + (1/2 : ℝ) • F n) := by
  rw [linearIndependent_iff'] at hI ⊢
  intro s c hsum i hi
  have hv : ∑ j ∈ s, c j = 0 := by
    have ha := congrArg (fun f : CDF => f (right,right)) hsum
    have h0 : F₀ (right,right) = 1 := (h₀.2.1 right).1
    have h1 (n : ℕ) : F n (right,right) = 1 := ((hF n).2.1 right).1
    simp only [ContinuousMap.sum_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, ContinuousMap.zero_apply, h0, h1, mul_one] at ha
    convert ha using 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsum' : ∑ j ∈ s, c j • F j = 0 := by
    have he : (1/2 : ℝ) • (∑ j ∈ s, c j • F j) = 0 := by
      simpa only [smul_add, Finset.sum_add_distrib, smul_comm _ (1/2 : ℝ), ← Finset.smul_sum,
        ← Finset.sum_smul, hv, zero_smul, smul_zero, zero_add] using hsum
    exact (smul_eq_zero.1 he).resolve_left (by norm_num)
  exact hI s c hsum' i hi

/-- A fixed-support copula family with infinitely many independent members
can be made closed and convex while keeping that support. -/
theorem common_support_spaceable (F₀ : CDF) (h₀ : Copula F₀)
    (F : ℕ → CDF) (hF : ∀ n, Copula (F n)) (hI : LinearIndependent ℝ F)
    (hS : ∀ n, SameNullRectangles (F n) F₀) :
    Spaceable {G | Copula G ∧ SameNullRectangles G F₀} := by
  refine ⟨anchoredSupport F₀, anchoredSupport_closed F₀, anchoredSupport_convex F₀,
    fun _ h => ⟨h.1, anchoredSupport_sameNull h h₀⟩,
    fun n => (1/2 : ℝ) • F₀ + (1/2 : ℝ) • F n, copula_independent_anchor h₀ hF hI, ?_⟩
  intro n
  refine ⟨copula_convex h₀ (hF n) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  intro x y hxy
  simp only [map_add, map_smul, smul_eq_mul]
  exact ⟨fun hz => by rw [hz,(hS n x y hxy).2 hz]; ring,
    by linarith [rectangleMass_nonneg (hF n) hxy]⟩

private theorem clip_zero {l w : ℝ} {x : UnitI} (hw : 0 < w) (hx : (x : ℝ) ≤ l) :
    clip l w x = left := by
  apply Subtype.ext
  simp [clip, left, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hw.le)]

private theorem clip_one {l w : ℝ} {x : UnitI} (hw : 0 < w) (hx : l+w ≤ (x : ℝ)) :
    clip l w x = right := by
  have h : 1 ≤ (x.val-l)/w := (le_div_iff₀ hw).2 (by linarith)
  apply Subtype.ext
  simp [clip, right, min_eq_left (h.trans (le_max_right _ _))]

private theorem clip_val {l w : ℝ} {x : UnitI} (hw : 0 < w)
    (hlo : l ≤ (x : ℝ)) (hhi : (x : ℝ) ≤ l+w) :
    (clip l w x : ℝ) = (x.val-l)/w := by
  have h₁ : 0 ≤ (x.val-l)/w := div_nonneg (sub_nonneg.mpr hlo) hw.le
  have h₂ : (x.val-l)/w ≤ 1 := (div_le_iff₀ hw).2 (by linarith)
  simp [clip,max_eq_right h₁,min_eq_right h₂]

private theorem clip_mono {l w : ℝ} (hw : 0 < w) : Monotone (clip l w) := by
  intro x y h
  exact min_le_min_left _ (max_le_max_left _ (div_le_div_of_nonneg_right
    (sub_le_sub_right (show (x : ℝ) ≤ y from h) _) hw.le))

private theorem weighted_clips {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) (x : UnitI) :
    r*(low r x : ℝ)+(1-2*r)*(mid r x : ℝ)+r*(high r x : ℝ) = x := by
  have hm : 0 < 1-2*r := by linarith
  have hx0 := x.property.1
  have hx1 := x.property.2
  change r*(clip 0 r x : ℝ)+(1-2*r)*(clip r (1-2*r) x : ℝ)+r*(clip (1-r) r x : ℝ) = x
  by_cases hx : (x : ℝ) ≤ r
  · rw [clip_val hr hx0 (by linarith), clip_zero hm hx, clip_zero hr (by linarith)]
    simp only [left, sub_zero, mul_zero, add_zero]
    field_simp
  by_cases hy : (x : ℝ) ≤ 1-r
  · rw [clip_one hr (by linarith), clip_val hm (by linarith) (by linarith), clip_zero hr hy]
    simp only [right, mul_one, left, mul_zero, add_zero]
    have hc : (1-2*r) * (((x : ℝ)-r)/(1-2*r)) = (x : ℝ)-r := by field_simp
    rw [hc]
    ring
  rw [clip_one hr (by linarith), clip_one hm (by linarith), clip_val hr (by linarith) (by linarith)]
  simp only [right, mul_one]
  field_simp
  ring

private theorem transform_copula {r a : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (ha : 0 ≤ a) (har : a ≤ r) {F : CDF} (hF : Copula F) : Copula (transform r a F) := by
  have hm : 0 < 1-2*r := by linarith
  have hl₀ : low r left = left := clip_zero hr le_rfl
  have hm₀ : mid r left = left := clip_zero hm hr.le
  have hh₀ : high r left = left := clip_zero hr (by change (0 : ℝ) ≤ 1-r; linarith)
  have hl₁ : low r right = right := clip_one hr (by change 0+r ≤ (1 : ℝ); linarith)
  have hm₁ : mid r right = right := clip_one hm (by change r+(1-2*r) ≤ (1 : ℝ); linarith)
  have hh₁ : high r right = right := clip_one hr (by change (1-r)+r ≤ (1 : ℝ); linarith)
  refine ⟨?_,?_,?_⟩
  · intro x
    constructor <;> simp [transform,hl₀,hm₀,hh₀,(hF.1 _).1,(hF.1 _).2]
  · intro x
    have hw := weighted_clips hr hr' x
    constructor <;> simp only [transform,ContinuousMap.coe_mk,hl₁,hm₁,hh₁,
      (hF.2.1 _).1,(hF.2.1 _).2] <;> linear_combination hw
  intro x₁ x₂ y₁ y₂ hx hy
  have hh (f g : UnitI → UnitI) (hf : Monotone f) (hg : Monotone g) :
      F (f x₂,g y₁)+F (f x₁,g y₂) ≤ F (f x₁,g y₁)+F (f x₂,g y₂) :=
    hF.2.2 _ _ _ _ (hf hx) (hg hy)
  have hL : Monotone (low r) := clip_mono hr
  have hM : Monotone (mid r) := clip_mono hm
  have hH : Monotone (high r) := clip_mono hr
  have hLL := mul_le_mul_of_nonneg_left (hh _ _ hL hL) (sub_nonneg.mpr har)
  have hLH := mul_le_mul_of_nonneg_left (hh _ _ hL hH) ha
  have hMM := mul_le_mul_of_nonneg_left (hh _ _ hM hM) hm.le
  have hHL := mul_le_mul_of_nonneg_left (hh _ _ hH hL) ha
  have hHH := mul_le_mul_of_nonneg_left (hh _ _ hH hH) (sub_nonneg.mpr har)
  simp only [transform,ContinuousMap.coe_mk]
  linarith

private abbrev Copulas := {F : CDF // Copula F}

private instance : Nonempty Copulas :=
  ⟨⟨curve 1 (1/2), curve_copula (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩⟩


private instance : CompleteSpace Copulas := copula_closed.isComplete.completeSpace_coe

private noncomputable def transformOn {r a : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (ha : 0 ≤ a) (har : a ≤ r) : Copulas → Copulas :=
  fun F => ⟨transform r a F.val, transform_copula hr hr' ha har F.property⟩

private noncomputable def contractionConstant {r a : ℝ} (hr' : r < 1/2) (ha : 0 ≤ a) :
    ℝ≥0 := ⟨1-r+a, by linarith⟩

private theorem transform_contraction {r a : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (ha : 0 ≤ a) (har : a < r) :
    ContractingWith (contractionConstant hr' ha) (transformOn hr hr' ha har.le) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul (fun F G => ?_)⟩
  · exact_mod_cast (show 1-r+a < (1 : ℝ) by linarith)
  change dist (transform r a F.val) (transform r a G.val) ≤ (1-r+a) * dist F.val G.val
  rw [dist_eq_norm, dist_eq_norm]
  apply (ContinuousMap.norm_le _ (mul_nonneg (by linarith) (norm_nonneg _))).2
  intro x
  simp only [ContinuousMap.sub_apply, Real.norm_eq_abs]
  rw [abs_le]
  have hb (y : Square) : |F.val y-G.val y| ≤ ‖F.val-G.val‖ := by
    simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
      (ContinuousMap.norm_coe_le_norm (F.val-G.val) y)
  have h (f g : UnitI → UnitI) (c : ℝ) (hc : 0 ≤ c) :
      -(c*‖F.val-G.val‖) ≤ c*(F.val (f x.1,g x.2)-G.val (f x.1,g x.2)) ∧
      c*(F.val (f x.1,g x.2)-G.val (f x.1,g x.2)) ≤ c*‖F.val-G.val‖ := by
    obtain ⟨h₁,h₂⟩ := abs_le.1 (hb (f x.1,g x.2))
    constructor
    · simpa only [mul_neg] using mul_le_mul_of_nonneg_left h₁ hc
    · exact mul_le_mul_of_nonneg_left h₂ hc
  obtain ⟨lh₁,lh₂⟩ := h (low r) (high r) a ha
  obtain ⟨mm₁,mm₂⟩ := h (mid r) (mid r) (1-2*r) (by linarith)
  obtain ⟨hl₁,hl₂⟩ := h (high r) (low r) a ha
  simp only [transform, ContinuousMap.coe_mk]
  by_cases hx : (x.1 : ℝ) ≤ r
  · have he : high r x.1 = left := clip_zero hr (by linarith)
    have hz : F.val (high r x.1,high r x.2) = G.val (high r x.1,high r x.2) := by
      rw [he,(F.property.1 _).1,(G.property.1 _).1]
    obtain ⟨ll₁,ll₂⟩ := h (low r) (low r) (r-a) (by linarith)
    constructor <;> nlinarith [congrArg ((r-a)*·) hz]
  · have he : low r x.1 = right := clip_one hr (by linarith)
    have hz : F.val (low r x.1,low r x.2) = G.val (low r x.1,low r x.2) := by
      rw [he,(F.property.2.1 _).1,(G.property.2.1 _).1]
    obtain ⟨hh₁,hh₂⟩ := h (high r) (high r) (r-a) (by linarith)
    constructor <;> nlinarith [congrArg ((r-a)*·) hz]

private noncomputable def invariant {r a : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (ha : 0 < a) (har : a < r) : Copulas :=
  (transform_contraction hr hr' ha.le har).fixedPoint _

private theorem invariant_eq {r a : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (ha : 0 < a) (har : a < r) :
    transform r a (invariant hr hr' ha har).val = (invariant hr hr' ha har).val :=
  congrArg Subtype.val (transform_contraction hr hr' ha.le har).fixedPoint_isFixedPt.eq

private def clipPair (f g : UnitI → UnitI) (x : Square) : Square := (f x.1,g x.2)

private theorem transform_mass (r a : ℝ) (F : CDF) (x y : Square) :
    rectangleMass x y (transform r a F) =
      (r-a)*rectangleMass (clipPair (low r) (low r) x) (clipPair (low r) (low r) y) F +
      a*rectangleMass (clipPair (low r) (high r) x) (clipPair (low r) (high r) y) F +
      (1-2*r)*rectangleMass (clipPair (mid r) (mid r) x) (clipPair (mid r) (mid r) y) F +
      a*rectangleMass (clipPair (high r) (low r) x) (clipPair (high r) (low r) y) F +
      (r-a)*rectangleMass (clipPair (high r) (high r) x) (clipPair (high r) (high r) y) F := by
  simp only [rectangleMass, LinearMap.coe_mk, AddHom.coe_mk, transform, ContinuousMap.coe_mk,
    clipPair]
  ring

private def Respects (F G : CDF) : Prop :=
  ∀ x y : Square, x ≤ y → rectangleMass x y G = 0 → rectangleMass x y F = 0

private theorem respects_closed (G : CDF) : IsClosed {F : CDF | Respects F G} := by
  simp only [Respects, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (rectangleMass_continuous x y) continuous_const

private theorem transform_respects {r a b : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (ha : 0 < a) (har : a < r) {F G : CDF} (hF : Copula F)
    (hInv : transform r a F = F) (hG : Respects G F) : Respects (transform r b G) F := by
  intro x y hxy hzero
  have hm : 0 < 1-2*r := by linarith
  have hL : Monotone (low r) := clip_mono hr
  have hM : Monotone (mid r) := clip_mono hm
  have hH : Monotone (high r) := clip_mono hr
  have hb (f g : UnitI → UnitI) (hf : Monotone f) (hg : Monotone g) :
      clipPair f g x ≤ clipPair f g y := ⟨hf hxy.1,hg hxy.2⟩
  have h := (transform_mass r a F x y).symm.trans ((congrArg (rectangleMass x y) hInv).trans hzero)
  have hLL := rectangleMass_nonneg hF (hb _ _ hL hL)
  have hLH := rectangleMass_nonneg hF (hb _ _ hL hH)
  have hMM := rectangleMass_nonneg hF (hb _ _ hM hM)
  have hHL := rectangleMass_nonneg hF (hb _ _ hH hL)
  have hHH := rectangleMass_nonneg hF (hb _ _ hH hH)
  rw [transform_mass]
  rw [hG _ _ (hb _ _ hL hL) (by nlinarith),
    hG _ _ (hb _ _ hL hH) (by nlinarith),
    hG _ _ (hb _ _ hM hM) (by nlinarith),
    hG _ _ (hb _ _ hH hL) (by nlinarith),
    hG _ _ (hb _ _ hH hH) (by nlinarith)]
  ring

private theorem invariant_respects {r a b : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) :
    Respects (invariant hr hr' hb hbr).val (invariant hr hr' ha har).val := by
  let F := invariant hr hr' ha har
  let T := transformOn hr hr' hb.le hbr.le
  have hfixed := invariant_eq hr hr' ha har
  have hn (n : ℕ) : Respects (T^[n] F).val F.val := by
    induction n with
    | zero => exact fun _ _ _ h => h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact transform_respects hr hr' ha har F.property hfixed ih
  have hlim : Filter.Tendsto (fun n => (T^[n] F).val) Filter.atTop
      (𝓝 (invariant hr hr' hb hbr).val) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      ((transform_contraction hr hr' hb.le hbr).tendsto_iterate_fixedPoint F)
  exact (respects_closed F.val).mem_of_tendsto hlim (Filter.Eventually.of_forall hn)

private theorem invariant_sameNull {r a b : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) :
    SameNullRectangles (invariant hr hr' ha har).val (invariant hr hr' hb hbr).val :=
  fun x y hxy => ⟨invariant_respects hr hr' ha har hb hbr x y hxy,
    invariant_respects hr hr' hb hbr ha har x y hxy⟩


private noncomputable def timesInterval (r : UnitI) (x : UnitI) : UnitI :=
  ⟨r.val*x.val, mul_nonneg r.property.1 x.property.1, mul_le_one₀ r.property.2 x.property.1 x.property.2⟩

private theorem transform_small {r a : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    {F : CDF} (hF : Copula F) (x y : UnitI) :
    let R : UnitI := ⟨r,hr.le,by linarith⟩
    transform r a F (timesInterval R x,timesInterval R y) = (r-a)*F (x,y) := by
  dsimp only
  have hM : 0 < 1-2*r := by linarith
  let R : UnitI := ⟨r,hr.le,by linarith⟩
  have hle (z : UnitI) : (timesInterval R z : ℝ) ≤ r := by
    change r*z.val ≤ r
    exact mul_le_of_le_one_right hr.le z.property.2
  have hLow (z : UnitI) : low r (timesInterval R z) = z := by
    apply Subtype.ext
    rw [clip_val hr (timesInterval R z).property.1 (by simpa using hle z)]
    change (r*z.val-0)/r = z.val
    simp [hr.ne']
  have hMid (z : UnitI) : mid r (timesInterval R z) = left := clip_zero hM (hle z)
  have hHigh (z : UnitI) : high r (timesInterval R z) = left := clip_zero hr (by
    have := hle z
    linarith)
  change transform r a F (timesInterval R x,timesInterval R y) = _
  simp [transform,hLow,hMid,hHigh,(hF.1 _).1,(hF.1 _).2]

private noncomputable def powProbe (r : UnitI) (k : ℕ) : UnitI :=
  ⟨r.val^k, pow_nonneg r.property.1 _, pow_le_one₀ r.property.1 r.property.2⟩

private theorem invariant_power {r a : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (ha : 0 < a) (har : a < r) (k : ℕ) :
    let R : UnitI := ⟨r,hr.le,by linarith⟩
    (invariant hr hr' ha har).val (powProbe R k,powProbe R k) = (r-a)^k := by
  let R : UnitI := ⟨r,hr.le,by linarith⟩
  let F := invariant hr hr' ha har
  change F.val (powProbe R k,powProbe R k) = _
  induction k with
  | zero =>
    have e : powProbe R 0 = right := Subtype.ext (by simp [powProbe,right])
    simpa only [e, pow_zero, right] using (F.property.2.1 right).1
  | succ k ih =>
    have e : powProbe R (k+1) = timesInterval R (powProbe R k) :=
      Subtype.ext (by change r^(k+1) = r*r^k; rw [pow_succ'])
    rw [e, ← invariant_eq hr hr' ha har]
    change transform r a F.val (timesInterval R (powProbe R k),timesInterval R (powProbe R k)) = _
    rw [transform_small hr hr' F.property, ih, pow_succ']

private theorem coeffs_vanish {ι : Type*} (u c : ι → ℝ) (hu : Function.Injective u)
    (s : Finset ι) (hm : ∀ k : ℕ, ∑ i ∈ s, c i * u i ^ k = 0)
    (j : ι) (hj : j ∈ s) : c j = 0 := by
  classical
  have hp (P : Polynomial ℝ) : ∑ i ∈ s, c i * P.eval (u i) = 0 := by
    have he (x : ℝ) : P.eval x = ∑ k ∈ P.support, P.coeff k * x^k := by
      conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
      simp [Polynomial.eval_finsetSum]
    simp_rw [he, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_left_comm (c _) _ _, ← Finset.mul_sum, hm, mul_zero, Finset.sum_const_zero]
  let P : Polynomial ℝ := ∏ i ∈ s.erase j, (Polynomial.X - Polynomial.C (u i))
  have he (x : ℝ) : P.eval x = ∏ i ∈ s.erase j, (x-u i) := by
    simp [P, Polynomial.eval_prod]
  have h₀ (i : ι) (hi : i ∈ s) (hij : i ≠ j) : P.eval (u i) = 0 := by
    rw [he]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij,hi⟩) (sub_self _)
  have h₁ : P.eval (u j) ≠ 0 := by
    rw [he]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hi).1 (hu h).symm
  have hS : ∑ i ∈ s, c i * P.eval (u i) = c j * P.eval (u j) := by
    apply Finset.sum_eq_single_of_mem j hj
    intro i hi hij
    rw [h₀ i hi hij, mul_zero]
  exact (mul_eq_zero.mp (hS.symm.trans (hp P))).resolve_right h₁

private noncomputable def massParameter (r : ℝ) (n : ℕ) : ℝ := r / ((n : ℝ)+2)

private theorem massParameter_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < massParameter r n := div_pos hr (by positivity)

private theorem massParameter_lt {r : ℝ} (hr : 0 < r) (n : ℕ) :
    massParameter r n < r := by
  apply div_lt_self hr
  have hn : 0 ≤ (n : ℝ) := by positivity
  linarith

private theorem massParameter_inj {r : ℝ} (hr : 0 < r) :
    Function.Injective (massParameter r) := by
  intro i j h
  unfold massParameter at h
  have hi : (i : ℝ)+2 ≠ 0 := by positivity
  have hj : (j : ℝ)+2 ≠ 0 := by positivity
  have hh := (div_eq_div_iff hi hj).mp h
  have hh' : (i : ℝ) = (j : ℝ) := by
    by_contra hn
    exact (mul_ne_zero hr.ne' (sub_ne_zero.mpr hn)) (by linarith)
  exact_mod_cast hh'

private noncomputable def invariantFamily {r : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (n : ℕ) : CDF :=
  (invariant hr hr' (massParameter_pos hr n) (massParameter_lt hr n)).val

private theorem invariantFamily_independent {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) :
    LinearIndependent ℝ (invariantFamily hr hr') := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum j hj
  apply coeffs_vanish (fun n => r-massParameter r n) c
    (fun i j h => massParameter_inj hr (by linarith)) s _ j hj
  intro k
  let R : UnitI := ⟨r,hr.le,by linarith⟩
  have h := congrArg (fun F : CDF => F (powProbe R k,powProbe R k)) hsum
  have hp (i : ℕ) : invariantFamily hr hr' i (powProbe R k,powProbe R k) =
      (r-massParameter r i)^k := invariant_power hr hr' (massParameter_pos hr i) (massParameter_lt hr i) k
  simpa only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    ContinuousMap.zero_apply, hp] using h

/-- For every parameter of the paper's five-cell construction, the
copulas sharing its invariant copula's support are convex spaceable. -/
theorem invariant_support_spaceable {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) :
    Spaceable {F | Copula F ∧ SameNullRectangles F (invariantFamily hr hr' 0)} := by
  apply common_support_spaceable (invariantFamily hr hr' 0)
    (invariant hr hr' (massParameter_pos hr 0) (massParameter_lt hr 0)).property
    (invariantFamily hr hr')
    (fun n => (invariant hr hr' (massParameter_pos hr n) (massParameter_lt hr n)).property)
    (invariantFamily_independent hr hr')
  intro n
  exact invariant_sameNull hr hr' (massParameter_pos hr n) (massParameter_lt hr n)
    (massParameter_pos hr 0) (massParameter_lt hr 0)

private theorem lower_le_upper (x : UnitI) (t : ℝ) (ht : 0 < t) :
    lower x t ht ≤ upper x t ht := by
  change max 0 (x.val-t) ≤ min 1 (x.val+t)
  refine le_min (max_le zero_le_one ?_) (max_le ?_ ?_)
  · linarith [x.property.2]
  · linarith [x.property.1]
  · linarith

theorem sameNull_support_eq {F G : CDF} (hF : Copula F) (hG : Copula G)
    (h : SameNullRectangles F G) : copulaSupport F = copulaSupport G := by
  ext x
  change (∀ t ht, _) ↔ (∀ t ht, _)
  constructor
  · intro hx t ht
    have hxy : (lower x.1 t ht,lower x.2 t ht) ≤ (upper x.1 t ht,upper x.2 t ht) :=
      ⟨lower_le_upper x.1 t ht,lower_le_upper x.2 t ht⟩
    exact lt_of_le_of_ne (rectangleMass_nonneg hG hxy)
      (Ne.symm fun hz => (hx t ht).ne' ((h _ _ hxy).2 hz))
  · intro hx t ht
    have hxy : (lower x.1 t ht,lower x.2 t ht) ≤ (upper x.1 t ht,upper x.2 t ht) :=
      ⟨lower_le_upper x.1 t ht,lower_le_upper x.2 t ht⟩
    exact lt_of_le_of_ne (rectangleMass_nonneg hF hxy)
      (Ne.symm fun hz => (hx t ht).ne' ((h _ _ hxy).1 hz))

/-- Every support dimension realized by the five-cell invariant copula
has a convex spaceable class of copulas. -/
theorem invariant_dimension_spaceable {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) :
    Spaceable {F | Copula F ∧
      dimH (copulaSupport F) = dimH (copulaSupport (invariantFamily hr hr' 0))} := by
  obtain ⟨K,hK,hCv,hS,F,hF,hFK⟩ := invariant_support_spaceable hr hr'
  refine ⟨K,hK,hCv,?_,F,hF,hFK⟩
  intro G hG
  obtain ⟨hC,hN⟩ := hS hG
  refine ⟨hC,congrArg dimH (sameNull_support_eq hC ?_ hN)⟩
  exact (invariant hr hr' (massParameter_pos hr 0) (massParameter_lt hr 0)).property

private theorem invariant_at_half {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) :
    transform r (r/2) (invariantFamily hr hr' 0) = invariantFamily hr hr' 0 := by
  have h : massParameter r 0 = r/2 := by norm_num [massParameter]
  unfold invariantFamily
  rw [← h]
  exact invariant_eq hr hr' (massParameter_pos hr 0) (massParameter_lt hr 0)

theorem two_classes :
    (∀ r : ℝ, 0 < r → r < 1 / 2 →
      ∃ F₀ : CDF, Copula F₀ ∧ transform r (r / 2) F₀ = F₀ ∧
        Spaceable {F | Copula F ∧ dimH (copulaSupport F) = dimH (copulaSupport F₀)}) ∧
    (∀ p : ℝ, 1 ≤ p → Spaceable (sharpClass p)) := by
  constructor
  · intro r hr hr'
    exact ⟨invariantFamily hr hr' 0,
      (invariant hr hr' (massParameter_pos hr 0) (massParameter_lt hr 0)).property,
      invariant_at_half hr hr', invariant_dimension_spaceable hr hr'⟩
  · exact sharp_spaceable

end OMA.S_arxiv_2602_06918

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06918.main :=
  OMA.S_arxiv_2602_06918.two_classes
