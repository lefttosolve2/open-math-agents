import OMAStatements.S_arxiv_2602_06918

namespace OMA.X_arxiv_2602_06918

open OMA.S_arxiv_2602_06918 Set
open scoped BigOperators NNReal

def evalLinear (x : Square) : CDF →ₗ[ℝ] ℝ where
  toFun F := F x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma independent_of_tests (F : ℕ → CDF) (test : ℕ → CDF →ₗ[ℝ] ℝ)
    (hdiag : ∀ n, test n (F n) ≠ 0) (hoff : ∀ n m, m ≠ n → test n (F m) = 0) :
    LinearIndependent ℝ F := by
  classical
  rw [linearIndependent_iff']
  intro s g hg n hn
  have h := congrArg (test n) hg
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem n hn] at h
  · simpa only [map_smul, smul_eq_mul, mul_eq_zero, hdiag n, or_false] using h
  · intro m hm hne
    rw [map_smul, hoff n m hne, smul_zero]

lemma closedForall {ι : Sort*} {P : ι → CDF → Prop}
    (h : ∀ i, IsClosed {F | P i F}) : IsClosed {F | ∀ i, P i F} := by
  convert isClosed_iInter h using 1
  ext F
  simp

lemma closed_copula : IsClosed {F : CDF | Copula F} := by
  change IsClosed ({F : CDF | ∀ x, F (left,x) = 0 ∧ F (x,left) = 0} ∩
    ({F : CDF | ∀ x : UnitI, F (right,x) = x.val ∧ F (x,right) = x.val} ∩
      {F : CDF | ∀ a b c d : UnitI, a ≤ b → c ≤ d →
        F (b,c) + F (a,d) ≤ F (a,c) + F (b,d)}))
  refine (closedForall fun x => ?_).inter ((closedForall fun x => ?_).inter ?_)
  · exact (isClosed_eq (continuous_eval_const (left,x)) continuous_const).inter
      (isClosed_eq (continuous_eval_const (x,left)) continuous_const)
  · exact (isClosed_eq (continuous_eval_const (right,x)) continuous_const).inter
      (isClosed_eq (continuous_eval_const (x,right)) continuous_const)
  · apply closedForall
    intro a
    apply closedForall
    intro b
    apply closedForall
    intro c
    apply closedForall
    intro d
    refine closedForall fun (_ : a ≤ b) => closedForall fun (_ : c ≤ d) => ?_
    exact isClosed_le ((continuous_eval_const (b,c)).add (continuous_eval_const (a,d)))
      ((continuous_eval_const (a,c)).add (continuous_eval_const (b,d)))

lemma convex_copula : Convex ℝ {F : CDF | Copula F} := by
  intro F hF G hG a b ha hb hab
  change Copula F at hF
  change Copula G at hG
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp [ContinuousMap.smul_apply, ContinuousMap.add_apply, (hF.1 x).1, (hF.1 x).2,
      (hG.1 x).1, (hG.1 x).2]
  · intro x
    simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, (hF.2.1 x).1,
      (hF.2.1 x).2, (hG.2.1 x).1, (hG.2.1 x).2, smul_eq_mul]
    rw [← add_mul, hab, one_mul]
    exact ⟨rfl, rfl⟩
  · intro x y z w hxy hzw
    simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hF.2.2 x y z w hxy hzw) ha,
      mul_le_mul_of_nonneg_left (hG.2.2 x y z w hxy hzw) hb]

def unit (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : UnitI := ⟨t, h0, h1⟩

def diagonal (x : UnitI) : Square := (x,x)

def rising (a s : ℝ) : ℝ := 1 + a * (s - 2)

def profile (a b s : ℝ) : ℝ := max (rising a s) b

def cap (a b x y : ℝ) : ℝ := min x (min y (profile a b (x+y)))

noncomputable def cappedCDF (a b : ℝ) : CDF where
  toFun x := cap a b x.1.val x.2.val
  continuous_toFun := by
    unfold cap profile rising
    fun_prop

lemma profile_mono {a b : ℝ} (ha : 0 ≤ a) : Monotone (profile a b) :=
  fun s t h => max_le_max_right _ (by unfold rising; nlinarith [mul_nonneg ha (sub_nonneg.mpr h)])

lemma profile_abs_le {a b : ℝ} (ha : 0 ≤ a) (s t : ℝ) :
    |profile a b s - profile a b t| ≤ a * |s-t| := by
  unfold profile
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show rising a s - rising a t = a * (s-t) by unfold rising; ring,
    abs_mul, abs_of_nonneg ha]

lemma profile_step {a b : ℝ} (ha : 0 ≤ a) (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    profile a b (s+δ) - profile a b s =
      min (a*δ) (max 0 (rising a (s+δ)-b)) := by
  have he : rising a (s+δ) = rising a s + a*δ := by unfold rising; ring
  have had := mul_nonneg ha hδ
  unfold profile
  rw [he]
  by_cases h : b ≤ rising a s
  · rw [max_eq_left h, max_eq_left (by linarith : b ≤ rising a s + a*δ),
      max_eq_right (by linarith : 0 ≤ rising a s + a*δ-b),
      min_eq_left (by linarith : a*δ ≤ rising a s + a*δ-b)]
    ring
  · have hs := le_of_not_ge h
    rw [max_eq_right hs, min_eq_right (max_le had (by linarith))]
    by_cases ht : b ≤ rising a s + a*δ
    · rw [max_eq_left ht, max_eq_right (by linarith : 0 ≤ rising a s + a*δ-b)]
    · rw [max_eq_right (le_of_not_ge ht), max_eq_left (by linarith [le_of_not_ge ht] :
        rising a s + a*δ-b ≤ 0), sub_self]

lemma profile_incr_mono {a b : ℝ} (ha : 0 ≤ a) {s t δ : ℝ} (hst : s ≤ t) (hδ : 0 ≤ δ) :
    profile a b (s+δ) - profile a b s ≤ profile a b (t+δ) - profile a b t := by
  rw [profile_step ha s hδ, profile_step ha t hδ]
  apply min_le_min_left
  apply max_le_max_left
  unfold rising
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hst)]

lemma cap_right_mono {a b : ℝ} (ha : 0 ≤ a) (x : ℝ) : Monotone (cap a b x) :=
  fun _ _ h => min_le_min_left _ (min_le_min h (profile_mono ha (add_le_add_right h _)))

lemma cap_comm (a b x y : ℝ) : cap a b x y = cap a b y x := by
  simp only [cap, min_left_comm x y, add_comm x y]

lemma cap_right_step {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (x : ℝ) {s t : ℝ} (h : s ≤ t) :
    cap a b x t - cap a b x s ≤ t-s := by
  have hn := sub_nonneg.mpr h
  have hprof := profile_abs_le (b := b) ha (x+t) (x+s)
  rw [show x+t-(x+s)=t-s by ring, abs_of_nonneg hn] at hprof
  have hprof' := hprof.trans (mul_le_mul_of_nonneg_right ha1 hn)
  rw [one_mul] at hprof'
  refine (le_abs_self _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero, max_le_iff]
  refine ⟨hn, (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ hprof')⟩
  rw [abs_of_nonneg hn]

lemma cap_rectangle {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) {x y s t : ℝ}
    (hxy : x ≤ y) (hst : s ≤ t) :
    cap a b y s + cap a b x t ≤ cap a b x s + cap a b y t := by
  have hfirst : cap a b y s - cap a b x s ≤ y - cap a b x t := by
    have hs := cap_right_step (b := b) ha ha1 s hxy
    rw [cap_comm a b s y, cap_comm a b s x] at hs
    have hc : cap a b x t ≤ x := min_le_left _ _
    linarith
  have hsecond : cap a b y s - cap a b x s ≤ t - cap a b x t := by
    have hs := cap_right_step (b := b) ha ha1 x hst
    have hy : cap a b y s ≤ s :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hthird : cap a b y s - cap a b x s ≤ profile a b (y+t) - cap a b x t := by
    have hy : cap a b y s ≤ profile a b (y+s) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have ht : cap a b x t ≤ profile a b (x+t) :=
      (min_le_right _ _).trans (min_le_right _ _)
    rcases min_choice x (min s (profile a b (x+s))) with h | h
    · change cap a b x s = x at h
      have hmono := cap_right_mono (b := b) ha x hst
      rw [h] at hmono
      have he : cap a b x t = x := le_antisymm (min_le_left _ _) hmono
      have hp := profile_mono (b := b) ha (add_le_add_right hst y)
      linarith
    · change cap a b x s = min s (profile a b (x+s)) at h
      rcases min_choice s (profile a b (x+s)) with hs | hs
      · have hys : cap a b y s ≤ s := (min_le_right _ _).trans (min_le_left _ _)
        have hp := profile_mono (b := b) ha (add_le_add_left hxy t)
        linarith
      · have hp := profile_incr_mono (b := b) ha (add_le_add_right hst x) (sub_nonneg.mpr hxy)
        rw [show x+s+(y-x)=y+s by ring, show x+t+(y-x)=y+t by ring] at hp
        linarith
  have hh := le_min (le_sub_iff_add_le.mp hfirst)
    (le_min (le_sub_iff_add_le.mp hsecond) (le_sub_iff_add_le.mp hthird))
  change cap a b y s - cap a b x s + cap a b x t ≤ cap a b y t at hh
  linarith

lemma capped_copula {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) :
    Copula (cappedCDF a b) := by
  have h0 (s : ℝ) (hs : 0 ≤ s) : cap a b 0 s = 0 := by
    unfold cap profile
    rw [min_eq_left (le_min hs (hb.trans (le_max_right _ _)))]
  have h1 (s : ℝ) (hs : s ≤ 1) : cap a b 1 s = s := by
    have hp : s ≤ profile a b (1+s) := by
      apply le_max_of_le_left
      unfold rising
      nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hs)]
    simp [cap, min_eq_left hp, min_eq_right hs]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    change cap a b 0 x.val = 0 ∧ cap a b x.val 0 = 0
    exact ⟨h0 _ x.property.1, (cap_comm _ _ _ _).trans (h0 _ x.property.1)⟩
  · intro x
    change cap a b 1 x.val = x.val ∧ cap a b x.val 1 = x.val
    exact ⟨h1 _ x.property.2, (cap_comm _ _ _ _).trans (h1 _ x.property.2)⟩
  · intro x y s t hxy hst
    exact cap_rectangle ha ha1 hxy hst

noncomputable def slope (p : ℝ) : ℝ := (2 : ℝ) ^ (p⁻¹-1)

lemma slope_pos (p : ℝ) : 0 < slope p := Real.rpow_pos_of_pos (by norm_num) _

lemma slope_gt_half {p : ℝ} (hp : 0 < p) : 1/2 < slope p := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (show -1 < p⁻¹-1 by linarith [inv_pos.mpr hp])
  simpa [slope, Real.rpow_neg_one] using h

lemma slope_le_one {p : ℝ} (hp : 1 ≤ p) : slope p ≤ 1 := by
  have h : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  unfold slope
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

lemma two_slope (p : ℝ) : 2 * slope p = (2 : ℝ) ^ p⁻¹ := by
  calc
    2 * slope p = (2 : ℝ)^(1 : ℝ) * (2 : ℝ)^(p⁻¹-1) := by rw [Real.rpow_one, slope]
    _ = _ := by rw [← Real.rpow_add (by norm_num), show 1+(p⁻¹-1)=p⁻¹ by ring]

lemma scaled_sum_le_lp {p s t : ℝ} (hp : 1 ≤ p) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    slope p * (s+t) ≤ (s^p+t^p)^p⁻¹ := by
  have hp0 : 0 < p := by linarith
  have ha := (slope_pos p).le
  have hsum : 0 ≤ s^p+t^p := by positivity
  apply (Real.rpow_le_rpow_iff (by positivity) (Real.rpow_nonneg hsum _) hp0).mp
  rw [Real.mul_rpow ha (add_nonneg hs ht), Real.rpow_inv_rpow hsum hp0.ne']
  have hcoeff : slope p ^ p = (2 : ℝ) ^ (1-p) := by
    rw [slope, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp [hp0.ne']
  rw [hcoeff]
  let S : ℝ≥0 := ⟨s,hs⟩
  let T : ℝ≥0 := ⟨t,ht⟩
  have hmean : (s+t)^p ≤ (2 : ℝ)^(p-1)*(s^p+t^p) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow S T hp
  calc
    _ ≤ (2 : ℝ)^(1-p)*((2 : ℝ)^(p-1)*(s^p+t^p)) :=
      mul_le_mul_of_nonneg_left hmean (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add (by norm_num), show 1-p+(p-1)=0 by ring,
      Real.rpow_zero, one_mul]

lemma component_le_lp {p s t : ℝ} (hp : 0 < p) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s ≤ (s^p+t^p)^p⁻¹ := by
  calc
    s = (s^p)^p⁻¹ := (Real.rpow_rpow_inv hs hp.ne').symm
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hs _) (le_add_of_nonneg_right (Real.rpow_nonneg ht _))
      (inv_nonneg.mpr hp.le)

lemma capped_lip {p b : ℝ} (hp : 1 ≤ p) : Lip p (cappedCDF (slope p) b) := by
  intro x y
  have hp0 : 0 < p := by linarith
  let s := |x.1.val-y.1.val|
  let t := |x.2.val-y.2.val|
  have hs : 0 ≤ s := abs_nonneg _
  have ht : 0 ≤ t := abs_nonneg _
  have hfst : s ≤ lp p x y := component_le_lp hp0 hs ht
  have hsnd : t ≤ lp p x y := by
    simpa [OMA.S_arxiv_2602_06918.lp, s, t, add_comm] using component_le_lp hp0 ht hs
  have hprof : |profile (slope p) b (x.1.val+x.2.val) -
      profile (slope p) b (y.1.val+y.2.val)| ≤ lp p x y := by
    refine (profile_abs_le (slope_pos p).le _ _).trans ?_
    calc
      _ ≤ slope p * (s+t) := mul_le_mul_of_nonneg_left (by
        rw [show x.1.val+x.2.val-(y.1.val+y.2.val) =
          (x.1.val-y.1.val)+(x.2.val-y.2.val) by ring]
        exact abs_add_le _ _) (slope_pos p).le
      _ ≤ _ := scaled_sum_le_lp hp hs ht
  change |cap (slope p) b x.1.val x.2.val - cap (slope p) b y.1.val y.2.val| ≤ lp p x y
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le hfst
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le hsnd hprof)))

noncomputable def anchor : Square := diagonal (unit (3/4) (by norm_num) (by norm_num))

lemma lp_anchor {q : ℝ} (hq : 0 < q) :
    lp q (diagonal right) anchor = (2 : ℝ)^q⁻¹ * (1/4) := by
  change ((|(1 : ℝ)-3/4|^q + |(1 : ℝ)-3/4|^q))^q⁻¹ = _
  rw [show |(1 : ℝ)-3/4|=1/4 by norm_num, ← two_mul,
    Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _),
    Real.rpow_rpow_inv (by norm_num : (0 : ℝ) ≤ 1/4) hq.ne']

lemma capped_anchor {p b : ℝ} (hp : 1 ≤ p) (hb : b ≤ 1/2) :
    cappedCDF (slope p) b anchor = 1-slope p/2 := by
  have ha := slope_le_one hp
  have hg := slope_gt_half (lt_of_lt_of_le zero_lt_one hp)
  change cap (slope p) b (3/4) (3/4) = _
  rw [cap, profile, rising, show (3/4 : ℝ)+(3/4)-2 = -(1/2) by norm_num]
  have h₁ : b ≤ 1 + slope p * (-(1/2)) := by linarith
  have h₂ : 1 + slope p * (-(1/2)) ≤ 3/4 := by linarith
  rw [max_eq_left h₁, min_eq_right h₂, min_eq_right h₂]
  ring

/-- A shared diagonal equality makes every member sharp at the given exponent. -/
def lipFiber (p : ℝ) : Set CDF :=
  {F | Copula F ∧ Lip p F ∧ F anchor = 1-slope p/2}

lemma closed_lipFiber (p : ℝ) : IsClosed (lipFiber p) := by
  change IsClosed ({F : CDF | Copula F} ∩
    ({F : CDF | ∀ x y, |F x-F y| ≤ lp p x y} ∩ {F : CDF | F anchor = 1-slope p/2}))
  exact closed_copula.inter
    ((closedForall fun x => closedForall fun y => isClosed_le
      ((continuous_eval_const x).sub (continuous_eval_const y)).abs continuous_const).inter
      (isClosed_eq (continuous_eval_const anchor) continuous_const))

lemma convex_lipFiber (p : ℝ) : Convex ℝ (lipFiber p) := by
  intro F hF G hG a b ha hb hab
  change Copula F ∧ Lip p F ∧ F anchor = 1-slope p/2 at hF
  change Copula G ∧ Lip p G ∧ G anchor = 1-slope p/2 at hG
  refine ⟨convex_copula hF.1 hG.1 ha hb hab, ?_, ?_⟩
  · intro x y
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [show a*F x+b*G x-(a*F y+b*G y)=a*(F x-F y)+b*(G x-G y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc
      _ ≤ a*lp p x y+b*lp p x y :=
        add_le_add (mul_le_mul_of_nonneg_left (hF.2.1 x y) ha)
          (mul_le_mul_of_nonneg_left (hG.2.1 x y) hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, hF.2.2, hG.2.2]
    rw [← add_mul, hab, one_mul]

lemma lipFiber_sharp {p : ℝ} (hp : 1 ≤ p) : lipFiber p ⊆ sharpClass p := by
  intro F hF
  change Copula F ∧ Lip p F ∧ F anchor = 1-slope p/2 at hF
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hcorner : F (diagonal right) = 1 := (hF.1.2.1 right).1
  have hdis : |F (diagonal right)-F anchor| = slope p/2 := by
    rw [hcorner, hF.2.2, show (1 : ℝ)-(1-slope p/2)=slope p/2 by ring,
      abs_of_nonneg (by positivity [slope_pos p])]
  refine ⟨hF.1, hF.2.1, ?_, ?_⟩
  · intro q hq h
    have hq0 : 0 < q := hp0.trans hq
    have hb := h (diagonal right) anchor
    rw [hdis, lp_anchor hq0] at hb
    have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (inv_strictAnti₀ hp0 hq)
    have hpval := two_slope p
    linarith
  · intro h
    have hb := h (diagonal right) anchor
    rw [hdis] at hb
    change slope p/2 ≤ max |(1 : ℝ)-3/4| |(1 : ℝ)-3/4| at hb
    norm_num at hb
    linarith [slope_gt_half hp0]

noncomputable def smallRegion (p : ℝ) : ℝ := (2*slope p-1)/(4*slope p)
noncomputable def cornerHeight (p : ℝ) (n : ℕ) : ℝ := smallRegion p * (1/2 : ℝ)^(n+1)

lemma smallRegion_pos {p : ℝ} (hp : 1 ≤ p) : 0 < smallRegion p := by
  have h := slope_gt_half (lt_of_lt_of_le zero_lt_one hp)
  unfold smallRegion
  exact div_pos (by linarith) (by positivity [slope_pos p])

lemma smallRegion_le {p : ℝ} (hp : 1 ≤ p) : smallRegion p ≤ 1/4 := by
  unfold smallRegion
  rw [div_le_iff₀ (by positivity [slope_pos p])]
  nlinarith [slope_le_one hp]

lemma height_pos {p : ℝ} (hp : 1 ≤ p) (n : ℕ) : 0 < cornerHeight p n := by
  unfold cornerHeight
  positivity [smallRegion_pos hp]

lemma height_le_half {p : ℝ} (hp : 1 ≤ p) (n : ℕ) : cornerHeight p n ≤ smallRegion p/2 := by
  unfold cornerHeight
  rw [pow_succ, ← mul_assoc]
  have hn : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hn (smallRegion_pos hp).le]

lemma height_succ (p : ℝ) (n : ℕ) : cornerHeight p (n+1) = cornerHeight p n/2 := by
  unfold cornerHeight
  rw [pow_succ]
  ring

lemma height_anti {p : ℝ} (hp : 1 ≤ p) : Antitone (cornerHeight p) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [height_succ]
  linarith [height_pos hp n]

lemma capped_small_diag {p b u : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b)
    (hu0 : 0 ≤ u) (hu1 : u ≤ smallRegion p) :
    cappedCDF (slope p) b (diagonal (unit u hu0 (hu1.trans ((smallRegion_le hp).trans (by norm_num))))) =
      min u b := by
  have he : rising (slope p) (smallRegion p+smallRegion p) = (1-2*slope p)/2 := by
    unfold rising smallRegion
    field_simp [(slope_pos p).ne']
    ring
  have hm : rising (slope p) (u+u) ≤ rising (slope p) (smallRegion p+smallRegion p) := by
    unfold rising
    nlinarith [mul_nonneg (slope_pos p).le (sub_nonneg.mpr hu1)]
  have hz : rising (slope p) (u+u) ≤ b := by
    linarith [slope_gt_half (lt_of_lt_of_le zero_lt_one hp)]
  change min u (min u (max (rising (slope p) (u+u)) b)) = min u b
  rw [max_eq_right hz, ← min_assoc, min_self]

lemma cap_family_independent {p : ℝ} (hp : 1 ≤ p) :
    LinearIndependent ℝ (fun n => cappedCDF (slope p) (cornerHeight p n)) := by
  let b := cornerHeight p
  let uL (n : ℕ) := 3*b n/4
  let uC (n : ℕ) := b n
  let uR (n : ℕ) := 5*b n/4
  have hb (n : ℕ) : 0 ≤ b n := (height_pos hp n).le
  have hmax (n : ℕ) : uR n ≤ smallRegion p := by
    dsimp [uR, b]
    linarith [height_le_half hp n, smallRegion_pos hp]
  have hl (n : ℕ) : uL n ≤ uR n := by
    dsimp [uL, uR]
    linarith [hb n]
  have hc (n : ℕ) : uC n ≤ uR n := by
    dsimp [uC, uR]
    linarith [hb n]
  let ev (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ smallRegion p) :=
    evalLinear (diagonal (unit u h0 (h1.trans ((smallRegion_le hp).trans (by norm_num)))))
  let test (n : ℕ) :=
    ev (uL n) (by dsimp [uL]; positivity [hb n]) ((hl n).trans (hmax n)) +
    ev (uR n) (by dsimp [uR]; positivity [hb n]) (hmax n) -
    (2 : ℝ) • ev (uC n) (hb n) ((hc n).trans (hmax n))
  have hev (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ smallRegion p) (m : ℕ) :
      ev u h0 h1 (cappedCDF (slope p) (b m)) = min u (b m) :=
    capped_small_diag hp (hb m) h0 h1
  have htest (n m : ℕ) : test n (cappedCDF (slope p) (b m)) =
      min (uL n) (b m) + min (uR n) (b m) - 2 * min (uC n) (b m) := by
    simp only [test, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hev]
  apply independent_of_tests _ test
  · intro n
    rw [htest n n]
    rw [min_eq_left (show uL n ≤ b n by dsimp [uL]; linarith [hb n]), min_eq_right (hc n),
      show uC n = b n from rfl, min_self]
    dsimp [uL]
    linarith [height_pos hp n]
  · intro n m hnm
    rw [htest n m]
    rcases lt_or_gt_of_ne hnm with hm | hm
    · have hh : b n ≤ b m / 2 := by
        simpa only [b, height_succ] using height_anti hp (Nat.succ_le_of_lt hm)
      have hmr : uR n ≤ b m := by dsimp [uR]; linarith [hb n, hb m]
      rw [min_eq_left ((hl n).trans hmr), min_eq_left hmr, min_eq_left ((hc n).trans hmr)]
      dsimp [uL, uC, uR]
      ring
    · have hh : b m ≤ b n / 2 := by
        simpa only [b, height_succ] using height_anti hp (Nat.succ_le_of_lt hm)
      have hml : b m ≤ uL n := by dsimp [uL]; linarith [hb n]
      have hmc : b m ≤ uC n := by dsimp [uC]; linarith [hb n]
      rw [min_eq_right hml, min_eq_right (hml.trans (hl n)), min_eq_right hmc]
      ring

lemma sharp_spaceable {p : ℝ} (hp : 1 ≤ p) : Spaceable (sharpClass p) := by
  refine ⟨lipFiber p, closed_lipFiber p, convex_lipFiber p, lipFiber_sharp hp,
    fun n => cappedCDF (slope p) (cornerHeight p n), cap_family_independent hp, ?_⟩
  intro n
  exact ⟨capped_copula (slope_pos p).le (slope_le_one hp) (height_pos hp n).le,
    capped_lip hp, capped_anchor hp (by linarith [height_le_half hp n, smallRegion_le hp])⟩

lemma clip_mono (l : ℝ) {w : ℝ} (hw : 0 ≤ w) : Monotone (clip l w) := by
  intro x y h
  change min 1 (max 0 ((x.val-l)/w)) ≤ min 1 (max 0 ((y.val-l)/w))
  exact min_le_min_left _ (max_le_max_left _
    (div_le_div_of_nonneg_right (sub_le_sub_right (show x.val ≤ y.val from h) l) hw))

lemma clip_zero {l w : ℝ} {x : UnitI} (hw : 0 ≤ w) (hx : x.val ≤ l) :
    clip l w x = left := by
  apply Subtype.ext
  change min 1 (max 0 ((x.val-l)/w)) = 0
  simp [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hw)]

lemma clip_one {l w : ℝ} {x : UnitI} (hw : 0 < w) (hx : l+w ≤ x.val) :
    clip l w x = right := by
  apply Subtype.ext
  change min 1 (max 0 ((x.val-l)/w)) = 1
  have h : 1 ≤ (x.val-l)/w := (le_div_iff₀ hw).2 (by linarith)
  exact min_eq_left (h.trans (le_max_right _ _))

lemma clip_val_linear {l w : ℝ} {x : UnitI} (hw : 0 < w) (hx : l ≤ x.val)
    (hy : x.val ≤ l+w) : (clip l w x).val = (x.val-l)/w := by
  change min 1 (max 0 ((x.val-l)/w)) = _
  rw [max_eq_right (div_nonneg (sub_nonneg.mpr hx) hw.le)]
  exact min_eq_right ((div_le_iff₀ hw).2 (by linarith))

lemma clip_margin {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) (x : UnitI) :
    r*(low r x).val + (1-2*r)*(mid r x).val + r*(high r x).val = x.val := by
  have hm : 0 < 1-2*r := by linarith
  change r*(clip 0 r x).val+(1-2*r)*(clip r (1-2*r) x).val+
    r*(clip (1-r) r x).val = x.val
  by_cases hx : x.val ≤ r
  · rw [clip_val_linear hr x.property.1 (by linarith), clip_zero hm.le hx,
      clip_zero hr.le (by linarith : x.val ≤ 1-r)]
    change r*((x.val-0)/r)+(1-2*r)*0+r*0 = x.val
    field_simp [hr.ne']
    ring
  · by_cases hy : x.val ≤ 1-r
    · rw [clip_one (l := 0) (x := x) hr (by linarith), clip_val_linear hm (le_of_not_ge hx) (by linarith),
        clip_zero hr.le hy]
      change r*1+(1-2*r)*((x.val-r)/(1-2*r))+r*0 = x.val
      rw [mul_div_cancel₀ _ hm.ne']
      ring
    · rw [clip_one (l := 0) (x := x) hr (by linarith),
        clip_one (l := r) (x := x) hm (by linarith),
        clip_val_linear hr (le_of_not_ge hy) (by linarith [x.property.2])]
      change r*1+(1-2*r)*1+r*((x.val-(1-r))/r) = x.val
      field_simp [hr.ne']
      ring

def rectOrdered (x y : Square) : Prop := x.1 ≤ y.1 ∧ x.2 ≤ y.2

lemma mass_nonneg {F : CDF} (hF : Copula F) {x y : Square} (h : rectOrdered x y) :
    0 ≤ rectangleMass x y F := by
  change 0 ≤ F y+F x-F (x.1,y.2)-F (y.1,x.2)
  linarith [hF.2.2 x.1 y.1 x.2 y.2 h.1 h.2]

noncomputable def weight (r a : ℝ) (i : Fin 5) : ℝ :=
  (![r-a,a,1-2*r,a,r-a] : Fin 5 → ℝ) i

noncomputable def move (r : ℝ) (i : Fin 5) (x : Square) : Square :=
  (![(low r x.1,low r x.2),(low r x.1,high r x.2),(mid r x.1,mid r x.2),
      (high r x.1,low r x.2),(high r x.1,high r x.2)] : Fin 5 → Square) i

lemma move_ordered {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) {x y : Square}
    (h : rectOrdered x y) (i : Fin 5) : rectOrdered (move r i x) (move r i y) := by
  have hm : 0 ≤ 1-2*r := by linarith
  fin_cases i <;> simp only [move, rectOrdered] <;>
    exact ⟨clip_mono _ (by first | exact hr.le | exact hm) h.1,
      clip_mono _ (by first | exact hr.le | exact hm) h.2⟩

lemma weight_nonneg {r a : ℝ} (hr' : r < 1/2) (ha : 0 ≤ a) (har : a ≤ r)
    (i : Fin 5) : 0 ≤ weight r a i := by
  fin_cases i <;> simp [weight] <;> linarith

lemma transform_mass (r a : ℝ) (F : CDF) (x y : Square) :
    rectangleMass x y (transform r a F) =
      ∑ i : Fin 5, weight r a i * rectangleMass (move r i x) (move r i y) F := by
  simp [rectangleMass, transform, weight, move, Fin.sum_univ_succ]
  ring

lemma transform_copula {r a : ℝ} (hr : 0 < r) (hr' : r < 1/2) (ha : 0 ≤ a)
    (har : a ≤ r) {F : CDF} (hF : Copula F) : Copula (transform r a F) := by
  have hm : 0 < 1-2*r := by linarith
  have hl : low r left = left := clip_zero hr.le (by rfl)
  have hml : mid r left = left := clip_zero hm.le hr.le
  have hhl : high r left = left := clip_zero hr.le (by change (0 : ℝ) ≤ 1-r; linarith)
  have hR : low r right = right := clip_one hr (by change 0+r ≤ (1 : ℝ); linarith)
  have hmR : mid r right = right := clip_one hm (by change r+(1-2*r) ≤ (1 : ℝ); linarith)
  have hhR : high r right = right := clip_one hr (by change 1-r+r ≤ (1 : ℝ); linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp [transform, hl, hml, hhl, fun z => (hF.1 z).1, fun z => (hF.1 z).2]
  · intro x
    simp only [transform, ContinuousMap.coe_mk, hR, hmR, hhR,
      fun z => (hF.2.1 z).1, fun z => (hF.2.1 z).2]
    constructor <;> linarith [clip_margin hr hr' x]
  · intro x y s t hxy hst
    have hmass : 0 ≤ rectangleMass (x,s) (y,t) (transform r a F) := by
      rw [transform_mass]
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (weight_nonneg hr' ha har i) (mass_nonneg hF (move_ordered hr hr' ⟨hxy,hst⟩ i))
    change 0 ≤ (transform r a F) (y,t) + (transform r a F) (x,s) -
      (transform r a F) (x,t) - (transform r a F) (y,s) at hmass
    linarith

lemma transform_contract_bound {r : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    {F G : CDF} (hF : Copula F) (hG : Copula G) :
    ‖transform r (r/2) F - transform r (r/2) G‖ ≤ (1-r/2)*‖F-G‖ := by
  have hw : 0 ≤ r/2 := by positivity
  have hm : 0 ≤ 1-2*r := by linarith
  apply (ContinuousMap.norm_le _ (mul_nonneg (by linarith) (norm_nonneg _))).2
  intro x
  let d : Square → ℝ := fun z => F z-G z
  let z0 := (low r x.1,low r x.2)
  let z1 := (low r x.1,high r x.2)
  let z2 := (mid r x.1,mid r x.2)
  let z3 := (high r x.1,low r x.2)
  let z4 := (high r x.1,high r x.2)
  have hn (z : Square) : |d z| ≤ ‖F-G‖ := (F-G).norm_coe_le_norm z
  -- On one side the lower-left cell sees a fixed margin, and on the other
  -- side the upper-right cell sees a fixed zero boundary.
  have hz : d z0 = 0 ∨ d z4 = 0 := by
    by_cases h : x.1.val ≤ r
    · right
      have hlow : high r x.1 = left := clip_zero hr.le (by linarith)
      simp only [d, z4, hlow, (hF.1 _).1, (hG.1 _).1, sub_zero]
    · left
      have hhigh : low r x.1 = right := clip_one hr (by linarith)
      simp only [d, z0, hhigh, (hF.2.1 _).1, (hG.2.1 _).1, sub_self]
  rw [Real.norm_eq_abs]
  have hsplit : (transform r (r/2) F - transform r (r/2) G) x =
      r/2*d z0 + r/2*d z1 + (1-2*r)*d z2 + r/2*d z3 + r/2*d z4 := by
    simp [transform, d, z0, z1, z2, z3, z4]
    ring
  rw [hsplit]
  have hadd (a b c d e : ℝ) : |a+b+c+d+e| ≤ |a|+|b|+|c|+|d|+|e| :=
    calc
      _ ≤ |a+b+c+d|+|e| := abs_add_le _ _
      _ ≤ |a+b+c|+|d|+|e| := add_le_add_left (abs_add_le _ _) _
      _ ≤ |a+b|+|c|+|d|+|e| := add_le_add_left (add_le_add_left (abs_add_le _ _) _) _
      _ ≤ _ := add_le_add_left (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) _
  refine (hadd _ _ _ _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg hw, abs_of_nonneg hm]
  rcases hz with h | h
  · rw [h, abs_zero, mul_zero]
    linarith [mul_le_mul_of_nonneg_left (hn z1) hw, mul_le_mul_of_nonneg_left (hn z2) hm,
      mul_le_mul_of_nonneg_left (hn z3) hw, mul_le_mul_of_nonneg_left (hn z4) hw]
  · rw [h, abs_zero, mul_zero]
    linarith [mul_le_mul_of_nonneg_left (hn z0) hw, mul_le_mul_of_nonneg_left (hn z1) hw,
      mul_le_mul_of_nonneg_left (hn z2) hm, mul_le_mul_of_nonneg_left (hn z3) hw]

lemma invariant_exists {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) :
    ∃ F : CDF, Copula F ∧ transform r (r/2) F = F := by
  let D : Set CDF := {F | Copula F}
  let _ : CompleteSpace D := closed_copula.isComplete.completeSpace_coe
  let T (F : D) : D := ⟨transform r (r/2) F.val,
    transform_copula hr hr' (by positivity) (by linarith) F.property⟩
  let k : ℝ≥0 := ⟨1-r/2, by linarith⟩
  have hk : k < 1 := by change 1-r/2 < 1; linarith
  have hT : ContractingWith k T := by
    refine ⟨hk, LipschitzWith.of_dist_le_mul fun F G => ?_⟩
    change dist (transform r (r/2) F.val) (transform r (r/2) G.val) ≤
      (1-r/2)*dist F.val G.val
    rw [dist_eq_norm, dist_eq_norm]
    exact transform_contract_bound hr hr' F.property G.property
  let initial : D := ⟨cappedCDF 1 0, capped_copula (by norm_num) le_rfl (by norm_num)⟩
  obtain ⟨F, hF, _, _⟩ := hT.exists_fixedPoint initial (edist_ne_top _ _)
  exact ⟨F.val, F.property, congrArg Subtype.val hF⟩

/-- Inequalities on rectangle masses define a closed, convex fiber of the support. -/
def massBand (F₀ : CDF) : Set CDF :=
  {F | Copula F ∧ ∀ x y, rectOrdered x y →
    (1/2)*rectangleMass x y F₀ ≤ rectangleMass x y F ∧
    rectangleMass x y F ≤ (3/2)*rectangleMass x y F₀}

lemma continuous_mass (x y : Square) : Continuous (rectangleMass x y) :=
  ((((continuous_eval_const y).add (continuous_eval_const x)).sub
    (continuous_eval_const (x.1,y.2))).sub (continuous_eval_const (y.1,x.2)))

lemma closed_massBand (F₀ : CDF) : IsClosed (massBand F₀) := by
  refine closed_copula.inter (closedForall fun x => closedForall fun y =>
    closedForall fun (_ : rectOrdered x y) => ?_)
  exact (isClosed_le continuous_const (continuous_mass x y)).inter
    (isClosed_le (continuous_mass x y) continuous_const)

lemma convex_massBand (F₀ : CDF) : Convex ℝ (massBand F₀) := by
  intro F hF G hG a b ha hb hab
  refine ⟨convex_copula hF.1 hG.1 ha hb hab, ?_⟩
  intro x y hxy
  obtain ⟨hFL,hFU⟩ := hF.2 x y hxy
  obtain ⟨hGL,hGU⟩ := hG.2 x y hxy
  have combine (c : ℝ) : a*c+b*c = c := by rw [← add_mul, hab, one_mul]
  simp only [map_add, map_smul, smul_eq_mul]
  constructor
  · rw [← combine ((1/2)*rectangleMass x y F₀)]
    exact add_le_add (mul_le_mul_of_nonneg_left hFL ha) (mul_le_mul_of_nonneg_left hGL hb)
  · rw [← combine ((3/2)*rectangleMass x y F₀)]
    exact add_le_add (mul_le_mul_of_nonneg_left hFU ha) (mul_le_mul_of_nonneg_left hGU hb)

lemma massBand_support {F₀ F : CDF} (hF : F ∈ massBand F₀) :
    copulaSupport F = copulaSupport F₀ := by
  ext x
  constructor <;> intro hx t ht
  all_goals
    have h (z : UnitI) : lower z t ht ≤ upper z t ht := by
      change max 0 (z.val-t) ≤ min 1 (z.val+t)
      have hz0 : 0 ≤ z.val := z.property.1
      have hz1 : z.val ≤ 1 := z.property.2
      exact le_min (max_le zero_le_one (by linarith))
        (max_le (by linarith) (by linarith))
    obtain ⟨hL,hU⟩ := hF.2 (lower x.1 t ht,lower x.2 t ht)
      (upper x.1 t ht,upper x.2 t ht) ⟨h x.1,h x.2⟩
    have hp := hx t ht
    linarith

lemma band_perturb {r : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    {F₀ : CDF} (hF₀ : Copula F₀) (hfix : transform r (r/2) F₀ = F₀) :
    transform r (r/4) F₀ ∈ massBand F₀ := by
  refine ⟨transform_copula hr hr' (by positivity) (by linarith) hF₀, ?_⟩
  intro x y hxy
  have hw (i : Fin 5) : (1/2)*weight r (r/2) i ≤ weight r (r/4) i ∧
      weight r (r/4) i ≤ (3/2)*weight r (r/2) i := by
    fin_cases i <;> simp [weight] <;> constructor <;> linarith
  have hm (i : Fin 5) : 0 ≤ rectangleMass (move r i x) (move r i y) F₀ :=
    mass_nonneg hF₀ (move_ordered hr hr' hxy i)
  have hbase := transform_mass r (r/2) F₀ x y
  rw [hfix] at hbase
  rw [hbase, transform_mass]
  simp only [Finset.mul_sum, ← mul_assoc]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i).1 (hm i),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i).2 (hm i)⟩

lemma band_invariant {r : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    {F₀ : CDF} (hfix : transform r (r/2) F₀ = F₀)
    {F : CDF} (hF : F ∈ massBand F₀) : transform r (r/2) F ∈ massBand F₀ := by
  refine ⟨transform_copula hr hr' (by positivity) (by linarith) hF.1, ?_⟩
  intro x y hxy
  have hsum (c : ℝ) :
      c*rectangleMass x y F₀ =
        ∑ i : Fin 5, weight r (r/2) i * (c*rectangleMass (move r i x) (move r i y) F₀) := by
    conv_lhs => rw [← hfix, transform_mass, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hw (i : Fin 5) : 0 ≤ weight r (r/2) i := weight_nonneg hr' (by positivity) (by linarith) i
  rw [hsum, hsum, transform_mass]
  exact ⟨Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hF.2 _ _ (move_ordered hr hr' hxy i)).1 (hw i),
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hF.2 _ _ (move_ordered hr hr' hxy i)).2 (hw i)⟩

noncomputable def corner {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) (k : ℕ) : Square :=
  diagonal (unit (r^k) (by positivity) (pow_le_one₀ hr.le (by linarith)))

lemma corner_zero {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) :
    corner hr hr' 0 = diagonal right := by
  unfold corner
  congr 1

lemma transform_corner {r a : ℝ} (hr : 0 < r) (hr' : r < 1/2) {F : CDF}
    (hF : Copula F) (k : ℕ) :
    transform r a F (corner hr hr' (k+1)) = (r-a)*F (corner hr hr' k) := by
  let u := (corner hr hr' (k+1)).1
  let v := (corner hr hr' k).1
  have hu : u.val ≤ r := by
    change r^(k+1) ≤ r
    rw [pow_succ]
    exact mul_le_of_le_one_left hr.le (pow_le_one₀ hr.le (by linarith))
  have hl : low r u = v := by
    apply Subtype.ext
    rw [clip_val_linear hr u.property.1 (by linarith)]
    change (r^(k+1)-0)/r = r^k
    rw [pow_succ, sub_zero, mul_div_cancel_right₀ _ hr.ne']
  have hm : mid r u = left := clip_zero (by linarith) hu
  have hh : high r u = left := clip_zero hr.le (by linarith)
  change transform r a F (u,u) = (r-a)*F (v,v)
  simp [transform, hl, hm, hh, fun z => (hF.1 z).1, fun z => (hF.1 z).2]

lemma invariant_corner {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) {F₀ : CDF}
    (hF₀ : Copula F₀) (hfix : transform r (r/2) F₀ = F₀) (k : ℕ) :
    F₀ (corner hr hr' k) = (r/2)^k := by
  induction k with
  | zero =>
    rw [corner_zero, pow_zero]
    exact (hF₀.2.1 right).1
  | succ k ih =>
    conv_lhs => rw [← hfix, transform_corner hr hr' hF₀, ih]
    rw [pow_succ]
    ring

noncomputable def variant (r : ℝ) (F₀ : CDF) (n : ℕ) : CDF :=
  (transform r (r/2))^[n] (transform r (r/4) F₀)

lemma variant_succ (r : ℝ) (F₀ : CDF) (n : ℕ) :
    variant r F₀ (n+1) = transform r (r/2) (variant r F₀ n) :=
  Function.iterate_succ_apply' _ _ _

lemma variant_band {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) {F₀ : CDF}
    (hF₀ : Copula F₀) (hfix : transform r (r/2) F₀ = F₀) (n : ℕ) :
    variant r F₀ n ∈ massBand F₀ := by
  induction n with
  | zero => exact band_perturb hr hr' hF₀ hfix
  | succ n ih => rw [variant_succ]; exact band_invariant hr hr' hfix ih

/-- A single change of weights affects the normalized corner mass at its own depth. -/
lemma variant_corner {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) {F₀ : CDF}
    (hF₀ : Copula F₀) (hfix : transform r (r/2) F₀ = F₀) (n k : ℕ) :
    variant r F₀ n (corner hr hr' k) =
      (if k ≤ n then (1 : ℝ) else 3/2)*(r/2)^k := by
  have hzero (n : ℕ) : variant r F₀ n (corner hr hr' 0) = 1 := by
    rw [corner_zero]
    exact ((variant_band hr hr' hF₀ hfix n).1.2.1 right).1
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simpa using hzero 0
    | succ k =>
      change transform r (r/4) F₀ (corner hr hr' (k+1)) = _
      rw [transform_corner hr hr' hF₀, invariant_corner hr hr' hF₀ hfix, pow_succ]
      split
      · omega
      · ring
  | succ n ih =>
    cases k with
    | zero => simpa using hzero (n+1)
    | succ k =>
      rw [variant_succ, transform_corner hr hr' (variant_band hr hr' hF₀ hfix n).1,
        ih, pow_succ]
      simp only [Nat.succ_le_succ_iff]
      ring

lemma variant_independent {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) {F₀ : CDF}
    (hF₀ : Copula F₀) (hfix : transform r (r/2) F₀ = F₀) :
    LinearIndependent ℝ (variant r F₀) := by
  let test (n : ℕ) := ((r/2)^(n+1))⁻¹ • evalLinear (corner hr hr' (n+1)) -
    ((r/2)^n)⁻¹ • evalLinear (corner hr hr' n)
  have htest (n m : ℕ) :
      test n (variant r F₀ m) =
        (if n+1 ≤ m then (1 : ℝ) else 3/2)-(if n ≤ m then (1 : ℝ) else 3/2) := by
    have hcancel (k : ℕ) (c : ℝ) : ((r/2)^k)⁻¹*(c*(r/2)^k) = c := by
      rw [mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ (by positivity : (r/2 : ℝ) ≠ 0)), mul_one]
    change ((r/2)^(n+1))⁻¹ * variant r F₀ m (corner hr hr' (n+1)) -
      ((r/2)^n)⁻¹ * variant r F₀ m (corner hr hr' n) = _
    rw [variant_corner hr hr' hF₀ hfix, variant_corner hr hr' hF₀ hfix, hcancel, hcancel]
  apply independent_of_tests _ test
  · intro n
    rw [htest]
    simp only [show ¬ n+1 ≤ n by omega, le_refl, if_false, if_true]
    norm_num
  · intro n m hnm
    rw [htest]
    by_cases h : n < m
    · simp [h, h.le]
    · have h' : m < n := lt_of_le_of_ne (le_of_not_gt h) hnm
      simp [not_le.mpr h', not_le.mpr (h'.trans (Nat.lt_succ_self n))]

lemma dimension_spaceable {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) :
    ∃ F₀ : CDF, Copula F₀ ∧ transform r (r/2) F₀ = F₀ ∧
      Spaceable {F | Copula F ∧ dimH (copulaSupport F) = dimH (copulaSupport F₀)} := by
  obtain ⟨F₀,hF₀,hfix⟩ := invariant_exists hr hr'
  refine ⟨F₀,hF₀,hfix,massBand F₀,closed_massBand _,convex_massBand _,?_,
    variant r F₀,variant_independent hr hr' hF₀ hfix,variant_band hr hr' hF₀ hfix⟩
  intro F hF
  exact ⟨hF.1, congrArg dimH (massBand_support hF)⟩

end OMA.X_arxiv_2602_06918

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06918.main := by
  exact ⟨fun _ hr hr' => OMA.X_arxiv_2602_06918.dimension_spaceable hr hr',
    fun _ hp => OMA.X_arxiv_2602_06918.sharp_spaceable hp⟩
