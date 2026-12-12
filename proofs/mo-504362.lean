import OMAStatements.S_mo_504362
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @kimihiro64
-- Source: https://mathoverflow.net/questions/504362
-- For each input, a large value somewhere on the unit interval forces
-- one of its low moments to be substantial. If two such moments have
-- indices i,j, their contribution to convolution moment i+j can cancel.
-- Any substantial cancellation forces a new pair of smaller total degree.
-- The explicit iteration in the statement budgets the loss at each descent.

open MeasureTheory Set Filter
open scoped NNReal Topology Pointwise
noncomputable section
namespace OMA.S_mo_504362

-- Binomial identity and bounds for convolution moments.
section
def wt (f : ℝ → ℝ) (n : ℕ) (x : ℝ) := f x * x ^ n

def mom (f : ℝ → ℝ) (n : ℕ) := ∫ x, wt f n x

variable {L K : ℝ≥0} {f g : ℝ → ℝ}

theorem Admissible.zero (hf : Admissible L f) {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    f x = 0 := by
  by_contra h
  exact hx (hf.2.1 h)

theorem Admissible.wt_le (hf : Admissible L f) (n : ℕ) (x : ℝ) : |wt f n x| ≤ |f x| := by
  unfold wt
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1 n)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
  · simp [hf.zero hx]

theorem Admissible.wtInt (hf : Admissible L f) (n : ℕ) : Integrable (wt f n) := by
  refine hf.1.abs.mono' (hf.1.aestronglyMeasurable.mul (by fun_prop :
    AEStronglyMeasurable (fun x : ℝ => x ^ n) volume)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hf.wt_le n x

theorem Admissible.bound (hf : Admissible L f) (n : ℕ) : |mom f n| ≤ 1 := by
  unfold mom
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← hf.2.2.2.1]
  exact integral_mono (hf.wtInt n).norm hf.1.abs (fun x => by
    rw [Real.norm_eq_abs]
    exact hf.wt_le n x)

abbrev prodMap := ContinuousLinearMap.mul ℝ ℝ

theorem convInt (hf : Integrable f) (hg : Integrable g) :
    Integrable (convolution f g prodMap volume) :=
  (Integrable.convolution_integrand prodMap hf hg).integral_prod_left

theorem convBound (hf : Admissible L f) (hg : Admissible K g) (n : ℕ) :
    |mom (convolution f g prodMap volume) n| ≤ mass f g * 2 ^ n := by
  let c := convolution f g prodMap volume
  have hc : Integrable c := convInt hf.1 hg.1
  have hw (x : ℝ) : |wt c n x| ≤ |c x| * 2 ^ n := by
    unfold wt
    by_cases h : c x = 0
    · simp [h]
    rw [abs_mul, abs_pow]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply pow_le_pow_left₀ (abs_nonneg _)
    have hs : x ∈ Function.support f + Function.support g :=
      (support_convolution_subset (f := f) (g := g) (L := prodMap) (μ := volume)) h
    obtain ⟨a,ha,b,hb,hx⟩ := hs
    have ha' := hf.2.1 ha
    have hb' := hg.2.1 hb
    simp only [mem_Icc] at ha' hb'
    rw [abs_le]
    constructor <;> linarith
  have hi := hc.abs.mul_const ((2 : ℝ) ^ n)
  have hiw : Integrable (wt c n) :=
    hi.mono' (hc.aestronglyMeasurable.mul (by fun_prop :
      AEStronglyMeasurable (fun x : ℝ => x ^ n) volume))
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hw x)
  unfold mom
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  unfold mass
  rw [← integral_mul_const]
  exact integral_mono hiw.norm hi fun x => by rw [Real.norm_eq_abs]; exact hw x

theorem convMom (hf : Admissible L f) (hg : Admissible K g) (n : ℕ) :
    mom (convolution f g prodMap volume) n =
      ∑ i ∈ Finset.range (n+1), mom f i * mom g (n-i) * (n.choose i : ℝ) := by
  let A (i : ℕ) (z : ℝ × ℝ) :=
    wt f i z.2 * wt g (n-i) (z.1-z.2) * (n.choose i : ℝ)
  have hi (i : ℕ) : Integrable (A i) (volume.prod volume) :=
    (Integrable.convolution_integrand prodMap (hf.wtInt i) (hg.wtInt (n-i))).mul_const _
  have eq (z : ℝ × ℝ) : f z.2 * g (z.1-z.2) * z.1 ^ n =
      ∑ i ∈ Finset.range (n+1), A i z := by
    have e : z.1 ^ n = (z.2 + (z.1-z.2)) ^ n := by rw [add_sub_cancel]
    rw [e, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [A, wt]
    ring
  calc
    _ = ∫ z : ℝ × ℝ, ∑ i ∈ Finset.range (n+1), A i z ∂volume.prod volume := by
      rw [integral_prod _ (integrable_finsetSum _ fun i _ => hi i)]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        simp only [wt, convolution_def, prodMap, ContinuousLinearMap.mul_apply',
          ← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun y => eq (x,y))
    _ = ∑ i ∈ Finset.range (n+1), ∫ z, A i z ∂volume.prod volume :=
      integral_finsetSum _ fun i _ => hi i
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_prod _ (hi i)]
      simp only [A, integral_mul_const]
      change (∫ x, convolution (wt f i) (wt g (n-i)) prodMap volume x) *
        (n.choose i : ℝ) = _
      rw [integral_convolution prodMap (hf.wtInt i) (hg.wtInt (n-i))]
      rfl
end

-- A cancelling term gives a smaller pair of indices with controlled moments.
section
variable {L K : ℝ≥0} {f g : ℝ → ℝ}

theorem updateFacts (N : ℕ) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    0 < update N u ∧ update N u ≤ u := by
  unfold update
  have h : 1 ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by nlinarith)⟩

theorem iterFacts (N t : ℕ) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    0 < iterateBound N t u ∧ iterateBound N t u ≤ u := by
  induction t generalizing u with
  | zero => exact ⟨hu, le_rfl⟩
  | succ t ih =>
    obtain ⟨hp,hl⟩ := updateFacts N hu hu1
    obtain ⟨h₁,h₂⟩ := ih hp (hl.trans hu1)
    exact ⟨h₁, h₂.trans hl⟩

theorem isolate (hf : Admissible L f) (hg : Admissible K g)
    (i j N : ℕ) (hN : i+j ≤ N) {u : ℝ} (hu : 0 < u)
    (hfi : u ≤ |mom f i|) (hgj : u ≤ |mom g j|)
    (hsmall : ∀ r s : ℕ, r+s < i+j → update N u ≤ |mom f r| →
      update N u ≤ |mom g s| → False) : update N u ≤ mass f g := by
  let n := i+j
  let A (r : ℕ) := mom f r * mom g (n-r) * (n.choose r : ℝ)
  let B := update N u
  obtain ⟨hpos,hle⟩ := updateFacts N hu (hfi.trans (hf.bound i))
  have hm : i ∈ Finset.range (n+1) := Finset.mem_range.mpr (by unfold n; omega)
  have big : u ^ 2 ≤ |A i| := by
    have hp : 1 ≤ (n.choose i : ℝ) := by
      exact_mod_cast Nat.choose_pos (show i ≤ n by unfold n; omega)
    unfold A
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ n.choose i),
        show n - i = j by unfold n; omega, sq]
    exact (mul_le_mul hfi hgj hu.le (abs_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) hp)
  have small (r : ℕ) (hr : r ∈ (Finset.range (n+1)).erase i) :
      |A r| ≤ B * (n.choose r : ℝ) := by
    obtain ⟨hne,hr'⟩ := Finset.mem_erase.mp hr
    have hq := Finset.mem_range.mp hr'
    unfold A
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (n.choose r : ℝ) from Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rcases lt_or_gt_of_ne hne with h | h
    · have hx : |mom f r| < B := lt_of_not_ge fun hh =>
        hsmall r j (by omega) hh (hle.trans hgj)
      exact (mul_le_of_le_one_right (abs_nonneg _) (hg.bound _)).trans hx.le
    · have hx : |mom g (n-r)| < B := lt_of_not_ge fun hh =>
        hsmall i (n-r) (by unfold n; omega) (hle.trans hfi) hh
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf.bound _)).trans hx.le
  have p2 : (2 : ℝ)^n ≤ 2^N := pow_le_pow_right₀ (by norm_num) hN
  have sum : |∑ r ∈ (Finset.range (n+1)).erase i, A r| ≤ B * 2^N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum small).trans ?_)
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hpos.le
    have eq : (∑ r ∈ Finset.range (n+1), (n.choose r : ℝ)) = 2 ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [← eq] at p2
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)).trans p2
  by_contra! low
  have ct : |∑ r ∈ Finset.range (n+1), A r| ≤ B * 2^N := by
    have h := convBound hf hg n
    rw [convMom hf hg] at h
    exact h.trans (mul_le_mul low.le p2 (by positivity) hpos.le)
  have id := Finset.sum_erase_add (Finset.range (n+1)) A hm
  have tr := abs_sub (∑ r ∈ Finset.range (n+1), A r) (∑ r ∈ (Finset.range (n+1)).erase i, A r)
  have ht : |A i| ≤ B * 2^N + B * 2^N := by
    rw [← id, add_sub_cancel_left] at tr
    rw [← id] at ct
    exact tr.trans (add_le_add ct sum)
  have he : B * (4 * 2^N) = u^2 := div_mul_cancel₀ _ (by positivity)
  nlinarith [sq_pos_of_pos hu]

theorem descend (hf : Admissible L f) (hg : Admissible K g)
    (N k : ℕ) (hk : k ≤ N) (i j : ℕ) (hij : i+j ≤ k)
    {u : ℝ} (hu : 0 < u) (hfi : u ≤ |mom f i|) (hgj : u ≤ |mom g j|) :
    iterateBound N (k+1) u ≤ mass f g := by
  induction k generalizing i j u with
  | zero =>
    exact isolate hf hg i j N (by omega) hu hfi hgj (by intros; omega)
  | succ k ih =>
    have hu1 := hfi.trans (hf.bound i)
    obtain ⟨hp,hl⟩ := updateFacts N hu hu1
    have ht := (iterFacts N (k+1) hp (hl.trans hu1)).2
    by_contra! h
    have h' : mass f g < iterateBound N (k+1) (update N u) := h
    refine (h'.trans_le ht).not_ge (isolate hf hg i j N (by omega) hu hfi hgj ?_)
    intro r s hrs hr hs
    exact h'.not_ge (ih (by omega) r s (by omega) hp hr hs)
end

-- Polynomial localization and control by the first few moments.
section
variable {L : ℝ≥0} {f : ℝ → ℝ} {y : ℝ}

def bump (y x : ℝ) := 1 - (x-y)^2

def packet (f : ℝ → ℝ) (y : ℝ) (i d : ℕ) (x : ℝ) := wt f i x * bump y x ^ d

theorem bumpRange (hy : y ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ bump y x ∧ bump y x ≤ 1 := by
  have ha : -1 ≤ x-y := by linarith [hx.1,hy.2]
  have hb : x-y ≤ 1 := by linarith [hx.2,hy.1]
  unfold bump
  constructor <;> nlinarith [sq_nonneg (x-y)]

theorem packInt (hf : Admissible L f) (hy : y ∈ Icc (0 : ℝ) 1) (i d : ℕ) :
    Integrable (packet f y i d) := by
  refine (hf.wtInt i).abs.mono' ((hf.wtInt i).aestronglyMeasurable.mul
    (show AEStronglyMeasurable (fun x => bump y x ^ d) volume by unfold bump; fun_prop))
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  unfold packet
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · obtain ⟨h,h'⟩ := bumpRange hy hx
    rw [abs_mul, abs_of_nonneg (pow_nonneg h d)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h h')
  · simp [wt,hf.zero hx]

theorem packBound (hf : Admissible L f) (hy : y ∈ Icc (0 : ℝ) 1)
    (d i : ℕ) {u : ℝ} (hu : 0 < u)
    (hm : ∀ j ≤ i+2*d, |mom f j| < u) :
    |∫ x, packet f y i d x| < 4^d * u := by
  induction d generalizing i with
  | zero =>
    simpa [packet, mom] using hm i (by omega)
  | succ d ih =>
    let F := fun j => packet f y j d
    have hi (j : ℕ) : Integrable (F j) := packInt hf hy j d
    have eq : packet f y i (d+1) = fun x =>
        F i x * (1-y^2) + F (i+1) x * (2*y) - F (i+2) x := by
      funext x
      dsimp [F,packet,wt,bump]
      rw [pow_succ]
      ring
    have h₀ := ih i (fun j hj => hm j (by omega))
    have h₁ := ih (i+1) (fun j hj => hm j (by omega))
    have h₂ := ih (i+2) (fun j hj => hm j (by omega))
    have hy' : 0 ≤ 1-y^2 := by nlinarith [hy.1,hy.2]
    have h₃ : 0 ≤ 2*y := by linarith [hy.1]
    have hii : Integrable (fun x => F i x * (1-y^2) + F (i+1) x * (2*y)) :=
      ((hi i).mul_const (1-y^2)).add ((hi (i+1)).mul_const (2*y))
    rw [eq]
    simp only
    rw [integral_sub hii (hi (i+2)),
      integral_add ((hi i).mul_const _) ((hi (i+1)).mul_const _),
      integral_mul_const, integral_mul_const, pow_succ (4 : ℝ) d]
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    refine lt_of_le_of_lt (add_le_add_left (abs_add_le _ _) _) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hy', abs_of_nonneg h₃]
    dsimp [F]
    nlinarith [mul_nonneg (abs_nonneg (∫ x, packet f y i d x)) (sq_nonneg y),
      mul_nonneg (abs_nonneg (∫ x, packet f y (i+1) d x)) (sub_nonneg.mpr hy.2)]

theorem peak (hf : Admissible L f) :
    ∃ y ∈ Icc (0 : ℝ) 1, 1/2 ≤ |f y| := by
  by_contra! h
  have h₁ : (∫ x in Icc (0 : ℝ) 1, |f x|) = 1 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hf.zero hx, abs_zero])).trans hf.2.2.2.1
  have b := setIntegral_mono_on hf.1.abs.integrableOn
    (integrableOn_const (C := (1/2 : ℝ)) (isCompact_Icc.measure_lt_top (μ := volume)).ne)
    measurableSet_Icc (fun x hx => (h x hx).le)
  rw [h₁, setIntegral_const, Real.volume_real_Icc, smul_eq_mul] at b
  norm_num at b

theorem spill {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (d : ℕ) :
    (d : ℝ) * z * (1-z)^d ≤ 1 := by
  have k := one_add_mul_le_pow (a := z) (by linarith) d
  calc
    _ ≤ (1+z)^d * (1-z)^d := mul_le_mul_of_nonneg_right (by linarith)
        (pow_nonneg (by linarith) _)
    _ ≤ 1 := by
      rw [← mul_pow]
      apply pow_le_one₀ (mul_nonneg (by linarith) (by linarith))
      nlinarith [sq_nonneg z]
end

-- Detect a moment at a peak, then apply finite descent.
section
variable {L K : ℝ≥0} {f g : ℝ → ℝ}

theorem scaleBounds (L : ℝ≥0) :
    1 ≤ (scale L : ℝ) ∧ 32 * (L : ℝ)^2 ≤ (scale L : ℝ) := by
  unfold scale
  push_cast
  have hn := Nat.le_ceil (L : ℝ)
  have hp := L.coe_nonneg
  constructor <;> nlinarith

theorem localPoint (hf : Admissible L f) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1)
    (w : ℝ) (hw : |w| = 1) (hwy : 1/2 ≤ w * f y)
    (M : ℕ) (hm : 1 ≤ (M : ℝ)) (hl : 32*(L : ℝ)^2 ≤ M)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    1/4 * bump y x ^ (M^2) ≤ w * packet f y 0 (M^2) x + 1/(32*(M : ℝ)) := by
  have h := hf.2.2.1.dist_le_mul x hx y hy
  rw [Real.dist_eq, Real.dist_eq, ← one_mul |f x - f y|, ← hw, ← abs_mul] at h
  have low : 1/4 ≤ w * f x + (L : ℝ)^2 * (x-y)^2 := by
    nlinarith [neg_le_abs (w*(f x - f y)), sq_abs (x-y),
      sq_nonneg ((L : ℝ) * |x-y| - 1/2),
      show ((L : ℝ) * |x-y|)^2 = (L : ℝ)^2 * (x-y)^2 by rw [mul_pow,sq_abs]]
  obtain ⟨h0,h1⟩ := bumpRange hy hx
  have sp : (M : ℝ)^2 * (x-y)^2 * bump y x ^ (M^2) ≤ 1 := by
    have hsp := spill (sq_nonneg (x-y)) (by unfold bump at h0; linarith) (M^2)
    push_cast at hsp
    exact hsp
  have hm' : 0 < (M : ℝ) := by linarith
  have er : (L : ℝ)^2 * (x-y)^2 * bump y x ^ (M^2) ≤ 1/(32*(M : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (32 * (L : ℝ)^2) * (M : ℝ) * (x-y)^2 * bump y x ^ (M^2) := by ring
      _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show 32 * (L : ℝ)^2 * (M : ℝ) ≤ (M : ℝ)^2 by
          rw [sq (M : ℝ)]; exact mul_le_mul_of_nonneg_right hl hm'.le)
        (sq_nonneg _)) (pow_nonneg h0 _)) sp
  simp only [packet, wt, pow_zero, mul_one]
  linarith [mul_le_mul_of_nonneg_right low (pow_nonneg h0 (M^2))]

theorem boxInt {a b : ℝ} (v : ℝ) :
    Integrable ((Icc a b).indicator fun _ => v) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (C := v) (isCompact_Icc.measure_lt_top (μ := volume)).ne)

theorem boxArea {a b : ℝ} (hab : a ≤ b) (v : ℝ) :
    (∫ x, (Icc a b).indicator (fun _ => v) x) = (b-a)*v := by
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]

theorem packLarge (hf : Admissible L f) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1)
    (w : ℝ) (hw : |w| = 1) (hwy : 1/2 ≤ w * f y)
    (M : ℕ) (hm : 1 ≤ (M : ℝ)) (hl : 32*(L : ℝ)^2 ≤ M) :
    1 / (32 * (M : ℝ)) ≤ |∫ x, packet f y 0 (M^2) x| := by
  have hm' : 0 < (M : ℝ) := by linarith
  let r : ℝ := 1 / (2*M)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  let a := max 0 (y-r)
  have a0 : 0 ≤ a := le_max_left _ _
  have ay : y-r ≤ a := le_max_right _ _
  have ya : a ≤ y := max_le hy.1 (by linarith)
  have a1 : a+r ≤ 1 := by
    unfold a
    rcases max_choice (0:ℝ) (y-r) with h | h <;> rw [h] <;> linarith [hy.2]
  let J := Icc a (a+r)
  let I := Icc (0 : ℝ) 1
  let E := 1/(32*(M : ℝ))
  have sub : J ⊆ I := Icc_subset_Icc a0 a1
  have point (x : ℝ) :
      J.indicator (fun _ => (1/8 : ℝ)) x ≤ w * packet f y 0 (M^2) x + I.indicator (fun _ => E) x := by
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx]
      refine le_trans ?_ (localPoint hf y hy w hw hwy M hm hl x hx)
      by_cases hj : x ∈ J
      · rw [indicator_of_mem hj]
        have hr2 : (x-y)^2 ≤ r^2 := by
          nlinarith [show -r ≤ x-y by linarith [hj.1], show x-y ≤ r by linarith [hj.2]]
        have sqr : (M : ℝ)^2 * r^2 = 1/4 := by unfold r; field_simp; ring
        have e := one_add_mul_le_pow (a := -((x-y)^2))
          (by have hh := (bumpRange hy hx).1; unfold bump at hh; linarith) (M^2)
        push_cast at e
        rw [← sub_eq_add_neg] at e
        unfold bump
        linarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg (M : ℝ))]
      · rw [indicator_of_notMem hj]
        exact mul_nonneg (by norm_num) (pow_nonneg (bumpRange hy hx).1 _)
    · rw [indicator_of_notMem (fun h => hx (sub h)), indicator_of_notMem hx]
      simp [packet, wt, hf.zero hx]
  have area := integral_mono (boxInt (a:=a) (b:=a+r) (1/8))
    (((packInt hf hy 0 (M^2)).const_mul w).add (boxInt (a:=0) (b:=1) E)) point
  simp only [Pi.add_apply] at area
  rw [boxArea (show a ≤ a+r by linarith),
    integral_add ((packInt hf hy 0 (M^2)).const_mul w) (boxInt (a:=0) (b:=1) E),
    boxArea (by norm_num : (0:ℝ) ≤ 1), integral_const_mul] at area
  have hrE : r = 16*E := by unfold r E; ring
  have le : E ≤ w * ∫ x, packet f y 0 (M^2) x := by linarith
  have h := le.trans (le_abs_self _)
  rwa [abs_mul,hw,one_mul] at h

theorem foundMoment (hf : Admissible L f) :
    ∃ i ≤ budget L, detect L ≤ |mom f i| := by
  obtain ⟨y,hy,hy'⟩ := peak hf
  obtain ⟨w,hw,hwy⟩ : ∃ w : ℝ, |w| = 1 ∧ 1/2 ≤ w * f y := by
    rcases le_total 0 (f y) with h | h
    · exact ⟨1,abs_one,by simpa [abs_of_nonneg h] using hy'⟩
    · exact ⟨-1,by norm_num,by simpa [abs_of_nonpos h] using hy'⟩
  obtain ⟨hm,hl⟩ := scaleBounds L
  have hpos : 0 < (scale L : ℝ) := by linarith
  by_contra! h
  have small := packBound hf hy (scale L ^ 2) 0 (u := detect L)
    (by unfold detect; positivity) (by simpa [budget] using h)
  have big := packLarge hf y hy w hw hwy (scale L) hm hl
  unfold detect at small
  rw [mul_div_cancel₀ _ (by positivity)] at small
  exact small.not_ge big

theorem lowerResult (hf : Admissible L f) (hg : Admissible K g) :
    0 < lower L K ∧ lower L K ≤ mass f g := by
  obtain ⟨i,hi,hfi⟩ := foundMoment hf
  obtain ⟨j,hj,hgj⟩ := foundMoment hg
  have pos (A : ℝ≥0) : 0 < detect A := by
    have h : 0 < (scale A : ℝ) := by linarith [(scaleBounds A).1]
    unfold detect
    positivity
  have h := lt_min (pos L) (pos K)
  have le := (min_le_left (detect L) (detect K)).trans hfi
  exact ⟨(iterFacts _ _ h (le.trans (hf.bound i))).1,
    descend hf hg _ _ le_rfl i j (Nat.add_le_add hi hj) h le
      ((min_le_right (detect L) (detect K)).trans hgj)⟩
end

-- Normalize two adjacent, oppositely signed tents.
section
variable {L K : ℝ≥0} {f g : ℝ → ℝ}

def tent (r x : ℝ) : ℝ := max 0 (r - |x-r|)

def wave (r x : ℝ) : ℝ := tent r x - tent r (x-2*r)

theorem tentZero {r x : ℝ} (h : x ∉ Icc (0:ℝ) (2*r)) : tent r x = 0 := by
  apply max_eq_left
  have ha := le_abs_self (x-r)
  have hb := neg_le_abs (x-r)
  simp only [mem_Icc, not_and, not_le] at h
  by_cases h0 : 0 ≤ x
  · linarith [h h0]
  · linarith

theorem waveZero {r x : ℝ} (hr : 0 < r) (h : x ∉ Icc (0:ℝ) (4*r)) :
    wave r x = 0 := by
  have h0 : x ∉ Icc (0:ℝ) (2*r) := fun hx => h ⟨hx.1, by linarith [hx.2]⟩
  have h1 : x-2*r ∉ Icc (0:ℝ) (2*r) :=
    fun hx => h ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [wave, tentZero h0, tentZero h1, sub_zero]

theorem tentLip (r x y : ℝ) : |tent r x - tent r y| ≤ |x-y| := by
  have h := abs_sub_abs_le_abs_sub (x-r) (y-r)
  have k := abs_sub_abs_le_abs_sub (y-r) (x-r)
  rw [sub_sub_sub_cancel_right] at h
  rw [sub_sub_sub_cancel_right,abs_sub_comm y x] at k
  unfold tent
  have hn := abs_nonneg (x-y)
  rw [abs_le]
  have a := le_max_left (0:ℝ) (r-|x-r|)
  have b := le_max_right (0:ℝ) (r-|x-r|)
  have c := le_max_left (0:ℝ) (r-|y-r|)
  have d := le_max_right (0:ℝ) (r-|y-r|)
  constructor
  · rcases max_choice (0:ℝ) (r-|y-r|) with e|e <;> linarith
  · rcases max_choice (0:ℝ) (r-|x-r|) with e|e <;> linarith

theorem waveLip (r x y : ℝ) : |wave r x - wave r y| ≤ 2*|x-y| := by
  have h := tentLip r (x-2*r) (y-2*r)
  rw [sub_sub_sub_cancel_right] at h
  unfold wave
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith [tentLip r x y])

theorem tentInt (r : ℝ) : Integrable (tent r) := by
  have hc : Continuous (tent r) := by unfold tent; fun_prop
  have hi := (hc.integrableOn_Icc (μ := volume) (a:=0) (b:=2*r)).integrable_indicator
    measurableSet_Icc
  have e : (Icc 0 (2*r)).indicator (tent r) = tent r := by
    ext x
    by_cases hx : x ∈ Icc (0:ℝ) (2*r)
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, tentZero hx]
  rwa [e] at hi

theorem makeWave {r : ℝ} (hr : 0 < r) (hr1 : 4*r ≤ 1)
    (hK : 4 ≤ (K : ℝ) * r^2) :
    ∃ g, Admissible K g ∧ Function.support g ⊆ Icc (0:ℝ) (4*r) := by
  have h₀ := tentInt r
  have h₁ : Integrable (fun x => tent r (x-2*r)) := h₀.comp_sub_right (2*r)
  have hi : Integrable (wave r) := h₀.sub h₁
  have hz : (∫ x, wave r x) = 0 := by
    unfold wave
    rw [integral_sub h₀ h₁, integral_sub_right_eq_self, sub_self]
  let Z := ∫ x, |wave r x|
  have hzlo : r^2/2 ≤ Z := by
    have hcmp (x : ℝ) :
        (Icc (r/2) (3*r/2)).indicator (fun _ => r/2) x ≤ |wave r x| := by
      by_cases hx : x ∈ Icc (r/2) (3*r/2)
      · have h2 : x-2*r ∉ Icc (0:ℝ) (2*r) := fun h => by linarith [h.1,hx.2]
        have h3 : |x-r| ≤ r/2 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
        rw [indicator_of_mem hx, wave,tentZero h2,sub_zero]
        exact le_trans (le_max_of_le_right (by linarith)) (le_abs_self _)
      · rw [indicator_of_notMem hx]
        exact abs_nonneg _
    have h := integral_mono (boxInt (a:=r/2) (b:=3*r/2) (r/2)) hi.abs hcmp
    rw [boxArea (show r/2 ≤ 3*r/2 by linarith)] at h
    exact le_trans (by nlinarith) h
  have zpos : 0 < Z := lt_of_lt_of_le (by positivity) hzlo
  let g := fun x => wave r x / Z
  have hs : Function.support g ⊆ Icc (0:ℝ) (4*r) := by
    intro x hx
    by_contra hn
    exact hx (by simp [g, waveZero hr hn])
  refine ⟨g, ⟨hi.div_const Z, hs.trans (Icc_subset_Icc le_rfl hr1), ?_, ?_, ?_⟩, hs⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    rw [Real.dist_eq,Real.dist_eq]
    dsimp [g]
    rw [← sub_div, abs_div, abs_of_pos zpos, div_le_iff₀ zpos]
    calc
      _ ≤ 2 * |x-y| := waveLip r x y
      _ ≤ (K:ℝ) * Z * |x-y| :=
        mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hzlo K.coe_nonneg])
          (abs_nonneg _)
      _ = _ := by ring
  · simp only [g, abs_div, abs_of_pos zpos, integral_div]
    exact div_self zpos.ne'
  · simp only [g,integral_div,hz,zero_div]
end

-- Bound the interior by cancellation and the two edge intervals by length.
section
variable {L K : ℝ≥0} {f g : ℝ → ℝ}

theorem pointBound (hf : Admissible L f) (t : ℝ) : |f t| ≤ (L : ℝ) := by
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · have hc (v : ℝ) : IntegrableOn (fun _ : ℝ => v) (Icc 0 1) :=
      integrableOn_const (C := v) (isCompact_Icc.measure_lt_top (μ := volume)).ne
    have hz : (∫ x in Icc (0:ℝ) 1, f x) = 0 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ h => hf.zero h)).trans hf.2.2.2.2
    have ei : (∫ x in Icc (0:ℝ) 1, f t - f x) = f t := by
      rw [integral_sub (hc _) hf.1.integrableOn, hz, setIntegral_const, Real.volume_real_Icc,
        smul_eq_mul]
      norm_num
    have hpoint (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ‖f t - f x‖ ≤ (L:ℝ) := by
      rw [← dist_eq_norm]
      refine (hf.2.2.1.dist_le_mul t ht x hx).trans (mul_le_of_le_one_right L.coe_nonneg ?_)
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hx.1,hx.2,ht.1,ht.2]
    have h : IntegrableOn (fun x => f t - f x) (Icc (0:ℝ) 1) :=
      (hc _).sub hf.1.integrableOn
    have hs := setIntegral_mono_on h.norm (hc (L : ℝ)) measurableSet_Icc hpoint
    rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul] at hs
    norm_num at hs
    rw [← ei, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans hs
  · rw [hf.zero ht, abs_zero]
    exact L.coe_nonneg

theorem compareConv (hg : Admissible K g) {t : ℝ}
    (hi : Integrable (fun x => g x * f (t-x))) (c B : ℝ)
    (h : ∀ x ∈ Function.support g, |f (t-x) - c| ≤ B) :
    |convolution f g prodMap volume t| ≤ B := by
  have e : convolution f g prodMap volume t = ∫ x, (g x * f (t-x) - g x * c) := by
    rw [integral_sub hi (hg.1.mul_const c),integral_mul_const, hg.2.2.2.2,
      zero_mul, sub_zero, convolution_eq_swap]
    apply integral_congr_ae
    exact ae_of_all _ fun x => mul_comm _ _
  have hp : Integrable (fun x => g x * f (t-x) - g x * c) := hi.sub (hg.1.mul_const c)
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x, |g x| * B := by
      apply integral_mono hp.norm (hg.1.abs.mul_const B)
      intro x
      dsimp only
      rw [Real.norm_eq_abs, ← mul_sub,abs_mul]
      by_cases hx : g x = 0
      · simp [hx]
      exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)
    _ = B := by rw [integral_mul_const,hg.2.2.2.1,one_mul]

theorem shortUpper (hf : Admissible L f) (hg : Admissible K g)
    {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hs : Function.support g ⊆ Icc (0:ℝ) d) :
    mass f g ≤ 3 * (L:ℝ) * d := by
  let a := (Icc (0:ℝ) d).indicator (fun _ => (L:ℝ))
  let b := (Icc d 1).indicator (fun _ => (L:ℝ)*d)
  let c := (Icc (1:ℝ) (1+d)).indicator (fun _ => (L:ℝ))
  have ha : Integrable a := boxInt _
  have hb : Integrable b := boxInt _
  have hc : Integrable c := boxInt _
  have qi := Integrable.convolution_integrand prodMap hg.1 hf.1
  have he : ∀ᵐ t : ℝ, Integrable (fun x => g x * f (t-x)) :=
    (integrable_prod_iff qi.aestronglyMeasurable).mp qi |>.1
  have hcmp : mass f g ≤ ∫ t, (a+b+c) t := by
    refine integral_mono_ae (convInt hf.1 hg.1).abs ((ha.add hb).add hc) ?_
    filter_upwards [he] with t ht
    simp only [Pi.add_apply]
    have ha' : 0 ≤ a t := indicator_nonneg (fun _ _ => L.coe_nonneg) t
    have hb' : 0 ≤ b t := indicator_nonneg (fun _ _ => mul_nonneg L.coe_nonneg hd) t
    have hc' : 0 ≤ c t := indicator_nonneg (fun _ _ => L.coe_nonneg) t
    have base := compareConv hg ht 0 L (fun x _ => by simpa using pointBound hf (t-x))
    by_cases hi : t ∈ Icc d 1
    · have hmid := compareConv hg ht (f t) ((L:ℝ)*d) (by
        intro x hx
        obtain ⟨h₁,h₂⟩ := hs hx
        have h₃ : t-x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hi.1], by linarith [hi.2]⟩
        have h₄ : t ∈ Icc (0:ℝ) 1 := ⟨hd.trans hi.1,hi.2⟩
        rw [← Real.dist_eq]
        refine (hf.2.2.1.dist_le_mul _ h₃ _ h₄).trans
          (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
        rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg h₁]
        exact h₂)
      have hbe : b t = (L:ℝ)*d := indicator_of_mem hi _
      linarith
    by_cases hleft : t ∈ Icc (0:ℝ) d
    · have hae : a t = (L:ℝ) := indicator_of_mem hleft _
      linarith
    by_cases hright : t ∈ Icc (1:ℝ) (1+d)
    · have hce : c t = (L:ℝ) := indicator_of_mem hright _
      linarith
    have out := compareConv hg ht 0 0 (by
      intro x hx
      obtain ⟨h₁,h₂⟩ := hs hx
      have hn : t-x ∉ Icc (0:ℝ) 1 := by
        intro h
        rcases le_total t d with htd | htd
        · exact hleft ⟨by linarith [h.1],htd⟩
        rcases le_total t 1 with ht1 | ht1
        · exact hi ⟨htd,ht1⟩
        exact hright ⟨ht1,by linarith [h.2]⟩
      simp [hf.zero hn])
    linarith
  refine hcmp.trans ?_
  simp only [Pi.add_apply]
  have hab : Integrable (fun t => a t + b t) := ha.add hb
  rw [integral_add hab hc, integral_add ha hb]
  unfold a b c
  rw [boxArea hd, boxArea hd1, boxArea (show 1 ≤ 1+d by linarith)]
  nlinarith [mul_nonneg L.coe_nonneg (sq_nonneg d)]

theorem realize (hf : Admissible L f) {r : ℝ} (hr : 0 < r) (hr1 : 4*r ≤ 1)
    (hK : 4 ≤ (K : ℝ) * r^2) :
    ∃ g, Admissible K g ∧ mass f g ≤ 12*(L:ℝ)*r := by
  obtain ⟨g,hg,hs⟩ := makeWave hr hr1 hK
  exact ⟨g,hg,(shortUpper hf hg (by positivity) hr1 hs).trans (by linarith)⟩

theorem vanish (hf : Admissible L f) (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℝ≥0, ∀ K ≥ K₀, ∃ g, Admissible K g ∧ mass f g < ε := by
  let r := min (1/4 : ℝ) (ε/(12*(L:ℝ)+1))
  have hr : 0 < r := by unfold r; positivity
  have hr1 : 4*r ≤ 1 := by linarith [show r ≤ 1/4 from min_le_left _ _]
  have hr2 : r * (12*(L:ℝ)+1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨⟨4/r^2,by positivity⟩, ?_⟩
  intro K h
  have hk : 4 ≤ (K : ℝ) * r^2 := (div_le_iff₀ (by positivity)).mp
    (show 4/r^2 ≤ (K : ℝ) from h)
  obtain ⟨g,hg,hg'⟩ := realize hf hr hr1 hk
  exact ⟨g,hg,hg'.trans_lt (by linarith)⟩
end

end OMA.S_mo_504362
end

open OMA.S_mo_504362 in
theorem OMA.solution : type_of% @OMA.S_mo_504362.main := by
  intro L f hf
  exact ⟨fun _ _ hg => lowerResult hf hg,
    fun _ _ hr hr1 hk => realize hf hr hr1 hk, vanish hf⟩
