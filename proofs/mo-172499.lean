import OMAStatements.S_mo_172499
import Mathlib

-- Credit: @edjez
/-! Budget balance gives a mean-value identity on subintervals. The defect of additivity at a
fixed cut has a limit as the interval shrinks. A contraction of mean length by 3/4 makes that
defect constant on every interval containing the cut, including at discontinuous allocations. -/

open Set MeasureTheory Filter OMA.S_mo_172499
open scoped Interval

namespace AllocationProof

private abbrev I := OMA.S_mo_172499.unitInterval
private lemma zeroI : 0 ∈ I := ⟨le_rfl, zero_le_one⟩
private lemma oneI : 1 ∈ I := ⟨zero_le_one,le_rfl⟩
private lemma inside {a b t : ℝ} (ha : a ∈ I) (hb : b ∈ I) (h : t ∈ Icc a b) : t ∈ I :=
  ⟨ha.1.trans h.1,h.2.trans hb.2⟩

variable {g : ℝ → ℝ → ℝ}

private lemma right_anti (hg : Allocation g) {x : ℝ} (hx : x ∈ I) : AntitoneOn (g x) I := by
  intro a ha b hb h
  rw [hg.2.1 x hx b hb, hg.2.1 x hx a ha]
  exact neg_le_neg (hg.2.2 x hx ha hb h)

private lemma left_int (hg : Allocation g) {x a b : ℝ} (hx : x ∈ I) (ha : a ∈ I) (hb : b ∈ I) :
    IntervalIntegrable (fun t => g t x) volume a b :=
  ((hg.2.2 x hx).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma right_int (hg : Allocation g) {x a b : ℝ} (hx : x ∈ I) (ha : a ∈ I) (hb : b ∈ I) :
    IntervalIntegrable (g x) volume a b :=
  ((right_anti hg hx).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma flip (hg : Allocation g) {x a b : ℝ} (hx : x ∈ I) (ha : a ∈ I) (hb : b ∈ I) :
    (∫ t in a..b, g t x) = -∫ t in a..b, g x t := by
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht; exact hg.2.1 t (uIcc_subset_Icc ha hb ht) x hx

private def Split (g : ℝ → ℝ → ℝ) : Prop := ∀ x ∈ I, ∀ y ∈ I, y < x →
    (x-y)*g x y = (∫ t in y..x, g x t) + ∫ t in y..x, g t y

private lemma pay_difference (hg : Allocation g) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    payment g x y + payment g y x - payment g x x - payment g y y =
    (x-y)*g x y - ((∫ t in y..x, g x t) + ∫ t in y..x, g t y) := by
  have hxx : g x x = 0 := by linarith [hg.2.1 x hx x hx]
  have hyy : g y y = 0 := by linarith [hg.2.1 y hy y hy]
  simp only [payment,hxx,hyy,mul_zero,flip hg hy zeroI hx,flip hg hx zeroI hy,
    flip hg hx zeroI hx,flip hg hy zeroI hy,flip hg hy hy hx,hg.2.1 y hy x hx]
  have a := intervalIntegral.integral_add_adjacent_intervals (right_int hg hx zeroI hy) (right_int hg hx hy hx)
  have b := intervalIntegral.integral_add_adjacent_intervals (right_int hg hy zeroI hy) (right_int hg hy hy hx)
  linarith

private lemma balanced_iff (hg : Allocation g) : Balanced g ↔ Split g := by
  constructor
  · rintro ⟨a,b,h⟩ x hx y hy _
    linarith [pay_difference hg hx hy, h x hx y hy,h y hy x hx,h x hx x hx,h y hy y hy]
  · intro h
    refine ⟨fun z => -payment g z z,fun z => -payment g z z,?_⟩
    intro x hx y hy
    rcases lt_trichotomy x y with hxy|rfl|hyx
    · linarith [pay_difference hg hy hx,h y hy x hx hxy]
    · ring
    · linarith [pay_difference hg hx hy,h x hx y hy hyx]

private def defect (g : ℝ → ℝ → ℝ) (c x y : ℝ) := g x y - g x c - g c y

private def Straddles (c x y : ℝ) : Prop := y ∈ I ∧ y < c ∧ c < x ∧ x ∈ I

private lemma defect_harmonic (hg : Allocation g) (hs : Split g) {c x y : ℝ}
    (h : Straddles c x y) :
    (x-y)*defect g c x y = (∫ t in y..c, defect g c x t) + ∫ t in c..x, defect g c t y := by
  obtain ⟨hy,hyc,hcx,hx⟩ := h
  have hc := inside hy hx ⟨hyc.le,hcx.le⟩
  unfold defect
  rw [intervalIntegral.integral_sub ((right_int hg hx hy hc).sub intervalIntegrable_const) (right_int hg hc hy hc),
      intervalIntegral.integral_sub (right_int hg hx hy hc) intervalIntegrable_const,
      intervalIntegral.integral_sub ((left_int hg hy hc hx).sub (left_int hg hc hc hx)) intervalIntegrable_const,
      intervalIntegral.integral_sub (left_int hg hy hc hx) (left_int hg hc hc hx)]
  simp only [intervalIntegral.integral_const,smul_eq_mul]
  have a := intervalIntegral.integral_add_adjacent_intervals (right_int hg hx hy hc) (right_int hg hx hc hx)
  have b := intervalIntegral.integral_add_adjacent_intervals (left_int hg hy hy hc) (left_int hg hy hc hx)
  linarith [hs x hx y hy (hyc.trans hcx),hs x hx c hc hcx,hs c hc y hy hyc]

/-- A bounded-below monotone function of nested intervals has a two-sided corner limit. -/
private lemma corner {c : ℝ} (hc : c ∈ Ioo 0 1) (F : ℝ → ℝ → ℝ)
    (hn : ∀ x y, Straddles c x y → -1 ≤ F x y)
    (hm : ∀ x y X Y, Straddles c x y → Straddles c X Y → x ≤ X → Y ≤ y → F x y ≤ F X Y) :
    ∃ L : ℝ, ∀ e > 0, ∃ d > 0, ∀ x y, Straddles c x y → x-y ≤ d → |F x y-L| ≤ e := by
  let S : Set ℝ := {s | ∃ x y, Straddles c x y ∧ F x y = s}
  have hS : S.Nonempty := ⟨F 1 0,1,0,⟨zeroI,hc.1,hc.2,oneI⟩,rfl⟩
  have hb : BddBelow S := ⟨-1,by rintro _ ⟨x,y,h,rfl⟩; exact hn x y h⟩
  refine ⟨sInf S,?_⟩
  intro e he
  obtain ⟨_,⟨X,Y,hXY,rfl⟩,hnear⟩ := (csInf_lt_iff hb hS).mp (lt_add_of_pos_right (sInf S) he)
  refine ⟨min (X-c) (c-Y),lt_min (sub_pos.mpr hXY.2.2.1) (sub_pos.mpr hXY.2.1),?_⟩
  intro x y hxy hd
  have h₁ := (le_min_iff.mp hd).1; have h₂ := (le_min_iff.mp hd).2
  have hc₁ := hxy.2.1; have hc₂ := hxy.2.2.1
  have hup := hm x y X Y hxy hXY (by linarith) (by linarith)
  have hlow := csInf_le hb (show F x y ∈ S from ⟨x,y,hxy,rfl⟩)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private lemma defect_corner (hg : Allocation g) {c : ℝ} (hc : c ∈ Ioo 0 1) :
    ∃ L : ℝ, ∀ e > 0, ∃ d > 0, ∀ x y, Straddles c x y → x-y ≤ d → |defect g c x y-L| ≤ e := by
  have hcI : c ∈ I := ⟨hc.1.le,hc.2.le⟩
  have lb {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : -1 ≤ g x y := by linarith [(abs_le.mp (hg.1 x hx y hy)).1]
  obtain ⟨A,hA⟩ := corner hc g (fun x y h => lb h.2.2.2 h.1) (by
    intro x y X Y h h' hx hy
    exact ((hg.2.2 y h.1) h.2.2.2 h'.2.2.2 hx).trans ((right_anti hg h'.2.2.2) h'.1 h.1 hy))
  obtain ⟨B,hB⟩ := corner hc (fun x _ => g x c) (fun x y h => lb h.2.2.2 hcI) (by
    intro x y X Y h h' hx _; exact hg.2.2 c hcI h.2.2.2 h'.2.2.2 hx)
  obtain ⟨C,hC⟩ := corner hc (fun _ y => g c y) (fun x y h => lb hcI h.1) (by
    intro x y X Y h h' _ hy; exact right_anti hg hcI h'.1 h.1 hy)
  refine ⟨A-B-C,?_⟩; intro e he
  obtain ⟨a,ha,ea⟩ := hA (e/3) (by positivity)
  obtain ⟨b,hb,eb⟩ := hB (e/3) (by positivity)
  obtain ⟨d,hd,ed⟩ := hC (e/3) (by positivity)
  refine ⟨min a (min b d),lt_min ha (lt_min hb hd),?_⟩
  intro x y hxy hδ
  rcases le_min_iff.mp hδ with ⟨h₁,h₂⟩; rcases le_min_iff.mp h₂ with ⟨h₂,h₃⟩
  have A' := abs_le.mp (ea x y hxy h₁); have B' := abs_le.mp (eb x y hxy h₂); have C' := abs_le.mp (ed x y hxy h₃)
  unfold defect; exact abs_le.mpr ⟨by linarith [A'.1,B'.2,C'.2],by linarith [A'.2,B'.1,C'.1]⟩

private lemma integral_affine (a b m v : ℝ) : (∫ t in a..b, m*t+v) =
    m*((b^2-a^2)/2)+(b-a)*v := by
  rw [intervalIntegral.integral_add (f := fun t : ℝ => m*t) (g := fun _ : ℝ => v) (Continuous.intervalIntegrable (by fun_prop) a b)
    intervalIntegrable_const,intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const,smul_eq_mul]

private lemma contract_estimate (hg : Allocation g) (hs : Split g) {c L e A : ℝ} (hA : 0 ≤ A)
    (est : ∀ x y, Straddles c x y → |defect g c x y-L| ≤ e+A*(x-y))
    {x y : ℝ} (h : Straddles c x y) : |defect g c x y-L| ≤ e+(3/4*A)*(x-y) := by
  obtain ⟨hy,hyc,hcx,hx⟩ := h
  have hc := inside hy hx ⟨hyc.le,hcx.le⟩
  have hfi : IntervalIntegrable (fun t => defect g c x t) volume y c :=
    ((right_int hg hx hy hc).sub intervalIntegrable_const).sub (right_int hg hc hy hc)
  have hfj : IntervalIntegrable (fun t => defect g c t y) volume c x :=
    ((left_int hg hy hc hx).sub (left_int hg hc hc hx)).sub intervalIntegrable_const
  have hi : IntervalIntegrable (fun t => defect g c x t-L) volume y c := hfi.sub intervalIntegrable_const
  have hj : IntervalIntegrable (fun t => defect g c t y-L) volume c x := hfj.sub intervalIntegrable_const
  have harm : (x-y)*(defect g c x y-L) = (∫ t in y..c, (defect g c x t-L)) + ∫ t in c..x, (defect g c t y-L) := by
    rw [intervalIntegral.integral_sub hfi intervalIntegrable_const, intervalIntegral.integral_sub hfj intervalIntegrable_const]
    simp only [intervalIntegral.integral_const,smul_eq_mul]
    linarith [defect_harmonic hg hs (show Straddles c x y from ⟨hy,hyc,hcx,hx⟩)]
  have h₁ : (∫ t in y..c, |defect g c x t-L|) ≤ ∫ t in y..c, (-A*t+(e+A*x)) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hyc.le hi.abs (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t ht; have H := est x t ⟨inside hy hc ⟨ht.1.le,ht.2.le⟩,ht.2,hcx,hx⟩; linarith
  have h₂ : (∫ t in c..x, |defect g c t y-L|) ≤ ∫ t in c..x, (A*t+(e-A*y)) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hcx.le hj.abs (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t ht; have H := est t y ⟨hy,hyc,ht.1,inside hc hx ⟨ht.1.le,ht.2.le⟩⟩; linarith
  rw [integral_affine] at h₁ h₂
  have hs' : (x-y)*|defect g c x y-L| ≤ _ := calc
    _ = |(x-y)*(defect g c x y-L)| := by rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ x-y)]
    _ = _ := congrArg abs harm
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (intervalIntegral.abs_integral_le_integral_abs hyc.le) (intervalIntegral.abs_integral_le_integral_abs hcx.le)
    _ ≤ _ := add_le_add h₁ h₂
  apply le_of_mul_le_mul_left (a := x-y) _ (by linarith)
  nlinarith [mul_nonneg hA (sq_nonneg (x+y-2*c))]

private lemma defect_constant (hg : Allocation g) (hs : Split g) {c : ℝ} (hc : c ∈ Ioo 0 1) :
    ∃ L, ∀ x y, Straddles c x y → defect g c x y = L := by
  obtain ⟨L,hL⟩ := defect_corner hg hc
  refine ⟨L,?_⟩; intro x y hxy
  apply sub_eq_zero.mp; apply abs_eq_zero.mp; apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add; intro e he; rw [zero_add]
  obtain ⟨d,hd,near⟩ := hL e he
  let A := (3+|L|)/d
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have init (X Y) (h : Straddles c X Y) : |defect g c X Y-L| ≤ e+A*(X-Y) := by
    by_cases hlen : X-Y ≤ d
    · exact (near X Y h hlen).trans (le_add_of_nonneg_right (mul_nonneg hA (sub_nonneg.mpr (h.2.1.trans h.2.2.1).le)))
    · have hcI : c ∈ I := ⟨hc.1.le,hc.2.le⟩
      have hbig := mul_le_mul_of_nonneg_left (le_of_not_ge hlen) hA
      have heq : A*d = 3+|L| := by dsimp [A]; field_simp
      have h1 := abs_le.mp (hg.1 X h.2.2.2 Y h.1)
      have h2 := abs_le.mp (hg.1 X h.2.2.2 c hcI)
      have h3 := abs_le.mp (hg.1 c hcI Y h.1)
      unfold defect; exact abs_le.mpr ⟨by linarith [h1.1,h2.2,h3.2,le_abs_self L],by linarith [h1.2,h2.1,h3.1,neg_le_abs L]⟩
  have iter (n : ℕ) (X Y) (h : Straddles c X Y) : |defect g c X Y-L| ≤ e+((3/4:ℝ)^n*A)*(X-Y) := by
    induction n generalizing X Y with
    | zero => simpa using init X Y h
    | succ n ih =>
      have := contract_estimate hg hs (A := (3/4:ℝ)^n*A) (by positivity) ih h
      convert this using 1; ring
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num)).mul_const A).mul_const (x-y)
  simpa using ge_of_tendsto' (tendsto_const_nhds.add lim) (fun n => iter n x y hxy)

private def Sep (g : ℝ → ℝ → ℝ) : Prop := ∀ x ∈ I, ∀ y ∈ I, y < x → g x y = g x 0 + g 1 y - g 1 0

private lemma sep_of_split (hg : Allocation g) (hs : Split g) : Sep g := by
  intro x hx y hy hyx
  by_cases hy0 : y = 0
  · subst y; ring
  have hy' : y ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0),hyx.trans_le hx.2⟩
  obtain ⟨L,hL⟩ := defect_constant hg hs hy'
  have h₁ := hL x 0 ⟨zeroI,hy'.1,hyx,hx⟩
  have h₂ := hL 1 0 ⟨zeroI,hy'.1,hy'.2,oneI⟩
  unfold defect at h₁ h₂; linarith

private lemma profile_int (hg : Allocation g) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    IntervalIntegrable (fun t => g 1 0-g 1 t) volume a b :=
  intervalIntegrable_const.sub (right_int hg oneI ha hb)

private lemma split_residual (hg : Allocation g) (hs : Sep g) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hyx : y < x) :
    (∫ t in y..x, g x t) + (∫ t in y..x, g t y) = (x-y)*g x y +
      (∫ t in y..x, g t 0) - (∫ t in y..x, (g 1 0 - g 1 t)) := by
  have h1 : (∫ t in y..x, g x t) = ∫ t in y..x, (g x 0 - (g 1 0-g 1 t)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hyx.le; intro t ht
    linarith [hs x hx t (inside hy hx ⟨ht.1.le,ht.2.le⟩) ht.2]
  have h2 : (∫ t in y..x, g t y) = ∫ t in y..x, (g t 0 - (g 1 0-g 1 y)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hyx.le; intro t ht
    linarith [hs t (inside hy hx ⟨ht.1.le,ht.2.le⟩) y hy ht.1]
  rw [h1,h2,intervalIntegral.integral_sub intervalIntegrable_const (profile_int hg hy hx),
    intervalIntegral.integral_sub (left_int hg zeroI hy hx) intervalIntegrable_const, hs x hx y hy hyx]
  simp only [intervalIntegral.integral_const,smul_eq_mul]; ring

end AllocationProof

open AllocationProof in
theorem OMA.solution : type_of% @OMA.S_mo_172499.main := by
  intro g hg; rw [balanced_iff hg]
  constructor
  · intro h
    have hs := sep_of_split hg h
    refine ⟨hs,?_⟩; intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl|hp
    · simp
    · linarith [split_residual hg hs hx zeroI hp,h x hx 0 zeroI hp]
  · rintro ⟨hs,hp⟩ x hx y hy hyx
    have a := intervalIntegral.integral_add_adjacent_intervals (left_int hg zeroI zeroI hy) (left_int hg zeroI hy hx)
    have b := intervalIntegral.integral_add_adjacent_intervals (profile_int hg zeroI hy) (profile_int hg hy hx)
    linarith [split_residual hg hs hx hy hyx,hp x hx,hp y hy]
