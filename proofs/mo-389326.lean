import OMAStatements.S_mo_389326
namespace Nearby
open OMA.S_mo_389326
universe u v
structure P (k : ℝ) : Type u where
  z : ℂ
  pos : 0 ≤ z.re
  lo : -k * Real.sqrt z.re ≤ z.im
  hi : z.im ≤ (1-k) * Real.sqrt z.re
lemma pinj (k : ℝ) : Function.Injective (P.z : P.{u} k → ℂ) := by
  rintro ⟨z,_,_,_⟩ ⟨w,_,_,_⟩ h
  cases h
  rfl
noncomputable instance (k : ℝ) : MetricSpace (P.{u} k) := MetricSpace.induced P.z (pinj k) inferInstance
lemma isoz {k : ℝ} : Isometry (P.z : P.{u} k → ℂ) := fun _ _ => rfl
lemma ds (z w : ℂ) : dist z w ^ 2 = (z.re-w.re)^2 + (z.im-w.im)^2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
noncomputable def mix (z w : ℂ) (t : ℝ) : ℂ := (1-t) • z + t • w
lemma ident (p z w : ℂ) (t : ℝ) : dist p (mix z w t)^2 = (1-t)*dist p z^2 + t*dist p w^2 - t*(1-t)*dist z w^2 := by
  simp only [ds, mix, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
lemma sqconc {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t)*Real.sqrt a + t*Real.sqrt b ≤ Real.sqrt ((1-t)*a+t*b) := by
  have h := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (Real.sqrt a - Real.sqrt b))
  have e : ((1-t)*Real.sqrt a+t*Real.sqrt b)^2 ≤ (1-t)*a+t*b := by
    nlinarith only [h, Real.sq_sqrt ha, Real.sq_sqrt hb, congrArg (t * ·) (Real.sq_sqrt ha), congrArg (t * ·) (Real.sq_sqrt hb)]
  exact Real.le_sqrt_of_sq_le e
noncomputable def line {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (x y : P.{u} k) : Path x y where
  toFun t := by
    refine ⟨mix x.z y.z t, ?_, ?_, ?_⟩
    all_goals simp only [mix, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) x.pos) (mul_nonneg t.2.1 y.pos)
    · have h := mul_le_mul_of_nonneg_left (sqconc x.pos y.pos t.2.1 t.2.2) hk
      nlinarith only [h, mul_le_mul_of_nonneg_left x.lo (sub_nonneg.mpr t.2.2), mul_le_mul_of_nonneg_left y.lo t.2.1]
    · have h := mul_le_mul_of_nonneg_left (sqconc x.pos y.pos t.2.1 t.2.2) (sub_nonneg.mpr hk')
      nlinarith only [h, mul_le_mul_of_nonneg_left x.hi (sub_nonneg.mpr t.2.2), mul_le_mul_of_nonneg_left y.hi t.2.1]
  continuous_toFun := by
    apply isoz.comp_continuous_iff.mp
    change Continuous (fun t : unitInterval => (1-(t:ℝ)) • x.z + (t:ℝ) • y.z)
    fun_prop
  source' := by apply pinj k; change mix _ _ 0 = _; simp [mix]
  target' := by apply pinj k; change mix _ _ 1 = _; simp [mix]
lemma geoline {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (x y : P.{u} k) : IsGeodesic (line hk hk' x y) := by
  intro s t
  change dist (mix x.z y.z s) (mix x.z y.z t) = dist (s:ℝ) (t:ℝ) * dist x.z y.z
  rw [dist_eq_norm, dist_comm x.z, dist_eq_norm y.z, Real.dist_eq]
  have e : mix x.z y.z s - mix x.z y.z t = ((s:ℝ) - t) • (y.z-x.z) := by unfold mix; module
  rw [e, norm_smul, Real.norm_eq_abs]
lemma geo_mix {k : ℝ} {x y : P.{u} k} {g : Path x y} (hg : IsGeodesic g) (t : unitInterval) : (g t).z = mix x.z y.z t := by
  have hx := hg t 0
  have hy := hg t 1
  rw [Path.source] at hx
  rw [Path.target] at hy
  change dist (g t).z x.z = dist (t:ℝ) 0 * dist x.z y.z at hx
  change dist (g t).z y.z = dist (t:ℝ) 1 * dist x.z y.z at hy
  rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1] at hx
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.2.2)] at hy
  have h := ident (g t).z x.z y.z t
  rw [hx, hy] at h
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  nlinarith only [h]
lemma cat (k : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 1) : IsCATZero (P.{u} k) := by
  refine ⟨fun x y => ⟨_, geoline hk hk' x y⟩, ?_⟩
  intro x y z g hg t
  change dist z.z (g t).z ^2 ≤ _
  rw [geo_mix hg t]; exact (ident z.z x.z y.z t).le
def base : Set (P.{u} 0) := {p | p.z.im = 0}
lemma cvbase : GeodesicallyConvex base.{u} := by
  intro x hx y hy g hg t
  change (g t).z.im = 0
  change x.z.im = 0 at hx
  change y.z.im = 0 at hy
  rw [geo_mix hg t]; simp [mix, hx, hy]
lemma rex (z w : ℂ) : |z.re-w.re| ≤ dist z w := by simpa [dist_eq_norm] using Complex.abs_re_le_norm (z-w)
lemma imx (z w : ℂ) : |z.im-w.im| ≤ dist z w := by simpa [dist_eq_norm] using Complex.abs_im_le_norm (z-w)
noncomputable def shift {m : ℝ} (n : ℝ) (p : P.{u} m) : P.{v} n where
  z := p.z + (((m-n)*Real.sqrt p.z.re : ℝ) : ℂ)*Complex.I
  pos := by simpa using p.pos
  lo := by simp; linarith [p.lo]
  hi := by simp; linarith [p.hi]
@[simp] lemma shift_re {m n : ℝ} (p : P.{u} m) : (shift.{u,v} n p).z.re = p.z.re := by simp [shift]
@[simp] lemma shift_im {m n : ℝ} (p : P.{u} m) : (shift.{u,v} n p).z.im = p.z.im + (m-n)*Real.sqrt p.z.re := by simp [shift]
lemma unshift {m : ℝ} (n : ℝ) (p : P.{u} m) : shift m (shift.{u,v} n p) = p := by
  apply pinj m; apply Complex.ext <;> simp <;> ring
lemma ctshift (m n : ℝ) : Continuous (shift.{u,v} (m := m) n) := by
  apply isoz.comp_continuous_iff.mp
  change Continuous (fun p : P m => p.z + (((m-n)*Real.sqrt p.z.re : ℝ) : ℂ)*Complex.I)
  have h := isoz.{u} (k := m) |>.continuous
  fun_prop
noncomputable def home (m n : ℝ) : P.{u} m ≃ₜ P.{v} n where
  toFun := shift n
  invFun := shift m
  left_inv := unshift n
  right_inv := unshift m
  continuous_toFun := ctshift m n
  continuous_invFun := ctshift n m
lemma num {r s p q D F k : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hk : 0 ≤ k) (hd : 0 ≤ D) (hf : 0 ≤ F)
    (h : F^2-D^2 = (q-p)*(q+p)) (e : q-p = -k*(r-s)) (hb : |q+p| ≤ 2*(r+s)) (hD : |r^2-s^2| ≤ D) : |F-D| ≤ 2*k := by
  by_cases h0 : F+D ≤ 0
  · have : F = D := by linarith
    rw [this, sub_self, abs_zero]; positivity
  apply le_of_mul_le_mul_right _ (lt_of_not_ge h0)
  calc
    |F-D| * (F+D) = |(F-D)*(F+D)| := by rw [abs_mul, abs_of_nonneg (add_nonneg hf hd)]
    _ = |(-k*(r-s))*(q+p)| := by congr 1; nlinarith only [h, congrArg (· * (q+p)) e]
    _ = k * |r-s| * |q+p| := by simp [abs_mul, abs_of_nonneg hk]
    _ ≤ k * |r-s| * (2*(r+s)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 2*k * |r^2-s^2| := by rw [show r^2-s^2=(r-s)*(r+s) by ring, abs_mul, abs_of_nonneg (add_nonneg hr hs)]; ring
    _ ≤ 2*k*(F+D) := mul_le_mul_of_nonneg_left (by linarith only [hD,hf]) (by positivity)
lemma distortion {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (x y : P.{u} 0) :
    |dist (home.{u,v} 0 k x) (home.{u,v} 0 k y) - dist x y| ≤ 2*k := by
  let X := shift.{u,v} k x
  let Y := shift.{u,v} k y
  let r := Real.sqrt x.z.re
  let s := Real.sqrt y.z.re
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ex : X.z.im = x.z.im - k*r := by simp [X,r]; ring
  have ey : Y.z.im = y.z.im - k*s := by simp [Y,s]; ring
  have xr : X.z.re = x.z.re := shift_re x
  have yr : Y.z.re = y.z.re := shift_re y
  change |dist X.z Y.z - dist x.z y.z| ≤ _
  apply num (p := x.z.im-y.z.im) (q := X.z.im-Y.z.im) hr hs hk dist_nonneg dist_nonneg
  · rw [ds, ds, xr, yr]; ring
  · rw [ex, ey]; ring
  · have hx := x.hi; have hy := y.hi; have hl := x.lo; have hm := y.lo
    simp only [sub_zero, one_mul, neg_zero, zero_mul] at hx hy hl hm
    change x.z.im ≤ r at hx
    change y.z.im ≤ s at hy
    rw [abs_le, ex, ey]
    constructor <;> nlinarith only [hx,hy,hl,hm,mul_nonneg hk hr, mul_nonneg hk hs,mul_le_mul_of_nonneg_right hk' hr,mul_le_mul_of_nonneg_right hk' hs,hr,hs]
  · change |Real.sqrt x.z.re ^2 - Real.sqrt y.z.re ^2| ≤ _
    rw [Real.sq_sqrt x.pos, Real.sq_sqrt y.pos]; exact rex _ _
lemma near {k : ℝ} {S T : Set (P.{v} k)} (hd : Metric.hausdorffEDist S T ≤ ENNReal.ofReal 1) {x} (hx : x ∈ S) :
    ∃ y ∈ T, |x.z.re-y.z.re| < 2 ∧ |x.z.im-y.z.im| < 2 := by
  have hh : Metric.hausdorffEDist S T < ENNReal.ofReal 2 := lt_of_le_of_lt hd (by norm_num)
  obtain ⟨y, hy, hy'⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hx hh
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hy'
  exact ⟨y, hy, lt_of_le_of_lt (rex _ _) hy', lt_of_le_of_lt (imx _ _) hy'⟩
noncomputable def foot (r : ℝ) : P.{u} 0 where
  z := ⟨r^2,0⟩
  pos := sq_nonneg _
  lo := by simp
  hi := by simp
lemma impossible {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1) (S : Set (P.{v} k)) (hs : GeodesicallyConvex S)
    (hd : Metric.hausdorffEDist (shift.{u,v} k '' base) S ≤ ENNReal.ofReal 1) : False := by
  have get (r : ℝ) (hr : 0 ≤ r) : ∃ x ∈ S, |r^2-x.z.re| < 2 ∧ |-k*r-x.z.im| < 2 := by
    have hm : shift.{u,v} k (foot r) ∈ shift.{u,v} k '' base := ⟨foot r, rfl, rfl⟩
    obtain ⟨x,hx,h1,h2⟩ := near hd hm
    refine ⟨x,hx,?_,?_⟩
    · simpa [foot] using h1
    · simpa [foot, Real.sqrt_sq hr] using h2
  let R := 40/k
  have hR : 0 < R := by dsimp [R]; positivity
  have ek : k*R = 40 := by dsimp [R]; field_simp
  have big : 40 ≤ R := by linarith only [ek, mul_le_mul_of_nonneg_right hk' hR.le]
  obtain ⟨x,hx,xr,xi⟩ := get 0 le_rfl
  obtain ⟨y,hy,yr,yi⟩ := get R hR.le
  let t : unitInterval := ⟨1/4, by norm_num⟩
  let q := line hk.le hk' x y t
  have hq : q ∈ S := hs x hx y hy _ (geoline hk.le hk' x y) t
  rw [Metric.hausdorffEDist_comm] at hd
  obtain ⟨_, ⟨p, hp, rfl⟩, pr, pi⟩ := near hd hq
  change p.z.im = 0 at hp
  simp only [shift_re,shift_im,hp,zero_add,zero_sub] at pr pi
  let r := Real.sqrt p.z.re
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have er : r^2 = p.z.re := Real.sq_sqrt p.pos
  change |q.z.im - -k*r| < 2 at pi
  have eqn : q.z = mix x.z y.z (1/4) := rfl
  have qr : q.z.re = (1-1/4)*x.z.re + 1/4*y.z.re := by rw [eqn]; simp [mix]
  have qi : q.z.im = (1-1/4)*x.z.im + 1/4*y.z.im := by rw [eqn]; simp [mix]
  rw [abs_lt] at xr xi yr yi pr pi
  have rb : 3*R/8 ≤ r := by
    by_contra! hn
    nlinarith only [mul_self_le_mul_self hr hn.le, xr.1,xr.2,yr.1,yr.2,pr.1,pr.2,qr,er, mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 40) big]
  nlinarith only [mul_le_mul_of_nonneg_left rb hk.le, ek, xi.1,xi.2,yi.1,yi.2,pi.1,pi.2,qi]
lemma bad (a : ℝ) (ha : 0 < a) : ∃ k : ℝ, (0 ≤ k ∧ k ≤ 1) ∧ ∃ f : P.{u} 0 ≃ₜ P.{v} k,
    (∀ x y, |dist (f x) (f y) - dist x y| ≤ a) ∧
    ¬ ∃ S, GeodesicallyConvex S ∧ Metric.hausdorffEDist (f '' base) S ≤ ENNReal.ofReal 1 := by
  let k := min 1 (a/2)
  have hk : 0 < k := lt_min (by norm_num) (by positivity)
  have hk' : k ≤ 1 := min_le_left _ _
  have hka : 2*k ≤ a := by linarith only [show k ≤ a/2 from min_le_right _ _]
  exact ⟨k, ⟨hk.le, hk'⟩, home.{u,v} 0 k, fun x y => (distortion.{u,v} hk.le hk' x y).trans hka, fun ⟨S,hs,hd⟩ => impossible hk hk' S hs hd⟩
end Nearby

open Nearby in
theorem OMA.solution : type_of% @OMA.S_mo_389326.main := by
  intro h
  obtain ⟨a, ha, H⟩ := h (P 0) (cat 0 (by norm_num) (by norm_num)) base cvbase 1 (by norm_num)
  obtain ⟨k, ⟨hk, hk'⟩, f, hf, hn⟩ := bad a ha
  exact hn (H (P k) (cat k hk hk') f hf)
