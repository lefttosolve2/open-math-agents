import OMAStatements.S_mo_203349
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.Fintype.Option
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_203349 Set
open scoped ContDiff Topology
namespace Proof_S_mo_203349
variable {F : Plane → ℝ} {M : Type} {C : Set (Curve M)} {K : M → M → ℝ}

private lemma smoothD (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (d₂ F) := by
  have he : d₂ F = fun z => fderiv ℝ F z (0,1) := by
    funext z
    have hd : HasDerivAt (fun t => (z.1,t)) ((0,1) : Plane) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
    exact ((h.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2 hd).deriv
  rw [he]
  exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma smoothM (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (mixed F) := by
  have he : mixed F = fun z => fderiv ℝ (d₂ F) z (1,0) := by
    funext z
    have hd : HasDerivAt (fun s => (s,z.2)) ((1,0) : Plane) z.1 :=
      (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
    exact (((smoothD h).differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1 hd).deriv
  rw [he]
  exact ((smoothD h).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma right (h : ContDiff ℝ ∞ F) (s t : ℝ) :
    HasDerivAt (fun y => F (s,y)) (d₂ F (s,t)) t :=
  ((h.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt

private lemma left (h : ContDiff ℝ ∞ F) (s t : ℝ) :
    HasDerivAt (fun x => d₂ F (x,t)) (mixed F (s,t)) s :=
  (((smoothD h).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s).hasDerivAt

-- Apply the mean value theorem in each argument on a shrinking square.
private lemma limit (h : ContDiff ℝ ∞ F) (s t : ℝ) :
    Filter.Tendsto (difference F s t) (𝓝[>] 0) (𝓝 (mixed F (s,t))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp
    ((smoothM h).continuous.continuousAt (x := (s,t))) ε hε
  refine ⟨δ,hδ,?_⟩
  intro r hr hr'
  change 0 < r at hr
  rw [Real.dist_eq, sub_zero, abs_of_pos hr] at hr'
  have hs : s < s+r := by linarith
  have ht : t < t+r := by linarith
  have h1 (y : ℝ) : HasDerivAt (fun z => F (s+r,z) - F (s,z))
      (d₂ F (s+r,y) - d₂ F (s,y)) y := (right h (s+r) y).sub (right h s y)
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope _ (fun y => d₂ F (s+r,y) - d₂ F (s,y)) ht
    (fun y _ => (h1 y).continuousAt.continuousWithinAt) (fun y _ => h1 y)
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope _ (fun x => mixed F (x,y)) hs
    (fun x _ => (left h x y).continuousAt.continuousWithinAt) (fun x _ => left h x y)
  have hxy : dist (x,y) (s,t) < δ := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
      abs_of_pos (sub_pos.mpr hx.1), abs_of_pos (sub_pos.mpr hy.1)]
    constructor <;> linarith [hx.2, hy.2]
  have hm := hb hxy
  rw [hx', he, add_sub_cancel_left, add_sub_cancel_left] at hm
  exact hm

private lemma positive (h : ContDiff ℝ ∞ F) (a : ℝ)
    (hp : ∀ b, 0 ≤ F (b,b) - F (a,b) - (F (b,a) - F (a,a))) :
    0 ≤ mixed F (a,a) := by
  apply ge_of_tendsto (limit h a a)
  exact Filter.eventually_of_mem self_mem_nhdsWithin fun r hr =>
    div_nonneg (div_nonneg (hp (a+r)) (le_of_lt hr)) (le_of_lt hr)

-- Perturb the two-point difference by a third point with weight z(b−a).
-- The resulting mixed derivative is a nonnegative quadratic polynomial in z.
private lemma quadratic (h : ContDiff ℝ ∞ F) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (a z k : ℝ)
    (hp : ∀ b, 0 ≤ F (b,b) - F (a,b) - (F (b,a) - F (a,a)) +
      2*z*(b-a)*(g b - g a) + k*(z*(b-a))^2) :
    0 ≤ mixed F (a,a) + z * deriv g a + z * deriv g a + k*z*z := by
  let B : Plane → ℝ := fun t =>
    F t + z*t.1*g t.2 + z*t.2*g t.1 + (k*z*z*t.1)*t.2
  have hB : ContDiff ℝ ∞ B := by unfold B; fun_prop
  have hpos := positive hB a (fun b => by unfold B; dsimp; linarith [hp b])
  have hga := (hg.differentiable (by simp) a).hasDerivAt
  have e : (fun x => d₂ B (x,a)) = fun x =>
      d₂ F (x,a) + z*x*deriv g a + z*g x + k*z*z*x := by
    funext x
    have hi := hasDerivAt_id' a
    simpa only [mul_one] using!
      ((((right h x a).add (hga.const_mul (z*x))).add
        ((hi.const_mul z).mul_const (g x))).add (hi.const_mul (k*z*z*x))).deriv
  change 0 ≤ deriv (fun x => d₂ B (x,a)) a at hpos
  rw [e] at hpos
  have he := ((((left h a a).add
    (((hasDerivAt_id' a).const_mul z).mul_const (deriv g a))).add
      (hga.const_mul z)).add ((hasDerivAt_id' a).const_mul (k*z*z))).deriv
  simp only [mul_one] at he
  exact he ▸ hpos

private lemma collapse (hk : Smooth C K) (hs : ∀ x y, K x y = K y x)
    (hp : ∀ (I : Type) [Fintype I] (p : I → M) (w : I → ℝ), 0 ≤ gram K p w)
    (hc : ∀ x, (fun _ => x) ∈ C) (c : Curve M) (cc : c ∈ C)
    (hzero : ∀ a, mixed (pull K c c) (a,a) = 0) (s t : ℝ) (p : M) :
    K (c s) p = K (c t) p := by
  let g := fun t => K (c t) p
  have hg : ContDiff ℝ ∞ g := (hk c cc _ (hc p)).comp
    (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))
  apply is_const_of_deriv_eq_zero (hg.differentiable (by simp)) _ s t
  intro a
  have hd := discrim_le_zero (a := K p p) (b := 2 * deriv g a) (c := 0) (fun z => by
    have hq := quadratic (hk c cc c cc) hg a z (K p p) (fun b => by
      have hgram := hp (Fin 3) ![c b,c a,p] ![1,-1,z*(b-a)]
      simp [gram, Fin.sum_univ_succ, hs p (c b), hs p (c a)] at hgram
      simp only [pull, g]
      linarith [hgram])
    rw [hzero] at hq
    linarith)
  unfold discrim at hd
  nlinarith [sq_nonneg (deriv g a)]

private lemma mixed_affine (h : ContDiff ℝ ∞ F) (f g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (k s t : ℝ) :
    mixed (fun z => f z.1 + g z.2 + k*F z) (s,t) = k*mixed F (s,t) := by
  have e : (fun x => d₂ (fun z => f z.1 + g z.2 + k*F z) (x,t)) =
      fun x => deriv g t + k*d₂ F (x,t) := by
    funext x
    simpa only [zero_add] using! (((hasDerivAt_const t (f x)).add
      (hg.differentiable (by simp) t).hasDerivAt).add ((right h x t).const_mul k)).deriv
  unfold mixed
  rw [e]
  exact (((left h s t).const_mul k).const_add (deriv g t)).deriv

private lemma smooth_affine (h : ContDiff ℝ ∞ F) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℝ) :
    ContDiff ℝ ∞ (fun z : Plane => f z.1 + g z.2 + k*F z) := by
  fun_prop

variable {I : Type} [Fintype I]

private lemma gram_affine (f g : M → ℝ) (k : ℝ) (p : I → M) (w : I → ℝ) :
    gram (fun x y => f x + g y + k*K x y) p w =
    (∑ i, w i)*(∑ i, w i*f (p i)) + (∑ i, w i)*(∑ i, w i*g (p i)) + k*gram K p w := by
  let W := ∑ i, w i
  let G := ∑ i, w i * g (p i)
  have h (i : I) : (∑ j, w j * (f (p i) + g (p j) + k*K (p i) (p j))) =
      W*f (p i) + G + k*∑ j, w j*K (p i) (p j) := by
    unfold W G
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  unfold gram
  simp_rw [h]
  rw [Finset.mul_sum, Finset.sum_mul (s := Finset.univ) (f := w) (a := G),
    Finset.mul_sum (a := k) (f := fun i => w i * ∑ j, w j * K (p i) (p j)), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by unfold W; ring)

private lemma gram_center {D : M → M → ℝ} (hd : ∀ x, D x x = 0)
    (h : ∀ (J : Type) [Fintype J] (q : J → M) (v : J → ℝ),
      (∑ i, v i) = 0 → gram D q v ≤ 0) (o : M) (p : I → M) (w : I → ℝ) :
    0 ≤ gram (fun x y => (1/2)*D x o + (1/2)*D o y + (-1/2)*D x y) p w := by
  let W := ∑ i, w i
  let q : Option I → M := fun i => i.elim o p
  let v : Option I → ℝ := fun i => i.elim (-W) w
  have hq := h _ q v (by simp [Fintype.sum_option, v, W])
  have he : gram D q v = -W*(∑ i, w i * D o (p i)) +
      (-W)*(∑ i, w i * D (p i) o) + gram D p w := by
    simp only [gram, Fintype.sum_option, q, v, Option.elim_none, Option.elim_some, hd,
      mul_zero, zero_add]
    rw [add_assoc, Finset.mul_sum (a := -W) (f := fun i => w i * D (p i) o), ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [he] at hq
  rw [gram_affine (K := D) (fun x => (1/2)*D x o) (fun y => (1/2)*D o y)]
  have half (f : I → ℝ) : (∑ i, w i * ((1/2)*f i)) = (1/2)*(∑ i, w i * f i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [half (fun i => D (p i) o), half (fun i => D o (p i))]
  unfold W at hq
  linarith

variable {α : Tensor M}

private lemma extend (hc : ∀ x, (fun _ => x) ∈ C)
    (h : Primitive C α) : NullExtension C α := by
  obtain ⟨K,hk,hs,hp,ha⟩ := h
  let D := fun x y => K x x + K y y + (-2)*K x y
  have diag (c : Curve M) (cc : c ∈ C) : ContDiff ℝ ∞ (fun t => K (c t) (c t)) :=
    (hk c cc c cc).comp (contDiff_id.prodMk contDiff_id)
  have smooth : Smooth C D := fun c cc d cd =>
    smooth_affine (hk c cc d cd) (diag c cc) (diag d cd) (-2)
  refine ⟨D,smooth,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    unfold D
    rw [hs x y, add_comm (K x x)]
  · intro x
    unfold D
    ring
  · intro x y
    have h2 := hp (Fin 2) ![x,y] ![1,-1]
    simp [gram, Fin.sum_univ_succ, hs y x] at h2
    unfold D
    linarith
  · intro J _ p w hw
    unfold D
    rw [gram_affine (K := K) (fun x => K x x) (fun x => K x x), hw]
    linarith [hp J p w]
  · intro c cc hz s t p
    have he := collapse hk hs hp hc c cc (fun a => (ha c cc c cc a a rfl).trans (hz a)) s t
    have hdiag : K (c s) (c s) = K (c t) (c t) :=
      (he (c s)).trans ((hs (c t) (c s)).trans (he (c t)))
    unfold D
    rw [hdiag, he p]
  · intro c cc d cd s t hst
    have he : mixed (pull D c d) (s,t) = -2 * mixed (pull K c d) (s,t) :=
      mixed_affine (hk c cc d cd) (fun x => K (c x) (c x)) _ (diag d cd) (-2) s t
    rw [← ha c cc d cd s t hst, ← he]
    exact limit (smooth c cc d cd) s t

private lemma recover (hc : ∀ x, (fun _ => x) ∈ C)
    (h : NullExtension C α) : Primitive C α := by
  obtain ⟨D,hd,hs,hz,_,hn,_,ha⟩ := h
  rcases isEmpty_or_nonempty M with h0 | ⟨⟨o⟩⟩
  · exact ⟨fun _ _ => 0, fun c _ => isEmptyElim (c 0), fun _ _ => rfl,
      by intros; simp [gram], fun c _ => isEmptyElim (c 0)⟩
  let K := fun x y => (1/2)*D x o + (1/2)*D o y + (-1/2)*D x y
  have leftSmooth (c : Curve M) (cc : c ∈ C) :
      ContDiff ℝ ∞ (fun t => (1/2)*D (c t) o) :=
    contDiff_const.mul ((hd c cc _ (hc o)).comp
      (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ)))))
  have rightSmooth (c : Curve M) (cc : c ∈ C) :
      ContDiff ℝ ∞ (fun t => (1/2)*D o (c t)) :=
    contDiff_const.mul ((hd _ (hc o) c cc).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id))
  have smooth : Smooth C K := fun c cc d cd =>
    smooth_affine (hd c cc d cd) (leftSmooth c cc) (rightSmooth d cd) (-1/2)
  refine ⟨K, smooth, ?_, fun _ _ => gram_center hz hn o, ?_⟩
  · intro x y
    unfold K
    rw [hs x o, hs y o, hs x y, add_comm ((1/2)*D o x)]
  · intro c cc d cd s t hst
    have he : mixed (pull K c d) (s,t) = (-1/2)*mixed (pull D c d) (s,t) :=
      mixed_affine (hd c cc d cd) (fun x => (1/2)*D (c x) o) _ (rightSmooth d cd) (-1/2) s t
    rw [he, tendsto_nhds_unique (limit (hd c cc d cd) s t) (ha c cc d cd s t hst)]
    ring

-- An obstruction at all ranks, specialized to the plane: all vertical
-- lines collapse, so all horizontal lines have the same measurements.
private lemma constantWeight (w : ℝ → ℝ) (h : Primitive smoothCurves (weighted w)) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ y, w y = a := by
  obtain ⟨K,hk,hs,hp,ha⟩ := h
  let u : ℝ → Curve Plane := fun y t => (t,y)
  let v : ℝ → Curve Plane := fun x t => (x,t)
  have hu (y : ℝ) : u y ∈ smoothCurves := by
    change ContDiff ℝ ∞ (fun x : ℝ => (x,y))
    exact contDiff_id.prodMk contDiff_const
  have hv (x : ℝ) : v x ∈ smoothCurves := by
    change ContDiff ℝ ∞ (fun y : ℝ => (x,y))
    exact contDiff_const.prodMk contDiff_id
  have hconst (p : Plane) : (fun _ => p) ∈ smoothCurves := by
    change ContDiff ℝ ∞ (fun _ : ℝ => p)
    exact contDiff_const
  have hvz (x r : ℝ) : mixed (pull K (v x) (v x)) (r,r) = 0 := by
    rw [ha _ (hv x) _ (hv x) r r rfl]
    simp [weighted, v]
  have eq (x s t : ℝ) (p : Plane) : K (x,s) p = K (x,t) p :=
    collapse hk hs hp hconst _ (hv x) (hvz x) s t p
  have horiz (y : ℝ) : mixed (pull K (u y) (u y)) (0,0) = w y := by
    rw [ha _ (hu y) _ (hu y) 0 0 rfl]
    simp [weighted, u]
  refine ⟨w 0, ?_, ?_⟩
  · rw [← horiz 0]
    apply positive (hk _ (hu 0) _ (hu 0))
    intro b
    have h2 := hp (Fin 2) ![u 0 b,u 0 0] ![1,-1]
    simp [gram, Fin.sum_univ_succ] at h2
    unfold pull
    dsimp
    linarith
  · intro y
    have he : pull K (u y) (u y) = pull K (u 0) (u 0) := by
      funext z
      change K (z.1,y) (z.2,y) = K (z.1,0) (z.2,0)
      rw [eq z.1 y 0, hs (z.1,0) (z.2,y), eq z.2 y 0, hs]
    rw [← horiz y, ← horiz 0, he]

private lemma linearKernel (a : ℝ) (ha : 0 ≤ a) :
    Primitive smoothCurves (weighted (fun _ => a)) := by
  let K := fun x y : Plane => a*x.1*y.1
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · intro c cc d cd
    change ContDiff ℝ ∞ c at cc
    change ContDiff ℝ ∞ d at cd
    exact (contDiff_const.mul (cc.fst.comp contDiff_fst)).mul (cd.fst.comp contDiff_snd)
  · intro x y
    unfold K
    ring
  · intro J _ p w
    have eq : gram K p w = a * (∑ i, w i * (p i).1)^2 := by
      unfold gram K
      rw [sq, ← mul_assoc, Finset.mul_sum (a := a), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum, Finset.mul_sum (a := a * _)]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [eq]
    exact mul_nonneg ha (sq_nonneg _)
  · intro c cc d cd s t _
    change ContDiff ℝ ∞ c at cc
    change ContDiff ℝ ∞ d at cd
    have dh := (cd.fst.differentiable (by simp) t).hasDerivAt
    have ch := (cc.fst.differentiable (by simp) s).hasDerivAt
    have eq : (fun r => d₂ (pull K c d) (r,t)) =
        fun r => a*(c r).1*deriv (fun z => (d z).1) t := by
      funext r
      exact (dh.const_mul (a*(c r).1)).deriv
    unfold mixed
    rw [eq]
    exact ((ch.const_mul a).mul_const (deriv (fun z => (d z).1) t)).deriv

private lemma classify (w : ℝ → ℝ) :
    Primitive smoothCurves (weighted w) ↔ ∃ a : ℝ, 0 ≤ a ∧ ∀ y, w y = a := by
  refine ⟨constantWeight w, ?_⟩
  rintro ⟨a,ha,he⟩
  rw [show w = fun _ => a from funext he]
  exact linearKernel a ha

end Proof_S_mo_203349
open Proof_S_mo_203349

theorem OMA.solution : type_of% @OMA.S_mo_203349.main := by
  refine ⟨fun _ _ hc _ => ⟨extend hc, recover hc⟩, classify, ?_, ?_⟩
  · intro c s
    unfold weighted
    rw [mul_assoc, ← sq]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro h
    obtain ⟨a,_,he⟩ := constantWeight _ h
    have h0 := he 0
    have h1 := he 1
    norm_num at h0 h1
    linarith
