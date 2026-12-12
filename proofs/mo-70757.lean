import OMAStatements.S_mo_70757

/-!
# The semi-infinite Fibonacci return amplitude and its RMS

Source: https://mathoverflow.net/questions/70757 (Robin Saunders).
Credit: @SimonkingCat
-/

open Filter Topology Real MeasureTheory
open scoped Interval BigOperators
noncomputable section
namespace OMA.S_mo_70757

namespace Interface

def echo (e : Interface) (u : ℂ) : ℂ := (e.f : ℂ) +
  (e.coeff : ℂ) * e.z * u / (1 - e.b * e.z * u)


def weight (e : Interface) (t : ℝ) : ℝ := e.f + e.coeff * t / (1-e.b*t)


lemma coeff_nonneg (e : Interface) : 0 ≤ e.coeff :=
  mul_nonneg (sub_nonneg.mpr e.f1) (sub_nonneg.mpr e.b1)


lemma term_bound (e : Interface) {u : ℂ} {t : ℝ} (h : ‖u‖ ≤ t) :
    ‖(e.b : ℂ) * e.z * u‖ ≤ e.b*t := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg e.b0, e.phase, mul_one]
  exact mul_le_mul_of_nonneg_left h e.b0


lemma denom_pos (e : Interface) (hb : e.b < 1) {t : ℝ} (ht : t ≤ 1) : 0 < 1-e.b*t := by
  have h := mul_le_mul_of_nonneg_left ht e.b0
  linarith


lemma denom_bound (e : Interface) {u : ℂ} {t : ℝ} (h : ‖u‖ ≤ t) :
    1-e.b*t ≤ ‖1-(e.b : ℂ)*e.z*u‖ := by
  have hc := e.term_bound h
  have htri := norm_sub_norm_le (1:ℂ) ((e.b : ℂ)*e.z*u)
  simp only [norm_one] at htri
  linarith


lemma denom_ne (e : Interface) (hb : e.b < 1) {u : ℂ} {t : ℝ} (hu : ‖u‖ ≤ t) (ht : t ≤ 1) :
    1-(e.b : ℂ)*e.z*u ≠ 0 := by
  exact norm_pos_iff.mp ((e.denom_pos hb ht).trans_le (e.denom_bound hu))


lemma weight_mem (e : Interface) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ e.weight t ∧ e.weight t ≤ 1 := by
  rcases eq_or_lt_of_le e.b1 with hb | hb
  · simp [weight, coeff, hb, e.f0, e.f1]
  have hd := e.denom_pos hb ht1
  constructor
  · exact add_nonneg e.f0 (div_nonneg (mul_nonneg e.coeff_nonneg ht0) hd.le)
  · unfold weight coeff
    rw [← le_sub_iff_add_le', div_le_iff₀ hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr e.f1) (sub_nonneg.mpr ht1)]


lemma echo_bound (e : Interface) {u : ℂ} {t : ℝ} (hu : ‖u‖ ≤ t) (ht1 : t ≤ 1) :
    ‖e.echo u‖ ≤ e.weight t := by
  rcases eq_or_lt_of_le e.b1 with hb | hb
  · simp [echo, weight, coeff, hb, Real.norm_eq_abs, abs_of_nonneg e.f0]
  have hd := e.denom_pos hb ht1
  unfold echo weight
  calc
    _ ≤ ‖(e.f:ℂ)‖ + ‖(e.coeff:ℂ)*e.z*u / (1-(e.b:ℂ)*e.z*u)‖ := norm_add_le _ _
    _ ≤ _ := by
      simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg e.f0,
        abs_of_nonneg e.coeff_nonneg, e.phase, mul_one, add_le_add_iff_left]
      exact div_le_div₀ (mul_nonneg e.coeff_nonneg ((norm_nonneg _).trans hu))
        (mul_le_mul_of_nonneg_left hu e.coeff_nonneg) hd (e.denom_bound hu)


lemma difference (e : Interface) {u v : ℂ} {t s : ℝ} (hu : ‖u‖ ≤ t) (hv : ‖v‖ ≤ s)
    (ht : t ≤ 1) (hs : s ≤ 1) (hdiff : ‖u-v‖ ≤ t-s) :
    ‖e.echo u - e.echo v‖ ≤ e.weight t-e.weight s := by
  rcases eq_or_lt_of_le e.b1 with hb | hb
  · simp [echo, weight, coeff, hb]
  have htu := e.denom_ne hb hu ht
  have hsv := e.denom_ne hb hv hs
  have ht' := e.denom_pos hb ht
  have hs' := e.denom_pos hb hs
  have idC : e.echo u-e.echo v = (e.coeff:ℂ)*e.z*(u-v) /
      ((1-(e.b:ℂ)*e.z*u)*(1-(e.b:ℂ)*e.z*v)) := by
    unfold echo
    rw [add_sub_add_left_eq_sub, div_sub_div _ _ htu hsv]
    congr 1
    ring
  have idR : e.weight t-e.weight s = e.coeff*(t-s)/((1-e.b*t)*(1-e.b*s)) := by
    unfold weight
    rw [add_sub_add_left_eq_sub, div_sub_div _ _ (ne_of_gt ht') (ne_of_gt hs')]
    congr 1
    ring
  rw [idC, idR, norm_div, norm_mul, norm_mul, norm_mul]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg e.coeff_nonneg, e.phase, mul_one]
  exact div_le_div₀ (mul_nonneg e.coeff_nonneg ((norm_nonneg _).trans hdiff))
    (mul_le_mul_of_nonneg_left hdiff e.coeff_nonneg) (mul_pos ht' hs')
    (mul_le_mul (e.denom_bound hu) (e.denom_bound hv) hs'.le (norm_nonneg _))

end Interface

/-- Any returning ray either reflects at once, or makes n+1 returns to this
interface from the right, succeeding in escaping to the left on the last one.
Products expand over all independent choices of the n+1 tail paths. -/
def returns (e : Interface) (u : ℂ) : ℂ :=
  (e.f : ℂ) + ∑' n : ℕ, (e.coeff:ℂ)*e.z*u*((e.b:ℂ)*e.z*u)^n

def paths : List Interface → ℂ
  | [] => 0
  | e::w => returns e (paths w)

def evaluate : List Interface → ℂ → ℂ
  | [], u => u
  | e::w, u => e.echo (evaluate w u)

def mass : List Interface → ℝ → ℝ
  | [], t => t
  | e::w, t => e.weight (mass w t)

theorem echo_paths (e : Interface) {u : ℂ} (h : ‖u‖ ≤ 1) : returns e u = e.echo u := by
  rcases eq_or_lt_of_le e.b1 with hb | hb
  · simp [returns, Interface.echo, Interface.coeff, hb]
  have hlt : ‖(e.b:ℂ)*e.z*u‖ < 1 := by
    simpa using (e.term_bound h).trans_lt (by simpa using hb : e.b*1 < 1)
  unfold returns Interface.echo
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hlt, div_eq_mul_inv]

theorem mass_mem (w : List Interface) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ mass w t ∧ mass w t ≤ 1 := by
  induction w with
  | nil => exact ⟨h0,h1⟩
  | cons e w ih => exact e.weight_mem ih.1 ih.2

theorem evaluate_bound (w : List Interface) {t : ℝ} {u : ℂ} (h : ‖u‖ ≤ t) (h1 : t ≤ 1) :
    ‖evaluate w u‖ ≤ mass w t := by
  induction w with
  | nil => exact h
  | cons e w ih => exact e.echo_bound ih (mass_mem w ((norm_nonneg _).trans h) h1).2

theorem evaluate_difference (w : List Interface) {t s : ℝ} {u v : ℂ}
    (hu : ‖u‖ ≤ t) (hv : ‖v‖ ≤ s) (ht : t ≤ 1) (hs : s ≤ 1) (h : ‖u-v‖ ≤ t-s) :
    ‖evaluate w u-evaluate w v‖ ≤ mass w t-mass w s := by
  induction w with
  | nil => exact h
  | cons e w ih =>
    exact e.difference (evaluate_bound w hu ht) (evaluate_bound w hv hs)
      (mass_mem w ((norm_nonneg _).trans hu) ht).2
      (mass_mem w ((norm_nonneg _).trans hv) hs).2 ih

theorem evaluate_append (u v : List Interface) (x : ℂ) :
    evaluate (u++v) x = evaluate u (evaluate v x) := by
  induction u with
  | nil => rfl
  | cons e u ih => simp only [List.cons_append, evaluate, ih]

theorem mass_append (u v : List Interface) (t : ℝ) :
    mass (u++v) t = mass u (mass v t) := by
  induction u with
  | nil => rfl
  | cons e u ih => simp only [List.cons_append, mass, ih]

theorem paths_eq (w : List Interface) : paths w = evaluate w 0 := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    simp only [paths, evaluate, ih]
    apply echo_paths
    exact (evaluate_bound w (t:=0) (u:=0) (by simp) (by norm_num)).trans
      (mass_mem w (le_refl 0) (by norm_num)).2

theorem prefix_difference (u v : List Interface) :
    ‖paths (u++v)-paths u‖ ≤ mass (u++v) 0-mass u 0 := by
  simp only [paths_eq, evaluate_append, mass_append]
  have h := evaluate_bound v (u:=0) (t:=0) (by simp) (by norm_num)
  exact evaluate_difference u h (by simp) (mass_mem v (le_refl 0) (by norm_num)).2
    (by norm_num) (by simpa using h)

theorem reflected_limit (w : ℕ → List Interface) (h : ∀ n, ∃ v, w (n+1)=w n++v) :
    ∃ a : ℂ, Tendsto (fun n => paths (w n)) atTop (𝓝 a) := by
  have hpref : ∀ {n m : ℕ}, n ≤ m → ∃ v, w m=w n++v := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨[],by simp⟩
    | succ m hnm ih =>
      obtain ⟨v,hv⟩ := ih
      obtain ⟨v',hv'⟩ := h m
      exact ⟨v++v',by rw [hv',hv,List.append_assoc]⟩
  let c : ℕ → ℝ := fun n => mass (w n) 0
  have hd {n m : ℕ} (hnm : n ≤ m) : ‖paths (w m)-paths (w n)‖ ≤ c m-c n := by
    rcases hpref hnm with ⟨v,hv⟩
    simpa [c,hv] using prefix_difference (w n) v
  have hm : Monotone c := by
    intro n m hnm
    linarith [(norm_nonneg _).trans (hd hnm)]
  have hbound : BddAbove (Set.range c) :=
    ⟨1, by rintro _ ⟨n,rfl⟩; exact (mass_mem (w n) (le_refl 0) (by norm_num)).2⟩
  have hc := (tendsto_atTop_ciSup hm hbound).cauchySeq
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.2
  intro ε hε
  rcases Metric.cauchySeq_iff'.1 hc ε hε with ⟨N,hN⟩
  refine ⟨N,fun n hn => ?_⟩
  have hh := hN n hn
  rw [dist_eq_norm]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm hn))] at hh
  exact (hd hn).trans_lt hh

theorem tuple_sums {α : Type} (f : α → ℂ) (hf : Summable fun a => ‖f a‖) (n : ℕ) :
    Summable (fun x => ‖tupleWeight f n x‖) ∧
    (∑' x, ‖tupleWeight f n x‖) = (∑' a, ‖f a‖)^n ∧
    (∑' x, tupleWeight f n x) = (∑' a, f a)^n := by
  induction n with
  | zero =>
    change Summable (fun _ : Unit => ‖(1:ℂ)‖) ∧ _ ∧ _
    exact ⟨(hasSum_fintype _).summable,by simp [Tuple,tupleWeight],by simp [Tuple,tupleWeight]⟩
  | succ n ih =>
    obtain ⟨hs,hn,hc⟩ := ih
    constructor
    · exact hf.mul_norm hs
    constructor
    · change (∑' x : α × Tuple α n, ‖f x.1 * tupleWeight f n x.2‖) = _
      simp only [norm_mul]
      rw [← hf.tsum_mul_tsum hs (hf.mul_of_nonneg hs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)),hn,pow_succ']
    · change (∑' x : α × Tuple α n, f x.1 * tupleWeight f n x.2) = _
      rw [← tsum_mul_tsum_of_summable_norm hf hs,hc,pow_succ']

lemma factor_norm (e : Interface) (n : ℕ) : ‖factor e (n+1)‖ = e.coeff * e.b^n := by
  simp [factor,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg e.coeff_nonneg,abs_of_nonneg e.b0,e.phase]

lemma weight_sum (e : Interface) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Summable (fun n => ‖factor e n‖*t^n) ∧
    (∑' n, ‖factor e n‖*t^n) = e.weight t := by
  let a := fun n => ‖factor e n‖*t^n
  have hsucc (n : ℕ) : a (n+1)=e.coeff*t*(e.b*t)^n := by
    simp [a,factor_norm,pow_succ,mul_pow]; ring
  have hs : Summable fun n => a (n+1) := by
    rcases eq_or_lt_of_le e.b1 with hb | hb
    · simp [hsucc,Interface.coeff,hb]
    · have hh := e.denom_pos hb ht1
      have hr : |e.b*t| < 1 := by rw [abs_of_nonneg (mul_nonneg e.b0 ht0)]; linarith
      simpa only [hsucc] using (summable_geometric_of_abs_lt_one hr).mul_left (e.coeff*t)
  have hsAll : Summable a := (summable_nat_add_iff 1).mp hs
  refine ⟨hsAll,?_⟩
  change (∑' n, a n) = _
  rw [hsAll.tsum_eq_zero_add, show a 0=e.f by simp [a,factor,Real.norm_eq_abs,abs_of_nonneg e.f0] ]
  simp only [hsucc,Interface.weight,add_right_inj]
  rcases eq_or_lt_of_le e.b1 with hb | hb
  · simp [Interface.coeff,hb]
  · have hh := e.denom_pos hb ht1
    have hr : |e.b*t| < 1 := by rw [abs_of_nonneg (mul_nonneg e.b0 ht0)]; linarith
    rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hr,div_eq_mul_inv]

lemma complex_sum (e : Interface) (u : ℂ)
    (hs : Summable fun n => factor e n * u^n) :
    (∑' n, factor e n*u^n) = returns e u := by
  rw [hs.tsum_eq_zero_add]
  simp only [factor, pow_zero, mul_one, returns, add_right_inj]
  apply tsum_congr
  intro n
  simp [pow_succ,mul_pow]; ring

set_option maxHeartbeats 1000000 in
theorem histories_sum (w : List Interface) :
    Summable (fun a => ‖ray w a‖) ∧
    (∑' a, ‖ray w a‖) = mass w 0 ∧ (∑' a, ray w a) = paths w := by
  induction w with
  | nil =>
    change Summable (fun x : Empty => ‖x.elim (C:=ℂ)‖) ∧ _ ∧ _
    exact ⟨(hasSum_fintype _).summable,by simp [History,ray,mass],by simp [History,ray,paths]⟩
  | cons e w ih =>
    obtain ⟨hs,hm,hp⟩ := ih
    have hmass := mass_mem w (le_refl 0) (by norm_num)
    have hwt := weight_sum e hmass.1 hmass.2
    have hnorm (n : ℕ) : (∑' x, ‖factor e n*tupleWeight (ray w) n x‖) =
        ‖factor e n‖*(mass w 0)^n := by
      simp only [norm_mul,tsum_mul_left,(tuple_sums _ hs n).2.1,hm]
    have habs : Summable (fun a : History (e::w) => ‖ray (e::w) a‖) := by
      apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2
      constructor
      · intro n
        simpa only [ray,norm_mul] using ((tuple_sums _ hs n).1.mul_left ‖factor e n‖)
      · simpa only [ray,hnorm] using hwt.1
    refine ⟨habs,?_,?_⟩
    · change (∑' a : Σ n : ℕ, Tuple (History w) n, ‖ray (e::w) a‖) = _
      rw [habs.tsum_sigma]
      simpa only [ray,hnorm,mass] using hwt.2
    · change (∑' a : Σ n : ℕ, Tuple (History w) n, ray (e::w) a) = _
      rw [habs.of_norm.tsum_sigma]
      have hc (n : ℕ) : (∑' x : Tuple (History w) n, ray (e::w) ⟨n,x⟩) =
          factor e n*(paths w)^n := by
        simp only [ray,tsum_mul_left,(tuple_sums _ hs n).2.2,hp]
      simp only [hc,paths]
      apply complex_sum
      simpa only [hc] using habs.of_norm.sigma

theorem matrix_local (e : Interface) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    e.matrix 1 0*u+e.matrix 1 1 ≠ 0 ∧
    e.matrix 0 0*u + e.matrix 0 1 =
      e.echo u*(e.matrix 1 0*u+e.matrix 1 1) := by
  rcases eq_or_lt_of_le e.b1 with hb | hb
  · simp [Interface.matrix, Interface.echo, Interface.coeff,hb]
  have hd := e.denom_ne hb hu (le_refl _)
  have hh : e.echo u*(1-(e.b:ℂ)*e.z*u) = (1-e.f-e.b)*e.z*u + e.f := by
    rw [Interface.echo, add_mul, div_mul_cancel₀ _ hd]
    unfold Interface.coeff
    push_cast
    ring
  rw [Interface.matrix,if_neg (ne_of_lt hb)]
  change (-(e.b:ℂ)*e.z*u+1 ≠ 0) ∧
    (1-(e.f:ℂ)-e.b)*e.z*u+e.f = e.echo u*(-(e.b:ℂ)*e.z*u+1)
  have heq : -(e.b:ℂ)*e.z*u+1 = 1-(e.b:ℂ)*e.z*u := by ring
  rw [heq]
  exact ⟨hd,hh.symm⟩

theorem column (w : List Interface) : product w 1 1 ≠ 0 ∧
    product w 0 1 = paths w * product w 1 1 := by
  induction w with
  | nil => simp [product,paths]
  | cons e w ih =>
    have hn : ‖paths w‖ ≤ 1 := by
      rw [paths_eq]
      exact (evaluate_bound w (t:=0) (u:=0) (by simp) (by norm_num)).trans
        (mass_mem w (le_refl 0) (by norm_num)).2
    have hm := matrix_local e hn
    have hprod : product (e::w) = e.matrix * product w := rfl
    have h0 : product (e::w) 0 1 =
        (e.matrix 0 0*paths w+e.matrix 0 1)*product w 1 1 := by
      rw [hprod, Matrix.mul_apply, Fin.sum_univ_two, ih.2]
      ring
    have h1 : product (e::w) 1 1 =
        (e.matrix 1 0*paths w+e.matrix 1 1)*product w 1 1 := by
      rw [hprod, Matrix.mul_apply, Fin.sum_univ_two, ih.2]
      ring
    constructor
    · rw [h1]; exact mul_ne_zero hm.1 ih.1
    · rw [h0,h1,hm.2,paths,echo_paths e hn,mul_assoc]

theorem interfaces_append (I : Medium → Medium → Interface) (a : Medium) (u v : List Medium) :
    interfaces I a (u++v) = interfaces I a u ++ interfaces I (lastFrom a u) v := by
  induction u generalizing a with
  | nil => rfl
  | cons e w ih => simp [interfaces,lastFrom,ih]

theorem fibBlock_rec (I : Medium → Medium → Interface) (n : ℕ) (a : Medium) :
    fibBlock I (n+2) a = fibBlock I (n+1) a * fibBlock I n (lastFrom a (fib (n+1))) := by
  simp [fibBlock,fib,interfaces_append,product,List.map_append,List.prod_append]

theorem project_paths (w : List Interface) : amp (product w) = paths w := by
  rw [amp,(column w).2,mul_div_cancel_right₀ _ (column w).1]

def fibPaths (I : Medium → Medium → Interface) (n : ℕ) :=
  paths (interfaces I .air (fib n))

theorem fibPaths_tendsto (I : Medium → Medium → Interface) :
    ∃ a : ℂ, Tendsto (fibPaths I) atTop (𝓝 a) := by
  apply reflected_limit
  intro n
  cases n with
  | zero => exact ⟨[I .zero .one],rfl⟩
  | succ n => exact ⟨_,interfaces_append I .air (fib (n+1)) (fib n)⟩

def rms (a : ℂ) : ℝ :=
  sqrt ((∫ θ in (0:ℝ)..(2*π), (waveform a θ)^2)/(2*π))

theorem rms_norm (a : ℂ) : rms a = ‖a‖ / sqrt 2 := by
  have hcos : (∫ x in (0:ℝ)..(2*π), (cos x)^2) = π := by
    simp [integral_cos_sq]
  have hsin : (∫ x in (0:ℝ)..(2*π), (sin x)^2) = π := by
    simp [integral_sin_sq]
  have hcross : (∫ x in (0:ℝ)..(2*π), sin x * cos x) = 0 := by
    simp [integral_sin_mul_cos₁]
  have hi : (∫ θ in (0:ℝ)..(2*π), (waveform a θ)^2) =
      a.re^2 * π + a.im^2 * π := by
    calc
      _ = ∫ θ in (0:ℝ)..(2*π), ((a.re^2*(cos θ)^2 + a.im^2*(sin θ)^2) -
          (2*a.re*a.im)*(sin θ*cos θ)) := by
        apply intervalIntegral.integral_congr
        intro x _
        unfold waveform
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub,intervalIntegral.integral_add]
        · simp only [intervalIntegral.integral_const_mul, hcross, hcos, hsin, mul_zero, sub_zero]
        all_goals apply Continuous.intervalIntegrable; fun_prop
  have h : (a.re^2*π+a.im^2*π)/(2*π) = ‖a‖^2/2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    field_simp [ne_of_gt pi_pos]
  rw [rms,hi,h,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

theorem timeRms_eq (a : ℂ) {speed lam : ℝ} (hc : 0 < speed) (hl : 0 < lam) :
    timeRms a speed lam = ‖a‖/sqrt 2 := by
  have hω : 2*π*speed/lam ≠ 0 := by positivity
  have hτ : (2*π*speed/lam)*(lam/speed) = 2*π := by
    field_simp
  rw [← rms_norm a]
  unfold timeRms rms
  congr 1
  rw [intervalIntegral.integral_comp_mul_left (fun θ => (waveform a θ)^2) hω, mul_zero,hτ,
    smul_eq_mul]
  field_simp

lemma fibInterfaces_prefix (I : Medium → Medium → Interface) {n m : ℕ} (h : n ≤ m) :
    ∃ v, interfaces I .air (fib m) = interfaces I .air (fib n) ++ v := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ m _ ih =>
    obtain ⟨v,hv⟩ := ih
    have hs : ∃ v', interfaces I .air (fib (m+1)) = interfaces I .air (fib m) ++ v' := by
      cases m with
      | zero => exact ⟨[I .zero .one],rfl⟩
      | succ k => exact ⟨_,interfaces_append I .air (fib (k+1)) (fib k)⟩
    obtain ⟨v',hv'⟩ := hs
    exact ⟨v++v',by rw [hv',hv,List.append_assoc]⟩

lemma error_bound (I : Medium → Medium → Interface) {R : ℂ}
    (h : Tendsto (fibPaths I) atTop (𝓝 R)) (n : ℕ) :
    ‖R-fibPaths I n‖ ≤ 1-mass (interfaces I .air (fib n)) 0 := by
  apply le_of_tendsto ((h.sub (tendsto_const_nhds (x:=fibPaths I n))).norm)
  filter_upwards [eventually_ge_atTop n] with m hmn
  rcases fibInterfaces_prefix I hmn with ⟨v,hv⟩
  change ‖paths (interfaces I .air (fib m))-paths (interfaces I .air (fib n))‖ ≤ _
  rw [hv]
  have hp := prefix_difference (interfaces I .air (fib n)) v
  have hb := (mass_mem (interfaces I .air (fib n)++v) (le_refl 0) (by norm_num)).2
  linarith

end OMA.S_mo_70757

open OMA.S_mo_70757

theorem OMA.solution : type_of% @OMA.S_mo_70757.main := by
  intro P Λ lam
  dsimp only
  let I := interface P Λ lam.val
  let W := fun n => interfaces I .air (fib n)
  have hr (n : ℕ) : (∑' h, ray (W n) h) = fibPaths I n := (histories_sum (W n)).2.2
  have hm (n : ℕ) : amp (fibBlock I n .air) = fibPaths I n := project_paths (W n)
  refine ⟨fibBlock_rec I,?_,?_⟩
  · intro n
    refine ⟨(histories_sum (W n)).1,?_,(column (W n)).1,(hr n).trans (hm n).symm⟩
    exact ((histories_sum (W n)).2.1.le).trans (mass_mem (W n) (le_refl 0) (by norm_num)).2
  · obtain ⟨R,hR⟩ := fibPaths_tendsto I
    refine ⟨R,?_,?_,?_,fun c => timeRms_eq R c.2 lam.2⟩
    · change Tendsto (fun n => ∑' h, ray (W n) h) atTop _
      simpa only [hr] using hR
    · change Tendsto (fun n => amp (fibBlock I n .air)) atTop _
      simpa only [hm] using hR
    · intro n
      change ‖R-amp (fibBlock I n .air)‖ ≤ 1 - ∑' h, ‖ray (W n) h‖
      rw [hm,(histories_sum (W n)).2.1]
      exact error_bound I hR n
