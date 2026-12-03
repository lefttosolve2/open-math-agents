import OMAStatements.S_mo_464197
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

open Set Filter Complex
open scoped Topology
namespace Rare464197
noncomputable def w (t : ℝ) (x : ℤ) : ℂ := Complex.exp (↑((x : ℝ) * t) * Complex.I)
noncomputable def tf (f : ℤ → ℝ) (t : ℝ) : ℂ := ∑' x : ℤ, (f x : ℂ) * w t x
noncomputable def g (x : ℤ) : ℝ := (1 / 2 : ℝ) ^ x.natAbs
noncomputable def m (x : ℤ) : ℝ := (if x = 0 then 13 / 16 else 0) + g x / 16
lemma g_pos (x : ℤ) : 0 < g x := by unfold g; positivity
lemma g_even (x : ℤ) : g (-x) = g x := by simp [g]
lemma g_hasSum : HasSum g 3 := by
  have hn : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    convert! hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) using 1 <;> norm_num
  have hpos : HasSum (fun n : ℕ => g (n : ℤ)) 2 := by simpa [g] using hn
  have hneg : HasSum (fun n : ℕ => g (-(n : ℤ))) 2 := by simpa [g] using hn
  convert! hpos.of_nat_of_neg hneg using 1 <;> norm_num [g]
lemma m_zero : m 0 = 7 / 8 := by norm_num [m,g]
lemma m_even (x : ℤ) : m (-x) = m x := by simp [m,g]
lemma m_pos (x : ℤ) : 0 < m x := by
  have hg := g_pos x
  unfold m
  split_ifs <;> positivity
lemma m_hasSum : HasSum m 1 := by
  have hδ : HasSum (fun x : ℤ => if x = 0 then (13 / 16 : ℝ) else 0) (13 / 16) := hasSum_ite_eq 0 _
  convert! hδ.add (g_hasSum.div_const 16) using 1 <;> norm_num
lemma m_nat {s : ℕ} (hs : 0 < s) : m (s : ℤ) = (1 / 2 : ℝ) ^ s / 16 := by
  simp [m,g, Nat.ne_of_gt hs]
lemma m_small {ε : ℝ} (hε : 0 < ε) : ∃ s : ℕ, 0 < s ∧ m (s : ℤ) < ε := by
  have ht : Tendsto (fun s : ℕ => (1 / 2 : ℝ) ^ s / 16) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).div_const 16
  obtain ⟨s, hs, hεs⟩ := ((eventually_gt_atTop 0).and ((tendsto_order.mp ht).2 ε hε)).exists
  exact ⟨s,hs, by simpa [m_nat hs] using hεs⟩
lemma w_zero (t : ℝ) : w t 0 = 1 := by simp [w]
lemma w_norm (t : ℝ) (x : ℤ) : ‖w t x‖ = 1 := by simp [w, Complex.norm_exp, Complex.mul_re]
lemma w_neg (t : ℝ) (x : ℤ) : w t (-x) = (starRingEnd ℂ) (w t x) := by
  unfold w
  rw [← Complex.exp_conj]
  congr 1
  simp
lemma tf_summable {f : ℤ → ℝ} (hf : ∀ x, 0 ≤ f x) (hs : Summable f) (t : ℝ) :
    Summable (fun x : ℤ => (f x : ℂ) * w t x) := by
  apply Summable.of_norm_bounded hs
  intro x
  simp [norm_mul,w_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf x)]
lemma tf_conj {f : ℤ → ℝ} (he : ∀ x, f (-x) = f x) (t : ℝ) :
    (starRingEnd ℂ) (tf f t) = tf f t := by
  unfold tf
  rw [Complex.conj_tsum]
  calc
    (∑' x : ℤ, (starRingEnd ℂ) ((f x : ℂ) * w t x)) =
        ∑' x : ℤ, (f (-x) : ℂ) * w t (-x) := by
      apply tsum_congr
      intro x
      simp [map_mul,he x,w_neg]
    _ = ∑' x : ℤ, (f x : ℂ) * w t x := by
      convert! (Equiv.neg ℤ).tsum_eq (fun x : ℤ => (f x : ℂ) * w t x) using 1
lemma tf_real {f : ℤ → ℝ} (he : ∀ x, f (-x) = f x) (t : ℝ) :
    tf f t = ((tf f t).re : ℂ) := (Complex.conj_eq_iff_re.mp (tf_conj he t)).symm
lemma tf_g_bound (t : ℝ) : ‖tf g t‖ ≤ 3 := by
  have he (x : ℤ) : ‖(g x : ℂ) * w t x‖ = g x := by
    simp [norm_mul,w_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (g_pos x)]
  have hs : Summable (fun x : ℤ => ‖(g x : ℂ) * w t x‖) := by simpa only [he] using g_hasSum.summable
  calc
    ‖tf g t‖ ≤ ∑' x : ℤ, ‖(g x : ℂ) * w t x‖ := norm_tsum_le_tsum_norm hs
    _ = 3 := by simpa only [he] using g_hasSum.tsum_eq

lemma spike_wave_hasSum (s : ℤ) (a t : ℝ) :
    HasSum (fun x : ℤ => ((if x = s then a else 0 : ℝ) : ℂ) * w t x) ((a : ℂ) * w t s) := by
  convert! hasSum_ite_eq s ((a : ℂ) * w t s) using 1
  funext x
  by_cases hx : x = s <;> simp [hx]
lemma m_tf (t : ℝ) : tf m t = (13 / 16 : ℂ) + tf g t / 16 := by
  have hd := spike_wave_hasSum 0 (13 / 16) t
  have hg := (tf_summable (fun x => (g_pos x).le) g_hasSum.summable t).hasSum.div_const 16
  have hh : HasSum (fun x : ℤ => (m x : ℂ) * w t x) ((13 / 16 : ℂ) + tf g t / 16) := by
    convert! hd.add hg using 1
    · funext x
      by_cases hx : x = 0 <;> simp [m,hx] <;> ring
    · simp [w_zero,tf]
  exact hh.tsum_eq
noncomputable def c (t : ℝ) : ℝ := (tf m t).re
lemma c_lower (t : ℝ) : 1 / 2 ≤ c t := by
  have hnorm := (Complex.abs_re_le_norm (tf g t)).trans (tf_g_bound t)
  have hlow := (abs_le.mp hnorm).1
  have he := congrArg Complex.re (m_tf t)
  norm_num at he
  dsimp [c]
  linarith
lemma tf_m (t : ℝ) : tf m t = (c t : ℂ) := tf_real m_even t

def v (s x : ℤ) : ℝ :=
  (if x = s then 1 else 0) + (if x = -s then 1 else 0) - (if x = 0 then 2 else 0)
lemma v_hasSum (s : ℤ) : HasSum (v s) 0 := by
  convert! ((hasSum_ite_eq s (1 : ℝ)).add (hasSum_ite_eq (-s) (1 : ℝ))).sub (hasSum_ite_eq 0 (2 : ℝ)) using 1 <;> norm_num
noncomputable def B (s : ℤ) (t : ℝ) : ℝ := 2 * (w t s).re - 2
lemma v_wave_hasSum (s : ℤ) (t : ℝ) :
    HasSum (fun x : ℤ => (v s x : ℂ) * w t x) (B s t : ℂ) := by
  have h := ((spike_wave_hasSum s 1 t).add (spike_wave_hasSum (-s) 1 t)).sub (spike_wave_hasSum 0 2 t)
  convert! h using 1
  · funext x
    simp only [v, Complex.ofReal_sub, Complex.ofReal_add]
    ring
  · apply Complex.ext <;> simp [B,w_neg,w_zero] <;> ring
lemma B_bounds (s : ℤ) (t : ℝ) : -4 ≤ B s t ∧ B s t ≤ 0 := by
  have h : |(w t s).re| ≤ 1 := by simpa only [w_norm] using Complex.abs_re_le_norm (w t s)
  rcases abs_le.mp h with ⟨hl,hu⟩
  constructor <;> dsimp [B] <;> linarith


noncomputable def joint (s : ℤ) (δ : ℝ) (x y : ℤ) : ℝ := m x * m y + δ * v s x * v s y
lemma joint_row (s : ℤ) (δ : ℝ) (x : ℤ) : HasSum (joint s δ x) (m x) := by
  convert! (m_hasSum.mul_left (m x)).add ((v_hasSum s).mul_left (δ * v s x)) using 1 <;> simp [joint]
lemma joint_symm (s : ℤ) (δ : ℝ) (x y : ℤ) : joint s δ x y = joint s δ y x := by unfold joint; ring
lemma joint_col (s : ℤ) (δ : ℝ) (y : ℤ) : HasSum (fun x => joint s δ x y) (m y) := by
  convert! joint_row s δ y using 1
  funext x
  exact joint_symm s δ x y
lemma joint_nonneg {s : ℤ} (hs : 0 < s) (x y : ℤ) : 0 ≤ joint s (m s / 8) x y := by
  have hs0 : s ≠ 0 := hs.ne'
  have hsn : s ≠ -s := by omega
  have hm : 0 < m s := m_pos s
  have hmx : 0 < m x := m_pos x
  have hmy : 0 < m y := m_pos y
  have hprod : 0 ≤ m x * m y := mul_nonneg hmx.le hmy.le
  by_cases hx0 : x = 0 <;> by_cases hxs : x = s <;> by_cases hxn : x = -s <;>
    by_cases hy0 : y = 0 <;> by_cases hys : y = s <;> by_cases hyn : y = -s <;>
    simp_all [joint,v,m_zero,m_even] <;> nlinarith
lemma joint_diag {s : ℤ} (hs : 0 < s) : joint s (m s / 8) s s = (m s)^2 + m s / 8 := by
  have hs0 : s ≠ 0 := hs.ne'
  have hsn : s ≠ -s := by omega
  simp [joint,v,hs0,hsn,pow_two]

noncomputable def t2 (J : ℤ → ℤ → ℝ) (a b : ℝ) : ℂ :=
  ∑' x : ℤ, ∑' y : ℤ, (J x y : ℂ) * w a x * w b y
lemma joint_tf (s : ℤ) (δ a b : ℝ) :
    t2 (joint s δ) a b = tf m a * tf m b + (δ : ℂ) * (B s a : ℂ) * (B s b : ℂ) := by
  have hm (t : ℝ) : HasSum (fun x : ℤ => (m x : ℂ) * w t x) (tf m t) :=
    (tf_summable (fun x => (m_pos x).le) m_hasSum.summable t).hasSum
  have hrow (x : ℤ) :
      (∑' y : ℤ, (joint s δ x y : ℂ) * w a x * w b y) =
        (m x : ℂ) * w a x * tf m b + ((δ * v s x : ℝ) : ℂ) * w a x * (B s b : ℂ) := by
    have hy : HasSum (fun y : ℤ => (joint s δ x y : ℂ) * w a x * w b y)
        ((m x : ℂ) * w a x * tf m b + ((δ * v s x : ℝ) : ℂ) * w a x * (B s b : ℂ)) := by
      convert! ((hm b).mul_left ((m x : ℂ) * w a x)).add
        ((v_wave_hasSum s b).mul_left (((δ * v s x : ℝ) : ℂ) * w a x)) using 1
      funext y
      simp only [joint,Complex.ofReal_add,Complex.ofReal_mul]
      ring
    exact hy.tsum_eq
  unfold t2
  simp_rw [hrow]
  have hx := ((hm a).mul_right (tf m b)).add
    (((v_wave_hasSum s a).mul_left (δ : ℂ)).mul_right (B s b : ℂ))
  convert! hx.tsum_eq using 1
  apply tsum_congr
  intro x
  push_cast
  ring

lemma frequency (s : ℤ) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 64 * δ ≤ ε) (a b : ℝ) :
    ∃ z : ℝ, |z| ≤ ε ∧ t2 (joint s δ) a b = tf m a * tf m b * (Real.exp z : ℂ) := by
  have ha := c_lower a
  have hb := c_lower b
  have hA := B_bounds s a
  have hB := B_bounds s b
  let q := c a * c b
  let p := δ * B s a * B s b
  have hq : (1 / 4 : ℝ) ≤ q := by
    dsimp [q]
    nlinarith [mul_nonneg (by linarith : 0 ≤ c a - 1 / 2) (by linarith : 0 ≤ c b - 1 / 2)]
  have hq0 : 0 < q := by linarith
  have hAB0 : 0 ≤ B s a * B s b := mul_nonneg_of_nonpos_of_nonpos hA.2 hB.2
  have hAB : B s a * B s b ≤ 16 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 4 + B s a) (by linarith : 0 ≤ -B s b)]
  have hp0 : 0 ≤ p := by dsimp [p]; nlinarith [mul_nonneg hδ hAB0]
  have hp : p ≤ 16 * δ := by dsimp [p]; nlinarith [mul_le_mul_of_nonneg_left hAB hδ]
  have hdiv : p / q ≤ 64 * δ := by
    apply (div_le_iff₀ hq0).mpr
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr hq)]
  let r := 1 + p / q
  have hr1 : 1 ≤ r := by dsimp [r]; linarith [div_nonneg hp0 hq0.le]
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  refine ⟨Real.log r,?_,?_⟩
  · rw [abs_of_nonneg (Real.log_nonneg hr1)]
    have hl := Real.log_le_sub_one_of_pos hr0
    dsimp [r] at hl
    linarith
  · rw [Real.exp_log hr0, joint_tf, tf_m, tf_m]
    have he : q + p = q * r := by dsimp [r]; field_simp [hq0.ne'] <;> ring
    have hc := congrArg (fun u : ℝ => (u : ℂ)) he
    simpa [q,p,Complex.ofReal_add,Complex.ofReal_mul] using hc

lemma whole :
    ∃ m : ℤ → ℝ, (∀ x, 0 ≤ m x) ∧ HasSum m 1 ∧
      ∀ (err amp : ℕ → ℝ), (∀ n, 0 < err n) → (∀ n, 0 ≤ amp n) →
        ∃ (J : ℕ → ℤ → ℤ → ℝ) (s : ℕ → ℤ), ∀ n,
          (∀ x y, 0 ≤ J n x y) ∧
          (∀ x, HasSum (J n x) (m x)) ∧
          (∀ y, HasSum (fun x => J n x y) (m y)) ∧
          (∀ a b : ℝ, ∃ z : ℝ, |z| ≤ err n ∧
            t2 (J n) a b = tf m a * tf m b * (Real.exp z : ℂ)) ∧
          0 < m (s n) ∧ amp n * (m (s n))^2 < J n (s n) (s n) := by
  refine ⟨m,fun x => (m_pos x).le,m_hasSum,?_⟩
  intro err amp herr hamp
  have hex (n : ℕ) : ∃ s : ℕ, 0 < s ∧ m (s : ℤ) < err n / 8 ∧ amp n * m (s : ℤ) < 1 / 8 := by
    have han := hamp n
    have hen := herr n
    have hden : 0 < 8 * (amp n + 1) := by positivity
    have hsmall : 0 < min (err n / 8) (1 / (8 * (amp n + 1))) := by positivity
    obtain ⟨s,hs,hms⟩ := m_small hsmall
    rcases lt_min_iff.mp hms with ⟨he,hp⟩
    refine ⟨s,hs,he,?_⟩
    have hh := (lt_div_iff₀ hden).mp hp
    nlinarith [m_pos (s : ℤ)]
  choose S hS hE hA using hex
  let s : ℕ → ℤ := fun n => S n
  refine ⟨fun n => joint (s n) (m (s n) / 8),s,?_⟩
  intro n
  have hs : 0 < s n := by dsimp [s]; exact_mod_cast hS n
  have hm := m_pos (s n)
  refine ⟨joint_nonneg hs,joint_row _ _,joint_col _ _,?_,hm,?_⟩
  · intro a b
    apply frequency _ (by positivity)
    have he := hE n
    change m (s n) < err n / 8 at he
    linarith
  · dsimp only
    rw [joint_diag hs]
    have hh := mul_lt_mul_of_pos_right (hA n) hm
    change amp n * m (s n) * m (s n) < 1 / 8 * m (s n) at hh
    nlinarith [sq_nonneg (m (s n))]

end Rare464197

theorem OMA.solution : type_of% @OMA.S_mo_464197.main := by
  exact Rare464197.whole
