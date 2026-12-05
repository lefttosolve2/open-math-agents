import OMAStatements.S_mo_79332
import Mathlib

namespace SincSamples
open Filter Finset
open scoped Topology

theorem relative_bound (k h g : ℝ) (hk : 0 ≤ k) (hh : 0 < h) (hg : h ≤ g) :
    |Real.sinc (k*h) - Real.sinc (k*g)| ≤ 2*(g-h)/h := by
  rcases hk.eq_or_lt with h0 | hp
  · subst k; simp; positivity
  have hg' := hh.trans_le hg
  have hgh := sub_nonneg.mpr hg
  have hs : |Real.sin (k*g)| ≤ k*g := Real.abs_sin_le_abs.trans_eq (abs_of_pos (by positivity))
  have hd := Real.abs_sin_sub_sin_le (k*h) (k*g)
  rw [show k*h-k*g = -(k*(g-h)) by ring, abs_neg,abs_of_nonneg (mul_nonneg hp.le hgh)] at hd
  rw [Real.sinc_of_ne_zero (by positivity),Real.sinc_of_ne_zero (by positivity)]
  have eq : Real.sin (k*h)/(k*h) - Real.sin (k*g)/(k*g) =
      (Real.sin (k*h)-Real.sin (k*g))/(k*h) + Real.sin (k*g)*(g-h)/(k*g*h) := by
    field_simp; ring
  rw [eq]
  apply (abs_add_le ..).trans
  simp only [abs_div,abs_mul,abs_of_pos hp,abs_of_pos hh,abs_of_pos hg',abs_of_nonneg hgh]
  have h₁ : |Real.sin (k*h)-Real.sin (k*g)|/(k*h) ≤ (g-h)/h := by
    apply (div_le_div_iff₀ (by positivity) hh).mpr
    nlinarith [mul_le_mul_of_nonneg_right hd hh.le]
  have h₂ : |Real.sin (k*g)| *(g-h)/(k*g*h) ≤ (g-h)/h := by
    apply (div_le_div_iff₀ (by positivity) hh).mpr
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hg)) hh.le]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem inverse_square_tail (a N : ℕ) (ha : 0 < a) :
    (∑ j ∈ range N, (1 : ℝ) / ((a+j+1 : ℕ) : ℝ)^2) ≤ 1/(a:ℝ) - 1/((a+N : ℕ):ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have hs : 1 / ((a+N+1:ℕ):ℝ)^2 ≤ 1/((a+N:ℕ):ℝ) - 1/((a+N+1:ℕ):ℝ) := by
      push_cast
      field_simp
      nlinarith
    push_cast at ih hs ⊢
    rw [← add_assoc] 
    linarith

noncomputable def errorWeight (h : ℝ) (n k : ℕ) : ℝ :=
  Real.sinc ((k:ℝ)*h) - if k ≤ n^2 then Real.sinc ((k:ℝ)/(n:ℝ)) else 0

theorem energy_bound {h : ℝ} {n : ℕ} (hn : 0 < n)
    (hl : 1/((n:ℝ)+1) ≤ h) (hu : h ≤ 1/(n:ℝ)) (N : ℕ) :
    ∑ k ∈ range N, errorWeight h n k ^ 2 ≤ 12 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hl
  have hsmall {k : ℕ} (hk : k ≤ n^2) : errorWeight h n k ^ 2 ≤ (2/(n:ℝ))^2 := by
    have he := relative_bound k h (1/(n:ℝ)) (Nat.cast_nonneg _) hh hu
    have hr : 2*(1/(n:ℝ)-h)/h ≤ 2/(n:ℝ) := by
      apply (div_le_div_iff₀ hh (by positivity)).mpr
      have hf := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp hl
      field_simp
      nlinarith
    unfold errorWeight
    rw [if_pos hk]
    apply sq_le_sq.mpr
    simpa [div_eq_mul_inv,abs_of_pos (by positivity : 0 < 2/(n:ℝ))] using he.trans hr
  have ha : ∑ k ∈ range (n^2+1), errorWeight h n k ^ 2 ≤ 8 := by
    calc _ ≤ ∑ _k ∈ range (n^2+1), (2/(n:ℝ))^2 := sum_le_sum fun k hk => hsmall (by simpa using mem_range.mp hk)
         _ ≤ 8 := by simp; field_simp; nlinarith [sq_nonneg ((n:ℝ)-1)]
  have hb (m : ℕ) : ∑ j ∈ range m, errorWeight h n (n^2+1+j)^2 ≤ 4 := by
    have he (j : ℕ) : errorWeight h n (n^2+1+j)^2 ≤ ((n:ℝ)+1)^2 * (1 / ((n^2+j+1:ℕ):ℝ)^2) := by
      let k := n^2+1+j
      have hk : 0 < k := by dsimp [k]; omega
      have hgt : ¬ k ≤ n^2 := by dsimp [k]; omega
      change errorWeight h n k ^ 2 ≤ _
      rw [errorWeight,if_neg hgt,sub_zero,Real.sinc_of_ne_zero (by positivity)]
      have hi : |Real.sin ((k:ℝ)*h)/((k:ℝ)*h)| ≤ ((n:ℝ)+1)/(k:ℝ) := by
        rw [abs_div,abs_of_pos (mul_pos (Nat.cast_pos.mpr hk) hh),div_le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hk) hh) (Nat.cast_pos.mpr hk)]
        have hf := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp hl
        nlinarith [mul_le_mul_of_nonneg_right ((abs_le.mpr ⟨Real.neg_one_le_sin ((k:ℝ)*h),Real.sin_le_one _⟩ : |Real.sin ((k:ℝ)*h)| ≤ 1)) (Nat.cast_nonneg k),
          mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg k)]
      have hi' := sq_le_sq.mpr (hi.trans_eq (abs_of_pos (by positivity : 0 < ((n:ℝ)+1)/(k:ℝ))).symm)
      apply hi'.trans_eq
      rw [div_pow]; dsimp [k]; push_cast; ring
    calc _ ≤ ∑ j ∈ range m, ((n:ℝ)+1)^2 * (1/((n^2+j+1:ℕ):ℝ)^2) := sum_le_sum fun j _ => he j
         _ ≤ ((n:ℝ)+1)^2 * (1/((n^2:ℕ):ℝ)) := by
           rw [← mul_sum]
           apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
           exact (inverse_square_tail (n^2) m (by positivity)).trans (sub_le_self _ (by positivity))
         _ ≤ 4 := by push_cast; field_simp; nlinarith [sq_nonneg ((n:ℝ)-1)]
  by_cases hN : N ≤ n^2+1
  · exact (sum_le_sum_of_subset_of_nonneg (range_mono hN) (fun _ _ _ => sq_nonneg _)).trans (ha.trans (by norm_num))
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n^2+1 ≤ N)
    rw [sum_range_add]
    linarith [hb m]

/-- Uniformly square-bounded kernels converging coefficientwise to zero
have vanishing pairings with every fixed square-summable sequence. -/
theorem pairing_zero {α : Type} {F : Filter α} (x : ℕ → ℂ)
    (hx : Summable fun k => ‖x k‖ ^ 2) (b : α → ℕ → ℝ)
    (hc : ∀ k, Tendsto (fun a => b a k) F (𝓝 0))
    (hb : ∀ᶠ a in F, ∀ N, ∑ k ∈ range N, b a k ^ 2 ≤ 12) :
    Tendsto (fun a => ∑' k, (b a k : ℂ) * x k) F (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/48
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let e (a : α) (k : ℕ) := max 0 (|b a k| * ‖x k‖ - δ * b a k ^ 2)
  have bound (a k) : e a k ≤ (1/(4*δ)) * ‖x k‖ ^ 2 := by
    apply max_le (by positivity)
    rw [one_div, ← div_eq_inv_mul]
    apply (le_div_iff₀ (by positivity : 0 < 4*δ)).mpr
    have h := sq_nonneg (2*δ*|b a k| - ‖x k‖)
    nlinarith [sq_abs (b a k), mul_pos hδ hδ]
  have he0 (k : ℕ) : Tendsto (fun a => e a k) F (𝓝 0) := by
    simpa [e] using (tendsto_const_nhds (x := (0:ℝ))).max (((hc k).abs.mul_const ‖x k‖).sub ((hc k).pow 2 |>.const_mul δ))
  have hes (a : α) : Summable (e a) := (hx.mul_left (1/(4*δ))).of_nonneg_of_le (fun _ => le_max_left ..) (bound a)
  have he : Tendsto (fun a => ∑' k, e a k) F (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence (hx.mul_left (1/(4*δ))) he0
      (Eventually.of_forall fun a k => by
        change ‖e a k‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left .. : 0 ≤ e a k)]
        exact bound a k)
  filter_upwards [hb, (tendsto_order.mp he).2 (ε/2) (by positivity)] with a ha he'
  have hs := summable_of_sum_range_le (fun k => sq_nonneg (b a k)) ha
  have ht := (hes a).add (hs.mul_left δ)
  have hm (k : ℕ) : ‖(b a k : ℂ)*x k‖ ≤ e a k + δ*b a k^2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact sub_le_iff_le_add.mp (le_max_right ..)
  have hp := ht.of_nonneg_of_le (fun k => norm_nonneg _) hm
  calc dist (∑' k, (b a k : ℂ)*x k) 0 = ‖∑' k, (b a k : ℂ)*x k‖ := dist_zero_right _
       _ ≤ ∑' k, ‖(b a k : ℂ)*x k‖ := norm_tsum_le_tsum_norm hp
       _ ≤ ∑' k, (e a k + δ*b a k^2) := hp.tsum_le_tsum hm ht
       _ = (∑' k, e a k) + δ * ∑' k, b a k^2 := by rw [(hes a).tsum_add (hs.mul_left δ),tsum_mul_left]
       _ < ε := by
         have hh := mul_le_mul_of_nonneg_left (hs.tsum_le_of_sum_range_le ha) hδ.le
         dsimp [δ] at hh ⊢
         linarith

noncomputable def sampled (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ range (n^2+1), (Real.sinc ((k:ℝ)/n) : ℂ) * x k

noncomputable def weightSum (x : ℕ → ℂ) (h : ℝ) : ℂ :=
  ∑' k : ℕ, (Real.sinc ((k:ℝ)*h) : ℂ) * x k

theorem sample_error (x : ℕ → ℂ) (hx : Summable fun k => ‖x k‖^2) :
    Tendsto (fun h : ℝ => weightSum x h - sampled x ⌊h⁻¹⌋₊) (𝓝[>] 0) (𝓝 0) := by
  let n (h : ℝ) := ⌊h⁻¹⌋₊
  have hn : Tendsto n (𝓝[>] (0:ℝ)) atTop := tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  have hc (k : ℕ) : Tendsto (fun h => errorWeight h (n h) k) (𝓝[>] 0) (𝓝 0) := by
    have h₁ : Tendsto (fun h : ℝ => Real.sinc ((k:ℝ)*h)) (𝓝[>] 0) (𝓝 1) := by
      have cont : Continuous (fun h : ℝ => Real.sinc ((k:ℝ)*h)) := by fun_prop
      simpa using (cont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    have h₂ : Tendsto (fun h : ℝ => Real.sinc ((k:ℝ)/(n h : ℝ))) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_sinc.continuousAt.tendsto.comp ((tendsto_const_div_atTop_nhds_zero_nat (k:ℝ)).comp hn)
    apply ((by simpa using h₁.sub h₂ : Tendsto _ _ (𝓝 (0:ℝ)))).congr'
    filter_upwards [hn.eventually_ge_atTop k] with h hk
    simp [errorWeight,show k ≤ n h ^ 2 by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (n h)]]
  have hb : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ N, ∑ k ∈ range N, errorWeight h (n h) k ^ 2 ≤ 12 := by
    filter_upwards [self_mem_nhdsWithin,hn.eventually_ge_atTop 1] with h hh hk
    have hh' : 0 < h := hh
    have h₁ := Nat.floor_le (inv_nonneg.mpr hh'.le)
    have h₂ := Nat.lt_floor_add_one h⁻¹
    apply energy_bound hk
    · apply (div_le_iff₀ (by positivity : 0 < (n h : ℝ)+1)).mpr
      have eq : 1/h ≤ (n h : ℝ)+1 := by simpa [n,one_div] using h₂.le
      linarith [(div_le_iff₀ hh').mp eq, mul_comm h ((n h:ℝ)+1)]
    · apply (le_div_iff₀ (by exact_mod_cast hk : (0:ℝ) < n h)).mpr
      have eq : (n h : ℝ) ≤ 1/h := by simpa [n,one_div] using h₁
      linarith [(le_div_iff₀ hh').mp eq,mul_comm h (n h : ℝ)]
  apply (pairing_zero x hx _ hc hb).congr'
  filter_upwards [hb] with h hh
  let b := errorWeight h (n h)
  let t (k : ℕ) : ℂ := if k ≤ (n h)^2 then (Real.sinc ((k:ℝ)/(n h:ℝ)) : ℂ)*x k else 0
  have ht : ∀ k ∉ range ((n h)^2+1), t k = 0 := by
    intro k hk; simp [t,show ¬ k ≤ (n h)^2 by simpa [Nat.lt_succ_iff] using hk]
  have hts : Summable t := summable_of_ne_finset_zero ht
  have htv : ∑' k, t k = sampled x (n h) := by
    rw [tsum_eq_sum ht]
    exact sum_congr rfl fun k hk => if_pos (Nat.lt_succ_iff.mp (mem_range.mp hk))
  have hbs : Summable (fun k => (b k : ℂ)*x k) := by
    apply ((summable_of_sum_range_le (fun k => sq_nonneg (b k)) hh).add hx).of_norm_bounded
    intro k
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    nlinarith [sq_nonneg (|b k| - ‖x k‖),sq_abs (b k),sq_nonneg (b k),sq_nonneg ‖x k‖]
  have hi (k : ℕ) : (b k : ℂ)*x k + t k = (Real.sinc ((k:ℝ)*h) : ℂ) * x k := by
    by_cases hk : k ≤ (n h)^2 <;> simp [b,t,errorWeight,hk,sub_mul]
  change (∑' k, (b k:ℂ)*x k) = weightSum x h - sampled x (n h)
  apply eq_sub_iff_add_eq.mpr
  rw [← htv,← hbs.tsum_add hts]
  exact tsum_congr hi

/-- A coefficient-only test for every square-summable complex sequence.
At step n the test uses the first n²+1 coefficients and the single
parameter 1/n. Its limit is exactly the full right-hand sinc limit. -/
theorem finite_sample_criterion (x : ℕ → ℂ) (hx : Summable fun k => ‖x k‖^2) (L : ℂ) :
    Tendsto (weightSum x) (𝓝[>] 0) (𝓝 L) ↔ Tendsto (sampled x) atTop (𝓝 L) := by
  have he := sample_error x hx
  have hg : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun h : ℝ => ⌊h⁻¹⌋₊) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  constructor
  · intro h
    simpa [Function.comp_def] using (h.comp hg).sub (he.comp hg)
  · intro h
    simpa [Function.comp_def] using he.add (h.comp hn)

end SincSamples

open Filter
open scoped Topology
theorem OMA.solution : type_of% @OMA.S_mo_79332.main := by
  intro x hx
  apply tendsto_tsum_of_dominated_convergence hx
  · intro k
    have hc : Continuous (fun h : ℝ => (Real.sinc ((k:ℝ)*h) : ℂ) * x k) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  · filter_upwards with h k
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_right (Real.abs_sinc_le_one ((k:ℝ)*h)) (norm_nonneg (x k))
