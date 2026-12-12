import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1

-- Credit: @Cameron64
/- A long interval has prime log density at least 1/3 by Chebyshev.
An empty start forces a positive density jump upon repeated doubling.
The thresholds for the successive increments have sum at most 1/10.
Expand the fourth powers by Newton identities and bound the terms
with repeated shifts directly. -/

namespace LegendreDirect
open Filter
theorem log_power (t : ℝ) (ht : 0 < t) : ∀ᶠ n : ℕ in atTop,
    Real.log n + 1 ≤ (n:ℝ)^t := by
  have hr := (isLittleO_log_rpow_atTop ht).bound (show (0:ℝ)<1/2 by norm_num)
  have hs : ∀ᶠ n : ℕ in atTop, ‖Real.log (n:ℝ)‖ ≤
      (1/2:ℝ) * ‖(n:ℝ)^t‖ := tendsto_natCast_atTop_atTop.eventually hr
  have ht' : Tendsto (fun n : ℕ => (n:ℝ)^t) atTop atTop :=
    (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  filter_upwards [hs, ht'.eventually_ge_atTop 2] with n hn h2
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hn
  linarith [le_abs_self (Real.log n)]


end LegendreDirect

namespace LegendreWave
open Filter
noncomputable def scale (n : ℕ) : ℕ := ⌈(n:ℝ)^(1/1000:ℝ)⌉₊

theorem scale_growth : ∀ᶠ n : ℕ in atTop,
    (scale n)^50 ≤ n ∧ 53000 * Real.log n ≤ scale n := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/2000:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/2000:ℝ))).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => (n:ℝ)^(19/20:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (19/20:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 53000, hu.eventually_ge_atTop (2^50),
      LegendreDirect.log_power (1/2000) (by norm_num), eventually_ge_atTop (1:ℕ)]
      with n ht hu hl hn
  have hp : 0 < (n:ℝ) := by positivity
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hq : (scale n:ℝ) ≤ 2*(n:ℝ)^(1/1000:ℝ) := by
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)^(1/1000:ℝ))
    have hr := Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 1/1000)
    unfold scale
    linarith
  constructor
  · have hh : (scale n:ℝ)^50 ≤ n := by
      calc
        _ ≤ (2*(n:ℝ)^(1/1000:ℝ))^50 := by gcongr
        _ = (2:ℝ)^50 * (n:ℝ)^(1/20:ℝ) := by
          rw [mul_pow, ← Real.rpow_mul_natCast hp.le]
          norm_num
        _ ≤ (n:ℝ)^(19/20:ℝ) * (n:ℝ)^(1/20:ℝ) :=
          mul_le_mul_of_nonneg_right hu (by positivity)
        _ = (n:ℝ) := by rw [← Real.rpow_add hp]; norm_num
    exact_mod_cast hh
  · have hlog := Real.log_nonneg h1
    calc
      _ ≤ (n:ℝ)^(1/2000:ℝ)*(n:ℝ)^(1/2000:ℝ) :=
        mul_le_mul ht (by linarith) hlog (by positivity)
      _ = (n:ℝ)^(1/1000:ℝ) := by rw [← Real.rpow_add hp]; norm_num
      _ ≤ (scale n:ℝ) := Nat.le_ceil _


theorem scale_strong : ∀ᶠ n : ℕ in atTop, (scale n)^999 ≤ n := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/1000:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/1000:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop ((2:ℝ)^999), eventually_ge_atTop (1:ℕ)] with n ht hn
  have hp : 0 < (n:ℝ) := by positivity
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hq : (scale n:ℝ) ≤ 2*(n:ℝ)^(1/1000:ℝ) := by
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)^(1/1000:ℝ))
    have hr := Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 1/1000)
    unfold scale
    linarith only [hr, hc]
  have hh : (scale n:ℝ)^999 ≤ n := by
    calc
      _ ≤ (2*(n:ℝ)^(1/1000:ℝ))^999 := by gcongr
      _ = (2:ℝ)^999 * (n:ℝ)^(999/1000:ℝ) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hp.le]
        norm_num
      _ ≤ (n:ℝ)^(1/1000:ℝ) * (n:ℝ)^(999/1000:ℝ) :=
          mul_le_mul_of_nonneg_right ht (by positivity)
      _ = (n:ℝ) := by rw [← Real.rpow_add hp]; norm_num
  exact_mod_cast hh

end LegendreWave


namespace LegendreExp
open LegendreWave Filter
theorem q_eventually (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ (scale n:ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/1000:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop C] with n hn
  exact hn.trans (Nat.le_ceil _)

end LegendreExp

namespace LegendreHaar

open Finset Filter

noncomputable def mass (x h : ℕ) : ℝ :=
  ∑ p ∈ (Ioc x (x+h)).filter Nat.Prime, Real.log p

theorem mass_add (x h k : ℕ) : mass x (h+k) = mass x h + mass (x+h) k := by
  have hi : Ioc x (x+(h+k)) = Ioc x (x+h) ∪ Ioc (x+h) (x+h+k) := by
    ext t
    simp only [mem_union, mem_Ioc]
    omega
  rw [mass, hi, filter_union, sum_union]
  · rfl
  · refine disjoint_left.mpr fun t ha hb => ?_
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp ha).1).2) (mem_Ioc.mp (mem_filter.mp hb).1).1

private theorem mass_theta (x h : ℕ) :
    mass x h = Chebyshev.theta (x+h : ℕ) - Chebyshev.theta x := by
  have hz (t : ℕ) : mass 0 t = Chebyshev.theta t := by simp [mass, Chebyshev.theta]
  have he := mass_add 0 x h
  rw [hz, hz, zero_add] at he
  linarith

theorem mass_long : ∀ᶠ h : ℕ in atTop, ∀ x : ℕ, 10*x ≤ h → (h:ℝ)/3 ≤ mass x h := by
  have hr := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).bound
    (show (0:ℝ)<1/40 by norm_num)
  have hs : ∀ᶠ h : ℕ in atTop, ‖Real.log (h:ℝ)‖ ≤ (1/40:ℝ)*‖(h:ℝ)^(1/2:ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually hr
  filter_upwards [hs, eventually_ge_atTop (2:ℕ)] with h hlog hh
  intro x hx
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hpos : (0:ℝ) ≤ h := by positivity
  rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hlog
  have herr : Real.log ((h:ℝ)+1) ≤ 2 * Real.log h := by
    calc
      _ ≤ Real.log ((h:ℝ)^2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hroot := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith : (1:ℝ) ≤ h))
  have hmul := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg (h:ℝ))
  have htheta : (h:ℝ)/2 ≤ Chebyshev.theta h := by
    have hc := Chebyshev.theta_ge h
    have hmain := mul_le_mul_of_nonneg_left (show (3:ℝ)/5 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) hpos
    nlinarith only [hmain,hc,herr,hroot,hlog,hmul, Real.sq_sqrt hpos]
  have h4 : Real.log 4 ≤ (3:ℝ)/2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hupper := (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg x)).trans
    (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg x))
  have hmono := Chebyshev.theta_mono (show (h:ℝ) ≤ ((x+h:ℕ):ℝ) by push_cast; linarith)
  have hx' : 10*(x:ℝ) ≤ h := by exact_mod_cast hx
  rw [mass_theta]
  linarith

end LegendreHaar

namespace LegendreHaar
open Finset

/-- One-sided fourth power, normalized by the permitted increment. -/
noncomputable def jump (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  (10 * ((j:ℝ)+1) * ((j:ℝ)+2) * max 0 (a (j+1) - a j))^4

theorem jump_nonneg (a : ℕ → ℝ) (j : ℕ) : 0 ≤ jump a j := by
  unfold jump
  positivity

theorem budget_step (a : ℕ → ℝ) (j : ℕ) (h : jump a j ≤ 1) :
    a (j+1) + 1/(10*((j:ℝ)+2)) ≤ a j + 1/(10*((j:ℝ)+1)) := by
  let c := 10*((j:ℝ)+1)*((j:ℝ)+2)
  have hc : 0 < c := by unfold c; positivity
  have h1 : c * max 0 (a (j+1) - a j) ≤ 1 := by
    by_contra! hl
    have hh := one_lt_pow₀ hl (by decide : (4:ℕ) ≠ 0)
    exact (not_lt.mpr h) hh
  have h2 := (le_max_right (0:ℝ) (a (j+1)-a j)).trans ((le_div_iff₀' hc).mpr h1)
  have he : 1/c = 1/(10*((j:ℝ)+1)) - 1/(10*((j:ℝ)+2)) := by
    dsimp [c]
    field_simp
    ring
  linarith only [h2,he]

noncomputable def energy (a : ℕ → ℝ) (J : ℕ) := ∑ j ∈ range J, jump a j

theorem energy_nonneg (a : ℕ → ℝ) (J : ℕ) : 0 ≤ energy a J :=
  sum_nonneg (fun j _ => jump_nonneg a j)

theorem low_energy (a : ℕ → ℝ) (J : ℕ) (h : energy a J ≤ 1) :
    a J + 1/(10*((J:ℝ)+1)) ≤ a 0 + 1/10 := by
  induction J with
  | zero => norm_num
  | succ j ih =>
    unfold energy at h
    rw [sum_range_succ] at h
    have h₁ : energy a j ≤ 1 := (le_add_of_nonneg_right (jump_nonneg a j)).trans h
    have h₂ : jump a j ≤ 1 := (le_add_of_nonneg_left (energy_nonneg a j)).trans h
    have h₃ := (budget_step a j h₂).trans (ih h₁)
    rw [Nat.cast_succ, show (j:ℝ)+1+1 = j+2 by ring]
    exact h₃

theorem large_jump (a : ℕ → ℝ) (J : ℕ) (hl : 1/3 ≤ a J) (hs : a 0 ≤ 2/9) :
    1 < energy a J := by
  by_contra! h
  linarith only [low_energy a J h,hl,hs,show 0 ≤ 1/(10*((J:ℝ)+1)) by positivity]

end LegendreHaar

namespace LegendreHaar
open Finset Filter

def depth (N : ℕ) : ℕ := Nat.log 2 (128*N) + 1
def lengthAt (N j : ℕ) : ℕ := 2^j * (N/2)
def starts (N : ℕ) : Finset ℕ := Icc (N^2) (N^2 + 3*N - 1)

theorem strip_bound (N : ℕ) : N^2 + 3*N - 1 ≤ 5*N^2 := by
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) N
  omega
noncomputable def avg (N x j : ℕ) : ℝ := mass x (lengthAt N j) / lengthAt N j
noncomputable def moment (N : ℕ) : ℝ := ∑ x ∈ starts N, energy (avg N x) (depth N)

theorem final_length (N : ℕ) (hn : 10 ≤ N) :
    50*N^2 ≤ lengthAt N (depth N) := by
  have h : 128*N ≤ 2^(depth N) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (128*N)).le
  apply le_trans _ (Nat.mul_le_mul_right (N/2) h)
  have hN : 50*N ≤ 128*(N/2) := by omega
  nlinarith only [Nat.mul_le_mul_right N hN]

theorem high_avg : ∀ᶠ N : ℕ in atTop, ∀ x ∈ starts N, 1/3 ≤ avg N x (depth N) := by
  obtain ⟨H,hH⟩ := eventually_atTop.mp mass_long
  filter_upwards [eventually_ge_atTop (10:ℕ),eventually_ge_atTop H] with N hn hN
  have hl := final_length N hn
  have hp : 0 < lengthAt N (depth N) := by nlinarith
  intro x hx
  have hx' := (mem_Icc.mp hx).2.trans (strip_bound N)
  have h := hH (lengthAt N (depth N)) (by nlinarith) x (by omega)
  unfold avg
  rw [le_div_iff₀ (by positivity : 0 < (lengthAt N (depth N):ℝ))]
  linarith only [h]


theorem short_lengths (N j : ℕ) (hj : j < depth N) :
    N/2 ≤ lengthAt N j ∧ lengthAt N j ≤ 128*N^2 := by
  unfold lengthAt
  constructor
  · exact Nat.le_mul_of_pos_left _ (by positivity)
  · by_cases h : N = 0
    · simp [h]
    have he : 2^j ≤ 128*N :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ Nat.log 2 (128*N) from
        Nat.le_of_lt_succ hj)).trans (Nat.pow_log_le_self 2 (by positivity))
    nlinarith [Nat.mul_le_mul he (show N/2 ≤ N by omega)]

end LegendreHaar

namespace LegendreHaar

open Finset

noncomputable def shift (x h t : ℕ) : ℝ :=
  if (x+t).Prime then (if t ≤ h then -Real.log (x+t:ℕ) else Real.log (x+t:ℕ)) else 0

private theorem offset_mass (x l h : ℕ) :
    (∑ t ∈ Ioc l (l+h), if (x+t).Prime then Real.log (x+t:ℕ) else 0) = mass (x+l) h := by
  rw [mass, sum_filter]
  apply sum_nbij' (fun t => x+t) (fun p => p-x)
  · intro t ht
    simp only [mem_Ioc] at ht ⊢
    omega
  · intro p hp
    simp only [mem_Ioc] at hp ⊢
    omega
  · intro t _
    omega
  · intro p hp
    simp only [mem_Ioc] at hp
    omega
  · intro t _
    rfl

theorem shift_sum (x h : ℕ) :
    (∑ t ∈ Ioc 0 (h+h), shift x h t) = mass (x+h) h - mass x h := by
  have hi : Ioc 0 (h+h) = Ioc 0 h ∪ Ioc h (h+h) := by
    ext t
    simp only [mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Ioc 0 h) (Ioc h (h+h)) := disjoint_left.mpr fun _ ha hb =>
    (not_lt_of_ge (mem_Ioc.mp ha).2) (mem_Ioc.mp hb).1
  have hlo : (∑ t ∈ Ioc 0 h, shift x h t) = -mass x h := by
    have he := offset_mass x 0 h
    simp only [zero_add,add_zero] at he
    rw [← he, ← sum_neg_distrib]
    refine sum_congr rfl fun t ht => ?_
    by_cases hp : (x+t).Prime <;> simp [shift,hp,(mem_Ioc.mp ht).2]
  have hup : (∑ t ∈ Ioc h (h+h), shift x h t) = mass (x+h) h := by
    rw [← offset_mass]
    refine sum_congr rfl fun t ht => ?_
    simp [shift, not_le.mpr (mem_Ioc.mp ht).1]
  rw [hi, sum_union hd, hlo, hup]
  ring

theorem shift_square (x h : ℕ) :
    (∑ t ∈ Ioc 0 (h+h), (shift x h t)^2) ≤ 2 * (h:ℝ) * (Real.log ((x+h+h:ℕ):ℝ))^2 := by
  calc
    _ ≤ ∑ _t ∈ Ioc 0 (h+h), (Real.log ((x+h+h:ℕ):ℝ))^2 := by
      refine sum_le_sum fun t ht => ?_
      by_cases hp : (x+t).Prime
      · have hpos : (1:ℝ) ≤ ((x+t:ℕ):ℝ) := by exact_mod_cast hp.one_le
        have hle : ((x+t:ℕ):ℝ) ≤ ((x+h+h:ℕ):ℝ) := by
          exact_mod_cast (show x+t ≤ x+h+h by have ht' := (mem_Ioc.mp ht).2; omega)
        have hs := pow_le_pow_left₀ (Real.log_nonneg hpos)
          (Real.log_le_log (by linarith) hle) 2
        by_cases hh : t ≤ h <;> simpa [shift,hp,hh] using hs
      · simp [shift,hp, sq_nonneg]
    _ = _ := by simp [two_mul, add_mul]

end LegendreHaar

namespace LegendreHaar
open Finset

/-- The ordered fourth moment restricted to four distinct indices. -/
noncomputable def off (S : Finset ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ i ∈ S, z i * ∑ j ∈ S.erase i, z j *
    ∑ k ∈ (S.erase i).erase j, z k * ∑ l ∈ ((S.erase i).erase j).erase k, z l

private theorem pair_identity (S : Finset ℕ) (z : ℕ → ℝ) :
    (∑ i ∈ S, z i * ∑ j ∈ S.erase i, z j) =
      (∑ i ∈ S, z i)^2 - ∑ i ∈ S, (z i)^2 := by
  calc
    _ = ∑ i ∈ S, ((∑ j ∈ S, z j) * z i - (z i)^2) := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_erase_eq_sub hi]
      ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, pow_two]

private theorem triple_identity (S : Finset ℕ) (z : ℕ → ℝ) :
    (∑ i ∈ S, z i * ∑ j ∈ S.erase i, z j * ∑ k ∈ (S.erase i).erase j, z k) =
      (∑ i ∈ S, z i)^3 - 3*(∑ i ∈ S, z i)*(∑ i ∈ S, (z i)^2) +
        2*(∑ i ∈ S, (z i)^3) := by
  let s := ∑ i ∈ S, z i
  let t := ∑ i ∈ S, (z i)^2
  calc
    _ = ∑ i ∈ S, ((s^2-t)*z i - (2*s)*(z i)^2 + 2*(z i)^3) := by
      refine sum_congr rfl fun i hi => ?_
      rw [pair_identity, sum_erase_eq_sub hi, sum_erase_eq_sub hi]
      dsimp only [s,t]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
      dsimp only [s,t]
      ring

theorem off_identity (S : Finset ℕ) (z : ℕ → ℝ) :
    off S z = (∑ i ∈ S, z i)^4 - 6*(∑ i ∈ S, z i)^2*(∑ i ∈ S, (z i)^2) +
      3*(∑ i ∈ S, (z i)^2)^2 + 8*(∑ i ∈ S, z i)*(∑ i ∈ S, (z i)^3) -
      6*(∑ i ∈ S, (z i)^4) := by
  let s := ∑ i ∈ S, z i
  let t := ∑ i ∈ S, (z i)^2
  let u := ∑ i ∈ S, (z i)^3
  unfold off
  calc
    _ = ∑ i ∈ S, ((s^3-3*s*t+2*u)*z i + (-3*s^2+3*t)*(z i)^2 +
        (6*s)*(z i)^3 - 6*(z i)^4) := by
      refine sum_congr rfl fun i hi => ?_
      rw [triple_identity, sum_erase_eq_sub hi, sum_erase_eq_sub hi, sum_erase_eq_sub hi]
      dsimp only [s,t,u]
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
        ← mul_sum, ← mul_sum]
      dsimp only [s,t,u]
      ring

theorem fourth_bound (S : Finset ℕ) (z : ℕ → ℝ) :
    (∑ i ∈ S, z i)^4 ≤ 2*off S z + 114*(∑ i ∈ S, (z i)^2)^2 := by
  let s := ∑ i ∈ S, z i
  let t := ∑ i ∈ S, (z i)^2
  let u := ∑ i ∈ S, (z i)^3
  let v := ∑ i ∈ S, (z i)^4
  have hsq : 0 ≤ s^2*t + (2*s)*u + v := by
    calc
      0 ≤ ∑ i ∈ S, (s*z i + (z i)^2)^2 := sum_nonneg fun _ _ => sq_nonneg _
      _ = ∑ i ∈ S, (s^2*(z i)^2 + (2*s)*(z i)^3 + (z i)^4) :=
        sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
  have hv : v ≤ t^2 := by
    calc
      v = ∑ i ∈ S, (z i)^2*(z i)^2 := sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ S, t*(z i)^2 := by
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact single_le_sum (f := fun j => (z j)^2) (fun _ _ => sq_nonneg _) hi
      _ = t^2 := by rw [← mul_sum, pow_two]
  have he := off_identity S z
  change off S z = s^4-6*s^2*t+3*t^2+8*s*u-6*v at he
  change s^4 ≤ 2*off S z+114*t^2
  nlinarith only [he, hsq, hv, sq_nonneg (s^2-10*t)]

end LegendreHaar

namespace LegendreHaar
open Filter LegendreWave

theorem collision_budget : ∀ᶠ N : ℕ in atTop, ∀ j h : ℕ,
    j < Nat.log 2 (128*N) + 1 → N/2 ≤ h → h ≤ 128*N^2 →
    (5*(N:ℝ)^2 + 1) * 114 * (2*(h:ℝ)*(Real.log ((300*N^2:ℕ):ℝ))^2)^2 *
      (5*((j:ℝ)+1)*((j:ℝ)+2)/(h:ℝ))^4 ≤
      (N:ℝ)/(16*((Nat.log 2 (128*N):ℝ)+1)) := by
  filter_upwards [LegendreExp.q_eventually 1000000000, scale_growth, scale_strong,
    eventually_ge_atTop (300:ℕ)] with N hq hg hs hN
  let q : ℝ := scale N
  change 1000000000 ≤ q at hq
  have hq1 : 1 ≤ q := by linarith only [hq]
  have hq0 : 0 ≤ q := by linarith only [hq]
  have hlog := hg.2
  change 53000*Real.log N ≤ q at hlog
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlarge : (300:ℝ) ≤ N := by exact_mod_cast hN
  let B : ℝ := Real.log ((300*N^2:ℕ):ℝ)
  let J : ℝ := Nat.log 2 (128*N)
  have hB0 : 0 ≤ B := Real.log_nonneg (by
    exact_mod_cast (show 0 < 300*N^2 by positivity))
  have hB : B ≤ q := by
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<300) hlarge
    dsimp [B]
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity),
      Real.log_pow,Nat.cast_ofNat]
    linarith only [hl,hlog,hq0]
  have hJ2 : J+2 ≤ q := by
    have ht := Real.natLog_le_logb (128*N) 2
    simp only [Real.logb, Nat.cast_ofNat, Nat.cast_mul] at ht
    rw [Real.log_mul (by norm_num) hN0.ne'] at ht
    have h2 : (1:ℝ)/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hJ0 : 0 ≤ J := by positivity
    have hh := (le_div_iff₀ (by linarith : 0 < Real.log 2)).mp ht
    change J*Real.log 2 ≤ _ at hh
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<128)
      (show (128:ℝ) ≤ N by linarith only [hlarge])
    linarith only [hl,hlog,hq,hh, mul_le_mul_of_nonneg_left h2.le hJ0]
  intro j h hj hh _
  have hj' : (j:ℝ) ≤ J := by
    dsimp [J]
    exact_mod_cast (show j ≤ Nat.log 2 (128*N) by omega)
  have hj1 : (j:ℝ)+1 ≤ q := by linarith only [hj',hJ2]
  have hj2 : (j:ℝ)+2 ≤ q := by linarith only [hj',hJ2]
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hh0 : (0:ℝ) < h := by linarith only [hh1]
  have hNh : (N:ℝ) ≤ 3*h := by exact_mod_cast (show N ≤ 3*h by omega)
  have hsize : 5*(N:ℝ)^2+1 ≤ 46*(h:ℝ)^2 := by
    have hs2 := pow_le_pow_left₀ hN0.le hNh 2
    nlinarith only [hs2,hh1, sq_nonneg ((h:ℝ)-1)]
  change (5*(N:ℝ)^2+1)*114*(2*(h:ℝ)*B^2)^2*
    (5*((j:ℝ)+1)*((j:ℝ)+2)/h)^4 ≤ (N:ℝ)/(16*(J+1))
  apply (le_div_iff₀ (by dsimp [J]; positivity)).mpr
  calc
    _ ≤ (46*(h:ℝ)^2)*114*(2*(h:ℝ)*q^2)^2*(5*q*q/h)^4*(16*q) := by
      have hJ : J+1 ≤ q := by linarith only [hJ2]
      have hJ0 : 0 ≤ J := by positivity
      gcongr
    _ = 209760000*q^13 := by field_simp; ring
    _ ≤ q^13*q := by
      rw [mul_comm 209760000]
      exact mul_le_mul_of_nonneg_left (by linarith only [hq]) (pow_nonneg hq0 _)
    _ ≤ q^999 := by rw [← pow_succ]; exact pow_le_pow_right₀ hq1 (by decide)
    _ ≤ _ := by dsimp [q]; exact_mod_cast hs

end LegendreHaar

namespace LegendreHaar
open Filter Finset

noncomputable def weight (N j : ℕ) : ℝ := 5*((j:ℝ)+1)*((j:ℝ)+2)/(lengthAt N j:ℝ)

noncomputable def four (N j x : ℕ) : ℝ :=
  let h := lengthAt N j
  off (Ioc 0 (h+h)) (shift x h)

noncomputable def repeated (N j : ℕ) : ℝ :=
  114*(2*(lengthAt N j:ℝ)*(Real.log ((300*N^2:ℕ):ℝ))^2)^2 * (weight N j)^4

theorem point (N j x : ℕ) (hN : 10 ≤ N) (hj : j < depth N) (hx : x ∈ starts N) :
    jump (avg N x) j ≤ 2 * (four N j x * (weight N j)^4) + repeated N j := by
  let h := lengthAt N j
  let S := Ioc 0 (h+h)
  let z := shift x h
  have hh : 0 < h := by
    have h1 := (short_lengths N j hj).1
    exact lt_of_lt_of_le (by omega : 0 < N/2) h1
  have he : lengthAt N (j+1) = h+h := by
    dsimp [h,lengthAt]
    rw [pow_succ]
    ring
  have hw : 0 < weight N j := by
    have : 0 < lengthAt N j := hh
    unfold weight
    positivity
  have h4 := fourth_bound S z
  have hm : Real.log ((x+h+h:ℕ):ℝ) ≤ Real.log ((300*N^2:ℕ):ℝ) := by
    apply Real.log_le_log (by positivity)
    have hxn := (mem_Icc.mp hx).2.trans (strip_bound N)
    have hn : h ≤ 128*N^2 := (short_lengths N j hj).2
    exact_mod_cast (by omega : x+h+h ≤ 300*N^2)
  have hl : 0 ≤ Real.log ((x+h+h:ℕ):ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x+h+h))
  have hb : (∑ i ∈ S, (z i)^2) ≤ 2*(h:ℝ)*(Real.log ((300*N^2:ℕ):ℝ))^2 := by
    apply (shift_square x h).trans
    gcongr
  have hS : 0 ≤ ∑ i ∈ S, (z i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hp : (∑ i ∈ S, z i)^4 * (weight N j)^4 ≤
      2 * (four N j x * (weight N j)^4) + repeated N j := by
    calc
      _ ≤ (2*off S z + 114*(2*(h:ℝ)*(Real.log ((300*N^2:ℕ):ℝ))^2)^2)*(weight N j)^4 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply h4.trans
        gcongr
      _ = _ := by
        change (2*four N j x + _)*(weight N j)^4 = _
        unfold repeated
        dsimp [h]
        ring
  apply le_trans _ hp
  rw [← mul_pow]
  unfold jump
  rcases le_total (avg N x (j+1) - avg N x j) 0 with hL|hR
  · rw [max_eq_left hL,mul_zero,zero_pow (by decide : (4:ℕ) ≠ 0)]
    exact by positivity
  · rw [max_eq_right hR]
    apply le_of_eq
    congr 1
    have hz : (∑ i ∈ S, z i) = mass (x+h) h - mass x h := shift_sum x h
    rw [hz]
    unfold avg weight
    rw [he,mass_add, Nat.cast_add]
    change 10*((j:ℝ)+1)*((j:ℝ)+2)*((mass x h + mass (x+h) h)/((h:ℝ)+h) - mass x h/h) =
      _ * (5*((j:ℝ)+1)*((j:ℝ)+2)/h)
    field_simp
    ring

end LegendreHaar

namespace LegendreHaar
open Filter Finset

noncomputable def correlation (N : ℕ) : ℝ :=
  ∑ j ∈ range (depth N), (∑ x ∈ starts N, four N j x) * (weight N j)^4

theorem repeated_total : ∀ᶠ N : ℕ in atTop,
    ∑ j ∈ range (depth N), ((starts N).card:ℝ) * repeated N j ≤ (N:ℝ)/16 := by
  filter_upwards [collision_budget] with N hb
  have hp : 0 < depth N := Nat.succ_pos _
  have hc : ((starts N).card:ℝ) ≤ 5*(N:ℝ)^2 + 1 := by
    exact_mod_cast (show (starts N).card ≤ 5*N^2 + 1 by unfold starts; rw [Nat.card_Icc]; have := strip_bound N; omega)
  calc
    _ ≤ ∑ _j ∈ range (depth N), (N:ℝ)/(16*(depth N:ℝ)) := by
      refine sum_le_sum fun j hj => ?_
      have hj' : j < depth N := mem_range.mp hj
      obtain ⟨ha,ha'⟩ := short_lengths N j hj'
      have h := hb j _ hj' ha ha'
      refine (mul_le_mul_of_nonneg_right hc (by unfold repeated; positivity : 0 ≤ repeated N j)).trans ?_
      unfold repeated weight depth
      push_cast
      push_cast at h
      linarith only [h]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_range]
      field_simp

theorem correlation_cost : ∀ᶠ N : ℕ in atTop, moment N ≤ 2*correlation N + (N:ℝ)/16 := by
  filter_upwards [repeated_total,eventually_ge_atTop (10:ℕ)] with N hr hn
  unfold moment energy
  rw [sum_comm]
  apply le_trans _ (add_le_add_right hr (2*correlation N))
  unfold correlation
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [sum_mul, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  exact sum_le_sum fun x hx => point N j x hn (mem_range.mp hj) hx



theorem empty_cost : ∀ᶠ N : ℕ in atTop,
    (((starts N).filter (fun x => (Ioc x (x+N)).filter Nat.Prime = ∅)).card:ℝ) ≤
    2*correlation N + (N:ℝ)/16 := by
  filter_upwards [high_avg,correlation_cost] with N hl hc
  let E := (starts N).filter (fun x => (Ioc x (x+N)).filter Nat.Prime = ∅)
  have he (x : ℕ) (hx : x ∈ E) : 1 ≤ energy (avg N x) (depth N) := by
    obtain ⟨hs,hzero⟩ := mem_filter.mp hx
    apply (large_jump _ _ (hl x hs) _).le
    have hempty : (Ioc x (x+N/2)).filter Nat.Prime = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hw,hp⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := mem_Ioc.mp hw
      have hh : p ∈ (Ioc x (x+N)).filter Nat.Prime :=
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha,by omega⟩,hp⟩
      simp [hzero] at hh
    norm_num [avg,lengthAt,mass,hempty]
  calc
    _ = ∑ _x ∈ E, (1:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
    _ ≤ ∑ x ∈ E, energy (avg N x) (depth N) := sum_le_sum he
    _ ≤ moment N := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => energy_nonneg _ _)
    _ ≤ _ := hc

end LegendreHaar

theorem OMA.solution : OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1.H1 := by
  unfold OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1.H1
  exact LegendreHaar.empty_cost
