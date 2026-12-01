import OMAStatements.S_mo_231577
import Mathlib
open Polynomial Filter
open scoped Topology
noncomputable section
namespace OMA
private def t (z : ℂ) := (2/3 : ℂ)*(z+1/2)
private theorem ts {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖t z‖ ≤ 1 := by
 have h := norm_add_le z (1/2 : ℂ)
 norm_num at h
 unfold t
 rw [norm_mul]
 norm_num
 linarith
private theorem pts {z : ℂ} (hz : ‖z‖ = 1) : ‖(z-1/2)*t z‖ ≤ 5/6 := by
 have h : (z-1/2)*t z = (2/3)*(z^2-1/4) := by unfold t; ring
 rw [h,norm_mul]
 have H := norm_sub_le (z^2) (1/4 : ℂ)
 rw [norm_pow,hz] at H
 norm_num at H ⊢
 linarith
private def Q (n : ℕ) (k : ℂ) : ℂ[X] := 1 + C k * (C (2/3 : ℂ) * (X + C (1/2 : ℂ)))^n
private theorem ev (n : ℕ) (k z : ℂ) : (Q n k).eval z = 1+k*(t z)^n := by simp [Q,t]
private theorem qdeg (n : ℕ) (hn : 0<n) (k : ℂ) (hk : k ≠ 0) : (Q n k).natDegree = n := by
 unfold Q
 rw [natDegree_add_eq_right_of_natDegree_lt] <;> simp [natDegree_C_mul, natDegree_pow, hn,hk]
private theorem qb (n : ℕ) (k z : ℂ) (hk : ‖k‖ ≤ 1/2) (hz : ‖z‖ ≤ 1) : 1/2 ≤ ‖(Q n k).eval z‖ ∧ ‖(Q n k).eval z‖ ≤ 2 := by
 have ht := pow_le_one₀ (norm_nonneg _) (ts hz) (n := n)
 have hh : ‖k * t z ^ n‖ ≤ 1/2 := by
  rw [norm_mul,norm_pow]; nlinarith [mul_le_mul_of_nonneg_left ht (norm_nonneg k)]
 rw [ev]
 have A := norm_add_le (1:ℂ) (k*t z^n)
 have B := norm_sub_le (1+k*t z^n) (k*t z^n)
 simp only [add_sub_cancel_right,norm_one] at A B
 constructor <;> linarith
private theorem approx (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
 ‖(z-1/2)^n / (Q n (1/4)).eval z - (z-1/2)^n / (Q n (1/2)).eval z‖ < 2*(5/6:ℝ)^n := by
 have A := qb n (1/4) z (by norm_num) hz.le
 have B := qb n (1/2) z (by norm_num) hz.le
 have qa : (Q n (1/4)).eval z ≠ 0 := by intro h; rw [h, norm_zero] at A; linarith [A.1]
 have qb' : (Q n (1/2)).eval z ≠ 0 := by intro h; rw [h, norm_zero] at B; linarith [B.1]
 have eqn : (z-1/2)^n / (Q n (1/4)).eval z - (z-1/2)^n / (Q n (1/2)).eval z =
  (1/4 : ℂ) * ((z-1/2)*t z)^n / ((Q n (1/4)).eval z * (Q n (1/2)).eval z) := by
  rw [mul_pow, div_sub_div _ _ qa qb']
  congr 1
  simp only [ev]
  ring
 rw [eqn, norm_div, norm_mul, norm_mul, norm_pow]
 norm_num
 have hp := pow_le_pow_left₀ (norm_nonneg ((z-1/2)*t z)) (pts hz) n
 rw [norm_mul] at hp
 have hd : 1/4 ≤ ‖(Q n (1/4)).eval z‖ * ‖(Q n (1/2)).eval z‖ := by nlinarith [A.1,B.1]
 have hdpos : 0 < ‖(Q n (1/4)).eval z‖ * ‖(Q n (1/2)).eval z‖ := by linarith
 apply lt_of_le_of_lt ( (div_le_iff₀ hdpos).2 ?_) ?_
 · exact (5/6:ℝ)^n
 · nlinarith [mul_le_mul_of_nonneg_left hd (pow_nonneg (by norm_num : (0:ℝ) ≤ 5/6) n)]
 · nlinarith [pow_pos (by norm_num : (0:ℝ) < 5/6) n]
private theorem limit (a b c d : ℝ) (ha : 0<a) :
 Tendsto (fun n : ℕ => (2*(5/6:ℝ)^n)^a * (1/2:ℝ)^b * (2:ℝ)^c * (n:ℝ)^d) atTop (𝓝 0) := by
 have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d (-(Real.log (5/6)*a)) (by have := Real.log_neg (by norm_num : (0:ℝ)<5/6) (by norm_num : (5/6:ℝ)<1); nlinarith)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
 have he (n : ℕ) : ((5/6:ℝ)^n)^a = Real.exp (- (-(Real.log (5/6)*a)) * (n:ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 5/6), Real.rpow_def_of_pos (by norm_num : (0:ℝ)<5/6)]
  congr 1
  ring
 have hh' := hh.const_mul ((2:ℝ)^a * (1/2:ℝ)^b * (2:ℝ)^c)
 simp only [mul_zero] at hh'
 convert hh' using 1
 funext n
 rw [Real.mul_rpow (by norm_num) (by positivity), he]
 simp only [Function.comp_apply]
 ring
end OMA
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231577.main) := by
 intro h
 rcases h with ⟨a,b,c,d,ha,h⟩
 have hh := (OMA.limit a b c d ha).eventually_lt_const (by norm_num : (0:ℝ)<1/4)
 obtain ⟨N,hN⟩ := eventually_atTop.mp hh
 let n := N+1
 have hn : 0<n := by dsimp [n]; omega
 let p : ℂ[X] := (X-C (1/2))^n
 have pd : p.natDegree = n := by simp [p, natDegree_pow]
 have pm : p.Monic := (monic_X_sub_C _).pow n
 have pr : ∀ z : ℂ, p.IsRoot z → ‖z‖ < 1 := by
  intro z hz
  have hz' : (z-1/2)^n = 0 := by simpa [p, IsRoot] using hz
  have hz'' := (pow_eq_zero_iff (by omega : n ≠ 0)).mp hz'
  have : z = 1/2 := sub_eq_zero.mp hz''
  rw [this]; norm_num
 have qr : ∀ z : ℂ, (OMA.Q n (1/4)).IsRoot z → 1 < ‖z‖ := by
  intro z hz
  by_contra H
  have B := OMA.qb n (1/4) z (by norm_num) (le_of_not_gt H)
  have hz' : (OMA.Q n (1/4)).eval z = 0 := hz
  rw [hz', norm_zero] at B
  linarith [B.1]
 have conclusion := h n (2*(5/6:ℝ)^n) (1/2) 2 hn (by positivity) (by norm_num) (by norm_num)
  p (OMA.Q n (1/4)) p (OMA.Q n (1/2)) pd (OMA.qdeg n hn _ (by norm_num)) pd (OMA.qdeg n hn _ (by norm_num)) pm pm pr qr
  (fun z hz => OMA.qb n _ z (by norm_num) hz.le)
  (fun z hz => OMA.qb n _ z (by norm_num) hz.le)
  (by intro z hz; simpa [p] using OMA.approx n hz)
  1 (by norm_num)
 have small := hN n (by dsimp [n]; omega)
 norm_num [OMA.ev, OMA.t] at conclusion
 linarith
