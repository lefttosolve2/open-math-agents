import OMAStatements.S_mo_334579
import Mathlib

open OMA.S_mo_334579

namespace OMA.P_mo_334579

private theorem triangle_lip (a0 a1 b0 b1 c0 c1 : E) (s t u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
    ‖triangle a0 a1 b0 b1 c0 c1 s u v - triangle a0 a1 b0 b1 c0 c1 t u v‖ ≤
      |s - t| * budget a0 a1 b0 b1 c0 c1 := by
  have heq : triangle a0 a1 b0 b1 c0 c1 s u v - triangle a0 a1 b0 b1 c0 c1 t u v =
      (s-t) • ((1-u-v) • (a1-a0) + u • (b1-b0) + v • (c1-c0)) := by
    simp only [triangle, move, smul_add, smul_sub, sub_smul, smul_smul]
    module
  rw [heq, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold budget
  calc
    ‖(1-u-v) • (a1-a0) + u • (b1-b0) + v • (c1-c0)‖ ≤
        ‖(1-u-v) • (a1-a0)‖ + ‖u • (b1-b0)‖ + ‖v • (c1-c0)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖a1-a0‖ + ‖b1-b0‖ + ‖c1-c0‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1-u-v),
        abs_of_nonneg hu, abs_of_nonneg hv]
      nlinarith [norm_nonneg (a1-a0), norm_nonneg (b1-b0), norm_nonneg (c1-c0)]

end OMA.P_mo_334579

open OMA.P_mo_334579

theorem OMA.solution : type_of% @OMA.S_mo_334579.main := by
  classical
  intro a0 a1 b0 b1 c0 c1 N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hgrid (t u v : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
      (huv : u+v ≤ 1) (hc : ‖triangle a0 a1 b0 b1 c0 c1 t u v‖ = 1) :
      ∃ k : ℕ, k ≤ N ∧ |(k:ℝ)/(N:ℝ)-t| ≤ 1/(N:ℝ) ∧
        OMA.S_mo_334579.residual a0 a1 b0 b1 c0 c1 ((k:ℝ)/(N:ℝ)) u v ≤ budget a0 a1 b0 b1 c0 c1 / N := by
    let k := ⌊t * N⌋₊
    have hk0 : 0 ≤ t * N := mul_nonneg ht0 (le_of_lt hNpos)
    have hkl : (k : ℝ) ≤ t * N := Nat.floor_le hk0
    have hku : t * N < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hkn : k ≤ N := by
      have : (k : ℝ) ≤ N := by nlinarith
      exact_mod_cast this
    have hdist : |(k:ℝ)/N-t| ≤ 1/(N:ℝ) := by
      have hlo : (k : ℝ) / N ≤ t := (div_le_iff₀ hNpos).2 (by nlinarith)
      have hhi : t < ((k : ℝ) + 1) / N := (lt_div_iff₀ hNpos).2 (by nlinarith)
      have he : ((k : ℝ) + 1) / N = (k : ℝ) / N + 1 / N := by ring
      rw [he] at hhi
      rw [abs_le]
      constructor <;> linarith
    refine ⟨k, hkn, hdist, ?_⟩
    unfold OMA.S_mo_334579.residual
    rw [← hc]
    calc
      |‖triangle a0 a1 b0 b1 c0 c1 (k / N) u v‖ - ‖triangle a0 a1 b0 b1 c0 c1 t u v‖| ≤
          ‖triangle a0 a1 b0 b1 c0 c1 (k / N) u v - triangle a0 a1 b0 b1 c0 c1 t u v‖ := abs_norm_sub_norm_le _ _
      _ ≤ |(k:ℝ)/N-t| * budget a0 a1 b0 b1 c0 c1 := triangle_lip _ _ _ _ _ _ _ _ _ _ hu hv huv
      _ ≤ budget a0 a1 b0 b1 c0 c1 / N := by
        have hb : 0 ≤ budget a0 a1 b0 b1 c0 c1 := by unfold budget; positivity
        calc
          _ ≤ (1 / (N:ℝ)) * budget a0 a1 b0 b1 c0 c1 := mul_le_mul_of_nonneg_right hdist hb
          _ = _ := by ring
  refine ⟨hgrid, ?_⟩
  intro hn ⟨t,u,v,ht0,ht1,hu,hv,huv,hc⟩
  obtain ⟨k,hkn,_,hres⟩ := hgrid t u v ht0 ht1 hu hv huv hc
  exact (not_lt_of_ge hres) (hn k hkn u v hu hv huv)

