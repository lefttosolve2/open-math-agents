import OMAStatements.S_mo_482961
import Mathlib

namespace OMA.MO482961

open Filter Topology OMA.S_mo_482961

variable {E : Type} [AddCommGroup E] [Module ℂ E]

theorem nrm_nonneg (b : InnerProductSpace.Core ℂ E) (x : E) : 0 ≤ nrm b x := Real.sqrt_nonneg _

theorem self (b : InnerProductSpace.Core ℂ E) (x : E) :
    RCLike.re (b.inner x x) = nrm b x ^ 2 := (Real.sq_sqrt (b.re_inner_nonneg x)).symm

theorem cs (b : InnerProductSpace.Core ℂ E) (x y : E) :
    ‖b.inner x y‖ ≤ nrm b x * nrm b y :=
  @InnerProductSpace.Core.norm_inner_le_norm ℂ E _ _ _ b.toCore x y

theorem polar (b : InnerProductSpace.Core ℂ E) (x y : E) :
    RCLike.re (b.inner x y) = (nrm b (x + y) ^ 2 - nrm b (x - y) ^ 2) / 4 := by
  let : NormedAddCommGroup E := @InnerProductSpace.Core.toNormedAddCommGroup ℂ E _ _ _ b
  let : InnerProductSpace ℂ E := InnerProductSpace.ofCore b.toCore
  have h := re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four (𝕜 := ℂ) x y
  simp only [← sq] at h
  exact h

theorem para (b : InnerProductSpace.Core ℂ E) (x y : E) :
    nrm b (x + y) ^ 2 + nrm b (x - y) ^ 2 = 2 * (nrm b x ^ 2 + nrm b y ^ 2) := by
  let : NormedAddCommGroup E := @InnerProductSpace.Core.toNormedAddCommGroup ℂ E _ _ _ b
  let : InnerProductSpace ℂ E := InnerProductSpace.ofCore b.toCore
  exact parallelogram_law_with_norm ℂ x y

theorem sub_left (b : InnerProductSpace.Core ℂ E) (x y z : E) :
    b.inner (x - y) z = b.inner x z - b.inner y z :=
  @InnerProductSpace.Core.inner_sub_left ℂ E _ _ _ b.toCore x y z

end OMA.MO482961

open Filter Topology OMA.S_mo_482961 OMA.MO482961 in
theorem OMA.solution : type_of% @OMA.S_mo_482961.main := by
  intro X H c cn k kn ε _hcomplete _hk hkn heq hε hε0 z w
  obtain ⟨a0, b0, ha0, hb0, h0⟩ := heq 0
  set u : ℕ → H := fun n => kn n w with hu
  set M : ℝ := 2 * nrm (cn 0) (u 0) with hM
  have hcx : ∀ x : H, nrm c x ^ 2 ≤ nrm (cn 0) x ^ 2 / a0 ^ 2 := by
    intro x
    rw [le_div_iff₀ (by positivity)]
    have h1 := (h0 x).1
    have hn := nrm_nonneg c x
    nlinarith [mul_nonneg ha0.le hn]
  have hev : ∀ᶠ n in atTop, |ε n| ≤ a0 ^ 2 / 2 := by
    have h := hε0.abs
    rw [abs_zero] at h
    exact h.eventually (Iic_mem_nhds (by positivity))
  have hbound : ∀ n, |ε n| ≤ a0 ^ 2 / 2 →
      nrm (cn 0) (u n - u 0) ^ 2 ≤ |ε n| * M ^ 2 / a0 ^ 2 := by
    intro n hn
    have hq : ∀ x : H, |nrm (cn n) x ^ 2 - nrm (cn 0) x ^ 2| ≤ |ε n| * nrm c x ^ 2 := fun x =>
      (hε n x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    have hrep : ∀ f : H, (cn n).inner (u n) f = (cn 0).inner (u 0) f := fun f => by
      rw [hu]
      simp only
      rw [hkn n w f, hkn 0 w f]
    have e1 : nrm (cn n) (u n) ^ 2 ≤ nrm (cn 0) (u 0) * nrm (cn 0) (u n) := by
      rw [← self (cn n) (u n), hrep (u n)]
      exact (RCLike.re_le_norm _).trans (cs (cn 0) (u 0) (u n))
    have e2 : nrm (cn 0) (u n) ^ 2 / 2 ≤ nrm (cn n) (u n) ^ 2 := by
      have h1 := (abs_le.mp (hq (u n))).1
      have h2 := hcx (u n)
      have h3 : |ε n| * nrm c (u n) ^ 2 ≤ nrm (cn 0) (u n) ^ 2 / 2 := by
        calc |ε n| * nrm c (u n) ^ 2
            ≤ (a0 ^ 2 / 2) * (nrm (cn 0) (u n) ^ 2 / a0 ^ 2) :=
              mul_le_mul hn h2 (sq_nonneg _) (by positivity)
          _ = nrm (cn 0) (u n) ^ 2 / 2 := by field_simp
      linarith
    have e3 : nrm (cn 0) (u n) ≤ M := by
      have hnn := nrm_nonneg (cn 0) (u n)
      have h1 : nrm (cn 0) (u n) ^ 2 / 2 ≤ nrm (cn 0) (u 0) * nrm (cn 0) (u n) := e2.trans e1
      have hm := nrm_nonneg (cn 0) (u 0)
      by_contra hcon
      rw [not_le] at hcon
      have htpos : 0 < nrm (cn 0) (u n) := by linarith
      have h2 : 0 < nrm (cn 0) (u n) * (nrm (cn 0) (u n) - 2 * nrm (cn 0) (u 0)) :=
        mul_pos htpos (by linarith)
      nlinarith
    have e3' : nrm (cn 0) (u n) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (nrm_nonneg _ _) e3 2
    have e4 : nrm (cn 0) (u n - u 0) ^ 2 =
        RCLike.re ((cn 0).inner (u n) (u n - u 0)) -
          RCLike.re ((cn n).inner (u n) (u n - u 0)) := by
      rw [← self (cn 0) (u n - u 0), sub_left (cn 0) (u n) (u 0) (u n - u 0),
        ← hrep (u n - u 0)]
      simp
    have e5 : RCLike.re ((cn 0).inner (u n) (u n - u 0)) -
        RCLike.re ((cn n).inner (u n) (u n - u 0)) ≤
          |ε n| * nrm c (u n) ^ 2 / 2 + |ε n| * nrm c (u n - u 0) ^ 2 / 2 := by
      rw [polar (cn 0), polar (cn n)]
      have hp := (abs_le.mp (hq (u n + (u n - u 0)))).1
      have hm := (abs_le.mp (hq (u n - (u n - u 0)))).2
      have hpar := para c (u n) (u n - u 0)
      have hpar' : |ε n| * nrm c (u n + (u n - u 0)) ^ 2 +
          |ε n| * nrm c (u n - (u n - u 0)) ^ 2 =
            2 * (|ε n| * nrm c (u n) ^ 2 + |ε n| * nrm c (u n - u 0) ^ 2) := by
        rw [← mul_add, hpar]
        ring
      linarith
    have hs0 : 0 ≤ |ε n| := abs_nonneg _
    have hA : 0 < a0 ^ 2 := by positivity
    have ht0 : 0 ≤ |ε n| / a0 ^ 2 := div_nonneg hs0 hA.le
    have ht : |ε n| / a0 ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ hA]
      linarith
    have hA1 : |ε n| * nrm c (u n) ^ 2 ≤ |ε n| / a0 ^ 2 * M ^ 2 := by
      calc |ε n| * nrm c (u n) ^ 2 ≤ |ε n| * (nrm (cn 0) (u n) ^ 2 / a0 ^ 2) :=
            mul_le_mul_of_nonneg_left (hcx (u n)) hs0
        _ = |ε n| / a0 ^ 2 * nrm (cn 0) (u n) ^ 2 := by ring
        _ ≤ |ε n| / a0 ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left e3' ht0
    have hA2 : |ε n| * nrm c (u n - u 0) ^ 2 ≤ nrm (cn 0) (u n - u 0) ^ 2 / 2 := by
      calc |ε n| * nrm c (u n - u 0) ^ 2
          ≤ |ε n| * (nrm (cn 0) (u n - u 0) ^ 2 / a0 ^ 2) :=
            mul_le_mul_of_nonneg_left (hcx (u n - u 0)) hs0
        _ = |ε n| / a0 ^ 2 * nrm (cn 0) (u n - u 0) ^ 2 := by ring
        _ ≤ 1 / 2 * nrm (cn 0) (u n - u 0) ^ 2 :=
            mul_le_mul_of_nonneg_right ht (sq_nonneg _)
        _ = nrm (cn 0) (u n - u 0) ^ 2 / 2 := by ring
    have hfin : |ε n| * M ^ 2 / a0 ^ 2 = |ε n| / a0 ^ 2 * M ^ 2 := by ring
    have hnn : 0 ≤ |ε n| / a0 ^ 2 * M ^ 2 := mul_nonneg ht0 (sq_nonneg _)
    rw [hfin]
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun n => nrm (cn 0) (kn 0 z) * Real.sqrt (|ε n| * M ^ 2 / a0 ^ 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => |ε n| * M ^ 2 / a0 ^ 2) atTop (𝓝 0) := by
      have h := (hε0.abs.mul_const (M ^ 2)).div_const (a0 ^ 2)
      simpa using h
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    have h3 := h2.const_mul (nrm (cn 0) (kn 0 z))
    simpa using h3
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hg
  filter_upwards [hev] with n hn
  have hb := hbound n hn
  have hval : ((u n : H) : X → ℂ) z - ((u 0 : H) : X → ℂ) z =
      (cn 0).inner (kn 0 z) (u n - u 0) := by
    rw [hkn 0 z (u n - u 0)]
    simp
  rw [hval]
  refine (cs (cn 0) (kn 0 z) (u n - u 0)).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hb) (nrm_nonneg _ _)
