import OMAStatements.S_mo_482961
import Mathlib

open Filter Topology OMA.S_mo_482961

section

variable {E : Type} [AddCommGroup E] [Module ℂ E]

lemma hh_nrm_sq (d : InnerProductSpace.Core ℂ E) (x : E) :
    nrm d x ^ 2 = (d.inner x x).re := by
  unfold nrm
  exact Real.sq_sqrt (d.re_inner_nonneg x)

lemma hh_self (d : InnerProductSpace.Core ℂ E) (x : E) :
    d.inner x x = (((d.inner x x).re : ℝ) : ℂ) :=
  (Complex.conj_eq_iff_re.mp (d.conj_inner_symm x x)).symm

lemma hh_add_right (d : InnerProductSpace.Core ℂ E) (x y z : E) :
    d.inner x (y + z) = d.inner x y + d.inner x z := by
  rw [← d.conj_inner_symm, d.add_left, map_add, d.conj_inner_symm, d.conj_inner_symm]

lemma hh_smul_right (d : InnerProductSpace.Core ℂ E) (a : ℂ) (x y : E) :
    d.inner x (a • y) = a * d.inner x y := by
  rw [← d.conj_inner_symm, d.smul_left, map_mul, d.conj_inner_symm, Complex.conj_conj]

lemma hh_expand (d : InnerProductSpace.Core ℂ E) (a : ℂ) (x y : E) :
    d.inner (x + a • y) (x + a • y) = d.inner x x + a * d.inner x y
      + (starRingEnd ℂ) a * d.inner y x + (starRingEnd ℂ) a * a * d.inner y y := by
  rw [d.add_left, hh_add_right, hh_add_right, d.smul_left, d.smul_left, hh_smul_right,
    hh_smul_right]
  ring

lemma hh_polar (d : InnerProductSpace.Core ℂ E) (x y : E) :
    4 * d.inner x y = d.inner (x + (1 : ℂ) • y) (x + (1 : ℂ) • y)
      - d.inner (x + (-1 : ℂ) • y) (x + (-1 : ℂ) • y)
      - Complex.I * d.inner (x + Complex.I • y) (x + Complex.I • y)
      + Complex.I * d.inner (x + (-Complex.I) • y) (x + (-Complex.I) • y) := by
  rw [hh_expand, hh_expand, hh_expand, hh_expand]
  simp only [map_one, map_neg, Complex.conj_I]
  linear_combination (2 * d.inner x y - 2 * d.inner y x) * Complex.I_sq

lemma hh_par (c : InnerProductSpace.Core ℂ E) (x y : E) :
    (c.inner (x + (1 : ℂ) • y) (x + (1 : ℂ) • y)).re
      + (c.inner (x + (-1 : ℂ) • y) (x + (-1 : ℂ) • y)).re
      + (c.inner (x + Complex.I • y) (x + Complex.I • y)).re
      + (c.inner (x + (-Complex.I) • y) (x + (-Complex.I) • y)).re
      = 4 * ((c.inner x x).re + (c.inner y y).re) := by
  have hC : c.inner (x + (1 : ℂ) • y) (x + (1 : ℂ) • y)
      + c.inner (x + (-1 : ℂ) • y) (x + (-1 : ℂ) • y)
      + c.inner (x + Complex.I • y) (x + Complex.I • y)
      + c.inner (x + (-Complex.I) • y) (x + (-Complex.I) • y)
      = 4 * (c.inner x x + c.inner y y) := by
    rw [hh_expand, hh_expand, hh_expand, hh_expand]
    simp only [map_one, map_neg, Complex.conj_I]
    linear_combination (-2 * c.inner y y) * Complex.I_sq
  rw [hh_self c (x + (1 : ℂ) • y), hh_self c (x + (-1 : ℂ) • y), hh_self c (x + Complex.I • y),
    hh_self c (x + (-Complex.I) • y), hh_self c x, hh_self c y] at hC
  exact_mod_cast hC

lemma hh_diff (c d1 d2 : InnerProductSpace.Core ℂ E) (e : ℝ)
    (h : ∀ x : E, |nrm d1 x ^ 2 - nrm d2 x ^ 2| ≤ e * nrm c x ^ 2) (x y : E) :
    ‖d1.inner x y - d2.inner x y‖ ≤ e * (nrm c x ^ 2 + nrm c y ^ 2) := by
  have key : ∀ v : E, ‖d1.inner v v - d2.inner v v‖ ≤ e * (c.inner v v).re := by
    intro v
    have h1 := h v
    rw [hh_nrm_sq, hh_nrm_sq, hh_nrm_sq] at h1
    rw [hh_self d1 v, hh_self d2 v, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h1
  have h4 : (4 : ℂ) * (d1.inner x y - d2.inner x y)
      = (d1.inner (x + (1 : ℂ) • y) (x + (1 : ℂ) • y)
          - d2.inner (x + (1 : ℂ) • y) (x + (1 : ℂ) • y))
      - (d1.inner (x + (-1 : ℂ) • y) (x + (-1 : ℂ) • y)
          - d2.inner (x + (-1 : ℂ) • y) (x + (-1 : ℂ) • y))
      - Complex.I * (d1.inner (x + Complex.I • y) (x + Complex.I • y)
          - d2.inner (x + Complex.I • y) (x + Complex.I • y))
      + Complex.I * (d1.inner (x + (-Complex.I) • y) (x + (-Complex.I) • y)
          - d2.inner (x + (-Complex.I) • y) (x + (-Complex.I) • y)) := by
    rw [mul_sub, hh_polar d1, hh_polar d2]
    ring
  have hn : ‖(4 : ℂ) * (d1.inner x y - d2.inner x y)‖
      ≤ e * (c.inner (x + (1 : ℂ) • y) (x + (1 : ℂ) • y)).re
      + e * (c.inner (x + (-1 : ℂ) • y) (x + (-1 : ℂ) • y)).re
      + e * (c.inner (x + Complex.I • y) (x + Complex.I • y)).re
      + e * (c.inner (x + (-Complex.I) • y) (x + (-Complex.I) • y)).re := by
    rw [h4]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (key _) (key _))) ?_)) ?_)
    · rw [norm_mul, Complex.norm_I, one_mul]
      exact key _
    · rw [norm_mul, Complex.norm_I, one_mul]
      exact key _
  rw [norm_mul] at hn
  have h44 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [h44] at hn
  have hp := hh_par c x y
  rw [hh_nrm_sq, hh_nrm_sq]
  have h5 : e * (c.inner (x + (1 : ℂ) • y) (x + (1 : ℂ) • y)).re
      + e * (c.inner (x + (-1 : ℂ) • y) (x + (-1 : ℂ) • y)).re
      + e * (c.inner (x + Complex.I • y) (x + Complex.I • y)).re
      + e * (c.inner (x + (-Complex.I) • y) (x + (-Complex.I) • y)).re
      = 4 * (e * ((c.inner x x).re + (c.inner y y).re)) := by
    rw [← mul_add, ← mul_add, ← mul_add, hp]
    ring
  linarith

end

theorem OMA.solution : type_of% @OMA.S_mo_482961.main := by
  intro X H c cn k kn ε _ hk hkn heq hε hlim z w
  obtain ⟨a, b, ha, _, hab⟩ := heq 0
  have hnn : ∀ (d : InnerProductSpace.Core ℂ H) (x : H), 0 ≤ nrm d x :=
    fun d x => Real.sqrt_nonneg _
  have hB : ∀ (n : ℕ) (x y : H), ‖(cn n).inner x y - (cn 0).inner x y‖
      ≤ ε n * (nrm c x ^ 2 + nrm c y ^ 2) :=
    fun n x y => hh_diff c (cn n) (cn 0) (ε n) (hε n) x y
  have hid : ∀ n : ℕ, ‖((kn n w : H) : X → ℂ) z - ((kn 0 w : H) : X → ℂ) z‖
      = ‖(cn n).inner (kn n w) (kn 0 z) - (cn 0).inner (kn n w) (kn 0 z)‖ := by
    intro n
    have e1 : (cn n).inner (kn n w) (kn 0 z) = ((kn 0 z : H) : X → ℂ) w := hkn n w (kn 0 z)
    have e2 : (cn 0).inner (kn n w) (kn 0 z)
        = (starRingEnd ℂ) (((kn n w : H) : X → ℂ) z) := by
      rw [← (cn 0).conj_inner_symm, hkn 0 z (kn n w)]
    have e3 : ((kn 0 z : H) : X → ℂ) w = (starRingEnd ℂ) (((kn 0 w : H) : X → ℂ) z) := by
      rw [← hkn 0 w (kn 0 z), ← (cn 0).conj_inner_symm, hkn 0 z (kn 0 w)]
    rw [e1, e2, e3, ← map_sub, Complex.norm_conj, norm_sub_rev]
  have hcs : ∀ x y : H, ‖c.inner x y‖ ≤ nrm c x * nrm c y :=
    fun x y => @InnerProductSpace.Core.norm_inner_le_norm ℂ H _ _ _ c.toCore x y
  have hlow : ∀ (n : ℕ) (x : H), (a ^ 2 - ε n) * nrm c x ^ 2 ≤ nrm (cn n) x ^ 2 := by
    intro n x
    have h1 := (hab x).1
    have h2 := (abs_le.mp (hε n x)).1
    have h3 : (a * nrm c x) ^ 2 ≤ nrm (cn 0) x ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg ha.le (hnn c x)) h1 2
    rw [mul_pow] at h3
    linarith
  have hbd : ∀ n : ℕ, ε n ≤ a ^ 2 / 2 →
      nrm c (kn n w) ^ 2 ≤ (2 * nrm c (k w) / a ^ 2) ^ 2 := by
    intro n hn
    have ht0 : 0 ≤ nrm c (kn n w) := hnn _ _
    have hK0 : 0 ≤ nrm c (k w) := hnn _ _
    have h1 := hlow n (kn n w)
    have h2 : nrm (cn n) (kn n w) ^ 2 ≤ nrm c (k w) * nrm c (kn n w) := by
      rw [hh_nrm_sq, hkn n w (kn n w), ← hk w (kn n w)]
      exact (Complex.re_le_norm _).trans (hcs _ _)
    have h3 : a ^ 2 / 2 * nrm c (kn n w) ^ 2 ≤ nrm c (k w) * nrm c (kn n w) := by
      nlinarith [sq_nonneg (nrm c (kn n w))]
    have h4 : nrm c (kn n w) ≤ 2 * nrm c (k w) / a ^ 2 := by
      rcases ht0.eq_or_lt with h0 | hpos
      · rw [← h0]
        positivity
      · rw [le_div_iff₀ (by positivity)]
        nlinarith
    exact pow_le_pow_left₀ ht0 h4 2
  have hev : ∀ᶠ n in atTop, ε n ≤ a ^ 2 / 2 :=
    ((tendsto_order.1 hlim).2 (a ^ 2 / 2) (by positivity)).mono fun n hn => hn.le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun n => |ε n| * ((2 * nrm c (k w) / a ^ 2) ^ 2 + nrm c (kn 0 z) ^ 2))
      atTop (𝓝 0) := by
    have := (hlim.abs).mul_const ((2 * nrm c (k w) / a ^ 2) ^ 2 + nrm c (kn 0 z) ^ 2)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hg
  filter_upwards [hev] with n hn
  rw [hid n]
  have h1 := hB n (kn n w) (kn 0 z)
  have h2 := hbd n hn
  have h3 : ε n * (nrm c (kn n w) ^ 2 + nrm c (kn 0 z) ^ 2)
      ≤ |ε n| * (nrm c (kn n w) ^ 2 + nrm c (kn 0 z) ^ 2) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h4 : |ε n| * (nrm c (kn n w) ^ 2 + nrm c (kn 0 z) ^ 2)
      ≤ |ε n| * ((2 * nrm c (k w) / a ^ 2) ^ 2 + nrm c (kn 0 z) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  linarith
