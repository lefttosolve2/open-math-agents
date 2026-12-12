import OMAStatements.S_mo_162697
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open OMA.S_mo_162697

namespace OMA.P_mo_162697

lemma bilinear_zero {V : Type} [AddCommGroup V] [Module ℝ V]
    {B : V → V → ℝ} (h : IsSymmBilinear B) : B 0 0 = 0 := by
  have he := h.1 0 0 0
  rw [add_zero] at he
  linarith

lemma prod_pos {V W : Type} [Zero V] [Zero W]
    {g : V → V → ℝ} {j : W → W → ℝ}
    (hg : IsPosDef g) (hj : IsPosDef j) (hg0 : g 0 0 = 0) (hj0 : j 0 0 = 0) :
    IsPosDef (prodBilinear g j) := by
  classical
  rintro ⟨x, y⟩ h
  change 0 < g x x + j y y
  by_cases hx : x = 0
  · subst x
    have hy : y ≠ 0 := by
      intro hy
      subst y
      exact h rfl
    simpa [hg0] using hj y hy
  · have hy : 0 ≤ j y y := by
      by_cases hy : y = 0
      · simp [hy, hj0]
      · exact (hj y hy).le
    exact add_pos_of_pos_of_nonneg (hg x hx) hy

lemma eucl_pos (k : ℕ) : IsPosDef (euclDot k) := by
  classical
  intro x hx
  unfold euclDot
  apply Finset.sum_pos' (fun i _ => mul_self_nonneg (x i))
  by_contra! h
  apply hx
  funext i
  have hi := h i (Finset.mem_univ i)
  change x i = 0
  nlinarith [hi]

end OMA.P_mo_162697

open OMA.P_mo_162697

theorem OMA.solution : type_of% @OMA.S_mo_162697.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam R₀ f₀ gNormSq R_val f_val gradSq h hR hf hg t
    obtain ⟨dR, df, dg, hR', hf', hg', he⟩ := h 0
    rw [← hR, ← hf, ← hg]
    simp only [zero_add] at hR' hf' hg'
    linear_combination hR' t + hg' t - 2 * lam * hf' t + t * he
  · intro V W _ _ _ _ lam g R H j S J hg hR _ hj hS _ hgp hjp hRn hSn hsol hsol'
    refine ⟨⟨?_, ?_, ?_⟩, prod_pos hgp hjp (bilinear_zero hg) (bilinear_zero hj),
      ?_, ⟨hsol.1, ?_⟩, ?_⟩
    · intro x y z
      change g (x.1 + y.1) z.1 + j (x.2 + y.2) z.2 = _
      rw [hg.1, hj.1]
      unfold prodBilinear
      ring
    · intro c x y
      change g (c • x.1) y.1 + j (c • x.2) y.2 = _
      rw [hg.2.1, hj.2.1]
      unfold prodBilinear
      ring
    · intro x y
      exact congrArg₂ (· + ·) (hg.2.2 x.1 y.1) (hj.2.2 x.2 y.2)
    · intro x
      exact add_nonneg (hRn x.1) (hSn x.2)
    · intro x y
      unfold prodBilinear
      linear_combination hsol.2 x.1 y.1 + hsol'.2 x.2 y.2
    · rintro ⟨u, hu₀, hu⟩ he
      have hp := he (u, (0 : W))
      simp only [prodBilinear, bilinear_zero hS, bilinear_zero hj, add_zero] at hp
      exact hp.elim hu₀ hu
  · intro k lam hlam
    refine ⟨⟨?_, ?_, ?_⟩, eucl_pos k, fun _ => le_rfl,
      ⟨hlam, fun _ _ => zero_add _⟩, ?_⟩
    · intro x y z
      simp [euclDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    · intro c x y
      simp [euclDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    · intro x y
      simp only [euclDot]
      exact Finset.sum_congr rfl (fun i _ => mul_comm (x i) (y i))
    · intro x
      have he : euclDot k (lam • x) (lam • x) = (lam * lam) * euclDot k x x := by
        simp only [euclDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [he, gaussianPotential]
      ring
  · intro lam hlam
    have hg : IsPosDef stdR2Dot := by
      change IsPosDef (prodBilinear (fun a b : ℝ => a * b) (fun a b : ℝ => a * b))
      have h : IsPosDef (fun a b : ℝ => a * b) := fun _ hx => mul_self_pos.mpr hx
      exact prod_pos h h (by simp) (by simp)
    have hp := prod_pos hg (eucl_pos 1) (by simp [stdR2Dot]) (by simp [euclDot])
    let u : (ℝ × ℝ) × (Fin 1 → ℝ) := ((1, 0), 0)
    have hu : 0 < prodBilinear (nonEinsteinRic lam) (fun _ _ => 0) u u ∧
        prodBilinear (nonEinsteinRic lam) (fun _ _ => 0) u u <
          lam * prodBilinear stdR2Dot (euclDot 1) u u := by
      simp [u, prodBilinear, stdR2Dot, euclDot, nonEinsteinRic]
      exact hlam
    refine ⟨hp, ?_, ⟨hlam, ?_⟩, ?_, ⟨u, hu⟩, ?_⟩
    · intro x
      simp only [prodBilinear, add_zero, nonEinsteinRic]
      exact add_nonneg (mul_nonneg (by linarith) (mul_self_nonneg _))
        (mul_nonneg (by linarith) (mul_self_nonneg _))
    · intro x y
      unfold prodBilinear stdR2Dot nonEinsteinRic nonEinsteinHess
      ring
    · refine ⟨((0, 0), fun _ => 1), ?_, by simp [prodBilinear, nonEinsteinRic]⟩
      intro h
      have he := congrArg (fun v : (ℝ × ℝ) × (Fin 1 → ℝ) => v.2 0) h
      exact one_ne_zero he
    · intro h
      exact (h u).elim (ne_of_gt hu.1) (ne_of_lt hu.2)
