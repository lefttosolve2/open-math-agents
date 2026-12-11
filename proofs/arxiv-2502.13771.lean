import OMAStatements.S_arxiv_2502_13771
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open OMA.S_arxiv_2502_13771
open Set

namespace OMA.P_arxiv_2502_13771

lemma coercivity {M : ℕ} (lam u : Fin M → ℝ) (s L : ℝ)
    (hL : 0 ≤ L) (hl : ∀ k, L ≤ lam k) (hs : 0 ≤ s) :
    L ^ s * modeNormSq u ≤ fracEnergy lam s u := by
  unfold modeNormSq fracEnergy modeDot specFracLap
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have h := Real.rpow_le_rpow hL (hl k) hs
  calc
    L ^ s * (u k * u k) ≤ lam k ^ s * (u k * u k) :=
      mul_le_mul_of_nonneg_right h (mul_self_nonneg _)
    _ = lam k ^ s * u k * u k := by ring

lemma expDeriv (a t : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (a * x))
    (a * Real.exp (a * t)) t := by
  convert ((hasDerivAt_id t).const_mul a).exp using 1 <;> simp [mul_comm]

lemma normDeriv {M : ℕ} (u v : Fin M → ℝ → ℝ) (t : ℝ)
    (h : ∀ k, HasDerivAt (u k) (v k t) t) :
    HasDerivAt (fun x => modeNormSq (fun k => u k x))
      (2 * ∑ k : Fin M, u k t * v k t) t := by
  unfold modeNormSq modeDot
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro k _
  rw [show 2 * (u k t * v k t) = v k t * u k t + u k t * v k t by ring]
  exact (h k).fun_mul (h k)

lemma decay (f g : ℝ → ℝ) (a : ℝ) (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, 0 ≤ x → g x ≤ a * f x) (t : ℝ) (ht : 0 ≤ t) :
    f t ≤ Real.exp (a * t) * f 0 := by
  have hd (x : ℝ) : HasDerivAt (fun y => Real.exp (-a * y) * f y)
      (Real.exp (-a * x) * (g x - a * f x)) x := by
    rw [show Real.exp (-a * x) * (g x - a * f x) =
      -a * Real.exp (-a * x) * f x + Real.exp (-a * x) * g x by ring]
    exact (expDeriv (-a) x).fun_mul (hf x)
  have hdiff : Differentiable ℝ (fun y => Real.exp (-a * y) * f y) :=
    fun x => (hd x).differentiableAt
  have hm : AntitoneOn (fun y => Real.exp (-a * y) * f y) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact hdiff.continuous.continuousOn
    · exact hdiff.differentiableOn
    · intro x hx
      rw [(hd x).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hg x (interior_subset hx)))
  have hh := hm (show (0 : ℝ) ∈ Ici 0 by simp) (show t ∈ Ici 0 from ht) ht
  simp at hh
  have he : Real.exp (a * t) * Real.exp (-a * t) = 1 := by
    rw [← Real.exp_add, show a * t + -a * t = 0 by ring, Real.exp_zero]
  calc
    f t = Real.exp (a * t) * (Real.exp (-a * t) * f t) := by rw [← mul_assoc, he, one_mul]
    _ ≤ Real.exp (a * t) * f 0 := mul_le_mul_of_nonneg_left (by simpa only [neg_mul] using hh) (Real.exp_pos _).le

lemma duhamel (u v F : ℝ → ℝ) (a : ℝ) (hu : ∀ t, HasDerivAt u (v t) t)
    (hF : Continuous F) (he : ∀ t, v t + a * u t = F t) (t : ℝ) :
    u t = Real.exp (-a * t) * u 0 +
      ∫ τ in (0 : ℝ)..t, Real.exp (-a * (t - τ)) * F τ := by
  have hd (x : ℝ) : HasDerivAt (fun y => Real.exp (a * y) * u y)
      (Real.exp (a * x) * F x) x := by
    rw [← he x]
    rw [show Real.exp (a * x) * (v x + a * u x) =
      a * Real.exp (a * x) * u x + Real.exp (a * x) * v x by ring]
    exact (expDeriv a x).fun_mul (hu x)
  have hc : Continuous (fun x : ℝ => Real.exp (a * x) * F x) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun x _ => hd x) (hc.intervalIntegrable 0 t)
  simp at hi
  have hk : (fun τ => Real.exp (-a * (t - τ)) * F τ) =
      (fun τ => Real.exp (-a * t) * (Real.exp (a * τ) * F τ)) := by
    funext τ
    rw [show -a * (t - τ) = -a * t + a * τ by ring, Real.exp_add]
    ring
  rw [hk, intervalIntegral.integral_const_mul, hi]
  have H : Real.exp (-a * t) * Real.exp (a * t) = 1 := by
    rw [← Real.exp_add, show -a * t + a * t = 0 by ring, Real.exp_zero]
  calc
    u t = (Real.exp (-a * t) * Real.exp (a * t)) * u t := by rw [H, one_mul]
    _ = _ := by ring

end OMA.P_arxiv_2502_13771

open OMA.P_arxiv_2502_13771

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_13771.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M lam u v s s₁ s₂ L hp hL hl hs _
    refine ⟨?_, ?_, coercivity lam u s L hL.le hl hs.le⟩
    · unfold modeDot specFracLap
      apply Finset.sum_congr rfl
      intro k _
      ring
    · funext k
      simp only [specFracLap, Real.rpow_add (hp k)]
      ring
  · intro M lam u d s L hd hs _ hL hl
    let U := fun k t => fracHeatSemigroup lam d s t u k
    have hU (k : Fin M) (t : ℝ) : HasDerivAt (U k) (-d * lam k ^ s * U k t) t := by
      unfold U fracHeatSemigroup
      rw [show -d * lam k ^ s * (Real.exp (-d * lam k ^ s * t) * u k) =
        (-d * lam k ^ s * Real.exp (-d * lam k ^ s * t)) * u k by ring]
      exact (expDeriv (-d * lam k ^ s) t).mul_const (u k)
    have hN (t : ℝ) : HasDerivAt (fun x => modeNormSq (fun k => U k x))
        (-2 * d * fracEnergy lam s (fun k => U k t)) t := by
      convert normDeriv U (fun k x => -d * lam k ^ s * U k x) t (fun k => hU k t) using 1
      unfold fracEnergy modeDot specFracLap
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    refine ⟨?_, ?_, ?_⟩
    · intro k t
      convert hU k t using 1 <;> unfold U specFracLap <;> ring
    · intro t
      rw [show -d * fracEnergy lam s (fracHeatSemigroup lam d s t u) =
        (1 / 2 : ℝ) * (-2 * d * fracEnergy lam s (fun k => U k t)) by unfold U; ring]
      exact (hN t).const_mul (1 / 2 : ℝ)
    · intro t ht
      have H := decay _ _ (-2 * d * L ^ s) hN (fun x _ => by
        have hb := coercivity lam (fun k => U k x) s L hL.le hl hs.le
        nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hb)]) t ht
      simpa [U, fracHeatSemigroup, modeNormSq, modeDot] using H
  · intro m a mass v K B hm hb
    have hW (t : ℝ) : HasDerivAt (weightedMass a mass) (∑ i, a i * v i t) t := by
      unfold weightedMass
      apply HasDerivAt.fun_sum
      intro i _
      exact (hm i t).const_mul (a i)
    constructor
    · rintro rfl rfl t ht
      simpa using decay _ _ 0 hW (fun x hx => by simpa using hb x hx) t ht
    · intro hK t ht
      have H := decay _ _ K (fun x => (hW x).add_const (B / K)) (fun x hx => by
        have hh := hb x hx
        have hq : K * (B / K) = B := by field_simp
        linarith) t ht
      linarith
  · intro M lam u v F d s L C hd hs _ hL hl hu hF he
    constructor
    · intro k t
      simpa only [neg_mul] using duhamel (u k) (v k) (F k) (d * lam k ^ s) (hu k) (hF k) (he k) t
    · intro hr t ht
      apply decay _ _ (2 * (C - d * L ^ s)) (fun x => normDeriv u v x (fun k => hu k x)) _ t ht
      intro x hx
      have hsum : (∑ k : Fin M, u k x * v k x) =
          (∑ k : Fin M, u k x * F k x) - d * fracEnergy lam s (fun k => u k x) := by
        unfold fracEnergy modeDot specFracLap
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [← he k x]
        ring
      rw [hsum]
      have hb := coercivity lam (fun k => u k x) s L hL.le hl hs.le
      have hc := hr x hx
      nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hb)]
