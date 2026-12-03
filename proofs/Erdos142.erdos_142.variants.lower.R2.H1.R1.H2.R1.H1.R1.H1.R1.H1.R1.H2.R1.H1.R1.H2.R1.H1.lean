import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

open scoped BigOperators
open MvPolynomial

namespace PatchMeanU1

noncomputable def residual {d : ℕ}
    (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
    (t : ℕ) (z : Fin d → ℤ) (i : Fin d) : ℝ :=
  (z i : ℝ) - aeval
    (Sum.elim (fun _ => (t : ℝ))
      (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)

set_option maxHeartbeats 1000000 in
lemma residual_unique {d : ℕ}
    (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
    (t : ℕ) (z w : Fin d → ℤ)
    (hz : ∀ i, |residual P t z i| ≤ 1 / 4)
    (hw : ∀ i, |residual P t w i| ≤ 1 / 4) : z = w := by
  have step : ∀ j : ℕ, ∀ i : Fin d, i.val < j → z i = w i := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      by_cases hij : i.val < j
      · exact ih i hij
      have he : i.val = j := by omega
      have hev :
          aeval (Sum.elim (fun _ => (t : ℝ))
            (fun l : Fin i.val => (z (l.castLE i.isLt.le) : ℝ))) (P i) =
          aeval (Sum.elim (fun _ => (t : ℝ))
            (fun l : Fin i.val => (w (l.castLE i.isLt.le) : ℝ))) (P i) := by
        apply congrArg (fun v : Unit ⊕ Fin i.val → ℝ => aeval v (P i))
        funext l
        cases l with
        | inl u => rfl
        | inr l =>
          simp only [Sum.elim_inr]
          rw [ih (l.castLE i.isLt.le) (by simpa only [Fin.val_castLE, he] using l.isLt)]
      have hzz := abs_le.mp (hz i)
      have hww := abs_le.mp (hw i)
      dsimp only [residual] at hzz hww
      rw [hev] at hzz
      have hd : |((z i - w i : ℤ) : ℝ)| < 1 := by
        rw [Int.cast_sub, abs_lt]
        constructor <;> linarith
      have hdi : |z i - w i| < 1 := by exact_mod_cast hd
      have hab := abs_lt.mp hdi
      omega
  funext i
  exact step d i i.isLt

set_option maxHeartbeats 1000000 in
lemma periodization_bound {d : ℕ}
    (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
    (φ : (Fin d → ℝ) → ℝ)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hsup : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) (t : ℕ) :
    0 ≤ (∑' z : Fin d → ℤ, φ (residual P t z)) ∧
    (∑' z : Fin d → ℤ, φ (residual P t z)) ≤ 1 := by
  classical
  by_cases hex : ∃ z : Fin d → ℤ, φ (residual P t z) ≠ 0
  · obtain ⟨z, hz⟩ := hex
    have hzero : ∀ w : Fin d → ℤ, w ≠ z → φ (residual P t w) = 0 := by
      intro w hw
      by_contra hn
      exact hw (residual_unique P t w z (hsup _ hn) (hsup _ hz))
    rw [tsum_eq_single z hzero]
    exact hφ _
  · have hzero : ∀ z : Fin d → ℤ, φ (residual P t z) = 0 := by
      simpa only [not_exists, not_not] using hex
    simp only [hzero, tsum_zero, le_refl, zero_le_one, and_self]

set_option maxHeartbeats 1000000 in
lemma mean_dichotomy (N : ℕ) (f g : ℕ → ℝ) (x a : ℝ)
    (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1)
    (hscore : Real.exp (-x) ≤ 𝔼 i : Fin N, (f i.val - a) * g i.val) :
    a + Real.exp (-(x + 1)) ≤ 𝔼 i : Fin N, f i.val ∨
    Real.exp (-x) / 2 ≤
      𝔼 i : Fin N, (f i.val - (𝔼 j : Fin N, f j.val)) * g i.val := by
  classical
  by_cases hN : N = 0
  · subst N
    have hbad : Real.exp (-x) ≤ 0 := by simpa using hscore
    exact False.elim (not_le_of_gt (Real.exp_pos _) hbad)
  haveI : NeZero N := ⟨hN⟩
  let m := 𝔼 i : Fin N, f i.val
  have hg0 : 0 ≤ 𝔼 i : Fin N, g i.val :=
    Finset.expect_nonneg (fun i _ => (hg i.val).1)
  have hg1 : (𝔼 i : Fin N, g i.val) ≤ 1 :=
    Finset.expect_le Finset.univ_nonempty (fun i _ => (hg i.val).2)
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have heq : Real.exp (-(x + 1)) * Real.exp 1 = Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hhalf : Real.exp (-(x + 1)) ≤ Real.exp (-x) / 2 := by
    have h := mul_le_mul_of_nonneg_left htwo (Real.exp_pos (-(x + 1))).le
    nlinarith
  have hdecomp : (𝔼 i : Fin N, (f i.val - a) * g i.val) =
      (𝔼 i : Fin N, (f i.val - m) * g i.val) +
        (m - a) * (𝔼 i : Fin N, g i.val) := by
    simp_rw [sub_mul, Finset.expect_sub_distrib, ← Finset.mul_expect]
    ring
  by_cases hm : a + Real.exp (-(x + 1)) ≤ m
  · exact Or.inl hm
  · right
    have hma : m - a ≤ Real.exp (-x) / 2 := by linarith
    have hp := mul_le_mul_of_nonneg_right hma hg0
    have hq := mul_le_mul_of_nonneg_left hg1 (by positivity : 0 ≤ Real.exp (-x) / 2)
    have hprod : (m - a) * (𝔼 i : Fin N, g i.val) ≤ Real.exp (-x) / 2 := by
      exact hp.trans (by simpa only [mul_one] using hq)
    rw [hdecomp] at hscore
    change Real.exp (-x) / 2 ≤ 𝔼 i : Fin N, (f i.val - m) * g i.val
    linarith

end PatchMeanU1


open Real MvPolynomial Set
open scoped NNReal BigOperators

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k hk
  dsimp only
  intro r U g hpatch N f x a hscore
  obtain ⟨w, P, φ, L, hw, hwi, hP, hφ, hsup, hLip, hL, hg⟩ := hpatch
  have hgb : ∀ t, 0 ≤ g t ∧ g t ≤ 1 := by
    intro t
    rw [hg t]
    exact PatchMeanU1.periodization_bound P φ hφ hsup t
  exact PatchMeanU1.mean_dichotomy N f g x a hgb hscore

