import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.ModularForms.LFunction

/-!
# Rational CM continuation via representatives and twists

For the eleven nonexceptional CM j-values it suffices to construct one modular
representative per value, together with propagation of modularity under the
quadratic twists relating curves with that j. The exceptional values have
sextic and quartic twists, respectively. Once the exact Fourier coefficients
are available, the cusp-form Mellin theorem supplies the analytic continuation.
-/

-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H1_R1_H1_R1

/-- One modular representative for each nonexceptional rational CM j-value. -/
def H1 : Prop :=
  ∀ j ∈ ({-3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
      -884736000, -147197952000, -262537412640768000} : Set ℚ),
    ∃ (W : WeierstrassCurve.Affine ℚ) (_ : W.IsElliptic), W.j = j ∧
      ∃ N : ℕ, 0 < N ∧
        ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
          ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

/-- Within a nonexceptional rational CM j-class, a matching cusp form propagates
across quadratic twists. This includes matching the local factors at twist primes. -/
def H2 : Prop :=
  ∀ (W E : WeierstrassCurve.Affine ℚ) [W.IsElliptic] [E.IsElliptic],
    E.j = W.j →
    E.j ∈ ({-3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
      -884736000, -147197952000, -262537412640768000} : Set ℚ) →
    (∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)) →
    ∃ M : ℕ, 0 < M ∧
      ∃ g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 g).coeff n = (E.LFunction n : ℂ)

/-- The sextic twist family at j=0. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.j = 0 →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- The quartic twist family at j=1728. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.j = 1728 →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

-- Adapts the cusp-form Dirichlet comparison from the rational BSD R3.H4.R3 reduction.
lemma continuation_of_modular_model (E : WeierstrassCurve.Affine ℚ)
    (hmod : ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = E.LSeries x := by
  obtain ⟨N, hN, f, hcoeff⟩ := hmod
  haveI : NeZero N := ⟨hN.ne'⟩
  let L : ℂ → ℂ := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  have hdiff : Differentiable ℂ L := CuspForm.differentiable_L _ f
  refine ⟨L, fun z ↦ (hdiff.analyticAt z).meromorphicAt, 2, ?_⟩
  intro x hx
  have hs : 2 < (x : ℂ).re := by simpa using hx
  have hsum := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := (x : ℂ))
    (by push_cast; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0 N] at hsum
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at hsum
  have hnz : (x : ℂ) ≠ 0 := by
    intro hzero
    rw [hzero] at hs
    norm_num at hs
  have he : LSeries.term (fun n : ℕ ↦ (E.LFunction n : ℂ)) (x : ℂ) =
      fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ (x : ℂ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hnz]
    · rw [LSeries.term_of_ne_zero hn.ne', hcoeff n hn]
  rw [← he] at hsum
  exact hsum.tsum_eq.symm

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 E hElliptic hj
  apply continuation_of_modular_model E
  by_cases h0 : E.j = 0
  · exact h3 E h0
  by_cases h1728 : E.j = 1728
  · exact h4 E h1728
  have hrest : E.j ∈ ({-3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
      -884736000, -147197952000, -262537412640768000} : Set ℚ) := by
    simpa only [Set.mem_insert_iff, h0, h1728, false_or] using hj
  obtain ⟨W, hW, hjW, hform⟩ := h1 E.j hrest
  exact @h2 W E hW hElliptic hjW.symm hrest hform

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H1_R1_H1_R1
