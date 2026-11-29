import InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport.Channel
import InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport.Gibbs

open scoped BigOperators
open InfoTheory.Problems.HypercontractivityRibbonDiscrete
open InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport
  (full_test_implies_ribbon ribbon_implies_full_test)

namespace InfoTheory.HypercontractivityRibbonDiscreteSupport

theorem dualExponent_gt_one {p : ℝ} (hp : 1 < p) : 1 < p / (p - 1) := by
  apply (lt_div_iff₀ (sub_pos.mpr hp)).2
  linarith

theorem dualExponent_antitone {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    q / (q - 1) ≤ p / (p - 1) := by
  have hq : 1 < q := lt_of_lt_of_le hp hpq
  apply (div_le_div_iff₀ (sub_pos.mpr hq) (sub_pos.mpr hp)).2
  linarith

theorem dualExponent_le_two {p : ℝ} (hp : 2 ≤ p) : p / (p - 1) ≤ 2 := by
  apply (div_le_iff₀ (by linarith : 0 < p - 1)).2
  linarith

private theorem dualExponent_involutive {p : ℝ} (hp : 1 < p) :
    (p / (p - 1)) / (p / (p - 1) - 1) = p := by
  have hd : 1 < p / (p - 1) := dualExponent_gt_one hp
  have hp₁ : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hd₁ : p / (p - 1) - 1 ≠ 0 := (sub_pos.mpr hd).ne'
  field_simp
  ring

variable {m : ℕ} [Nonempty (Fin m)]
variable (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)

private theorem bilinear_swap (f g : Fin m → ℝ) :
    (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * g xy.1 * f xy.2) =
      ∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  change (ProbDist.uniform : ProbDist (Fin m)).pmf y *
      (qarySC m hm α h0 h1).trans y x * g y * f x =
    ProbDist.uniform.pmf x * (qarySC m hm α h0 h1).trans x y * f x * g y
  simp only [ProbDist.uniform, qsc_symm hm h0 h1 y x]
  ring

/-- Duality for a symmetric channel's bilinear test with the same
restriction on each factor. -/
theorem restricted_test_dual_iff {p q : ℝ} (hp : 1 < p) (_hq : 1 < q)
    (F : (Fin m → ℝ) → Prop) :
    (∀ f g : Fin m → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) → F f → F g →
      (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2) ≤
        uniformNorm p f * uniformNorm (q / (q - 1)) g) ↔
    (∀ f g : Fin m → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) → F f → F g →
      (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2) ≤
        uniformNorm (q / (q - 1)) f *
          uniformNorm ((p / (p - 1)) / (p / (p - 1) - 1)) g) := by
  rw [dualExponent_involutive hp]
  constructor <;> intro H f g hf hg hFf hFg
  · rw [← bilinear_swap hm h0 h1 f g, mul_comm]
    exact H g f hg hf hFg hFf
  · rw [← bilinear_swap hm h0 h1 f g, mul_comm]
    exact H g f hg hf hFg hFf

theorem twoValuedTest_dual_iff {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    passesTwoValuedHCTest (qscJoint hm h0 h1) p q ↔
      passesTwoValuedHCTest (qscJoint hm h0 h1) (q / (q - 1)) (p / (p - 1)) := by
  simpa only [passesTwoValuedHCTest, qscJoint_fst, qscJoint_snd, uniformNorm] using
    restricted_test_dual_iff hm h0 h1 hp (lt_of_lt_of_le hp hpq) IsTwoValued

theorem ribbon_dual_iff {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    inFullHypercontractivityRibbon (qscJoint hm h0 h1) p q ↔
      inFullHypercontractivityRibbon (qscJoint hm h0 h1) (q / (q - 1)) (p / (p - 1)) := by
  let P := qscJoint hm h0 h1
  have hq : 1 < q := lt_of_lt_of_le hp hpq
  have hd := restricted_test_dual_iff hm h0 h1 hp hq (fun _ => True)
  constructor
  · intro h
    apply full_test_implies_ribbon P _ _ (dualExponent_gt_one hq) (dualExponent_antitone hp hpq)
    dsimp only
    intro f g hf hg
    have hfull := ribbon_implies_full_test P p q h
    have hfun := hd.mp (fun f g hf hg _ _ => by
      simpa only [P, uniformNorm, qscJoint_fst, qscJoint_snd] using hfull f g hf hg)
    simpa only [P, uniformNorm, qscJoint_fst, qscJoint_snd] using hfun f g hf hg trivial trivial
  · intro h
    apply full_test_implies_ribbon P _ _ hp hpq
    dsimp only
    intro f g hf hg
    have hfull := ribbon_implies_full_test P _ _ h
    have hfun := hd.mpr (fun f g hf hg _ _ => by
      simpa only [P, uniformNorm, qscJoint_fst, qscJoint_snd] using hfull f g hf hg)
    simpa only [P, uniformNorm, qscJoint_fst, qscJoint_snd] using hfun f g hf hg trivial trivial

end InfoTheory.HypercontractivityRibbonDiscreteSupport
