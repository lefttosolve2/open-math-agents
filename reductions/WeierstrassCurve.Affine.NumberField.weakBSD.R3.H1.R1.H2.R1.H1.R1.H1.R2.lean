import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H1.R1.H1.R2 of step
-- WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Partitions the thirteen rational CM `j`-invariants of elliptic curves over `ℚ` into three
classical endomorphism-ring families:
- `H1`: the two extra-automorphism CM invariants `j ∈ {0, 1728}` (discriminants `-3` and `-4`).
- `H2`: the seven remaining maximal-order (class-number-one fundamental discriminant) CM invariants.
- `H3`: the four non-maximal-order CM invariants (`54000, 287496, -12288000, 16581375`).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H1_R1_H1_R2

/-- Meromorphic continuation for rational CM curves with extra automorphisms (`j ∈ {0, 1728}`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» ∈ ({0, 1728} : Set ℚ) →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

/-- Meromorphic continuation for the seven other maximal-order rational CM `j`-invariants. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» ∈ ({-3375, 8000, -32768, -884736, -884736000, -147197952000,
      -262537412640768000} : Set ℚ) →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

/-- Meromorphic continuation for the four non-maximal-order rational CM `j`-invariants. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» ∈ ({54000, 287496, -12288000, 16581375} : Set ℚ) →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 E _ hj
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
  rcases hj with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 E (by simp [h])
  · exact h1 E (by simp [h])
  · exact h2 E (by simp [h])
  · exact h2 E (by simp [h])
  · exact h2 E (by simp [h])
  · exact h3 E (by simp [h])
  · exact h3 E (by simp [h])
  · exact h2 E (by simp [h])
  · exact h3 E (by simp [h])
  · exact h3 E (by simp [h])
  · exact h2 E (by simp [h])
  · exact h2 E (by simp [h])
  · exact h2 E (by simp [h])

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H1_R1_H1_R2
