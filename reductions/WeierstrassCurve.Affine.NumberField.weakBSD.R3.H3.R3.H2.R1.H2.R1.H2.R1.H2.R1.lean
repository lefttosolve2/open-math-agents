import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-! Split arbitrarily deep square successive 3-power torsion ratios of the
Tate-Shafarevich group by number field degree: over degree-1 fields strengthen
to bounded 3-torsion exponent (so consecutive 3-power torsion layers stabilize
and their ratio is 0 or 1, both squares), and separate number fields of degree
at least 2. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-- Over degree-1 number fields, the 3-power torsion of the Tate-Shafarevich
group stabilizes at a finite exponent. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∃ M : ℕ, ∀ x : E.tateShafarevich,
      (3 ^ (M + 1) : ℕ) • x = 0 → (3 ^ M : ℕ) • x = 0

/-- Over number fields of degree at least 2, square successive 3-power torsion
ratios occur at arbitrarily large depths. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    ∀ N : ℕ, ∃ n ≥ N,
      IsSquare (Nat.card {x : E.tateShafarevich // (3 ^ (n + 1) : ℕ) • x = 0} /
                Nat.card {x : E.tateShafarevich // (3 ^ n : ℕ) • x = 0})

private lemma isSquare_ratio_of_le {A : Type*} [AddCommGroup A]
    {M n : ℕ} (hMn : M ≤ n)
    (hM : ∀ x : A, (3 ^ (M + 1) : ℕ) • x = 0 → (3 ^ M : ℕ) • x = 0) :
    IsSquare (Nat.card {x : A // (3 ^ (n + 1) : ℕ) • x = 0} /
              Nat.card {x : A // (3 ^ n : ℕ) • x = 0}) := by
  have hMk : M + (n - M) = n := Nat.add_sub_of_le hMn
  have hpow1 : 3 ^ (n + 1) = 3 ^ (M + 1) * 3 ^ (n - M) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : 3 ^ n = 3 ^ M * 3 ^ (n - M) := by
    rw [← pow_add, hMk]
  have hiff : ∀ x : A,
      (3 ^ (n + 1) : ℕ) • x = 0 ↔ (3 ^ n : ℕ) • x = 0 := by
    intro x
    constructor
    · intro hx
      have hstep : (3 ^ (M + 1) : ℕ) • ((3 ^ (n - M) : ℕ) • x) = 0 := by
        rw [← mul_smul, ← hpow1]
        exact hx
      have hred : (3 ^ M : ℕ) • ((3 ^ (n - M) : ℕ) • x) = 0 :=
        hM ((3 ^ (n - M) : ℕ) • x) hstep
      rw [← mul_smul, ← hpow2] at hred
      exact hred
    · intro hx
      rw [pow_succ', mul_smul, hx, smul_zero]
  let e : {x : A // (3 ^ (n + 1) : ℕ) • x = 0} ≃
          {x : A // (3 ^ n : ℕ) • x = 0} :=
    { toFun := fun x ↦ ⟨x.1, (hiff x.1).«mp» x.2⟩
      invFun := fun x ↦ ⟨x.1, (hiff x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : Nat.card {x : A // (3 ^ (n + 1) : ℕ) • x = 0} =
      Nat.card {x : A // (3 ^ n : ℕ) • x = 0} :=
    Nat.card_congr e
  rw [hcard]
  generalize Nat.card {x : A // (3 ^ n : ℕ) • x = 0} = c
  by_cases hc : c = 0
  · rw [hc]
    exact ⟨0, rfl⟩
  · rw [Nat.div_self (Nat.pos_of_ne_zero hc)]
    exact ⟨1, rfl⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ N
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd : Module.finrank ℚ K = 1
  · obtain ⟨M, hM⟩ := h1 K E hd
    exact ⟨max M N, le_max_right M N, isSquare_ratio_of_le (le_max_left M N) hM⟩
  · have hd2 : 2 ≤ Module.finrank ℚ K := by omega
    exact h2 K E hd2 N

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1
