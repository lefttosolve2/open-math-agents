import OMAReductions.R_Erdos241_erdos_241_R1_H2_R1
import Mathlib

/-! Triple-sum residues for the wide-set upper bound in Erdős 241.
A sum at most 3N is determined by its residue modulo q and its quotient.
For example, if q ≤ N and at most q/24 residues occur then the sharp
inequality |A|³ ≤ N holds with no error term. -/
namespace OMA.R_Erdos241_erdos_241_R1_H2_R1_H2_R2
open Finset Filter Asymptotics
open scoped Pointwise

/-- The finite packing bound counts all triples with repetition. -/
def H1 : Prop :=
  ∀ (N q : ℕ) (A : Finset ℕ), 0 < q → A ⊆ Icc 1 N →
    (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) →
    A.card * (A.card+1) * (A.card+2) ≤
      6 * ((A+A+A).image (fun s => s % q)).card * (3*N/q+1)

/-- The remaining wide sets exceed the finite packing threshold at every modulus. -/
def H2 : Prop :=
  ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ (∀ N, 0 ≤ ε N) ∧
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N →
      (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
        (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) →
      (¬ ∃ L : ℕ, A ⊆ Icc L (L + N / 32)) →
      (∀ q : ℕ, 0 < q → N < 6 * ((A+A+A).image (fun s => s % q)).card * (3*N/q+1)) →
      (A.card : ℝ) ≤ (1 + ε N) * (N : ℝ) ^ ((1 : ℝ)/3)

/-- A convenient sufficient condition for the finite case. -/
theorem sparse_modulus {N q r : ℕ} (hN : q ≤ N) (hr : 24*r ≤ q) :
    6*r*(3*N/q+1) ≤ N := by
  have hdiv := Nat.div_mul_le_self (3*N) q
  have h : (3*N/q+1)*q ≤ 4*N := by nlinarith
  have hbudget := Nat.mul_le_mul_right (3*N/q+1) hr
  nlinarith [Nat.mul_comm (3*N/q+1) q]

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_R1_H2_R1.H2 := by
  rintro count ⟨ε,ho,hpos,hrest⟩
  refine ⟨ε,ho,hpos,?_⟩
  filter_upwards [hrest] with N hN
  intro A hA hB hw
  by_cases h : ∀ q : ℕ, 0 < q → N < 6*((A+A+A).image (fun s => s%q)).card*(3*N/q+1)
  · exact hN A hA hB hw h
  push Not at h
  obtain ⟨q,hq,small⟩ := h
  have bound := (count N q A hq hA hB).trans small
  have cube : A.card ^ 3 ≤ N := by nlinarith
  have hc : (A.card : ℝ)^3 ≤ (N : ℝ) := by exact_mod_cast cube
  have hr : (A.card : ℝ) ≤ (N : ℝ)^((1:ℝ)/3) := by
    rw [one_div]
    exact (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by norm_num : (0:ℝ)<3)).2 (by simpa only [Real.rpow_ofNat] using hc)
  have hp : 0 ≤ (N : ℝ)^((1:ℝ)/3) := Real.rpow_nonneg (by positivity) _
  exact hr.trans (by nlinarith [mul_nonneg (hpos N) hp])

end OMA.R_Erdos241_erdos_241_R1_H2_R1_H2_R2
