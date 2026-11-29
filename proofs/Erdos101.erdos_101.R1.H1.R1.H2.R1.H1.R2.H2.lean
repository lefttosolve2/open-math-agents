import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R2
import Mathlib
-- own proof: two lines through p that share a second point coincide, so the curve-zero sets on distinct lines are disjoint

open EuclideanGeometry MvPolynomial
open scoped Classical

namespace OMA.S33e

lemma line_eq {a b p x : ℝ²} (hab : a ≠ b) (hpx : p ≠ x)
    (hp : p ∈ affineSpan ℝ {a, b}) (hx : x ∈ affineSpan ℝ {a, b}) :
    affineSpan ℝ {a, b} = affineSpan ℝ {p, x} := by
  have hc : Collinear ℝ ({p, x, a, b} : Set ℝ²) := collinear_insert_insert_of_mem_affineSpan_pair hp hx
  have h1 := hc.affineSpan_eq_of_ne (p₁ := p) (p₂ := x) (by simp) (by simp) hpx
  have h2 := hc.affineSpan_eq_of_ne (p₁ := a) (p₂ := b) (by simp) (by simp) hab
  rw [h1, h2]

end OMA.S33e

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R2.H2 := by
  intro δ hδ S F p hp A' hA hL
  have hdisj : ∀ L₁ ∈ A', ∀ L₂ ∈ A', L₁ ≠ L₂ →
      Disjoint (S.filter (fun x => x ∈ L₁ ∧ eval (fun i => x i) F = 0))
        (S.filter (fun x => x ∈ L₂ ∧ eval (fun i => x i) F = 0)) := by
    intro L₁ h₁ L₂ h₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    have hpx : p ≠ x := fun h => hp (h ▸ hx₁.2.2)
    obtain ⟨hp₁, hl₁, _⟩ := hL L₁ h₁
    obtain ⟨hp₂, hl₂, _⟩ := hL L₂ h₂
    obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hl₁
    obtain ⟨⟨c, _, d, _, hcd, rfl⟩, _⟩ := hl₂
    apply hne
    rw [OMA.S33e.line_eq hab hpx hp₁ hx₁.2.1, OMA.S33e.line_eq hcd hpx hp₂ hx₂.2.1]
  have hsub : A'.biUnion (fun L => S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0))
      ⊆ S.filter (fun x => eval (fun i => x i) F = 0) := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨L, _, hxL⟩ := hx
    rw [Finset.mem_filter] at hxL ⊢
    exact ⟨hxL.1, hxL.2.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion (fun L₁ h₁ L₂ h₂ hne => hdisj L₁ h₁ L₂ h₂ hne)] at hcard
  have h2 : 2 * A'.card ≤ ∑ L ∈ A', (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun L hLm => (hL L hLm).2.2
  have h3 : (2 * A'.card : ℝ) ≤ ((S.filter (fun x => eval (fun i => x i) F = 0)).card : ℝ) := by
    exact_mod_cast h2.trans hcard
  linarith
