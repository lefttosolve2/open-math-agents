import OMAStatements.S_mo_397881
open OMA.S_mo_397881
namespace OMAAux_S_mo_397881

theorem main_aux : ∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (S : Set V),
  (∀ (r : ℝ), 0 ≤ r → ∀ x ∈ S, r • x ∈ S) →
  (Convex ℝ S ↔ ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S)  := by
  intro V _ _ S hS
  constructor
  · intro h x hx y hy
    have h1 := h hx hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have h2 := hS 2 (by norm_num) _ h1
    have e : (2:ℝ) • ((1/2:ℝ) • x + (1/2:ℝ) • y) = x + y := by
      rw [smul_add, smul_smul, smul_smul]
      norm_num
    rwa [e] at h2
  · intro h x hx y hy a b ha hb _
    exact h _ (hS a ha x hx) _ (hS b hb y hy)
end OMAAux_S_mo_397881

theorem OMA.solution : type_of% @OMA.S_mo_397881.main := by exact @OMAAux_S_mo_397881.main_aux
