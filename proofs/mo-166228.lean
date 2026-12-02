import OMAStatements.S_mo_166228
import Mathlib

namespace OMA.X_mo_166228

open OMA.S_mo_166228 Set

private def rectangle (a : ℝ) : Set (ℝ × ℝ) := {(a,0),(a+1,0),(a+1,1),(a,1)}

private theorem rectangle_corners (a : ℝ) (p : ℝ × ℝ) (hp : p ∈ rectangle a) :
    IsCorner (rectangle a) p := by
  refine ⟨hp,?_⟩
  intro h
  let f : (ℝ×ℝ) →ₗ[ℝ] ℝ := (1-2*(p.1-a)) • LinearMap.fst ℝ ℝ ℝ +
    (1-2*p.2) • LinearMap.snd ℝ ℝ ℝ
  have hsub : rectangle a \ {p} ⊆ f ⁻¹' Ici (f p + 1) := by
    intro q hq
    obtain ⟨hq,hne⟩ := hq
    change q ≠ p at hne
    change f p+1 ≤ f q
    simp only [rectangle, mem_insert_iff,mem_singleton_iff] at hp hq
    rcases hp with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl
    all_goals first
      | exact (hne rfl).elim
      | dsimp [f]; ring_nf; linarith
  have hc := (convex_Ici (f p+1)).linear_preimage f
  have hbad := convexHull_min hsub hc h
  change f p+1 ≤ f p at hbad
  linarith

private theorem middle_not_corner (x y : ℝ) (hx₀ : 0 < x) (hx₃ : x < 3)
    (hy : y = 0 ∨ y = 1) : ¬ IsCorner (G₁ ∪ G₂) (x,y) := by
  intro h
  apply h.2
  let U := (G₁ ∪ G₂) \ {(x,y)}
  have hleft : (0,y) ∈ U := by
    refine ⟨Or.inl ?_,?_⟩
    · rcases hy with rfl|rfl <;> simp [G₁]
    · intro he
      have he' := congrArg Prod.fst (mem_singleton_iff.1 he)
      exact hx₀.ne' he'.symm
  have hright : (3,y) ∈ U := by
    refine ⟨Or.inr ?_,?_⟩
    · rcases hy with rfl|rfl <;> simp [G₂]
    · intro he
      have he' := congrArg Prod.fst (mem_singleton_iff.1 he)
      exact hx₃.ne he'.symm
  have hh := (convex_convexHull ℝ U) (subset_convexHull ℝ U hleft)
    (subset_convexHull ℝ U hright) (show 0 ≤ 1-x/3 by linarith) (show 0 ≤ x/3 by positivity)
    (show 1-x/3+x/3=1 by ring)
  have he : (1-x/3) • ((0 : ℝ),y) + (x/3) • ((3 : ℝ),y) = (x,y) := by
    ext <;> simp [smul_eq_mul] <;> ring
  rw [he] at hh
  exact hh

theorem result : type_of% @OMA.S_mo_166228.main := by
  refine ⟨?_,?_,?_⟩
  · have h : G₁ = rectangle 0 := by norm_num [G₁,rectangle]
    rw [h]
    exact rectangle_corners 0
  · have h : G₂ = rectangle 2 := by norm_num [G₂,rectangle]
    rw [h]
    exact rectangle_corners 2
  · intro p hp
    simp only [mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl
    all_goals apply middle_not_corner <;> norm_num

end OMA.X_mo_166228

theorem OMA.solution : type_of% @OMA.S_mo_166228.main := OMA.X_mo_166228.result
