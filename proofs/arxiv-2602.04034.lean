import OMAStatements.S_arxiv_2602_04034
import Mathlib

/-!
Apply the formula for the regular module to the indicator function of each tuple y. Every
function f into a module B is the finite sum over y of the indicator of y times f y, so the
same coefficients and substitutions work for f.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_04034.main := by
  classical
  intro A R B _ _ _ _ ops k h n
  obtain ⟨t, c, g, hg, hf⟩ := h n
  unfold OMA.S_arxiv_2602_04034.Uniform
  refine ⟨t, c, g, hg, fun f x => ?_⟩
  have key : ∀ y : Fin n → A,
      ∑ i, c i * (if g i x = y then (1 : R) else 0) = if x = y then 1 else 0 := by
    intro y
    have h1 := hf (fun z => if z = y then (1 : R) else 0) x
    simpa only [smul_eq_mul] using h1
  have expand : ∀ z : Fin n → A, f z = ∑ y, (if z = y then (1 : R) else 0) • f y := by
    intro z
    simp
  calc ∑ i, c i • f (g i x)
      = ∑ i, c i • ∑ y, (if g i x = y then (1 : R) else 0) • f y := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← expand]
    _ = ∑ i, ∑ y, (c i * (if g i x = y then (1 : R) else 0)) • f y := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_smul]
    _ = ∑ y, ∑ i, (c i * (if g i x = y then (1 : R) else 0)) • f y := Finset.sum_comm
    _ = ∑ y, (if x = y then (1 : R) else 0) • f y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_smul, key]
    _ = f x := (expand x).symm
