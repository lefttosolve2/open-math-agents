import OMAStatements.S_arxiv_2503_13191
import Mathlib

namespace OMA.S_arxiv_2503_13191

private lemma inner_sum_zero {E : Type} [Fintype E] [DecidableEq E] {d : ℕ}
    (β : Fin d → ℝ) (s : (E → Bool) → Fin d → ℝ) (f : (E → Bool) → ℝ) (m : E) :
    ∑ x : E → Bool,
      Real.exp (∑ i, β i * s x i) *
        (sigmoid (∑ i, β i * (s (Function.update x m true) i - s (Function.update x m false) i)) *
            (f (Function.update x m true) - f (Function.update x m false)) +
          f (Function.update x m false) - f x) = 0 := by
  let g : (E → Bool) → ℝ := fun x =>
    Real.exp (∑ i, β i * s x i) *
      (sigmoid (∑ i, β i * (s (Function.update x m true) i - s (Function.update x m false) i)) *
          (f (Function.update x m true) - f (Function.update x m false)) +
        f (Function.update x m false) - f x)
  change ∑ x : E → Bool, g x = 0
  let flip : (E → Bool) ≃ (E → Bool) :=
    { toFun := fun x => Function.update x m (!x m)
      invFun := fun x => Function.update x m (!x m)
      left_inv := fun x => by
        funext e
        by_cases he : e = m
        · subst he; simp
        · simp [he]
      right_inv := fun x => by
        funext e
        by_cases he : e = m
        · subst he; simp
        · simp [he] }
  have hpair : ∀ x : E → Bool, g x + g (flip x) = 0 := by
    intro x
    set y1 : E → Bool := Function.update x m true
    set y0 : E → Bool := Function.update x m false
    have hfy1 : Function.update (flip x) m true = y1 := by
      funext e; by_cases he : e = m <;> simp [flip, y1, he]
    have hfy0 : Function.update (flip x) m false = y0 := by
      funext e; by_cases he : e = m <;> simp [flip, y0, he]
    set u1 : ℝ := ∑ i, β i * s y1 i
    set u0 : ℝ := ∑ i, β i * s y0 i
    have hdiff : ∑ i, β i * (s y1 i - s y0 i) = u1 - u0 := by
      simp only [u1, u0, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hsig : sigmoid (u1 - u0) = Real.exp u1 / (Real.exp u1 + Real.exp u0) := by
      unfold sigmoid
      have h1 : Real.exp (-(u1 - u0)) = Real.exp u0 / Real.exp u1 := by
        rw [neg_sub, Real.exp_sub]
      rw [h1]
      have hp1 : 0 < Real.exp u1 := Real.exp_pos u1
      have hp0 : 0 < Real.exp u0 := Real.exp_pos u0
      field_simp
    have hcases : (x = y1 ∧ flip x = y0) ∨ (x = y0 ∧ flip x = y1) := by
      cases hxm : x m with
      | true =>
        left
        refine ⟨?_, ?_⟩
        · funext e; by_cases he : e = m
          · subst he; simp [y1, hxm]
          · simp [y1, he]
        · funext e; by_cases he : e = m
          · subst he; simp [flip, y0, hxm]
          · simp [flip, y0, he]
      | false =>
        right
        refine ⟨?_, ?_⟩
        · funext e; by_cases he : e = m
          · subst he; simp [y0, hxm]
          · simp [y0, he]
        · funext e; by_cases he : e = m
          · subst he; simp [flip, y1, hxm]
          · simp [flip, y1, he]
    have hden : Real.exp u1 + Real.exp u0 ≠ 0 := by positivity
    have hxy1 : Function.update x m true = y1 := rfl
    have hxy0 : Function.update x m false = y0 := rfl
    rcases hcases with ⟨hx, hfx⟩ | ⟨hx, hfx⟩
    · dsimp only [g]
      rw [hxy1, hxy0, hfy1, hfy0, hfx, hx]
      change Real.exp u1 * (sigmoid (∑ i, β i * (s y1 i - s y0 i)) * (f y1 - f y0) + f y0 - f y1) +
        Real.exp u0 * (sigmoid (∑ i, β i * (s y1 i - s y0 i)) * (f y1 - f y0) + f y0 - f y0) = 0
      rw [hdiff, hsig]
      field_simp [hden]
      ring
    · dsimp only [g]
      rw [hxy1, hxy0, hfy1, hfy0, hfx, hx]
      change Real.exp u0 * (sigmoid (∑ i, β i * (s y1 i - s y0 i)) * (f y1 - f y0) + f y0 - f y0) +
        Real.exp u1 * (sigmoid (∑ i, β i * (s y1 i - s y0 i)) * (f y1 - f y0) + f y0 - f y1) = 0
      rw [hdiff, hsig]
      field_simp [hden]
      ring
  have h2 : (∑ x : E → Bool, g x) + (∑ x : E → Bool, g x) = 0 := by
    calc (∑ x : E → Bool, g x) + (∑ x : E → Bool, g x)
        = (∑ x : E → Bool, g x) + (∑ x : E → Bool, g (flip x)) := by
          congr 1
          exact (Equiv.sum_comp flip g).symm
      _ = ∑ x : E → Bool, (g x + g (flip x)) := (Finset.sum_add_distrib).symm
      _ = ∑ _x : E → Bool, (0 : ℝ) := Finset.sum_congr rfl (fun x _ => hpair x)
      _ = 0 := by simp
  linarith

private lemma solution_aux : type_of% @OMA.S_arxiv_2503_13191.main := by
  intro E _ _ d β s f
  set Z : ℝ := ∑ y : E → Bool, Real.exp (∑ i, β i * s y i)
  have hrew : ∀ x : E → Bool,
      ergmDensity β s x * steinOp β s f x =
        Z⁻¹ * ∑ m : E, Real.exp (∑ i, β i * s x i) *
          (sigmoid (∑ i, β i * (s (Function.update x m true) i - s (Function.update x m false) i)) *
              (f (Function.update x m true) - f (Function.update x m false)) +
            f (Function.update x m false) - f x) := by
    intro x
    unfold ergmDensity steinOp
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    dsimp only [Z]
    ring
  simp_rw [hrew]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h0 : ∀ m : E,
      ∑ x : E → Bool, Real.exp (∑ i, β i * s x i) *
        (sigmoid (∑ i, β i * (s (Function.update x m true) i - s (Function.update x m false) i)) *
            (f (Function.update x m true) - f (Function.update x m false)) +
          f (Function.update x m false) - f x) = 0 :=
    inner_sum_zero β s f
  simp [h0]

end OMA.S_arxiv_2503_13191

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13191.main :=
  OMA.S_arxiv_2503_13191.solution_aux
