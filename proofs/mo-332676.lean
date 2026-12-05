import OMAStatements.S_mo_332676
import Mathlib

/-!
The polar form of q is B x y = x 0 * y 1 + y 0 * x 1 - 2 * x 2 * y 2. Testing B against suitable
vectors (in the hyperplane when needed) forces the first three coordinates of a singular vector
to vanish; conversely such vectors are isotropic and B-orthogonal to everything. On the
hyperplane with h 4 ≠ 0 the remaining condition h 3 * x 3 + h 4 * x 4 = 0 cuts out the line
spanned by ![0,0,0,h 4,-h 3].
-/

theorem OMA.solution : type_of% @OMA.S_mo_332676.main := by
  have hB : ∀ x y : Fin 5 → ℂ, OMA.S_mo_332676.q (x + y) - OMA.S_mo_332676.q x
      - OMA.S_mo_332676.q y = x 0 * y 1 + y 0 * x 1 - 2 * x 2 * y 2 := by
    intro x y
    simp only [OMA.S_mo_332676.q, Pi.add_apply]
    ring
  have hH : ∀ h x : Fin 5 → ℂ, OMA.S_mo_332676.hyper h x
      = h 0 * x 0 + h 1 * x 1 + h 2 * x 2 + h 3 * x 3 + h 4 * x 4 := by
    intro h x
    simp only [OMA.S_mo_332676.hyper, Fin.sum_univ_five]
  have hz : ∀ x : Fin 5 → ℂ, x 0 = 0 → x 1 = 0 → x 2 = 0 → OMA.S_mo_332676.q x = 0 ∧
      ∀ y, OMA.S_mo_332676.q (x + y) - OMA.S_mo_332676.q x - OMA.S_mo_332676.q y = 0 := by
    intro x h0 h1 h2
    refine ⟨?_, fun y => ?_⟩
    · show x 0 * x 1 - x 2 ^ 2 = 0
      linear_combination x 1 * h0 - x 2 * h2
    · rw [hB]
      linear_combination y 1 * h0 + y 0 * h1 - 2 * y 2 * h2
  refine ⟨?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨hx0, _, _, hy⟩
      have e1 := hy ![0, 1, 0, 0, 0] trivial
      have e0 := hy ![1, 0, 0, 0, 0] trivial
      have e2 := hy ![0, 0, 1, 0, 0] trivial
      rw [hB] at e0 e1 e2
      change x 0 * 1 + 0 * x 1 - 2 * x 2 * 0 = 0 at e1
      change x 0 * 0 + 1 * x 1 - 2 * x 2 * 0 = 0 at e0
      change x 0 * 0 + 0 * x 1 - 2 * x 2 * 1 = 0 at e2
      exact ⟨hx0, by linear_combination e1, by linear_combination e0,
        by linear_combination (-1 / 2 : ℂ) * e2⟩
    · rintro ⟨hx0, h0, h1, h2⟩
      exact ⟨hx0, trivial, (hz x h0 h1 h2).1, fun y _ => (hz x h0 h1 h2).2 y⟩
  · intro h _
    by_cases hc : h 3 = 0 ∧ h 4 = 0
    · refine ⟨![0, 0, 0, 1, 0], ?_, ?_, (hz _ rfl rfl rfl).1, fun y _ => (hz _ rfl rfl rfl).2 y⟩
      · intro e
        have e3 : (1 : ℂ) = 0 := congrFun e 3
        exact one_ne_zero e3
      · show OMA.S_mo_332676.hyper h _ = 0
        rw [hH]
        show h 0 * 0 + h 1 * 0 + h 2 * 0 + h 3 * 1 + h 4 * 0 = 0
        linear_combination hc.1
    · refine ⟨![0, 0, 0, h 4, -h 3], ?_, ?_, (hz _ rfl rfl rfl).1,
        fun y _ => (hz _ rfl rfl rfl).2 y⟩
      · intro e
        have e3 : h 4 = 0 := congrFun e 3
        have e4 : -h 3 = 0 := congrFun e 4
        exact hc ⟨by linear_combination -e4, e3⟩
      · show OMA.S_mo_332676.hyper h _ = 0
        rw [hH]
        show h 0 * 0 + h 1 * 0 + h 2 * 0 + h 3 * h 4 + h 4 * -h 3 = 0
        ring
  · intro h h4
    refine ⟨![0, 0, 0, h 4, -h 3], fun e => h4 (congrFun e 3), fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨hx0, hxW, _, hy⟩
      have key : ∀ y0 y1 y2 : ℂ, x 0 * y1 + y0 * x 1 - 2 * x 2 * y2 = 0 := by
        intro y0 y1 y2
        have e := hy ![y0, y1, y2, 0, -(h 0 * y0 + h 1 * y1 + h 2 * y2) / h 4] (by
          show OMA.S_mo_332676.hyper h _ = 0
          rw [hH]
          show h 0 * y0 + h 1 * y1 + h 2 * y2 + h 3 * 0
            + h 4 * (-(h 0 * y0 + h 1 * y1 + h 2 * y2) / h 4) = 0
          linear_combination (-(h 0 * y0 + h 1 * y1 + h 2 * y2)) * mul_inv_cancel₀ h4)
        rw [hB] at e
        exact e
      have e0 : x 0 = 0 := by linear_combination key 0 1 0
      have e1 : x 1 = 0 := by linear_combination key 1 0 0
      have e2 : x 2 = 0 := by linear_combination (-1 / 2 : ℂ) * key 0 0 1
      have hW : h 0 * x 0 + h 1 * x 1 + h 2 * x 2 + h 3 * x 3 + h 4 * x 4 = 0 := by
        rw [← hH]
        exact hxW
      have hW' : h 3 * x 3 + h 4 * x 4 = 0 := by
        linear_combination hW - h 0 * e0 - h 1 * e1 - h 2 * e2
      have hx : x = (x 3 / h 4) • ![0, 0, 0, h 4, -h 3] := by
        funext i
        fin_cases i
        · show x 0 = x 3 / h 4 * 0
          linear_combination e0
        · show x 1 = x 3 / h 4 * 0
          linear_combination e1
        · show x 2 = x 3 / h 4 * 0
          linear_combination e2
        · show x 3 = x 3 / h 4 * h 4
          linear_combination (-x 3) * mul_inv_cancel₀ h4
        · show x 4 = x 3 / h 4 * -h 3
          linear_combination (h 4)⁻¹ * hW' + (-x 4) * mul_inv_cancel₀ h4
      refine ⟨x 3 / h 4, fun hc0 => hx0 ?_, hx⟩
      rw [hx, hc0, zero_smul]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨?_, ?_, (hz _ (mul_zero c) (mul_zero c) (mul_zero c)).1,
        fun y _ => (hz _ (mul_zero c) (mul_zero c) (mul_zero c)).2 y⟩
      · intro e
        have e3 : c * h 4 = 0 := congrFun e 3
        exact mul_ne_zero hc h4 e3
      · show OMA.S_mo_332676.hyper h _ = 0
        rw [hH]
        show h 0 * (c * 0) + h 1 * (c * 0) + h 2 * (c * 0) + h 3 * (c * h 4)
          + h 4 * (c * -h 3) = 0
        ring
