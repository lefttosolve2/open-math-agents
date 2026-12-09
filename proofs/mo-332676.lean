import OMAStatements.S_mo_332676
import Mathlib

open OMA.S_mo_332676

theorem OMA.solution : type_of% @OMA.S_mo_332676.main := by
  have hB : ∀ x y : V, q (x+y) - q x -
      q y = x 0 * y 1 + x 1 * y 0 - 2 * x 2 * y 2 := by
    intro x y; simp only [q, Pi.add_apply]; ring
  have hhyp : ∀ h v : V, hyper h v =
      h 0 * v 0 + h 1 * v 1 + h 2 * v 2 + h 3 * v 3 + h 4 * v 4 := by
    intro h v; simp [hyper, Fin.sum_univ_five]
  have hrad : ∀ x : V, x 0 = 0 → x 1 = 0 → x 2 = 0 →
      q x = 0 ∧ ∀ y, q (x+y) - q x -
        q y = 0 := by
    intro x h0 h1 h2
    refine ⟨by simp [q, h0, h1, h2], fun y => by rw [hB, h0, h1, h2]; ring⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨hx, -, -, hy⟩
      have e0 := hy ![0, 1, 0, 0, 0] trivial
      have e1 := hy ![1, 0, 0, 0, 0] trivial
      have e2 := hy ![0, 0, 1, 0, 0] trivial
      rw [hB] at e0 e1 e2
      simp at e0 e1 e2
      exact ⟨hx, e0, e1, e2⟩
    · rintro ⟨hx, h0, h1, h2⟩
      exact ⟨hx, trivial, (hrad x h0 h1 h2).1, fun y _ => (hrad x h0 h1 h2).2 y⟩
  · intro h _
    by_cases h34 : h 3 = 0 ∧ h 4 = 0
    · refine ⟨![0, 0, 0, 1, 0], ?_, ?_, (hrad _ rfl rfl rfl).1, fun y _ => (hrad _ rfl rfl rfl).2 y⟩
      · intro e; have := congrFun e 3; simp at this
      · show hyper h _ = 0
        rw [hhyp]; simp [h34.1]
    · refine ⟨![0, 0, 0, h 4, -h 3], ?_, ?_, (hrad _ rfl rfl rfl).1, fun y _ => (hrad _ rfl rfl rfl).2 y⟩
      · intro e
        apply h34
        have e3 := congrFun e 3
        have e4 := congrFun e 4
        simp at e3 e4
        exact ⟨e4, e3⟩
      · show hyper h _ = 0
        rw [hhyp]; simp; ring
  · intro h h4
    refine ⟨![0, 0, 0, h 4, -h 3], ?_, ?_⟩
    · intro e; have := congrFun e 3; simp at this; exact h4 this
    · intro x
      constructor
      · rintro ⟨hx, hxW, -, hy⟩
        have hxW' : hyper h x = 0 := hxW
        rw [hhyp] at hxW'
        have mem : ∀ y : V, hyper h y = 0 →
            y ∈ {v | hyper h v = 0} := fun y hy => hy
        have e0 := hy ![0, 1, 0, 0, -(h 1 / h 4)] (mem _ (by rw [hhyp]; simp; field_simp; ring))
        have e1 := hy ![1, 0, 0, 0, -(h 0 / h 4)] (mem _ (by rw [hhyp]; simp; field_simp; ring))
        have e2 := hy ![0, 0, 1, 0, -(h 2 / h 4)] (mem _ (by rw [hhyp]; simp; field_simp; ring))
        rw [hB] at e0 e1 e2
        simp at e0 e1 e2
        rw [e0, e1, e2] at hxW'
        have hx4 : x 4 = -(h 3 * x 3) / h 4 := by
          field_simp; linear_combination hxW'
        refine ⟨x 3 / h 4, ?_, ?_⟩
        · intro hc
          apply hx
          have h3 : x 3 = 0 := by
            rcases div_eq_zero_iff.mp hc with h' | h'
            · exact h'
            · exact absurd h' h4
          funext i
          fin_cases i <;> simp [e0, e1, e2, h3, hx4]
        · funext i
          fin_cases i <;> simp [e0, e1, e2, hx4] <;> field_simp <;> ring
      · rintro ⟨c, hc, rfl⟩
        refine ⟨?_, ?_, (hrad _ (by simp) (by simp) (by simp)).1,
          fun y _ => (hrad _ (by simp) (by simp) (by simp)).2 y⟩
        · intro e; have := congrFun e 3; simp at this; tauto
        · show hyper h _ = 0
          rw [hhyp]; simp; ring
