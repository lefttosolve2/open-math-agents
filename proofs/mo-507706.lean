import OMAStatements.S_mo_507706
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_507706.main := by
  intro V _ G K _ _
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have h1 : (1 : K) ≠ 0 := one_ne_zero
  have h2 : (2 : K) ≠ 0 := by
    intro h
    apply h1
    linear_combination h3 - h
  have h21 : (2 : K) ≠ 1 := by
    intro h
    apply h1
    linear_combination h - (1 : K) * 0
  classical
  constructor
  · rintro ⟨x, hedge, hx⟩
    have hval : ∀ v, x v = 0 ∨ x v = 1 ∨ x v = 2 := by
      intro v
      have hprod : x v * (x v - 1) * (x v - 2) = 0 := by
        linear_combination hx v - x v ^ 2 * h3 + x v * h3
      rcases mul_eq_zero.mp hprod with h | h
      · rcases mul_eq_zero.mp h with h | h
        · left; exact h
        · right; left; exact sub_eq_zero.mp h
      · right; right; exact sub_eq_zero.mp h
    refine ⟨SimpleGraph.Coloring.mk
      (fun v => if x v = 0 then (0 : Fin 3) else if x v = 1 then 1 else 2) ?_⟩
    intro u v huv hcol
    have hxuv : x u = x v := by
      rcases hval u with hu | hu | hu <;> rcases hval v with hv | hv | hv <;>
        simp [hu, hv, h1, h2, h21] at hcol ⊢
    have he := hedge u v huv
    rw [hxuv] at he
    apply h2
    linear_combination he
  · rintro ⟨c⟩
    have key : ∀ a b : Fin 3, a ≠ b →
        (((a : ℕ) : K) - ((b : ℕ) : K) - 1) * (((a : ℕ) : K) - ((b : ℕ) : K) - 2) = 0 := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · show (((0 : ℕ) : K) - ((1 : ℕ) : K) - 1) * (((0 : ℕ) : K) - ((1 : ℕ) : K) - 2) = 0
        push_cast
        linear_combination (2 : K) * h3
      · show (((0 : ℕ) : K) - ((2 : ℕ) : K) - 1) * (((0 : ℕ) : K) - ((2 : ℕ) : K) - 2) = 0
        push_cast
        linear_combination (4 : K) * h3
      · show (((1 : ℕ) : K) - ((0 : ℕ) : K) - 1) * (((1 : ℕ) : K) - ((0 : ℕ) : K) - 2) = 0
        push_cast
        ring
      · exact absurd rfl hab
      · show (((1 : ℕ) : K) - ((2 : ℕ) : K) - 1) * (((1 : ℕ) : K) - ((2 : ℕ) : K) - 2) = 0
        push_cast
        linear_combination (2 : K) * h3
      · show (((2 : ℕ) : K) - ((0 : ℕ) : K) - 1) * (((2 : ℕ) : K) - ((0 : ℕ) : K) - 2) = 0
        push_cast
        ring
      · show (((2 : ℕ) : K) - ((1 : ℕ) : K) - 1) * (((2 : ℕ) : K) - ((1 : ℕ) : K) - 2) = 0
        push_cast
        ring
      · exact absurd rfl hab
    have key2 : ∀ a : Fin 3, ((a : ℕ) : K) ^ 3 - ((a : ℕ) : K) = 0 := by
      intro a
      fin_cases a
      · show ((0 : ℕ) : K) ^ 3 - ((0 : ℕ) : K) = 0
        push_cast
        ring
      · show ((1 : ℕ) : K) ^ 3 - ((1 : ℕ) : K) = 0
        push_cast
        ring
      · show ((2 : ℕ) : K) ^ 3 - ((2 : ℕ) : K) = 0
        push_cast
        linear_combination (2 : K) * h3
    refine ⟨fun v => (((c v : Fin 3) : ℕ) : K), ?_, ?_⟩
    · intro u v huv
      exact key (c u) (c v) (c.valid huv)
    · intro v
      exact key2 (c v)
