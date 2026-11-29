import OMAStatements.S_mo_507706
import Mathlib

theorem OMA.roots507706 {K : Type} [Field K] (y : K) (h : y ^ 3 - y = 0) :
    y = 0 ∨ y = 1 ∨ y = -1 := by
  have e : y ^ 3 - y = y * ((y - 1) * (y + 1)) := by ring
  rw [e] at h
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))

theorem OMA.solution : type_of% @OMA.S_mo_507706.main := by
  intro V _ G K _ _
  classical
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have h20 : (2 : K) ≠ 0 := by
    intro h
    have : (1 : K) = 0 := by linear_combination h3 - h
    exact one_ne_zero this
  have hm10 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hm11 : (-1 : K) ≠ 1 := by
    intro h
    apply h20
    linear_combination -h
  constructor
  · rintro ⟨x, hE, hF⟩
    let f : V → Fin 3 := fun v => if x v = 0 then 0 else if x v = 1 then 1 else 2
    have hinj : ∀ u v, f u = f v → x u = x v := by
      intro u v hfe
      rcases OMA.roots507706 (x u) (hF u) with hu | hu | hu <;>
        rcases OMA.roots507706 (x v) (hF v) with hv | hv | hv <;>
        simp [f, hu, hv, hm10, hm11] at hfe ⊢
    refine ⟨SimpleGraph.Coloring.mk f fun {u v} hadj => ?_⟩
    intro hfe
    have e := hE u v hadj
    rw [hinj u v hfe, sub_self, zero_sub, zero_sub] at e
    apply h20
    linear_combination e
  · rintro ⟨c⟩
    have kE : ∀ a b : Fin 3, a ≠ b →
        (((a : ℕ) : K) - ((b : ℕ) : K) - 1) * (((a : ℕ) : K) - ((b : ℕ) : K) - 2) = 0 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab) <;> norm_num <;>
        first
        | (left; linear_combination -h3)
        | (right; linear_combination -h3)
        | (left; linear_combination h3)
        | (right; linear_combination h3)
        | linear_combination (2 : K) * h3
        | linear_combination (4 : K) * h3
    have kF : ∀ a : Fin 3, ((a : ℕ) : K) ^ 3 - ((a : ℕ) : K) = 0 := by
      intro a
      fin_cases a <;> norm_num <;> linear_combination (2 : K) * h3
    exact ⟨fun v => ((c v : ℕ) : K), fun u v hadj => kE (c u) (c v) (c.valid hadj),
      fun v => kF (c v)⟩
