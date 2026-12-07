import OMAStatements.S_mo_510553
import Mathlib
open OMA.S_mo_510553

theorem OMA.solution : type_of% @OMA.S_mo_510553.main := by
  intro n m C
  constructor
  · rintro ⟨b, hb⟩
    let x : Fin n → ℝ := fun i => if b i then 1 else 0
    have hv (l : Lit n) (h : holds b l) : val x l = 1 := by
      cases hs : l.2 <;> simp_all [holds, val, x]
    refine ⟨x, fun j => (1 - val x (C j).1) * (1 - val x (C j).2.1),
      fun i => by cases h : b i <;> simp [x, h], fun j => ⟨rfl, ?_⟩⟩
    rcases hb j with h | h | h <;> simp [hv _ h]
  · rintro ⟨x, y, -, hy⟩
    have hv (l : Lit n) (h : 1 - val x l = 0) : holds (fun i => decide (x i = 1)) l := by
      cases hs : l.2 <;> simp_all [holds, val] <;> linarith
    refine ⟨fun i => decide (x i = 1), fun j => ?_⟩
    obtain ⟨h₁, h₂⟩ := hy j
    rw [h₁, mul_eq_zero, mul_eq_zero] at h₂
    rcases h₂ with (h | h) | h <;> simp [hv _ h]
