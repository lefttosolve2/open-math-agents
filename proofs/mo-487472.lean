import OMAStatements.S_mo_487472
import Mathlib

open OMA.S_mo_487472

theorem OMA.solution : type_of% @OMA.S_mo_487472.main := by
  classical
  intro p hp d n c
  have eq_iff (x0 xi : ZMod p) (i : Fin n) :
      xi * x0 + c i * xi - c i * x0 - d = 0 ↔
        (x0 + c i) * xi = c i * x0 + d := by
    constructor <;> intro h <;> linear_combination h
  have solvable_iff (x0 : ZMod p) :
      x0 ∈ S p d n c ↔
        ∀ i : Fin n, x0 = -c i → (c i) ^ 2 = d := by
    change (∃ x : Fin n → ZMod p,
      ∀ i : Fin n, x i * x0 + c i * x i - c i * x0 - d = 0) ↔
        ∀ i : Fin n, x0 = -c i → (c i) ^ 2 = d
    constructor
    · rintro ⟨x, hx⟩ i hi
      have heq := (eq_iff x0 (x i) i).mp (hx i)
      have hzero : x0 + c i = 0 := by simp [hi]
      rw [hzero, zero_mul] at heq
      rw [hi] at heq
      linear_combination heq
    · intro h
      refine ⟨fun i => if x0 + c i = 0 then 0 else
        (c i * x0 + d) / (x0 + c i), ?_⟩
      intro i
      dsimp only
      split_ifs with hi
      · have hxc : x0 = -c i := by linear_combination hi
        have hcd : (c i) ^ 2 = d := h i hxc
        apply (eq_iff x0 0 i).mpr
        rw [mul_zero, hxc, ← hcd]
        ring
      · apply (eq_iff x0 ((c i * x0 + d) / (x0 + c i)) i).mpr
        calc
          (x0 + c i) * ((c i * x0 + d) / (x0 + c i)) =
              (c i * x0 + d) * ((x0 + c i) / (x0 + c i)) := by ring
          _ = c i * x0 + d := by rw [div_self hi, mul_one]
  constructor
  · intro hEq y hyR
    by_contra hcontra
    have hcond : ∀ i : Fin n, y = -c i → (c i) ^ 2 = d := by
      intro i hi
      by_contra hci
      exact hcontra ⟨i, hi, hci⟩
    have hyS : y ∈ S p d n c := (solvable_iff y).mpr hcond
    rw [hEq] at hyS
    exact hyR hyS
  · intro h
    apply Set.ext
    intro x0
    constructor
    · intro hxS
      have hcond := (solvable_iff x0).mp hxS
      by_contra hxR
      obtain ⟨i, hi, hci⟩ := h x0 hxR
      exact hci (hcond i hi)
    · intro hxR
      apply (solvable_iff x0).mpr
      intro i hi
      change x0 ^ 2 = d at hxR
      calc
        (c i) ^ 2 = x0 ^ 2 := by rw [hi]; ring
        _ = d := hxR
