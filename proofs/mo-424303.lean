import OMAStatements.S_mo_424303
import Mathlib

/-!
The enumeration through finFunctionFinEquiv reaches every b' : Fin m → Bool, and b satisfies the
blocking clause of b' exactly when b ≠ b'. So all clauses hold at b iff b is not one of the feasible
outputs, i.e. iff no a has f a b = true.
-/

theorem OMA.solution : type_of% @OMA.S_mo_424303.main := by
  intro n m f b
  have hmem : ∀ b' : Fin m → Bool, b' ∈
      (List.ofFn fun (i : Fin (2 ^ m)) => (finFunctionFinEquiv (m := 2) (n := m)).symm i).map
        (fun b j => b j != 0) := by
    intro b'
    rw [List.mem_map]
    refine ⟨(fun j => if b' j then 1 else 0 : Fin m → Fin 2), ?_, ?_⟩
    · rw [List.mem_ofFn]
      exact ⟨finFunctionFinEquiv (fun j => if b' j then 1 else 0), Equiv.symm_apply_apply _ _⟩
    · funext j
      show ((if b' j = true then (1 : Fin 2) else 0) != 0) = b' j
      cases b' j <;> rfl
  have hsat : ∀ b' : Fin m → Bool,
      OMA.S_mo_424303.satisfiesClause b (List.ofFn fun j => (j, !b' j)) ↔ b ≠ b' := by
    intro b'
    unfold OMA.S_mo_424303.satisfiesClause
    constructor
    · rintro ⟨l, hl, hbl⟩ heq
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      change b j = !b' j at hbl
      rw [← heq] at hbl
      revert hbl
      cases b j <;> decide
    · intro hne
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      refine ⟨(j, !b' j), List.mem_ofFn.mpr ⟨j, rfl⟩, ?_⟩
      change b j = !b' j
      revert hj
      cases b j <;> cases b' j <;> decide
  unfold OMA.S_mo_424303.impossibleOutputs
  constructor
  · rintro h ⟨a, ha⟩
    have hc := h (List.ofFn fun j => (j, !b j))
      (List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hmem b, decide_eq_true ⟨a, ha⟩⟩, rfl⟩)
    exact (hsat b).mp hc rfl
  · intro h c hc
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hc
    obtain ⟨_, hp⟩ := List.mem_filter.mp hb'
    apply (hsat b').mpr
    rintro rfl
    exact h (of_decide_eq_true hp)
