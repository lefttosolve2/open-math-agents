import OMAStatements.S_mo_31560

/-!
# Proof of OMA.S_mo_31560.main

Over any field `K`, every nonzero element `a ∈ A` satisfies `a * z = 0 ↔ z = 0`. Since
`A` is nonempty, the union of hyperplanes `{z : K | ∃ a ∈ A, a * z = 0}` equals `{0}`
and its complement equals `{z : K | z ≠ 0}`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_31560.main := by
  intro K _ A hne hnz
  have hset : {z : K | ∃ a ∈ A, a * z = 0} = {0} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, haz⟩
      exact (mul_eq_zero.mp haz).resolve_left (hnz a ha)
    · rintro rfl
      obtain ⟨a, ha⟩ := hne
      exact ⟨a, ha, mul_zero a⟩
  refine ⟨hset, ?_⟩
  rw [hset]
  ext z
  simp
