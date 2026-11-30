import OMAStatements.S_mo_217813

theorem OMA.solution : type_of% @OMA.S_mo_217813.main := by
  have L : ∀ p v, Nat.Prime (v * primorial p + 1) → 0 < v →
      (∀ k, 0 < k → k < v → ¬ Nat.Prime (k * primorial p + 1)) →
      sInf {k | 0 < k ∧ Nat.Prime (k * primorial p + 1)} = v := fun p v hp hv h =>
    IsLeast.csInf_eq ⟨⟨hv, hp⟩, fun k ⟨hk, hkp⟩ => not_lt.1 fun hl => h k hk hl hkp⟩
  intro a
  refine ⟨L 2 1 ?_ ?_ ?_, L 3 1 ?_ ?_ ?_, L 5 1 ?_ ?_ ?_, L 7 1 ?_ ?_ ?_, L 11 1 ?_ ?_ ?_,
    L 13 4 ?_ ?_ ?_, L 17 8 ?_ ?_ ?_, L 19 11 ?_ ?_ ?_⟩ <;>
  first
  | (norm_num [primorial, Finset.prod_filter, Finset.prod_range_succ]; done)
  | (intro k h1 h2; interval_cases k <;> norm_num [primorial, Finset.prod_filter, Finset.prod_range_succ])
