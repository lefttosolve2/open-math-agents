import OMAStatements.S_mo_507155

open OMA.S_mo_507155

theorem OMA.solution : type_of% @OMA.S_mo_507155.main := by
  classical
  intro K _hFieldK _hValuativeK _hTopK _hLocalK L _hFieldL _hAlgebraKL F hFinite hAbelian _hMonotone _hUnion _hNotFinite hFA u hu hJump
  by_contra hnot
  let k : ℤ := ⌊u⌋
  have hk_le : (k : ℝ) ≤ u := by
    dsimp [k]
    exact Int.floor_le u
  have hu_lt_k1 : u < (k : ℝ) + 1 := by
    dsimp [k]
    exact Int.lt_floor_add_one u
  have hk_lt : (k : ℝ) < u := by
    by_contra h
    have hku : u ≤ (k : ℝ) := le_of_not_gt h
    have heq : u = (k : ℝ) := le_antisymm hku hk_le
    exact hnot ⟨k, heq⟩
  have hk_lower : (-1 : ℤ) ≤ k := by
    dsimp [k]
    rw [Int.le_floor]
    simpa using hu
  let b : ℝ := (k : ℝ) + 1
  have hb_gt : u < b := by
    dsimp [b]
    exact hu_lt_k1
  have hu_mem : u ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := by
    exact ⟨hk_lt, le_of_lt hu_lt_k1⟩
  have hb_mem : b ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := by
    dsimp [b]
    exact ⟨by linarith, le_rfl⟩
  rcases hJump with ⟨σ, hσu, hσmax⟩
  have hσu' : ∀ n, σ.restrictNormal (F n) ∈ finiteUpperGroup K (F n) u := by
    unfold towerUpperGroup at hσu
    exact Set.mem_setOf_eq.mp hσu
  have hσb : σ ∈ towerUpperGroup F b := by
    change ∀ n, σ.restrictNormal (F n) ∈ finiteUpperGroup K (F n) b
    intro n
    have hEq : finiteUpperGroup K (F n) u = finiteUpperGroup K (F n) b :=
      @hFA (F n) _ _ (hFinite n) (hAbelian n) k u b hk_lower hu_mem hb_mem
    have hmem : σ.restrictNormal (F n) ∈ finiteUpperGroup K (F n) u := hσu' n
    rw [hEq] at hmem
    exact hmem
  exact (hσmax b hb_gt) hσb
