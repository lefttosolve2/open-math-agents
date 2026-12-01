import OMAStatements.S_oeis_a231270

open OMA.S_oeis_a231270

private theorem simpleScale : scale 1001 = (String.ofList ['m', 'i', 'l', 'l', 'i', 'n', 'i', 'l', 'l', 'i', 'o', 'n']) := by
  change illion 1000 ++ (String.ofList ['o', 'n']) = _
  rw [illion]
  simp only [show ¬ (1000 : Nat) < 1000 by decide, if_false]
  change (illion 1 ++ stem 0 ++ (String.ofList ['i', 'l', 'l', 'i'])) ++ (String.ofList ['o', 'n']) = _
  rw [illion]
  decide

set_option maxRecDepth 20000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a231270.main) := by
  intro h
  let r : Numeral := [(1001,6)]
  let x : Numeral := [(0,3)]
  have hr : valid r := ⟨by simp [r], by simp [r]⟩
  have hx : valid x := ⟨by simp [x], by simp [x]⟩
  have hrval : lastRow < value r := by decide +kernel
  apply h.2 r x hr hx hrval
  have spelling : letters r = (String.ofList ['s', 'i', 'x', 'm', 'i', 'l', 'l', 'i', 'n', 'i', 'l', 'l', 'i', 'o', 'n']) := by
    change String.join [chunk 6 ++ scale 1001] = _
    rw [simpleScale]
    decide
  unfold inRow
  rw [spelling, show letters x = (String.ofList ['t', 'h', 'r', 'e', 'e']) by rfl]
  decide +kernel
