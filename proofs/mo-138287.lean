import OMAStatements.S_mo_138287

open OMA.S_mo_138287

theorem OMA.solution : type_of% @OMA.S_mo_138287.main := by
  intro a b u v w huv hvw
  cases u with
  | false =>
    cases v with
    | false =>
      exact (huv rfl).elim
    | true =>
      cases w with
      | false =>
        have h : weight a b false + weight a b true + weight a b false = a + 2 * b := by
          simp [OMA.S_mo_138287.weight]
          ring
        rw [h]
        exact le_max_right (2 * a + b) (a + 2 * b)
      | true =>
        exact (hvw rfl).elim
  | true =>
    cases v with
    | false =>
      cases w with
      | false =>
        exact (hvw rfl).elim
      | true =>
        have h : weight a b true + weight a b false + weight a b true = 2 * a + b := by
          simp [OMA.S_mo_138287.weight]
          ring
        rw [h]
        exact le_max_left (2 * a + b) (a + 2 * b)
    | true =>
      exact (huv rfl).elim
