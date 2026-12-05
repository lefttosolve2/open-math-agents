import OMAStatements.S_mo_416846

/-!
Write `S = l + m + n` for the scalar curvature (sum of the Ricci eigenvalues). The quadratic-form
bound `ε S |v|^2 ≤ Ric(v, v)` evaluated at the eigenvectors `(0,1,0)` and `(0,0,1)` gives
`ε S ≤ m` and `ε S ≤ n`. In the equality case `l = ε S` this yields `m ≥ l` and `n ≥ l`, hence
`m + n - 2 l ≥ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_416846.main := by
  intro ε l m n _ _ _ _ h heq
  have hm := h 0 1 0
  have hn := h 0 0 1
  norm_num at hm hn
  refine ⟨by linarith, hm, hn, by linarith⟩
