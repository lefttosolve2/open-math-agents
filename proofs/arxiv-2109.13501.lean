import OMAStatements.S_arxiv_2109_13501

open OMA.S_arxiv_2109_13501

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13501.main := by
  let words (n : ℕ) (a b c : Fin n) :=
    let u : List (Move n) := [.conj a b true, .conj a c false]
    let v : List (Move n) := [.conj a b false, .conj a c true]
    (u ++ v, v ++ u)
  have lin {n : ℕ} (a b c : Fin n) (hb : b ≠ a) (hc : c ≠ a)
      (x : Fin n → R) :
      (words n a b c).1.foldr onCoordinates x =
      (words n a b c).2.foldr onCoordinates x := by
    funext k
    by_cases hk : k = a
    · subst k
      simp [words, List.foldr, onCoordinates, hb, hc]
      have inv : (LaurentPolynomial.T 1 : R) * LaurentPolynomial.T (-1) = 1 := by
        rw [← LaurentPolynomial.T_add, show (1 : ℤ) + -1 = 0 by decide, LaurentPolynomial.T_zero]
      grind
    · simp [words, List.foldr, onCoordinates, hk]
  constructor <;> intro h
  · obtain he := h (words 3 0 1 2).1 (words 3 0 1 2).2 (by
      intro x i j
      dsimp only
      rw [lin 0 1 2 (by decide) (by decide) x])
    have absurdWord := congrArg (fun f : Fin 3 → FreeGroup (Fin 3) => (f 0).toWord) he
    exact (by decide : ((words 3 0 1 2).1.foldr onBasis FreeGroup.of 0).toWord ≠
      ((words 3 0 1 2).2.foldr onBasis FreeGroup.of 0).toWord) absurdWord
  · obtain he := h (words 4 0 1 2).1 (words 4 0 1 2).2 (by
      intro x i j
      dsimp only
      rw [lin 0 1 2 (by decide) (by decide) x])
    have absurdWord := congrArg (fun f : Fin 4 → FreeGroup (Fin 4) => (f 0).toWord) he
    exact (by decide : ((words 4 0 1 2).1.foldr onBasis FreeGroup.of 0).toWord ≠
      ((words 4 0 1 2).2.foldr onBasis FreeGroup.of 0).toWord) absurdWord
