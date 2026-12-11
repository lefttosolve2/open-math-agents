import OMAStatements.S_arxiv_2206_05177

open OMA.S_arxiv_2206_05177

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05177.main := by
  intro N i hi f h
  let x1 : Fin N := ⟨i, by omega⟩
  let x2 : Fin N := ⟨i + 1, hi⟩
  have hne : x1 ≠ x2 := by
    intro heq
    have : i = i + 1 := congrArg Fin.val heq
    omega
  let ev : MvPolynomial (Fin N) Kqt →+* Kqt :=
    eval fun j : Fin N => if j = x2 then 1 else 0
  have hnum : emb N
      (C tpar * X x1 - X x2) ≠ 0 := by
    intro h0
    have hpoly : C tpar * X x1 - X x2 = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin N) Kqt)
        (FractionRing (MvPolynomial (Fin N) Kqt)))
        (by simpa [map_zero] using h0)
    have hev := congrArg ev hpoly
    simp only [ev, map_sub, map_mul, eval_C, eval_X, map_zero, hne, ↓reduceIte,
      mul_zero, zero_sub, neg_eq_zero, one_ne_zero] at hev
  have hden : emb N (X x1 - X x2) ≠ 0 := by
    intro h0
    have hpoly : X x1 - X x2 = (0 : MvPolynomial (Fin N) Kqt) :=
      (IsFractionRing.injective (MvPolynomial (Fin N) Kqt)
        (FractionRing (MvPolynomial (Fin N) Kqt)))
        (by simpa [map_zero] using h0)
    have hev := congrArg ev hpoly
    simp only [ev, map_sub, eval_X, map_zero, hne, ↓reduceIte,
      zero_sub, neg_eq_zero, one_ne_zero] at hev
  have hmul : emb N (C tpar * X x1 - X x2) /
      emb N (X x1 - X x2) *
      (emb N (rename (Equiv.swap x1 x2) f) -
        emb N f) = 0 := by
    have h' : emb N (C tpar * f) +
        emb N (C tpar * X x1 - X x2) /
          emb N (X x1 - X x2) *
          (emb N (rename (Equiv.swap x1 x2) f) -
            emb N f) =
        emb N (C tpar * f) + 0 := by
      simpa [heckeT, x1, x2, add_zero] using h
    exact add_left_cancel h'
  have hdiff : emb N (rename (Equiv.swap x1 x2) f) -
      emb N f = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (div_ne_zero hnum hden)
  exact (IsFractionRing.injective (MvPolynomial (Fin N) Kqt)
    (FractionRing (MvPolynomial (Fin N) Kqt))) (sub_eq_zero.mp hdiff)
