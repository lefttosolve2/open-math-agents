import OMAStatements.S_arxiv_2003_06929

/-! The counterexample is from PR #96164. The ring equivalence for one-by-one matrices
reduces the idempotent test at the supported vertex to the field case. -/

open OMA.S_arxiv_2003_06929

/-- One arrow from vertex zero to vertex one, and one loop at vertex one. -/
private def testArrows : Arrows 2 := fun _ j => if j = 1 then 1 else 0

private abbrev testDim (i : Fin 2) : ℕ :=
  match i.val with
  | 0 => 1
  | _ => 0

private lemma one_at_zero : testDim 0 = 1 := rfl

private lemma zero_at_one : testDim 1 = 0 := rfl

private lemma arrow_target (i j : Fin 2) (k : Fin (testArrows i j)) :
    testDim j = 0 := by
  fin_cases j
  · have hk : k.val < 0 := k.isLt
    omega
  · exact zero_at_one

private def zeroArrows (K : Type) [Field K] : QuiverRep K testArrows testDim :=
  fun _ _ _ => 0

private lemma rep_unique {K : Type} [Field K] (M N : QuiverRep K testArrows testDim) :
    M = N := by
  funext i j k r s
  exact Fin.elim0 (Fin.cast (arrow_target i j k) r)

private lemma idempotent_scalar {L : Type} [Field L]
    (e : ∀ i, Matrix (Fin (testDim i)) (Fin (testDim i)) L)
    (he : ∀ i, e i * e i = e i) :
    (∀ i, e i = 0) ∨ (∀ i, e i = 1) := by
  let φ : Matrix (Fin 1) (Fin 1) L ≃+* L := Matrix.uniqueRingEquiv
  have hs : IsIdempotentElem (φ (e 0)) := by
    change φ (e 0) * φ (e 0) = φ (e 0)
    rw [← map_mul, he]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hs with hz | ho
  · left
    intro i
    fin_cases i
    · exact φ.injective (hz.trans φ.map_zero.symm)
    · exact Matrix.ext fun j _ => Fin.elim0 j
  · right
    intro i
    fin_cases i
    · exact φ.injective (ho.trans φ.map_one.symm)
    · exact Matrix.ext fun j _ => Fin.elim0 j

private lemma singleton_kac : IsKacPolynomial testArrows testDim (1 : Polynomial ℤ) := by
  intro K _ _
  let M : AbsoluteRep K testArrows testDim :=
    ⟨zeroArrows K, ⟨0, by decide⟩, fun e he _ => idempotent_scalar e he⟩
  have : Subsingleton (AbsoluteRep K testArrows testDim) :=
    ⟨fun x y => Subtype.ext (rep_unique x.val y.val)⟩
  let : Unique (IsoClasses K testArrows testDim) :=
    { default := Quot.mk _ M
      uniq := by
        intro x
        induction x using Quot.ind
        exact congrArg (Quot.mk _) (Subsingleton.elim _ _) }
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2003_06929.main) := by
  intro h
  have bad := h 2 testArrows testDim 1 singleton_kac (by simp)
  norm_num [testArrows, testDim, Fin.sum_univ_two] at bad
