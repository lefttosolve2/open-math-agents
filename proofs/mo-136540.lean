import OMAStatements.S_mo_136540

/-!
# Polynomial identities for mod p matrices

We prove that no non-commutative polynomial over `ZMod p` in `r` variables can vanish on all
`n x n` matrices over `ZMod p` while having a nonzero monomial of length strictly less than `n`.

Given a word `w` of length `L < n` with nonzero coefficient in `f`, we evaluate `f` on the
superdiagonal path matrices `A a` whose `(i, i + 1)` entry is `1` when the `i`-th letter of `w`
is `a` and `0` otherwise. By induction on word length, the `(0, L)` entry of the product along any
word `u` is `1` if `u = w` and `0` otherwise, so the `(0, L)` entry of `f(A)` extracts the
coefficient of `w` in `f`, yielding a contradiction.
-/

open scoped Classical

private def pathMatrix {p n r : ℕ} (w : List (Fin r)) (a : Fin r) :
    Matrix (Fin n) (Fin n) (ZMod p) :=
  fun i j =>
    if h : i.val + 1 = j.val ∧ i.val < w.length then
      if w[i.val]'(h.2) = a then 1 else 0
    else 0

private lemma lift_pathMatrix_apply {p n r : ℕ} (w : List (Fin r)) (hw : w.length < n) :
    ∀ (l : List (Fin r)) (i j : Fin n), j.val ≤ w.length →
      (FreeMonoid.lift (pathMatrix (p := p) (n := n) w) (FreeMonoid.ofList l)) i j =
        if i.val + l.length = j.val ∧ l = (w.drop i.val).take l.length then 1 else 0
  | [], i, j, _ => by
      change (1 : Matrix (Fin n) (Fin n) (ZMod p)) i j = _
      simp [Matrix.one_apply, Fin.ext_iff]
  | a :: l, i, j, hj => by
      have hmul : FreeMonoid.ofList (a :: l) = FreeMonoid.of a * FreeMonoid.ofList l := rfl
      rw [hmul, map_mul, FreeMonoid.lift_eval_of, Matrix.mul_apply]
      by_cases hi : i.val < w.length
      · let m₀ : Fin n := ⟨i.val + 1, by omega⟩
        rw [Finset.sum_eq_single m₀]
        · rw [lift_pathMatrix_apply w hw l m₀ j hj]
          have hdrop : (w.drop i.val).take (l.length + 1) =
              w[i.val]'hi :: (w.drop (i.val + 1)).take l.length := by
            rw [List.drop_eq_getElem_cons hi, List.take_succ_cons]
          simp only [pathMatrix, m₀, hi, and_self, ↓reduceDIte, List.length_cons, hdrop,
            List.cons.injEq]
          by_cases ha : w[i.val]'hi = a
          · subst ha
            simp [Nat.add_comm, Nat.add_left_comm]
          · have hne : a ≠ w[i.val]'hi := Ne.symm ha
            simp [ha, hne]
        · intro m _ hm
          have hne : ¬ (i.val + 1 = m.val ∧ i.val < w.length) := by
            intro h
            exact hm (Fin.ext h.1.symm)
          simp [pathMatrix, hne]
        · intro hmem
          exact absurd (Finset.mem_univ m₀) hmem
      · have hzero : ∀ m : Fin n, pathMatrix (p := p) (n := n) w a i m = 0 := by
          intro m
          simp [pathMatrix, hi]
        simp only [hzero, zero_mul, Finset.sum_const_zero]
        have hlen : i.val + (l.length + 1) ≠ j.val := by omega
        simp [hlen]

private lemma lift_pathMatrix_topRight {p n r : ℕ} (w : FreeMonoid (Fin r))
    (hw : w.length < n) (u : FreeMonoid (Fin r)) :
    (FreeMonoid.lift (pathMatrix (p := p) (n := n) (FreeMonoid.toList w)) u)
      ⟨0, by omega⟩ ⟨w.length, hw⟩ = if u = w then 1 else 0 := by
  have hu := lift_pathMatrix_apply (p := p) (n := n) (FreeMonoid.toList w) hw
    (FreeMonoid.toList u) ⟨0, by omega⟩ ⟨w.length, hw⟩ le_rfl
  rw [FreeMonoid.ofList_toList] at hu
  rw [hu]
  have hlen_w : (FreeMonoid.toList w).length = w.length := rfl
  have hiff : ((⟨0, by omega⟩ : Fin n).val + (FreeMonoid.toList u).length =
        (⟨w.length, hw⟩ : Fin n).val ∧
      FreeMonoid.toList u =
        ((FreeMonoid.toList w).drop (⟨0, by omega⟩ : Fin n).val).take
          (FreeMonoid.toList u).length) ↔ u = w := by
    constructor
    · rintro ⟨hlen, htake⟩
      simp only [zero_add, List.drop_zero] at hlen htake
      rw [hlen, ← hlen_w, List.take_length] at htake
      exact FreeMonoid.toList.injective htake
    · rintro rfl
      simp [hlen_w]
  exact if_congr hiff rfl rfl

private lemma freeAlgebra_lift_eq_monoidAlgebra_lift {p n r : ℕ}
    (A : Fin r → Matrix (Fin n) (Fin n) (ZMod p)) (f : FreeAlgebra (ZMod p) (Fin r)) :
    FreeAlgebra.lift (ZMod p) A f =
      MonoidAlgebra.lift (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p)) (FreeMonoid (Fin r))
        (FreeMonoid.lift A) (FreeAlgebra.equivMonoidAlgebraFreeMonoid f) := by
  let φ : FreeAlgebra (ZMod p) (Fin r) →ₐ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p) :=
    (MonoidAlgebra.lift (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p)) (FreeMonoid (Fin r))
      (FreeMonoid.lift A)).comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.toAlgHom
  have h : FreeAlgebra.lift (ZMod p) A = φ := by
    apply FreeAlgebra.hom_ext
    ext a
    simp [φ, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  exact AlgHom.congr_fun h f

theorem OMA.solution : type_of% @OMA.S_mo_136540.main := by
  intro p _ n r ⟨f, hf, w, hwlen, hwcoeff⟩
  let A : Fin r → Matrix (Fin n) (Fin n) (ZMod p) := pathMatrix (FreeMonoid.toList w)
  let g : MonoidAlgebra (ZMod p) (FreeMonoid (Fin r)) :=
    FreeAlgebra.equivMonoidAlgebraFreeMonoid f
  have hzero : FreeAlgebra.lift (ZMod p) A f = 0 := hf A
  rw [freeAlgebra_lift_eq_monoidAlgebra_lift] at hzero
  have hentry := congr_fun (congr_fun hzero ⟨0, by omega⟩) ⟨w.length, hwlen⟩
  change (MonoidAlgebra.lift (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p)) (FreeMonoid (Fin r))
    (FreeMonoid.lift A) g) ⟨0, by omega⟩ ⟨w.length, hwlen⟩ = 0 at hentry
  rw [MonoidAlgebra.lift_apply, Finsupp.sum] at hentry
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hentry
  have hterm : ∀ u ∈ g.coeff.support,
      g.coeff u * (FreeMonoid.lift A u) ⟨0, by omega⟩ ⟨w.length, hwlen⟩ =
        if u = w then g.coeff u else 0 := by
    intro u _
    rw [lift_pathMatrix_topRight w hwlen u]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hentry
  have hmem : w ∈ g.coeff.support := Finsupp.mem_support_iff.mpr hwcoeff
  simp only [hmem, ↓reduceIte] at hentry
  exact hwcoeff hentry
