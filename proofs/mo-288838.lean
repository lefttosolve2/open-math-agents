import OMAStatements.S_mo_288838

open OMA.S_mo_288838 Module

namespace KroneckerCount
noncomputable section

variable {K : Type} [Field K] {n m : ℕ}
private abbrev Rep (K : Type) [Field K] (n m : ℕ) := KronRep K n 1 m
private abbrev Obj (K : Type) [Field K] (n m : ℕ) :=
  {A : Rep K n m // Indecomposable K A}
private abbrev Aut (K : Type) [Field K] (m : ℕ) := (Fin m → K) ≃ₗ[K] (Fin m → K)
private abbrev rel (K : Type) [Field K] (n m : ℕ) :=
  Setoid.comap (Subtype.val : Obj K n m → Rep K n m) (isoSetoid K n 1 m)

private def cols (A : Rep K n m) (i : Fin n) := A i 1

private theorem eval (A : Rep K n m) (i : Fin n) (x : Fin 1 → K) :
    A i x = x 0 • cols A i := by
  have e : x 0 • (1 : Fin 1 → K) = x := by
    ext j
    fin_cases j
    simp
  rw [cols, ← map_smul, e]

-- A proper span splits off a nonzero summand at the target vertex.
private theorem criterion (A : Rep K n m) :
    Indecomposable K A ↔ Submodule.span K (Set.range (cols A)) = ⊤ := by
  let S := Submodule.span K (Set.range (cols A))
  constructor
  · intro h
    obtain ⟨T, hT⟩ := S.exists_isCompl
    have ha : ∀ i, ∀ x ∈ (⊤ : Submodule K (Fin 1 → K)), A i x ∈ S := by
      intro i x _
      rw [eval]
      exact S.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
    have hb : ∀ i, ∀ x ∈ (⊥ : Submodule K (Fin 1 → K)), A i x ∈ T := by
      intro i x hx
      change x = 0 at hx
      rw [hx, map_zero]
      exact T.zero_mem
    rcases h.2 ⊤ ⊥ S T isCompl_top_bot hT ha hb with e | e
    · exact (top_ne_bot e.1).elim
    · simpa [e.2, S] using hT.sup_eq_top
  · intro hs
    refine ⟨by omega, ?_⟩
    intro P Q U V hp hu a b
    have ht (W : Submodule K (Fin m → K)) (h : ∀ i, cols A i ∈ W) : W = ⊤ := by
      apply top_unique
      rw [← hs]
      exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h)
    let _ : IsSimpleModule K (Fin 1 → K) :=
      isSimpleModule_iff_finrank_eq_one.mpr (by simp)
    rcases IsSimpleOrder.eq_bot_or_eq_top P with rfl | rfl
    · have hq : Q = ⊤ := by simpa using hp.sup_eq_top
      have hv := ht V fun i => b i 1 (by simp [hq])
      exact Or.inl ⟨rfl, by simpa [hv] using hu.inf_eq_bot⟩
    · have hq : Q = ⊥ := by simpa using hp.inf_eq_bot
      have hw := ht U fun i => a i 1 (by simp)
      exact Or.inr ⟨hq, by simpa [hw] using hu.inf_eq_bot⟩

-- Transpose the list of column vectors to count independent rows.
private def rows (A : Rep K n m) (j : Fin m) (i : Fin n) := cols A i j

private theorem independent (A : Rep K n m) :
    Indecomposable K A ↔ LinearIndependent K (rows A) := by
  let M : Matrix (Fin m) (Fin n) K := Matrix.of (rows A)
  rw [criterion, Submodule.eq_top_iff_finrank_eq, linearIndependent_iff_card_eq_finrank_span,
    Set.finrank, finrank_fintype_fun_eq_card]
  change finrank K (Submodule.span K (Set.range M.col)) = _ ↔
    _ = finrank K (Submodule.span K (Set.range M.transpose.col))
  rw [← Matrix.rank_eq_finrank_span_cols, ← Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_transpose, eq_comm]

private def build (s : Fin m → Fin n → K) : Rep K n m :=
  fun i => (LinearMap.proj (R := K) (φ := fun _ : Fin 1 => K) 0).smulRight (fun j => s j i)

private theorem recover (A : Rep K n m) : build (rows A) = A := by
  funext i
  apply LinearMap.ext
  intro x
  exact (eval A i x).symm

private theorem rows_build (s : Fin m → Fin n → K) : rows (build s) = s := by
  funext j i
  simp [rows, cols, build]

private def rowEquiv (K : Type) [Field K] (n m : ℕ) :
    Obj K n m ≃ {s : Fin m → Fin n → K // LinearIndependent K s} where
  toFun A := ⟨rows A.val, (independent A.val).mp A.property⟩
  invFun s := ⟨build s.val, (independent _).mpr (by rw [rows_build]; exact s.property)⟩
  left_inv A := Subtype.ext (recover A.val)
  right_inv s := Subtype.ext (rows_build s.val)

private def changeTarget (A : Obj K n m) (g : Aut K m) : Obj K n m := by
  refine ⟨fun i => g.toLinearMap.comp (A.val i), (criterion _).mpr ?_⟩
  change Submodule.span K (Set.range (g.toLinearMap ∘ cols A.val)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, (criterion _).mp A.property]
  exact top_unique fun v _ => ⟨g.symm v, Submodule.mem_top, g.apply_symm_apply v⟩

private theorem same (A : Obj K n m) (g : Aut K m) :
    Quotient.mk (rel K n m) (changeTarget A g) = Quotient.mk _ A := by
  symm
  apply Quotient.sound
  exact ⟨LinearEquiv.refl K _, g, fun i => rfl⟩

private theorem free (A : Obj K n m) {g h : Aut K m}
    (e : changeTarget A g = changeTarget A h) : g = h := by
  have a : g.toLinearMap = h.toLinearMap := by
    apply LinearMap.ext_on_range ((criterion _).mp A.property)
    intro i
    exact congrArg (fun B : Obj K n m => B.val i 1) e
  exact LinearEquiv.toLinearMap_injective a

-- A source automorphism is just a nonzero scalar. Absorb its inverse
-- into the target automorphism to obtain the entire isomorphism class.
private theorem orbit (A B : Obj K n m)
    (he : Quotient.mk (rel K n m) A = Quotient.mk _ B) :
    ∃ g : Aut K m, changeTarget A g = B := by
  have h : IsoRel K A.val B.val := Quotient.exact he
  obtain ⟨s, t, eq⟩ := h
  let a := (s.symm 1) 0
  have ha : a ≠ 0 := by
    intro h0
    have heq : s.symm 1 = 0 := by
      funext j
      fin_cases j
      exact h0
    exact one_ne_zero (s.symm.injective (heq.trans (map_zero s.symm).symm))
  refine ⟨(LinearEquiv.smulOfNeZero K _ a ha).trans t, Subtype.ext ?_⟩
  funext i
  apply LinearMap.ext
  intro x
  have h1 := LinearMap.congr_fun (eq i) (s.symm 1)
  change t (A.val i (s.symm 1)) = B.val i (s (s.symm 1)) at h1
  rw [s.apply_symm_apply, eval A.val] at h1
  change t (a • cols A.val i) = cols B.val i at h1
  change t (a • A.val i x) = B.val i x
  rw [eval A.val, eval B.val, smul_comm a, map_smul, h1]

private def classes (K : Type) [Field K] (n m : ℕ) :
    Quotient (rel K n m) × Aut K m ≃ Obj K n m :=
  Equiv.ofBijective (fun p => changeTarget p.1.out p.2) (by
    constructor
    · rintro ⟨q, g⟩ ⟨r, h⟩ (he : changeTarget q.out g = changeTarget r.out h)
      have e : q = r := by
        calc
          q = Quotient.mk _ q.out := q.out_eq.symm
          _ = Quotient.mk _ (changeTarget q.out g) := (same _ _).symm
          _ = Quotient.mk _ (changeTarget r.out h) := congrArg _ he
          _ = Quotient.mk _ r.out := same _ _
          _ = r := r.out_eq
      subst r
      exact Prod.ext rfl (free q.out he)
    · intro B
      let q := Quotient.mk (rel K n m) B
      obtain ⟨g, hg⟩ := orbit q.out B q.out_eq
      exact ⟨(q, g), hg⟩)

private theorem factor (q n m : ℕ) (h : m ≤ n) :
    (∏ i : Fin m, (q ^ n - q ^ i.val)) =
      (∏ i ∈ Finset.range m, q ^ i) * ∏ i ∈ Finset.range m, (q ^ (n - i) - 1) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => q ^ n - q ^ i), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have le : i ≤ n := (Finset.mem_range.mp hi).le.trans h
  rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le le]

private theorem reverse (q m : ℕ) :
    (∏ i ∈ Finset.range m, (q ^ (m - i) - 1)) =
      ∏ i ∈ Finset.range m, (q ^ (i + 1) - 1) := by
  rw [← Finset.prod_range_reflect (fun i => q ^ (i + 1) - 1) m]
  refine Finset.prod_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [show m - 1 - i + 1 = m - i by omega]

private theorem count (K : Type) [Field K] [Fintype K] (n m : ℕ) :
    Nat.card (Quotient (rel K n m)) *
      (∏ i ∈ Finset.range m, (Fintype.card K ^ (i + 1) - 1)) =
      ∏ i ∈ Finset.range m, (Fintype.card K ^ (n - i) - 1) := by
  by_cases h : m ≤ n
  · have a := Nat.card_congr ((classes K n m).trans (rowEquiv K n m))
    have e : Aut K m ≃ Matrix.GeneralLinearGroup (Fin m) K :=
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin m → K)).symm.toEquiv.trans
        Matrix.GeneralLinearGroup.toLin.symm.toEquiv
    have d : finrank K (Fin n → K) = n := by simp
    rw [Nat.card_prod, Nat.card_congr e, Matrix.card_GL_field,
      card_linearIndependent (by simpa only [d] using h), d,
      factor _ m m le_rfl, factor _ n m h, reverse] at a
    have hp : 0 < ∏ i ∈ Finset.range m, Fintype.card K ^ i :=
      Finset.prod_pos fun i _ => pow_pos Fintype.card_pos i
    rw [mul_left_comm] at a
    exact Nat.eq_of_mul_eq_mul_left hp a
  · have empty : IsEmpty (Quotient (rel K n m)) := by
      constructor
      intro q
      have hc := ((independent _).mp q.out.property).fintype_card_le_finrank
      exact h (by simpa using hc)
    rw [Nat.card_of_isEmpty, zero_mul]
    symm
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (lt_of_not_ge h)) (by simp)

end
end KroneckerCount

theorem OMA.solution : type_of% @OMA.S_mo_288838.main := by
  intro K _ _ n m
  exact KroneckerCount.count K n m
