import OMAStatements.S_mo_240083
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Multiset

namespace OMA.P_mo_240083

open OMA.S_mo_240083

section Helpers

private def uProd {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (l : List L) : UniversalEnvelopingAlgebra R L :=
  (l.map (UniversalEnvelopingAlgebra.ι R)).prod

@[simp] private lemma uProd_nil {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] :
    uProd (R := R) ([] : List L) = 1 := rfl

@[simp] private lemma uProd_cons {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x : L) (l : List L) :
    uProd (R := R) (x :: l) = UniversalEnvelopingAlgebra.ι R x * uProd (R := R) l := rfl

@[simp] private lemma uProd_append {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (l₁ l₂ : List L) :
    uProd (R := R) (l₁ ++ l₂) = uProd (R := R) l₁ * uProd (R := R) l₂ := by
  simp [uProd]

private lemma uProd_ofFn {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {n : ℕ} (y : Fin n → L) :
    uProd (R := R) (List.ofFn y) =
      (List.ofFn (fun i : Fin n => UniversalEnvelopingAlgebra.ι R (y i))).prod := by
  simp [uProd, List.map_ofFn, Function.comp_def]

private lemma iterAd_append {L : Type*} [LieRing L] (l₁ l₂ : List L) (x : L) :
    iterAd (l₁ ++ l₂) x = iterAd l₁ (iterAd l₂ x) := by
  induction l₁ with
  | nil => rfl
  | cons y ys ih => simp [iterAd, ih]

private lemma lie_ι_mul {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (a b : L) :
    UniversalEnvelopingAlgebra.ι R a * UniversalEnvelopingAlgebra.ι R b =
      UniversalEnvelopingAlgebra.ι R b * UniversalEnvelopingAlgebra.ι R a +
        UniversalEnvelopingAlgebra.ι R ⁅a, b⁆ := by
  let : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
  have h : UniversalEnvelopingAlgebra.ι R ⁅a, b⁆ =
      UniversalEnvelopingAlgebra.ι R a * UniversalEnvelopingAlgebra.ι R b -
        UniversalEnvelopingAlgebra.ι R b * UniversalEnvelopingAlgebra.ι R a :=
    (UniversalEnvelopingAlgebra.ι R).map_lie a b
  rw [h]
  abel

private noncomputable def symList
    {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (l : List L) : UniversalEnvelopingAlgebra R L :=
  symProduct (R := R) (fun i : Fin l.length => l[i])

private lemma symList_ofFn
    {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    {n : ℕ} (y : Fin n → L) :
    symList (R := R) (List.ofFn y) = symProduct (R := R) y := by
  dsimp [symList, symProduct]
  have hlen : (List.ofFn y).length = n := List.length_ofFn
  let e : Fin (List.ofFn y).length ≃ Fin n := finCongr hlen
  have hfac : (List.ofFn y).length.factorial = n.factorial := congrArg Nat.factorial hlen
  rw [hfac]
  congr 1
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ (fun σ => ?_)
  refine congrArg List.prod (List.ext_get (by simp [hlen]) (fun i h1 h2 => ?_))
  simp only [List.get_eq_getElem, List.getElem_ofFn, Equiv.permCongr_apply, e, finCongr_apply,
    finCongr_symm]
  rfl

private lemma list_perm_exists_equiv {α : Type*} {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[e i] := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i => i.elim0⟩
  | @cons x l₁' l₂' _ ih =>
    rcases ih with ⟨e, he⟩
    let e' : Fin (x :: l₁').length ≃ Fin (x :: l₂').length :=
      (finCongr (by simp)).trans ((finSuccEquiv l₁'.length).trans
        ((Equiv.optionCongr e).trans ((finSuccEquiv l₂'.length).symm.trans (finCongr (by simp)))))
    refine ⟨e', fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · change x = (x :: l₂')[(e' 0).val]
      simp [e']
    · intro j
      have hj : (e' j.succ).val = (e j).val + 1 := by simp [e']
      change (x :: l₁')[j.val + 1] = (x :: l₂')[(e' j.succ).val]
      simp only [hj, List.getElem_cons_succ]
      exact he j
  | swap x y l =>
    let f0 : Fin (l.length + 2) := ⟨0, Nat.zero_lt_succ _⟩
    let f1 : Fin (l.length + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
    refine ⟨Equiv.swap f0 f1, ?_⟩
    intro i
    refine Fin.cases ?_ ?_ i
    · change (y :: x :: l)[0] = (x :: y :: l)[(Equiv.swap f0 f1 f0).val]
      rw [Equiv.swap_apply_left]
      rfl
    · intro j
      refine Fin.cases ?_ ?_ j
      · change (y :: x :: l)[1] = (x :: y :: l)[(Equiv.swap f0 f1 f1).val]
        rw [Equiv.swap_apply_right]
        rfl
      · intro k
        let fk : Fin (l.length + 2) := ⟨k.val + 2, by omega⟩
        have hne0 : fk ≠ f0 := fun h => by have hv : k.val + 2 = 0 := congrArg Fin.val h; omega
        have hne1 : fk ≠ f1 := fun h => by have hv : k.val + 2 = 1 := congrArg Fin.val h; omega
        change (y :: x :: l)[k.val + 2] = (x :: y :: l)[(Equiv.swap f0 f1 fk).val]
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        rfl
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩
    rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun i => (he₁ i).trans (he₂ (e₁ i))⟩

private lemma symList_perm
    {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    {l₁ l₂ : List L} (hp : l₁.Perm l₂) :
    symList (R := R) l₁ = symList (R := R) l₂ := by
  obtain ⟨e, he⟩ := list_perm_exists_equiv hp
  dsimp [symList, symProduct]
  have hlen : l₁.length = l₂.length := hp.length_eq
  have hfac : l₁.length.factorial = l₂.length.factorial := congrArg Nat.factorial hlen
  rw [hfac]
  congr 1
  let e' : Equiv.Perm (Fin l₂.length) := (finCongr hlen).symm.trans e
  let Φ : Equiv.Perm (Fin l₁.length) ≃ Equiv.Perm (Fin l₂.length) :=
    (Equiv.permCongr (finCongr hlen)).trans (Equiv.mulLeft e')
  refine Fintype.sum_equiv Φ _ _ (fun σ => ?_)
  refine congrArg List.prod (List.ext_get (by simp [hlen]) (fun i h1 h2 => ?_))
  simp only [List.get_eq_getElem, List.getElem_ofFn, Φ, e']
  have h1' : i < l₁.length := by simpa using h1
  have := he (σ ⟨i, h1'⟩)
  simpa using congrArg (UniversalEnvelopingAlgebra.ι R) this

private lemma list_ofFn_prod_add_at {A : Type*} [Ring A] {n : ℕ}
    (f : Fin n → A) (k : Fin n) (a b : A) :
    (List.ofFn (Function.update f k (a + b))).prod =
      (List.ofFn (Function.update f k a)).prod + (List.ofFn (Function.update f k b)).prod := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
      List.prod_cons, List.prod_cons, List.prod_cons]
    refine Fin.cases ?_ ?_ k
    · simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _), add_mul]
    · intro k'
      simp only [Function.update_of_ne (Fin.succ_ne_zero k').symm]
      have hupd : ∀ c : A, (fun i : Fin n => Function.update f k'.succ c i.succ) =
          Function.update (fun i : Fin n => f i.succ) k' c := by
        intro c; funext i
        by_cases h : i = k'
        · subst h; simp
        · simp [h, Fin.succ_injective _ |>.ne h]
      rw [hupd (a + b), hupd a, hupd b, ih (fun i => f i.succ) k', mul_add]

private lemma list_ofFn_prod_smul_at {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ}
    (f : Fin n → A) (k : Fin n) (r : R) (a : A) :
    (List.ofFn (Function.update f k (r • a))).prod =
      r • (List.ofFn (Function.update f k a)).prod := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    refine Fin.cases ?_ ?_ k
    · simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _), smul_mul_assoc]
    · intro k'
      simp only [Function.update_of_ne (Fin.succ_ne_zero k').symm]
      have hupd : ∀ c : A, (fun i : Fin n => Function.update f k'.succ c i.succ) =
          Function.update (fun i : Fin n => f i.succ) k' c := by
        intro c; funext i
        by_cases h : i = k'
        · subst h; simp
        · simp [h, Fin.succ_injective _ |>.ne h]
      rw [hupd (r • a), hupd a, ih (fun i => f i.succ) k', mul_smul_comm]

private lemma symList_cons_add
    {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (x y : L) (l : List L) :
    symList (R := R) ((x + y) :: l) = symList (R := R) (x :: l) + symList (R := R) (y :: l) := by
  dsimp [symList, symProduct]
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  let k : Fin (l.length + 1) := σ.symm 0
  let f : Fin (l.length + 1) → UniversalEnvelopingAlgebra R L :=
    fun i => UniversalEnvelopingAlgebra.ι R (x :: l)[(σ i).val]
  have h1 : (fun i => UniversalEnvelopingAlgebra.ι R ((x + y) :: l)[(σ i).val]) =
      Function.update f k (UniversalEnvelopingAlgebra.ι R x + UniversalEnvelopingAlgebra.ι R y) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [k, map_add]
    · have hne : σ i ≠ 0 := fun h => hi (by dsimp [k]; rw [← h, Equiv.symm_apply_apply])
      rw [Function.update_of_ne hi]
      dsimp [f]
      cases hσ : σ i using Fin.cases with
      | zero => exact absurd hσ hne
      | succ j => simp
  have h2 : (fun i => UniversalEnvelopingAlgebra.ι R (x :: l)[(σ i).val]) =
      Function.update f k (UniversalEnvelopingAlgebra.ι R x) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [k]
    · rw [Function.update_of_ne hi]
  have h3 : (fun i => UniversalEnvelopingAlgebra.ι R (y :: l)[(σ i).val]) =
      Function.update f k (UniversalEnvelopingAlgebra.ι R y) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [k]
    · have hne : σ i ≠ 0 := fun h => hi (by dsimp [k]; rw [← h, Equiv.symm_apply_apply])
      rw [Function.update_of_ne hi]
      dsimp [f]
      cases hσ : σ i using Fin.cases with
      | zero => exact absurd hσ hne
      | succ j => simp
  rw [h1, h2, h3]
  exact list_ofFn_prod_add_at f k _ _

private lemma symList_cons_smul
    {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (r : R) (x : L) (l : List L) :
    symList (R := R) ((r • x) :: l) = r • symList (R := R) (x :: l) := by
  dsimp [symList, symProduct]
  have hcomm : r • (algebraMap ℚ R ((l.length + 1).factorial : ℚ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin (l.length + 1)),
        (List.ofFn (fun i : Fin (l.length + 1) =>
          UniversalEnvelopingAlgebra.ι R (x :: l)[(σ i).val])).prod) =
      algebraMap ℚ R ((l.length + 1).factorial : ℚ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin (l.length + 1)),
        r • (List.ofFn (fun i : Fin (l.length + 1) =>
          UniversalEnvelopingAlgebra.ι R (x :: l)[(σ i).val])).prod := by
    rw [smul_smul, mul_comm r, ← smul_smul, Finset.smul_sum]
  rw [hcomm]
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  let k : Fin (l.length + 1) := σ.symm 0
  let f : Fin (l.length + 1) → UniversalEnvelopingAlgebra R L :=
    fun i => UniversalEnvelopingAlgebra.ι R (x :: l)[(σ i).val]
  have h1 : (fun i => UniversalEnvelopingAlgebra.ι R ((r • x) :: l)[(σ i).val]) =
      Function.update f k (r • UniversalEnvelopingAlgebra.ι R x) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [k, map_smul]
    · have hne : σ i ≠ 0 := fun h => hi (by dsimp [k]; rw [← h, Equiv.symm_apply_apply])
      rw [Function.update_of_ne hi]
      dsimp [f]
      cases hσ : σ i using Fin.cases with
      | zero => exact absurd hσ hne
      | succ j => simp
  have h2 : (fun i => UniversalEnvelopingAlgebra.ι R (x :: l)[(σ i).val]) =
      Function.update f k (UniversalEnvelopingAlgebra.ι R x) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [k]
    · rw [Function.update_of_ne hi]
  rw [h1, h2]
  exact list_ofFn_prod_smul_at f k r _

private noncomputable def symMultiset
    {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (s : Multiset L) : UniversalEnvelopingAlgebra R L :=
  Quot.liftOn s (symList (R := R)) (fun _ _ hp => symList_perm hp)

private lemma symMultiset_cons_add
    {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (x y : L) (s : Multiset L) :
    symMultiset (R := R) ((x + y) ::ₘ s) =
      symMultiset (R := R) (x ::ₘ s) + symMultiset (R := R) (y ::ₘ s) := by
  induction s using Quot.inductionOn with
  | h l => exact symList_cons_add x y l

private lemma symMultiset_cons_smul
    {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (r : R) (x : L) (s : Multiset L) :
    symMultiset (R := R) ((r • x) ::ₘ s) = r • symMultiset (R := R) (x ::ₘ s) := by
  induction s using Quot.inductionOn with
  | h l => exact symList_cons_smul r x l

end Helpers

section PBWSymConstruction

private noncomputable def symMv
    (R L : Type*) [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L] :
    MvPolynomial L R →ₗ[R] UniversalEnvelopingAlgebra R L where
  toFun p := ∑ m ∈ p.support, MvPolynomial.coeff m p • symMultiset (R := R) m.toMultiset
  map_add' p q := by
    classical
    have hsub : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
    rw [Finset.sum_subset hsub (fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul])]
    rw [Finset.sum_subset (Finset.subset_union_left (s₁ := p.support) (s₂ := q.support)) (fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul])]
    rw [Finset.sum_subset (Finset.subset_union_right (s₁ := p.support) (s₂ := q.support)) (fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul])]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [MvPolynomial.coeff_add, add_smul]
  map_smul' c p := by
    classical
    simp only [RingHom.id_apply]
    have hsub : (c • p).support ⊆ p.support := by
      intro m hm
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0
      apply hm
      rw [MvPolynomial.coeff_smul, h0, smul_zero]
    rw [Finset.sum_subset hsub (fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul])]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

private lemma symMv_monomial
    (R L : Type*) [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (m : L →₀ ℕ) (r : R) :
    symMv R L (MvPolynomial.monomial m r) = r • symMultiset (R := R) m.toMultiset := by
  classical
  dsimp [symMv]
  by_cases hr : r = 0
  · subst hr; simp
  · rw [MvPolynomial.support_monomial, if_neg hr, Finset.sum_singleton, MvPolynomial.coeff_monomial,
      if_pos rfl]

private noncomputable def linRelIdeal (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L] :
    Ideal (MvPolynomial L R) :=
  Ideal.span
    ({p : MvPolynomial L R | ∃ x y : L,
        p = MvPolynomial.X (x + y) - MvPolynomial.X x - MvPolynomial.X y} ∪
     {p : MvPolynomial L R | ∃ (r : R) (x : L),
        p = MvPolynomial.X (r • x) - MvPolynomial.C r * MvPolynomial.X x})

private noncomputable def linQuotMap (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L] :
    L →ₗ[R] (MvPolynomial L R) ⧸ linRelIdeal R L where
  toFun x := Ideal.Quotient.mk (linRelIdeal R L) (MvPolynomial.X x)
  map_add' x y := by
    rw [← map_add, Ideal.Quotient.eq]
    have hmem : MvPolynomial.X (x + y) - MvPolynomial.X x - MvPolynomial.X y ∈ linRelIdeal R L :=
      Ideal.subset_span (Or.inl ⟨x, y, rfl⟩)
    have hEq : (MvPolynomial.X (x + y) : MvPolynomial L R) - (MvPolynomial.X x + MvPolynomial.X y) =
        MvPolynomial.X (x + y) - MvPolynomial.X x - MvPolynomial.X y := by ring
    rwa [hEq]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    have hsmul : r • (Ideal.Quotient.mk (linRelIdeal R L) (MvPolynomial.X x : MvPolynomial L R)) =
        Ideal.Quotient.mk (linRelIdeal R L) (MvPolynomial.C r * MvPolynomial.X x) := by
      rw [← MvPolynomial.smul_eq_C_mul]
      exact (map_smul (Ideal.Quotient.mkₐ R (linRelIdeal R L)) r (MvPolynomial.X x)).symm
    rw [hsmul, Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inr ⟨r, x, rfl⟩)

private lemma symMv_mul_gen_eq_zero
    (R L : Type*) [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (q g : MvPolynomial L R)
    (hg : g ∈ ({p : MvPolynomial L R | ∃ x y : L,
        p = MvPolynomial.X (x + y) - MvPolynomial.X x - MvPolynomial.X y} ∪
      {p : MvPolynomial L R | ∃ (r : R) (x : L),
        p = MvPolynomial.X (r • x) - MvPolynomial.C r * MvPolynomial.X x})) :
    symMv R L (q * g) = 0 := by
  induction q using MvPolynomial.induction_on' with
  | monomial m c =>
    have hmulX : ∀ z : L,
        symMv R L (MvPolynomial.monomial m c * MvPolynomial.X z) =
          c • symMultiset (R := R) (z ::ₘ m.toMultiset) := by
      intro z
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, symMv_monomial,
        map_add, Finsupp.toMultiset_single, one_smul, add_comm, Multiset.singleton_add]
    rcases hg with ⟨x, y, rfl⟩ | ⟨r, x, rfl⟩
    · rw [mul_sub, mul_sub, map_sub, map_sub, hmulX (x + y), hmulX x, hmulX y,
        symMultiset_cons_add, smul_add]
      abel
    · rw [mul_sub, map_sub, hmulX (r • x)]
      have hmulCX : MvPolynomial.monomial m c * (MvPolynomial.C r * MvPolynomial.X x) =
          MvPolynomial.monomial (m + Finsupp.single x 1) (c * r) := by
        rw [← mul_assoc, mul_comm (MvPolynomial.monomial m c) (MvPolynomial.C r),
          ← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul,
          MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, mul_comm r c]
      rw [hmulCX, symMv_monomial, map_add, Finsupp.toMultiset_single, one_smul,
        add_comm, Multiset.singleton_add, symMultiset_cons_smul, mul_smul, sub_self]
  | add q₁ q₂ h1 h2 =>
    rw [add_mul, map_add, h1, h2, add_zero]

private lemma symMv_eq_zero_of_mem
    (R L : Type*) [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    {p : MvPolynomial L R} (hp : p ∈ linRelIdeal R L) :
    symMv R L p = 0 := by
  have hall : ∀ q : MvPolynomial L R, symMv R L (q * p) = 0 := by
    refine Submodule.span_induction ?_ (fun q => by simp)
      (fun a b _ _ ha hb q => by rw [mul_add, map_add, ha q, hb q, add_zero])
      (fun a b _ hb q => by simpa [mul_assoc] using hb (q * a)) hp
    intro g hg q
    exact symMv_mul_gen_eq_zero R L q g hg
  simpa using hall 1

private noncomputable def symQuot
    (R L : Type*) [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L] :
    ((MvPolynomial L R) ⧸ linRelIdeal R L) →ₗ[R] UniversalEnvelopingAlgebra R L where
  toFun x := Quotient.liftOn' x (symMv R L) (fun a b hab => by
    have hsub : a - b ∈ linRelIdeal R L := (Submodule.quotientRel_def (linRelIdeal R L)).mp hab
    have hz := symMv_eq_zero_of_mem R L hsub
    rw [map_sub, sub_eq_zero] at hz
    exact hz)
  map_add' x y := by
    induction x using Quotient.inductionOn' with | h a =>
    induction y using Quotient.inductionOn' with | h b =>
    exact map_add (symMv R L) a b
  map_smul' r x := by
    induction x using Quotient.inductionOn' with | h a =>
    simp only [RingHom.id_apply]
    have hmk : r • Ideal.Quotient.mk (linRelIdeal R L) a =
        Ideal.Quotient.mk (linRelIdeal R L) (r • a) :=
      (map_smul (Ideal.Quotient.mkₐ R (linRelIdeal R L)) r a).symm
    change Quotient.liftOn' (r • Ideal.Quotient.mk (linRelIdeal R L) a) _ _ = _
    rw [hmk]
    exact map_smul (symMv R L) r a

private noncomputable def pbwSym
    (R L : Type*) [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L] :
    SymmetricAlgebra R L →ₗ[R] UniversalEnvelopingAlgebra R L :=
  (symQuot R L).comp (SymmetricAlgebra.lift (linQuotMap R L)).toLinearMap

private lemma pbwSym_prod
    (R L : Type*) [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    {n : ℕ} (y : Fin n → L) :
    pbwSym R L (∏ i : Fin n, SymmetricAlgebra.ι R L (y i)) = symProduct (R := R) y := by
  change symQuot R L (SymmetricAlgebra.lift (linQuotMap R L) (∏ i : Fin n, SymmetricAlgebra.ι R L (y i))) = _
  rw [map_prod]
  have h1 : ∀ i : Fin n,
      SymmetricAlgebra.lift (linQuotMap R L) (SymmetricAlgebra.ι R L (y i)) =
        Ideal.Quotient.mk (linRelIdeal R L) (MvPolynomial.X (y i)) := by
    intro i
    rw [SymmetricAlgebra.lift_ι_apply]
    rfl
  simp_rw [h1, ← map_prod]
  change symMv R L (∏ i : Fin n, MvPolynomial.X (y i)) = symProduct (R := R) y
  have hprod : (∏ i : Fin n, (MvPolynomial.X (y i) : MvPolynomial L R)) =
      MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (y i) 1) 1 := by
    have haux : ∀ (s : Finset (Fin n)),
        (∏ i ∈ s, (MvPolynomial.X (y i) : MvPolynomial L R)) =
          MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (y i) 1) 1 := by
      classical
      intro s
      induction s using Finset.induction with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul, one_mul]
    exact haux Finset.univ
  rw [hprod, symMv_monomial, one_smul]
  have hms : (∑ i : Fin n, Finsupp.single (y i) 1).toMultiset = (List.ofFn y : Multiset L) := by
    rw [map_sum]
    have hsingle : ∀ i : Fin n, (Finsupp.single (y i) 1).toMultiset = {y i} := by
      intro i; simp [Finsupp.toMultiset_single]
    simp_rw [hsingle]
    rw [Finset.sum_eq_multiset_sum]
    change (Multiset.map ((fun a : L => ({a} : Multiset L)) ∘ y) Finset.univ.val).sum = _
    rw [← Multiset.map_map, Multiset.sum_map_singleton]
    rw [show (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) from rfl,
      Multiset.map_coe, ← List.ofFn_eq_map]
  rw [hms]
  exact symList_ofFn y

private lemma pbwSym_one
    (R L : Type*) [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L] :
    pbwSym R L 1 = 1 := by
  have h := pbwSym_prod R L (n := 0) Fin.elim0
  simpa [symProduct] using h

private lemma pbwSym_ι
    (R L : Type*) [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L] (x : L) :
    pbwSym R L (SymmetricAlgebra.ι R L x) = UniversalEnvelopingAlgebra.ι R x := by
  have h := pbwSym_prod R L (n := 1) (fun _ => x)
  simpa [symProduct] using h

private lemma pbwSym_unique
    (R L : Type*) [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (f g : SymmetricAlgebra R L →ₗ[R] UniversalEnvelopingAlgebra R L)
    (hf : ∀ {n : ℕ} (y : Fin n → L),
      f (∏ i : Fin n, SymmetricAlgebra.ι R L (y i)) = symProduct (R := R) y)
    (hg : ∀ {n : ℕ} (y : Fin n → L),
      g (∏ i : Fin n, SymmetricAlgebra.ι R L (y i)) = symProduct (R := R) y) :
    f = g := by
  let S : Submodule R (SymmetricAlgebra R L) :=
    Submodule.span R {a | ∃ (n : ℕ) (y : Fin n → L), a = ∏ i : Fin n, SymmetricAlgebra.ι R L (y i)}
  have hmul_mon : ∀ (a : SymmetricAlgebra R L), a ∈ S →
      ∀ {n : ℕ} (y : Fin n → L), a * (∏ i : Fin n, SymmetricAlgebra.ι R L (y i)) ∈ S := by
    intro a ha
    refine Submodule.span_induction
      (p := fun a _ => ∀ {n : ℕ} (y : Fin n → L), a * (∏ i : Fin n, SymmetricAlgebra.ι R L (y i)) ∈ S)
      ?_ (fun {n} y => by simp)
      (fun u v _ _ hu hv {n} y => by rw [add_mul]; exact Submodule.add_mem S (hu y) (hv y))
      (fun r u _ hu {n} y => by rw [smul_mul_assoc]; exact Submodule.smul_mem S r (hu y)) ha
    rintro _ ⟨m, z, rfl⟩ n y
    refine Submodule.subset_span ⟨m + n, Fin.append z y, ?_⟩
    rw [← (finSumFinEquiv (m := m) (n := n)).prod_comp, Fintype.prod_sum_type]
    congr 1 <;> refine Finset.prod_congr rfl (fun i _ => ?_)
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  have hmul : ∀ a b : SymmetricAlgebra R L, a ∈ S → b ∈ S → a * b ∈ S := by
    intro a b ha hb
    refine Submodule.span_induction
      (p := fun b _ => a * b ∈ S)
      ?_ (by simp)
      (fun u v _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem S hu hv)
      (fun r u _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem S r hu) hb
    rintro _ ⟨n, y, rfl⟩
    exact hmul_mon a ha y
  have htop : ∀ a : SymmetricAlgebra R L, a ∈ S := by
    intro a
    induction a using SymmetricAlgebra.induction with
    | algebraMap r =>
      have h0 : algebraMap R (SymmetricAlgebra R L) r =
          r • (∏ i : Fin 0, SymmetricAlgebra.ι R L (Fin.elim0 i)) := by
        simp [Algebra.algebraMap_eq_smul_one]
      rw [h0]
      exact Submodule.smul_mem S r (Submodule.subset_span ⟨0, Fin.elim0, rfl⟩)
    | ι x =>
      refine Submodule.subset_span ⟨1, fun _ => x, ?_⟩
      simp
    | mul a b ha hb => exact hmul a b ha hb
    | add a b ha hb => exact Submodule.add_mem S ha hb
  ext a
  refine Submodule.span_induction
    (p := fun a _ => f a = g a)
    ?_ (by simp)
    (fun u v _ _ hu hv => by rw [map_add, map_add, hu, hv])
    (fun r u _ hu => by rw [map_smul, map_smul, hu]) (htop a)
  rintro _ ⟨n, y, rfl⟩
  rw [hf y, hg y]

end PBWSymConstruction


section BernoulliFormula

private noncomputable def maskList {α : Type*} : ∀ {n : ℕ}, (Fin n → α) → Finset (Fin n) → List α
  | 0, _, _ => []
  | _ + 1, f, s =>
    let rest := maskList (fun i => f i.succ) (s.preimage Fin.succ (Fin.succ_injective _).injOn)
    if (0 : Fin _) ∈ s then f 0 :: rest else rest

private lemma maskList_of_lt {α : Type*} {j : ℕ} (f : Fin j → α) (r : ℕ) (hr : r ≤ j) :
    maskList f (Finset.univ.filter (fun i : Fin j => i.val < r)) = (List.ofFn f).take r := by
  induction j generalizing r with
  | zero =>
    have : r = 0 := Nat.le_zero.mp hr
    subst this; rfl
  | succ j ih =>
    cases r with
    | zero =>
      have hfilt0 : Finset.univ.filter (fun i : Fin (j + 1) => i.val < 0) = ∅ := by ext i; simp
      have hfilt0' : Finset.univ.filter (fun i : Fin j => i.val < 0) = ∅ := by ext i; simp
      simp only [maskList, hfilt0, Finset.notMem_empty, ↓reduceIte, List.take_zero]
      have hpre : (∅ : Finset (Fin (j + 1))).preimage Fin.succ (Fin.succ_injective _).injOn = ∅ := by
        ext i; simp
      rw [hpre, ← hfilt0']
      exact ih (fun i => f i.succ) 0 (Nat.zero_le _)
    | succ r =>
      simp only [maskList, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero,
        Nat.zero_lt_succ, ↓reduceIte, List.ofFn_succ, List.take_succ_cons]
      congr 1
      have hpre : (Finset.univ.filter (fun i : Fin (j + 1) => i.val < r + 1)).preimage
          Fin.succ (Fin.succ_injective _).injOn =
          Finset.univ.filter (fun i : Fin j => i.val < r) := by
        ext i; simp
      rw [hpre]
      exact ih (fun i => f i.succ) r (Nat.le_of_succ_le_succ hr)

private lemma maskList_of_ge {α : Type*} {j : ℕ} (f : Fin j → α) (r : ℕ) (hr : r ≤ j) :
    maskList f (Finset.univ.filter (fun i : Fin j => i.val < r))ᶜ = (List.ofFn f).drop r := by
  induction j generalizing r with
  | zero =>
    have : r = 0 := Nat.le_zero.mp hr
    subst this; rfl
  | succ j ih =>
    cases r with
    | zero =>
      have hfilt0 : Finset.univ.filter (fun i : Fin (j + 1) => i.val < 0) = ∅ := by ext i; simp
      have hfilt0' : Finset.univ.filter (fun i : Fin j => i.val < 0) = ∅ := by ext i; simp
      simp only [maskList, hfilt0, Finset.compl_empty, Finset.mem_univ, ↓reduceIte, List.ofFn_succ,
        List.drop_zero]
      congr 1
      have hpre : (Finset.univ : Finset (Fin (j + 1))).preimage
          Fin.succ (Fin.succ_injective _).injOn = Finset.univ := by
        ext i; simp
      rw [hpre, ← Finset.compl_empty, ← hfilt0']
      exact ih (fun i => f i.succ) 0 (Nat.zero_le _)
    | succ r =>
      simp only [maskList, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.val_zero, Nat.zero_lt_succ, not_true_eq_false, ↓reduceIte, List.ofFn_succ,
        List.drop_succ_cons]
      have hpre : (Finset.univ.filter (fun i : Fin (j + 1) => i.val < r + 1))ᶜ.preimage
          Fin.succ (Fin.succ_injective _).injOn =
          (Finset.univ.filter (fun i : Fin j => i.val < r))ᶜ := by
        ext i; simp
      rw [hpre]
      exact ih (fun i => f i.succ) r (Nat.le_of_succ_le_succ hr)

private lemma fin_orderEmb_ext_of_range_eq {k m : ℕ} {f g : Fin k ↪o Fin m}
    (hr : Set.range f = Set.range g) : f = g := by
  have hval : ∀ n : ℕ, ∀ hn : n < k, f ⟨n, hn⟩ = g ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hle : ∀ (u v : Fin k ↪o Fin m), Set.range u = Set.range v →
          (∀ t < n, ∀ ht : t < k, u ⟨t, ht⟩ = v ⟨t, ht⟩) →
          v ⟨n, hn⟩ ≤ u ⟨n, hn⟩ := by
        intro u v huv hlt
        have hmem : u ⟨n, hn⟩ ∈ Set.range v := by rw [← huv]; exact ⟨⟨n, hn⟩, rfl⟩
        rcases hmem with ⟨b, hb⟩
        have hge : n ≤ b.val := by
          by_contra hbn
          push Not at hbn
          have heq : u b = v b := hlt b.val hbn b.isLt
          rw [← heq] at hb
          have := u.injective hb
          have := congrArg Fin.val this
          dsimp at this; omega
        rw [← hb]
        exact v.monotone hge
      exact le_antisymm
        (hle g f hr.symm (fun t ht htk => (ih t ht htk).symm))
        (hle f g hr (fun t ht htk => ih t ht htk))
  ext i
  exact congrArg Fin.val (hval i.val i.isLt)

private lemma maskList_comp_orderEmb {α : Type*} {j : ℕ} (f : Fin j → α) (s : Finset (Fin j)) :
    maskList f s = List.ofFn (fun i : Fin s.card => f (s.orderEmbOfFin rfl i)) := by
  induction j with
  | zero =>
    have hs : s.card = 0 := by simp [Finset.eq_empty_of_isEmpty s]
    refine List.ext_get (by simp [maskList, hs]) (fun i h1 _ => by simp [maskList] at h1)
  | succ j ih =>
    let s' : Finset (Fin j) := s.preimage Fin.succ (Fin.succ_injective _).injOn
    have hih := ih (fun i => f i.succ) s'
    by_cases h0 : (0 : Fin (j + 1)) ∈ s
    · have hcard : s.card = s'.card + 1 := by
        have hbij : s.erase 0 = s'.image Fin.succ := by
          ext x
          refine Fin.cases ?_ ?_ x
          · simp
          · intro k; simp [s']
        have h1 : (s.erase 0).card = s'.card := by
          rw [hbij, Finset.card_image_of_injective _ (Fin.succ_injective _)]
        have h2 := Finset.card_erase_add_one h0
        omega
      simp only [maskList, h0, ↓reduceIte]
      change f 0 :: maskList (fun i => f i.succ) s' = _
      rw [hih]
      refine List.ext_get (by simp [hcard]) (fun i h1 h2 => ?_)
      cases i with
      | zero =>
        have hmin : s.orderEmbOfFin rfl ⟨0, by omega⟩ = 0 := by
          have hmem : s.orderEmbOfFin rfl ⟨0, by omega⟩ ∈ s := Finset.orderEmbOfFin_mem s rfl _
          have hle : s.orderEmbOfFin rfl ⟨0, by omega⟩ ≤ 0 := by
            have h0mem : (0 : Fin (j + 1)) ∈ s := h0
            obtain ⟨idx, hidx⟩ : ∃ idx : Fin s.card, s.orderEmbOfFin rfl idx = 0 := by
              have hmem_range : (0 : Fin (j + 1)) ∈ Set.range (s.orderEmbOfFin rfl) := by
                rw [Finset.range_orderEmbOfFin]; exact h0mem
              exact hmem_range
            rw [← hidx]
            exact (s.orderEmbOfFin rfl).monotone (Nat.zero_le idx.val)
          exact le_antisymm hle (Fin.zero_le _)
        simp [hmin]
      | succ i =>
        have hi_lt : i < s'.card := by simp at h1; omega
        have hstep : s.orderEmbOfFin rfl ⟨i + 1, by omega⟩ =
            (s'.orderEmbOfFin rfl ⟨i, hi_lt⟩).succ := by
          have hbij : s = insert 0 (s'.image Fin.succ) := by
            ext x
            refine Fin.cases ?_ ?_ x
            · simp [h0]
            · intro k; simp [s']
          -- Unique order isomorphism between `Fin s.card` and `s`
          let g : Fin s.card ↪o Fin (j + 1) :=
            { toFun := fun k =>
                if hk : k.val = 0 then 0 else (s'.orderEmbOfFin rfl ⟨k.val - 1, by omega⟩).succ
              inj' := fun a b hab => by
                dsimp at hab
                split_ifs at hab with ha hb hb
                · ext; omega
                · exact absurd hab (Fin.succ_ne_zero _).symm
                · exact absurd hab (Fin.succ_ne_zero _)
                · have h1 := Fin.succ_injective _ hab
                  have h2 := (s'.orderEmbOfFin rfl).injective h1
                  have h3 : a.val - 1 = b.val - 1 := congrArg Fin.val h2
                  ext; omega
              map_rel_iff' := fun {a b} => by
                change (if hk : a.val = 0 then 0 else (s'.orderEmbOfFin rfl ⟨a.val - 1, by omega⟩).succ) ≤
                    (if hk : b.val = 0 then 0 else (s'.orderEmbOfFin rfl ⟨b.val - 1, by omega⟩).succ) ↔ a ≤ b
                split_ifs with ha hb hb
                · simp [Fin.le_def, ha, hb]
                · simp [Fin.le_def, ha]
                · constructor
                  · intro hle; exfalso; exact Nat.not_succ_le_zero _ hle
                  · intro hle; exfalso; have : a.val ≤ b.val := hle; omega
                · rw [Fin.succ_le_succ_iff, OrderEmbedding.le_iff_le]
                  simp only [Fin.le_def]
                  omega }
          have hrange : Set.range g = (s : Set (Fin (j + 1))) := by
            ext x
            rw [Finset.mem_coe, show x ∈ s ↔ x ∈ insert 0 (s'.image Fin.succ) from by rw [hbij],
              Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro ⟨k, rfl⟩
              change (if hk : k.val = 0 then 0 else (s'.orderEmbOfFin rfl ⟨k.val - 1, by omega⟩).succ) = 0 ∨
                ∃ a ∈ s', a.succ = (if hk : k.val = 0 then 0 else (s'.orderEmbOfFin rfl ⟨k.val - 1, by omega⟩).succ)
              split_ifs with hk
              · exact Or.inl rfl
              · exact Or.inr ⟨s'.orderEmbOfFin rfl ⟨k.val - 1, by omega⟩,
                  Finset.orderEmbOfFin_mem s' rfl _, rfl⟩
            · rintro (rfl | ⟨y, hy, rfl⟩)
              · exact ⟨⟨0, by omega⟩, by simp [g]⟩
              · have hyr : y ∈ Set.range (s'.orderEmbOfFin rfl) := by
                  rw [Finset.range_orderEmbOfFin]; exact hy
                rcases hyr with ⟨idx, rfl⟩
                refine ⟨⟨idx.val + 1, by omega⟩, ?_⟩
                simp [g]
          have huniq : g = s.orderEmbOfFin rfl :=
            fin_orderEmb_ext_of_range_eq (by rw [hrange, Finset.range_orderEmbOfFin])
          have := congrArg (fun e : Fin s.card ↪o Fin (j + 1) => e ⟨i + 1, by omega⟩) huniq
          simpa [g] using this.symm
        simp [hstep]
    · have hcard : s.card = s'.card := by
        have hbij : s = s'.image Fin.succ := by
          ext x
          refine Fin.cases ?_ ?_ x
          · simp [h0]
          · intro k; simp [s']
        rw [hbij, Finset.card_image_of_injective _ (Fin.succ_injective _)]
      simp only [maskList, h0, ↓reduceIte]
      change maskList (fun i => f i.succ) s' = _
      rw [hih]
      refine List.ext_get (by simp [hcard]) (fun i h1 h2 => ?_)
      have hi_lt : i < s'.card := by simp at h1; exact h1
      have hstep : s.orderEmbOfFin rfl ⟨i, by omega⟩ =
          (s'.orderEmbOfFin rfl ⟨i, hi_lt⟩).succ := by
        let g : Fin s.card ↪o Fin (j + 1) :=
          { toFun := fun k => (s'.orderEmbOfFin rfl ⟨k.val, by omega⟩).succ
            inj' := fun a b hab => by
              have h1 := (s'.orderEmbOfFin rfl).injective (Fin.succ_injective _ hab)
              have hval : a.val = b.val := congrArg (fun z : Fin s'.card => z.val) h1
              exact Fin.ext hval
            map_rel_iff' := fun {a b} => by
              change (s'.orderEmbOfFin rfl ⟨a.val, by omega⟩).succ ≤
                (s'.orderEmbOfFin rfl ⟨b.val, by omega⟩).succ ↔ a ≤ b
              rw [Fin.succ_le_succ_iff, OrderEmbedding.le_iff_le]
              rfl }
        have hrange : Set.range g = (s : Set (Fin (j + 1))) := by
          ext x
          have hbij : s = s'.image Fin.succ := by
            ext z
            refine Fin.cases ?_ ?_ z
            · simp [h0]
            · intro k; simp [s']
          rw [Finset.mem_coe, show x ∈ s ↔ x ∈ s'.image Fin.succ from by rw [hbij], Finset.mem_image]
          constructor
          · rintro ⟨k, rfl⟩
            exact ⟨_, Finset.orderEmbOfFin_mem s' rfl _, rfl⟩
          · rintro ⟨y, hy, rfl⟩
            have hyr : y ∈ Set.range (s'.orderEmbOfFin rfl) := by
              rw [Finset.range_orderEmbOfFin]; exact hy
            rcases hyr with ⟨idx, rfl⟩
            exact ⟨⟨idx.val, by omega⟩, rfl⟩
        have huniq : g = s.orderEmbOfFin rfl :=
          fin_orderEmb_ext_of_range_eq (by rw [hrange, Finset.range_orderEmbOfFin])
        have := congrArg (fun e : Fin s.card ↪o Fin (j + 1) => e ⟨i, by omega⟩) huniq
        change (s'.orderEmbOfFin rfl ⟨i, hi_lt⟩).succ = s.orderEmbOfFin rfl ⟨i, by omega⟩ at this
        exact this.symm
      simp [hstep]

private lemma uProd_mul_ι
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {j : ℕ} (f : Fin j → L) (x : L) :
    uProd (R := R) (List.ofFn f) * UniversalEnvelopingAlgebra.ι R x =
      ∑ s : Finset (Fin j),
        UniversalEnvelopingAlgebra.ι R (iterAd (maskList f s) x) *
          uProd (R := R) (maskList f sᶜ) := by
  induction j with
  | zero =>
    simp [maskList, iterAd]
  | succ j ih =>
    rw [List.ofFn_succ, uProd_cons, mul_assoc, ih (fun i => f i.succ), Finset.mul_sum]
    have hsplit : ∀ s' : Finset (Fin j),
        UniversalEnvelopingAlgebra.ι R (f 0) *
          (UniversalEnvelopingAlgebra.ι R (iterAd (maskList (fun i => f i.succ) s') x) *
            uProd (R := R) (maskList (fun i => f i.succ) s'ᶜ)) =
        UniversalEnvelopingAlgebra.ι R (iterAd (maskList (fun i => f i.succ) s') x) *
          (UniversalEnvelopingAlgebra.ι R (f 0) *
            uProd (R := R) (maskList (fun i => f i.succ) s'ᶜ)) +
        UniversalEnvelopingAlgebra.ι R ⁅f 0, iterAd (maskList (fun i => f i.succ) s') x⁆ *
          uProd (R := R) (maskList (fun i => f i.succ) s'ᶜ) := by
      intro s'
      rw [← mul_assoc, lie_ι_mul (f 0), add_mul, mul_assoc]
    simp_rw [hsplit, Finset.sum_add_distrib]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Finset (Fin (j + 1)) => (0 : Fin (j + 1)) ∉ s)]
    congr 1
    · refine Finset.sum_bij (fun s _ => s.preimage Fin.succ (Fin.succ_injective _).injOn)
        (fun _ _ => Finset.mem_univ _)
        (fun s₁ h₁ s₂ h₂ heq => by
          have h10 : (0 : Fin (j + 1)) ∉ s₁ := (Finset.mem_filter.mp h₁).2
          have h20 : (0 : Fin (j + 1)) ∉ s₂ := (Finset.mem_filter.mp h₂).2
          ext z
          refine Fin.cases ?_ ?_ z
          · simp [h10, h20]
          · intro k
            have := Finset.ext_iff.mp heq k
            simpa using this)
        (fun s' _ => ⟨s'.image Fin.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
          by ext k; simp⟩)
        (fun s hs => by
          have h0 : (0 : Fin (j + 1)) ∉ s := (Finset.mem_filter.mp hs).2
          have hpre_c : sᶜ.preimage Fin.succ (Fin.succ_injective _).injOn =
              (s.preimage Fin.succ (Fin.succ_injective _).injOn)ᶜ := by
            ext k; simp
          simp [maskList, h0, hpre_c])
    · refine Finset.sum_bij (fun s _ => s.preimage Fin.succ (Fin.succ_injective _).injOn)
        (fun _ _ => Finset.mem_univ _)
        (fun s₁ h₁ s₂ h₂ heq => by
          have h10 : (0 : Fin (j + 1)) ∈ s₁ := not_not.mp (Finset.mem_filter.mp h₁).2
          have h20 : (0 : Fin (j + 1)) ∈ s₂ := not_not.mp (Finset.mem_filter.mp h₂).2
          ext z
          refine Fin.cases ?_ ?_ z
          · simp [h10, h20]
          · intro k
            have := Finset.ext_iff.mp heq k
            simpa using this)
        (fun s' _ => ⟨insert 0 (s'.image Fin.succ),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
          by ext k; simp⟩)
        (fun s hs => by
          have h0 : (0 : Fin (j + 1)) ∈ s := not_not.mp (Finset.mem_filter.mp hs).2
          have hpre_c : sᶜ.preimage Fin.succ (Fin.succ_injective _).injOn =
              (s.preimage Fin.succ (Fin.succ_injective _).injOn)ᶜ := by
            ext k; simp
          simp [maskList, h0, iterAd, hpre_c])

private lemma sum_perm_maskList_eq
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {n j r : ℕ} (hj : j ≤ n) (y : Fin n → L) (x : L)
    (s : Finset (Fin j)) (hs : s.card = r) :
    (∑ σ : Equiv.Perm (Fin n),
      UniversalEnvelopingAlgebra.ι R
          (iterAd (maskList (fun i : Fin j => y (σ ⟨i.val, by omega⟩)) s) x) *
        (uProd (R := R) (maskList (fun i : Fin j => y (σ ⟨i.val, by omega⟩)) sᶜ) *
          uProd (R := R) ((List.ofFn (fun i : Fin n => y (σ i))).drop j))) =
    ∑ σ : Equiv.Perm (Fin n),
      UniversalEnvelopingAlgebra.ι R
          (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take r) x) *
        uProd (R := R) ((List.ofFn (fun i : Fin n => y (σ i))).drop r) := by
  have hrj : r ≤ j := by
    rw [← hs]; exact le_trans (Finset.card_le_univ s) (by simp)
  have hsc : sᶜ.card = j - r := by
    rw [Finset.card_compl, Fintype.card_fin, hs]
  -- Define bijection `τ : Fin n ≃ Fin n` placing `s` at `0..r-1`, `sᶜ` at `r..j-1`, and fixing `≥ j`
  let τFun : Fin n → Fin n := fun i =>
    if h1 : i.val < r then
      ⟨(s.orderEmbOfFin hs ⟨i.val, h1⟩).val, by omega⟩
    else if h2 : i.val < j then
      ⟨(sᶜ.orderEmbOfFin hsc ⟨i.val - r, by omega⟩).val, by omega⟩
    else i
  have hτ_inj : Function.Injective τFun := by
    intro a b hab
    dsimp [τFun] at hab
    by_cases ha1 : a.val < r
    · by_cases hb1 : b.val < r
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        have hval := congrArg Fin.val hab
        dsimp at hval
        have heq : s.orderEmbOfFin hs ⟨a.val, ha1⟩ = s.orderEmbOfFin hs ⟨b.val, hb1⟩ := Fin.ext hval
        have h1 : a.val = b.val := congrArg (fun z : Fin r => z.val) ((s.orderEmbOfFin hs).injective heq)
        exact Fin.ext h1
      · by_cases hb2 : b.val < j
        · simp only [ha1, hb1, hb2, ↓reduceDIte] at hab
          have hval := congrArg Fin.val hab
          dsimp at hval
          have heq : s.orderEmbOfFin hs ⟨a.val, ha1⟩ = sᶜ.orderEmbOfFin hsc ⟨b.val - r, by omega⟩ :=
            Fin.ext hval
          have hmem1 : s.orderEmbOfFin hs ⟨a.val, ha1⟩ ∈ s := Finset.orderEmbOfFin_mem s hs _
          have hmem2 : sᶜ.orderEmbOfFin hsc ⟨b.val - r, by omega⟩ ∈ sᶜ := Finset.orderEmbOfFin_mem sᶜ hsc _
          rw [← heq, Finset.mem_compl] at hmem2
          exact absurd hmem1 hmem2
        · simp only [ha1, hb1, hb2, ↓reduceDIte] at hab
          have hval := congrArg Fin.val hab
          dsimp at hval
          have := (s.orderEmbOfFin hs ⟨a.val, ha1⟩).isLt
          omega
    · by_cases ha2 : a.val < j
      · by_cases hb1 : b.val < r
        · simp only [ha1, ha2, hb1, ↓reduceDIte] at hab
          have hval := congrArg Fin.val hab
          dsimp at hval
          have heq : sᶜ.orderEmbOfFin hsc ⟨a.val - r, by omega⟩ = s.orderEmbOfFin hs ⟨b.val, hb1⟩ :=
            Fin.ext hval
          have hmem1 : sᶜ.orderEmbOfFin hsc ⟨a.val - r, by omega⟩ ∈ sᶜ := Finset.orderEmbOfFin_mem sᶜ hsc _
          have hmem2 : s.orderEmbOfFin hs ⟨b.val, hb1⟩ ∈ s := Finset.orderEmbOfFin_mem s hs _
          rw [heq, Finset.mem_compl] at hmem1
          exact absurd hmem2 hmem1
        · by_cases hb2 : b.val < j
          · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte] at hab
            have hval := congrArg Fin.val hab
            dsimp at hval
            have heq : sᶜ.orderEmbOfFin hsc ⟨a.val - r, by omega⟩ =
                sᶜ.orderEmbOfFin hsc ⟨b.val - r, by omega⟩ := Fin.ext hval
            have := congrArg Fin.val ((sᶜ.orderEmbOfFin hsc).injective heq)
            dsimp at this
            exact Fin.ext (by omega)
          · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte] at hab
            have hval := congrArg Fin.val hab
            dsimp at hval
            have := (sᶜ.orderEmbOfFin hsc ⟨a.val - r, by omega⟩).isLt
            omega
      · by_cases hb1 : b.val < r
        · simp only [ha1, ha2, hb1, ↓reduceDIte] at hab
          have hval := congrArg Fin.val hab
          dsimp at hval
          have := (s.orderEmbOfFin hs ⟨b.val, hb1⟩).isLt
          omega
        · by_cases hb2 : b.val < j
          · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte] at hab
            have hval := congrArg Fin.val hab
            dsimp at hval
            have := (sᶜ.orderEmbOfFin hsc ⟨b.val - r, by omega⟩).isLt
            omega
          · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte] at hab
            exact hab
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun σ => ?_)
  have h1 : maskList (fun i : Fin j => y (σ ⟨i.val, by omega⟩)) s =
      (List.ofFn (fun i : Fin n => y ((σ * τ) i))).take r := by
    rw [maskList_comp_orderEmb]
    refine List.ext_get (by simp [hs]; omega) (fun i hi1 hi2 => ?_)
    simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_take, Equiv.Perm.mul_apply]
    have hir : i < r := by simp [hs] at hi1; exact hi1
    have hτi : τ ⟨i, by omega⟩ = ⟨(s.orderEmbOfFin hs ⟨i, hir⟩).val, by omega⟩ := by
      simp [τ, τFun, hir]
    rw [hτi]
    congr 1
  have h2 : maskList (fun i : Fin j => y (σ ⟨i.val, by omega⟩)) sᶜ ++
      (List.ofFn (fun i : Fin n => y (σ i))).drop j =
      (List.ofFn (fun i : Fin n => y ((σ * τ) i))).drop r := by
    rw [maskList_comp_orderEmb]
    refine List.ext_get (by simp [hsc]; omega) (fun i hi1 hi2 => ?_)
    simp only [List.get_eq_getElem, List.getElem_drop, List.getElem_ofFn, Equiv.Perm.mul_apply]
    by_cases hij : i < j - r
    · have hlt : i < (List.ofFn (fun k : Fin sᶜ.card =>
          y (σ ⟨(sᶜ.orderEmbOfFin rfl k).val, by omega⟩))).length := by
        simp [hsc, hij]
      rw [List.getElem_append_left hlt]
      simp only [List.getElem_ofFn]
      have hτi : τ ⟨r + i, by omega⟩ = ⟨(sᶜ.orderEmbOfFin hsc ⟨i, hij⟩).val, by omega⟩ := by
        have hnr : ¬(r + i < r) := by omega
        have hltj : r + i < j := by omega
        have hsub : r + i - r = i := by omega
        simp [τ, τFun, hnr, hltj, hsub]
      rw [hτi]
      congr 1
    · have hge : (List.ofFn (fun k : Fin sᶜ.card =>
          y (σ ⟨(sᶜ.orderEmbOfFin rfl k).val, by omega⟩))).length ≤ i := by
        simp [hsc]; omega
      rw [List.getElem_append_right hge]
      simp only [List.length_ofFn, hsc, List.getElem_drop, List.getElem_ofFn]
      have hi_lt : i < n - r := by simp at hi2; exact hi2
      have hτi : τ ⟨r + i, by omega⟩ = ⟨j + (i - (j - r)), by omega⟩ := by
        have hnr : ¬(r + i < r) := by omega
        have hnj : ¬(r + i < j) := by omega
        simp [τ, τFun, hnr, hnj]
        omega
      rw [hτi]
  rw [← uProd_append, h1, h2]
  rfl

private lemma hockey_stick_rat (n r : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (j.choose r : ℚ)) = ((n + 1).choose (r + 1) : ℚ) := by
  induction n with
  | zero =>
    cases r with
    | zero => simp
    | succ r => simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_comm]
    exact_mod_cast (Nat.choose_succ_succ (n + 1) r).symm

private lemma symProduct_cons_expansion
    {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (x : L) {n : ℕ} (y : Fin n → L) :
    symProduct (R := R) (Fin.cons x y) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin n),
          ∑ r ∈ Finset.range (n + 1),
            algebraMap ℚ R ((n.choose r : ℚ) / (r + 1 : ℚ)) •
              (UniversalEnvelopingAlgebra.ι R
                  (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take r) x) *
                uProd (R := R) ((List.ofFn (fun i : Fin n => y (σ i))).drop r)) := by
  -- Step 1: Decompose `Equiv.Perm (Fin (n + 1))` by position `j = π.symm 0` of `x`
  have hdecomp :
      (∑ π : Equiv.Perm (Fin (n + 1)),
        (List.ofFn (fun i : Fin (n + 1) => UniversalEnvelopingAlgebra.ι R (Fin.cons (α := fun _ => L) x y (π i)))).prod) =
      ∑ j : Fin (n + 1), ∑ σ : Equiv.Perm (Fin n),
        uProd (R := R) (List.ofFn (fun i : Fin j.val => y (σ ⟨i.val, by omega⟩))) *
          UniversalEnvelopingAlgebra.ι R x *
          uProd (R := R) ((List.ofFn (fun i : Fin n => y (σ i))).drop j.val) := by
    let sAbove (j : Fin (n + 1)) (m : Fin n) : Fin (n + 1) :=
      if h : m.val < j.val then ⟨m.val, by omega⟩ else ⟨m.val + 1, by omega⟩
    let pAbove (j i : Fin (n + 1)) (hne : i ≠ j) : Fin n :=
      if h : i.val < j.val then ⟨i.val, by omega⟩
      else ⟨i.val - 1, by have : i.val ≠ j.val := fun hv => hne (Fin.ext hv); omega⟩
    have hsAbove_ne : ∀ (j : Fin (n + 1)) (m : Fin n), sAbove j m ≠ j := by
      intro j m h
      have hv := congrArg Fin.val h
      dsimp [sAbove] at hv
      by_cases hm : m.val < j.val
      · rw [if_pos hm] at hv; dsimp at hv; omega
      · rw [if_neg hm] at hv; dsimp at hv; omega
    have hsAbove_pAbove : ∀ (j i : Fin (n + 1)) (hne : i ≠ j), sAbove j (pAbove j i hne) = i := by
      intro j i hne
      have hnv : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
      by_cases h : i.val < j.val
      · have hp : pAbove j i hne = ⟨i.val, by omega⟩ := by
          dsimp [pAbove]; rw [dif_pos h]
        rw [hp]; ext; dsimp [sAbove]; rw [if_pos h]
      · have hp : pAbove j i hne = ⟨i.val - 1, by omega⟩ := by
          dsimp [pAbove]; rw [dif_neg h]
        rw [hp]; ext; dsimp [sAbove]; rw [if_neg (by omega)]; dsimp; omega
    have hpAbove_sAbove : ∀ (j : Fin (n + 1)) (m : Fin n), pAbove j (sAbove j m) (hsAbove_ne j m) = m := by
      intro j m
      by_cases h : m.val < j.val
      · have hs : sAbove j m = ⟨m.val, by omega⟩ := by
          dsimp [sAbove]; rw [if_pos h]
        ext; dsimp [pAbove]; simp only [hs, h, ↓reduceDIte]
      · have hs : sAbove j m = ⟨m.val + 1, by omega⟩ := by
          dsimp [sAbove]; rw [if_neg h]
        have h' : ¬(m.val + 1 < j.val) := by omega
        ext; dsimp [pAbove]; simp only [hs, h', ↓reduceDIte]; omega
    let Ψ : Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) :=
      { toFun := fun ⟨j, σ⟩ =>
          { toFun := fun i =>
              if h : i = j then 0 else (σ (pAbove j i h)).succ
            invFun := fun k => Fin.cases j (fun m => sAbove j (σ.symm m)) k
            left_inv := fun i => by
              by_cases h : i = j
              · subst h; simp
              · simp only [h, ↓reduceDIte, Fin.cases_succ, Equiv.symm_apply_apply]
                exact hsAbove_pAbove j i h
            right_inv := fun k => by
              refine Fin.cases ?_ ?_ k
              · simp
              · intro m
                have hne : sAbove j (σ.symm m) ≠ j := hsAbove_ne j _
                simp only [Fin.cases_succ, hne, ↓reduceDIte, hpAbove_sAbove, Equiv.apply_symm_apply] }
        invFun := fun π =>
          let j := π.symm 0
          (j,
            { toFun := fun m =>
                (π (sAbove j m)).pred (fun h =>
                  hsAbove_ne j m (π.injective (by simpa [j] using h)))
              invFun := fun m =>
                pAbove j (π.symm m.succ) (fun h => by
                  have := congrArg π h; simp [j] at this)
              left_inv := fun m => by
                have hne : π (sAbove j m) ≠ 0 := fun h =>
                  hsAbove_ne j m (π.injective (by simpa [j] using h))
                have hsucc : ((π (sAbove j m)).pred hne).succ = π (sAbove j m) :=
                  Fin.succ_pred _ _
                have harg : π.symm (((π (sAbove j m)).pred hne).succ) = sAbove j m := by
                  rw [hsucc, Equiv.symm_apply_apply]
                simp only [harg]
                exact hpAbove_sAbove j m
              right_inv := fun m => by
                have hne : π.symm m.succ ≠ j := fun h => by
                  have := congrArg π h; simp [j] at this
                simp only [hsAbove_pAbove j (π.symm m.succ) hne, Equiv.apply_symm_apply, Fin.pred_succ] })
        left_inv := fun ⟨j, σ⟩ => by
          refine Prod.ext rfl (Equiv.ext fun m => ?_)
          have hne : sAbove j m ≠ j := hsAbove_ne j m
          change (if h : sAbove j m = j then 0 else (σ (pAbove j (sAbove j m) h)).succ).pred (by simp [hne]) = σ m
          simp only [hne, ↓reduceDIte, hpAbove_sAbove, Fin.pred_succ]
        right_inv := fun π => by
          ext i
          dsimp
          by_cases h : i = π.symm 0
          · subst h; simp
          · simp only [h, ↓reduceDIte, hsAbove_pAbove, Fin.succ_pred] }
    rw [← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv Ψ _ _ (fun ⟨j, σ⟩ => ?_)
    have hlist : List.ofFn (fun i : Fin (n + 1) => Fin.cons (α := fun _ => L) x y (Ψ (j, σ) i)) =
        List.ofFn (fun i : Fin j.val => y (σ ⟨i.val, by omega⟩)) ++
          x :: (List.ofFn (fun i : Fin n => y (σ i))).drop j.val := by
      refine List.ext_get (by simp; omega) (fun i hi1 hi2 => ?_)
      have hi_lt : i < n + 1 := by simp at hi1; omega
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      by_cases hlt : i < j.val
      · have hne : (⟨i, hi_lt⟩ : Fin (n + 1)) ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hpred : pAbove j ⟨i, hi_lt⟩ hne = ⟨i, by omega⟩ := by
          dsimp [pAbove]; simp [hlt]
        rw [List.getElem_append_left (by simp [hlt])]
        simp [Ψ, hne, hpred]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn]
        by_cases heq : i = j.val
        · have hfi : (⟨i, hi_lt⟩ : Fin (n + 1)) = j := Fin.ext heq
          have hsub : i - j.val = 0 := by omega
          simp [hsub, Ψ, hfi]
        · have hne : (⟨i, hi_lt⟩ : Fin (n + 1)) ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hpred : pAbove j ⟨i, hi_lt⟩ hne = ⟨i - 1, by omega⟩ := by
            dsimp [pAbove]; simp [hlt]
          obtain ⟨m, hm⟩ : ∃ m, i - j.val = m + 1 := ⟨i - j.val - 1, by omega⟩
          simp only [hm, List.getElem_cons_succ, List.getElem_drop, List.getElem_ofFn]
          have hΨ : Ψ (j, σ) ⟨i, hi_lt⟩ = (σ ⟨i - 1, by omega⟩).succ := by
            change (if h : (⟨i, hi_lt⟩ : Fin (n + 1)) = j then 0 else (σ (pAbove j ⟨i, hi_lt⟩ h)).succ) = _
            simp only [hne, ↓reduceDIte, hpred]
          rw [hΨ, Fin.cons_succ]
          congr 2
          ext; dsimp; omega
    rw [← uProd_ofFn, hlist, uProd_append, uProd_cons, mul_assoc]
  -- Step 2: Apply `uProd_mul_ι`, group subsets by cardinality `r`, apply `sum_perm_maskList_eq`
  dsimp [symProduct]
  rw [hdecomp]
  have hinner : ∀ j : Fin (n + 1),
      (∑ σ : Equiv.Perm (Fin n),
        uProd (R := R) (List.ofFn (fun i : Fin j.val => y (σ ⟨i.val, by omega⟩))) *
          UniversalEnvelopingAlgebra.ι R x *
          uProd (R := R) ((List.ofFn (fun i : Fin n => y (σ i))).drop j.val)) =
      ∑ r ∈ Finset.range (n + 1),
        (j.val.choose r : ℕ) •
          ∑ σ : Equiv.Perm (Fin n),
            UniversalEnvelopingAlgebra.ι R
                (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take r) x) *
              uProd (R := R) ((List.ofFn (fun i : Fin n => y (σ i))).drop r) := by
    intro j
    have h1 : ∀ σ : Equiv.Perm (Fin n),
        uProd (R := R) (List.ofFn (fun i : Fin j.val => y (σ ⟨i.val, by omega⟩))) *
          UniversalEnvelopingAlgebra.ι R x *
          uProd (R := R) ((List.ofFn (fun i : Fin n => y (σ i))).drop j.val) =
        ∑ s : Finset (Fin j.val),
          UniversalEnvelopingAlgebra.ι R
              (iterAd (maskList (fun i : Fin j.val => y (σ ⟨i.val, by omega⟩)) s) x) *
            (uProd (R := R) (maskList (fun i : Fin j.val => y (σ ⟨i.val, by omega⟩)) sᶜ) *
              uProd (R := R) ((List.ofFn (fun i : Fin n => y (σ i))).drop j.val)) := by
      intro σ
      rw [uProd_mul_ι, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun s _ => by rw [mul_assoc])
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hcard_mem : ∀ s ∈ (Finset.univ : Finset (Finset (Fin j.val))),
        s.card ∈ Finset.range (n + 1) := by
      intro s _
      rw [Finset.mem_range]
      have := s.card_le_univ
      simp only [Fintype.card_fin] at this
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hcard_mem]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hconst : ∀ s ∈ Finset.univ.filter (fun s : Finset (Fin j.val) => s.card = r),
        (∑ σ : Equiv.Perm (Fin n),
          UniversalEnvelopingAlgebra.ι R
              (iterAd (maskList (fun i : Fin j.val => y (σ ⟨i.val, by omega⟩)) s) x) *
            (uProd (R := R) (maskList (fun i : Fin j.val => y (σ ⟨i.val, by omega⟩)) sᶜ) *
              uProd (R := R) ((List.ofFn (fun i : Fin n => y (σ i))).drop j.val))) =
        ∑ σ : Equiv.Perm (Fin n),
          UniversalEnvelopingAlgebra.ι R
              (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take r) x) *
            uProd (R := R) ((List.ofFn (fun i : Fin n => y (σ i))).drop r) := by
      intro s hs
      exact sum_perm_maskList_eq (Nat.le_of_lt_succ j.isLt) y x s (Finset.mem_filter.mp hs).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const]
    congr 1
    have hpow : Finset.univ.filter (fun s : Finset (Fin j.val) => s.card = r) =
        (Finset.univ : Finset (Fin j.val)).powersetCard r := by
      ext s; simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  rw [Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← Finset.sum_smul]
  have hsum_nat : (∑ j : Fin (n + 1), j.val.choose r) = (n + 1).choose (r + 1) := by
    have hq : ((∑ j : Fin (n + 1), j.val.choose r : ℕ) : ℚ) = ((n + 1).choose (r + 1) : ℚ) := by
      rw [Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun j => (j.choose r : ℚ))]
      exact hockey_stick_rat n r
    exact_mod_cast hq
  rw [hsum_nat, ← Nat.cast_smul_eq_nsmul R, ← map_natCast (algebraMap ℚ R), smul_smul, ← map_mul]
  rw [Finset.smul_sum]
  have hcoeff : ((n + 1).factorial : ℚ)⁻¹ * ((n + 1).choose (r + 1) : ℚ) =
      (n.factorial : ℚ)⁻¹ * ((n.choose r : ℚ) / (r + 1 : ℚ)) := by
    have hmul : ((n + 1).choose (r + 1) : ℚ) * (r + 1 : ℚ) = (n + 1 : ℚ) * (n.choose r : ℚ) := by
      have hnat := Nat.add_one_mul_choose_eq n r
      have hq : ((n + 1 : ℕ) : ℚ) * (n.choose r : ℚ) = ((n + 1).choose (r + 1) : ℚ) * ((r + 1 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast at hq
      linarith
    have hfac : ((n + 1).factorial : ℚ) = (n + 1 : ℚ) * (n.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hn1 : (n + 1 : ℚ) ≠ 0 := by positivity
    have hr1 : (r + 1 : ℚ) ≠ 0 := by positivity
    have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hfac]
    field_simp [hn1, hr1, hnf]
    linarith
  rw [hcoeff, map_mul]
  simp_rw [← smul_smul]
  rw [← Finset.smul_sum]

private lemma bernoulli_inversion_coeff (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℚ) * bernoulli k / ((m - k : ℕ) + 1 : ℚ)) =
      if m = 0 then 1 else 0 := by
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (m.choose k : ℚ) * bernoulli k / ((m - k : ℕ) + 1 : ℚ) =
        ((m + 1).choose k : ℚ) * bernoulli k / (m + 1 : ℚ) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hbin : (m + 1 : ℚ) * (m.choose k : ℚ) =
        ((m + 1).choose k : ℚ) * ((m - k : ℕ) + 1 : ℚ) := by
      have hnat : (m + 1) * m.choose k = (m + 1).choose k * (m - k + 1) := by
        have h2 : m + 1 - k = m - k + 1 := by omega
        have h3 := Nat.add_one_mul_choose_eq m (m - k)
        have h4 : (m - k) + 1 = m + 1 - k := by omega
        rw [h4, Nat.choose_symm (by omega : k ≤ m + 1), Nat.choose_symm hkm, h2] at h3
        exact h3
      exact_mod_cast hnat
    have hm1 : (m + 1 : ℚ) ≠ 0 := by positivity
    have hmk1 : ((m - k : ℕ) + 1 : ℚ) ≠ 0 := by positivity
    field_simp [hm1, hmk1]
    linear_combination bernoulli k * hbin
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, sum_bernoulli (m + 1)]
  cases m with
  | zero => simp
  | succ m => simp

private lemma sum_perm_blockSwap
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {n k r : ℕ} (hkr : k + r ≤ n) (y : Fin n → L) (x : L) :
    (∑ σ : Equiv.Perm (Fin n),
      UniversalEnvelopingAlgebra.ι R
          (iterAd (((List.ofFn (fun i : Fin n => y (σ i))).drop k).take r)
            (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take k) x)) *
        uProd (R := R) (((List.ofFn (fun i : Fin n => y (σ i))).drop k).drop r)) =
    ∑ σ : Equiv.Perm (Fin n),
      UniversalEnvelopingAlgebra.ι R
          (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take (k + r)) x) *
        uProd (R := R) ((List.ofFn (fun i : Fin n => y (σ i))).drop (k + r)) := by
  let swFun : Fin n → Fin n := fun i =>
    if h1 : i.val < r then ⟨k + i.val, by omega⟩
    else if h2 : i.val < k + r then ⟨i.val - r, by omega⟩
    else i
  let swInv : Fin n → Fin n := fun i =>
    if h1 : i.val < k then ⟨r + i.val, by omega⟩
    else if h2 : i.val < k + r then ⟨i.val - k, by omega⟩
    else i
  let sw : Equiv.Perm (Fin n) :=
    { toFun := swFun
      invFun := swInv
      left_inv := fun i => by
        dsimp [swFun, swInv]
        by_cases h1 : i.val < r
        · have h1' : ¬(k + i.val < k) := by omega
          have h2' : k + i.val < k + r := by omega
          simp only [h1, ↓reduceDIte, h1', h2']
          ext; dsimp; omega
        · by_cases h2 : i.val < k + r
          · have h1' : i.val - r < k := by omega
            simp only [h1, h2, ↓reduceDIte, h1']
            ext; dsimp; omega
          · have h1' : ¬(i.val < k) := by omega
            simp only [h1, h2, ↓reduceDIte, h1']
      right_inv := fun i => by
        dsimp [swFun, swInv]
        by_cases h1 : i.val < k
        · have h1' : ¬(r + i.val < r) := by omega
          have h2' : r + i.val < k + r := by omega
          simp only [h1, ↓reduceDIte, h1', h2']
          ext; dsimp; omega
        · by_cases h2 : i.val < k + r
          · have h1' : i.val - k < r := by omega
            simp only [h1, h2, ↓reduceDIte, h1']
            ext; dsimp; omega
          · have h1' : ¬(i.val < r) := by omega
            simp only [h1, h2, ↓reduceDIte, h1'] }
  refine Fintype.sum_equiv (Equiv.mulRight sw) _ _ (fun σ => ?_)
  rw [← iterAd_append]
  have htake : ((List.ofFn (fun i : Fin n => y (σ i))).drop k).take r ++
      (List.ofFn (fun i : Fin n => y (σ i))).take k =
      (List.ofFn (fun i : Fin n => y ((σ * sw) i))).take (k + r) := by
    refine List.ext_get (by simp; omega) (fun i hi1 hi2 => ?_)
    simp only [List.get_eq_getElem, List.getElem_take, List.getElem_ofFn, Equiv.Perm.mul_apply]
    by_cases hir : i < r
    · rw [List.getElem_append_left (by simp; omega)]
      simp [sw, swFun, hir]
    · rw [List.getElem_append_right (by simp; omega)]
      have hlen : (((List.ofFn (fun j : Fin n => y (σ j))).drop k).take r).length = r := by
        simp; omega
      have hikr : i < k + r := by simp at hi2; omega
      simp [hlen, sw, swFun, hir, hikr]
  have hdrop : ((List.ofFn (fun i : Fin n => y (σ i))).drop k).drop r =
      (List.ofFn (fun i : Fin n => y ((σ * sw) i))).drop (k + r) := by
    rw [List.drop_drop]
    refine List.ext_get (by simp) (fun i hi1 hi2 => ?_)
    simp only [List.get_eq_getElem, List.getElem_drop, List.getElem_ofFn, Equiv.Perm.mul_apply]
    have hnr : ¬(k + r + i < r) := by omega
    have hnkr : ¬(k + r + i < k + r) := by omega
    simp [sw, swFun, hnr, hnkr]
  rw [htake, hdrop]
  rfl

private lemma pbwSym_bernoulliStarMonomial
    (R L : Type*) [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (x : L) {n : ℕ} (y : Fin n → L) :
    UniversalEnvelopingAlgebra.ι R x * pbwSym R L (∏ i : Fin n, SymmetricAlgebra.ι R L (y i)) =
      pbwSym R L (bernoulliStarMonomial x y) := by
  symm
  dsimp [bernoulliStarMonomial]
  rw [map_smul, map_sum]
  simp_rw [map_sum, map_smul]
  have hterm : ∀ (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ∈ Finset.range (n + 1)),
      pbwSym R L
        (SymmetricAlgebra.ι R L (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take k) x) *
          ((List.ofFn (fun i : Fin n => SymmetricAlgebra.ι R L (y (σ i)))).drop k).prod) =
      symProduct (R := R)
        (Fin.cons (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take k) x)
          (fun j : Fin (n - k) => y (σ ⟨k + j.val, by
            have := Finset.mem_range.mp hk; omega⟩))) := by
    intro σ k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let z : Fin (n - k) → L := fun j => y (σ ⟨k + j.val, by omega⟩)
    have hprod_eq :
        SymmetricAlgebra.ι R L (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take k) x) *
          ((List.ofFn (fun i : Fin n => SymmetricAlgebra.ι R L (y (σ i)))).drop k).prod =
        ∏ i : Fin (n - k + 1),
          SymmetricAlgebra.ι R L (Fin.cons (α := fun _ => L) (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take k) x) z i) := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      congr 1
      have hlist : (List.ofFn (fun i : Fin n => SymmetricAlgebra.ι R L (y (σ i)))).drop k =
          List.ofFn (fun j : Fin (n - k) => SymmetricAlgebra.ι R L (z j)) := by
        refine List.ext_get (by simp) (fun i hi1 hi2 => ?_)
        simp [z]
      rw [hlist, List.prod_ofFn]
    rw [hprod_eq, pbwSym_prod]
  have hstep1 :
      (∑ σ : Equiv.Perm (Fin n), ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R ((n.choose k : ℚ) * bernoulli k) •
          pbwSym R L
            (SymmetricAlgebra.ι R L (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take k) x) *
              ((List.ofFn (fun i : Fin n => SymmetricAlgebra.ι R L (y (σ i)))).drop k).prod)) =
      ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - k + 1),
        algebraMap ℚ R ((n.choose k : ℚ) * bernoulli k * ((n - k).choose r : ℚ) / (r + 1 : ℚ)) •
          ∑ σ : Equiv.Perm (Fin n),
            UniversalEnvelopingAlgebra.ι R
                (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take (k + r)) x) *
              uProd (R := R) ((List.ofFn (fun i : Fin n => y (σ i))).drop (k + r)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : ∀ σ : Equiv.Perm (Fin n),
        pbwSym R L
          (SymmetricAlgebra.ι R L (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take k) x) *
            ((List.ofFn (fun i : Fin n => SymmetricAlgebra.ι R L (y (σ i)))).drop k).prod) =
        algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹) •
          ∑ τ : Equiv.Perm (Fin (n - k)),
            ∑ r ∈ Finset.range (n - k + 1),
              algebraMap ℚ R (((n - k).choose r : ℚ) / (r + 1 : ℚ)) •
                (UniversalEnvelopingAlgebra.ι R
                    (iterAd ((List.ofFn (fun j : Fin (n - k) =>
                      y (σ ⟨k + (τ j).val, by omega⟩))).take r)
                      (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take k) x)) *
                  uProd (R := R) ((List.ofFn (fun j : Fin (n - k) =>
                    y (σ ⟨k + (τ j).val, by omega⟩))).drop r)) := by
      intro σ
      rw [hterm σ k hk, symProduct_cons_expansion]
    simp_rw [hsub, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    -- Absorb the inner average over `τ : Equiv.Perm (Fin (n - k))` into `∑ σ : Equiv.Perm (Fin n)`
    have hτ_const : ∀ τ : Equiv.Perm (Fin (n - k)),
        (∑ σ : Equiv.Perm (Fin n), ∑ r ∈ Finset.range (n - k + 1),
          algebraMap ℚ R (((n - k).choose r : ℚ) / (r + 1 : ℚ)) •
            (UniversalEnvelopingAlgebra.ι R
                (iterAd ((List.ofFn (fun j : Fin (n - k) =>
                  y (σ ⟨k + (τ j).val, by omega⟩))).take r)
                  (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take k) x)) *
              uProd (R := R) ((List.ofFn (fun j : Fin (n - k) =>
                y (σ ⟨k + (τ j).val, by omega⟩))).drop r))) =
        ∑ r ∈ Finset.range (n - k + 1),
          algebraMap ℚ R (((n - k).choose r : ℚ) / (r + 1 : ℚ)) •
            ∑ σ : Equiv.Perm (Fin n),
              UniversalEnvelopingAlgebra.ι R
                  (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take (k + r)) x) *
                uProd (R := R) ((List.ofFn (fun i : Fin n => y (σ i))).drop (k + r)) := by
      intro τ
      let extτ : Equiv.Perm (Fin n) :=
        { toFun := fun i =>
            if h : i.val < k then i else ⟨k + (τ ⟨i.val - k, by omega⟩).val, by omega⟩
          invFun := fun i =>
            if h : i.val < k then i else ⟨k + (τ.symm ⟨i.val - k, by omega⟩).val, by omega⟩
          left_inv := fun i => by
            dsimp
            by_cases h1 : i.val < k
            · simp [h1]
            · have h2 : ¬(k + (τ ⟨i.val - k, by omega⟩).val < k) := by omega
              simp only [h1, ↓reduceDIte, h2]
              ext; dsimp
              have hsub : k + (τ ⟨i.val - k, by omega⟩).val - k = (τ ⟨i.val - k, by omega⟩).val :=
                Nat.add_sub_cancel_left _ _
              simp only [hsub, Fin.eta, Equiv.symm_apply_apply]
              omega
          right_inv := fun i => by
            dsimp
            by_cases h1 : i.val < k
            · simp [h1]
            · have h2 : ¬(k + (τ.symm ⟨i.val - k, by omega⟩).val < k) := by omega
              simp only [h1, ↓reduceDIte, h2]
              ext; dsimp
              have hsub : k + (τ.symm ⟨i.val - k, by omega⟩).val - k = (τ.symm ⟨i.val - k, by omega⟩).val :=
                Nat.add_sub_cancel_left _ _
              simp only [hsub, Fin.eta, Equiv.apply_symm_apply]
              omega }
      have hre :
          (∑ σ : Equiv.Perm (Fin n), ∑ r ∈ Finset.range (n - k + 1),
            algebraMap ℚ R (((n - k).choose r : ℚ) / (r + 1 : ℚ)) •
              (UniversalEnvelopingAlgebra.ι R
                  (iterAd ((List.ofFn (fun j : Fin (n - k) =>
                    y (σ ⟨k + (τ j).val, by omega⟩))).take r)
                    (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take k) x)) *
                uProd (R := R) ((List.ofFn (fun j : Fin (n - k) =>
                  y (σ ⟨k + (τ j).val, by omega⟩))).drop r))) =
          ∑ σ : Equiv.Perm (Fin n), ∑ r ∈ Finset.range (n - k + 1),
            algebraMap ℚ R (((n - k).choose r : ℚ) / (r + 1 : ℚ)) •
              (UniversalEnvelopingAlgebra.ι R
                  (iterAd (((List.ofFn (fun i : Fin n => y (σ i))).drop k).take r)
                    (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take k) x)) *
                uProd (R := R) (((List.ofFn (fun i : Fin n => y (σ i))).drop k).drop r)) := by
        refine Fintype.sum_equiv (Equiv.mulRight extτ) _ _ (fun σ => ?_)
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have htk : (List.ofFn (fun i : Fin n => y (σ i))).take k =
            (List.ofFn (fun i : Fin n => y ((σ * extτ) i))).take k := by
          refine List.ext_get (by simp) (fun i hi1 hi2 => ?_)
          have hik : i < k := by simp at hi1; omega
          simp [extτ, hik]
        have hdr : List.ofFn (fun j : Fin (n - k) => y (σ ⟨k + (τ j).val, by omega⟩)) =
            (List.ofFn (fun i : Fin n => y ((σ * extτ) i))).drop k := by
          refine List.ext_get (by simp) (fun i hi1 hi2 => ?_)
          have hnk : ¬(k + i < k) := by omega
          have hsub : k + i - k = i := by omega
          simp [extτ, hnk, hsub]
        rw [htk, hdr]
        rfl
      rw [hre, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      rw [← Finset.smul_sum]
      congr 1
      have hkr : k + r ≤ n := by have := Finset.mem_range.mp hr; omega
      exact sum_perm_blockSwap hkr y x
    rw [Finset.sum_congr rfl (fun τ _ => hτ_const τ), Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul R,
      ← map_natCast (algebraMap ℚ R), smul_smul, ← map_mul]
    have hinv : (((n - k).factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)) = 1 :=
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [smul_smul, ← map_mul, mul_assoc, hinv, mul_one, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [smul_smul, ← map_mul]
    congr 2
    ring
  rw [hstep1]
  -- Step 3: Re-index `(k, r)` by `m = k + r` and apply `bernoulli_inversion_coeff`
  let F : ℕ → UniversalEnvelopingAlgebra R L := fun m =>
    ∑ σ : Equiv.Perm (Fin n),
      UniversalEnvelopingAlgebra.ι R
          (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take m) x) *
        uProd (R := R) ((List.ofFn (fun i : Fin n => y (σ i))).drop m)
  have hreidx :
      (∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - k + 1),
        algebraMap ℚ R ((n.choose k : ℚ) * bernoulli k * ((n - k).choose r : ℚ) / (r + 1 : ℚ)) •
          F (k + r)) =
      ∑ m ∈ Finset.range (n + 1),
        algebraMap ℚ R ((n.choose m : ℚ) *
          (∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * bernoulli k / ((m - k : ℕ) + 1 : ℚ))) •
          F m := by
    have hsigma :
        (∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - k + 1),
          algebraMap ℚ R ((n.choose k : ℚ) * bernoulli k * ((n - k).choose r : ℚ) / (r + 1 : ℚ)) •
            F (k + r)) =
        ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
          algebraMap ℚ R ((n.choose k : ℚ) * bernoulli k * ((n - k).choose (m - k) : ℚ) / ((m - k : ℕ) + 1 : ℚ)) •
            F m := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩)
        (fun p hp => by
          simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
          omega)
        (fun p₁ _ p₂ _ h => by
          have h1 : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd h
          have h2 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := by simpa using congrArg Sigma.fst h
          exact Sigma.ext h1 (heq_of_eq (by omega)))
        (fun q hq => by
          simp only [Finset.mem_sigma, Finset.mem_range] at hq
          refine ⟨⟨q.2, q.1 - q.2⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, ?_⟩
          exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
        (fun p _ => by
          dsimp
          have hsub : p.1 + p.2 - p.1 = p.2 := Nat.add_sub_cancel_left p.1 p.2
          rw [hsub])
    rw [hsigma]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [← Finset.sum_smul, map_mul, map_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [← map_mul]
    congr 1
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hbin : (n.choose k : ℚ) * ((n - k).choose (m - k) : ℚ) =
        (n.choose m : ℚ) * (m.choose k : ℚ) := by
      have hnat : n.choose k * (n - k).choose (m - k) = n.choose m * m.choose k := by
        have := Nat.choose_mul (n := n) (k := m) (s := k) hkm
        linarith
      exact_mod_cast hnat
    have hdiv : ((m - k : ℕ) + 1 : ℚ) ≠ 0 := by positivity
    field_simp [hdiv]
    linear_combination bernoulli k * hbin
  change algebraMap ℚ R ((n.factorial : ℚ)⁻¹) •
      (∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - k + 1),
        algebraMap ℚ R ((n.choose k : ℚ) * bernoulli k * ((n - k).choose r : ℚ) / (r + 1 : ℚ)) •
          F (k + r)) = _
  rw [hreidx]
  simp_rw [bernoulli_inversion_coeff]
  rw [Finset.sum_eq_single 0]
  · simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, mul_one, map_one, one_smul]
    rw [pbwSym_prod]
    dsimp [F, symProduct]
    rw [mul_smul_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    simp [iterAd, uProd_ofFn]
  · intro m _ hm
    simp [hm]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0

private lemma pbwSym_bernoulli_pow
    (R L : Type*) [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (x y : L) (n : ℕ) :
    UniversalEnvelopingAlgebra.ι R x * pbwSym R L (SymmetricAlgebra.ι R L y ^ n) =
      pbwSym R L (∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R ((n.choose k : ℚ) * bernoulli k) •
          (SymmetricAlgebra.ι R L (iterAd (List.replicate k y) x) *
            SymmetricAlgebra.ι R L y ^ (n - k))) := by
  have hpow : SymmetricAlgebra.ι R L y ^ n = ∏ _i : Fin n, SymmetricAlgebra.ι R L y := by
    simp
  rw [hpow, pbwSym_bernoulliStarMonomial R L x (fun _ : Fin n => y)]
  congr 1
  dsimp [bernoulliStarMonomial]
  have hconst : ∀ σ : Equiv.Perm (Fin n),
      (∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R ((n.choose k : ℚ) * bernoulli k) •
          (SymmetricAlgebra.ι R L (iterAd ((List.ofFn (fun _ : Fin n => y)).take k) x) *
            ((List.ofFn (fun _ : Fin n => SymmetricAlgebra.ι R L y)).drop k).prod)) =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R ((n.choose k : ℚ) * bernoulli k) •
          (SymmetricAlgebra.ι R L (iterAd (List.replicate k y) x) *
            SymmetricAlgebra.ι R L y ^ (n - k)) := by
    intro _
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have htake : (List.ofFn (fun _ : Fin n => y)).take k = List.replicate k y := by
      rw [List.ofFn_const, List.take_replicate, Nat.min_eq_left hkn]
    have hdrop : ((List.ofFn (fun _ : Fin n => SymmetricAlgebra.ι R L y)).drop k).prod =
        SymmetricAlgebra.ι R L y ^ (n - k) := by
      rw [List.ofFn_const, List.drop_replicate, List.prod_replicate]
    rw [htake, hdrop]
  rw [Finset.sum_congr rfl (fun σ _ => hconst σ), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul R,
    ← map_natCast (algebraMap ℚ R), smul_smul, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_smul]

end BernoulliFormula

section Equivariance

private lemma lie_ι_uProd
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x : L) (l : List L) :
    UniversalEnvelopingAlgebra.ι R x * uProd (R := R) l -
      uProd (R := R) l * UniversalEnvelopingAlgebra.ι R x =
      ∑ j : Fin l.length,
        uProd (R := R) (l.take j.val) *
          UniversalEnvelopingAlgebra.ι R ⁅x, l[j]⁆ *
          uProd (R := R) (l.drop (j.val + 1)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [uProd_cons]
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    have h0 : UniversalEnvelopingAlgebra.ι R x * (UniversalEnvelopingAlgebra.ι R a * uProd (R := R) t) -
        UniversalEnvelopingAlgebra.ι R a * uProd (R := R) t * UniversalEnvelopingAlgebra.ι R x =
        UniversalEnvelopingAlgebra.ι R ⁅x, a⁆ * uProd (R := R) t +
          UniversalEnvelopingAlgebra.ι R a *
            (UniversalEnvelopingAlgebra.ι R x * uProd (R := R) t -
              uProd (R := R) t * UniversalEnvelopingAlgebra.ι R x) := by
      have hcomm := lie_ι_mul (R := R) x a
      rw [← mul_assoc, hcomm, add_mul, mul_assoc, mul_sub, mul_assoc]
      abel
    rw [h0, ih, Finset.mul_sum]
    simp only [Fin.getElem_fin, Fin.val_zero, List.take_zero, uProd_nil, one_mul,
      List.getElem_cons_zero, Nat.zero_add, List.drop_succ_cons, List.drop_zero, Fin.val_succ,
      List.take_succ_cons, uProd_cons, List.getElem_cons_succ, mul_assoc]

private lemma pbwSym_equivariant
    (R L : Type*) [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (x : L) {n : ℕ} (y : Fin n → L) :
    UniversalEnvelopingAlgebra.ι R x * pbwSym R L (∏ i : Fin n, SymmetricAlgebra.ι R L (y i)) -
      pbwSym R L (∏ i : Fin n, SymmetricAlgebra.ι R L (y i)) * UniversalEnvelopingAlgebra.ι R x =
      pbwSym R L (∑ j : Fin n,
        SymmetricAlgebra.ι R L ⁅x, y j⁆ *
          ∏ i ∈ Finset.univ.erase j, SymmetricAlgebra.ι R L (y i)) := by
  rw [pbwSym_prod, map_sum]
  cases n with
  | zero =>
    simp [symProduct]
  | succ n =>
    dsimp [symProduct]
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    have hcomm : ∀ σ : Equiv.Perm (Fin (n + 1)),
        UniversalEnvelopingAlgebra.ι R x *
          (List.ofFn (fun i : Fin (n + 1) => UniversalEnvelopingAlgebra.ι R (y (σ i)))).prod -
        (List.ofFn (fun i : Fin (n + 1) => UniversalEnvelopingAlgebra.ι R (y (σ i)))).prod *
          UniversalEnvelopingAlgebra.ι R x =
        ∑ p : Fin (n + 1),
          (List.ofFn (fun i : Fin (n + 1) =>
            UniversalEnvelopingAlgebra.ι R
              (Function.update y (σ p) ⁅x, y (σ p)⁆ (σ i)))).prod := by
      intro σ
      rw [← uProd_ofFn, lie_ι_uProd]
      have hlen : (List.ofFn (fun i : Fin (n + 1) => y (σ i))).length = n + 1 := List.length_ofFn
      refine Fintype.sum_equiv (finCongr hlen) _ _ (fun p => ?_)
      rw [← uProd_ofFn]
      have hlist :
          (List.ofFn (fun i : Fin (n + 1) => y (σ i))).take p.val ++
            ⁅x, (List.ofFn (fun i : Fin (n + 1) => y (σ i)))[p]⁆ ::
              (List.ofFn (fun i : Fin (n + 1) => y (σ i))).drop (p.val + 1) =
          List.ofFn (fun i : Fin (n + 1) =>
            Function.update y (σ (finCongr hlen p)) ⁅x, y (σ (finCongr hlen p))⁆ (σ i)) := by
        refine List.ext_get (by simp; omega) (fun i hi1 hi2 => ?_)
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        by_cases hlt : i < p.val
        · rw [List.getElem_append_left (by simp; omega)]
          have hne : σ ⟨i, by omega⟩ ≠ σ (finCongr hlen p) :=
            σ.injective.ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          simp only [List.getElem_take, List.getElem_ofFn]
          rw [Function.update_of_ne hne]
        · rw [List.getElem_append_right (by simp; omega)]
          have htlen : ((List.ofFn (fun k : Fin (n + 1) => y (σ k))).take p.val).length = p.val := by
            simp; omega
          simp only [htlen]
          by_cases heq : i = p.val
          · have hsub : i - p.val = 0 := by omega
            have hfi : (⟨i, by omega⟩ : Fin (n + 1)) = finCongr hlen p := Fin.ext heq
            simp only [hsub, List.getElem_cons_zero, hfi, Function.update_self, Fin.getElem_fin,
              List.getElem_ofFn]
            rfl
          · have hi_lt : i < n + 1 := by simp at hi2; omega
            obtain ⟨m, hm⟩ : ∃ m, i - p.val = m + 1 := ⟨i - p.val - 1, by omega⟩
            have hne : σ ⟨i, hi_lt⟩ ≠ σ (finCongr hlen p) :=
              σ.injective.ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
            simp only [hm, List.getElem_cons_succ, List.getElem_drop, List.getElem_ofFn]
            rw [Function.update_of_ne hne]
            congr 2
            ext; dsimp; omega
      rw [← hlist, uProd_append, uProd_cons, mul_assoc]
    simp_rw [hcomm]
    rw [Finset.sum_comm]
    have hreidx :
        (∑ p : Fin (n + 1), ∑ σ : Equiv.Perm (Fin (n + 1)),
          (List.ofFn (fun i : Fin (n + 1) =>
            UniversalEnvelopingAlgebra.ι R
              (Function.update y (σ p) ⁅x, y (σ p)⁆ (σ i)))).prod) =
        ∑ j : Fin (n + 1), ∑ σ : Equiv.Perm (Fin (n + 1)),
          (List.ofFn (fun i : Fin (n + 1) =>
            UniversalEnvelopingAlgebra.ι R (Function.update y j ⁅x, y j⁆ (σ i)))).prod := by
      have hswap : ∀ p : Fin (n + 1),
          (∑ σ : Equiv.Perm (Fin (n + 1)),
            (List.ofFn (fun i : Fin (n + 1) =>
              UniversalEnvelopingAlgebra.ι R
                (Function.update y (σ p) ⁅x, y (σ p)⁆ (σ i)))).prod) =
          ∑ j : Fin (n + 1), ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ p = j),
            (List.ofFn (fun i : Fin (n + 1) =>
              UniversalEnvelopingAlgebra.ι R (Function.update y j ⁅x, y j⁆ (σ i)))).prod := by
        intro p
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin (n + 1)) => σ p)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun σ hσ => ?_))
        rw [(Finset.mem_filter.mp hσ).2]
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      -- For fixed `j`, every `σ` has a unique `p = σ.symm j` with `σ p = j`
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin (n + 1)) => σ.symm j)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [← h, Equiv.apply_symm_apply]⟩
    rw [hreidx, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hprod_upd :
        SymmetricAlgebra.ι R L ⁅x, y j⁆ *
          ∏ i ∈ Finset.univ.erase j, SymmetricAlgebra.ι R L (y i) =
        ∏ i : Fin (n + 1), SymmetricAlgebra.ι R L (Function.update y j ⁅x, y j⁆ i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl (fun i hi => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hprod_upd, pbwSym_prod]
    rfl

end Equivariance

section NonAbelianWitness

private structure Aff1 where
  h : ℚ
  e : ℚ
  deriving DecidableEq

private lemma Aff1.ext {a b : Aff1} (hh : a.h = b.h) (he : a.e = b.e) : a = b := by
  cases a; cases b; congr

private instance : Zero Aff1 := ⟨⟨0, 0⟩⟩
private instance : Add Aff1 := ⟨fun a b => ⟨a.h + b.h, a.e + b.e⟩⟩
private instance : Neg Aff1 := ⟨fun a => ⟨-a.h, -a.e⟩⟩
private instance : Sub Aff1 := ⟨fun a b => ⟨a.h - b.h, a.e - b.e⟩⟩
private instance : SMul ℚ Aff1 := ⟨fun r a => ⟨r * a.h, r * a.e⟩⟩
private instance : Bracket Aff1 Aff1 := ⟨fun a b => ⟨0, a.h * b.e - a.e * b.h⟩⟩

@[simp] private lemma Aff1.zero_h : (0 : Aff1).h = 0 := rfl
@[simp] private lemma Aff1.zero_e : (0 : Aff1).e = 0 := rfl
@[simp] private lemma Aff1.add_h (a b : Aff1) : (a + b).h = a.h + b.h := rfl
@[simp] private lemma Aff1.add_e (a b : Aff1) : (a + b).e = a.e + b.e := rfl
@[simp] private lemma Aff1.neg_h (a : Aff1) : (-a).h = -a.h := rfl
@[simp] private lemma Aff1.neg_e (a : Aff1) : (-a).e = -a.e := rfl
@[simp] private lemma Aff1.sub_h (a b : Aff1) : (a - b).h = a.h - b.h := rfl
@[simp] private lemma Aff1.sub_e (a b : Aff1) : (a - b).e = a.e - b.e := rfl
@[simp] private lemma Aff1.smul_h (r : ℚ) (a : Aff1) : (r • a).h = r * a.h := rfl
@[simp] private lemma Aff1.smul_e (r : ℚ) (a : Aff1) : (r • a).e = r * a.e := rfl
@[simp] private lemma Aff1.lie_h (a b : Aff1) : ⁅a, b⁆.h = 0 := rfl
@[simp] private lemma Aff1.lie_e (a b : Aff1) : ⁅a, b⁆.e = a.h * b.e - a.e * b.h := rfl

private instance : AddCommGroup Aff1 where
  add_assoc a b c := by apply Aff1.ext <;> simp <;> ring
  zero_add a := by apply Aff1.ext <;> simp
  add_zero a := by apply Aff1.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply Aff1.ext <;> simp
  add_comm a b := by apply Aff1.ext <;> simp <;> ring
  sub_eq_add_neg a b := by apply Aff1.ext <;> simp <;> ring

private instance : Module ℚ Aff1 where
  one_smul a := by apply Aff1.ext <;> simp
  mul_smul r s a := by apply Aff1.ext <;> simp <;> ring
  smul_zero r := by apply Aff1.ext <;> simp
  smul_add r a b := by apply Aff1.ext <;> simp <;> ring
  add_smul r s a := by apply Aff1.ext <;> simp <;> ring
  zero_smul a := by apply Aff1.ext <;> simp

private instance : LieRing Aff1 where
  add_lie a b c := by apply Aff1.ext <;> (simp; try ring)
  lie_add a b c := by apply Aff1.ext <;> (simp; try ring)
  lie_self a := by apply Aff1.ext <;> (simp; try ring)
  leibniz_lie a b c := by apply Aff1.ext <;> (simp; try ring)

private instance : LieAlgebra ℚ Aff1 where
  lie_smul r a b := by apply Aff1.ext <;> (simp; try ring)

private def affH : Aff1 := ⟨1, 0⟩
private def affE : Aff1 := ⟨0, 1⟩

private lemma aff1_decomp (a : Aff1) : a = a.h • affH + a.e • affE := by
  apply Aff1.ext <;> simp [affH, affE]

private lemma aff_lie_H_E : ⁅affH, affE⁆ = affE := by
  apply Aff1.ext <;> norm_num [affH, affE]

private lemma aff_lie_E_H : ⁅affE, affH⁆ = -affE := by
  apply Aff1.ext <;> norm_num [affH, affE]

private lemma affE_ne_zero : affE ≠ 0 := by
  intro h
  have := congrArg Aff1.e h
  norm_num [affE] at this

noncomputable local instance : LieRing (Module.End ℚ (Polynomial ℚ)) := LieRing.ofAssociativeRing
noncomputable local instance : LieAlgebra ℚ (Module.End ℚ (Polynomial ℚ)) := LieAlgebra.ofAssociativeAlgebra

private noncomputable def affRep : Aff1 →ₗ⁅ℚ⁆ Module.End ℚ (Polynomial ℚ) where
  toFun a :=
    { toFun := fun p => a.h • (Polynomial.X * Polynomial.derivative p) + a.e • (Polynomial.X * p)
      map_add' := fun p q => by simp only [map_add, mul_add, smul_add]; abel
      map_smul' := fun r p => by
        simp only [RingHom.id_apply, map_smul, mul_smul_comm, smul_add, smul_comm a.h r,
          smul_comm a.e r] }
  map_add' a b := by
    apply LinearMap.ext; intro p; dsimp
    simp only [add_smul]; abel
  map_smul' r a := by
    apply LinearMap.ext; intro p; dsimp
    simp only [mul_smul, smul_add]
  map_lie' {a b} := by
    apply LinearMap.ext; intro p
    change (0 : ℚ) • _ + (a.h * b.e - a.e * b.h) • (Polynomial.X * p) =
      (a.h • (Polynomial.X * Polynomial.derivative
          (b.h • (Polynomial.X * Polynomial.derivative p) + b.e • (Polynomial.X * p))) +
        a.e • (Polynomial.X *
          (b.h • (Polynomial.X * Polynomial.derivative p) + b.e • (Polynomial.X * p)))) -
      (b.h • (Polynomial.X * Polynomial.derivative
          (a.h • (Polynomial.X * Polynomial.derivative p) + a.e • (Polynomial.X * p))) +
        b.e • (Polynomial.X *
          (a.h • (Polynomial.X * Polynomial.derivative p) + a.e • (Polynomial.X * p))))
    simp only [zero_smul, zero_add, map_add, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, one_mul, mul_add, smul_add, sub_smul,
      Polynomial.smul_eq_C_mul, map_mul]
    ring

private lemma affRep_word_action (l : List Aff1)
    (hl : ∀ a ∈ l, a = affH ∨ a = affE) :
    let a := l.count affH
    let b := l.count affE
    ∃ P : Polynomial ℚ, P.Monic ∧ P.natDegree = a ∧
      ∀ k : ℕ,
        UniversalEnvelopingAlgebra.lift ℚ affRep (uProd (R := ℚ) l) (Polynomial.X ^ k) =
          Polynomial.C (P.eval (k : ℚ)) * Polynomial.X ^ (k + b) := by
  induction l with
  | nil =>
    refine ⟨1, Polynomial.monic_one, Polynomial.natDegree_one, fun k => ?_⟩
    simp [uProd]
  | cons x t ih =>
    have hx := hl x List.mem_cons_self
    have ht : ∀ a ∈ t, a = affH ∨ a = affE := fun a ha => hl a (List.mem_cons_of_mem _ ha)
    rcases ih ht with ⟨P, hPmon, hPdeg, hPeval⟩
    rcases hx with rfl | rfl
    · have hne : affH ≠ affE := fun h => by
        have := congrArg Aff1.h h; norm_num [affH, affE] at this
      have hcntH : (affH :: t).count affH = t.count affH + 1 := by simp
      have hcntE : (affH :: t).count affE = t.count affE := by simp [hne]
      refine ⟨(Polynomial.X + Polynomial.C (t.count affE : ℚ)) * P, ?_, ?_, fun k => ?_⟩
      · exact (Polynomial.monic_X_add_C _).mul hPmon
      · rw [hcntH, Polynomial.natDegree_mul (Polynomial.monic_X_add_C _).ne_zero hPmon.ne_zero,
          Polynomial.natDegree_X_add_C, hPdeg, add_comm]
      · rw [uProd_cons, map_mul, Module.End.mul_apply, hPeval k,
          UniversalEnvelopingAlgebra.lift_ι_apply, hcntE]
        dsimp [affRep, affH]
        simp only [one_smul, zero_smul, add_zero, Polynomial.derivative_C_mul,
          Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C]
        have hderiv : Polynomial.X * (Polynomial.C (P.eval (k : ℚ)) *
            (Polynomial.C ((k + t.count affE : ℕ) : ℚ) * Polynomial.X ^ (k + t.count affE - 1))) =
            Polynomial.C (((k : ℚ) + (t.count affE : ℚ)) * P.eval (k : ℚ)) *
              Polynomial.X ^ (k + t.count affE) := by
          cases hkb : k + t.count affE with
          | zero =>
            have hk0 : k = 0 := by omega
            have hb0 : t.count affE = 0 := by omega
            simp [hk0, hb0]
          | succ m =>
            rw [Nat.succ_sub_one, pow_succ, ← hkb, Nat.cast_add, map_mul, map_add]
            ring
        exact hderiv
    · have hne : affE ≠ affH := fun h => by
        have := congrArg Aff1.h h; norm_num [affH, affE] at this
      have hcntH : (affE :: t).count affH = t.count affH := by simp [hne]
      have hcntE : (affE :: t).count affE = t.count affE + 1 := by simp
      refine ⟨P, hPmon, by rw [hcntH, hPdeg], fun k => ?_⟩
      rw [uProd_cons, map_mul, Module.End.mul_apply, hPeval k,
        UniversalEnvelopingAlgebra.lift_ι_apply, hcntE]
      dsimp [affRep, affE]
      simp only [zero_smul, zero_add, one_smul]
      rw [← add_assoc, pow_succ']
      ring

private lemma pbwSym_aff1_injective : Function.Injective (pbwSym ℚ Aff1) := by
  -- Express every element of `S(Aff1)` as a finite sum `∑ c_{a,b} ι_S(H)^a * ι_S(E)^b`
  let φ : SymmetricAlgebra ℚ Aff1 →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    SymmetricAlgebra.lift
      { toFun := fun a => a.h • MvPolynomial.X 0 + a.e • MvPolynomial.X 1
        map_add' := fun a b => by
          change (a.h + b.h) • _ + (a.e + b.e) • _ = _
          simp only [add_smul]; abel
        map_smul' := fun r a => by
          simp only [RingHom.id_apply]
          change (r * a.h) • _ + (r * a.e) • _ = _
          simp only [mul_smul, smul_add] }
  let ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] SymmetricAlgebra ℚ Aff1 :=
    MvPolynomial.aeval ![SymmetricAlgebra.ι ℚ Aff1 affH, SymmetricAlgebra.ι ℚ Aff1 affE]
  have hψφ : ∀ s : SymmetricAlgebra ℚ Aff1, ψ (φ s) = s := by
    intro s
    induction s using SymmetricAlgebra.induction with
    | algebraMap r => simp
    | ι a =>
      have h1 : φ (SymmetricAlgebra.ι ℚ Aff1 a) =
          a.h • MvPolynomial.X 0 + a.e • MvPolynomial.X 1 :=
        SymmetricAlgebra.lift_ι_apply _ a
      rw [h1, map_add, map_smul, map_smul]
      simp only [ψ, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        ← map_smul, ← map_add, ← aff1_decomp]
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  -- Prove `pbwSym (ψ p) = 0 → p = 0` for `p : MvPolynomial (Fin 2) ℚ`
  have hinj_mv : ∀ p : MvPolynomial (Fin 2) ℚ, pbwSym ℚ Aff1 (ψ p) = 0 → p = 0 := by
    intro p hp
    by_contra hpne
    -- Pick maximum `a = m 0` among all `m ∈ p.support` with a fixed `b = m 1`
    have hsupp_ne : p.support.Nonempty := by
      rwa [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
    obtain ⟨m0, hm0_mem⟩ := hsupp_ne
    let b0 : ℕ := m0 1
    let sb : Finset (Fin 2 →₀ ℕ) := p.support.filter (fun m => m 1 = b0)
    have hsb_ne : sb.Nonempty := ⟨m0, Finset.mem_filter.mpr ⟨hm0_mem, rfl⟩⟩
    obtain ⟨mMax, hmMax_mem, hmMax_max⟩ := sb.exists_max_image (fun m => m 0) hsb_ne
    have hdeg_mon : ∀ m : Fin 2 →₀ ℕ,
        ∃ Q : Polynomial ℚ, Q.Monic ∧ Q.natDegree = m 0 ∧
          ∀ k : ℕ,
            UniversalEnvelopingAlgebra.lift ℚ affRep
                (pbwSym ℚ Aff1 (ψ (MvPolynomial.monomial m 1))) (Polynomial.X ^ k) =
              Polynomial.C (Q.eval (k : ℚ)) * Polynomial.X ^ (k + m 1) := by
      intro m
      let a := m 0
      let b := m 1
      have hψm : ψ (MvPolynomial.monomial m 1) =
          SymmetricAlgebra.ι ℚ Aff1 affH ^ a * SymmetricAlgebra.ι ℚ Aff1 affE ^ b := by
        simp [ψ, MvPolynomial.aeval_monomial, Fin.prod_univ_two, a, b]
      let y : Fin (a + b) → Aff1 := fun i => if i.val < a then affH else affE
      have hy_prod : (∏ i : Fin (a + b), SymmetricAlgebra.ι ℚ Aff1 (y i)) =
          SymmetricAlgebra.ι ℚ Aff1 affH ^ a * SymmetricAlgebra.ι ℚ Aff1 affE ^ b := by
        rw [← (finSumFinEquiv (m := a) (n := b)).prod_comp, Fintype.prod_sum_type]
        congr 1
        · have : ∀ i : Fin a, y (finSumFinEquiv (Sum.inl i)) = affH := fun i => by simp [y]
          simp_rw [this]; simp
        · have : ∀ i : Fin b, y (finSumFinEquiv (Sum.inr i)) = affE := fun i => by
            simp [y]
          simp_rw [this]; simp
      rw [hψm, ← hy_prod, pbwSym_prod]
      -- Each permutation gives a monic polynomial of degree `a`, so their average is monic of degree `a`!
      have hper : ∀ σ : Equiv.Perm (Fin (a + b)),
          ∃ P : Polynomial ℚ, P.Monic ∧ P.natDegree = a ∧
            ∀ k : ℕ,
              UniversalEnvelopingAlgebra.lift ℚ affRep
                  (uProd (R := ℚ) (List.ofFn (fun i : Fin (a + b) => y (σ i)))) (Polynomial.X ^ k) =
                Polynomial.C (P.eval (k : ℚ)) * Polynomial.X ^ (k + b) := by
        intro σ
        have hmem : ∀ z ∈ List.ofFn (fun i : Fin (a + b) => y (σ i)), z = affH ∨ z = affE := by
          intro z hz
          rw [List.mem_ofFn] at hz
          rcases hz with ⟨i, rfl⟩
          dsimp [y]; split_ifs <;> simp
        have hperm : (List.ofFn (fun i : Fin (a + b) => y (σ i))).Perm (List.ofFn y) := by
          have h1 : List.ofFn (fun i : Fin (a + b) => y (σ i)) =
              (List.ofFn σ).map y := by simp [List.map_ofFn, Function.comp_def]
          have h2 : List.ofFn y = (List.ofFn id).map y := by simp [List.map_ofFn]
          rw [h1, h2]
          apply List.Perm.map
          rw [List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr σ.injective)
            (List.nodup_ofFn.mpr Function.injective_id)]
          intro i
          simp only [List.mem_ofFn, id_eq]
          exact ⟨fun _ => ⟨i, rfl⟩, fun _ => ⟨σ.symm i, σ.apply_symm_apply i⟩⟩
        have hy_rep : List.ofFn y = List.replicate a affH ++ List.replicate b affE := by
          refine List.ext_get (by simp) (fun i hi1 hi2 => ?_)
          simp only [List.get_eq_getElem, List.getElem_ofFn]
          by_cases hia : i < a
          · rw [List.getElem_append_left (by simp [hia])]; simp [y, hia]
          · rw [List.getElem_append_right (by simp; omega)]; simp [y, hia]
        have hne : affH ≠ affE := fun h => by
          have := congrArg Aff1.h h; norm_num [affH, affE] at this
        have hcntH : (List.ofFn (fun i : Fin (a + b) => y (σ i))).count affH = a := by
          rw [hperm.count_eq, hy_rep, List.count_append, List.count_replicate_self,
            List.count_replicate]
          simp [hne.symm]
        have hcntE : (List.ofFn (fun i : Fin (a + b) => y (σ i))).count affE = b := by
          rw [hperm.count_eq, hy_rep, List.count_append, List.count_replicate_self,
            List.count_replicate]
          simp [hne]
        have hact := affRep_word_action _ hmem
        rw [hcntH, hcntE] at hact
        exact hact
      choose P hPmon hPdeg hPeval using hper
      let Q : Polynomial ℚ :=
        Polynomial.C (((a + b).factorial : ℚ)⁻¹) * ∑ σ : Equiv.Perm (Fin (a + b)), P σ
      have hQ_coeff : Q.coeff a = 1 := by
        dsimp [Q]
        rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
        have hlead : ∀ σ : Equiv.Perm (Fin (a + b)), (P σ).coeff a = 1 := fun σ => by
          rw [← hPdeg σ]; exact (hPmon σ).leadingCoeff
        simp_rw [hlead]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
      have hQ_deg_le : Q.natDegree ≤ a := by
        dsimp [Q]
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun σ _ => (hPdeg σ).le)
      have hQ_deg : Q.natDegree = a := le_antisymm hQ_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hQ_coeff]; norm_num))
      have hQ_mon : Q.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg, hQ_coeff]
      refine ⟨Q, hQ_mon, hQ_deg, fun k => ?_⟩
      dsimp [symProduct]
      rw [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
      simp_rw [← uProd_ofFn, hPeval _ k]
      dsimp [Q]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, map_mul, map_sum,
        mul_assoc, Finset.sum_mul, Polynomial.smul_eq_C_mul, Finset.mul_sum]
    choose Q hQmon hQdeg hQeval using hdeg_mon
    -- Define the polynomial `R_b0 = ∑ m ∈ sb, C (coeff m p) * Q m`
    let Rpoly : Polynomial ℚ := ∑ m ∈ sb, Polynomial.C (MvPolynomial.coeff m p) * Q m
    have hR_eval_zero : ∀ k : ℕ, Rpoly.eval (k : ℚ) = 0 := by
      intro k
      have hact0 : UniversalEnvelopingAlgebra.lift ℚ affRep (pbwSym ℚ Aff1 (ψ p)) (Polynomial.X ^ k) = 0 := by
        rw [hp, map_zero, LinearMap.zero_apply]
      have hps : p = ∑ m ∈ p.support, MvPolynomial.coeff m p • MvPolynomial.monomial m 1 := by
        conv_lhs => rw [p.as_sum]
        refine Finset.sum_congr rfl (fun m _ => by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one])
      have hexp : UniversalEnvelopingAlgebra.lift ℚ affRep (pbwSym ℚ Aff1 (ψ p)) (Polynomial.X ^ k) =
          ∑ m ∈ p.support,
            Polynomial.C (MvPolynomial.coeff m p * (Q m).eval (k : ℚ)) * Polynomial.X ^ (k + m 1) := by
        conv_lhs => rw [hps]
        rw [map_sum, map_sum, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, hQeval m k,
          Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
      have hcoeff0 : (UniversalEnvelopingAlgebra.lift ℚ affRep (pbwSym ℚ Aff1 (ψ p)) (Polynomial.X ^ k)).coeff (k + b0) = 0 := by
        rw [hact0, Polynomial.coeff_zero]
      rw [hexp, Polynomial.finsetSum_coeff] at hcoeff0
      have hfilt :
          (∑ m ∈ p.support,
            (Polynomial.C (MvPolynomial.coeff m p * (Q m).eval (k : ℚ)) *
              Polynomial.X ^ (k + m 1)).coeff (k + b0)) = Rpoly.eval (k : ℚ) := by
        dsimp [Rpoly, sb]
        rw [Polynomial.eval_finsetSum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases hmb : m 1 = b0
        · have heq : k + b0 = k + m 1 := by omega
          simp [hmb, heq]
        · simp [hmb, Ne.symm hmb]
      rw [← hfilt]
      exact hcoeff0
    have hR_zero : Rpoly = 0 := by
      by_contra hRne
      have hinf : Set.Infinite {x : ℚ | Rpoly.eval x = 0} :=
        Set.infinite_of_injective_forall_mem Nat.cast_injective hR_eval_zero
      have hfin : {x : ℚ | Rpoly.eval x = 0}.Finite := by
        refine (Rpoly.roots.toFinset.finite_toSet).subset (fun x hx => ?_)
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hRne]
        exact hx
      exact hinf hfin
    -- Extract the coefficient of `X^(mMax 0)` in `Rpoly`: it equals `coeff mMax p ≠ 0`!
    have hcoeff_max : Rpoly.coeff (mMax 0) = MvPolynomial.coeff mMax p := by
      dsimp [Rpoly]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single mMax]
      · rw [Polynomial.coeff_C_mul, ← hQdeg mMax, ← Polynomial.leadingCoeff, (hQmon mMax).leadingCoeff, mul_one]
      · intro m hm hne
        have hm_b : m 1 = b0 := (Finset.mem_filter.mp hm).2
        have hMax_b : mMax 1 = b0 := (Finset.mem_filter.mp hmMax_mem).2
        have hlt : m 0 < mMax 0 := by
          have hle := hmMax_max m hm
          rcases lt_or_eq_of_le hle with h | h
          · exact h
          · exfalso
            apply hne
            ext i
            fin_cases i
            · exact h
            · exact hm_b.trans hMax_b.symm
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQdeg m]; exact hlt),
          mul_zero]
      · intro hnot; exact absurd hmMax_mem hnot
    have hne0 : MvPolynomial.coeff mMax p ≠ 0 :=
      MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hmMax_mem).1
    rw [hR_zero, Polynomial.coeff_zero] at hcoeff_max
    exact hne0 hcoeff_max.symm
  intro s₁ s₂ h
  have hsub : pbwSym ℚ Aff1 (s₁ - s₂) = 0 := by rw [map_sub, h, sub_self]
  rw [← hψφ (s₁ - s₂)] at hsub
  have hz := hinj_mv (φ (s₁ - s₂)) hsub
  have : s₁ - s₂ = 0 := by rw [← hψφ (s₁ - s₂), hz, map_zero]
  exact sub_eq_zero.mp this

private noncomputable def affWordSpan (d : ℕ) : Submodule ℚ (UniversalEnvelopingAlgebra ℚ Aff1) :=
  Submodule.span ℚ {u | ∃ l : List Aff1, l.length < d ∧
    (∀ z ∈ l, z = affH ∨ z = affE) ∧ u = uProd (R := ℚ) l}

private lemma affWordSpan_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : affWordSpan d₁ ≤ affWordSpan d₂ := by
  refine Submodule.span_mono ?_
  rintro u ⟨l, hl, hmem, rfl⟩
  exact ⟨l, lt_of_lt_of_le hl h, hmem, rfl⟩

private lemma affWordSpan_mul_left (z : Aff1) (hz : z = affH ∨ z = affE) {d : ℕ}
    {u : UniversalEnvelopingAlgebra ℚ Aff1} (hu : u ∈ affWordSpan d) :
    UniversalEnvelopingAlgebra.ι ℚ z * u ∈ affWordSpan (d + 1) := by
  refine Submodule.span_induction (p := fun u _ => UniversalEnvelopingAlgebra.ι ℚ z * u ∈ affWordSpan (d + 1))
    ?_ (by simp)
    (fun u v _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv)
    (fun r u _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu) hu
  rintro _ ⟨l, hlen, hmem, rfl⟩
  refine Submodule.subset_span ⟨z :: l, by simp; omega, ?_, by simp⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact hz
  · exact hmem w hw

private lemma affWordSpan_mul_right_powE (b : ℕ) {d : ℕ}
    {u : UniversalEnvelopingAlgebra ℚ Aff1} (hu : u ∈ affWordSpan d) :
    u * UniversalEnvelopingAlgebra.ι ℚ affE ^ b ∈ affWordSpan (d + b) := by
  refine Submodule.span_induction
    (p := fun u _ => u * UniversalEnvelopingAlgebra.ι ℚ affE ^ b ∈ affWordSpan (d + b))
    ?_ (by simp)
    (fun u v _ _ hu hv => by rw [add_mul]; exact Submodule.add_mem _ hu hv)
    (fun r u _ hu => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu) hu
  rintro _ ⟨l, hlen, hmem, rfl⟩
  refine Submodule.subset_span ⟨l ++ List.replicate b affE, by simp; omega, ?_, ?_⟩
  · intro w hw
    rw [List.mem_append, List.mem_replicate] at hw
    rcases hw with hw | ⟨_, rfl⟩
    · exact hmem w hw
    · exact Or.inr rfl
  · simp [uProd]

private lemma affE_mul_powH_sub (a : ℕ) :
    UniversalEnvelopingAlgebra.ι ℚ affE * UniversalEnvelopingAlgebra.ι ℚ affH ^ a -
      UniversalEnvelopingAlgebra.ι ℚ affH ^ a * UniversalEnvelopingAlgebra.ι ℚ affE ∈
      affWordSpan (a + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hEH : UniversalEnvelopingAlgebra.ι ℚ affE * UniversalEnvelopingAlgebra.ι ℚ affH -
        UniversalEnvelopingAlgebra.ι ℚ affH * UniversalEnvelopingAlgebra.ι ℚ affE =
        -UniversalEnvelopingAlgebra.ι ℚ affE := by
      have := lie_ι_mul (R := ℚ) affE affH
      rw [aff_lie_E_H, map_neg] at this; rw [this]; abel
    have hsplit :
        UniversalEnvelopingAlgebra.ι ℚ affE * UniversalEnvelopingAlgebra.ι ℚ affH ^ (a + 1) -
          UniversalEnvelopingAlgebra.ι ℚ affH ^ (a + 1) * UniversalEnvelopingAlgebra.ι ℚ affE =
        (-UniversalEnvelopingAlgebra.ι ℚ affE) * UniversalEnvelopingAlgebra.ι ℚ affH ^ a +
          UniversalEnvelopingAlgebra.ι ℚ affH *
            (UniversalEnvelopingAlgebra.ι ℚ affE * UniversalEnvelopingAlgebra.ι ℚ affH ^ a -
              UniversalEnvelopingAlgebra.ι ℚ affH ^ a * UniversalEnvelopingAlgebra.ι ℚ affE) := by
      have hEH' : UniversalEnvelopingAlgebra.ι ℚ affE * UniversalEnvelopingAlgebra.ι ℚ affH =
          UniversalEnvelopingAlgebra.ι ℚ affH * UniversalEnvelopingAlgebra.ι ℚ affE -
            UniversalEnvelopingAlgebra.ι ℚ affE := by
        have := eq_add_of_sub_eq hEH
        rw [this]; abel
      rw [pow_succ', ← mul_assoc, hEH', sub_mul, mul_assoc, mul_assoc, mul_sub, neg_mul]
      abel
    rw [hsplit]
    refine Submodule.add_mem _ ?_ (affWordSpan_mul_left affH (Or.inl rfl) ih)
    have h1 : (-UniversalEnvelopingAlgebra.ι ℚ affE) * UniversalEnvelopingAlgebra.ι ℚ affH ^ a =
        -uProd (R := ℚ) (affE :: List.replicate a affH) := by
      simp [uProd, neg_mul]
    rw [h1]
    refine Submodule.neg_mem _ (Submodule.subset_span ⟨affE :: List.replicate a affH, by simp, ?_, rfl⟩)
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr rfl
    · rw [List.mem_replicate] at hw; exact Or.inl hw.2

private lemma aff1_word_sub_normal (l : List Aff1) (hl : ∀ z ∈ l, z = affH ∨ z = affE) :
    uProd (R := ℚ) l -
      UniversalEnvelopingAlgebra.ι ℚ affH ^ (l.count affH) *
        UniversalEnvelopingAlgebra.ι ℚ affE ^ (l.count affE) ∈
      affWordSpan l.length := by
  have hne : affH ≠ affE := fun h => by
    have := congrArg Aff1.h h; norm_num [affH, affE] at this
  induction l with
  | nil => simp
  | cons x t ih =>
    have hx := hl x List.mem_cons_self
    have ht : ∀ z ∈ t, z = affH ∨ z = affE := fun z hz => hl z (List.mem_cons_of_mem _ hz)
    have hcnt_sum : t.count affH + t.count affE = t.length := by
      clear ih hx hl
      revert ht
      induction t with
      | nil => intro _; simp
      | cons w s ihs =>
        intro ht
        rcases ht w List.mem_cons_self with rfl | rfl
        · have hs := ihs (fun z hz => ht z (List.mem_cons_of_mem _ hz))
          simp only [List.count_cons_self, List.count_cons_of_ne hne, List.length_cons]
          omega
        · have hs := ihs (fun z hz => ht z (List.mem_cons_of_mem _ hz))
          simp only [List.count_cons_self, List.count_cons_of_ne hne.symm, List.length_cons]
          omega
    rcases hx with rfl | rfl
    · have hcntH : (affH :: t).count affH = t.count affH + 1 := by simp
      have hcntE : (affH :: t).count affE = t.count affE := by simp [hne]
      rw [hcntH, hcntE, uProd_cons, pow_succ', mul_assoc, ← mul_sub]
      exact affWordSpan_mul_left affH (Or.inl rfl) (ih ht)
    · have hcntH : (affE :: t).count affH = t.count affH := by simp [hne.symm]
      have hcntE : (affE :: t).count affE = t.count affE + 1 := by simp
      rw [hcntH, hcntE, uProd_cons]
      have hsplit :
          UniversalEnvelopingAlgebra.ι ℚ affE * uProd (R := ℚ) t -
            UniversalEnvelopingAlgebra.ι ℚ affH ^ t.count affH *
              UniversalEnvelopingAlgebra.ι ℚ affE ^ (t.count affE + 1) =
          UniversalEnvelopingAlgebra.ι ℚ affE *
              (uProd (R := ℚ) t -
                UniversalEnvelopingAlgebra.ι ℚ affH ^ t.count affH *
                  UniversalEnvelopingAlgebra.ι ℚ affE ^ t.count affE) +
            (UniversalEnvelopingAlgebra.ι ℚ affE * UniversalEnvelopingAlgebra.ι ℚ affH ^ t.count affH -
              UniversalEnvelopingAlgebra.ι ℚ affH ^ t.count affH * UniversalEnvelopingAlgebra.ι ℚ affE) *
              UniversalEnvelopingAlgebra.ι ℚ affE ^ t.count affE := by
        rw [pow_succ', mul_sub, sub_mul]
        simp only [mul_assoc]
        abel
      rw [hsplit]
      refine Submodule.add_mem _ (affWordSpan_mul_left affE (Or.inr rfl) (ih ht)) ?_
      have h2 := affWordSpan_mul_right_powE (t.count affE) (affE_mul_powH_sub (t.count affH))
      have hdeg : t.count affH + 1 + t.count affE = (affE :: t).length := by simp; omega
      rwa [hdeg] at h2

private lemma pbwSym_aff1_surjective : Function.Surjective (pbwSym ℚ Aff1) := by
  let Rng : Submodule ℚ (UniversalEnvelopingAlgebra ℚ Aff1) := LinearMap.range (pbwSym ℚ Aff1)
  have hspan_le : ∀ d : ℕ, affWordSpan d ≤ Rng := by
    intro d
    induction d with
    | zero =>
      rw [affWordSpan, Submodule.span_le]
      rintro _ ⟨l, hl, _, _⟩
      omega
    | succ d ih =>
      -- Step 1: Every `ι H ^ a * ι E ^ b` with `a + b = d` is in `Rng`
      have hHE : ∀ a b : ℕ, a + b = d →
          UniversalEnvelopingAlgebra.ι ℚ affH ^ a * UniversalEnvelopingAlgebra.ι ℚ affE ^ b ∈ Rng := by
        intro a b hab
        let y : Fin (a + b) → Aff1 := fun i => if i.val < a then affH else affE
        have hsym_mem : symProduct (R := ℚ) y ∈ Rng :=
          ⟨∏ i : Fin (a + b), SymmetricAlgebra.ι ℚ Aff1 (y i), pbwSym_prod ℚ Aff1 y⟩
        have hdiff_mem : ∀ σ : Equiv.Perm (Fin (a + b)),
            uProd (R := ℚ) (List.ofFn (fun i : Fin (a + b) => y (σ i))) -
              UniversalEnvelopingAlgebra.ι ℚ affH ^ a * UniversalEnvelopingAlgebra.ι ℚ affE ^ b ∈ Rng := by
          intro σ
          have hmem : ∀ z ∈ List.ofFn (fun i : Fin (a + b) => y (σ i)), z = affH ∨ z = affE := by
            intro z hz; rw [List.mem_ofFn] at hz; rcases hz with ⟨i, rfl⟩
            dsimp [y]; split_ifs <;> simp
          have hperm : (List.ofFn (fun i : Fin (a + b) => y (σ i))).Perm (List.ofFn y) := by
            have h1 : List.ofFn (fun i : Fin (a + b) => y (σ i)) = (List.ofFn σ).map y := by
              simp [List.map_ofFn, Function.comp_def]
            have h2 : List.ofFn y = (List.ofFn id).map y := by
              simp [List.map_ofFn]
            rw [h1, h2]
            apply List.Perm.map
            rw [List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr σ.injective)
              (List.nodup_ofFn.mpr Function.injective_id)]
            intro i
            simp only [List.mem_ofFn, id_eq]
            exact ⟨fun _ => ⟨i, rfl⟩, fun _ => ⟨σ.symm i, σ.apply_symm_apply i⟩⟩
          have hy_rep : List.ofFn y = List.replicate a affH ++ List.replicate b affE := by
            refine List.ext_get (by simp) (fun i hi1 hi2 => ?_)
            simp only [List.get_eq_getElem, List.getElem_ofFn]
            by_cases hia : i < a
            · rw [List.getElem_append_left (by simp [hia])]; simp [y, hia]
            · rw [List.getElem_append_right (by simp; omega)]; simp [y, hia]
          have hne : affH ≠ affE := fun h => by
            have := congrArg Aff1.h h; norm_num [affH, affE] at this
          have hcntH : (List.ofFn (fun i : Fin (a + b) => y (σ i))).count affH = a := by
            rw [hperm.count_eq, hy_rep, List.count_append, List.count_replicate_self,
              List.count_replicate]
            simp [hne.symm]
          have hcntE : (List.ofFn (fun i : Fin (a + b) => y (σ i))).count affE = b := by
            rw [hperm.count_eq, hy_rep, List.count_append, List.count_replicate_self,
              List.count_replicate]
            simp [hne]
          have hnorm := aff1_word_sub_normal _ hmem
          rw [hcntH, hcntE, List.length_ofFn] at hnorm
          exact ih (hab ▸ hnorm)
        have hsum_diff : symProduct (R := ℚ) y -
            UniversalEnvelopingAlgebra.ι ℚ affH ^ a * UniversalEnvelopingAlgebra.ι ℚ affE ^ b ∈ Rng := by
          dsimp [symProduct]
          have h1 : UniversalEnvelopingAlgebra.ι ℚ affH ^ a * UniversalEnvelopingAlgebra.ι ℚ affE ^ b =
              (((a + b).factorial : ℚ)⁻¹) •
                ∑ _σ : Equiv.Perm (Fin (a + b)),
                  UniversalEnvelopingAlgebra.ι ℚ affH ^ a * UniversalEnvelopingAlgebra.ι ℚ affE ^ b := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]
          nth_rw 1 [h1]
          rw [← smul_sub, ← Finset.sum_sub_distrib]
          refine Submodule.smul_mem Rng _ (Submodule.sum_mem Rng (fun σ _ => ?_))
          rw [← uProd_ofFn]
          exact hdiff_mem σ
        have : UniversalEnvelopingAlgebra.ι ℚ affH ^ a * UniversalEnvelopingAlgebra.ι ℚ affE ^ b =
            symProduct (R := ℚ) y -
              (symProduct (R := ℚ) y -
                UniversalEnvelopingAlgebra.ι ℚ affH ^ a * UniversalEnvelopingAlgebra.ι ℚ affE ^ b) := by
          abel
        rw [this]
        exact Submodule.sub_mem Rng hsym_mem hsum_diff
      -- Step 2: Every word of length `< d + 1` is in `Rng`
      rw [affWordSpan, Submodule.span_le]
      rintro _ ⟨l, hlen, hmem, rfl⟩
      by_cases hlt : l.length < d
      · exact ih (Submodule.subset_span ⟨l, hlt, hmem, rfl⟩)
      · have heq : l.length = d := by omega
        have hnorm := aff1_word_sub_normal l hmem
        rw [heq] at hnorm
        have hcnt_sum : l.count affH + l.count affE = d := by
          rw [← heq]
          have hne : affH ≠ affE := fun h => by
            have := congrArg Aff1.h h; norm_num [affH, affE] at this
          clear hlen hlt heq hnorm
          induction l with
          | nil => simp
          | cons w s ihs =>
            rcases hmem w List.mem_cons_self with rfl | rfl
            · have hs := ihs (fun z hz => hmem z (List.mem_cons_of_mem _ hz))
              simp only [List.count_cons_self, List.count_cons_of_ne hne, List.length_cons]
              omega
            · have hs := ihs (fun z hz => hmem z (List.mem_cons_of_mem _ hz))
              simp only [List.count_cons_self, List.count_cons_of_ne hne.symm, List.length_cons]
              omega
        have h2 := hHE (l.count affH) (l.count affE) hcnt_sum
        have : uProd (R := ℚ) l =
            (uProd (R := ℚ) l -
              UniversalEnvelopingAlgebra.ι ℚ affH ^ l.count affH *
                UniversalEnvelopingAlgebra.ι ℚ affE ^ l.count affE) +
            UniversalEnvelopingAlgebra.ι ℚ affH ^ l.count affH *
              UniversalEnvelopingAlgebra.ι ℚ affE ^ l.count affE := by abel
        rw [this]
        exact Submodule.add_mem Rng (ih hnorm) h2
  -- Step 3: Every element of `U(Aff1)` lies in `⋃ d, affWordSpan d`
  have hmem_all : ∀ x : UniversalEnvelopingAlgebra ℚ Aff1, ∃ d : ℕ, x ∈ affWordSpan d := by
    intro x
    obtain ⟨t, rfl⟩ := (RingCon.mk'_surjective (c := UniversalEnvelopingAlgebra.ringCon ℚ Aff1)) x
    induction t using TensorAlgebra.induction with
    | algebraMap r =>
      refine ⟨1, ?_⟩
      change UniversalEnvelopingAlgebra.mkAlgHom ℚ Aff1 (algebraMap ℚ _ r) ∈ affWordSpan 1
      have h1 : UniversalEnvelopingAlgebra.mkAlgHom ℚ Aff1 (algebraMap ℚ _ r) = r • (1 : UniversalEnvelopingAlgebra ℚ Aff1) := by
        rw [AlgHom.commutes, Algebra.smul_def, mul_one]
      rw [h1]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], by simp, by simp, rfl⟩)
    | ι a =>
      refine ⟨2, ?_⟩
      change UniversalEnvelopingAlgebra.ι ℚ a ∈ affWordSpan 2
      rw [aff1_decomp a, map_add, map_smul, map_smul]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ a.h (Submodule.subset_span ⟨[affH], by simp, by simp, by simp⟩))
        (Submodule.smul_mem _ a.e (Submodule.subset_span ⟨[affE], by simp, by simp, by simp⟩))
    | mul t₁ t₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨d₁, h₁⟩
      rcases ih₂ with ⟨d₂, h₂⟩
      refine ⟨d₁ + d₂, ?_⟩
      rw [map_mul]
      refine Submodule.span_induction
        (p := fun u _ => u * UniversalEnvelopingAlgebra.mkAlgHom ℚ Aff1 t₂ ∈ affWordSpan (d₁ + d₂))
        ?_ (by simp)
        (fun u v _ _ hu hv => by rw [add_mul]; exact Submodule.add_mem _ hu hv)
        (fun r u _ hu => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu) h₁
      rintro _ ⟨l₁, hl₁, hm₁, rfl⟩
      refine Submodule.span_induction
        (p := fun v _ => uProd (R := ℚ) l₁ * v ∈ affWordSpan (d₁ + d₂))
        ?_ (by simp)
        (fun u v _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv)
        (fun r u _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu) h₂
      rintro _ ⟨l₂, hl₂, hm₂, rfl⟩
      refine Submodule.subset_span ⟨l₁ ++ l₂, by simp; omega, ?_, by simp⟩
      intro w hw
      rw [List.mem_append] at hw
      exact hw.elim (hm₁ w) (hm₂ w)
    | add t₁ t₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨d₁, h₁⟩
      rcases ih₂ with ⟨d₂, h₂⟩
      refine ⟨max d₁ d₂, ?_⟩
      rw [map_add]
      exact Submodule.add_mem _ (affWordSpan_mono (le_max_left _ _) h₁)
        (affWordSpan_mono (le_max_right _ _) h₂)
  intro x
  rcases hmem_all x with ⟨d, hd⟩
  exact hspan_le d hd

private lemma part4_nonabelian_witness :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℚ L)
      (ePBW : SymmetricAlgebra ℚ L ≃ₗ[ℚ] UniversalEnvelopingAlgebra ℚ L)
      (x y : L),
      (∀ {n : ℕ} (z : Fin n → L),
        ePBW (∏ i : Fin n, SymmetricAlgebra.ι ℚ L (z i)) = symProduct z) ∧
      ⁅y, ⁅y, x⁆⁆ ≠ 0 ∧
      ((1 / 6 : ℚ) • SymmetricAlgebra.ι ℚ L ⁅y, ⁅y, x⁆⁆) ≠ 0 ∧
      ePBW.symm (UniversalEnvelopingAlgebra.ι ℚ x * ePBW (SymmetricAlgebra.ι ℚ L y ^ 2)) =
        SymmetricAlgebra.ι ℚ L x * SymmetricAlgebra.ι ℚ L y ^ 2 +
          SymmetricAlgebra.ι ℚ L ⁅x, y⁆ * SymmetricAlgebra.ι ℚ L y +
          (1 / 6 : ℚ) • SymmetricAlgebra.ι ℚ L ⁅y, ⁅y, x⁆⁆ := by
  let ePBW : SymmetricAlgebra ℚ Aff1 ≃ₗ[ℚ] UniversalEnvelopingAlgebra ℚ Aff1 :=
    LinearEquiv.ofBijective (pbwSym ℚ Aff1) ⟨pbwSym_aff1_injective, pbwSym_aff1_surjective⟩
  refine ⟨Aff1, inferInstance, inferInstance, ePBW, affE, affH,
    fun {n} z => pbwSym_prod ℚ Aff1 z, ?_, ?_, ?_⟩
  · rw [aff_lie_H_E, aff_lie_H_E]
    exact affE_ne_zero
  · rw [aff_lie_H_E, aff_lie_H_E]
    intro h0
    let evalE : SymmetricAlgebra ℚ Aff1 →ₐ[ℚ] ℚ :=
      SymmetricAlgebra.lift
        { toFun := fun a => a.e
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hval := congrArg evalE h0
    rw [map_smul, map_zero, SymmetricAlgebra.lift_ι_apply] at hval
    norm_num [affE] at hval
  · apply ePBW.injective
    rw [ePBW.apply_symm_apply]
    change UniversalEnvelopingAlgebra.ι ℚ affE * pbwSym ℚ Aff1 (SymmetricAlgebra.ι ℚ Aff1 affH ^ 2) =
      pbwSym ℚ Aff1 _
    rw [pbwSym_bernoulli_pow ℚ Aff1 affE affH 2]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      Nat.cast_ofNat, bernoulli_zero, bernoulli_one, bernoulli_two,
      List.replicate_zero, List.replicate_succ, iterAd, aff_lie_H_E, aff_lie_E_H,
      Nat.sub_zero, Nat.sub_self, pow_zero, mul_one]
    have hneg : SymmetricAlgebra.ι ℚ Aff1 (-affE) = -SymmetricAlgebra.ι ℚ Aff1 affE := map_neg _ _
    rw [hneg]
    norm_num

end NonAbelianWitness

end OMA.P_mo_240083

theorem OMA.solution : type_of% @OMA.S_mo_240083.main := by
  open OMA.P_mo_240083 in
  refine ⟨fun R L _ _ _ _ => ?_, part4_nonabelian_witness⟩
  open OMA.P_mo_240083 in
  refine ⟨pbwSym R L, ⟨fun {n} y => pbwSym_prod R L y, pbwSym_one R L, pbwSym_ι R L,
    fun x {n} y => pbwSym_bernoulliStarMonomial R L x y,
    fun x y n => pbwSym_bernoulli_pow R L x y n,
    fun ePBW hePBW x {n} y => by
      apply ePBW.injective
      rw [ePBW.apply_symm_apply]
      change UniversalEnvelopingAlgebra.ι R x * ePBW.toLinearMap _ = ePBW.toLinearMap _
      rw [hePBW]
      exact pbwSym_bernoulliStarMonomial R L x y,
    fun x {n} y => pbwSym_equivariant R L x y⟩,
    fun g hg => pbwSym_unique R L g (pbwSym R L) hg.1 (fun {n} y => pbwSym_prod R L y)⟩
