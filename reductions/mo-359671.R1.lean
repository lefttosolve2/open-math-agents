import OMAStatements.S_mo_359671

/-!
Source: https://mathoverflow.net/questions/359671 (user8253417).
The distortion criterion is suggested in the source discussion.
Credit: @Toolbloxindex (statement), @para1lel (Lean reduction).
-/

namespace OMA.R_mo_359671_R1

open OMA.S_mo_359671

private abbrev LinearGroup (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) (LaurentPolynomial ℤ)
private abbrev Term (n : ℕ) := Fin n × Fin n × ℤ × ℤ
private abbrev Terms (n : ℕ) := List (Term n)
private abbrev Key (n : ℕ) := Fin n × Fin n × ℤ
private abbrev Word (r : ℕ) := List (Fin r × Bool)

private def key {n : ℕ} (t : Term n) : Key n := (t.1, t.2.1, t.2.2.1)

private def coefficient {n : ℕ} (ts : Terms n) (p : Key n) : ℤ :=
  coefficientFromTerms ts p.1 p.2.1 p.2.2

private def represents {n : ℕ} (t : Terms n) (A : LinearGroup n) : Prop :=
  ∀ i j e, coefficientFromTerms t i j e =
    AddMonoidAlgebra.coeff ((A : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) i j) e

private theorem eq_of_rep {n : ℕ} {A B : LinearGroup n} {x y : Terms n}
    (hx : represents x A) (hy : represents y B)
    (he : ∀ k : Key n, coefficient x k = coefficient y k) : A = B := by
  apply (Matrix.GeneralLinearGroup.ext_iff _ _).mpr
  intro i j
  apply AddMonoidAlgebra.coeff_injective
  ext e
  exact (hx i j e).symm.trans ((he (i, j, e)).trans (hy i j e))

private theorem coefficient_absent {n : ℕ} (ts : Terms n) (p : Key n)
    (h : ∀ t ∈ ts, key t ≠ p) : coefficient ts p = 0 := by
  rcases p with ⟨i, j, e⟩
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    have ha := h a List.mem_cons_self
    have htail := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hn : ¬ (a.1 = i ∧ a.2.1 = j ∧ a.2.2.1 = e) := by
      rintro ⟨hi, hj, he⟩
      exact ha (by simp [key, hi, hj, he])
    simpa only [coefficient, coefficientFromTerms, List.map_cons, List.sum_cons, if_neg hn,
      zero_add] using htail

private def sameCoefficients {n : ℕ} (x y : Terms n) : Bool :=
  (x ++ y).all fun t => decide (coefficient x (key t) = coefficient y (key t))

private theorem sameCoefficients_spec {n : ℕ} (x y : Terms n) :
    sameCoefficients x y = true ↔ ∀ p : Key n, coefficient x p = coefficient y p := by
  simp only [sameCoefficients, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h p
    by_cases he : ∃ t ∈ x ++ y, key t = p
    · obtain ⟨t, ht, rfl⟩ := he
      exact h t ht
    · rw [coefficient_absent x p (fun t ht hk => he ⟨t, List.mem_append_left _ ht, hk⟩),
        coefficient_absent y p (fun t ht hk => he ⟨t, List.mem_append_right _ ht, hk⟩)]
  · intro h t _
    exact h (key t)

private def integerParts (z : ℤ) : ℕ × ℕ :=
  match z with
  | .ofNat n => (n, 0)
  | .negSucc n => (0, n + 1)

private theorem integerParts_spec (z : ℤ) :
    (integerParts z).1 - ((integerParts z).2 : ℤ) = z := by
  cases z <;> simp [integerParts, Int.negSucc_eq]

open Primrec in
private theorem prim_integerParts : Primrec integerParts := by
  let positive (n : ℕ) : ℕ × ℕ := (n.div2, 0)
  let negative (n : ℕ) : ℕ × ℕ := (0, n.div2 + 1)
  have hn : Primrec negative := (const 0).pair (Primrec.succ.comp nat_div2)
  have hp : Primrec positive := nat_div2.pair (const 0)
  refine ((cond nat_bodd hn hp).comp Primrec.encode).of_eq fun z => ?_
  cases z with
  | ofNat n =>
    change (bif Nat.bodd (2 * n) then negative (2 * n) else positive (2 * n)) = (n, 0)
    simp [positive, Nat.div2_val, Nat.bodd_mul]
  | negSucc n =>
    change (bif Nat.bodd (2 * n + 1) then negative (2 * n + 1) else positive (2 * n + 1)) = (0, n + 1)
    simp [negative, Nat.div2_val, Nat.bodd_mul]
    omega

open Primrec in
private theorem prim_int_subNatNat : Primrec₂ Int.subNatNat := by
  have hx : Primrec (fun p : ℕ × ℕ => 2 * (p.1 - p.2)) :=
    nat_double.comp (nat_sub.comp fst snd)
  have hy : Primrec (fun p : ℕ × ℕ => 2 * ((p.2 - p.1) - 1) + 1) :=
    nat_double_succ.comp (nat_sub.comp (nat_sub.comp snd fst) (const 1))
  change Primrec (fun p : ℕ × ℕ => Int.subNatNat p.1 p.2)
  apply encode_iff.mp
  refine (Primrec.ite (nat_le.comp snd fst) hx hy).of_eq fun ⟨a, b⟩ => ?_
  by_cases h : b ≤ a
  · simp only [if_pos h, Int.subNatNat_of_le h]
    rfl
  · have hab : a < b := Nat.lt_of_not_ge h
    simp only [if_neg h, Int.subNatNat_of_lt hab]
    rfl

open Primrec in
private theorem prim_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have hp : Primrec (fun p : ℤ × ℤ => (integerParts p.1).1 + (integerParts p.2).1) :=
    nat_add.comp (fst.comp (prim_integerParts.comp fst)) (fst.comp (prim_integerParts.comp snd))
  have hn : Primrec (fun p : ℤ × ℤ => (integerParts p.1).2 + (integerParts p.2).2) :=
    nat_add.comp (snd.comp (prim_integerParts.comp fst)) (snd.comp (prim_integerParts.comp snd))
  change Primrec (fun p : ℤ × ℤ => p.1 + p.2)
  refine (prim_int_subNatNat.comp hp hn).of_eq fun ⟨a, b⟩ => ?_
  rw [Int.subNatNat_eq_coe]
  push_cast
  calc
    _ = ((integerParts a).1 - (integerParts a).2 : ℤ) +
        ((integerParts b).1 - (integerParts b).2 : ℤ) := by ring
    _ = _ := by rw [integerParts_spec, integerParts_spec]

open Primrec in
private theorem prim_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  let pp (p : ℤ × ℤ) := (integerParts p.1).1
  let pn (p : ℤ × ℤ) := (integerParts p.1).2
  let qp (p : ℤ × ℤ) := (integerParts p.2).1
  let qn (p : ℤ × ℤ) := (integerParts p.2).2
  have hpp : Primrec pp := fst.comp (prim_integerParts.comp fst)
  have hpn : Primrec pn := snd.comp (prim_integerParts.comp fst)
  have hqp : Primrec qp := fst.comp (prim_integerParts.comp snd)
  have hqn : Primrec qn := snd.comp (prim_integerParts.comp snd)
  change Primrec (fun p : ℤ × ℤ => p.1 * p.2)
  refine (prim_int_subNatNat.comp
    (nat_add.comp (nat_mul.comp hpp hqp) (nat_mul.comp hpn hqn))
    (nat_add.comp (nat_mul.comp hpp hqn) (nat_mul.comp hpn hqp))).of_eq fun ⟨a,b⟩ => ?_
  dsimp [pp, pn, qp, qn]
  rw [Int.subNatNat_eq_coe]
  push_cast
  calc
    _ = ((integerParts a).1 - (integerParts a).2 : ℤ) *
        ((integerParts b).1 - (integerParts b).2 : ℤ) := by ring
    _ = _ := by rw [integerParts_spec, integerParts_spec]

open Primrec in
private theorem prim_coefficient {n : ℕ} : Primrec₂ (@coefficient n) := by
  let entry (p : Key n) (t : Term n) : ℤ := if key t = p then t.2.2.2 else 0
  have hk : Primrec (@key n) := fst.pair ((fst.comp snd).pair (fst.comp (snd.comp snd)))
  have ht : Primrec₂ entry := by
    exact (Primrec.ite (Primrec.eq.comp (hk.comp snd) fst)
      (snd.comp (snd.comp (snd.comp snd))) (const 0)).to₂
  have hterms : Primrec fun p : Terms n × Key n => p.1.map (entry p.2) :=
    list_map fst (ht.comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right)
  have hsum : Primrec (fun t : List ℤ => t.sum) := by
    exact list_foldr Primrec.id (const 0)
      (prim_int_add.comp₂ (fst.comp₂ Primrec₂.right) (snd.comp₂ Primrec₂.right))
  change Primrec (fun p : Terms n × Key n => coefficient p.1 p.2)
  refine (hsum.comp hterms).of_eq fun p => ?_
  obtain ⟨ts, i, j, e⟩ := p
  simp [coefficient, coefficientFromTerms, entry, key, Prod.ext_iff]

open Primrec in
private theorem prim_any {α β : Type} [Primcodable α] [Primcodable β]
    {xs : α → List β} {test : α → β → Bool} (hx : Primrec xs) (ht : Primrec₂ test) :
    Primrec fun a => (xs a).any (test a) := by
  have hp : Primrec (fun p : List Bool => p.foldr (· || ·) false) :=
    list_foldr Primrec.id (const false)
      (Primrec.or.comp₂ (fst.comp₂ Primrec₂.right) (snd.comp₂ Primrec₂.right))
  refine (hp.comp (list_map hx ht)).of_eq fun a => ?_
  induction xs a with
  | nil => rfl
  | cons b bs ih => simp [ih]

open Primrec in
private theorem prim_sameCoefficients {n : ℕ} : Primrec₂ (@sameCoefficients n) := by
  let xy := Terms n × Terms n
  have hk : Primrec (@key n) := fst.pair ((fst.comp snd).pair (fst.comp (snd.comp snd)))
  have hx : Primrec (fun p : xy × Term n => coefficient p.1.1 (key p.2)) :=
    prim_coefficient.comp (fst.comp fst) (hk.comp snd)
  have hy : Primrec (fun p : xy × Term n => coefficient p.1.2 (key p.2)) :=
    prim_coefficient.comp (snd.comp fst) (hk.comp snd)
  have ht : Primrec₂ (fun (p : xy) (t : Term n) => decide (coefficient p.1 (key t) ≠ coefficient p.2 (key t))) :=
    ((Primrec.eq.comp hx hy).not.decide).to₂
  change Primrec (fun p : xy => sameCoefficients p.1 p.2)
  refine (Primrec.not.comp (prim_any list_append ht)).of_eq fun p => ?_
  cases h : sameCoefficients p.1 p.2 <;>
    simp_all [sameCoefficients, List.any_eq_true, List.all_eq_true]

private abbrev LaurentMatrix (n : ℕ) := Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)

private noncomputable def monomialMatrix {n : ℕ} (t : Term n) : LaurentMatrix n :=
  Matrix.single t.1 t.2.1 (AddMonoidAlgebra.single t.2.2.1 t.2.2.2)

private noncomputable def decodeMatrix {n : ℕ} (ts : Terms n) : LaurentMatrix n :=
  (ts.map monomialMatrix).sum

private theorem coeff_decodeMatrix {n : ℕ} (ts : Terms n) (i j : Fin n) (e : ℤ) :
    coefficientFromTerms ts i j e = AddMonoidAlgebra.coeff (decodeMatrix ts i j) e := by
  induction ts with
  | nil => simp [coefficientFromTerms, decodeMatrix]
  | cons t ts ih =>
    obtain ⟨row, col, exponent, c⟩ := t
    simp only [coefficientFromTerms, List.map_cons, List.sum_cons] at ih ⊢
    simp only [decodeMatrix, List.map_cons, List.sum_cons, Matrix.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]
    simp only [monomialMatrix, Matrix.single_apply, ite_and]
    split <;> rename_i hr
    · split <;> rename_i hc
      · exact congrArg (fun c => c + _) (Finsupp.single_apply : (Finsupp.single exponent c) e = _).symm
      · rfl
    · rfl

private theorem decodeMatrix_append {n : ℕ} (x y : Terms n) :
    decodeMatrix (x ++ y) = decodeMatrix x + decodeMatrix y := by
  simp [decodeMatrix]

private theorem exists_code {n : ℕ} (A : LaurentMatrix n) : ∃ ts : Terms n, decodeMatrix ts = A := by
  classical
  let indexes : Finset (Fin n × Fin n × ℤ) :=
    (Finset.univ : Finset (Fin n × Fin n)).biUnion fun ij =>
      ((A ij.1 ij.2).coeff.support).image fun e => (ij.1, ij.2, e)
  let entry (p : Key n) : Term n := (p.1, p.2.1, p.2.2, (A p.1 p.2.1).coeff p.2.2)
  refine ⟨indexes.toList.map entry, ?_⟩
  ext i j e
  rw [← coeff_decodeMatrix]
  simp only [coefficientFromTerms, List.map_map, Function.comp_def, entry]
  rw [Finset.sum_map_toList]
  by_cases hp : (i, j, e) ∈ indexes
  · rw [Finset.sum_eq_single_of_mem _ hp]
    · simp
    · intro q _ hq
      split
      · rename_i h
        obtain ⟨hi, hj, he⟩ := h
        exact (hq (Prod.ext hi (Prod.ext hj he))).elim
      · rfl
  · have hz : (A i j).coeff e = 0 := by
      by_contra hz
      apply hp
      exact Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_univ _,
        Finset.mem_image.mpr ⟨e, Finsupp.mem_support_iff.mpr hz, rfl⟩⟩
    rw [hz]
    apply Finset.sum_eq_zero
    intro q hq
    split
    · rename_i h
      obtain ⟨hi, hj, he⟩ := h
      have hkey : q = (i, j, e) := Prod.ext hi (Prod.ext hj he)
      exact (hp (hkey ▸ hq)).elim
    · rfl

private def productTerm {n : ℕ} (a b : Term n) : Terms n :=
  if a.2.1 = b.1 then [(a.1, b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 * b.2.2.2)] else []

private theorem decode_productTerm {n : ℕ} (a b : Term n) :
    decodeMatrix (productTerm a b) = monomialMatrix a * monomialMatrix b := by
  obtain ⟨i, j, e, c⟩ := a
  obtain ⟨j', k, e', c'⟩ := b
  by_cases h : j = j'
  · subst j'
    simp only [productTerm, if_true, decodeMatrix, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, monomialMatrix, Matrix.single_mul_single_same,
      AddMonoidAlgebra.single_mul_single]
  · simp [productTerm, decodeMatrix, monomialMatrix, h, Matrix.single_mul_single_of_ne]

private def productTerms {n : ℕ} (xs ys : Terms n) : Terms n :=
  xs.flatMap fun a => ys.flatMap (productTerm a)

private theorem decode_productTerms {n : ℕ} (xs ys : Terms n) :
    decodeMatrix (productTerms xs ys) = decodeMatrix xs * decodeMatrix ys := by
  have oneTerm (a : Term n) :
      decodeMatrix (ys.flatMap (productTerm a)) = monomialMatrix a * decodeMatrix ys := by
    induction ys with
    | nil => simp [decodeMatrix]
    | cons b ys ih =>
      change decodeMatrix (productTerm a b ++ ys.flatMap (productTerm a)) = _
      rw [decodeMatrix_append, decode_productTerm, ih]
      simp [decodeMatrix, mul_add]
  induction xs with
  | nil => simp [productTerms, decodeMatrix]
  | cons a xs ih =>
    change decodeMatrix (ys.flatMap (productTerm a) ++ productTerms xs ys) = _
    rw [decodeMatrix_append, oneTerm, ih]
    simp [decodeMatrix, add_mul]

open Primrec in
private theorem prim_productTerms {n : ℕ} : Primrec₂ (@productTerms n) := by
  let row : Term n → Fin n := Prod.fst
  let col (t : Term n) := t.2.1
  let exp (t : Term n) := t.2.2.1
  let coeff (t : Term n) := t.2.2.2
  have hr : Primrec row := fst
  have hc : Primrec col := fst.comp snd
  have he : Primrec exp := fst.comp (snd.comp snd)
  have ha : Primrec coeff := snd.comp (snd.comp snd)
  have hterm : Primrec₂ (@productTerm n) :=
    (Primrec.ite (Primrec.eq.comp (hc.comp fst) (hr.comp snd))
      (list_cons.comp ((hr.comp fst).pair ((hc.comp snd).pair
        ((prim_int_add.comp (he.comp fst) (he.comp snd)).pair
          (prim_int_mul.comp (ha.comp fst) (ha.comp snd))))) (const []))
      (const [])).to₂
  exact (list_flatMap fst (list_flatMap (snd.comp fst)
    (hterm.comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right)).to₂).to₂

open Primrec in
private theorem effective_eval {n r : ℕ} (g : Fin r → LinearGroup n) :
    ∃ eval : Word r → Terms n, Primrec eval ∧
      ∀ w, represents (eval w) (FreeGroup.lift g (FreeGroup.mk w)) := by
  classical
  let signed (a : Fin r × Bool) : LinearGroup n := cond a.2 (g a.1) (g a.1)⁻¹
  choose entry hentry using fun a => exists_code (signed a : LaurentMatrix n)
  obtain ⟨oneCode, hOne⟩ := exists_code (1 : LaurentMatrix n)
  have htable : Primrec entry := Primrec.dom_finite entry
  let eval (w : Word r) : Terms n := w.foldr (fun a acc => productTerms (entry a) acc) oneCode
  have hprim : Primrec eval :=
    list_foldr Primrec.id (const oneCode)
      (prim_productTerms.comp₂ (htable.comp₂ (fst.comp₂ Primrec₂.right)) (snd.comp₂ Primrec₂.right))
  have heval (w : Word r) : decodeMatrix (eval w) =
      (FreeGroup.lift g (FreeGroup.mk w) : LaurentMatrix n) := by
    rw [FreeGroup.lift_mk]
    induction w with
    | nil => simpa [eval, Matrix.GeneralLinearGroup.coe_one] using hOne
    | cons a w ih =>
      change decodeMatrix (productTerms (entry a) (eval w)) = _
      rw [decode_productTerms, hentry, ih, List.map_cons, List.prod_cons, Matrix.GeneralLinearGroup.coe_mul]
  exact ⟨eval, hprim, fun w i j e => by rw [coeff_decodeMatrix, heval]⟩

private def alphabet (r : ℕ) : List (Fin r × Bool) :=
  (List.finRange r).flatMap fun i => [(i, false), (i, true)]

private theorem mem_alphabet (r : ℕ) (a : Fin r × Bool) : a ∈ alphabet r := by
  obtain ⟨i, b⟩ := a
  cases b <;> exact List.mem_flatMap.mpr ⟨i, by simp, by simp⟩

private def wordsThrough (r k : ℕ) : List (Word r) :=
  k.rec [[]] fun _ ws => [] :: (alphabet r).flatMap fun a => ws.map (a :: ·)

private theorem mem_wordsThrough {r : ℕ} (k : ℕ) (w : Word r) :
    w ∈ wordsThrough r k ↔ w.length ≤ k := by
  induction k generalizing w with
  | zero => simp [wordsThrough]
  | succ k ih =>
    cases w with
    | nil => simp [wordsThrough]
    | cons a w =>
      change a :: w ∈ [] :: (alphabet r).flatMap (fun a => (wordsThrough r k).map (a :: ·)) ↔ _
      simp only [List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap, List.mem_map,
        List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨b, _, v, hv, he⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        exact (ih _).mp hv
      · intro hw
        exact ⟨a, mem_alphabet r a, w, (ih _).mpr hw, rfl⟩

open Primrec in
private theorem prim_wordsThrough (r : ℕ) : Primrec (wordsThrough r) := by
  have hs : Primrec (fun p : List (Word r) × (Fin r × Bool) => p.1.map (p.2 :: ·)) :=
    list_map fst (list_cons.comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right)
  have hf : Primrec (fun ws : List (Word r) => [] :: (alphabet r).flatMap (fun a => ws.map (a :: ·))) :=
    list_cons.comp (const []) (list_flatMap (const (alphabet r)) hs.to₂)
  exact nat_rec₁ [[]] (hf.comp snd).to₂

private theorem exists_generators {G : Type} [Group G] {H : Subgroup G} (h : H.FG) :
    ∃ (r : ℕ) (g : Fin r → G), (FreeGroup.lift g).range = H := by
  classical
  obtain ⟨s, hs⟩ := h
  let f := s.equivFin.symm
  let g : Fin s.card → G := fun i => (f i).val
  have hr : Set.range g = (s : Set G) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact (f i).property
    · intro ha
      exact ⟨s.equivFin ⟨a, ha⟩, by simp [g, f]⟩
  exact ⟨s.card, g, by rw [FreeGroup.range_lift_eq_closure, hr, hs]⟩

private theorem boundedSearch {n r : ℕ} (eval : Word r → Terms n) (he : Primrec eval)
    (bound : Terms n → ℕ) (hb : Computable bound) :
    ∃ test : Terms n → Bool, Computable test ∧
      ∀ t, test t = true ↔ ∃ w : Word r, w.length ≤ bound t ∧ sameCoefficients (eval w) t = true := by
  let scan (xs : List (Terms n)) (t : Terms n) := xs.any fun x => sameCoefficients x t
  have hs : Primrec₂ scan :=
    (prim_any Primrec.fst (prim_sameCoefficients.comp₂ Primrec₂.right
      (Primrec.snd.comp₂ Primrec₂.left))).to₂
  let listTests (t : Terms n) := (wordsThrough r (bound t)).map eval
  have hmap : Primrec (fun w : List (Word r) => w.map eval) :=
    Primrec.list_map Primrec.id (he.comp₂ Primrec₂.right)
  have hc : Computable listTests := hmap.to_comp.comp ((prim_wordsThrough r).to_comp.comp hb)
  refine ⟨fun t => scan (listTests t) t, hs.to_comp.comp hc Computable.id, fun t => ?_⟩
  simp [scan, listTests, List.any_eq_true, mem_wordsThrough]

/-- A computable upper bound on shortest signed word lengths, given a coefficient list with
distinct keys and nonzero coefficients. -/
def H1 : Prop := ∀ (n r : ℕ) (g : Fin r → Matrix.GeneralLinearGroup (Fin n) (LaurentPolynomial ℤ)),
  IsFreeGroup (FreeGroup.lift g).range →
  ∃ bound : List (Fin n × Fin n × ℤ × ℤ) → ℕ, Computable bound ∧
    ∀ (A : Matrix.GeneralLinearGroup (Fin n) (LaurentPolynomial ℤ)) (t : List (Fin n × Fin n × ℤ × ℤ)),
      (t.map (fun a => (a.1, a.2.1, a.2.2.1))).Nodup →
      (∀ a ∈ t, a.2.2.2 ≠ 0) →
      A ∈ (FreeGroup.lift g).range →
      (∀ i j e, coefficientFromTerms t i j e =
        AddMonoidAlgebra.coeff ((A : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) i j) e) →
      ∃ w : List (Fin r × Bool), w.length ≤ bound t ∧ FreeGroup.lift g (FreeGroup.mk w) = A

/-- Compute a sparse encoding from an arbitrary list, summing duplicates and omitting zero
coefficients while preserving the represented Laurent matrix. -/
def H2 : Prop := ∀ n : ℕ,
  ∃ normalize : List (Fin n × Fin n × ℤ × ℤ) → List (Fin n × Fin n × ℤ × ℤ), Computable normalize ∧
    ∀ t, ((normalize t).map (fun a => (a.1, a.2.1, a.2.2.1))).Nodup ∧
      (∀ a ∈ normalize t, a.2.2.2 ≠ 0) ∧
      (∀ i j e, coefficientFromTerms (normalize t) i j e = coefficientFromTerms t i j e)

theorem main : H1 → H2 → type_of% @OMA.S_mo_359671.main := by
  intro h1 h2 n H ⟨hfg, hfree⟩
  obtain ⟨r, g, hr⟩ := exists_generators hfg
  obtain ⟨bound, hb, hbound⟩ := h1 n r g (by rw [hr]; exact hfree)
  obtain ⟨eval, he, heval⟩ := effective_eval g
  obtain ⟨normalize, hnorm, hspec⟩ := h2 n
  obtain ⟨test, ht, htest⟩ := boundedSearch eval he (fun t => bound (normalize t)) (hb.comp hnorm)
  refine ⟨test, ht, ?_⟩
  intro A t hA
  rw [htest]
  constructor
  · rintro ⟨w, _, hw⟩
    have eq := eq_of_rep (heval w) hA ((sameCoefficients_spec _ _).mp hw)
    rw [← hr, ← eq]
    exact ⟨FreeGroup.mk w, rfl⟩
  · intro h
    obtain ⟨hnodup, hnz, hcoeff⟩ := hspec t
    obtain ⟨w, hw, eq⟩ := hbound A (normalize t) hnodup hnz (by simpa only [hr] using h)
      (fun i j e => (hcoeff i j e).trans (hA i j e))
    refine ⟨w, hw, (sameCoefficients_spec _ _).mpr ?_⟩
    rintro ⟨i, j, e⟩
    change coefficientFromTerms (eval w) i j e = coefficientFromTerms t i j e
    rw [heval, eq, hA]

end OMA.R_mo_359671_R1
