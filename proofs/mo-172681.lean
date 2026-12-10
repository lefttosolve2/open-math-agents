import OMAStatements.S_mo_172681
open FirstOrder FirstOrder.Language Cardinal Order
open OMA.S_mo_172681

section

universe u

namespace OMA.Mo172681Proof

variable {A x y : ZFSet.{u}} {α β : Ordinal.{u}}

lemma q0 {n : ℕ} (φ : DefFormula n) (p : Fin n → A) :
    definedSubset A φ p ⊆ A :=
  ZFSet.sep_subset

lemma q1 {n : ℕ} (φ : DefFormula n) (p : Fin n → A) (a : A) :
    a.val ∈ definedSubset A φ p ↔ φ.Realize default (Fin.snoc p a) := by
  simp [definedSubset, ZFSet.mem_sep, a.property]

lemma q2 :
    x ∈ defPower A ↔ ∃ (n : ℕ) (φ : DefFormula n) (p : Fin n → A), x = definedSubset A φ p := by
  refine ZFSet.mem_sep.trans ⟨And.right, ?_⟩
  rintro ⟨n, φ, p, rfl⟩
  exact ⟨ZFSet.mem_powerset.2 (q0 φ p), n, φ, p, rfl⟩

lemma q3 : x ∈ level α ↔ ∃ β < α, x ∈ defPower (level β) := by
  rw [level, ZFSet.mem_iUnion]
  exact ⟨fun ⟨⟨β, hβ⟩, hx⟩ => ⟨β, hβ, hx⟩, fun ⟨β, hβ, hx⟩ => ⟨⟨β, hβ⟩, hx⟩⟩

lemma q4 (h : α ≤ β) : level α ⊆ level β := by
  intro x hx
  obtain ⟨i, hi, hx⟩ := q3.1 hx
  exact q3.2 ⟨i, hi.trans_le h, hx⟩

lemma q5 (α : Ordinal.{u}) : (level α).IsTransitive := by
  intro x hx y hy
  obtain ⟨β, hβ, hx⟩ := q3.1 hx
  obtain ⟨n, φ, p, rfl⟩ := q2.1 hx
  exact q4 hβ.le (q0 φ p hy)

lemma q6 [Finite A] (hx : x ⊆ A) : x ∈ defPower A := by
  classical
  let : Finite x := Finite.of_injective (fun a : x => (⟨a.val, hx a.property⟩ : A))
    (fun a b h => Subtype.ext (congrArg (fun a : A => a.val) h))
  let : Fintype x := Fintype.ofFinite x
  let n := Fintype.card x
  let e : x ≃ Fin n := Fintype.equivFin x
  let p : Fin n → A := fun i => ⟨(e.symm i).val, hx (e.symm i).property⟩
  let φ : DefFormula n := BoundedFormula.iSup fun i : Fin n =>
    (Term.var (Sum.inr (Fin.last n))).bdEqual (Term.var (Sum.inr i.castSucc))
  refine q2.2 ⟨n, φ, p, ?_⟩
  ext y
  by_cases hy : y ∈ A
  · rw [q1 (A := A) φ p (⟨y, hy⟩ : A)]
    simp only [φ, BoundedFormula.realize_iSup, BoundedFormula.realize_bdEqual,
      Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, p, Subtype.mk.injEq]
    exact ⟨fun h => ⟨e ⟨y, h⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e.symm i).property⟩
  · exact iff_of_false (mt (fun h => hx h) hy) (mt (fun h => q0 φ p h) hy)

lemma q7 (n : ℕ) : Finite (ZFSet.vonNeumann (n : Ordinal.{u})) := by
  rw [← Cardinal.mk_lt_aleph0_iff, ZFSet.cardinalMk_coe_sort, ZFSet.card_vonNeumann,
    Cardinal.preBeth_nat, Cardinal.lift_natCast]
  exact Cardinal.natCast_lt_aleph0

lemma q8 (n : ℕ) : level (n : Ordinal.{u}) = ZFSet.vonNeumann n := by
  induction n with
  | zero =>
    apply ZFSet.ext
    simp [q3]
  | succ n ih =>
    rw [Nat.cast_succ, ZFSet.vonNeumann_add_one]
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_powerset]
    constructor
    · rintro h
      obtain ⟨β, hβ, hx⟩ := q3.1 h
      have hβ' : β ≤ (n : Ordinal.{u}) := lt_add_one_iff.1 hβ
      obtain ⟨k, φ, p, rfl⟩ := q2.1 hx
      rw [← ih]
      exact (q0 φ p).trans (q4 hβ')
    · intro hx
      let : Finite (level (n : Ordinal.{u})) := by
        rw [ih]
        exact q7 n
      exact q3.2 ⟨n, by simp, q6 (ih ▸ hx)⟩

noncomputable def q9 (M : Set ZFSet.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun a : {y : x // y.val ∈ M} => q9 M a.val.val
termination_by ZFSet.rank x
decreasing_by exact ZFSet.rank_lt_of_mem a.val.property

lemma qa {M : Set ZFSet.{u}} :
    y ∈ q9 M x ↔ ∃ z ∈ x, z ∈ M ∧ q9 M z = y := by
  rw [q9, ZFSet.mem_range]
  exact ⟨fun ⟨⟨⟨z, hz⟩, hM⟩, e⟩ => ⟨z, hz, hM, e⟩,
    fun ⟨z, hz, hM, e⟩ => ⟨⟨⟨z, hz⟩, hM⟩, e⟩⟩

lemma qb {M : Set ZFSet.{u}} (x : ZFSet.{u})
    (hx : ∃ A : ZFSet.{u}, A.IsTransitive ∧ (A : Set ZFSet) ⊆ M ∧ x ⊆ A) :
    q9 M x = x := by
  obtain ⟨A, ht, hA, hx⟩ := hx
  ext y
  rw [qa]
  constructor
  · rintro ⟨z, hz, _, rfl⟩
    rw [qb z ⟨A, ht, hA, ht z (hx hz)⟩]
    exact hz
  · intro hy
    exact ⟨y, hy, hA (hx hy), qb y ⟨A, ht, hA, ht y (hx hy)⟩⟩
termination_by ZFSet.rank x
decreasing_by all_goals exact ZFSet.rank_lt_of_mem ‹_›

def qc (M : Set ZFSet.{u}) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, (∀ z ∈ M, z ∈ x ↔ z ∈ y) → x = y

lemma qd {M : Set ZFSet.{u}} (hM : qc M)
    (x : ZFSet.{u}) (hx : x ∈ M) (y : ZFSet.{u}) (hy : y ∈ M)
    (h : q9 M x = q9 M y) : x = y := by
  apply hM x hx y hy
  intro z hz
  constructor
  · intro hzx
    have hc : q9 M z ∈ q9 M y := h ▸ qa.2 ⟨z, hzx, hz, rfl⟩
    obtain ⟨w, hw, hwM, he⟩ := qa.1 hc
    rwa [qd hM z hz w hwM he.symm]
  · intro hzy
    have hc : q9 M z ∈ q9 M x := h.symm ▸ qa.2 ⟨z, hzy, hz, rfl⟩
    obtain ⟨w, hw, hwM, he⟩ := qa.1 hc
    rwa [← qd hM w hwM z hz he]
termination_by ZFSet.rank x
decreasing_by all_goals exact ZFSet.rank_lt_of_mem ‹_›

lemma qe {M : Set ZFSet.{u}} (he : qc M)
    (hx : x ∈ M) : q9 M x ∈ q9 M y ↔ x ∈ y := by
  rw [qa]
  exact ⟨fun ⟨z, hz, hMz, e⟩ => qd he z hMz x hx e ▸ hz,
    fun h => ⟨x, h, hx, rfl⟩⟩

lemma qf (M : Set ZFSet.{u}) (hx : x.IsTransitive) :
    (q9 M x).IsTransitive := by
  intro y hy z hz
  obtain ⟨b, hb, hbM, rfl⟩ := qa.1 hy
  obtain ⟨a, ha, haM, rfl⟩ := qa.1 hz
  exact qa.2 ⟨a, hx b hb ha, haM, rfl⟩

lemma qg (M : Set ZFSet.{u}) (hx : x.IsOrdinal) :
    (q9 M x).IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  constructor
  · exact qf M hx.isTransitive
  · intro z hz
    obtain ⟨a, ha, _, rfl⟩ := qa.1 hz
    exact qf M (hx.mem ha).isTransitive

noncomputable def index (M : Set ZFSet.{u}) (α : Ordinal.{u}) : Ordinal.{u} :=
  (q9 M α.toZFSet).rank

lemma qh (M : Set ZFSet.{u}) (α : Ordinal.{u}) :
    (index M α).toZFSet = q9 M α.toZFSet :=
  (qg M (ZFSet.isOrdinal_toZFSet α)).toZFSet_rank_eq

lemma qi {M : Set ZFSet.{u}} (he : qc M)
    (hα : α.toZFSet ∈ M) : index M α < index M β ↔ α < β := by
  rw [← Ordinal.toZFSet_mem_toZFSet_iff, qh, qh,
    qe he hα, Ordinal.toZFSet_mem_toZFSet_iff]

lemma qj {M : Set ZFSet.{u}} {a : Ordinal.{u}} (h : a < index M α) :
    ∃ β < α, β.toZFSet ∈ M ∧ index M β = a := by
  have hm : a.toZFSet ∈ q9 M α.toZFSet := by
    rw [← qh, Ordinal.toZFSet_mem_toZFSet_iff]
    exact h
  obtain ⟨z, hz, hzM, e⟩ := qa.1 hm
  have hzO := (ZFSet.isOrdinal_toZFSet α).mem hz
  rw [← hzO.toZFSet_rank_eq] at hz hzM e
  exact ⟨z.rank, Ordinal.toZFSet_mem_toZFSet_iff.1 hz, hzM,
    (congrArg ZFSet.rank e).trans (Ordinal.rank_toZFSet a)⟩

private instance : Countable memLanguage.Symbols := by
  apply Function.Injective.countable (f := fun a : memLanguage.Symbols => (0 : Fin 1))
  rintro (⟨n, f⟩ | ⟨n, r⟩) (⟨k, g⟩ | ⟨k, s⟩) _
  · exact Empty.elim f
  · exact Empty.elim f
  · exact Empty.elim g
  · cases r
    cases s
    rfl

private instance : Countable (Σ n, DefFormula n) := by
  apply Function.Injective.countable
    (f := fun a : (Σ n, DefFormula n) =>
      (⟨a.1 + 1, a.2⟩ : Σ n, memLanguage.BoundedFormula Empty n))
  exact Nat.succ_injective.sigma_map (fun _ => Function.injective_id)

private structure qk (A : ZFSet.{u}) where
  n : ℕ
  formula : DefFormula n
  params : Fin n → A

private noncomputable def qk.value (d : qk A) : ZFSet.{u} :=
  definedSubset A d.formula d.params

private lemma ql (hx : x ∈ level α) :
    ∃ d : Σ β, qk (level β), d.1 < α ∧ d.2.value = x := by
  obtain ⟨β, hβ, hx⟩ := q3.1 hx
  obtain ⟨n, φ, p, h⟩ := q2.1 hx
  exact ⟨⟨β, ⟨n, φ, p⟩⟩, hβ, h.symm⟩

private noncomputable def qm (hx : x ∈ level α) : Σ β, qk (level β) :=
  Classical.choose (ql hx)

private lemma qn (hx : x ∈ level α) :
    (qm hx).1 < α ∧ (qm hx).2.value = x :=
  Classical.choose_spec (ql hx)

private inductive qo
  | distinguish
  | earlier
  | parameter (i : ℕ)
  | define {n : ℕ} (φ : DefFormula n)
  | witness {n : ℕ} (φ : DefFormula n)

private instance : Countable qo := by
  let encode : qo → ℕ ⊕ (Bool × (Σ n, DefFormula n))
    | .distinguish => .inl 0
    | .earlier => .inl 1
    | .parameter i => .inl (i + 2)
    | .define φ => .inr (false, ⟨_, φ⟩)
    | .witness φ => .inr (true, ⟨_, φ⟩)
  apply Function.Injective.countable (f := encode)
  intro a b h
  cases a <;> cases b <;> simp_all [encode]

private abbrev qo.arity : qo → ℕ
  | .distinguish | .earlier | .parameter _ => 2
  | .define (n := n) _ | .witness (n := n) _ => n + 1

private def qp : Language :=
  ⟨fun n => {op : qo // op.arity = n}, fun _ => Empty⟩

private instance : Countable (Σ n, qp.Functions n) := by
  refine Function.Injective.countable (f := fun a : (Σ n, qp.Functions n) => a.2.val) ?_
  rintro ⟨n, a, rfl⟩ ⟨m, b, rfl⟩ rfl
  rfl

private noncomputable def qq {n : ℕ} (A : ZFSet.{u}) (p : Fin n → ZFSet.{u})
    (f : (Fin n → A) → ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∀ i, p i ∈ A then f (fun i => ⟨p i, h i⟩) else ∅

private noncomputable def qr {n : ℕ} (A : ZFSet.{u}) (φ : DefFormula n) (p : Fin n → A) :
    ZFSet.{u} :=
  Classical.epsilon fun x => ∃ hx : x ∈ A, φ.Realize default (Fin.snoc p ⟨x, hx⟩)

private noncomputable def qo.run (op : qo) (v : Fin op.arity → ZFSet.{u}) : ZFSet.{u} := by
  classical
  cases op with
  | distinguish => exact Classical.epsilon fun z =>
      ¬ (z ∈ v 0 ↔ z ∈ v 1)
  | earlier =>
    exact if h : v 0 ∈ level (v 1).rank then (qm h).1.toZFSet else ∅
  | parameter i =>
    exact if h : v 0 ∈ level (v 1).rank then
      let d := (qm h).2
      if hi : i < d.n then (d.params ⟨i, hi⟩).val else ∅
    else ∅
  | @define n φ =>
    exact qq (level (v (Fin.last n)).rank) (v ∘ Fin.castSucc)
      (definedSubset _ φ)
  | @witness n φ =>
    exact qq (level (v (Fin.last n)).rank) (v ∘ Fin.castSucc)
      (qr _ φ)

private noncomputable instance : qp.Structure ZFSet.{u} where
  funMap f v := f.val.run (v ∘ Fin.cast f.property)
  RelMap r := Empty.elim r

private abbrev Hull := qp.Substructure ZFSet.{u}

private lemma Hull.closed (S : Hull) (op : qo) (v : Fin op.arity → ZFSet.{u})
    (hv : ∀ i, v i ∈ S) : op.run v ∈ S :=
  S.fun_mem (⟨op, rfl⟩ : qp.Functions op.arity) v hv

private lemma qs (S : Hull) : qc (S : Set ZFSet.{u}) := by
  classical
  intro x hx y hy h
  by_contra hne
  have hd : ∃ z : ZFSet.{u}, ¬ (z ∈ x ↔ z ∈ y) := by
    by_contra! hd
    exact hne (ZFSet.ext hd)
  have hc := S.closed qo.distinguish ![x, y] (by intro i; fin_cases i <;> assumption)
  exact (Classical.epsilon_spec hd) (h _ hc)

private lemma qt (S : Hull) (hα : α.toZFSet ∈ S) (hxS : x ∈ S) (hx : x ∈ level α) :
    ∃ β < α, β.toZFSet ∈ S ∧ ∃ (n : ℕ) (φ : DefFormula n) (p : Fin n → level β),
      (∀ i, (p i).val ∈ S) ∧ definedSubset (level β) φ p = x := by
  classical
  let d := qm hx
  have hβ : d.1.toZFSet ∈ S := by
    simpa [qo.run, hx, d] using
      (S.closed qo.earlier ![x, α.toZFSet] (by intro i; fin_cases i <;> assumption))
  refine ⟨d.1, (qn hx).1, hβ, d.2.n, d.2.formula, d.2.params, ?_,
    (qn hx).2⟩
  intro i
  have hi : i.val < (qm hx).2.n := i.isLt
  have h := S.closed (qo.parameter i.val) ![x, α.toZFSet]
    (by intro j; fin_cases j <;> assumption)
  change (if ht : x ∈ level α.toZFSet.rank then
    if hn : i.val < (qm ht).2.n then
      ((qm ht).2.params ⟨i.val, hn⟩).val else ∅ else ∅) ∈ S at h
  rw [Ordinal.rank_toZFSet, dif_pos hx, dif_pos hi] at h
  exact h

private lemma qu (S : Hull) (hβ : β.toZFSet ∈ S) {n : ℕ} (φ : DefFormula n)
    (p : Fin n → level β) (hp : ∀ i, (p i).val ∈ S) :
    definedSubset (level β) φ p ∈ S := by
  classical
  let v : Fin (n + 1) → ZFSet := Fin.snoc (fun i => (p i).val) β.toZFSet
  have hv : ∀ i, v i ∈ S := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [v] using hβ
    · simpa [v] using hp j
  have hc := S.closed (qo.define φ) v hv
  change qq (level (v (Fin.last n)).rank) (v ∘ Fin.castSucc)
    (definedSubset _ φ) ∈ S at hc
  have hvlast : v (Fin.last n) = β.toZFSet := Fin.snoc_last _ _
  have hvparams : v ∘ Fin.castSucc = fun i => (p i).val := by
    funext i
    simp only [Function.comp_apply, v, Fin.snoc_castSucc]
  rw [hvlast, Ordinal.rank_toZFSet, hvparams] at hc
  simpa [qq, (fun i => (p i).property)] using hc

private def qv (S : Hull) (β : Ordinal.{u}) : memLanguage.Substructure (level β) where
  carrier := {a | a.val ∈ S}
  fun_mem f := Empty.elim f

private lemma qw (S : Hull) (hβ : β.toZFSet ∈ S) :
    (qv S β).IsElementary := by
  classical
  apply Substructure.isElementary_of_exists
  intro n φ p a ha
  let v : Fin (n + 1) → ZFSet := Fin.snoc (fun i => (p i).val.val) β.toZFSet
  have hv : ∀ i, v i ∈ S := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [v] using hβ
    · simpa only [v, Fin.snoc_castSucc] using
        (show (p j).val.val ∈ S from (p j).property)
  have hc := S.closed (qo.witness φ) v hv
  have hw : qr (level β) φ (Subtype.val ∘ p) ∈ S := by
    change qq (level (v (Fin.last n)).rank) (v ∘ Fin.castSucc)
      (qr _ φ) ∈ S at hc
    have hvlast : v (Fin.last n) = β.toZFSet := Fin.snoc_last _ _
    have hvparams : v ∘ Fin.castSucc = fun i => (p i).val.val := by
      funext i
      simp only [Function.comp_apply, v, Fin.snoc_castSucc]
    rw [hvlast, Ordinal.rank_toZFSet, hvparams] at hc
    rw [qq, dif_pos (fun i => (p i).val.property)] at hc
    exact hc
  obtain ⟨hb, hr⟩ := Classical.epsilon_spec (p := fun b : ZFSet =>
      ∃ hb : b ∈ level β, φ.Realize default (Fin.snoc (Subtype.val ∘ p) ⟨b, hb⟩))
    ⟨a.val, a.property, ha⟩
  exact ⟨⟨⟨_, hb⟩, hw⟩, hr⟩

private noncomputable def qx (S : Hull) (β : Ordinal.{u}) :
    qv S β ≃[memLanguage] q9 (S : Set ZFSet) (level β) where
  toEquiv := Equiv.ofBijective (fun a : qv S β =>
    ⟨q9 (S : Set ZFSet) a.val.val, qa.2 ⟨_, a.val.property, a.property, rfl⟩⟩)
    ⟨fun a b h => Subtype.ext (Subtype.ext (qd (qs S)
      _ a.property _ b.property (congrArg Subtype.val h))),
    fun b => by
      obtain ⟨a, ha, haS, he⟩ := qa.1 b.property
      exact ⟨⟨⟨a, ha⟩, haS⟩, Subtype.ext he⟩⟩
  map_fun' f := Empty.elim f
  map_rel' := by
    intro _ r v
    cases r
    change q9 (S : Set ZFSet) (v 0).val.val ∈ q9 (S : Set ZFSet) (v 1).val.val ↔
      (v 0).val.val ∈ (v 1).val.val
    exact qe (qs S) (v 0).property

private lemma qy (S : Hull) (β : Ordinal.{u}) (a : qv S β) :
    (qx S β a).val = q9 (S : Set ZFSet) a.val.val := rfl

private lemma qz (S : Hull) (hβ : β.toZFSet ∈ S)
    {n : ℕ} (φ : DefFormula n) (p : Fin n → qv S β) :
    q9 (S : Set ZFSet) (definedSubset (level β) φ (Subtype.val ∘ p)) =
      definedSubset (q9 (S : Set ZFSet) (level β)) φ (qx S β ∘ p) := by
  ext z
  by_cases hz : z ∈ q9 (S : Set ZFSet) (level β)
  · obtain ⟨a, ha⟩ := (qx S β).toEquiv.surjective ⟨z, hz⟩
    have he : (qx S β a).val = z := congrArg Subtype.val ha
    rw [← he, q1 φ _ (qx S β a), qy,
      qe (qs S) a.property, q1 φ _ a.val]
    let E : memLanguage.ElementarySubstructure (level β) :=
      ⟨qv S β, qw S hβ⟩
    have e1 := E.subtype.map_boundedFormula φ (default : Empty → E) (Fin.snoc p a)
    have e2 := StrongHomClass.realize_boundedFormula (qx S β) φ
      (v := (default : Empty → qv S β)) (xs := Fin.snoc p a)
    simp only [Fin.comp_snoc, Unique.eq_default] at e1 e2
    exact e1.trans e2.symm
  · have hleft : z ∉ q9 (S : Set ZFSet)
        (definedSubset (level β) φ (Subtype.val ∘ p)) := by
      intro h
      obtain ⟨a, ha, haM, hEq⟩ := qa.1 h
      exact hz (qa.2 ⟨a, q0 φ _ ha, haM, hEq⟩)
    exact iff_of_false hleft (mt (fun h => q0 φ _ h) hz)

private theorem qA (S : Hull) (α : Ordinal.{u}) (hα : α.toZFSet ∈ S) :
    q9 (S : Set ZFSet) (level α) = level (index (S : Set ZFSet) α) := by
  ext z
  rw [qa, q3]
  constructor
  · rintro ⟨x, hx, hxS, rfl⟩
    obtain ⟨β, hβα, hβ, n, φ, p, hp, hd⟩ := qt S hα hxS hx
    let p' : Fin n → qv S β := fun i => ⟨p i, hp i⟩
    refine ⟨index (S : Set ZFSet) β, (qi (qs S) hβ).2 hβα, ?_⟩
    rw [← qA S β hβ, q2]
    exact ⟨n, φ, qx S β ∘ p', hd ▸ qz S hβ φ p'⟩
  · rintro ⟨a, ha, hz⟩
    obtain ⟨β, hβα, hβ, rfl⟩ := qj ha
    rw [← qA S β hβ] at hz
    obtain ⟨n, φ, p, rfl⟩ := q2.1 hz
    let p' : Fin n → qv S β := fun i => (qx S β).toEquiv.symm (p i)
    let x := definedSubset (level β) φ (Subtype.val ∘ p')
    refine ⟨x, q3.2 ⟨β, hβα, q2.2 ⟨n, φ, Subtype.val ∘ p', rfl⟩⟩,
      qu S hβ φ _ (fun i => (p' i).property), ?_⟩
    have hp : (qx S β) ∘ p' = p := by
      funext i
      exact (qx S β).toEquiv.apply_symm_apply (p i)
    simpa only [hp] using qz S hβ φ p'
termination_by α
decreasing_by all_goals exact hβα

private lemma qB (M : Set ZFSet.{u}) (α : Ordinal.{u}) :
    Cardinal.lift.{u + 1} (index M α).card ≤ #M := by
  rw [← Ordinal.card_toZFSet, ← ZFSet.cardinalMk_coe_sort, qh]
  let f (x : {a : α.toZFSet // a.val ∈ M}) : q9 M α.toZFSet :=
    ⟨q9 M x.val.val, qa.2 ⟨_, x.val.property, x.property, rfl⟩⟩
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx, hxM, he⟩ := qa.1 y.property
    exact ⟨⟨⟨x, hx⟩, hxM⟩, Subtype.ext he⟩
  exact (Cardinal.mk_le_of_surjective hf).trans <|
    Cardinal.mk_le_of_injective
      (f := fun x : {a : α.toZFSet // a.val ∈ M} => (⟨x.val.val, x.property⟩ : M))
      (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : M => x.val) h)))

private lemma qC (A : ZFSet.{u}) {c : Cardinal.{u + 1}} (hc : ℵ₀ ≤ c)
    (hA : #A ≤ c) : #(defPower A) ≤ c := by
  let Code := ULift.{u + 1} (Σ n, DefFormula n)
  let Params : Code → Type (u + 1) := fun d => Fin d.down.1 → A
  let f (d : Σ i, Params i) : defPower A :=
    ⟨definedSubset A d.1.down.2 d.2, q2.2 ⟨_, _, _, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨n, φ, p, he⟩ := q2.1 hx
    exact ⟨⟨⟨⟨n, φ⟩⟩, p⟩, Subtype.ext he.symm⟩
  have hCode : #Code ≤ c := Cardinal.mk_le_aleph0.trans hc
  have hParam (d : Code) : #(Params d) ≤ c := by
    change #(Fin d.down.1 → A) ≤ c
    rw [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.lift_mk_fin]
    exact (Cardinal.power_le_power_right hA).trans
      (Cardinal.power_natCast c _ ▸ Cardinal.power_nat_le hc)
  calc
    #(defPower A) ≤ #(Σ i, Params i) := Cardinal.mk_le_of_surjective hf
    _ = Cardinal.sum (fun i => #(Params i)) := Cardinal.mk_sigma _
    _ ≤ #Code * ⨆ i, #(Params i) := Cardinal.sum_le_mk_mul_iSup _
    _ ≤ c * c := mul_le_mul' hCode (ciSup_le' hParam)
    _ = c := Cardinal.mul_eq_self hc

private lemma qD (α : Ordinal.{u}) :
    #(level α) ≤ max ℵ₀ (Cardinal.lift.{u + 1} α.card) := by
  let c : Cardinal.{u + 1} := max ℵ₀ (Cardinal.lift.{u + 1} α.card)
  have hc : ℵ₀ ≤ c := le_max_left _ _
  have hIndex : #(Set.Iio α) ≤ c := by rw [Cardinal.mk_Iio_ordinal]; exact le_max_right _ _
  have hStages (i : Set.Iio α) : #(defPower (level i.val)) ≤ c := by
    apply qC _ hc
    refine (qD i.val).trans (max_le hc ?_)
    exact (Cardinal.lift_le.2 (Ordinal.card_le_card i.property.le)).trans (le_max_right _ _)
  change #((level α : Set ZFSet.{u})) ≤ c
  rw [level, ZFSet.coe_iUnion]
  calc
    _ ≤ #(Set.Iio α) * ⨆ i : Set.Iio α, #(defPower (level i.val)) :=
      Cardinal.mk_iUnion_le _
    _ ≤ c * c := mul_le_mul' hIndex (ciSup_le' hStages)
    _ = c := Cardinal.mul_eq_self hc
termination_by α
decreasing_by exact i.property

private lemma qE (α γ : Ordinal.{u}) (y : ZFSet.{u}) :
    ∃ S : Hull, (level α : Set ZFSet) ⊆ S ∧ y ∈ S ∧ γ.toZFSet ∈ S ∧
      #S ≤ max ℵ₀ (Cardinal.lift.{u + 1} α.card) := by
  let c : Cardinal.{u + 1} := max ℵ₀ (Cardinal.lift.{u + 1} α.card)
  have hc : ℵ₀ ≤ c := le_max_left _ _
  let s : Set ZFSet.{u} := insert γ.toZFSet (insert y (level α : Set ZFSet))
  have hSeed : #s ≤ c := by
    have hAdd (t : Set ZFSet.{u}) (a : ZFSet.{u}) (h : #t ≤ c) : #(insert a t : Set ZFSet) ≤ c :=
      Cardinal.mk_insert_le.trans ((add_le_add_left h 1).trans (Cardinal.add_one_eq hc).le)
    exact hAdd _ _ (hAdd _ _ (qD α))
  let S := Substructure.closure qp s
  have hSub : s ⊆ S := Substructure.subset_closure
  refine ⟨S, fun z hz => hSub (by simp [s, hz]), hSub (by simp [s]), hSub (by simp [s]), ?_⟩
  have hFun : Cardinal.lift.{u + 1} #(Σ i, qp.Functions i) ≤ c :=
    (Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0).trans hc
  have hC := Substructure.lift_card_closure_le (L := qp) (s := s)
  rw [Cardinal.lift_uzero, Cardinal.lift_uzero] at hC
  exact hC.trans (max_le hc ((add_le_add hSeed hFun).trans (Cardinal.add_eq_max hc).le |>.trans
    (max_self c).le))

private lemma small_cardinal_case {κ : Cardinal.{u}} (hκ : κ ≤ ℵ₀)
    {x y : ZFSet.{u}} (hx : x ∈ level κ.ord) (hy : y ⊆ x) : y ∈ level κ.ord := by
  obtain ⟨α, hα, hx⟩ := q3.1 hx
  have ha : α < Ordinal.omega0 := hα.trans_le (Cardinal.ord_aleph0 ▸ Cardinal.ord_le_ord.2 hκ)
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
  have hf : Finite (level (n : Ordinal.{u})) := by rw [q8]; exact q7 n
  obtain ⟨k, φ, p, rfl⟩ := q2.1 hx
  exact q3.2 ⟨n, hα, q6 (hy.trans (q0 φ p))⟩

private lemma larger_cardinal_case (constructible : ∀ z : ZFSet.{u}, ∃ α, z ∈ level α)
    {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {x y : ZFSet.{u}}
    (hx : x ∈ level κ.ord) (hy : y ⊆ x) : y ∈ level κ.ord := by
  obtain ⟨α, hα, hx⟩ := q3.1 hx
  obtain ⟨γ, hyγ⟩ := constructible y
  obtain ⟨S, hS, hyS, hγS, hCard⟩ := qE α γ y
  have hβ : index (S : Set ZFSet) γ < κ.ord := by
    apply Cardinal.lt_ord.2
    apply Cardinal.lift_lt.{u, u + 1}.1
    refine (qB (S : Set ZFSet) γ).trans hCard |>.trans_lt (max_lt ?_ ?_)
    · simpa using (Cardinal.lift_lt.{u, u + 1}.2 hκ)
    · exact Cardinal.lift_lt.{u, u + 1}.2 (Cardinal.lt_ord.1 hα)
  have hyfix : q9 (S : Set ZFSet) y = y := by
    obtain ⟨n, φ, p, rfl⟩ := q2.1 hx
    exact qb y ⟨level α, q5 α, hS, hy.trans (q0 φ p)⟩
  have hmem : y ∈ level (index (S : Set ZFSet) γ) := by
    rw [← qA S γ hγS]
    exact qa.2 ⟨y, hyγ, hyS, hyfix⟩
  exact q4 hβ.le hmem

end OMA.Mo172681Proof

theorem OMA.solution : type_of% @OMA.S_mo_172681.main := by
  intro constructible κ x hx y hy
  rcases le_or_gt κ ℵ₀ with hκ | hκ
  · exact OMA.Mo172681Proof.small_cardinal_case hκ hx (ZFSet.mem_powerset.1 hy)
  · exact OMA.Mo172681Proof.larger_cardinal_case constructible hκ hx (ZFSet.mem_powerset.1 hy)

end
