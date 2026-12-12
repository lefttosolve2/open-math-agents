import OMAStatements.S_mo_161434
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

-- Reduction mo-161434.R1 of Do all linear orders in this class have computable copies?
-- Credit: @para1lel
-- Source: https://mathoverflow.net/questions/161434
-- Context: https://www.math.uchicago.edu/~drh/Papers/prime2.html

namespace OMA.R_mo_161434_R1

open OMA.S_mo_161434

private theorem finite_pred {α : Type} [Primcodable α] [DecidableEq α] (S : Finset α) :
    PrimrecPred (fun x => x ∈ S) := by
  induction S using Finset.induction_on with
  | empty =>
    refine (show PrimrecPred (fun _ : α => False) from ⟨inferInstance, Primrec.const false⟩).of_eq ?_
    intro x
    simp
  | insert a S _ ih =>
    exact ((Primrec.eq.comp Primrec.id (Primrec.const a)).or ih).of_eq (fun _ => by simp)

private theorem finite_order (T : Set (List Bool))
    (hf : Finite {p : ℕ → Bool // IsIsolatedPath T p}) :
    ∃ (D : Set ℕ) (less : ℕ × ℕ → Prop),
      ComputablePred (fun n => n ∈ D) ∧ ComputablePred less ∧
      ∃ e : {p : ℕ → Bool // IsIsolatedPath T p} ≃ D,
        ∀ p q, LexLess p.val q.val ↔ less ((e p).val, (e q).val) := by
  classical
  let P := {p : ℕ → Bool // IsIsolatedPath T p}
  let _ : Fintype P := Fintype.ofFinite P
  let code : P → ℕ := fun p => (Fintype.equivFin P p).val
  have hi : Function.Injective code := fun _ _ h => (Fintype.equivFin P).injective (Fin.ext h)
  let s : Finset ℕ := Finset.univ.image code
  let r : Finset (ℕ × ℕ) := (Finset.univ.filter (fun u : P × P => LexLess u.1.val u.2.val)).image
    fun u => (code u.1, code u.2)
  have hD : (↑s : Set ℕ) = Set.range code := by
    ext n
    simp [s]
  let e : P ≃ (↑s : Set ℕ) := (Equiv.ofInjective code hi).trans (Equiv.setCongr hD.symm)
  refine ⟨s, fun u => u ∈ r, (finite_pred s).computablePred, (finite_pred r).computablePred, e, ?_⟩
  intro p q
  change LexLess p.val q.val ↔ (code p, code q) ∈ r
  constructor
  · intro hpq
    exact Finset.mem_image.mpr ⟨(p, q), by simp [hpq], rfl⟩
  · intro hr
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hr
    obtain ⟨hp, hq⟩ := Prod.mk.inj he
    have hlex := (Finset.mem_filter.mp hu).2
    rw [hi hp, hi hq] at hlex
    exact hlex

private theorem compare (f : ℕ → ℕ → Bool) (hf : Computable₂ f)
    (heq : ComputablePred (fun u : ℕ × ℕ => f u.1 = f u.2)) :
    ComputablePred (fun u : ℕ × ℕ => LexLess (f u.1) (f u.2)) := by
  obtain ⟨eq, he, eq_spec⟩ := ComputablePred.computable_iff.mp heq
  have eq_iff (u : ℕ × ℕ) : eq u = true ↔ f u.1 = f u.2 := (congrFun eq_spec u).symm.to_iff
  let stop (u : ℕ × ℕ) (i : ℕ) : Bool := eq u || !(f u.1 i == f u.2 i)
  have hleft : Computable (fun z : (ℕ × ℕ) × ℕ => f z.1.1 z.2) :=
    hf.comp (Computable.fst.comp Computable.fst) Computable.snd
  have hright : Computable (fun z : (ℕ × ℕ) × ℕ => f z.1.2 z.2) :=
    hf.comp (Computable.snd.comp Computable.fst) Computable.snd
  have hstop : Computable₂ stop := (Primrec.or.to_comp.comp (he.comp Computable.fst)
    (Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp hleft hright))).to₂
  have hex (u : ℕ × ℕ) : ∃ i, stop u i = true := by
    classical
    by_cases h : f u.1 = f u.2
    · exact ⟨0, by simp [stop, (eq_iff u).mpr h]⟩
    · obtain ⟨i, hi⟩ : ∃ i, f u.1 i ≠ f u.2 i := by
        by_contra! no
        exact h (funext no)
      exact ⟨i, by simp [stop, hi]⟩
  let first (u : ℕ × ℕ) : ℕ := Nat.find (hex u)
  have hfirst : Computable first := Computable.find
    (ComputablePred.computable_iff.mpr ⟨_, hstop, rfl⟩) hex
  let less (u : ℕ × ℕ) : Bool := !f u.1 (first u) && f u.2 (first u)
  refine ComputablePred.computable_iff.mpr ⟨less, Primrec.and.to_comp.comp
    (Primrec.not.to_comp.comp (hf.comp Computable.fst hfirst)) (hf.comp Computable.snd hfirst), ?_⟩
  funext u
  apply propext
  rw [show less u = true ↔ f u.1 (first u) = false ∧ f u.2 (first u) = true by simp [less]]
  constructor
  · rintro ⟨n, hbefore, hfalse, htrue⟩
    have hne : f u.1 ≠ f u.2 := fun h => by simp [h, htrue] at hfalse
    have heqfalse : eq u = false := Bool.eq_false_iff.mpr (fun h => hne ((eq_iff u).mp h))
    have hn : stop u n = true := by simp [stop, hfalse, htrue]
    have hh : first u = n := by
      apply le_antisymm (Nat.find_min' (hex u) hn)
      apply Nat.le_of_not_gt
      intro hlt
      have hs := Nat.find_spec (hex u)
      have hsame := hbefore (first u) hlt
      exact (by simpa [stop, heqfalse, first] using hs : f u.1 (first u) ≠ f u.2 (first u)) hsame
    simpa [hh] using And.intro hfalse htrue
  · rintro ⟨hfalse, htrue⟩
    refine ⟨first u, ?_, hfalse, htrue⟩
    intro i hi
    by_contra h
    exact Nat.find_min (hex u) hi (by simp [stop, h])

private theorem equality_decider (f : ℕ → ℕ → Bool) (hf : Computable₂ f)
    (heq : REPred (fun u : ℕ × ℕ => f u.1 = f u.2)) :
    ComputablePred (fun u : ℕ × ℕ => f u.1 = f u.2) := by
  let test (u : ℕ × ℕ) (i : ℕ) : Bool := !(f u.1 i == f u.2 i)
  have htest : Computable₂ test := (Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp
    (hf.comp (Computable.fst.comp Computable.fst) Computable.snd)
    (hf.comp (Computable.snd.comp Computable.fst) Computable.snd))).to₂
  apply ComputablePred.computable_iff_re_compl_re'.mpr
  have hr : Partrec₂ (fun u i => Part.some (test u i)) := htest.partrec
  refine ⟨heq, (Partrec.rfind hr).dom_re.of_eq ?_⟩
  intro u
  refine (@Nat.rfind_dom (fun i => Part.some (test u i))).trans ?_
  simp [test, funext_iff, Part.mem_some_iff]

private theorem least_domain (f : ℕ → ℕ → Bool)
    (heq : ComputablePred (fun u : ℕ × ℕ => f u.1 = f u.2)) :
    ComputablePred (fun i => ∀ j < i, f j ≠ f i) := by
  obtain ⟨test, ht, hs⟩ := ComputablePred.computable_iff.mp heq.not
  let all (i k : ℕ) : Bool := Nat.rec true (fun j acc => acc && test (j, i)) k
  have hstep : Computable₂ (fun (i : ℕ) (p : ℕ × Bool) => p.2 && test (p.1, i)) :=
    (Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (ht.comp ((Computable.fst.comp Computable.snd).pair Computable.fst))).to₂
  have hall : Computable (fun i => all i i) := Computable.nat_rec Computable.id (Computable.const true) hstep
  refine ComputablePred.computable_iff.mpr ⟨_, hall, ?_⟩
  have spec (i k : ℕ) : all i k = true ↔ ∀ j < k, f j ≠ f i := by
    induction k with
    | zero => simp [all]
    | succ k ih =>
      change (all i k && test (k, i)) = true ↔ _
      have h : test (k, i) = true ↔ f k ≠ f i := (congrFun hs (k, i)).symm.to_iff
      rw [Bool.and_eq_true, ih, h]
      constructor
      · rintro ⟨before, last⟩ j hj
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
        · exact before j lt
        · exact last
      · intro h
        exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩
  exact funext fun i => propext (spec i i).symm

private theorem listed_order (T : Set (List Bool)) (f : ℕ → ℕ → Bool) (hc : Computable₂ f)
    (hpaths : ∀ i, IsIsolatedPath T (f i)) (hcover : ∀ p, IsIsolatedPath T p → ∃ i, f i = p)
    (heq : REPred (fun u : ℕ × ℕ => f u.1 = f u.2)) :
    ∃ (D : Set ℕ) (less : ℕ × ℕ → Prop),
      ComputablePred (fun n => n ∈ D) ∧ ComputablePred less ∧
      ∃ e : {p : ℕ → Bool // IsIsolatedPath T p} ≃ D,
        ∀ p q, LexLess p.val q.val ↔ less ((e p).val, (e q).val) := by
  classical
  let D : Set ℕ := {i | ∀ j < i, f j ≠ f i}
  let display (i : D) : {p : ℕ → Bool // IsIsolatedPath T p} := ⟨f i, hpaths i⟩
  have hbij : Function.Bijective display := by
    constructor
    · intro a b h
      have he := congrArg Subtype.val h
      apply Subtype.ext
      rcases lt_trichotomy a.val b.val with hab | hab | hba
      · exact False.elim (b.property a hab he)
      · exact hab
      · exact False.elim (a.property b hba he.symm)
    · intro p
      let pred (i : ℕ) := f i = p.val
      have hex : ∃ i, pred i := hcover p.val p.property
      have hmin : pred (Nat.find hex) := Nat.find_spec hex
      have hd : Nat.find hex ∈ D := fun j hj he => Nat.find_min hex hj (he.trans hmin)
      exact ⟨⟨Nat.find hex, hd⟩, Subtype.ext hmin⟩
  let e := Equiv.ofBijective display hbij
  have eqdec := equality_decider f hc heq
  refine ⟨D, fun u => LexLess (f u.1) (f u.2), least_domain f eqdec, compare f hc eqdec,
    e.symm, ?_⟩
  intro p q
  have h (p : {p : ℕ → Bool // IsIsolatedPath T p}) : f (e.symm p).val = p.val :=
    congrArg Subtype.val (e.apply_symm_apply p)
  change LexLess p.val q.val ↔ LexLess (f (e.symm p).val) (f (e.symm q).val)
  rw [h p, h q]

/-- An infinite isolated-path set of a PAC tree admits a uniformly computable listing. -/
def H1 : Prop := ∀ T : Set (List Bool), IsPAC T →
  ¬ Finite {p : ℕ → Bool // IsIsolatedPath T p} →
    ∃ f : ℕ → ℕ → Bool, Computable₂ f ∧ (∀ i, IsIsolatedPath T (f i)) ∧
      (∀ p, IsIsolatedPath T p → ∃ i, f i = p)

/-- If a PAC tree admits a computable listing of its isolated paths, a listing can be chosen
in which equality of entries is semidecidable. -/
def H2 : Prop := ∀ T : Set (List Bool), IsPAC T →
  (∃ f : ℕ → ℕ → Bool, Computable₂ f ∧ (∀ i, IsIsolatedPath T (f i)) ∧
    (∀ p, IsIsolatedPath T p → ∃ i, f i = p)) →
  ∃ f : ℕ → ℕ → Bool, Computable₂ f ∧ (∀ i, IsIsolatedPath T (f i)) ∧
    (∀ p, IsIsolatedPath T p → ∃ i, f i = p) ∧ REPred (fun u : ℕ × ℕ => f u.1 = f u.2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_161434.main := by
  intro h1 h2 T hpac
  classical
  by_cases h : Finite {p : ℕ → Bool // IsIsolatedPath T p}
  · exact finite_order T h
  · obtain ⟨f, hc, hpaths, hcover, he⟩ := h2 T hpac (h1 T hpac h)
    exact listed_order T f hc hpaths hcover he

end OMA.R_mo_161434_R1
