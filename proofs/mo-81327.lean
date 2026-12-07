import OMAStatements.S_mo_81327
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Disproof of MO 81327 (Questions 1 and 2)

We construct the abelian group `G0 = (ℚ × ℚ) × ∏_{p prime} ZMod p` in the pure group language
`LGrp = {0, -, +}` and let `T0 = Th(G0)`. We establish model-uniform quantifier elimination for `T0`
down to Boolean combinations of homogeneous linear equations `∑ c_i x_i = 0` and prime
divisibilities `p ∣ ∑ c_i x_i`, prove that `T0` is simple in Shelah's sense (no partitioned formula
has the tree property), characterize non-forking independence over `∅` and show that
`a0 = ((1, 0), (1)_p)` and `b0 = ((0, 1), (1)_p)` are independent generic elements of `G0` over `∅`,
and prove that for every prime `p` the `p`-torsion projection `c_p = ((0, 0), 1_p)` lies in
`acl^1(a0) ∩ acl^1(b0)` while its `Aut(G0)`-orbit has size `p - 1`, so `c_p ∉ acl^{k}(∅)` for any
`p ≥ k + 2`. This refutes Question 2 (already at `n = 1`, and for all `n ≥ 1`) and hence Question 1.
-/

namespace Mathoverflow81327

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula OMA.S_mo_81327

/-! ### Section 1: Pure group language, counterexample group `G0`, and elementary theory `TAx` -/

private def LGrp : Language.{0, 0} where
  Functions
    | 0 => Unit
    | 1 => Unit
    | 2 => Unit
    | _ + 3 => Empty
  Relations _ := Empty

private abbrev Primes : Type := {p : ℕ // p.Prime}

private local instance instFactPrimes (p : Primes) : Fact p.1.Prime := ⟨p.2⟩

private local instance instNeZeroPrimes (p : Primes) : NeZero p.1 := ⟨p.2.ne_zero⟩

private abbrev G0 : Type := (ℚ × ℚ) × (∀ p : Primes, ZMod p.1)

private abbrev mkLGrpStruct (M : Type) [AddCommGroup M] : LGrp.Structure M where
  funMap {n} f v :=
    match n, f with
    | 0, () => 0
    | 1, () => -(v 0)
    | 2, () => v 0 + v 1
    | _ + 3, f => f.elim
  RelMap {_} r _ := r.elim

private local instance instLGrpG0 : LGrp.Structure G0 := mkLGrpStruct G0

private def T0 : LGrp.Theory := LGrp.completeTheory G0

private lemma models_T0 : G0 ⊨ T0 := ⟨fun _ h => h⟩

private def tZero {α : Type} : LGrp.Term α := Term.func (l := 0) () Fin.elim0

private def tNeg {α : Type} (t : LGrp.Term α) : LGrp.Term α := Term.func (l := 1) () ![t]

private def tAdd {α : Type} (t₁ t₂ : LGrp.Term α) : LGrp.Term α :=
  Term.func (l := 2) () ![t₁, t₂]

private def tNsmul {α : Type} : ℕ → LGrp.Term α → LGrp.Term α
  | 0, _ => tZero
  | n + 1, t => tAdd (tNsmul n t) t

private def tZsmul {α : Type} (z : ℤ) (t : LGrp.Term α) : LGrp.Term α :=
  match z with
  | Int.ofNat n => tNsmul n t
  | Int.negSucc n => tNeg (tNsmul (n + 1) t)

private def tLinComb : {n : ℕ} → (Fin n → ℤ) → LGrp.Term (Empty ⊕ Fin n)
  | 0, _ => tZero
  | n + 1, c =>
    tAdd (Term.relabel (Sum.map id Fin.castSucc) (tLinComb (Fin.init c)))
      (tZsmul (c (Fin.last n)) (Term.var (Sum.inr (Fin.last n))))

private def bv {n : ℕ} (i : Fin n) : LGrp.Term (Empty ⊕ Fin n) := Term.var (Sum.inr i)

private lemma sentence_realize_iff {M : Type} [LGrp.Structure M] (σ : LGrp.Sentence) :
    M ⊨ σ ↔ BoundedFormula.Realize σ Empty.elim (Fin.elim0 : Fin 0 → M) := by
  unfold Sentence.Realize Formula.Realize
  rw [Subsingleton.elim (default : Empty → M) Empty.elim,
    Subsingleton.elim (default : Fin 0 → M) Fin.elim0]

private lemma transfer_sentence {M : Type} [LGrp.Structure M] (hM : M ⊨ T0)
    (σ : LGrp.Sentence) (hG : BoundedFormula.Realize σ Empty.elim (Fin.elim0 : Fin 0 → G0)) :
    BoundedFormula.Realize σ Empty.elim (Fin.elim0 : Fin 0 → M) :=
  (sentence_realize_iff σ).mp <|
    hM.realize_of_mem σ (mem_completeTheory.mpr ((sentence_realize_iff σ).mpr hG))

private def axAddAssoc : LGrp.Sentence :=
  ∀' ∀' ∀' (Term.bdEqual (tAdd (tAdd (bv 0) (bv 1)) (bv 2)) (tAdd (bv 0) (tAdd (bv 1) (bv 2))))

private def axZeroAdd : LGrp.Sentence := ∀' (Term.bdEqual (tAdd tZero (bv 0)) (bv 0))

private def axAddZero : LGrp.Sentence := ∀' (Term.bdEqual (tAdd (bv 0) tZero) (bv 0))

private def axNegAdd : LGrp.Sentence := ∀' (Term.bdEqual (tAdd (tNeg (bv 0)) (bv 0)) tZero)

private def axAddNeg : LGrp.Sentence := ∀' (Term.bdEqual (tAdd (bv 0) (tNeg (bv 0))) tZero)

private def axAddComm : LGrp.Sentence :=
  ∀' ∀' (Term.bdEqual (tAdd (bv 0) (bv 1)) (tAdd (bv 1) (bv 0)))

private lemma vec1_eq {X : Type} (f : Fin 1 → X) : f = ![f 0] :=
  funext fun i => by rw [Subsingleton.elim i 0]; rfl

private lemma vec2_eq {X : Type} (f : Fin 2 → X) : f = ![f 0, f 1] :=
  funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))

private lemma raw_tZero {M α : Type} [LGrp.Structure M] (v : α → M) :
    (tZero : LGrp.Term α).realize v =
      Structure.funMap (L := LGrp) (n := 0) () (Fin.elim0 : Fin 0 → M) := by
  unfold tZero Term.realize
  exact congrArg (Structure.funMap (L := LGrp) (n := 0) ()) (Subsingleton.elim _ Fin.elim0)

private lemma raw_tNeg {M α : Type} [LGrp.Structure M] (v : α → M) (t : LGrp.Term α) :
    (tNeg t).realize v = Structure.funMap (L := LGrp) (n := 1) () ![t.realize v] := by
  change Structure.funMap (L := LGrp) (n := 1) () (fun i : Fin 1 => (![t] i).realize v) = _
  rw [vec1_eq (fun i : Fin 1 => (![t] i).realize v)]; rfl

private lemma raw_tAdd {M α : Type} [LGrp.Structure M] (v : α → M) (t₁ t₂ : LGrp.Term α) :
    (tAdd t₁ t₂).realize v =
      Structure.funMap (L := LGrp) (n := 2) () ![t₁.realize v, t₂.realize v] := by
  change Structure.funMap (L := LGrp) (n := 2) () (fun i : Fin 2 => (![t₁, t₂] i).realize v) = _
  rw [vec2_eq (fun i : Fin 2 => (![t₁, t₂] i).realize v)]; rfl

private lemma isGroupModel_of_models (M : Type) [LGrp.Structure M] (hM : M ⊨ T0) :
    IsGroupModel (L := LGrp) () () () M := by
  let z : M := Structure.funMap (L := LGrp) (n := 0) () Fin.elim0
  let ng : M → M := fun x => Structure.funMap (L := LGrp) (n := 1) () ![x]
  let ad : M → M → M := fun x y => Structure.funMap (L := LGrp) (n := 2) () ![x, y]
  have h1 : ∀ x y w : M, ad (ad x y) w = ad x (ad y w) := fun x y w => by
    have h := (transfer_sentence hM axAddAssoc fun (a b c : G0) => add_assoc a b c) x y w
    simp only [realize_bdEqual, raw_tAdd, bv, Term.realize_var, Sum.elim_inr] at h
    exact h
  have h2 : ∀ x : M, ad z x = x := fun x => by
    have h := (transfer_sentence hM axZeroAdd fun (a : G0) => zero_add a) x
    simp only [realize_bdEqual, raw_tAdd, raw_tZero, bv, Term.realize_var, Sum.elim_inr] at h
    exact h
  have h3 : ∀ x : M, ad x z = x := fun x => by
    have h := (transfer_sentence hM axAddZero fun (a : G0) => add_zero a) x
    simp only [realize_bdEqual, raw_tAdd, raw_tZero, bv, Term.realize_var, Sum.elim_inr] at h
    exact h
  have h4 : ∀ x : M, ad (ng x) x = z := fun x => by
    have h := (transfer_sentence hM axNegAdd fun (a : G0) => neg_add_cancel a) x
    simp only [realize_bdEqual, raw_tAdd, raw_tNeg, raw_tZero, bv, Term.realize_var,
      Sum.elim_inr] at h
    exact h
  have h5 : ∀ x : M, ad x (ng x) = z := fun x => by
    have h := (transfer_sentence hM axAddNeg fun (a : G0) => add_neg_cancel a) x
    simp only [realize_bdEqual, raw_tAdd, raw_tNeg, raw_tZero, bv, Term.realize_var,
      Sum.elim_inr] at h
    exact h
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma addComm_of_models (M : Type) [LGrp.Structure M] (hM : M ⊨ T0)
    (x y : M) :
    Structure.funMap (L := LGrp) (n := 2) () ![x, y] =
      Structure.funMap (L := LGrp) (n := 2) () ![y, x] := by
  have h := (transfer_sentence hM axAddComm fun (a b : G0) => add_comm a b) x y
  simp only [realize_bdEqual, raw_tAdd, bv, Term.realize_var, Sum.elim_inr] at h
  exact h

/-- Canonical `AddCommGroup` structure carried by any model `M ⊨ T0`, compatible with its
`LGrp.Structure`. -/
private abbrev addCommGroupOfModels (M : Type) [LGrp.Structure M] (hM : M ⊨ T0) :
    AddCommGroup M :=
  let z : M := Structure.funMap (L := LGrp) (n := 0) () Fin.elim0
  let ng : M → M := fun x => Structure.funMap (L := LGrp) (n := 1) () ![x]
  let ad : M → M → M := fun x y => Structure.funMap (L := LGrp) (n := 2) () ![x, y]
  let ns : ℕ → M → M := fun n x => Nat.rec z (fun _ acc => ad acc x) n
  let zs : ℤ → M → M := fun k x =>
    match k with
    | Int.ofNat n => ns n x
    | Int.negSucc n => ng (ns (n + 1) x)
  have hg := isGroupModel_of_models M hM
  { zero := z
    neg := ng
    add := ad
    add_assoc := hg.1
    zero_add := hg.2.1
    add_zero := hg.2.2.1
    neg_add_cancel := hg.2.2.2.1
    add_comm := addComm_of_models M hM
    nsmul := ns
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul := zs
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl }

/-- Predicate stating that `[LGrp.Structure M]` agrees with `[AddCommGroup M]`. -/
private def CompatStruct (M : Type) [LGrp.Structure M] [AddCommGroup M] : Prop :=
  Structure.funMap (L := LGrp) (n := 0) () (Fin.elim0 : Fin 0 → M) = 0 ∧
    (∀ x : M, Structure.funMap (L := LGrp) (n := 1) () ![x] = -x) ∧
    (∀ x y : M, Structure.funMap (L := LGrp) (n := 2) () ![x, y] = x + y)

private lemma compatStruct_G0 : CompatStruct G0 := ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

private lemma compatStruct_of_models (M : Type) [LGrp.Structure M] (hM : M ⊨ T0) :
    @CompatStruct M _ (addCommGroupOfModels M hM) :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

private lemma realize_tZero {M α : Type} [LGrp.Structure M] [AddCommGroup M]
    (hc : CompatStruct M) (v : α → M) : (tZero : LGrp.Term α).realize v = 0 :=
  (raw_tZero v).trans hc.1

private lemma realize_tNeg {M α : Type} [LGrp.Structure M] [AddCommGroup M]
    (hc : CompatStruct M) (v : α → M) (t : LGrp.Term α) :
    (tNeg t).realize v = -t.realize v :=
  (raw_tNeg v t).trans (hc.2.1 (t.realize v))

private lemma realize_tAdd {M α : Type} [LGrp.Structure M] [AddCommGroup M]
    (hc : CompatStruct M) (v : α → M) (t₁ t₂ : LGrp.Term α) :
    (tAdd t₁ t₂).realize v = t₁.realize v + t₂.realize v :=
  (raw_tAdd v t₁ t₂).trans (hc.2.2 (t₁.realize v) (t₂.realize v))

private lemma realize_tNsmul {M α : Type} [LGrp.Structure M] [AddCommGroup M]
    (hc : CompatStruct M) (v : α → M) :
    ∀ (n : ℕ) (t : LGrp.Term α), (tNsmul n t).realize v = n • t.realize v
  | 0, t => by rw [tNsmul, realize_tZero hc, zero_nsmul]
  | n + 1, t => by
    rw [tNsmul, realize_tAdd hc, realize_tNsmul hc v n t, succ_nsmul]

private lemma realize_tZsmul {M α : Type} [LGrp.Structure M] [AddCommGroup M]
    (hc : CompatStruct M) (v : α → M) (z : ℤ) (t : LGrp.Term α) :
    (tZsmul z t).realize v = z • t.realize v := by
  cases z with
  | ofNat n =>
    simp only [tZsmul, realize_tNsmul hc, Int.ofNat_eq_natCast, natCast_zsmul]
  | negSucc n =>
    simp only [tZsmul, realize_tNeg hc, realize_tNsmul hc, negSucc_zsmul]

private lemma realize_tLinComb {M : Type} [LGrp.Structure M] [AddCommGroup M]
    (hc : CompatStruct M) :
    ∀ {n : ℕ} (c : Fin n → ℤ) (v : Fin n → M),
      (tLinComb c).realize (Sum.elim Empty.elim v) = ∑ i : Fin n, c i • v i
  | 0, _, v => by simp [tLinComb, realize_tZero hc]
  | n + 1, c, v => by
    rw [tLinComb, realize_tAdd hc, Term.realize_relabel, realize_tZsmul hc]
    have hcomp : Sum.elim Empty.elim v ∘ Sum.map id (Fin.castSucc : Fin n → Fin (n + 1)) =
        Sum.elim Empty.elim (v ∘ Fin.castSucc) := by
      ext x; rcases x with e | i; · exact e.elim
      · rfl
    rw [hcomp, realize_tLinComb hc (Fin.init c) (v ∘ Fin.castSucc), Fin.sum_univ_castSucc]
    rfl

private lemma term_eq_linComb {n : ℕ} :
    ∀ (t : LGrp.Term (Empty ⊕ Fin n)),
      ∃ c : Fin n → ℤ, ∀ (N : Type) [LGrp.Structure N] [AddCommGroup N],
        CompatStruct N → ∀ v : Fin n → N,
          t.realize (Sum.elim Empty.elim v) = ∑ i : Fin n, c i • v i
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i₀) =>
    ⟨fun i => if i = i₀ then 1 else 0, fun _ _ _ _ _ => by simp⟩
  | .func (l := 0) () ts =>
    ⟨0, fun N _ _ hc v => by
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, Term.realize]
      exact (congrArg (Structure.funMap (L := LGrp) (n := 0) ())
        (Subsingleton.elim _ Fin.elim0)).trans hc.1⟩
  | .func (l := 1) () ts => by
    rcases term_eq_linComb (ts 0) with ⟨c, h⟩
    refine ⟨-c, fun N _ _ hc v => ?_⟩
    change Structure.funMap (L := LGrp) (n := 1) ()
      (fun i => (ts i).realize (Sum.elim Empty.elim v)) = _
    rw [vec1_eq (fun i => (ts i).realize (Sum.elim Empty.elim v)), hc.2.1, h N hc v]
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  | .func (l := 2) () ts => by
    rcases term_eq_linComb (ts 0) with ⟨c₁, h₁⟩
    rcases term_eq_linComb (ts 1) with ⟨c₂, h₂⟩
    refine ⟨c₁ + c₂, fun N _ _ hc v => ?_⟩
    change Structure.funMap (L := LGrp) (n := 2) ()
      (fun i => (ts i).realize (Sum.elim Empty.elim v)) = _
    rw [vec2_eq (fun i => (ts i).realize (Sum.elim Empty.elim v)), hc.2.2, h₁ N hc v, h₂ N hc v]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  | .func (l := _ + 3) f _ => f.elim

/-- The complete elementary sentence schema for `T0`: for every prime `p`, `M = M[p] ⊕ p M` with
`M[p]` cyclic of order `p`, and for every `m ≥ 1`, `m M` is infinite. -/
private structure TAx (M : Type) [AddCommGroup M] : Prop where
  prime_split : ∀ (p : ℕ), p.Prime →
    ∃ g₀ : M, p • g₀ = 0 ∧ g₀ ≠ 0 ∧
      (∀ u : M, p • u = 0 → ∃ i : Fin p, u = i.1 • g₀) ∧
      (∀ x : M, ∃ u y : M, p • u = 0 ∧ x = u + p • y) ∧
      (∀ u y : M, p • u = 0 → u = p • y → u = 0)
  inf_mul : ∀ m : ℕ, 1 ≤ m → ∀ K : ℕ,
    ∃ f : Fin K → M, ∀ i j : Fin K, i ≠ j → m • f i ≠ m • f j

private def cpElem (p : ℕ) (_hp : p.Prime) : G0 :=
  ((0, 0), fun q => if h : q.1 = p then h ▸ (1 : ZMod p) else 0)

private lemma cpElem_at (p : ℕ) (hp : p.Prime) : (cpElem p hp).2 ⟨p, hp⟩ = 1 := dif_pos rfl

private lemma cpElem_ne (p : ℕ) (hp : p.Prime) (q : Primes) (hq : q.1 ≠ p) :
    (cpElem p hp).2 q = 0 := dif_neg hq

private lemma nsmul_zmod_inv (p : ℕ) (hp : p.Prime) (q : Primes) (hq : q.1 ≠ p)
    (z : ZMod q.1) : ∃ w : ZMod q.1, p • w = z := by
  have hp0 : (p : ZMod q.1) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hq ((hp.dvd_iff_eq q.2.ne_one).mp h).symm
  refine ⟨(p : ZMod q.1)⁻¹ * z, ?_⟩
  rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]

private lemma tAx_G0 : TAx G0 where
  prime_split p hp := by
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨cpElem p hp, ?_, ?_, ?_, ?_, ?_⟩
    · apply Prod.ext
      · simp [cpElem]
      · funext q
        change p • (cpElem p hp).2 q = 0
        by_cases hq : q.1 = p
        · cases q with | mk qv hqp =>
          subst hq; simp [cpElem_at]
        · simp [cpElem_ne p hp q hq]
    · intro h
      have h1 : (1 : ZMod p) = 0 := by
        simpa [cpElem_at] using congrFun (congrArg Prod.snd h) ⟨p, hp⟩
      exact one_ne_zero h1
    · intro u hu
      have hu1 : u.1 = (0, 0) := by
        have hq : p • u.1 = (0, 0) := congrArg Prod.fst hu
        have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        exact Prod.ext (by simpa [hpq] using congrArg Prod.fst hq)
          (by simpa [hpq] using congrArg Prod.snd hq)
      let a : ZMod p := u.2 ⟨p, hp⟩
      refine ⟨⟨a.val, a.val_lt⟩, Prod.ext (by simp [hu1, cpElem]) (funext fun q => ?_)⟩
      change u.2 q = a.val • (cpElem p hp).2 q
      by_cases hq : q.1 = p
      · cases q with | mk qv hqp =>
        subst hq
        have hqp' : hqp = hp := Subsingleton.elim _ _
        subst hqp'
        simp [cpElem_at, a]
      · rw [cpElem_ne p hp q hq, smul_zero]
        have h0 : (p : ZMod q.1) * u.2 q = 0 := by
          simpa [nsmul_eq_mul] using congrFun (congrArg Prod.snd hu) q
        have hp0 : (p : ZMod q.1) ≠ 0 := fun hc =>
          hq ((hp.dvd_iff_eq q.2.ne_one).mp ((ZMod.natCast_eq_zero_iff p q.1).mp hc)).symm
        exact (mul_eq_zero.mp h0).resolve_left hp0
    · intro x
      let a : ZMod p := x.2 ⟨p, hp⟩
      let u : G0 := a.val • cpElem p hp
      have hu : p • u = 0 := by
        apply Prod.ext
        · exact Prod.ext (by simp [u, cpElem]) (by simp [u, cpElem])
        · funext q
          change p • (a.val • (cpElem p hp).2 q) = 0
          by_cases hq : q.1 = p
          · cases q with | mk qv hqp =>
            subst hq; simp [cpElem_at, nsmul_eq_mul]
          · simp [cpElem_ne p hp q hq]
      have hy_ex : ∀ q : Primes, ∃ w : ZMod q.1, p • w = (x - u).2 q := fun q => by
        by_cases hq : q.1 = p
        · cases q with | mk qv hqp =>
          subst hq
          have hqp' : hqp = hp := Subsingleton.elim _ _
          subst hqp'
          refine ⟨0, ?_⟩
          rw [smul_zero]
          have hsub : (x - u).2 ⟨qv, hqp⟩ =
              x.2 ⟨qv, hqp⟩ - a.val • (cpElem qv hqp).2 ⟨qv, hqp⟩ := rfl
          rw [hsub, cpElem_at, nsmul_one, ZMod.natCast_zmod_val, sub_self]
        · exact nsmul_zmod_inv p hp q hq ((x - u).2 q)
      choose wy hwy using hy_ex
      let y : G0 := ((x.1.1 / (p : ℚ), x.1.2 / (p : ℚ)), wy)
      refine ⟨u, y, hu, ?_⟩
      have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      apply Prod.ext
      · apply Prod.ext <;> simp [u, y, cpElem, mul_div_cancel₀ _ hpq]
      · funext q
        change x.2 q = u.2 q + p • wy q
        rw [hwy q]; exact (add_sub_cancel (u.2 q) (x.2 q)).symm
    · intro u y hu huy
      have hup : u.2 ⟨p, hp⟩ = 0 := by
        have := congrFun (congrArg Prod.snd huy) ⟨p, hp⟩
        simpa [nsmul_eq_mul] using this
      apply Prod.ext
      · have hq : p • u.1 = (0, 0) := congrArg Prod.fst hu
        have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        exact Prod.ext (by simpa [hpq] using congrArg Prod.fst hq)
          (by simpa [hpq] using congrArg Prod.snd hq)
      · funext q
        by_cases hq : q.1 = p
        · cases q with | mk qv hqp =>
          subst hq; simpa using hup
        · have : Fact q.1.Prime := ⟨q.2⟩
          have h0 : (p : ZMod q.1) * u.2 q = 0 := by
            simpa [nsmul_eq_mul] using congrFun (congrArg Prod.snd hu) q
          have hp0 : (p : ZMod q.1) ≠ 0 := fun hc =>
            hq ((hp.dvd_iff_eq q.2.ne_one).mp ((ZMod.natCast_eq_zero_iff p q.1).mp hc)).symm
          exact (mul_eq_zero.mp h0).resolve_left hp0
  inf_mul m hm K := by
    refine ⟨fun i => (((i.1 : ℚ), 0), 0), fun i j hij heq => hij (Fin.ext ?_)⟩
    have h1 : (m : ℚ) * (i.1 : ℚ) = (m : ℚ) * (j.1 : ℚ) := by
      simpa using congrArg (fun g : G0 => g.1.1) heq
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact Nat.cast_injective (R := ℚ) (mul_left_cancel₀ hm0 h1)

private def disjFin {n : ℕ} : ∀ (k : ℕ), (Fin k → LGrp.BoundedFormula Empty n) →
    LGrp.BoundedFormula Empty n
  | 0, _ => ⊥
  | k + 1, F => disjFin k (fun i => F i.castSucc) ⊔ F (Fin.last k)

private lemma realize_disjFin {M : Type} [LGrp.Structure M] {n : ℕ} (v : Fin n → M) :
    ∀ (k : ℕ) (F : Fin k → LGrp.BoundedFormula Empty n),
      (disjFin k F).Realize Empty.elim v ↔ ∃ i : Fin k, (F i).Realize Empty.elim v
  | 0, _ => ⟨False.elim, fun ⟨i, _⟩ => i.elim0⟩
  | k + 1, F => by
    simp only [disjFin, realize_sup, realize_disjFin v k]
    exact ⟨fun h => h.elim (fun ⟨i, hi⟩ => ⟨i.castSucc, hi⟩) (fun hl => ⟨Fin.last k, hl⟩),
      fun ⟨i, hi⟩ => by revert hi; exact Fin.lastCases Or.inr (fun j hj => Or.inl ⟨j, hj⟩) i⟩

private def conjFin {n : ℕ} : ∀ (k : ℕ), (Fin k → LGrp.BoundedFormula Empty n) →
    LGrp.BoundedFormula Empty n
  | 0, _ => ⊤
  | k + 1, F => conjFin k (fun i => F i.castSucc) ⊓ F (Fin.last k)

private lemma realize_conjFin {M : Type} [LGrp.Structure M] {n : ℕ} (v : Fin n → M) :
    ∀ (k : ℕ) (F : Fin k → LGrp.BoundedFormula Empty n),
      (conjFin k F).Realize Empty.elim v ↔ ∀ i : Fin k, (F i).Realize Empty.elim v
  | 0, _ => ⟨fun _ i => i.elim0, fun _ => False.elim⟩
  | k + 1, F => by
    simp only [conjFin, realize_inf, realize_conjFin v k]
    exact ⟨fun ⟨h1, h2⟩ i => Fin.lastCases h2 h1 i,
      fun h => ⟨fun i => h i.castSucc, h (Fin.last k)⟩⟩

private def exMany : ∀ (k : ℕ), LGrp.BoundedFormula Empty k → LGrp.Sentence
  | 0, φ => φ
  | k + 1, φ => exMany k (∃' φ)

private lemma realize_exMany {M : Type} [LGrp.Structure M] :
    ∀ (k : ℕ) (φ : LGrp.BoundedFormula Empty k),
      BoundedFormula.Realize (exMany k φ) Empty.elim (Fin.elim0 : Fin 0 → M) ↔
        ∃ f : Fin k → M, φ.Realize Empty.elim f
  | 0, φ =>
    ⟨fun h => ⟨Fin.elim0, h⟩,
     fun ⟨f, hf⟩ => (Subsingleton.elim f Fin.elim0) ▸ hf⟩
  | k + 1, φ => by
    simp only [exMany, realize_exMany k, realize_ex]
    exact ⟨fun ⟨g, x, h⟩ => ⟨Fin.snoc g x, h⟩,
      fun ⟨f, h⟩ => ⟨Fin.init f, f (Fin.last k), (Fin.snoc_init_self f).symm ▸ h⟩⟩

private def sentPrimeSplit (p : ℕ) : LGrp.Sentence :=
  ∃' (Term.bdEqual (tNsmul p (bv 0)) tZero ⊓
    ∼(Term.bdEqual (bv 0) tZero) ⊓
    (∀' (Term.bdEqual (tNsmul p (bv 1)) tZero ⟹
      disjFin p (fun i => Term.bdEqual (bv 1) (tNsmul i.1 (bv 0))))) ⊓
    (∀' (∃' ∃' (Term.bdEqual (tNsmul p (bv 2)) tZero ⊓
      Term.bdEqual (bv 1) (tAdd (bv 2) (tNsmul p (bv 3)))))) ⊓
    (∀' ∀' (Term.bdEqual (tNsmul p (bv 1)) tZero ⟹
      Term.bdEqual (bv 1) (tNsmul p (bv 2)) ⟹
      Term.bdEqual (bv 1) tZero)))

private lemma realize_sentPrimeSplit {M : Type} [LGrp.Structure M] [AddCommGroup M]
    (hc : CompatStruct M) (p : ℕ) :
    BoundedFormula.Realize (sentPrimeSplit p) Empty.elim (Fin.elim0 : Fin 0 → M) ↔
      ∃ g₀ : M, p • g₀ = 0 ∧ g₀ ≠ 0 ∧
        (∀ u : M, p • u = 0 → ∃ i : Fin p, u = i.1 • g₀) ∧
        (∀ x : M, ∃ u y : M, p • u = 0 ∧ x = u + p • y) ∧
        (∀ u y : M, p • u = 0 → u = p • y → u = 0) := by
  simp only [sentPrimeSplit, realize_ex, realize_inf, realize_not, realize_all, realize_imp,
    realize_bdEqual, realize_disjFin, realize_tNsmul hc, realize_tZero hc, realize_tAdd hc, bv,
    Term.realize_var, Sum.elim_inr]
  constructor
  · rintro ⟨g₀, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩
    exact ⟨g₀, h1, h2, h3, h4, h5⟩
  · rintro ⟨g₀, h1, h2, h3, h4, h5⟩
    exact ⟨g₀, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩

private def sentInfMul (m K : ℕ) : LGrp.Sentence :=
  exMany K (conjFin K fun i => conjFin K fun j =>
    if i = j then ⊤ else ∼(Term.bdEqual (tNsmul m (bv i)) (tNsmul m (bv j))))

private lemma realize_sentInfMul {M : Type} [LGrp.Structure M] [AddCommGroup M]
    (hc : CompatStruct M) (m K : ℕ) :
    BoundedFormula.Realize (sentInfMul m K) Empty.elim (Fin.elim0 : Fin 0 → M) ↔
      ∃ f : Fin K → M, ∀ i j : Fin K, i ≠ j → m • f i ≠ m • f j := by
  simp only [sentInfMul, realize_exMany, realize_conjFin]
  refine exists_congr fun f => ⟨fun h i j hij => ?_, fun h i j => ?_⟩
  · have hij' := h i j
    rw [if_neg hij] at hij'
    simpa [realize_tNsmul hc, bv] using hij'
  · by_cases hij : i = j
    · rw [if_pos hij]; exact False.elim
    · rw [if_neg hij]; simpa [realize_tNsmul hc, bv] using h i j hij

private lemma tAx_of_models (M : Type) [LGrp.Structure M] [AddCommGroup M]
    (hc : CompatStruct M) (hM : M ⊨ T0) : TAx M where
  prime_split p hp :=
    (realize_sentPrimeSplit hc p).mp <|
      transfer_sentence hM (sentPrimeSplit p) <|
        (realize_sentPrimeSplit compatStruct_G0 p).mpr (tAx_G0.prime_split p hp)
  inf_mul m hm K :=
    (realize_sentInfMul hc m K).mp <|
      transfer_sentence hM (sentInfMul m K) <|
        (realize_sentInfMul compatStruct_G0 m K).mpr (tAx_G0.inf_mul m hm K)

/-! ### Section 2: Prime-torsion coordinates, divisibility, CRT, and linear avoidance -/

section TAxGroup

variable {M : Type} [AddCommGroup M]

private noncomputable def genP (hM : TAx M) (p : ℕ) (hp : p.Prime) : M :=
  (hM.prime_split p hp).choose

private lemma genP_nsmul (hM : TAx M) (p : ℕ) (hp : p.Prime) : p • genP hM p hp = 0 :=
  (hM.prime_split p hp).choose_spec.1

private lemma genP_ne_zero (hM : TAx M) (p : ℕ) (hp : p.Prime) : genP hM p hp ≠ 0 :=
  (hM.prime_split p hp).choose_spec.2.1

private lemma genP_zmod_smul_eq (hM : TAx M) (p : ℕ) (hp : p.Prime) (n : ℕ) :
    ((n : ZMod p).val) • genP hM p hp = n • genP hM p hp := by
  rw [ZMod.val_natCast]
  have hdm : p * (n / p) + n % p = n := Nat.div_add_mod n p
  conv_rhs => rw [← hdm]
  rw [add_nsmul, mul_comm p (n / p), mul_nsmul', genP_nsmul, smul_zero, zero_add]

private lemma genP_inj (hM : TAx M) (p : ℕ) (hp : p.Prime) (a b : ZMod p)
    (h : a.val • genP hM p hp = b.val • genP hM p hp) : a = b := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hab
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hval_pos : 0 < (a - b).val := Nat.pos_of_ne_zero fun hz =>
    hne ((ZMod.val_eq_zero (a - b)).mp hz)
  have hsmul : (a - b).val • genP hM p hp = 0 := by
    have h1 : ((a - b).val + b.val) • genP hM p hp = a.val • genP hM p hp := by
      rw [← genP_zmod_smul_eq hM p hp ((a - b).val + b.val)]
      simp
    rw [add_nsmul, h] at h1
    exact add_right_cancel (h1.trans (zero_add _).symm)
  have hcop : Nat.Coprime (a - b).val p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hval_pos (a - b).val_lt)).symm
  have hgcd : ((Nat.gcd (a - b).val p : ℕ) : ℤ) • genP hM p hp = 0 := by
    rw [Nat.gcd_eq_gcd_ab, add_smul, mul_comm ((a - b).val : ℤ), mul_smul,
      mul_comm (p : ℤ), mul_smul, natCast_zsmul, hsmul, natCast_zsmul, genP_nsmul,
      smul_zero, smul_zero, add_zero]
  rw [hcop.gcd_eq_one, Nat.cast_one, one_smul] at hgcd
  exact genP_ne_zero hM p hp hgcd

private noncomputable def projP (hM : TAx M) (p : ℕ) (hp : p.Prime) (x : M) : M :=
  ((hM.prime_split p hp).choose_spec.2.2.2.1 x).choose

private lemma projP_spec (hM : TAx M) (p : ℕ) (hp : p.Prime) (x : M) :
    p • projP hM p hp x = 0 ∧ ∃ y : M, x = projP hM p hp x + p • y := by
  have hs := ((hM.prime_split p hp).choose_spec.2.2.2.1 x).choose_spec
  rcases hs with ⟨y, hu, hx⟩
  exact ⟨hu, y, hx⟩

private lemma projP_unique (hM : TAx M) (p : ℕ) (hp : p.Prime) {x u y : M}
    (hu : p • u = 0) (hx : x = u + p • y) : projP hM p hp x = u := by
  rcases projP_spec hM p hp x with ⟨hp1, y₁, hx₁⟩
  have hsub : p • (projP hM p hp x - u) = 0 := by rw [smul_sub, hp1, hu, sub_zero]
  have heq : projP hM p hp x - u = p • (y - y₁) := by
    rw [smul_sub]
    have : projP hM p hp x + p • y₁ = u + p • y := hx₁.symm.trans hx
    calc projP hM p hp x - u = (u + p • y) - p • y₁ - u := by rw [← this, add_sub_cancel_right]
      _ = p • y - p • y₁ := by abel
  exact sub_eq_zero.mp ((hM.prime_split p hp).choose_spec.2.2.2.2 _ _ hsub heq)

private noncomputable def coordP (hM : TAx M) (p : ℕ) (hp : p.Prime) : M →+ ZMod p where
  toFun x :=
    (((hM.prime_split p hp).choose_spec.2.2.1 (projP hM p hp x)
      (projP_spec hM p hp x).1).choose.1 : ZMod p)
  map_zero' := by
    have : Fact p.Prime := ⟨hp⟩
    set i := ((hM.prime_split p hp).choose_spec.2.2.1 (projP hM p hp 0)
      (projP_spec hM p hp 0).1).choose
    have hi : projP hM p hp 0 = i.1 • genP hM p hp :=
      ((hM.prime_split p hp).choose_spec.2.2.1 (projP hM p hp 0)
        (projP_spec hM p hp 0).1).choose_spec
    have h0 : projP hM p hp 0 = 0 := projP_unique hM p hp (smul_zero p) (y := 0) (by simp)
    apply genP_inj hM p hp
    rw [genP_zmod_smul_eq, ← hi, h0, ZMod.val_zero, zero_smul]
  map_add' x y := by
    have : Fact p.Prime := ⟨hp⟩
    have hspec : ∀ w : M,
        projP hM p hp w =
          ((((hM.prime_split p hp).choose_spec.2.2.1 (projP hM p hp w)
            (projP_spec hM p hp w).1).choose.1 : ZMod p).val) • genP hM p hp := fun w => by
      rw [genP_zmod_smul_eq]
      exact ((hM.prime_split p hp).choose_spec.2.2.1 (projP hM p hp w)
        (projP_spec hM p hp w).1).choose_spec
    rcases (projP_spec hM p hp x).2 with ⟨yx, hx⟩
    rcases (projP_spec hM p hp y).2 with ⟨yy, hy⟩
    have hadd : projP hM p hp (x + y) = projP hM p hp x + projP hM p hp y :=
      projP_unique hM p hp
        (by rw [smul_add, (projP_spec hM p hp x).1, (projP_spec hM p hp y).1, add_zero])
        (y := yx + yy) (by
          rw [smul_add]
          calc x + y = (projP hM p hp x + p • yx) + (projP hM p hp y + p • yy) :=
                congrArg₂ (· + ·) hx hy
            _ = projP hM p hp x + projP hM p hp y + (p • yx + p • yy) := by abel)
    apply genP_inj hM p hp
    set ix := ((hM.prime_split p hp).choose_spec.2.2.1 (projP hM p hp x)
      (projP_spec hM p hp x).1).choose
    set iy := ((hM.prime_split p hp).choose_spec.2.2.1 (projP hM p hp y)
      (projP_spec hM p hp y).1).choose
    calc (((hM.prime_split p hp).choose_spec.2.2.1 (projP hM p hp (x + y))
            (projP_spec hM p hp (x + y)).1).choose.1 : ZMod p).val • genP hM p hp
        = projP hM p hp (x + y) := (hspec (x + y)).symm
      _ = projP hM p hp x + projP hM p hp y := hadd
      _ = ((ix.1 : ZMod p).val + (iy.1 : ZMod p).val) • genP hM p hp := by
          rw [add_nsmul, ← hspec x, ← hspec y]
      _ = ((((ix.1 : ZMod p).val + (iy.1 : ZMod p).val : ℕ) : ZMod p).val) • genP hM p hp :=
          (genP_zmod_smul_eq hM p hp _).symm
      _ = ((ix.1 : ZMod p) + (iy.1 : ZMod p)).val • genP hM p hp := by
          simp only [Nat.cast_add, ZMod.natCast_zmod_val]

private lemma projP_eq_coordP (hM : TAx M) (p : ℕ) (hp : p.Prime) (x : M) :
    projP hM p hp x = (coordP hM p hp x).val • genP hM p hp := by
  have : Fact p.Prime := ⟨hp⟩
  change projP hM p hp x =
    ((((hM.prime_split p hp).choose_spec.2.2.1 (projP hM p hp x)
      (projP_spec hM p hp x).1).choose.1 : ZMod p).val) • genP hM p hp
  rw [genP_zmod_smul_eq]
  exact ((hM.prime_split p hp).choose_spec.2.2.1 (projP hM p hp x)
    (projP_spec hM p hp x).1).choose_spec

private lemma coordP_zsmul (hM : TAx M) (p : ℕ) (hp : p.Prime) (m : ℤ) (x : M) :
    coordP hM p hp (m • x) = (m : ZMod p) * coordP hM p hp x := by
  rw [map_zsmul, zsmul_eq_mul]

private lemma coordP_nsmul (hM : TAx M) (p : ℕ) (hp : p.Prime) (m : ℕ) (x : M) :
    coordP hM p hp (m • x) = (m : ZMod p) * coordP hM p hp x := by
  rw [map_nsmul, nsmul_eq_mul]

private lemma coordP_eq_zero_iff (hM : TAx M) (p : ℕ) (hp : p.Prime) (x : M) :
    coordP hM p hp x = 0 ↔ ∃ y : M, p • y = x := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h0
    rcases (projP_spec hM p hp x).2 with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [hy, projP_eq_coordP, h0, ZMod.val_zero, zero_smul, zero_add]
  · rintro ⟨y, rfl⟩
    rw [coordP_nsmul, CharP.cast_eq_zero, zero_mul]

private lemma coordP_genP_self (hM : TAx M) (p : ℕ) (hp : p.Prime) :
    coordP hM p hp (genP hM p hp) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  apply genP_inj hM p hp
  rw [← projP_eq_coordP,
    projP_unique hM p hp (genP_nsmul hM p hp) (y := 0) (by simp), ZMod.val_one, one_smul]

private lemma coordP_genP_ne (hM : TAx M) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    coordP hM p hp (genP hM q hq) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : (q : ZMod p) * coordP hM p hp (genP hM q hq) = 0 := by
    rw [← coordP_nsmul, genP_nsmul, map_zero]
  have hq0 : (q : ZMod p) ≠ 0 := fun hc =>
    hne ((hq.dvd_iff_eq hp.ne_one).mp ((ZMod.natCast_eq_zero_iff q p).mp hc)).symm
  exact (mul_eq_zero.mp h0).resolve_left hq0

private lemma dvd_nat_iff_coordP (hM : TAx M) :
    ∀ (m : ℕ), 1 ≤ m → ∀ x : M,
      (∃ y : M, m • y = x) ↔ ∀ (p : ℕ) (hp : p.Prime), p ∣ m → coordP hM p hp x = 0 := by
  intro m
  refine Nat.strong_induction_on m fun m ih hm x => ?_
  constructor
  · rintro ⟨y, rfl⟩ p hp hpm
    rcases hpm with ⟨k, rfl⟩
    exact (coordP_eq_zero_iff hM p hp _).mpr ⟨k • y, (mul_nsmul' y p k).symm⟩
  · intro hall
    by_cases hm1 : m = 1
    · subst hm1; exact ⟨x, one_smul ℕ x⟩
    · rcases Nat.exists_prime_and_dvd hm1 with ⟨p, hp, hpm⟩
      have : Fact p.Prime := ⟨hp⟩
      rcases hpm with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by
        rcases k with _ | k; · simp at hm
        · omega
      have hkl : k < p * k := lt_mul_of_one_lt_left (by omega) hp.one_lt
      have hkx : ∃ y₁ : M, k • y₁ = x :=
        (ih k hkl hk1 x).mpr fun q hq hqk => hall q hq (dvd_mul_of_dvd_right hqk p)
      rcases hkx with ⟨y₁, rfl⟩
      by_cases hpk : p ∣ k
      · rcases projP_spec hM p hp y₁ with ⟨hu, y₂, hy₁⟩
        rcases hpk with ⟨r, rfl⟩
        refine ⟨y₂, ?_⟩
        have h1 : (p * (p * r)) • y₂ = (p * r) • (p • y₂) := by
          rw [← mul_nsmul']; congr 1; ring
        have h2 : (p * r) • projP hM p hp y₁ = 0 := by
          rw [mul_comm p r, mul_nsmul', hu, smul_zero]
        rw [h1, hy₁, smul_add, h2, zero_add]
      · have hk0 : (k : ZMod p) ≠ 0 := fun hc => hpk ((ZMod.natCast_eq_zero_iff k p).mp hc)
        have hc0 : coordP hM p hp y₁ = 0 := by
          have := hall p hp (dvd_mul_right p k)
          rw [coordP_nsmul] at this
          exact (mul_eq_zero.mp this).resolve_left hk0
        rcases (coordP_eq_zero_iff hM p hp y₁).mp hc0 with ⟨y₂, rfl⟩
        exact ⟨y₂, by rw [mul_comm p k, mul_nsmul']⟩

private lemma eq_zero_iff_nsmul_and_coordP (hM : TAx M) :
    ∀ (m : ℕ), 1 ≤ m → ∀ z : M,
      z = 0 ↔ m • z = 0 ∧ ∀ (p : ℕ) (hp : p.Prime), p ∣ m → coordP hM p hp z = 0 := by
  intro m
  refine Nat.strong_induction_on m fun m ih hm z => ?_
  constructor
  · rintro rfl; exact ⟨smul_zero m, fun _ _ _ => map_zero _⟩
  · rintro ⟨hmz, hall⟩
    by_cases hm1 : m = 1
    · subst hm1; simpa using hmz
    · rcases Nat.exists_prime_and_dvd hm1 with ⟨p, hp, k, rfl⟩
      have hk1 : 1 ≤ k := by
        rcases k with _ | k; · simp at hm
        · omega
      have hkl : k < p * k := lt_mul_of_one_lt_left (by omega) hp.one_lt
      have hpz : p • z = 0 := (ih k hkl hk1 (p • z)).mpr
        ⟨by rwa [← mul_nsmul', mul_comm k p], fun q hq hqk => by
          rw [coordP_nsmul, hall q hq (dvd_mul_of_dvd_right hqk p), mul_zero]⟩
      rcases (coordP_eq_zero_iff hM p hp z).mp (hall p hp (dvd_mul_right p k)) with ⟨y, rfl⟩
      exact (hM.prime_split p hp).choose_spec.2.2.2.2 (p • y) y hpz rfl

private lemma crt_coordP (hM : TAx M) (F : Finset Primes) (tgt : Primes → ℕ) :
    ∃ y : M, ∀ p ∈ F, coordP hM p.1 p.2 y = (tgt p : ZMod p.1) := by
  refine ⟨∑ q ∈ F, tgt q • genP hM q.1 q.2, fun p hp => ?_⟩
  rw [map_sum, Finset.sum_eq_single p]
  · rw [coordP_nsmul, coordP_genP_self, mul_one]
  · intro q _ hqp
    rw [coordP_nsmul, coordP_genP_ne hM p.2 q.2 (fun e => hqp (Subtype.ext e.symm)), mul_zero]
  · intro hnp; exact absurd hp hnp

private def primeSetOf (m : ℕ) : Finset Primes :=
  let S := (Finset.range (m + 1)).filter Nat.Prime
  S.attach.map
    ⟨fun x : {k // k ∈ S} => (⟨x.1, (Finset.mem_filter.mp x.2).2⟩ : Primes),
      fun _ _ h => Subtype.ext (congrArg (fun z : Primes => z.1) h)⟩

private def primeFactorsP (m : ℕ) : Finset Primes :=
  (primeSetOf m).filter fun p => p.1 ∣ m

private lemma mem_primeFactorsP {m : ℕ} (hm : 1 ≤ m) (p : Primes) :
    p ∈ primeFactorsP m ↔ p.1 ∣ m := by
  simp only [primeFactorsP, primeSetOf, Finset.mem_filter, Finset.mem_map, Finset.mem_attach,
    true_and, and_iff_right_iff_imp]
  intro hdvd
  exact ⟨⟨p.1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hdvd)), p.2⟩⟩, rfl⟩

private lemma nsmul_sol_freedom (hM : TAx M) {m : ℕ} (hm : 1 ≤ m) {x : M}
    (hdiv : ∀ p ∈ primeFactorsP m, coordP hM p.1 p.2 x = 0)
    (tgt : ∀ p : Primes, ZMod p.1) :
    ∃ y : M, m • y = x ∧ ∀ p ∈ primeFactorsP m, coordP hM p.1 p.2 y = tgt p := by
  rcases (dvd_nat_iff_coordP hM m hm x).mpr
    (fun p hp hpm => hdiv ⟨p, hp⟩ ((mem_primeFactorsP hm ⟨p, hp⟩).mpr hpm)) with ⟨y₀, hy₀⟩
  let u : M := ∑ q ∈ primeFactorsP m, (tgt q - coordP hM q.1 q.2 y₀).val • genP hM q.1 q.2
  refine ⟨y₀ + u, ?_, fun p hp => ?_⟩
  · rw [smul_add, hy₀, add_eq_left]
    have h0 : u = 0 ∨ m • u = 0 := Or.inr (by
      change m • (∑ q ∈ primeFactorsP m, (tgt q - coordP hM q.1 q.2 y₀).val • genP hM q.1 q.2) = 0
      have hz : ∀ q ∈ primeFactorsP m,
          m • ((tgt q - coordP hM q.1 q.2 y₀).val • genP hM q.1 q.2) = 0 := fun q hq => by
        rcases (mem_primeFactorsP hm q).mp hq with ⟨k, hk⟩
        rw [smul_comm, hk, mul_comm q.1 k, mul_nsmul', genP_nsmul, smul_zero, smul_zero]
      exact (map_sum (nsmulAddMonoidHom m) _ (primeFactorsP m)).trans (Finset.sum_eq_zero hz))
    exact h0.elim (fun e => by simp [e]) id
  · rw [map_add, map_sum, Finset.sum_eq_single p]
    · have : Fact p.1.Prime := ⟨p.2⟩
      rw [coordP_nsmul, coordP_genP_self, mul_one, ZMod.natCast_zmod_val, add_sub_cancel]
    · intro q _ hqp
      rw [coordP_nsmul, coordP_genP_ne hM p.2 q.2 (fun e => hqp (Subtype.ext e.symm)), mul_zero]
    · intro hnp; exact absurd hp hnp

private lemma linear_avoidance (hM : TAx M) (P : ℕ) (hP : 1 ≤ P)
    (bad : List (ℤ × M)) (hbad : ∀ q ∈ bad, q.1 ≠ 0) :
    ∃ w : M, ∀ q ∈ bad, q.1 • (P • w) ≠ q.2 := by
  let R : ℕ := (bad.map fun q => q.1.natAbs).prod
  have hR : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr <| List.prod_ne_zero fun h0 => by
    rcases List.mem_map.mp h0 with ⟨q, hq, hqa⟩
    exact hbad q hq (Int.natAbs_eq_zero.mp hqa)
  let K : ℕ := P * R
  have hK : 1 ≤ K := Nat.mul_le_mul hP hR
  rcases hM.inf_mul K hK (bad.length + 1) with ⟨f, hf⟩
  have huniq : ∀ q ∈ bad, ∀ i j : Fin (bad.length + 1),
      q.1 • (P • f i) = q.2 → q.1 • (P • f j) = q.2 → i = j := by
    intro q hq i j hi hj
    by_contra hij
    apply hf i j hij
    have hdvd : q.1.natAbs ∣ R := List.dvd_prod (List.mem_map_of_mem (f := fun z => z.1.natAbs) hq)
    rcases hdvd with ⟨s, hs⟩
    have heq : q.1 • (P • f i) = q.1 • (P • f j) := hi.trans hj.symm
    have habs : q.1.natAbs • (P • f i) = q.1.natAbs • (P • f j) := by
      rcases Int.natAbs_eq q.1 with h1 | h1
      · simpa [← natCast_zsmul, ← h1] using heq
      · have hneg : (-q.1) • (P • f i) = (-q.1) • (P • f j) := by
          simp only [neg_smul, heq]
        have h2 : (q.1.natAbs : ℤ) = -q.1 := by omega
        simpa [← natCast_zsmul, h2] using hneg
    calc K • f i = s • (q.1.natAbs • (P • f i)) := by
          simp only [K, hs, ← mul_nsmul']; congr 1; ring
      _ = s • (q.1.natAbs • (P • f j)) := by rw [habs]
      _ = K • f j := by simp only [K, hs, ← mul_nsmul']; congr 1; ring
  classical
  let hit : Finset (Fin (bad.length + 1)) :=
    (Finset.range bad.length).biUnion fun idx =>
      Finset.univ.filter fun i =>
        ∃ h : idx < bad.length, (bad[idx]'h).1 • (P • f i) = (bad[idx]'h).2
  have hcard : hit.card ≤ bad.length := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ idx ∈ Finset.range bad.length,
          (Finset.univ.filter fun i : Fin (bad.length + 1) =>
            ∃ h : idx < bad.length, (bad[idx]'h).1 • (P • f i) = (bad[idx]'h).2).card
        ≤ ∑ _idx ∈ Finset.range bad.length, 1 := by
          refine Finset.sum_le_sum fun idx hidx => ?_
          rw [Finset.card_le_one]
          intro i hi j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          rcases hi with ⟨hlt, hi'⟩
          rcases hj with ⟨_, hj'⟩
          exact huniq (bad[idx]'hlt) (List.getElem_mem hlt) i j hi' hj'
      _ = bad.length := by simp
  have hex : ∃ i : Fin (bad.length + 1), i ∉ hit := by
    by_contra hall
    have huniv : hit = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i =>
      Classical.not_not.mp fun hni => hall ⟨i, hni⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  rcases hex with ⟨i₀, hi₀⟩
  refine ⟨f i₀, fun q hq heq => hi₀ ?_⟩
  rcases List.getElem_of_mem hq with ⟨idx, hlt, rfl⟩
  exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_range.mpr hlt,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, heq⟩⟩

end TAxGroup

/-! ### Section 3: Model-uniform quantifier elimination for `TAx` -/

private inductive BForm (n : ℕ) : Type
  | eqZ (c : Fin n → ℤ)
  | dvdP (p : Primes) (c : Fin n → ℤ)
  | bot
  | imp (φ ψ : BForm n)

private def BForm.top {n : ℕ} : BForm n := .imp .bot .bot
private def BForm.neg {n : ℕ} (φ : BForm n) : BForm n := .imp φ .bot
private def BForm.disj {n : ℕ} (φ ψ : BForm n) : BForm n := .imp φ.neg ψ
private def BForm.conj {n : ℕ} (φ ψ : BForm n) : BForm n := (BForm.imp φ ψ.neg).neg

private def linEval {M : Type} [AddCommGroup M] {n : ℕ} (c : Fin n → ℤ) (v : Fin n → M) : M :=
  ∑ i : Fin n, c i • v i

private lemma linEval_snoc {M : Type} [AddCommGroup M] {n : ℕ}
    (c : Fin (n + 1) → ℤ) (v : Fin n → M) (y : M) :
    linEval c (Fin.snoc v y) = linEval (Fin.init c) v + c (Fin.last n) • y := by
  simp only [linEval, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init]

private lemma linEval_add {M : Type} [AddCommGroup M] {n : ℕ}
    (c₁ c₂ : Fin n → ℤ) (v : Fin n → M) :
    linEval (c₁ + c₂) v = linEval c₁ v + linEval c₂ v := by
  simp only [linEval, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private lemma linEval_sub {M : Type} [AddCommGroup M] {n : ℕ}
    (c₁ c₂ : Fin n → ℤ) (v : Fin n → M) :
    linEval (c₁ - c₂) v = linEval c₁ v - linEval c₂ v := by
  simp only [linEval, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private lemma linEval_smul {M : Type} [AddCommGroup M] {n : ℕ}
    (r : ℤ) (c : Fin n → ℤ) (v : Fin n → M) :
    linEval (r • c) v = r • linEval c v := by
  simp only [linEval, Pi.smul_apply, smul_eq_mul, mul_smul]
  exact (map_sum (zsmulAddGroupHom r) (fun i => c i • v i) Finset.univ).symm

private def BForm.eval {M : Type} [AddCommGroup M] {n : ℕ} : BForm n → (Fin n → M) → Prop
  | .eqZ c, v => linEval c v = 0
  | .dvdP p c, v => ∃ z : M, p.1 • z = linEval c v
  | .bot, _ => False
  | .imp φ ψ, v => φ.eval v → ψ.eval v

private lemma BForm.eval_top {M : Type} [AddCommGroup M] {n : ℕ} (v : Fin n → M) :
    (BForm.top : BForm n).eval v ↔ True := by simp [BForm.top, BForm.eval]

private lemma BForm.eval_neg {M : Type} [AddCommGroup M] {n : ℕ} (φ : BForm n) (v : Fin n → M) :
    φ.neg.eval v ↔ ¬ φ.eval v := Iff.rfl

private lemma BForm.eval_disj {M : Type} [AddCommGroup M] {n : ℕ}
    (φ ψ : BForm n) (v : Fin n → M) :
    (φ.disj ψ).eval v ↔ φ.eval v ∨ ψ.eval v := by
  exact ⟨fun h => Classical.byCases Or.inl (fun hn => Or.inr (h hn)),
    fun h hn => h.elim (fun hp => absurd hp hn) id⟩

private lemma BForm.eval_conj {M : Type} [AddCommGroup M] {n : ℕ}
    (φ ψ : BForm n) (v : Fin n → M) :
    (φ.conj ψ).eval v ↔ φ.eval v ∧ ψ.eval v := by
  exact ⟨fun h => ⟨Classical.byContradiction fun hn => h fun hp => absurd hp hn,
      Classical.byContradiction fun hn => h fun _ => hn⟩,
    fun ⟨h1, h2⟩ h => h h1 h2⟩

private def BForm.conjList {n : ℕ} : List (BForm n) → BForm n
  | [] => .top
  | φ :: rest => φ.conj (BForm.conjList rest)

private def BForm.disjList {n : ℕ} : List (BForm n) → BForm n
  | [] => .bot
  | φ :: rest => φ.disj (BForm.disjList rest)

private lemma BForm.eval_conjList {M : Type} [AddCommGroup M] {n : ℕ}
    (ls : List (BForm n)) (v : Fin n → M) :
    (BForm.conjList ls).eval v ↔ ∀ φ ∈ ls, φ.eval v := by
  induction ls with
  | nil => simp [BForm.conjList, BForm.eval_top]
  | cons φ rest ih => simp [BForm.conjList, BForm.eval_conj, ih]

private lemma BForm.eval_disjList {M : Type} [AddCommGroup M] {n : ℕ}
    (ls : List (BForm n)) (v : Fin n → M) :
    (BForm.disjList ls).eval v ↔ ∃ φ ∈ ls, φ.eval v := by
  induction ls with
  | nil => simp [BForm.disjList, BForm.eval]
  | cons φ rest ih => simp [BForm.disjList, BForm.eval_disj, ih]

private lemma eval_dvdP_iff_coordP {M : Type} [AddCommGroup M] (hM : TAx M) {n : ℕ}
    (p : Primes) (c : Fin n → ℤ) (v : Fin n → M) :
    (BForm.dvdP p c).eval v ↔ coordP hM p.1 p.2 (linEval c v) = 0 :=
  (coordP_eq_zero_iff hM p.1 p.2 (linEval c v)).symm

private inductive Lit (n : ℕ) : Type
  | posEq (c : Fin n → ℤ)
  | negEq (c : Fin n → ℤ)
  | posDvd (p : Primes) (c : Fin n → ℤ)
  | negDvd (p : Primes) (c : Fin n → ℤ)

private def Lit.toBForm {n : ℕ} : Lit n → BForm n
  | .posEq c => .eqZ c
  | .negEq c => BForm.neg (.eqZ c)
  | .posDvd p c => .dvdP p c
  | .negDvd p c => BForm.neg (.dvdP p c)

private def Lit.negate {n : ℕ} : Lit n → Lit n
  | .posEq c => .negEq c
  | .negEq c => .posEq c
  | .posDvd p c => .negDvd p c
  | .negDvd p c => .posDvd p c

private def Lit.eval {M : Type} [AddCommGroup M] {n : ℕ} (L : Lit n) (v : Fin n → M) : Prop :=
  L.toBForm.eval v

private lemma Lit.eval_negate {M : Type} [AddCommGroup M] {n : ℕ} (L : Lit n) (v : Fin n → M) :
    L.negate.eval v ↔ ¬ L.eval v := by
  cases L <;> simp [Lit.negate, Lit.eval, Lit.toBForm, BForm.eval_neg]

private def evalCube {M : Type} [AddCommGroup M] {n : ℕ} (cb : List (Lit n)) (v : Fin n → M) :
    Prop :=
  ∀ L ∈ cb, L.eval v

private def evalDNF {M : Type} [AddCommGroup M] {n : ℕ}
    (dnf : List (List (Lit n))) (v : Fin n → M) : Prop :=
  ∃ cb ∈ dnf, evalCube cb v

private def dnfAnd {n : ℕ} (d₁ d₂ : List (List (Lit n))) : List (List (Lit n)) :=
  d₁.flatMap fun c₁ => d₂.map fun c₂ => c₁ ++ c₂

private lemma evalDNF_and {M : Type} [AddCommGroup M] {n : ℕ}
    (d₁ d₂ : List (List (Lit n))) (v : Fin n → M) :
    evalDNF (dnfAnd d₁ d₂) v ↔ evalDNF d₁ v ∧ evalDNF d₂ v := by
  constructor
  · rintro ⟨cb, hcb, h⟩
    rcases List.mem_flatMap.mp hcb with ⟨c₁, hc₁, hcb'⟩
    rcases List.mem_map.mp hcb' with ⟨c₂, hc₂, rfl⟩
    exact ⟨⟨c₁, hc₁, fun L hL => h L (List.mem_append_left _ hL)⟩,
      ⟨c₂, hc₂, fun L hL => h L (List.mem_append_right _ hL)⟩⟩
  · rintro ⟨⟨c₁, hc₁, h₁⟩, ⟨c₂, hc₂, h₂⟩⟩
    refine ⟨c₁ ++ c₂, List.mem_flatMap.mpr ⟨c₁, hc₁, List.mem_map.mpr ⟨c₂, hc₂, rfl⟩⟩,
      fun L hL => (List.mem_append.mp hL).elim (h₁ L) (h₂ L)⟩

mutual
  private def toDNF {n : ℕ} : BForm n → List (List (Lit n))
    | .eqZ c => [ [.posEq c] ]
    | .dvdP p c => [ [.posDvd p c] ]
    | .bot => []
    | .imp φ ψ => toNegDNF φ ++ toDNF ψ

  private def toNegDNF {n : ℕ} : BForm n → List (List (Lit n))
    | .eqZ c => [ [.negEq c] ]
    | .dvdP p c => [ [.negDvd p c] ]
    | .bot => [ [] ]
    | .imp φ ψ => dnfAnd (toDNF φ) (toNegDNF ψ)
end

private lemma evalDNF_toDNF_and_neg {M : Type} [AddCommGroup M] {n : ℕ} (v : Fin n → M) :
    ∀ φ : BForm n, (evalDNF (toDNF φ) v ↔ φ.eval v) ∧ (evalDNF (toNegDNF φ) v ↔ ¬ φ.eval v)
  | .eqZ c => by simp [toDNF, toNegDNF, evalDNF, evalCube, Lit.eval, Lit.toBForm, BForm.eval_neg]
  | .dvdP p c => by
    simp [toDNF, toNegDNF, evalDNF, evalCube, Lit.eval, Lit.toBForm, BForm.eval_neg]
  | .bot => by simp [toDNF, toNegDNF, evalDNF, evalCube, BForm.eval]
  | .imp φ ψ => by
    rcases evalDNF_toDNF_and_neg v φ with ⟨ih1, ih1n⟩
    rcases evalDNF_toDNF_and_neg v ψ with ⟨ih2, ih2n⟩
    simp only [toDNF, toNegDNF, evalDNF_and, BForm.eval]
    have happ : evalDNF (toNegDNF φ ++ toDNF ψ) v ↔
        evalDNF (toNegDNF φ) v ∨ evalDNF (toDNF ψ) v := by
      exact ⟨fun ⟨c, hc, h⟩ =>
          (List.mem_append.mp hc).elim (fun l => Or.inl ⟨c, l, h⟩) (fun r => Or.inr ⟨c, r, h⟩),
        fun h => h.elim (fun ⟨c, l, hc⟩ => ⟨c, List.mem_append_left _ l, hc⟩)
          (fun ⟨c, r, hc⟩ => ⟨c, List.mem_append_right _ r, hc⟩)⟩
    rw [happ, ih1, ih1n, ih2, ih2n]
    exact ⟨⟨fun h hp => h.elim (fun hn => absurd hp hn) id,
        fun h => Classical.byCases (fun hp => Or.inr (h hp)) Or.inl⟩,
      ⟨fun ⟨hp, hn⟩ h => hn (h hp),
        fun h => ⟨Classical.byContradiction fun hn => h fun hp => absurd hp hn,
          fun hq => h fun _ => hq⟩⟩⟩

/-- Eliminate a single prime coordinate `ζ ∈ ZMod p` from `∀ d ∈ posDs, ζ + d·v = 0` and
`∀ d ∈ negDs, ζ + d·v ≠ 0`. -/
private noncomputable def elimPrime {n : ℕ} (p : Primes)
    (posDs negDs : List (Fin n → ℤ)) : BForm n :=
  match posDs with
  | d₀ :: rest =>
    BForm.conj
      (BForm.conjList (rest.map fun d => BForm.dvdP p (d - d₀)))
      (BForm.conjList (negDs.map fun d => (BForm.dvdP p (d - d₀)).neg))
  | [] =>
    let k := negDs.length
    let injForm : (Fin p.1 → Fin k) → BForm n := fun f =>
      BForm.conjList <| (List.finRange p.1).flatMap fun i =>
        (List.finRange p.1).map fun j =>
          if i = j then BForm.top
          else (BForm.dvdP p (negDs[f i] - negDs[f j])).neg
    (BForm.disjList ((Finset.univ : Finset (Fin p.1 → Fin k)).toList.map injForm)).neg

private lemma elimPrime_spec {M : Type} [AddCommGroup M] (hM : TAx M) {n : ℕ}
    (p : Primes) (posDs negDs : List (Fin n → ℤ)) (v : Fin n → M) :
    (elimPrime p posDs negDs).eval v ↔
      ∃ ζ : ZMod p.1,
        (∀ d ∈ posDs, ζ + coordP hM p.1 p.2 (linEval d v) = 0) ∧
        (∀ d ∈ negDs, ζ + coordP hM p.1 p.2 (linEval d v) ≠ 0) := by
  cases posDs with
  | cons d₀ rest =>
    simp only [elimPrime, BForm.eval_conj, BForm.eval_conjList, List.mem_map, List.mem_cons]
    constructor
    · rintro ⟨hpos, hneg⟩
      refine ⟨-coordP hM p.1 p.2 (linEval d₀ v), ?_, ?_⟩
      · rintro d (rfl | hd)
        · exact neg_add_cancel _
        · have he : coordP hM p.1 p.2 (linEval d v) = coordP hM p.1 p.2 (linEval d₀ v) := by
            have h0 := (eval_dvdP_iff_coordP hM p (d - d₀) v).mp (hpos _ ⟨d, hd, rfl⟩)
            rwa [linEval_sub, map_sub, sub_eq_zero] at h0
          rw [he, neg_add_cancel]
      · intro d hd heq
        have hn : ¬ (BForm.dvdP p (d - d₀)).eval v := hneg _ ⟨d, hd, rfl⟩
        apply hn
        rw [eval_dvdP_iff_coordP hM, linEval_sub, map_sub, sub_eq_add_neg, add_comm]
        exact heq
    · rintro ⟨ζ, hpos, hneg⟩
      have hζ : ζ = -coordP hM p.1 p.2 (linEval d₀ v) :=
        eq_neg_of_add_eq_zero_left (hpos d₀ (Or.inl rfl))
      subst hζ
      refine ⟨?_, ?_⟩
      · rintro _ ⟨d, hd, rfl⟩
        rw [eval_dvdP_iff_coordP hM, linEval_sub, map_sub, sub_eq_add_neg, add_comm]
        exact hpos d (Or.inr hd)
      · rintro _ ⟨d, hd, rfl⟩ hdvd
        rw [eval_dvdP_iff_coordP hM, linEval_sub, map_sub, sub_eq_zero] at hdvd
        exact hneg d hd (by rw [hdvd, neg_add_cancel])
  | nil =>
    simp only [elimPrime, BForm.eval_neg, BForm.eval_disjList, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and]
    constructor
    · intro hnot
      by_contra hno
      have hsurj : ∀ ζ : ZMod p.1, ∃ idx : Fin negDs.length,
          coordP hM p.1 p.2 (linEval negDs[idx] v) = -ζ := by
        intro ζ
        have hex : ∃ d ∈ negDs, ζ + coordP hM p.1 p.2 (linEval d v) = 0 := by
          by_contra h1
          exact hno ⟨ζ, (fun _ h => by cases h), fun d hd h2 => h1 ⟨d, hd, h2⟩⟩
        rcases hex with ⟨d, hd, heq⟩
        rcases List.getElem_of_mem hd with ⟨i, hlt, rfl⟩
        exact ⟨⟨i, hlt⟩, eq_neg_of_add_eq_zero_right heq⟩
      choose g hg using hsurj
      let f : Fin p.1 → Fin negDs.length := fun i => g (i.1 : ZMod p.1)
      apply hnot
      refine ⟨_, ⟨f, rfl⟩, (BForm.eval_conjList _ v).mpr fun φ hφ => ?_⟩
      rcases List.mem_flatMap.mp hφ with ⟨i, _, hφ'⟩
      rcases List.mem_map.mp hφ' with ⟨j, _, rfl⟩
      by_cases hij : i = j
      · rw [if_pos hij]; exact id
      · rw [if_neg hij, BForm.eval_neg, eval_dvdP_iff_coordP hM, linEval_sub, map_sub,
          sub_eq_zero]
        intro heq
        have hcast : (i.1 : ZMod p.1) = (j.1 : ZMod p.1) :=
          neg_injective ((hg _).symm.trans (heq.trans (hg _)))
        have hi : i.1 = (i.1 : ZMod p.1).val := (ZMod.val_natCast_of_lt i.2).symm
        have hj : j.1 = (j.1 : ZMod p.1).val := (ZMod.val_natCast_of_lt j.2).symm
        exact hij (Fin.ext (hi.trans ((congrArg ZMod.val hcast).trans hj.symm)))
    · rintro ⟨ζ, _, hζ⟩ ⟨_, ⟨f, rfl⟩, hf⟩
      rw [BForm.eval_conjList] at hf
      let valAt : Fin p.1 → ZMod p.1 := fun i => -coordP hM p.1 p.2 (linEval negDs[f i] v)
      have hinj : Function.Injective valAt := by
        intro i j heq
        by_contra hij
        let inner : Fin p.1 → List (BForm n) := fun a =>
          (List.finRange p.1).map fun b =>
            if a = b then .top else .neg (.dvdP p (negDs[f a] - negDs[f b]))
        have hmem : (if i = j then BForm.top
            else BForm.neg (BForm.dvdP p (negDs[f i] - negDs[f j]))) ∈
            (List.finRange p.1).flatMap inner :=
          List.mem_flatMap.mpr
            ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
        have h1 := hf _ hmem
        rw [if_neg hij, BForm.eval_neg, eval_dvdP_iff_coordP hM, linEval_sub, map_sub,
          sub_eq_zero] at h1
        exact h1 (neg_injective heq)
      have hcard_eq : (Finset.univ.image valAt).card = Fintype.card (ZMod p.1) := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
          ZMod.card p.1]
      have huniv : Finset.univ.image valAt = Finset.univ :=
        Finset.eq_univ_of_card _ hcard_eq
      rcases Finset.mem_image.mp (huniv.symm ▸ Finset.mem_univ ζ) with ⟨i, _, hi⟩
      apply hζ negDs[f i] (List.getElem_mem (f i).2)
      simp only [valAt] at hi
      rw [← hi, neg_add_cancel]

/-- Multiplicative inverse of `r : ℤ` modulo `p` lifted to `ℤ` (when `¬ (p.1 : ℤ) ∣ r`). -/
private noncomputable def invModInt (p : Primes) (r : ℤ) : ℤ := (((r : ZMod p.1)⁻¹).val : ℤ)

private lemma invModInt_mul (p : Primes) (r : ℤ) (hr : (r : ZMod p.1) ≠ 0) :
    ((invModInt p r : ZMod p.1)) * (r : ZMod p.1) = 1 := by
  simp only [invModInt, Int.cast_natCast, ZMod.natCast_zmod_val, inv_mul_cancel₀ hr]

section
open Classical

/-- Eliminate `y` from a prime-local family of `posDvd p c` / `negDvd p c` literals in `cb` for a
single prime `p`. -/

private noncomputable def elimPrimeInCube {n : ℕ} (p : Primes)
    (cb : List (Lit (n + 1))) : BForm n :=
  let posDs : List (Fin n → ℤ) := cb.filterMap fun L =>
    match L with
    | .posDvd q c =>
      if q = p ∧ (c (Fin.last n) : ZMod p.1) ≠ 0 then
        some (invModInt p (c (Fin.last n)) • Fin.init c)
      else none
    | _ => none
  let negDs : List (Fin n → ℤ) := cb.filterMap fun L =>
    match L with
    | .negDvd q c =>
      if q = p ∧ (c (Fin.last n) : ZMod p.1) ≠ 0 then
        some (invModInt p (c (Fin.last n)) • Fin.init c)
      else none
    | _ => none
  elimPrime p posDs negDs

private lemma elimPrimeInCube_spec {M : Type} [AddCommGroup M] (hM : TAx M) {n : ℕ}
    (p : Primes) (cb : List (Lit (n + 1))) (v : Fin n → M) :
    (elimPrimeInCube p cb).eval v ↔
      ∃ ζ : ZMod p.1,
        (∀ c, Lit.posDvd p c ∈ cb → (c (Fin.last n) : ZMod p.1) ≠ 0 →
          coordP hM p.1 p.2 (linEval (Fin.init c) v) + (c (Fin.last n) : ZMod p.1) * ζ = 0) ∧
        (∀ c, Lit.negDvd p c ∈ cb → (c (Fin.last n) : ZMod p.1) ≠ 0 →
          coordP hM p.1 p.2 (linEval (Fin.init c) v) + (c (Fin.last n) : ZMod p.1) * ζ ≠ 0) := by
  rw [elimPrimeInCube, elimPrime_spec hM]
  refine exists_congr fun ζ => ?_
  have hiff : ∀ (c : Fin (n + 1) → ℤ), (c (Fin.last n) : ZMod p.1) ≠ 0 →
      (ζ + coordP hM p.1 p.2 (linEval (invModInt p (c (Fin.last n)) • Fin.init c) v) = 0 ↔
        coordP hM p.1 p.2 (linEval (Fin.init c) v) + (c (Fin.last n) : ZMod p.1) * ζ = 0) := by
    intro c hrc
    have hu := invModInt_mul p (c (Fin.last n)) hrc
    have hu0 : (invModInt p (c (Fin.last n)) : ZMod p.1) ≠ 0 :=
      left_ne_zero_of_mul_eq_one hu
    rw [linEval_smul, coordP_zsmul]
    constructor
    · intro h
      have h1 := congrArg ((c (Fin.last n) : ZMod p.1) * ·) h
      simp only [mul_add, mul_zero, ← mul_assoc, mul_comm (c (Fin.last n) : ZMod p.1)
        (invModInt p (c (Fin.last n)) : ZMod p.1), hu, one_mul] at h1
      rwa [add_comm] at h1
    · intro h
      have h1 := congrArg ((invModInt p (c (Fin.last n)) : ZMod p.1) * ·) h
      simp only [mul_add, mul_zero, ← mul_assoc, hu, one_mul] at h1
      rwa [add_comm] at h1
  apply and_congr
  · constructor
    · intro h c hmem hrc
      exact (hiff c hrc).mp (h _ (List.mem_filterMap.mpr
        ⟨.posDvd p c, hmem, by simp [hrc]⟩))
    · intro h d hd
      rcases List.mem_filterMap.mp hd with ⟨L, hL, hopt⟩
      cases L with
      | posDvd q c =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hopt
        rcases hopt with ⟨⟨rfl, hrc⟩, rfl⟩
        exact (hiff c hrc).mpr (h c hL hrc)
      | _ => simp at hopt
  · constructor
    · intro h c hmem hrc
      exact mt (hiff c hrc).mpr (h _ (List.mem_filterMap.mpr
        ⟨.negDvd p c, hmem, by simp [hrc]⟩))
    · intro h d hd
      rcases List.mem_filterMap.mp hd with ⟨L, hL, hopt⟩
      cases L with
      | negDvd q c =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hopt
        rcases hopt with ⟨⟨rfl, hrc⟩, rfl⟩
        exact mt (hiff c hrc).mp (h c hL hrc)
      | _ => simp at hopt

private noncomputable def yFreeForms {n : ℕ} (cb : List (Lit (n + 1))) : List (BForm n) :=
  cb.filterMap fun L =>
    match L with
    | .posEq c => if c (Fin.last n) = 0 then some (BForm.eqZ (Fin.init c)) else none
    | .negEq c => if c (Fin.last n) = 0 then some (BForm.neg (BForm.eqZ (Fin.init c))) else none
    | .posDvd p c =>
      if (c (Fin.last n) : ZMod p.1) = 0 then some (BForm.dvdP p (Fin.init c)) else none
    | .negDvd p c =>
      if (c (Fin.last n) : ZMod p.1) = 0 then some (BForm.neg (BForm.dvdP p (Fin.init c))) else none

private noncomputable def cubePrimes {n : ℕ} (cb : List (Lit (n + 1))) : Finset Primes :=
  (cb.filterMap fun L =>
    match L with
    | .posDvd p _ => some p
    | .negDvd p _ => some p
    | _ => none).toFinset

/-- Eliminate `y` from a cube containing no `posEq c` with `c (Fin.last n) ≠ 0`. -/
private noncomputable def elimCubeNoPosEq {n : ℕ} (cb : List (Lit (n + 1))) : BForm n :=
  BForm.conj (BForm.conjList (yFreeForms cb))
    (BForm.conjList ((cubePrimes cb).toList.map fun p => elimPrimeInCube p cb))

private lemma elimCubeNoPosEq_spec {M : Type} [AddCommGroup M] (hM : TAx M) {n : ℕ}
    (cb : List (Lit (n + 1)))
    (hno : ∀ c, Lit.posEq c ∈ cb → c (Fin.last n) = 0) (v : Fin n → M) :
    (elimCubeNoPosEq cb).eval v ↔ ∃ y : M, evalCube cb (Fin.snoc v y) := by
  simp only [elimCubeNoPosEq, BForm.eval_conj, BForm.eval_conjList, List.mem_map,
    Finset.mem_toList]
  constructor
  · rintro ⟨hfree, hpr⟩
    let F := cubePrimes cb
    have hζ_ex : ∀ p : Primes, ∃ ζ : ZMod p.1, p ∈ F →
        (∀ c, Lit.posDvd p c ∈ cb → (c (Fin.last n) : ZMod p.1) ≠ 0 →
          coordP hM p.1 p.2 (linEval (Fin.init c) v) + (c (Fin.last n) : ZMod p.1) * ζ = 0) ∧
        (∀ c, Lit.negDvd p c ∈ cb → (c (Fin.last n) : ZMod p.1) ≠ 0 →
          coordP hM p.1 p.2 (linEval (Fin.init c) v) + (c (Fin.last n) : ZMod p.1) * ζ ≠ 0) := by
      intro p
      by_cases hp : p ∈ F
      · rcases (elimPrimeInCube_spec hM p cb v).mp (hpr _ ⟨p, hp, rfl⟩) with ⟨ζ, h1, h2⟩
        exact ⟨ζ, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h => absurd h hp⟩
    choose ζ hζ using hζ_ex
    rcases crt_coordP hM F (fun p => (ζ p).val) with ⟨y₀, hy₀⟩
    have hy₀' : ∀ p ∈ F, coordP hM p.1 p.2 y₀ = ζ p := fun p hp => by
          rw [hy₀ p hp, ZMod.natCast_zmod_val]
    let P : ℕ := ∏ p ∈ F, p.1
    have hP : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr <|
      Finset.prod_ne_zero_iff.mpr fun p _ => p.2.ne_zero
    let bad : List (ℤ × M) := cb.filterMap fun L =>
      match L with
      | .negEq c =>
        if c (Fin.last n) = 0 then none
        else some (c (Fin.last n), -(linEval (Fin.init c) v + c (Fin.last n) • y₀))
      | _ => none
    have hbad : ∀ q ∈ bad, q.1 ≠ 0 := by
      intro q hq
      rcases List.mem_filterMap.mp hq with ⟨L, _, hopt⟩
      cases L with
      | negEq c =>
        by_cases hc0 : c (Fin.last n) = 0 <;> simp [hc0] at hopt
        rw [← hopt]; exact hc0
      | _ => simp at hopt
    rcases linear_avoidance hM P hP bad hbad with ⟨w, hw⟩
    refine ⟨y₀ + P • w, fun L hL => ?_⟩
    have hcoord : ∀ p ∈ F, coordP hM p.1 p.2 (y₀ + P • w) = ζ p := fun p hp => by
      have hdvd : p.1 ∣ P := Finset.dvd_prod_of_mem (fun q : Primes => q.1) hp
      rw [map_add, hy₀' p hp, coordP_nsmul, (ZMod.natCast_eq_zero_iff P p.1).mpr hdvd,
        zero_mul, add_zero]
    cases L with
    | posEq c =>
      have hc0 := hno c hL
      have hf := hfree _ (List.mem_filterMap.mpr ⟨Lit.posEq c, hL, if_pos hc0⟩)
      simp only [Lit.eval, Lit.toBForm, BForm.eval, linEval_snoc, hc0, zero_smul, add_zero]
      exact hf
    | negEq c =>
      simp only [Lit.eval, Lit.toBForm, BForm.eval_neg, BForm.eval, linEval_snoc]
      by_cases hc0 : c (Fin.last n) = 0
      · have hf := hfree _ (List.mem_filterMap.mpr ⟨Lit.negEq c, hL, if_pos hc0⟩)
        simpa [BForm.eval_neg, BForm.eval, hc0] using hf
      · have hmem : (c (Fin.last n), -(linEval (Fin.init c) v + c (Fin.last n) • y₀)) ∈ bad :=
          List.mem_filterMap.mpr ⟨.negEq c, hL, by simp [hc0]⟩
        intro heq
        apply hw _ hmem
        rw [smul_add, ← add_assoc] at heq
        exact eq_neg_of_add_eq_zero_right heq
    | posDvd p c =>
      have hpF : p ∈ F := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.posDvd p c, hL, rfl⟩)
      simp only [Lit.eval, Lit.toBForm, eval_dvdP_iff_coordP hM, linEval_snoc, map_add,
        coordP_zsmul, hcoord p hpF]
      by_cases hrc : (c (Fin.last n) : ZMod p.1) = 0
      · rw [hrc, zero_mul, add_zero]
        have hf := hfree _ (List.mem_filterMap.mpr ⟨Lit.posDvd p c, hL, if_pos hrc⟩)
        exact (eval_dvdP_iff_coordP hM p (Fin.init c) v).mp hf
      · exact (hζ p hpF).1 c hL hrc
    | negDvd p c =>
      have hpF : p ∈ F := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.negDvd p c, hL, rfl⟩)
      simp only [Lit.eval, Lit.toBForm, BForm.eval_neg, eval_dvdP_iff_coordP hM, linEval_snoc,
        map_add, coordP_zsmul, hcoord p hpF]
      by_cases hrc : (c (Fin.last n) : ZMod p.1) = 0
      · rw [hrc, zero_mul, add_zero]
        have hf := hfree _ (List.mem_filterMap.mpr ⟨Lit.negDvd p c, hL, if_pos hrc⟩)
        exact mt (eval_dvdP_iff_coordP hM p (Fin.init c) v).mpr hf
      · exact (hζ p hpF).2 c hL hrc
  · rintro ⟨y, hy⟩
    refine ⟨?_, ?_⟩
    · intro φ hφ
      rcases List.mem_filterMap.mp hφ with ⟨L, hL, hopt⟩
      have hLy := hy L hL
      cases L with
      | posEq c =>
        by_cases hc0 : c (Fin.last n) = 0 <;> simp [hc0] at hopt
        subst hopt
        simpa [Lit.eval, Lit.toBForm, BForm.eval, linEval_snoc, hc0] using hLy
      | negEq c =>
        by_cases hc0 : c (Fin.last n) = 0 <;> simp [hc0] at hopt
        subst hopt
        simpa [Lit.eval, Lit.toBForm, BForm.eval_neg, BForm.eval, linEval_snoc, hc0] using hLy
      | posDvd p c =>
        by_cases hrc : (c (Fin.last n) : ZMod p.1) = 0 <;> simp [hrc] at hopt
        subst hopt
        simp only [Lit.eval, Lit.toBForm, eval_dvdP_iff_coordP hM, linEval_snoc, map_add,
          coordP_zsmul, hrc, zero_mul, add_zero] at hLy
        exact (eval_dvdP_iff_coordP hM p (Fin.init c) v).mpr hLy
      | negDvd p c =>
        by_cases hrc : (c (Fin.last n) : ZMod p.1) = 0 <;> simp [hrc] at hopt
        subst hopt
        simp only [Lit.eval, Lit.toBForm, BForm.eval_neg, eval_dvdP_iff_coordP hM, linEval_snoc,
          map_add, coordP_zsmul, hrc, zero_mul, add_zero] at hLy
        exact mt (eval_dvdP_iff_coordP hM p (Fin.init c) v).mp hLy
    · rintro _ ⟨p, _, rfl⟩
      refine (elimPrimeInCube_spec hM p cb v).mpr ⟨coordP hM p.1 p.2 y, ?_, ?_⟩
      · intro c hmem _
        have hLy := hy (.posDvd p c) hmem
        simpa [Lit.eval, Lit.toBForm, eval_dvdP_iff_coordP hM, linEval_snoc, map_add,
          coordP_zsmul] using hLy
      · intro c hmem _
        have hLy := hy (.negDvd p c) hmem
        simpa [Lit.eval, Lit.toBForm, BForm.eval_neg, eval_dvdP_iff_coordP hM, linEval_snoc,
          map_add, coordP_zsmul] using hLy

/-- Eliminate `y` under a positive equation `(m : ℤ) • y = b₀ · v` (`m ≥ 1`), rewriting every
literal of `cb` so that `y` only appears in `dvdP q` literals with `q ∈ primeFactorsP m`. -/
private noncomputable def rwPosEq {n : ℕ} (m : ℕ) (b₀ : Fin n → ℤ)
    (c : Fin (n + 1) → ℤ) : BForm (n + 1) :=
  let comb : Fin n → ℤ := (m : ℤ) • Fin.init c + c (Fin.last n) • b₀
  BForm.conj (.eqZ (Fin.snoc comb 0))
    (BForm.conjList ((primeFactorsP m).toList.map fun q => BForm.dvdP q c))

private noncomputable def rwPosDvd {n : ℕ} (m : ℕ) (b₀ : Fin n → ℤ)
    (p : Primes) (c : Fin (n + 1) → ℤ) : BForm (n + 1) :=
  if p ∈ primeFactorsP m then .dvdP p c
  else .dvdP p (Fin.snoc ((m : ℤ) • Fin.init c + c (Fin.last n) • b₀) 0)

private noncomputable def rewriteLitUnderEq {n : ℕ} (m : ℕ) (b₀ : Fin n → ℤ) :
    Lit (n + 1) → BForm (n + 1)
  | .posEq c => rwPosEq m b₀ c
  | .negEq c => (rwPosEq m b₀ c).neg
  | .posDvd p c => rwPosDvd m b₀ p c
  | .negDvd p c => (rwPosDvd m b₀ p c).neg

private lemma rewriteLitUnderEq_spec {M : Type} [AddCommGroup M] (hM : TAx M) {n : ℕ}
    {m : ℕ} (hm : 1 ≤ m) (b₀ : Fin n → ℤ) (v : Fin n → M) {y : M}
    (hmy : m • y = linEval b₀ v) (L : Lit (n + 1)) :
    (rewriteLitUnderEq m b₀ L).eval (Fin.snoc v y) ↔ L.eval (Fin.snoc v y) := by
  have hmul : ∀ c : Fin (n + 1) → ℤ,
      linEval (Fin.snoc ((m : ℤ) • Fin.init c + c (Fin.last n) • b₀) 0) (Fin.snoc v y) =
        m • linEval c (Fin.snoc v y) := fun c => by
    rw [linEval_snoc, Fin.snoc_last, Fin.init_snoc, zero_smul, add_zero, linEval_add,
      linEval_smul, linEval_smul, linEval_snoc, smul_add, natCast_zsmul]
    congr 1
    rw [← hmy, ← natCast_zsmul, ← mul_smul, mul_comm (c (Fin.last n)) (m : ℤ),
      mul_smul, natCast_zsmul]
  have hpeq : ∀ c : Fin (n + 1) → ℤ,
      (rewriteLitUnderEq m b₀ (.posEq c)).eval (Fin.snoc v y) ↔
        (Lit.posEq c).eval (Fin.snoc v y) := fun c => by
    simp only [rewriteLitUnderEq, rwPosEq, BForm.eval_conj, BForm.eval_conjList, List.mem_map,
      Finset.mem_toList, Lit.eval, Lit.toBForm]
    change (linEval (Fin.snoc ((m : ℤ) • Fin.init c + c (Fin.last n) • b₀) 0) (Fin.snoc v y) = 0 ∧
      ∀ φ, (∃ q ∈ primeFactorsP m, BForm.dvdP q c = φ) → φ.eval (Fin.snoc v y)) ↔
      linEval c (Fin.snoc v y) = 0
    rw [hmul c, eq_zero_iff_nsmul_and_coordP hM m hm (linEval c (Fin.snoc v y))]
    refine and_congr_right fun _ => ⟨fun h p hp hpm => ?_, ?_⟩
    · exact (eval_dvdP_iff_coordP hM ⟨p, hp⟩ c _).mp
        (h _ ⟨⟨p, hp⟩, (mem_primeFactorsP hm ⟨p, hp⟩).mpr hpm, rfl⟩)
    · rintro h _ ⟨q, hq, rfl⟩
      exact (eval_dvdP_iff_coordP hM q c _).mpr (h q.1 q.2 ((mem_primeFactorsP hm q).mp hq))
  have hpdvd : ∀ (p : Primes) (c : Fin (n + 1) → ℤ),
      (rewriteLitUnderEq m b₀ (.posDvd p c)).eval (Fin.snoc v y) ↔
        (Lit.posDvd p c).eval (Fin.snoc v y) := fun p c => by
    by_cases hp : p ∈ primeFactorsP m
    · simp [rewriteLitUnderEq, rwPosDvd, hp, Lit.eval, Lit.toBForm]
    · have : Fact p.1.Prime := ⟨p.2⟩
      simp only [rewriteLitUnderEq, rwPosDvd, if_neg hp, Lit.eval, Lit.toBForm,
        eval_dvdP_iff_coordP hM,
        hmul c, coordP_nsmul]
      have hm0 : (m : ZMod p.1) ≠ 0 := fun hc =>
        hp ((mem_primeFactorsP hm p).mpr ((ZMod.natCast_eq_zero_iff m p.1).mp hc))
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hm0, fun h => by rw [h, mul_zero]⟩
  cases L with
  | posEq c => exact hpeq c
  | negEq c => exact not_congr (hpeq c)
  | posDvd p c => exact hpdvd p c
  | negDvd p c => exact not_congr (hpdvd p c)

private def isLocalForm {n : ℕ} (Q : Finset Primes) : BForm (n + 1) → Prop
  | .eqZ c => c (Fin.last n) = 0
  | .dvdP p c => c (Fin.last n) = 0 ∨ p ∈ Q
  | .bot => True
  | .imp φ ψ => isLocalForm Q φ ∧ isLocalForm Q ψ

private def isLocalLit {n : ℕ} (Q : Finset Primes) : Lit (n + 1) → Prop
  | .posEq c => c (Fin.last n) = 0
  | .negEq c => c (Fin.last n) = 0
  | .posDvd p c => c (Fin.last n) = 0 ∨ p ∈ Q
  | .negDvd p c => c (Fin.last n) = 0 ∨ p ∈ Q

private lemma isLocal_toDNF {n : ℕ} (Q : Finset Primes) :
    ∀ φ : BForm (n + 1), isLocalForm Q φ →
      (∀ cb ∈ toDNF φ, ∀ L ∈ cb, isLocalLit Q L) ∧
      (∀ cb ∈ toNegDNF φ, ∀ L ∈ cb, isLocalLit Q L)
  | .eqZ c, hc => by simp [toDNF, toNegDNF, isLocalLit, isLocalForm] at hc ⊢; exact hc
  | .dvdP p c, hc => by simp [toDNF, toNegDNF, isLocalLit, isLocalForm] at hc ⊢; exact hc
  | .bot, _ => by simp [toDNF, toNegDNF]
  | .imp φ ψ, ⟨h1, h2⟩ => by
    rcases isLocal_toDNF Q φ h1 with ⟨d1, n1⟩
    rcases isLocal_toDNF Q ψ h2 with ⟨d2, n2⟩
    refine ⟨?_, ?_⟩
    · intro cb hcb L hL
      rcases List.mem_append.mp hcb with h | h
      · exact n1 cb h L hL
      · exact d2 cb h L hL
    · intro cb hcb L hL
      simp only [toNegDNF, dnfAnd, List.mem_flatMap, List.mem_map] at hcb
      rcases hcb with ⟨c₁, hc₁, c₂, hc₂, rfl⟩
      rcases List.mem_append.mp hL with h | h
      · exact d1 c₁ hc₁ L h
      · exact n2 c₂ hc₂ L h

private lemma isLocal_conjList {n : ℕ} (Q : Finset Primes) (ls : List (BForm (n + 1)))
    (h : ∀ φ ∈ ls, isLocalForm Q φ) : isLocalForm Q (BForm.conjList ls) := by
  induction ls with
  | nil => exact ⟨trivial, trivial⟩
  | cons φ rest ih =>
    exact ⟨⟨h φ (List.mem_cons_self ..),
      ⟨ih fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ), trivial⟩⟩, trivial⟩

private lemma isLocal_rewriteLit {n : ℕ} (m : ℕ) (b₀ : Fin n → ℤ) (L : Lit (n + 1)) :
    isLocalForm (primeFactorsP m) (rewriteLitUnderEq m b₀ L) := by
  have hpeq : ∀ c : Fin (n + 1) → ℤ,
      isLocalForm (primeFactorsP m) (rewriteLitUnderEq m b₀ (.posEq c)) := fun c => by
    refine ⟨⟨Fin.snoc_last _ _, ⟨isLocal_conjList _ _ fun φ hφ => ?_, trivial⟩⟩, trivial⟩
    rcases List.mem_map.mp hφ with ⟨q, hq, rfl⟩
    exact Or.inr (Finset.mem_toList.mp hq)
  have hpdvd : ∀ (p : Primes) (c : Fin (n + 1) → ℤ),
      isLocalForm (primeFactorsP m) (rewriteLitUnderEq m b₀ (.posDvd p c)) := fun p c => by
    by_cases hp : p ∈ primeFactorsP m
    · simp [rewriteLitUnderEq, rwPosDvd, hp, isLocalForm]
    · simp [rewriteLitUnderEq, rwPosDvd, hp, isLocalForm]
  cases L with
  | posEq c => exact hpeq c
  | negEq c => exact ⟨hpeq c, trivial⟩
  | posDvd p c => exact hpdvd p c
  | negDvd p c => exact ⟨hpdvd p c, trivial⟩

private lemma evalCube_local_congr {M : Type} [AddCommGroup M] (hM : TAx M) {n : ℕ}
    (Q : Finset Primes) (cb : List (Lit (n + 1))) (hloc : ∀ L ∈ cb, isLocalLit Q L)
    (v : Fin n → M) (y₁ y₂ : M)
    (hcoord : ∀ q ∈ Q, coordP hM q.1 q.2 y₁ = coordP hM q.1 q.2 y₂) :
    evalCube cb (Fin.snoc v y₁) ↔ evalCube cb (Fin.snoc v y₂) := by
  refine forall₂_congr fun L hL => ?_
  have hl := hloc L hL
  cases L with
  | posEq c =>
    change linEval c (Fin.snoc v y₁) = 0 ↔ linEval c (Fin.snoc v y₂) = 0
    simp [linEval_snoc, show c (Fin.last n) = 0 from hl]
  | negEq c =>
    change ¬ linEval c (Fin.snoc v y₁) = 0 ↔ ¬ linEval c (Fin.snoc v y₂) = 0
    simp [linEval_snoc, show c (Fin.last n) = 0 from hl]
  | posDvd p c =>
    simp only [Lit.eval, Lit.toBForm, eval_dvdP_iff_coordP hM, linEval_snoc, map_add, coordP_zsmul]
    rcases hl with hc0 | hpQ
    · simp [hc0]
    · rw [hcoord p hpQ]
  | negDvd p c =>
    simp only [Lit.eval, Lit.toBForm, BForm.eval_neg, eval_dvdP_iff_coordP hM, linEval_snoc,
      map_add, coordP_zsmul]
    rcases hl with hc0 | hpQ
    · simp [hc0]
    · rw [hcoord p hpQ]

private noncomputable def findPosEq {n : ℕ} : List (Lit (n + 1)) → Option (Fin (n + 1) → ℤ)
  | [] => none
  | .posEq c :: rest => if c (Fin.last n) ≠ 0 then some c else findPosEq rest
  | _ :: rest => findPosEq rest

private lemma findPosEq_some {n : ℕ} {cb : List (Lit (n + 1))} {c : Fin (n + 1) → ℤ}
    (h : findPosEq cb = some c) : Lit.posEq c ∈ cb ∧ c (Fin.last n) ≠ 0 := by
  induction cb with
  | nil => simp [findPosEq] at h
  | cons L rest ih =>
    cases L with
    | posEq c' =>
      simp only [findPosEq] at h
      by_cases hc : c' (Fin.last n) ≠ 0
      · rw [if_pos hc] at h; injection h with h; subst h
        exact ⟨List.mem_cons_self .., hc⟩
      · rw [if_neg hc] at h
        exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
    | negEq _ => exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
    | posDvd _ _ => exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
    | negDvd _ _ => exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

private lemma findPosEq_none {n : ℕ} {cb : List (Lit (n + 1))}
    (h : findPosEq cb = none) (c : Fin (n + 1) → ℤ) (hmem : Lit.posEq c ∈ cb) :
    c (Fin.last n) = 0 := by
  induction cb with
  | nil => nomatch hmem
  | cons L rest ih =>
    cases L with
    | posEq c' =>
      simp only [findPosEq] at h
      by_cases hc : c' (Fin.last n) ≠ 0
      · rw [if_pos hc] at h; nomatch h
      · rw [if_neg hc] at h
        rcases List.mem_cons.mp hmem with h1 | h1
        · injection h1 with h1; subst h1; exact Classical.not_not.mp hc
        · exact ih h h1
    | negEq _ => exact ih h ((List.mem_cons.mp hmem).resolve_left nofun)
    | posDvd _ _ => exact ih h ((List.mem_cons.mp hmem).resolve_left nofun)
    | negDvd _ _ => exact ih h ((List.mem_cons.mp hmem).resolve_left nofun)

private noncomputable def elimCube {n : ℕ} (cb : List (Lit (n + 1))) : BForm n :=
  match findPosEq cb with
  | none => elimCubeNoPosEq cb
  | some c₀ =>
    let r₀ : ℤ := c₀ (Fin.last n)
    let m : ℕ := r₀.natAbs
    let b₀ : Fin n → ℤ := if 0 ≤ r₀ then -Fin.init c₀ else Fin.init c₀
    let divCond : BForm n :=
      BForm.conjList ((primeFactorsP m).toList.map fun q => BForm.dvdP q b₀)
    let locForm : BForm (n + 1) := BForm.conjList (cb.map (rewriteLitUnderEq m b₀))
    BForm.conj divCond (BForm.disjList ((toDNF locForm).map elimCubeNoPosEq))

private lemma nsmul_eq_of_posEq {M : Type} [AddCommGroup M] {n : ℕ}
    (c₀ : Fin (n + 1) → ℤ) (v : Fin n → M) (y : M) :
    let r₀ := c₀ (Fin.last n)
    let b₀ : Fin n → ℤ := if 0 ≤ r₀ then -Fin.init c₀ else Fin.init c₀
    linEval c₀ (Fin.snoc v y) = 0 ↔ r₀.natAbs • y = linEval b₀ v := by
  intro r₀ b₀
  rw [linEval_snoc]
  by_cases hr : 0 ≤ r₀
  · have hcast : (r₀.natAbs : ℤ) = r₀ := Int.natAbs_of_nonneg hr
    have hb : linEval b₀ v = -linEval (Fin.init c₀) v := by
      simp only [b₀, if_pos hr, linEval, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    rw [hb, ← natCast_zsmul, hcast]
    exact ⟨fun h => eq_neg_of_add_eq_zero_right h, fun h => by rw [h, add_neg_cancel]⟩
  · have hcast : (r₀.natAbs : ℤ) = -r₀ := by
      rcases Int.natAbs_eq r₀ with h | h <;> omega
    have hb : linEval b₀ v = linEval (Fin.init c₀) v := by simp [b₀, if_neg hr]
    rw [hb, ← natCast_zsmul, hcast, neg_smul]
    exact ⟨fun h => neg_eq_iff_add_eq_zero.mpr (by rwa [add_comm]),
      fun h => by rw [add_comm, ← neg_eq_iff_add_eq_zero]; exact h⟩

private lemma elimCube_spec {M : Type} [AddCommGroup M] (hM : TAx M) {n : ℕ}
    (cb : List (Lit (n + 1))) (v : Fin n → M) :
    (elimCube cb).eval v ↔ ∃ y : M, evalCube cb (Fin.snoc v y) := by
  unfold elimCube
  cases hf : findPosEq cb with
  | none => exact elimCubeNoPosEq_spec hM cb (findPosEq_none hf) v
  | some c₀ =>
    rcases findPosEq_some hf with ⟨hmem₀, hr₀⟩
    set r₀ : ℤ := c₀ (Fin.last n)
    set m : ℕ := r₀.natAbs
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hr₀)
    set b₀ : Fin n → ℤ := if 0 ≤ r₀ then -Fin.init c₀ else Fin.init c₀
    set locForm : BForm (n + 1) := BForm.conjList (cb.map (rewriteLitUnderEq m b₀))
    have hloc : ∀ cb' ∈ toDNF locForm, ∀ L ∈ cb', isLocalLit (primeFactorsP m) L :=
      (isLocal_toDNF (primeFactorsP m) locForm (isLocal_conjList _ _ fun φ hφ => by
        rcases List.mem_map.mp hφ with ⟨L, _, rfl⟩
        exact isLocal_rewriteLit m b₀ L)).1
    simp only [BForm.eval_conj, BForm.eval_conjList, BForm.eval_disjList, List.mem_map,
      Finset.mem_toList]
    constructor
    · rintro ⟨hdiv, _, ⟨cb', hcb', rfl⟩, hcb'v⟩
      have hno' : ∀ c, Lit.posEq c ∈ cb' → c (Fin.last n) = 0 :=
        fun c hc => hloc cb' hcb' (.posEq c) hc
      rcases (elimCubeNoPosEq_spec hM cb' hno' v).mp hcb'v with ⟨y₁, hy₁⟩
      have hdiv' : ∀ q ∈ primeFactorsP m, coordP hM q.1 q.2 (linEval b₀ v) = 0 :=
        fun q hq => (eval_dvdP_iff_coordP hM q b₀ v).mp (hdiv _ ⟨q, hq, rfl⟩)
      rcases nsmul_sol_freedom hM hm hdiv' (fun p => coordP hM p.1 p.2 y₁) with ⟨y, hmy, hcy⟩
      have hy_cb' : evalCube cb' (Fin.snoc v y) :=
        (evalCube_local_congr hM (primeFactorsP m) cb' (hloc cb' hcb') v y y₁ hcy).mpr hy₁
      have hloc_y : locForm.eval (Fin.snoc v y) :=
        (evalDNF_toDNF_and_neg (Fin.snoc v y) locForm).1.mp ⟨cb', hcb', hy_cb'⟩
      rw [BForm.eval_conjList] at hloc_y
      exact ⟨y, fun L hL => (rewriteLitUnderEq_spec hM hm b₀ v hmy L).mp
        (hloc_y _ (List.mem_map_of_mem hL))⟩
    · rintro ⟨y, hy⟩
      have hmy : m • y = linEval b₀ v :=
        (nsmul_eq_of_posEq c₀ v y).mp (hy (.posEq c₀) hmem₀)
      refine ⟨?_, ?_⟩
      · rintro _ ⟨q, hq, rfl⟩
        rcases (mem_primeFactorsP hm q).mp hq with ⟨k, hk⟩
        exact ⟨k • y, by rw [← hmy, hk, mul_nsmul']⟩
      · have hloc_y : locForm.eval (Fin.snoc v y) := by
          rw [BForm.eval_conjList]
          intro φ hφ
          rcases List.mem_map.mp hφ with ⟨L, hL, rfl⟩
          exact (rewriteLitUnderEq_spec hM hm b₀ v hmy L).mpr (hy L hL)
        rcases (evalDNF_toDNF_and_neg (Fin.snoc v y) locForm).1.mpr hloc_y with ⟨cb', hcb', hy'⟩
        have hno' : ∀ c, Lit.posEq c ∈ cb' → c (Fin.last n) = 0 :=
          fun c hc => hloc cb' hcb' (.posEq c) hc
        exact ⟨_, ⟨cb', hcb', rfl⟩, (elimCubeNoPosEq_spec hM cb' hno' v).mpr ⟨y, hy'⟩⟩

private noncomputable def elimEx {n : ℕ} (φ : BForm (n + 1)) : BForm n :=
  BForm.disjList ((toDNF φ).map elimCube)

private lemma elimEx_spec {M : Type} [AddCommGroup M] (hM : TAx M) {n : ℕ}
    (φ : BForm (n + 1)) (v : Fin n → M) :
    (elimEx φ).eval v ↔ ∃ y : M, φ.eval (Fin.snoc v y) := by
  simp only [elimEx, BForm.eval_disjList, List.mem_map]
  constructor
  · rintro ⟨_, ⟨cb, hcb, rfl⟩, hv⟩
    rcases (elimCube_spec hM cb v).mp hv with ⟨y, hy⟩
    exact ⟨y, (evalDNF_toDNF_and_neg (Fin.snoc v y) φ).1.mp ⟨cb, hcb, hy⟩⟩
  · rintro ⟨y, hy⟩
    rcases (evalDNF_toDNF_and_neg (Fin.snoc v y) φ).1.mpr hy with ⟨cb, hcb, hcy⟩
    exact ⟨_, ⟨cb, hcb, rfl⟩, (elimCube_spec hM cb v).mpr ⟨y, hcy⟩⟩

private noncomputable def qe : {n : ℕ} → LGrp.BoundedFormula Empty n → BForm n
  | _, .falsum => .bot
  | _, .equal t₁ t₂ =>
    let c₁ := (term_eq_linComb t₁).choose
    let c₂ := (term_eq_linComb t₂).choose
    .eqZ (c₁ - c₂)
  | _, .rel r _ => r.elim
  | _, .imp φ ψ => .imp (qe φ) (qe ψ)
  | _, .all φ => (elimEx (qe φ).neg).neg

private lemma qe_spec :
    ∀ {n : ℕ} (φ : LGrp.BoundedFormula Empty n) (M : Type) [LGrp.Structure M] [AddCommGroup M],
      CompatStruct M → TAx M → ∀ v : Fin n → M,
        φ.Realize Empty.elim v ↔ (qe φ).eval v
  | _, .falsum, _, _, _, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, M, _, _, hc, _, v => by
    have h₁ := (term_eq_linComb t₁).choose_spec M hc v
    have h₂ := (term_eq_linComb t₂).choose_spec M hc v
    change t₁.realize (Sum.elim Empty.elim v) = t₂.realize (Sum.elim Empty.elim v) ↔
      linEval _ v = 0
    rw [linEval_sub, h₁, h₂, linEval, linEval, sub_eq_zero]
  | _, .rel r _, _, _, _, _, _, _ => r.elim
  | _, .imp φ ψ, M, _, _, hc, hM, v => by
    simp only [qe, Realize, BForm.eval, qe_spec φ M hc hM v, qe_spec ψ M hc hM v]
  | _, .all φ, M, _, _, hc, hM, v => by
    simp only [qe, Realize, BForm.eval_neg, elimEx_spec hM,
      fun y => qe_spec φ M hc hM (Fin.snoc v y)]
    exact ⟨fun h ⟨y, hy⟩ => hy (h y), fun h y => Classical.not_not.mp fun hy => h ⟨y, hy⟩⟩

end

/-! ### Section 4: Simplicity of `T0` (failure of Shelah's tree property) -/

private structure EqFeatDecomp {M : Type} {m r : ℕ} (R : (Fin m → M) → (Fin r → M) → Prop) where
  N : ℕ
  f : Fin N → (Fin m → M) → M
  g : Fin N → (Fin r → M) → M
  combine : (Fin N → Prop) → Prop
  combine_congr : ∀ P Q : Fin N → Prop, (∀ i, P i ↔ Q i) → (combine P ↔ combine Q)
  spec : ∀ (x : Fin m → M) (y : Fin r → M), R x y ↔ combine fun i => f i x = g i y

private lemma linEval_addCases {M : Type} [AddCommGroup M] {m r : ℕ}
    (c : Fin (m + r) → ℤ) (x : Fin m → M) (y : Fin r → M) :
    linEval c (Fin.addCases x y) =
      (∑ i : Fin m, c (Fin.castAdd r i) • x i) + (∑ j : Fin r, c (Fin.natAdd m j) • y j) := by
  simp only [linEval, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]

private noncomputable def bformDecomp {M : Type} [AddCommGroup M] (hM : TAx M) {m r : ℕ} :
    ∀ φ : BForm (m + r), EqFeatDecomp (fun (x : Fin m → M) (y : Fin r → M) =>
      φ.eval (Fin.addCases x y))
  | .eqZ c =>
    { N := 1
      f := fun _ x => ∑ i : Fin m, c (Fin.castAdd r i) • x i
      g := fun _ y => -(∑ j : Fin r, c (Fin.natAdd m j) • y j)
      combine := fun P => P 0
      combine_congr := fun _ _ h => h 0
      spec := fun x y => by
        change linEval c (Fin.addCases x y) = 0 ↔ _
        rw [linEval_addCases]
        exact ⟨eq_neg_of_add_eq_zero_left, fun h => by rw [h, neg_add_cancel]⟩ }
  | .dvdP p c =>
    { N := 1
      f := fun _ x => projP hM p.1 p.2 (∑ i : Fin m, c (Fin.castAdd r i) • x i)
      g := fun _ y => projP hM p.1 p.2 (-(∑ j : Fin r, c (Fin.natAdd m j) • y j))
      combine := fun P => P 0
      combine_congr := fun _ _ h => h 0
      spec := fun x y => by
        rw [eval_dvdP_iff_coordP hM, linEval_addCases, map_add, projP_eq_coordP,
          projP_eq_coordP, map_neg]
        constructor
        · intro h; rw [eq_neg_of_add_eq_zero_left h]
        · intro h
          have heq := genP_inj hM p.1 p.2 _ _ h
          rw [heq, neg_add_cancel] }
  | .bot =>
    { N := 0
      f := Fin.elim0
      g := Fin.elim0
      combine := fun _ => False
      combine_congr := fun _ _ _ => Iff.rfl
      spec := fun _ _ => Iff.rfl }
  | .imp φ ψ =>
    let d₁ := bformDecomp hM φ
    let d₂ := bformDecomp hM ψ
    { N := d₁.N + d₂.N
      f := Fin.addCases d₁.f d₂.f
      g := Fin.addCases d₁.g d₂.g
      combine := fun P =>
        d₁.combine (fun i => P (Fin.castAdd d₂.N i)) →
          d₂.combine (fun j => P (Fin.natAdd d₁.N j))
      combine_congr := fun P Q h => imp_congr
        (d₁.combine_congr _ _ fun i => h (Fin.castAdd d₂.N i))
        (d₂.combine_congr _ _ fun j => h (Fin.natAdd d₁.N j))
      spec := fun x y => by
        change (φ.eval (Fin.addCases x y) → ψ.eval (Fin.addCases x y)) ↔ _
        rw [d₁.spec x y, d₂.spec x y]
        exact imp_congr
          (d₁.combine_congr _ _ fun i => by simp only [Fin.addCases_left])
          (d₂.combine_congr _ _ fun j => by simp only [Fin.addCases_right]) }

/-- A `D`-ary subtree of height `h` inside `List ℕ` rooted at `root`. -/
private inductive SubTree (D : ℕ) : List ℕ → ℕ → Type
  | leaf (root : List ℕ) : SubTree D root 0
  | node (root : List ℕ) (step : Fin D → ℕ) (step_inj : Function.Injective step)
      {h : ℕ} (child : ∀ j : Fin D, SubTree D (root ++ [step j]) h) : SubTree D root (h + 1)

private def SubTree.unpack {D h : ℕ} {root : List ℕ} :
    SubTree D root (h + 1) →
      Σ' (step : Fin D → ℕ) (_ : Function.Injective step),
        ∀ j : Fin D, SubTree D (root ++ [step j]) h
  | .node _ step sinj child => ⟨step, sinj, child⟩

private lemma SubTree.eq_node_unpack {D h : ℕ} {root : List ℕ} (T : SubTree D root (h + 1)) :
    T = .node root T.unpack.1 T.unpack.2.1 T.unpack.2.2 := by
  cases T; rfl

private def SubTree.full (D : ℕ) : ∀ (h : ℕ) (root : List ℕ), SubTree D root h
  | 0, root => .leaf root
  | h + 1, root =>
    .node root (fun j => j.1) (fun _ _ e => Fin.ext e)
      (fun j => SubTree.full D h (root ++ [j.1]))

private def SubTree.rebranch {D₁ D₂ : ℕ} (ι : Fin D₁ → Fin D₂) (hι : Function.Injective ι) :
    ∀ {root : List ℕ} {h : ℕ}, SubTree D₂ root h → SubTree D₁ root h
  | _, 0, .leaf root => .leaf root
  | _, _ + 1, .node root step sinj child =>
    .node root (step ∘ ι) (sinj.comp hι) (fun j => SubTree.rebranch ι hι (child (ι j)))

private def SubTree.pathNodes {D : ℕ} :
    ∀ {root : List ℕ} {h : ℕ}, SubTree D root h → (Fin h → Fin D) → Fin h → List ℕ
  | _, 0, _, _, i => i.elim0
  | _, _ + 1, .node root step _ child, η, i =>
    Fin.cases (root ++ [step (η 0)])
      (fun i' => (child (η 0)).pathNodes (fun t => η t.succ) i') i

private lemma SubTree.full_path_consistent {X Y : Type} {R : X → Y → Prop}
    {b : List ℕ → Y}
    (hpath : ∀ (η : ℕ → ℕ) (h : ℕ), ∃ x : X,
      ∀ i < h, R x (b ((List.range (i + 1)).map η)))
    (D h : ℕ) (η : Fin h → Fin D) :
    ∃ x : X, ∀ i : Fin h, R x (b ((SubTree.full D h []).pathNodes η i)) := by
  let η' : ℕ → ℕ := fun n => if hn : n < h then (η ⟨n, hn⟩).1 else 0
  rcases hpath η' h with ⟨x, hx⟩
  have hnode : ∀ (m : ℕ) (root : List ℕ) (τ : Fin m → Fin D) (i : Fin m),
      (SubTree.full D m root).pathNodes τ i =
        root ++ (List.range (i.1 + 1)).map (fun n => if hn : n < m then (τ ⟨n, hn⟩).1 else 0) := by
    intro m
    induction m with
    | zero => intro _ _ i; exact i.elim0
    | succ m ih =>
      intro root τ i
      refine Fin.cases ?_ (fun i' => ?_) i
      · change root ++ [(τ 0).1] =
          root ++ (List.range 1).map (fun n => if hn : n < m + 1 then (τ ⟨n, hn⟩).1 else 0)
        simp [List.range_one]
      · change (SubTree.full D m (root ++ [(τ 0).1])).pathNodes (fun t => τ t.succ) i' = _
        rw [ih (root ++ [(τ 0).1]) (fun t => τ t.succ) i', List.append_assoc]
        congr 1
        change [(τ 0).1] ++ (List.range (i'.1 + 1)).map _ =
          (List.range (i'.1 + 1 + 1)).map _
        rw [@List.range_succ_eq_map (i'.1 + 1), List.map_cons, List.map_map,
          List.singleton_append]
        refine congrArg₂ List.cons (by rw [dif_pos (Nat.zero_lt_succ m)]; rfl) ?_
        refine List.map_congr_left fun a ha => ?_
        have ham : a < m := Nat.lt_of_lt_of_le (List.mem_range.mp ha) (Nat.succ_le_of_lt i'.2)
        have has : a + 1 < m + 1 := Nat.succ_lt_succ ham
        simp [Function.comp, ham, has, Fin.succ]
  refine ⟨x, fun i => ?_⟩
  have he := hnode h [] η i
  rw [List.nil_append] at he
  rw [he]; exact hx i.1 i.2

/-- Leaf-coloring pigeonhole for finite regular trees: any `C`-coloring of the leaves of a
`((C * D) + 1)`-ary tree of height `h` restricts to a monochromatic `D`-ary subtree (for `D ≥ 1`,
`C ≥ 1`). -/
private lemma subTree_mono {C D : ℕ} (hC : 1 ≤ C) (hD : 1 ≤ D) :
    ∀ {root : List ℕ} {h : ℕ} (T : SubTree (C * D) root h)
      (col : (Fin h → Fin (C * D)) → Fin C),
      ∃ (c : Fin C) (T' : SubTree D root h),
        ∀ η' : Fin h → Fin D, ∃ η : Fin h → Fin (C * D),
          col η = c ∧ ∀ i : Fin h, T'.pathNodes η' i = T.pathNodes η i
  | _, 0, .leaf root, col =>
    ⟨col Fin.elim0, .leaf root, fun _ => ⟨Fin.elim0, rfl, fun i => i.elim0⟩⟩
  | _, h + 1, .node root step sinj child, col => by
    have hsub : ∀ j : Fin (C * D),
        ∃ (c : Fin C) (Tj : SubTree D (root ++ [step j]) h),
          ∀ η' : Fin h → Fin D, ∃ η : Fin h → Fin (C * D),
            col (Fin.cons j η) = c ∧ ∀ i : Fin h, Tj.pathNodes η' i = (child j).pathNodes η i :=
      fun j => subTree_mono hC hD (child j) (fun η => col (Fin.cons j η))
    choose cj Tj hTj_path using hsub
    have hex_c : ∃ c : Fin C, D ≤ (Finset.univ.filter fun j : Fin (C * D) => cj j = c).card := by
      by_contra hall
      have hlt : ∀ c : Fin C,
          (Finset.univ.filter fun j : Fin (C * D) => cj j = c).card ≤ D - 1 := by
        intro c
        have hc : ¬ D ≤ (Finset.univ.filter fun j => cj j = c).card := fun h => hall ⟨c, h⟩
        omega
      have hsum : C * D = ∑ c : Fin C,
          (Finset.univ.filter fun j : Fin (C * D) => cj j = c).card := by
        rw [← Finset.card_biUnion]
        · have huniv : (Finset.univ.biUnion fun c : Fin C =>
              Finset.univ.filter fun j : Fin (C * D) => cj j = c) = Finset.univ := by
            ext j; simp
          rw [huniv, Finset.card_univ, Fintype.card_fin]
        · intro c₁ _ c₂ _ hne
          exact Finset.disjoint_left.mpr fun j h₁ h₂ =>
            hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
      have hle : C * D ≤ C * (D - 1) := by
        calc C * D = ∑ c : Fin C, (Finset.univ.filter fun j => cj j = c).card := hsum
          _ ≤ ∑ _c : Fin C, (D - 1) := Finset.sum_le_sum fun c _ => hlt c
          _ = C * (D - 1) := by simp
      have : C * (D - 1) < C * D :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    rcases hex_c with ⟨c, hcard⟩
    rcases Finset.exists_subset_card_eq hcard with ⟨S, hSsub, hScard⟩
    let eS : Fin D ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    let ι : Fin D → Fin (C * D) := fun j => (eS j).1
    have hι : Function.Injective ι := fun _ _ e => eS.injective (Subtype.ext e)
    have hι_c : ∀ j : Fin D, cj (ι j) = c := fun j =>
      (Finset.mem_filter.mp (hSsub (eS j).2)).2
    refine ⟨c, .node root (step ∘ ι) (sinj.comp hι) (fun j => Tj (ι j)), fun η' => ?_⟩
    rcases hTj_path (ι (η' 0)) (fun t => η' t.succ) with ⟨η_tail, hcol, hnodes⟩
    refine ⟨Fin.cons (ι (η' 0)) η_tail, hcol.trans (hι_c (η' 0)), fun i => ?_⟩
    refine Fin.cases rfl (fun i' => ?_) i
    exact hnodes i'

/-- One-dimensional constant-or-injective pigeonhole. -/
private lemma const_or_inj_step {α β : Type} [DecidableEq α] (B R : ℕ) (hB : 1 ≤ B) (hR : 1 ≤ R)
    (S : Finset α) (hS : (B - 1) * (R - 1) + 1 ≤ S.card) (fn : α → β) :
    ∃ S' ⊆ S, (S'.card = B ∧ ∀ a ∈ S', ∀ b ∈ S', fn a = fn b) ∨
      (S'.card = R ∧ Set.InjOn fn S') := by
  classical
  by_cases hex : ∃ a ∈ S, B ≤ (S.filter fun b => fn b = fn a).card
  · rcases hex with ⟨a, _, ha⟩
    rcases Finset.exists_subset_card_eq ha with ⟨S', hsub, hcard⟩
    refine ⟨S', hsub.trans (Finset.filter_subset _ S), Or.inl ⟨hcard, fun x hx y hy => ?_⟩⟩
    exact (Finset.mem_filter.mp (hsub hx)).2.trans (Finset.mem_filter.mp (hsub hy)).2.symm
  · have hfib : ∀ y ∈ S.image fn, (S.filter fun b => fn b = y).card ≤ B - 1 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
      have hlt : ¬ B ≤ (S.filter fun b => fn b = fn a).card := fun h => hex ⟨a, ha, h⟩
      omega
    have hRle : R ≤ (S.image fn).card := by
      by_contra hlt
      have hle : (S.image fn).card ≤ R - 1 := by omega
      have hcard : S.card ≤ (R - 1) * (B - 1) := by
        calc S.card = ∑ y ∈ S.image fn, (S.filter fun b => fn b = y).card :=
              Finset.card_eq_sum_card_image fn S
          _ ≤ ∑ _y ∈ S.image fn, (B - 1) := Finset.sum_le_sum hfib
          _ = (S.image fn).card * (B - 1) := by simp
          _ ≤ (R - 1) * (B - 1) := Nat.mul_le_mul_right (B - 1) hle
      rw [mul_comm (B - 1) (R - 1)] at hS
      omega
    rcases Finset.exists_subset_card_eq hRle with ⟨Y, hYsub, hYcard⟩
    have hchoose : ∀ y : Y, ∃ a ∈ S, fn a = y.1 := fun y =>
      Finset.mem_image.mp (hYsub y.2)
    choose pick hpick_mem hpick_eq using hchoose
    have hpick_inj : Function.Injective pick := fun y₁ y₂ e =>
      Subtype.ext ((hpick_eq y₁).symm.trans ((congrArg fn e).trans (hpick_eq y₂)))
    let S' : Finset α := Finset.univ.image pick
    refine ⟨S', fun a ha => ?_, Or.inr ⟨?_, fun a₁ ha₁ a₂ ha₂ he => ?_⟩⟩
    · rcases Finset.mem_image.mp ha with ⟨y, _, rfl⟩; exact hpick_mem y
    · rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe, hYcard]
    · rcases Finset.mem_image.mp ha₁ with ⟨y₁, _, rfl⟩
      rcases Finset.mem_image.mp ha₂ with ⟨y₂, _, rfl⟩
      congr 1; exact Subtype.ext ((hpick_eq y₁).symm.trans (he.trans (hpick_eq y₂)))

private def pigBound (B : ℕ) : ℕ → ℕ
  | 0 => B
  | r + 1 => (pigBound B r - 1) * (pigBound B r - 1) + 1

private lemma pigBound_ge_one {B : ℕ} (hB : 1 ≤ B) : ∀ r : ℕ, 1 ≤ pigBound B r
  | 0 => hB
  | _ + 1 => Nat.le_add_left 1 _

private lemma const_or_inj_many {α β : Type} [DecidableEq α] {B : ℕ} (hB : 1 ≤ B) :
    ∀ (r : ℕ) (fns : Fin r → α → β) (S : Finset α), pigBound B r ≤ S.card →
      ∃ S' ⊆ S, S'.card = B ∧
        ∀ ℓ : Fin r, (∀ a ∈ S', ∀ b ∈ S', fns ℓ a = fns ℓ b) ∨ Set.InjOn (fns ℓ) S'
  | 0, _, S, hS => by
    rcases Finset.exists_subset_card_eq hS with ⟨S', hsub, hcard⟩
    exact ⟨S', hsub, hcard, fun ℓ => ℓ.elim0⟩
  | r + 1, fns, S, hS => by
    have h1 : 1 ≤ pigBound B r := pigBound_ge_one hB r
    rcases const_or_inj_step (pigBound B r) (pigBound B r) h1 h1 S hS (fns (Fin.last r))
      with ⟨S₁, hS₁sub, ⟨hc, hconst⟩ | ⟨hc, hinj⟩⟩
    · rcases const_or_inj_many hB r (fun i => fns i.castSucc) S₁ (le_of_eq hc.symm)
        with ⟨S', hS'sub, hcard, hrest⟩
      refine ⟨S', hS'sub.trans hS₁sub, hcard, fun ℓ => Fin.lastCases ?_ hrest ℓ⟩
      exact Or.inl fun a ha b hb => hconst a (hS'sub ha) b (hS'sub hb)
    · rcases const_or_inj_many hB r (fun i => fns i.castSucc) S₁ (le_of_eq hc.symm)
        with ⟨S', hS'sub, hcard, hrest⟩
      refine ⟨S', hS'sub.trans hS₁sub, hcard, fun ℓ => Fin.lastCases ?_ hrest ℓ⟩
      exact Or.inr (hinj.mono hS'sub)

private def treeBranch (N k : ℕ) : ℕ → ℕ
  | 0 => k
  | c + 1 => max ((N + 1) * treeBranch N k c) (pigBound (k + N) N)

private lemma treeBranch_ge_one {N k : ℕ} (hk : 2 ≤ k) : ∀ c : ℕ, 1 ≤ treeBranch N k c
  | 0 => le_trans (by omega : 1 ≤ 2) hk
  | c + 1 => le_trans (Nat.mul_le_mul (Nat.le_add_left 1 N) (treeBranch_ge_one hk c))
      (le_max_left _ _)

private lemma no_eq_feature_tree {X Y U : Type} {R : X → Y → Prop}
    (N : ℕ) (f : Fin N → X → U) (g : Fin N → Y → U)
    (combine : (Fin N → Prop) → Prop)
    (combine_congr : ∀ P Q : Fin N → Prop, (∀ i, P i ↔ Q i) → (combine P ↔ combine Q))
    (hspec : ∀ x y, R x y ↔ combine fun i => f i x = g i y)
    {k : ℕ} (hk : 2 ≤ k) (b : List ℕ → Y)
    (hinc : ∀ (s : List ℕ) (S : Finset ℕ), S.card = k →
      ¬ ∃ x : X, ∀ j ∈ S, R x (b (s ++ [j]))) :
    ∀ (c : ℕ) (F : Finset (Fin N)), N - F.card ≤ c →
      ∀ (σ : Fin N → U) {root : List ℕ} (T : SubTree (treeBranch N k c) root (c + 1)),
        ¬ (∀ η : Fin (c + 1) → Fin (treeBranch N k c),
          ∃ x : X, (∀ ℓ ∈ F, f ℓ x = σ ℓ) ∧
            ∀ i : Fin (c + 1), R x (b (T.pathNodes η i))) := by
  classical
  intro c
  induction c with
  | zero =>
    intro F hF σ root T hall
    have hFuniv : F = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hle : F.card ≤ N := (Finset.card_le_univ F).trans (by simp)
      rw [Fintype.card_fin]; omega
    have hTeq := T.eq_node_unpack; rw [hTeq] at hall
    generalize T.unpack = u at hall
    rcases u with ⟨step, sinj, _child⟩; dsimp only at hall
    exact (by
      let j0 : Fin k := ⟨0, by omega⟩
      rcases hall (fun _ => j0) with ⟨x₀, hx₀F, _⟩
      let S : Finset ℕ := Finset.univ.image step
      have hScard : S.card = k := by
        rw [Finset.card_image_of_injective _ sinj, Finset.card_univ, Fintype.card_fin]; rfl
      refine hinc root S hScard ⟨x₀, fun idx hidx => ?_⟩
      rcases Finset.mem_image.mp hidx with ⟨j, _, rfl⟩
      rcases hall (fun _ => j) with ⟨xj, hxjF, hxjR⟩
      have hRj : R xj (b (root ++ [step j])) := hxjR 0
      rw [hspec] at hRj ⊢
      refine (combine_congr _ _ fun ℓ => ?_).mp hRj
      rw [hxjF ℓ (hFuniv ▸ Finset.mem_univ ℓ), hx₀F ℓ (hFuniv ▸ Finset.mem_univ ℓ)])
  | succ c ih =>
    intro F hF σ root T hall
    have hTeq := T.eq_node_unpack; rw [hTeq] at hall
    generalize T.unpack = u at hall
    rcases u with ⟨step, sinj, child⟩; dsimp only at hall
    exact (by
      let D₁ := treeBranch N k (c + 1)
      let D₀ := treeBranch N k c
      let M := (N + 1) * D₀
      have hMD : M ≤ D₁ := le_max_left _ _
      have hgood : ∀ j : Fin D₁,
          ∃ x : X, (∀ ℓ ∈ F, f ℓ x = σ ℓ) ∧
            (∀ ℓ ∉ F, f ℓ x ≠ g ℓ (b (root ++ [step j]))) ∧
            R x (b (root ++ [step j])) := by
        intro j
        let ιM : Fin M → Fin D₁ := fun t => ⟨t.1, lt_of_lt_of_le t.2 hMD⟩
        have hιM : Function.Injective ιM := fun _ _ e => Fin.ext (by simpa [ιM] using e)
        let sub := SubTree.rebranch ιM hιM (child j)
        have hleaf : ∀ τ : Fin (c + 1) → Fin M,
            ∃ x : X, (∀ ℓ ∈ F, f ℓ x = σ ℓ) ∧
              R x (b (root ++ [step j])) ∧
              ∀ i : Fin (c + 1), R x (b (sub.pathNodes τ i)) := by
          intro τ
          let η : Fin (c + 2) → Fin D₁ := Fin.cons j (ιM ∘ τ)
          rcases hall η with ⟨x, hxF, hxR⟩
          have hnodes : ∀ {rt : List ℕ} {h : ℕ} (Tr : SubTree D₁ rt h)
              (τ' : Fin h → Fin M) (i : Fin h),
              (SubTree.rebranch ιM hιM Tr).pathNodes τ' i = Tr.pathNodes (ιM ∘ τ') i := by
            intro rt h Tr
            induction Tr with
            | leaf _ => intro _ i; exact i.elim0
            | node _ _ _ _ iht =>
              intro τ' i
              refine Fin.cases rfl (fun i' => ?_) i
              exact iht (ιM (τ' 0)) (fun s => τ' s.succ) i'
          refine ⟨x, hxF, hxR 0, fun i => ?_⟩
          rw [hnodes (child j) τ i]; exact hxR i.succ
        choose xLeaf hxLeafF hxLeaf0 hxLeafR using hleaf
        let yj := b (root ++ [step j])
        let col : (Fin (c + 1) → Fin M) → Fin (N + 1) := fun τ =>
          if hex : ∃ ℓ : Fin N, ℓ ∉ F ∧ f ℓ (xLeaf τ) = g ℓ yj then
            (hex.choose).castSucc
          else Fin.last N
        rcases subTree_mono (by omega : 1 ≤ N + 1) (treeBranch_ge_one hk c) sub col
          with ⟨col₀, T', hT'⟩
        revert hT'
        refine Fin.lastCases (fun hT' => ?_) (fun ℓ₀ hT' => ?_) col₀
        · let τ₀ : Fin (c + 1) → Fin D₀ := fun _ => ⟨0, treeBranch_ge_one hk c⟩
          rcases hT' τ₀ with ⟨τ, hcol, _⟩
          have hno : ¬ ∃ ℓ : Fin N, ℓ ∉ F ∧ f ℓ (xLeaf τ) = g ℓ yj := by
            intro hex
            have hc : col τ = (hex.choose).castSucc := dif_pos hex
            exact Fin.castSucc_ne_last _ (hc.symm.trans hcol)
          exact ⟨xLeaf τ, hxLeafF τ, fun ℓ hℓ he => hno ⟨ℓ, hℓ, he⟩, hxLeaf0 τ⟩
        · exfalso
          let τ₀ : Fin (c + 1) → Fin D₀ := fun _ => ⟨0, treeBranch_ge_one hk c⟩
          have hℓ₀_not : ℓ₀ ∉ F := by
            rcases hT' τ₀ with ⟨τ, hcol, _⟩
            by_cases hex : ∃ ℓ : Fin N, ℓ ∉ F ∧ f ℓ (xLeaf τ) = g ℓ yj
            · have he : hex.choose = ℓ₀ :=
                Fin.castSucc_injective N (by simpa [col, hex] using hcol)
              exact he ▸ hex.choose_spec.1
            · exfalso
              exact Fin.castSucc_ne_last ℓ₀ (by simpa [col, hex] using hcol.symm)
          let F' : Finset (Fin N) := insert ℓ₀ F
          have hF' : N - F'.card ≤ c := by
            rw [Finset.card_insert_of_notMem hℓ₀_not]
            have : F.card < N := by
              by_contra hge
              have hle : F.card ≤ N := (Finset.card_le_univ F).trans (by simp)
              have heq : F = Finset.univ :=
                Finset.eq_univ_of_card F (by rw [Fintype.card_fin]; omega)
              exact hℓ₀_not (heq ▸ Finset.mem_univ ℓ₀)
            omega
          let σ' : Fin N → U := Function.update σ ℓ₀ (g ℓ₀ yj)
          refine ih F' hF' σ' T' fun τ' => ?_
          rcases hT' τ' with ⟨τ, hcol, hnodes⟩
          have hex : ∃ ℓ : Fin N, ℓ ∉ F ∧ f ℓ (xLeaf τ) = g ℓ yj := by
            by_contra hno
            exact Fin.castSucc_ne_last ℓ₀ (by simpa [col, hno] using hcol.symm)
          have he : hex.choose = ℓ₀ :=
            Fin.castSucc_injective N (by simpa [col, hex] using hcol)
          have hfℓ₀ : f ℓ₀ (xLeaf τ) = g ℓ₀ yj := he ▸ hex.choose_spec.2
          refine ⟨xLeaf τ, fun ℓ hℓ => ?_, fun i => by rw [hnodes i]; exact hxLeafR τ i⟩
          rcases Finset.mem_insert.mp hℓ with rfl | hℓF
          · simp [σ', hfℓ₀]
          · have hne : ℓ ≠ ℓ₀ := fun e => hℓ₀_not (e ▸ hℓF)
            simp [σ', hne, hxLeafF τ ℓ hℓF]
      choose xG hxGF hxGne hxGR using hgood
      have hP : pigBound (k + N) N ≤ (Finset.univ : Finset (Fin D₁)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; exact le_max_right M (pigBound (k + N) N)
      rcases const_or_inj_many (by omega : 1 ≤ k + N) N
          (fun ℓ (j : Fin D₁) => g ℓ (b (root ++ [step j]))) Finset.univ hP
        with ⟨S₀, _, hS₀card, hS₀ci⟩
      have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
      rcases hS₀ne with ⟨j₀, hj₀⟩
      let xStar := xG j₀
      let bad : Finset (Fin D₁) :=
        Finset.univ.biUnion fun ℓ : Fin N =>
          if ℓ ∈ F then ∅
          else S₀.filter fun j => f ℓ xStar = g ℓ (b (root ++ [step j]))
      have hbad_le : bad.card ≤ N := by
        refine Finset.card_biUnion_le.trans ?_
        calc ∑ ℓ : Fin N,
              (if ℓ ∈ F then (∅ : Finset (Fin D₁))
               else S₀.filter fun j => f ℓ xStar = g ℓ (b (root ++ [step j]))).card
            ≤ ∑ _ℓ : Fin N, 1 := by
              refine Finset.sum_le_sum fun ℓ _ => ?_
              by_cases hℓF : ℓ ∈ F
              · simp [hℓF]
              · rw [if_neg hℓF, Finset.card_le_one]
                intro j₁ hj₁ j₂ hj₂
                rcases Finset.mem_filter.mp hj₁ with ⟨hm₁, he₁⟩
                rcases Finset.mem_filter.mp hj₂ with ⟨hm₂, he₂⟩
                rcases hS₀ci ℓ with hconst | hinj
                · exfalso
                  exact hxGne j₀ ℓ hℓF (he₁.trans (hconst j₁ hm₁ j₀ hj₀))
                · exact hinj hm₁ hm₂ (he₁.symm.trans he₂)
          _ = N := by simp
      have hgood_card : k ≤ (S₀ \ bad).card := by
        have h1 : S₀.card - bad.card ≤ (S₀ \ bad).card := Finset.le_card_sdiff bad S₀
        omega
      rcases Finset.exists_subset_card_eq hgood_card with ⟨S₁, hS₁sub, hS₁card⟩
      refine hinc root (S₁.image step)
        (by rwa [Finset.card_image_of_injective _ sinj]) ⟨xStar, fun idx hidx => ?_⟩
      rcases Finset.mem_image.mp hidx with ⟨j, hjS₁, rfl⟩
      rcases Finset.mem_sdiff.mp (hS₁sub hjS₁) with ⟨_, hjnbad⟩
      have hRj := (hspec (xG j) (b (root ++ [step j]))).mp (hxGR j)
      refine (hspec xStar (b (root ++ [step j]))).mpr
        ((combine_congr _ _ fun ℓ => ?_).mp hRj)
      by_cases hℓF : ℓ ∈ F
      · rw [hxGF j ℓ hℓF, hxGF j₀ ℓ hℓF]
      · have hne1 : f ℓ (xG j) ≠ g ℓ (b (root ++ [step j])) := hxGne j ℓ hℓF
        have hne2 : f ℓ xStar ≠ g ℓ (b (root ++ [step j])) := fun he =>
          hjnbad (Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ ℓ, by
            rw [if_neg hℓF]
            exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hS₁sub hjS₁)).1, he⟩⟩)
        exact ⟨fun h => absurd h hne1, fun h => absurd h hne2⟩
)
private lemma isSimpleTheory_T0 : IsSimpleTheory T0 := by
  rintro m r φ ⟨k, hk, M, strM, ⟨m₀⟩, hM, b, hpath, hinc⟩
  let _ : LGrp.Structure M := strM
  let _ : AddCommGroup M := addCommGroupOfModels M hM
  have hc : CompatStruct M := compatStruct_of_models M hM
  have ht : TAx M := tAx_of_models M hc hM
  let R : (Fin m → M) → (Fin r → M) → Prop := fun x y =>
    (qe φ).eval (Fin.addCases x y)
  have hiff : ∀ x y, φ.Realize Empty.elim (Fin.addCases x y) ↔ R x y :=
    fun x y => qe_spec φ M hc ht (Fin.addCases x y)
  let dec := bformDecomp ht (qe φ)
  let D := treeBranch dec.N k dec.N
  refine no_eq_feature_tree dec.N dec.f dec.g dec.combine dec.combine_congr dec.spec hk b
    (fun s S hS ⟨x, hx⟩ => hinc s S hS ⟨x, fun j hj => (hiff x _).mpr (hx j hj)⟩)
    dec.N ∅ (by simp) (fun _ => m₀) (SubTree.full D (dec.N + 1) []) fun η => ?_
  rcases SubTree.full_path_consistent
    (fun η' h => let ⟨x, hx⟩ := hpath η' h; ⟨x, fun i hi => (hiff x _).mp (hx i hi)⟩)
    D (dec.N + 1) η with ⟨x, hx⟩
  exact ⟨x, fun _ h => False.elim (Finset.notMem_empty _ h), hx⟩

/-! ### Section 5: Non-forking independence and generic elements in `G0` -/

private def BForm.primes {n : ℕ} : BForm n → Finset Primes
  | .eqZ _ => ∅
  | .dvdP p _ => {p}
  | .bot => ∅
  | .imp φ ψ => φ.primes ∪ ψ.primes

private def BForm.eqCoeffs {n : ℕ} : BForm n → List (Fin n → ℤ)
  | .eqZ c => [c]
  | .dvdP _ _ => []
  | .bot => []
  | .imp φ ψ => φ.eqCoeffs ++ ψ.eqCoeffs

private lemma bform_eval_congr_1 {M₁ M₂ : Type} [AddCommGroup M₁] [AddCommGroup M₂]
    (hM₁ : TAx M₁) (hM₂ : TAx M₂) {r : ℕ} (φ : BForm (1 + r))
    (x₁ : M₁) (d₁ : Fin r → M₁) (x₂ : M₂) (d₂ : Fin r → M₂)
    (heq0 : ∀ c ∈ φ.eqCoeffs, c (Fin.castAdd r 0) = 0 →
      (∑ s : Fin r, c (Fin.natAdd 1 s) • d₁ s = 0 ↔
        ∑ s : Fin r, c (Fin.natAdd 1 s) • d₂ s = 0))
    (heq1 : ∀ c ∈ φ.eqCoeffs, c (Fin.castAdd r 0) ≠ 0 →
      linEval c (Fin.addCases ![x₁] d₁) ≠ 0 ∧ linEval c (Fin.addCases ![x₂] d₂) ≠ 0)
    (hdvd : ∀ p ∈ φ.primes, ∀ (m : ℤ) (cs : Fin r → ℤ),
      (m : ZMod p.1) * coordP hM₁ p.1 p.2 x₁ +
          ∑ s : Fin r, (cs s : ZMod p.1) * coordP hM₁ p.1 p.2 (d₁ s) = 0 ↔
        (m : ZMod p.1) * coordP hM₂ p.1 p.2 x₂ +
          ∑ s : Fin r, (cs s : ZMod p.1) * coordP hM₂ p.1 p.2 (d₂ s) = 0) :
    φ.eval (Fin.addCases ![x₁] d₁) ↔ φ.eval (Fin.addCases ![x₂] d₂) := by
  induction φ with
  | eqZ c =>
    have hmem : c ∈ (BForm.eqZ c).eqCoeffs := List.mem_singleton_self c
    by_cases hc0 : c (Fin.castAdd r 0) = 0
    · change linEval c (Fin.addCases ![x₁] d₁) = 0 ↔ linEval c (Fin.addCases ![x₂] d₂) = 0
      rw [linEval_addCases, linEval_addCases]
      simpa [hc0] using heq0 c hmem hc0
    · rcases heq1 c hmem hc0 with ⟨h1, h2⟩
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  | dvdP p c =>
    rw [eval_dvdP_iff_coordP hM₁, eval_dvdP_iff_coordP hM₂, linEval_addCases, linEval_addCases]
    simp only [map_add, map_sum, coordP_zsmul, Fin.sum_univ_one, Matrix.cons_val_zero]
    exact hdvd p (Finset.mem_singleton_self p) (c (Fin.castAdd r 0))
      (fun s => c (Fin.natAdd 1 s))
  | bot => exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    exact imp_congr
      (ihφ (fun c hc => heq0 c (List.mem_append_left _ hc))
        (fun c hc => heq1 c (List.mem_append_left _ hc))
        (fun p hp => hdvd p (Finset.mem_union_left _ hp)))
      (ihψ (fun c hc => heq0 c (List.mem_append_right _ hc))
        (fun c hc => heq1 c (List.mem_append_right _ hc))
        (fun p hp => hdvd p (Finset.mem_union_right _ hp)))

/-- One-dimensional `ZMod p`-rescaling: if `α, β : Fin r → ZMod p` satisfy the same homogeneous
linear equations over `ℤ`, then for every `ξ : ZMod p` there exists `ζ : ZMod p` such that `m ζ +
∑ cs_s β_s = 0 ↔ m ξ + ∑ cs_s α_s = 0` for all `m, cs`. -/
private lemma zmod_rescale_1d (p : Primes) {r : ℕ} (α β : Fin r → ZMod p.1)
    (hker : ∀ cs : Fin r → ℤ,
      ∑ s : Fin r, (cs s : ZMod p.1) * β s = 0 ↔ ∑ s : Fin r, (cs s : ZMod p.1) * α s = 0)
    (ξ : ZMod p.1) :
    ∃ ζ : ZMod p.1, ∀ (m : ℤ) (cs : Fin r → ℤ),
      (m : ZMod p.1) * ζ + ∑ s : Fin r, (cs s : ZMod p.1) * β s = 0 ↔
        (m : ZMod p.1) * ξ + ∑ s : Fin r, (cs s : ZMod p.1) * α s = 0 := by
  by_cases hex : ∃ s₀ : Fin r, α s₀ ≠ 0
  · rcases hex with ⟨s₀, hs₀⟩
    have hbs₀ : β s₀ ≠ 0 := by
      intro hb0
      apply hs₀
      have := (hker (fun s => if s = s₀ then 1 else 0)).mp (by simp [hb0])
      simpa using this
    let u : ZMod p.1 := β s₀ * (α s₀)⁻¹
    have hu : u ≠ 0 := mul_ne_zero hbs₀ (inv_ne_zero hs₀)
    have hprop : ∀ s : Fin r, β s = u * α s := by
      intro s
      by_cases hss : s = s₀
      · subst hss; simp only [u, mul_assoc, inv_mul_cancel₀ hs₀, mul_one]
      · let cs : Fin r → ℤ := fun i =>
          if i = s then ((α s₀).val : ℤ)
          else if i = s₀ then -((α s).val : ℤ)
          else 0
        have hpair : ∀ γ : Fin r → ZMod p.1,
            ∑ i : Fin r, (cs i : ZMod p.1) * γ i = α s₀ * γ s + (-(α s * γ s₀)) := fun γ => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hss, Finset.mem_univ s₀⟩),
            Finset.sum_eq_zero fun i hi => by
              have his : i ≠ s := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
              have his₀ : i ≠ s₀ := (Finset.mem_erase.mp hi).1
              simp [cs, his, his₀] ]
          simp [cs, Ne.symm hss]
        have ha0 : ∑ i : Fin r, (cs i : ZMod p.1) * α i = 0 := by
          rw [hpair α, mul_comm (α s₀) (α s), add_neg_cancel]
        have hb0 := (hker cs).mpr ha0
        rw [hpair β] at hb0
        have h1 : α s₀ * β s = α s * β s₀ := eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
        calc β s = (α s₀)⁻¹ * (α s₀ * β s) := by rw [← mul_assoc, inv_mul_cancel₀ hs₀, one_mul]
          _ = (α s₀)⁻¹ * (α s * β s₀) := by rw [h1]
          _ = u * α s := by simp only [u]; ring
    refine ⟨u * ξ, fun m cs => ?_⟩
    have hfac : (m : ZMod p.1) * (u * ξ) + ∑ s : Fin r, (cs s : ZMod p.1) * β s =
        u * ((m : ZMod p.1) * ξ + ∑ s : Fin r, (cs s : ZMod p.1) * α s) := by
      simp only [hprop, mul_add, Finset.mul_sum]
      congr 1; · ring
      · refine Finset.sum_congr rfl fun s _ => by ring
    rw [hfac, mul_eq_zero]
    exact ⟨fun h => h.resolve_left hu, Or.inr⟩
  · have ha : ∀ s : Fin r, α s = 0 := fun s => Classical.not_not.mp fun h => hex ⟨s, h⟩
    have hb : ∀ s : Fin r, β s = 0 := fun s => by
      have := (hker (fun i => if i = s then 1 else 0)).mpr (by simp [ha])
      simpa using this
    exact ⟨ξ, fun m cs => by simp [ha, hb]⟩

private lemma models_of_elem {M N : Type} [LGrp.Structure M] [LGrp.Structure N]
    (hM : M ⊨ T0) (e : M ↪ₑ[LGrp] N) : N ⊨ T0 := by
  exact ⟨fun σ hσ => (e.map_sentence σ).mp (hM.realize_of_mem σ hσ)⟩

private def elem_toAddMonoidHom {M N : Type} [LGrp.Structure M] [LGrp.Structure N]
    [AddCommGroup M] [AddCommGroup N] (hcM : CompatStruct M) (hcN : CompatStruct N)
    (e : M ↪ₑ[LGrp] N) : M →+ N where
  toFun := e
  map_zero' := by
    have h := e.map_fun (n := 0) () Fin.elim0
    rw [hcM.1, Subsingleton.elim (e ∘ Fin.elim0) Fin.elim0, hcN.1] at h
    exact h
  map_add' x y := by
    have h : e (Structure.funMap (L := LGrp) (n := 2) () ![x, y]) =
        Structure.funMap (L := LGrp) (n := 2) () (e ∘ ![x, y]) := e.map_fun (n := 2) () ![x, y]
    rw [hcM.2.2 x y, vec2_eq (e ∘ ![x, y])] at h
    exact h.trans (hcN.2.2 (e x) (e y))

private lemma sameType_empty_eqZ {N : Type} [LGrp.Structure N] [AddCommGroup N]
    (hc : CompatStruct N) {r : ℕ} {u v : Fin r → N} (hst : SameTypeOver LGrp N ∅ u v)
    (cs : Fin r → ℤ) :
    ∑ s : Fin r, cs s • u s = 0 ↔ ∑ s : Fin r, cs s • v s = 0 := by
  let ψ : LGrp.BoundedFormula Empty (r + 0) :=
    Term.bdEqual (tLinComb (fun i : Fin (r + 0) => cs (Fin.cast rfl i))) tZero
  have h := hst 0 Fin.elim0 (fun i => i.elim0) ψ
  have heval : ∀ w : Fin r → N,
      ψ.Realize Empty.elim (Fin.addCases w Fin.elim0) ↔ ∑ s : Fin r, cs s • w s = 0 := fun w => by
    simp only [ψ, realize_bdEqual, realize_tLinComb hc, realize_tZero hc]
    have hsum : ∑ i : Fin (r + 0), cs (Fin.cast rfl i) •
        (Fin.addCases w Fin.elim0 : Fin (r + 0) → N) i = ∑ s : Fin r, cs s • w s := by
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rfl
    rw [hsum]
  rwa [heval u, heval v] at h

private lemma sameType_empty_dvdP {N : Type} [LGrp.Structure N] [AddCommGroup N]
    (hc : CompatStruct N) (hN : TAx N) {r : ℕ} {u v : Fin r → N}
    (hst : SameTypeOver LGrp N ∅ u v) (p : Primes) (cs : Fin r → ℤ) :
    ∑ s : Fin r, (cs s : ZMod p.1) * coordP hN p.1 p.2 (u s) = 0 ↔
      ∑ s : Fin r, (cs s : ZMod p.1) * coordP hN p.1 p.2 (v s) = 0 := by
  let termC : LGrp.Term (Empty ⊕ Fin (r + 0 + 1)) :=
    Term.relabel (Sum.map id Fin.castSucc)
      (tLinComb (fun i : Fin (r + 0) => cs (Fin.cast rfl i)))
  let ψ : LGrp.BoundedFormula Empty (r + 0) :=
    ∃' Term.bdEqual (tNsmul p.1 (bv (Fin.last (r + 0)))) termC
  have h := hst 0 Fin.elim0 (fun i => i.elim0) ψ
  have heval : ∀ w : Fin r → N,
      ψ.Realize Empty.elim (Fin.addCases w Fin.elim0) ↔
        ∑ s : Fin r, (cs s : ZMod p.1) * coordP hN p.1 p.2 (w s) = 0 := fun w => by
    simp only [ψ, termC, realize_ex, realize_bdEqual, realize_tNsmul hc, bv, Term.realize_var,
      Sum.elim_inr, Fin.snoc_last, Term.realize_relabel]
    have hcomp : ∀ z : N,
        Sum.elim Empty.elim (Fin.snoc (Fin.addCases w Fin.elim0 : Fin (r + 0) → N) z) ∘
          Sum.map id (Fin.castSucc : Fin (r + 0) → Fin (r + 0 + 1)) =
        Sum.elim Empty.elim (Fin.addCases w Fin.elim0 : Fin (r + 0) → N) := fun z => by
      ext x; rcases x with e | i; · exact e.elim
      · simp
    simp only [hcomp, realize_tLinComb hc]
    have hsum : ∑ i : Fin (r + 0), cs (Fin.cast rfl i) •
        (Fin.addCases w Fin.elim0 : Fin (r + 0) → N) i = ∑ s : Fin r, cs s • w s := by
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rfl
    rw [hsum, ← coordP_eq_zero_iff hN p.1 p.2, map_sum]
    simp only [coordP_zsmul]
  rwa [heval u, heval v] at h

/-- Sufficient condition for non-forking independence over `∅` in any model `M ⊨ T0`: if no
relation `m₁ • u + m₂ • v = 0` holds with `m₁ ≠ 0`, then `u ⌣_∅ v`. -/
private lemma indep_of_lin_indep {M : Type} [LGrp.Structure M] [AddCommGroup M]
    (hcM : CompatStruct M) (hM : M ⊨ T0) {u v : M}
    (hlin : ∀ m₁ m₂ : ℤ, m₁ ≠ 0 → m₁ • u + m₂ • v ≠ 0) :
    IsIndependentOver LGrp M ∅ u v := by
  intro r c hc φ hφ ⟨N, strN, e, t, rs, ψ, d, himp, hdiv⟩
  let _ : LGrp.Structure N := strN
  have hNmod : N ⊨ T0 := models_of_elem hM e
  let _ : AddCommGroup N := addCommGroupOfModels N hNmod
  have hcN : CompatStruct N := compatStruct_of_models N hNmod
  have htN : TAx N := tAx_of_models N hcN hNmod
  let eHom : M →+ N := elem_toAddMonoidHom hcM hcN e
  have hcv : ∀ s : Fin r, c s = v := fun s => by simpa using hc s
  -- Step 1: Pick `xStar = e u + P • w ∈ N` realizing `φ(·; e ∘ c)` and avoiding all nonzero
  -- `eqZ` atoms of `qe φ` and `qe (ψ j)`.
  let F : Finset Primes := (qe φ).primes ∪ Finset.univ.biUnion fun j : Fin t => (qe (ψ j)).primes
  let P : ℕ := ∏ p ∈ F, p.1
  have hP : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr <|
    Finset.prod_ne_zero_iff.mpr fun p _ => p.2.ne_zero
  let badPhi : List (ℤ × N) := (qe φ).eqCoeffs.filterMap fun cf =>
    let m := cf (Fin.castAdd r 0)
    if m = 0 then none
    else some (m, -(m • e u + ∑ s : Fin r, cf (Fin.natAdd 1 s) • e (c s)))
  let badPsi : List (ℤ × N) := (List.finRange t).flatMap fun j =>
    (qe (ψ j)).eqCoeffs.filterMap fun cf =>
      let m := cf (Fin.castAdd (rs j) 0)
      if m = 0 then none
      else some (m, -(m • e u + ∑ s : Fin (rs j), cf (Fin.natAdd 1 s) • d j s))
  have hbad : ∀ q ∈ badPhi ++ badPsi, q.1 ≠ 0 := by
    intro q hq
    rcases List.mem_append.mp hq with h1 | h2
    · rcases List.mem_filterMap.mp h1 with ⟨cf, _, hopt⟩
      by_cases hm : cf (Fin.castAdd r 0) = 0 <;> simp [hm] at hopt
      rw [← hopt]; exact hm
    · rcases List.mem_flatMap.mp h2 with ⟨j, _, hj⟩
      rcases List.mem_filterMap.mp hj with ⟨cf, _, hopt⟩
      by_cases hm : cf (Fin.castAdd (rs j) 0) = 0 <;> simp [hm] at hopt
      rw [← hopt]; exact hm
  rcases linear_avoidance htN P hP (badPhi ++ badPsi) hbad with ⟨w, hw⟩
  let xStar : N := e u + P • w
  have hxStar_coord : ∀ p ∈ F, coordP htN p.1 p.2 xStar = coordP htN p.1 p.2 (e u) :=
    fun p hp => by
      have hdvd : p.1 ∣ P := Finset.dvd_prod_of_mem (fun q : Primes => q.1) hp
      rw [map_add, coordP_nsmul, (ZMod.natCast_eq_zero_iff P p.1).mpr hdvd, zero_mul, add_zero]
  have hφ_eu : φ.Realize Empty.elim (Fin.addCases ![e u] (e ∘ c)) := by
    have hcomp : (Fin.addCases ![e u] (e ∘ c) : Fin (1 + r) → N) =
        e ∘ Fin.addCases ![u] c := by
      ext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Subsingleton.elim j 0]; simp
      · simp
    have hmb := (e.map_boundedFormula φ Empty.elim (Fin.addCases ![u] c)).mpr hφ
    simpa only [hcomp, Subsingleton.elim (e ∘ Empty.elim) Empty.elim] using hmb
  have hφ_xStar : φ.Realize Empty.elim (Fin.addCases ![xStar] (e ∘ c)) := by
    rw [qe_spec φ N hcN htN] at hφ_eu ⊢
    refine (bform_eval_congr_1 htN htN (qe φ) (e u) (e ∘ c) xStar (e ∘ c)
      (fun _ _ _ => Iff.rfl) (fun cf hcf hm => ⟨?_, ?_⟩) (fun p hp m cs => ?_)).mp hφ_eu
    · rw [linEval_addCases]
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Function.comp, hcv]
      intro heq
      have hsum_v : (∑ s : Fin r, cf (Fin.natAdd 1 s)) • e v =
          ∑ s : Fin r, cf (Fin.natAdd 1 s) • e v := by
        let fz : ℤ →+ N :=
          { toFun := fun z => z • e v
            map_zero' := zero_smul ℤ (e v)
            map_add' := fun a b => add_smul a b (e v) }
        exact map_sum fz (fun s : Fin r => cf (Fin.natAdd 1 s)) Finset.univ
      have himg : e (cf (Fin.castAdd r 0) • u + (∑ s : Fin r, cf (Fin.natAdd 1 s)) • v) = e 0 := by
        change eHom _ = eHom 0
        rw [map_zero, map_add, map_zsmul, map_zsmul]
        change cf (Fin.castAdd r 0) • e u + (∑ s : Fin r, cf (Fin.natAdd 1 s)) • e v = 0
        rwa [hsum_v]
      exact hlin _ _ hm (e.injective himg)
    · rw [linEval_addCases]
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Function.comp, xStar]
      intro heq
      have hmem : (cf (Fin.castAdd r 0),
          -(cf (Fin.castAdd r 0) • e u + ∑ s : Fin r, cf (Fin.natAdd 1 s) • e (c s))) ∈
          badPhi ++ badPsi :=
        List.mem_append_left _ (List.mem_filterMap.mpr ⟨cf, hcf, by simp [hm]⟩)
      apply hw _ hmem
      dsimp only
      rw [smul_add, add_right_comm] at heq
      exact eq_neg_of_add_eq_zero_right heq
    · rw [hxStar_coord p (Finset.mem_union_left _ hp)]
  -- Step 2: Obtain some `j : Fin t` with `N ⊨ (ψ j)(xStar; d j)`.
  rcases himp N strN (ElementaryEmbedding.refl LGrp N) ![xStar] hφ_xStar with ⟨j, hψj⟩
  -- Step 3: Show `ψ j (·; d j)` does not divide over `∅`, contradicting `hdiv j`.
  rcases hdiv j with ⟨k, hk, N', strN', e', seq, hseq_tp, hseq_inc⟩
  let _ : LGrp.Structure N' := strN'
  have hN'mod : N' ⊨ T0 := models_of_elem hNmod e'
  let _ : AddCommGroup N' := addCommGroupOfModels N' hN'mod
  have hcN' : CompatStruct N' := compatStruct_of_models N' hN'mod
  have htN' : TAx N' := tAx_of_models N' hcN' hN'mod
  let e'Hom : N →+ N' := elem_toAddMonoidHom hcN hcN' e'
  have hψj' : (ψ j).Realize Empty.elim (Fin.addCases ![e' xStar] (e' ∘ d j)) := by
    have hcomp : (Fin.addCases ![e' xStar] (e' ∘ d j) : Fin (1 + rs j) → N') =
        e' ∘ Fin.addCases ![xStar] (d j) := by
      ext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i
      · rw [Subsingleton.elim a 0]; simp
      · simp
    have hmb := (e'.map_boundedFormula (ψ j) Empty.elim (Fin.addCases ![xStar] (d j))).mpr hψj
    simpa only [hcomp, Subsingleton.elim (e' ∘ Empty.elim) Empty.elim] using hmb
  let Fj : Finset Primes := (qe (ψ j)).primes
  have : ∀ p : Fj, NeZero p.1.1 := fun p => ⟨p.1.2.ne_zero⟩
  let sig : ℕ → (p : Fj) → Fin (rs j) → ZMod p.1.1 :=
    fun i p s => coordP htN' p.1.1 p.1.2 (seq i s)
  rcases Finite.exists_infinite_fiber sig with ⟨sig₀, hinf⟩
  have hinf' : (Set.preimage sig {sig₀}).Infinite := Set.infinite_coe_iff.mp hinf
  rcases hinf'.exists_subset_card_eq k with ⟨S, hSsub, hScard⟩
  rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨i₀, hi₀⟩
  have hsig_eq : ∀ i ∈ S, ∀ p : Fj, ∀ s : Fin (rs j),
      coordP htN' p.1.1 p.1.2 (seq i s) = coordP htN' p.1.1 p.1.2 (seq i₀ s) := by
    intro i hi p s
    have h1 : sig i = sig₀ := hSsub hi
    have h2 : sig i₀ = sig₀ := hSsub hi₀
    exact congrFun (congrFun (h1.trans h2.symm) p) s
  have hζ_ex : ∀ p : Primes, ∃ ζ : ZMod p.1, p ∈ Fj →
      ∀ (m : ℤ) (cs : Fin (rs j) → ℤ),
        (m : ZMod p.1) * ζ + ∑ s : Fin (rs j), (cs s : ZMod p.1) *
            coordP htN' p.1 p.2 (seq i₀ s) = 0 ↔
          (m : ZMod p.1) * coordP htN' p.1 p.2 (e' xStar) +
            ∑ s : Fin (rs j), (cs s : ZMod p.1) * coordP htN' p.1 p.2 (e' (d j s)) = 0 := by
    intro p
    by_cases hp : p ∈ Fj
    · have hst : SameTypeOver LGrp N' ∅ (seq i₀) (e' ∘ d j) := by
        simpa using hseq_tp i₀
      rcases zmod_rescale_1d p (fun s => coordP htN' p.1 p.2 (e' (d j s)))
        (fun s => coordP htN' p.1 p.2 (seq i₀ s))
        (sameType_empty_dvdP hcN' htN' hst p) (coordP htN' p.1 p.2 (e' xStar)) with ⟨ζ, hζ⟩
      exact ⟨ζ, fun _ => hζ⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose ζ hζ using hζ_ex
  rcases crt_coordP htN' Fj (fun p => (ζ p).val) with ⟨z₀, hz₀⟩
  let Pj : ℕ := ∏ p ∈ Fj, p.1
  have hPj : 1 ≤ Pj := Nat.one_le_iff_ne_zero.mpr <|
    Finset.prod_ne_zero_iff.mpr fun p _ => p.2.ne_zero
  let badN' : List (ℤ × N') := S.toList.flatMap fun i =>
    (qe (ψ j)).eqCoeffs.filterMap fun cf =>
      let m := cf (Fin.castAdd (rs j) 0)
      if m = 0 then none
      else some (m, -(m • z₀ + ∑ s : Fin (rs j), cf (Fin.natAdd 1 s) • seq i s))
  have hbadN' : ∀ q ∈ badN', q.1 ≠ 0 := by
    intro q hq
    rcases List.mem_flatMap.mp hq with ⟨i, _, hi⟩
    rcases List.mem_filterMap.mp hi with ⟨cf, _, hopt⟩
    by_cases hm : cf (Fin.castAdd (rs j) 0) = 0 <;> simp [hm] at hopt
    rw [← hopt]; exact hm
  rcases linear_avoidance htN' Pj hPj badN' hbadN' with ⟨w', hw'⟩
  let xWit : N' := z₀ + Pj • w'
  refine hseq_inc S hScard ⟨![xWit], fun i hi => ?_⟩
  rw [qe_spec (ψ j) N' hcN' htN'] at hψj' ⊢
  have hst : SameTypeOver LGrp N' ∅ (seq i) (e' ∘ d j) := by simpa using hseq_tp i
  refine (bform_eval_congr_1 htN' htN' (qe (ψ j)) (e' xStar) (e' ∘ d j) xWit (seq i)
    (fun cf _ hc0 => (sameType_empty_eqZ hcN' hst (fun s => cf (Fin.natAdd 1 s))).symm)
    (fun cf hcf hm => ⟨?_, ?_⟩)
    (fun p hp m cs => ?_)).mp hψj'
  · rw [linEval_addCases]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Function.comp]
    intro heq
    have himg : e' (cf (Fin.castAdd (rs j) 0) • xStar +
        ∑ s : Fin (rs j), cf (Fin.natAdd 1 s) • d j s) = e' 0 := by
      change e'Hom _ = e'Hom 0
      rw [map_zero, map_add, map_zsmul, map_sum]
      simp only [map_zsmul]
      exact heq
    have h0 := e'.injective himg
    have hmem : (cf (Fin.castAdd (rs j) 0),
        -(cf (Fin.castAdd (rs j) 0) • e u + ∑ s : Fin (rs j), cf (Fin.natAdd 1 s) • d j s)) ∈
        badPhi ++ badPsi :=
      List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨j, List.mem_finRange j, List.mem_filterMap.mpr ⟨cf, hcf, by simp [hm]⟩⟩)
    apply hw _ hmem
    dsimp only
    rw [show xStar = e u + P • w from rfl, smul_add, add_right_comm] at h0
    exact eq_neg_of_add_eq_zero_right h0
  · rw [linEval_addCases]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, xWit]
    intro heq
    have hmem : (cf (Fin.castAdd (rs j) 0),
        -(cf (Fin.castAdd (rs j) 0) • z₀ + ∑ s : Fin (rs j), cf (Fin.natAdd 1 s) • seq i s)) ∈
        badN' :=
      List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr hi,
        List.mem_filterMap.mpr ⟨cf, hcf, by simp [hm]⟩⟩
    apply hw' _ hmem
    dsimp only
    rw [smul_add, add_right_comm] at heq
    exact eq_neg_of_add_eq_zero_right heq
  · have : Fact p.1.Prime := ⟨p.2⟩
    have hdvd : p.1 ∣ Pj := Finset.dvd_prod_of_mem (fun q : Primes => q.1) hp
    have hcx : coordP htN' p.1 p.2 xWit = ζ p := by
      rw [map_add, hz₀ p hp, ZMod.natCast_zmod_val, coordP_nsmul,
        (ZMod.natCast_eq_zero_iff Pj p.1).mpr hdvd, zero_mul, add_zero]
    rw [hcx]
    have hss : ∑ s : Fin (rs j), (cs s : ZMod p.1) * coordP htN' p.1 p.2 (seq i s) =
        ∑ s : Fin (rs j), (cs s : ZMod p.1) * coordP htN' p.1 p.2 (seq i₀ s) :=
      Finset.sum_congr rfl fun s _ => by rw [hsig_eq i hi ⟨p, hp⟩ s]
    rw [hss]
    exact (hζ p hp m cs).symm

/-- Same 1-type over `∅` for two torsion-free elements differing by a divisible element. -/
private lemma sameType_of_divisible_diff {N : Type} [LGrp.Structure N] [AddCommGroup N]
    (hcN : CompatStruct N) (htN : TAx N) {y g : N}
    (hy : ∀ m : ℤ, m ≠ 0 → m • y ≠ 0) (hg : ∀ m : ℤ, m ≠ 0 → m • g ≠ 0)
    (hdiv : ∀ p : Primes, coordP htN p.1 p.2 y = coordP htN p.1 p.2 g) :
    SameTypeOver LGrp N ∅ ![y] ![g] := by
  intro s a ha ψ
  have hs0 : s = 0 := by
    cases s with
    | zero => rfl
    | succ s' => exact nomatch (ha 0)
  subst hs0
  rw [Subsingleton.elim a Fin.elim0, qe_spec ψ N hcN htN, qe_spec ψ N hcN htN]
  refine bform_eval_congr_1 htN htN (qe ψ) y Fin.elim0 g Fin.elim0
    (fun _ _ _ => Iff.rfl) (fun cf _ hm => ⟨?_, ?_⟩) (fun p _ m _ => ?_)
  · rw [linEval_addCases]; simpa using hy _ hm
  · rw [linEval_addCases]; simpa using hg _ hm
  · simp [hdiv p]

private def ratEmbed (q : ℚ) : G0 := ((q, 0), 0)

private lemma lin_indep_of_indep {N : Type} [LGrp.Structure N] [AddCommGroup N]
    (hcN : CompatStruct N) (hNmod : N ⊨ T0) (e : G0 ↪ₑ[LGrp] N)
    {a : G0} (ha : a.1 ≠ (0, 0)) {g : N} (hind : IsIndependentOver LGrp N ∅ (e a) g) :
    ∀ m₁ m₂ : ℤ, m₁ ≠ 0 → m₁ • e a + m₂ • g ≠ 0 := by
  have htN : TAx N := tAx_of_models N hcN hNmod
  let eHom : G0 →+ N := elem_toAddMonoidHom compatStruct_G0 hcN e
  have ha_tf : ∀ m : ℤ, m ≠ 0 → m • a ≠ 0 := fun m hm heq => by
    have h1 : m • a.1 = (0, 0) := congrArg Prod.fst heq
    have hm0 : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
    apply ha
    exact Prod.ext (by simpa [hm0] using congrArg Prod.fst h1)
      (by simpa [hm0] using congrArg Prod.snd h1)
  intro m₁ m₂ hm₁ heq
  by_cases hm₂ : m₂ = 0
  · subst hm₂
    rw [zero_smul, add_zero] at heq
    exact ha_tf m₁ hm₁
      (e.injective (by change eHom (m₁ • a) = eHom 0; rw [map_zero, map_zsmul]; exact heq))
  · have hg_tf : ∀ m : ℤ, m ≠ 0 → m • g ≠ 0 := fun m hm hmg => by
      have h1 : (m * m₁) • e a = 0 := by
        have h := congrArg (m • ·) heq
        rw [smul_add, smul_zero, ← mul_smul, smul_comm m m₂ g, hmg, smul_zero, add_zero] at h
        exact h
      exact ha_tf (m * m₁) (mul_ne_zero hm hm₁)
        (e.injective (by change eHom ((m * m₁) • a) = eHom 0; rw [map_zero, map_zsmul]; exact h1))
    -- Choose rationals `q_i` (`i : ℕ`) pairwise distinct such that `g + e (ratEmbed q_i)` is
    -- torsion-free for all `i`.
    have hq_ex : ∃ qs : ℕ → ℚ, Function.Injective qs ∧
        ∀ (i : ℕ) (m : ℤ), m ≠ 0 → m • (g + e (ratEmbed (qs i))) ≠ 0 := by
      by_cases hrel : ∃ (m₀ : ℤ) (q₀ : ℚ), m₀ ≠ 0 ∧ m₀ • (g + e (ratEmbed q₀)) = 0
      · rcases hrel with ⟨m₀, q₀, hm₀, hq₀⟩
        refine ⟨fun i => q₀ + ((i + 1 : ℕ) : ℚ), fun i j hij => ?_, fun i m hm hmi => ?_⟩
        · have : ((i + 1 : ℕ) : ℚ) = ((j + 1 : ℕ) : ℚ) := add_left_cancel hij
          exact Nat.succ.inj (Nat.cast_injective this)
        · have hsub : (m * m₀) • (e (ratEmbed (q₀ + ((i + 1 : ℕ) : ℚ))) - e (ratEmbed q₀)) = 0 := by
            have h1 : (m * m₀) • g + (m * m₀) • e (ratEmbed (q₀ + ((i + 1 : ℕ) : ℚ))) = 0 := by
              have h := congrArg (m₀ • ·) hmi
              rw [smul_add, smul_add, smul_zero, ← mul_smul m₀ m, ← mul_smul m₀ m,
                mul_comm m₀ m] at h
              exact h
            have h2 : (m * m₀) • g + (m * m₀) • e (ratEmbed q₀) = 0 := by
              have h := congrArg (m • ·) hq₀
              rw [smul_add, smul_add, smul_zero, ← mul_smul m m₀, ← mul_smul m m₀] at h
              exact h
            rw [smul_sub]
            calc (m * m₀) • e (ratEmbed (q₀ + ((i + 1 : ℕ) : ℚ))) - (m * m₀) • e (ratEmbed q₀)
                = ((m * m₀) • g + (m * m₀) • e (ratEmbed (q₀ + ((i + 1 : ℕ) : ℚ)))) -
                    ((m * m₀) • g + (m * m₀) • e (ratEmbed q₀)) := by abel
              _ = 0 := by rw [h1, h2, sub_self]
          have himg : e ((m * m₀) • (ratEmbed (q₀ + ((i + 1 : ℕ) : ℚ)) - ratEmbed q₀)) = e 0 := by
            change eHom _ = eHom 0
            rw [map_zero, map_zsmul, map_sub]; exact hsub
          have h0 := e.injective himg
          have hfst :
              (ratEmbed (q₀ + ((i + 1 : ℕ) : ℚ)) - ratEmbed q₀).1.1 = ((i + 1 : ℕ) : ℚ) :=
            add_sub_cancel_left q₀ ((i + 1 : ℕ) : ℚ)
          have hrat : ((m * m₀ : ℤ) : ℚ) * ((i + 1 : ℕ) : ℚ) = 0 := by
            have hc := congrArg (fun x : G0 => x.1.1) h0
            change (m * m₀) • (ratEmbed (q₀ + ((i + 1 : ℕ) : ℚ)) - ratEmbed q₀).1.1 = 0 at hc
            rwa [hfst, zsmul_eq_mul] at hc
          rcases mul_eq_zero.mp hrat with hA | hB
          · exact mul_ne_zero hm hm₀ (Int.cast_eq_zero.mp hA)
          · exact Nat.succ_ne_zero i (Nat.cast_eq_zero.mp hB)
      · refine ⟨fun i => (i : ℚ), Nat.cast_injective,
          fun i m hm hmi => hrel ⟨m, (i : ℚ), hm, hmi⟩⟩
    rcases hq_ex with ⟨qs, hqs_inj, hqs_tf⟩
    let φ : LGrp.BoundedFormula Empty (1 + 1) :=
      Term.bdEqual (tAdd (tZsmul m₁ (bv 0)) (tZsmul m₂ (bv 1))) tZero
    have hφ_real : ∀ x y : N,
        φ.Realize Empty.elim (Fin.addCases ![x] ![y]) ↔ m₁ • x + m₂ • y = 0 := fun x y => by
      simp only [φ, realize_bdEqual, realize_tAdd hcN, realize_tZsmul hcN, realize_tZero hcN, bv,
        Term.realize_var, Sum.elim_inr]
      rfl
    have hφ_ag : φ.Realize Empty.elim (Fin.addCases ![e a] ![g]) := (hφ_real (e a) g).mpr heq
    apply hind 1 ![g] (fun i => by rw [Subsingleton.elim i 0]; simp) φ hφ_ag
    refine ⟨N, inferInstance, ElementaryEmbedding.refl LGrp N, 1, fun _ => 1, fun _ => φ,
      fun _ => ![g], fun N' strN' e' x hx => ⟨0, hx⟩, fun _ => ?_⟩
    refine ⟨2, by omega, N, inferInstance, ElementaryEmbedding.refl LGrp N,
      fun i => ![g + e (ratEmbed (qs i))], fun i => ?_, fun S hScard ⟨x, hx⟩ => ?_⟩
    · simp only [Set.image_empty]
      refine sameType_of_divisible_diff hcN htN (hqs_tf i) hg_tf fun p => ?_
      have hdiv_q : ∃ z : G0, p.1 • z = ratEmbed (qs i) :=
        ⟨((qs i / (p.1 : ℚ), 0), 0), by
          have hpq : (p.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
          apply Prod.ext
          · apply Prod.ext <;> simp [ratEmbed, mul_div_cancel₀ _ hpq]
          · funext _; exact smul_zero p.1⟩
      rcases hdiv_q with ⟨z, hz⟩
      have hcz : coordP htN p.1 p.2 (e (ratEmbed (qs i))) = 0 :=
        (coordP_eq_zero_iff htN p.1 p.2 _).mpr
          ⟨e z, by change p.1 • eHom z = eHom _; rw [← map_nsmul, hz]⟩
      rw [map_add, hcz, add_zero]
    · rcases Finset.card_eq_two.mp hScard with ⟨i, j, hij, rfl⟩
      have hi := (hφ_real (x 0) _).mp (by
        have h := hx i (Finset.mem_insert_self i {j})
        rwa [show x = ![x 0] from funext fun s => by rw [Subsingleton.elim s 0]; rfl] at h)
      have hj := (hφ_real (x 0) _).mp (by
        have h := hx j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
        rwa [show x = ![x 0] from funext fun s => by rw [Subsingleton.elim s 0]; rfl] at h)
      have hdiff : m₂ • (e (ratEmbed (qs i)) - e (ratEmbed (qs j))) = 0 := by
        rw [smul_sub]
        calc m₂ • e (ratEmbed (qs i)) - m₂ • e (ratEmbed (qs j))
            = (m₁ • x 0 + m₂ • (g + e (ratEmbed (qs i)))) -
                (m₁ • x 0 + m₂ • (g + e (ratEmbed (qs j)))) := by
              simp only [smul_add]; abel
          _ = 0 := by rw [hi, hj, sub_self]
      have himg : e (m₂ • (ratEmbed (qs i) - ratEmbed (qs j))) = e 0 := by
        change eHom _ = eHom 0
        rw [map_zero, map_zsmul, map_sub]; exact hdiff
      have h0 := e.injective himg
      have hrat : (m₂ : ℚ) * (qs i - qs j) = 0 := by
        simpa [ratEmbed] using congrArg (fun w : G0 => w.1.1) h0
      have hsub0 : qs i - qs j = 0 :=
        (mul_eq_zero.mp hrat).resolve_left (Int.cast_ne_zero.mpr hm₂)
      exact hij (hqs_inj (sub_eq_zero.mp hsub0))

private lemma isGeneric_of_fst_ne {a : G0} (ha : a.1 ≠ (0, 0)) :
    IsGenericElement (L := LGrp) () G0 a := by
  intro N strN e g hind
  let _ : LGrp.Structure N := strN
  have hNmod : N ⊨ T0 := models_of_elem (models_T0) e
  let _ : AddCommGroup N := addCommGroupOfModels N hNmod
  have hcN : CompatStruct N := compatStruct_of_models N hNmod
  have hlin := lin_indep_of_indep hcN hNmod e ha hind
  change IsIndependentOver LGrp N ∅ (g + e a) g
  refine indep_of_lin_indep hcN hNmod fun m₁ m₂ hm₁ heq => ?_
  apply hlin m₁ (m₁ + m₂) hm₁
  calc m₁ • e a + (m₁ + m₂) • g = m₁ • (g + e a) + m₂ • g := by
        rw [smul_add, add_smul]; abel
    _ = 0 := heq

private def a0 : G0 := ((1, 0), fun _ => 1)
private def b0 : G0 := ((0, 1), fun _ => 1)

private lemma isGeneric_a0 : IsGenericElement (L := LGrp) () G0 a0 :=
  isGeneric_of_fst_ne fun h => one_ne_zero (congrArg Prod.fst h)

private lemma isGeneric_b0 : IsGenericElement (L := LGrp) () G0 b0 :=
  isGeneric_of_fst_ne fun h => one_ne_zero (congrArg Prod.snd h)

private lemma isIndep_a0_b0 : IsIndependentOver LGrp G0 ∅ a0 b0 :=
  indep_of_lin_indep compatStruct_G0 (models_T0) fun m₁ m₂ hm₁ heq => by
    have h1 : (m₁ : ℚ) = 0 := by simpa [a0, b0] using congrArg (fun g : G0 => g.1.1) heq
    exact hm₁ (Int.cast_eq_zero.mp h1)

/-! ### Section 6: Unbounded `acl^1(a0) ∩ acl^1(b0)` vs `acl^K(∅)` -/

private lemma cpElem_mem_acl1 (p : ℕ) (hp : p.Prime) {g : G0} (hg : g.2 ⟨p, hp⟩ = 1) :
    cpElem p hp ∈ aclN LGrp G0 {g} 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let φ : LGrp.BoundedFormula Empty (1 + 1) :=
    Term.bdEqual (tNsmul p (bv 0)) tZero ⊓
      ∃' Term.bdEqual (tAdd (bv 0) (tNsmul p (bv 2))) (bv 1)
  have hset : {x : G0 | φ.Realize Empty.elim (Fin.addCases ![x] ![g])} = {cpElem p hp} := by
    ext x
    simp only [Set.mem_singleton_iff, φ, realize_inf, realize_ex,
      realize_bdEqual, realize_tNsmul compatStruct_G0, realize_tZero compatStruct_G0,
      realize_tAdd compatStruct_G0, bv, Term.realize_var, Sum.elim_inr]
    change (p • x = 0 ∧ ∃ z : G0, x + p • z = g) ↔ x = cpElem p hp
    constructor
    · rintro ⟨hpx, z, hxz⟩
      have hxp : x.2 ⟨p, hp⟩ = 1 := by
        have := congrFun (congrArg Prod.snd hxz) ⟨p, hp⟩
        simpa [hg, nsmul_eq_mul] using this
      apply Prod.ext
      · have hq : p • x.1 = (0, 0) := congrArg Prod.fst hpx
        have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        exact Prod.ext (by simpa [hpq, cpElem] using congrArg Prod.fst hq)
          (by simpa [hpq, cpElem] using congrArg Prod.snd hq)
      · funext q
        by_cases hq : q.1 = p
        · cases q with | mk qv hqp =>
          subst hq
          have hqp' : hqp = hp := Subsingleton.elim _ _
          subst hqp'
          rw [hxp, cpElem_at]
        · rw [cpElem_ne p hp q hq]
          have h0' : (p : ZMod q.1) * x.2 q = 0 := by
            simpa [nsmul_eq_mul] using congrFun (congrArg Prod.snd hpx) q
          have hp0 : (p : ZMod q.1) ≠ 0 := fun hc =>
            hq ((hp.dvd_iff_eq q.2.ne_one).mp ((ZMod.natCast_eq_zero_iff p q.1).mp hc)).symm
          exact (mul_eq_zero.mp h0').resolve_left hp0
    · rintro rfl
      refine ⟨?_, ?_⟩
      · apply Prod.ext
        · simp [cpElem]
        · funext q
          change p • (cpElem p hp).2 q = 0
          by_cases hq : q.1 = p
          · cases q with | mk qv hqp =>
            subst hq; simp [cpElem_at, nsmul_eq_mul]
          · simp [cpElem_ne p hp q hq]
      · have hz_ex : ∀ q : Primes, ∃ w : ZMod q.1, p • w = (g - cpElem p hp).2 q := fun q => by
          by_cases hq : q.1 = p
          · cases q with | mk qv hqp =>
            subst hq
            have hqp' : hqp = hp := Subsingleton.elim _ _
            subst hqp'
            refine ⟨0, ?_⟩
            rw [smul_zero]
            change 0 = g.2 ⟨qv, hqp⟩ - (cpElem qv hqp).2 ⟨qv, hqp⟩
            rw [hg, cpElem_at, sub_self]
          · exact nsmul_zmod_inv p hp q hq ((g - cpElem p hp).2 q)
        choose wz hwz using hz_ex
        refine ⟨((g.1.1 / (p : ℚ), g.1.2 / (p : ℚ)), wz), ?_⟩
        have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        apply Prod.ext
        · apply Prod.ext <;> simp [cpElem, mul_div_cancel₀ _ hpq]
        · funext q
          change (cpElem p hp).2 q + p • wz q = g.2 q
          rw [hwz q]; exact add_sub_cancel _ _
  refine ⟨{cpElem p hp}, ⟨1, φ, ![g], fun i => by rw [Subsingleton.elim i 0]; rfl, hset.symm⟩,
    Set.finite_singleton _, by simp, Set.mem_singleton _⟩

private def scaleCoord (p : ℕ) (u : ZMod p) (q : Primes) (z : ZMod q.1) : ZMod q.1 :=
  if h : q.1 = p then h ▸ (u * (h ▸ z)) else z

private def scaleAut (p : ℕ) (u : (ZMod p)ˣ) : G0 ≃[LGrp] G0 where
  toFun x := (x.1, fun q => scaleCoord p (u : ZMod p) q (x.2 q))
  invFun x := (x.1, fun q => scaleCoord p ((u⁻¹ : (ZMod p)ˣ) : ZMod p) q (x.2 q))
  left_inv x := Prod.ext rfl <| funext fun q => by
    cases q with | mk qv hqp =>
    by_cases h : qv = p
    · subst h; simp [scaleCoord]
    · simp [scaleCoord, h]
  right_inv x := Prod.ext rfl <| funext fun q => by
    cases q with | mk qv hqp =>
    by_cases h : qv = p
    · subst h; simp [scaleCoord]
    · simp [scaleCoord, h]
  map_fun' {n} f v := by
    match n with
    | 0 =>
      cases f
      refine Prod.ext rfl (funext fun q => ?_)
      cases q with | mk qv hqp =>
      change scaleCoord p (u : ZMod p) ⟨qv, hqp⟩ 0 = 0
      by_cases h : qv = p
      · subst h; simp [scaleCoord]
      · simp [scaleCoord, h]
    | 1 =>
      cases f
      refine Prod.ext rfl (funext fun q => ?_)
      cases q with | mk qv hqp =>
      change scaleCoord p (u : ZMod p) ⟨qv, hqp⟩ (-(v 0).2 ⟨qv, hqp⟩) =
        -scaleCoord p (u : ZMod p) ⟨qv, hqp⟩ ((v 0).2 ⟨qv, hqp⟩)
      by_cases h : qv = p
      · subst h; simp [scaleCoord]
      · simp [scaleCoord, h]
    | 2 =>
      cases f
      refine Prod.ext rfl (funext fun q => ?_)
      cases q with | mk qv hqp =>
      change scaleCoord p (u : ZMod p) ⟨qv, hqp⟩ ((v 0).2 ⟨qv, hqp⟩ + (v 1).2 ⟨qv, hqp⟩) =
        scaleCoord p (u : ZMod p) ⟨qv, hqp⟩ ((v 0).2 ⟨qv, hqp⟩) +
          scaleCoord p (u : ZMod p) ⟨qv, hqp⟩ ((v 1).2 ⟨qv, hqp⟩)
      by_cases h : qv = p
      · subst h; simp [scaleCoord, mul_add]
      · simp [scaleCoord, h]
    | _ + 3 => exact f.elim
  map_rel' {_} r _ := nomatch r

private lemma cpElem_not_mem_aclN (p : ℕ) (hp : p.Prime) (K : ℕ) (hpK : K + 2 ≤ p) :
    cpElem p hp ∉ aclN LGrp G0 ∅ K := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨D, ⟨r, φ, c, hc, rfl⟩, hfin, hcard, hmem⟩
  have hr0 : r = 0 := by
    cases r with
    | zero => rfl
    | succ r' => exact nomatch (hc 0)
  subst hr0
  let orb : (ZMod p)ˣ → G0 := fun u => scaleAut p u (cpElem p hp)
  have horb_inj : Function.Injective orb := by
    intro u₁ u₂ heq
    have h1 : scaleCoord p (u₁ : ZMod p) ⟨p, hp⟩ ((cpElem p hp).2 ⟨p, hp⟩) =
        scaleCoord p (u₂ : ZMod p) ⟨p, hp⟩ ((cpElem p hp).2 ⟨p, hp⟩) :=
      congrFun (congrArg Prod.snd heq) ⟨p, hp⟩
    rw [cpElem_at, scaleCoord, dif_pos rfl, scaleCoord, dif_pos rfl, mul_one, mul_one] at h1
    exact Units.ext h1
  have horb_mem : Set.range orb ⊆
      {x : G0 | φ.Realize Empty.elim (Fin.addCases ![x] c)} := by
    rintro _ ⟨u, rfl⟩
    have hmem' : φ.Realize Empty.elim (Fin.addCases ![cpElem p hp] c) := hmem
    have hmb := ((scaleAut p u).toElementaryEmbedding.map_boundedFormula φ Empty.elim
      (Fin.addCases ![cpElem p hp] c)).mpr hmem'
    have hcomp : ((scaleAut p u).toElementaryEmbedding ∘
        (Fin.addCases ![cpElem p hp] c : Fin (1 + 0) → G0)) =
        Fin.addCases ![orb u] c := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => j.elim0) i
      rw [Subsingleton.elim j 0]; rfl
    have hemp : ((scaleAut p u).toElementaryEmbedding ∘ (Empty.elim : Empty → G0)) = Empty.elim :=
      Subsingleton.elim _ _
    change φ.Realize Empty.elim (Fin.addCases ![orb u] c)
    rwa [hcomp, hemp] at hmb
  have hncard_orb : (Set.range orb).ncard = p - 1 := by
    rw [Set.ncard_range_of_injective horb_inj, Nat.card_eq_fintype_card, Fintype.card_units,
      ZMod.card p]
  have hle : p - 1 ≤ K := by
    rw [← hncard_orb]
    exact (Set.ncard_le_ncard horb_mem hfin).trans hcard
  omega

end Mathoverflow81327

/-- Refutation of MO 81327 (Question 2, and hence Question 1): the complete simple group theory
`T0 = Th((ℚ × ℚ) × ∏_{p prime} ZMod p)` admits independent generic elements `a0, b0` over `∅` for
which `acl^1(a0) ∩ acl^1(b0)` is not contained in `acl^{k * 1}(∅)` for any `k : ℕ`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81327.main) := by
  let _ : Mathoverflow81327.LGrp.Structure Mathoverflow81327.G0 := Mathoverflow81327.instLGrpG0
  intro hmain
  rcases hmain Mathoverflow81327.LGrp () () () Mathoverflow81327.T0
    (FirstOrder.Language.completeTheory.isComplete Mathoverflow81327.LGrp Mathoverflow81327.G0)
    (fun M _ _ hM => Mathoverflow81327.isGroupModel_of_models M hM)
    Mathoverflow81327.isSimpleTheory_T0
    ⟨Mathoverflow81327.G0, inferInstance, ⟨0⟩,
      Mathoverflow81327.models_T0,
      Mathoverflow81327.a0, Mathoverflow81327.isGeneric_a0⟩
    1 with ⟨k, hk⟩
  rcases Nat.exists_infinite_primes (k * 1 + 2) with ⟨p, hpK, hp⟩
  have hsub := hk Mathoverflow81327.G0 ⟨0⟩
    (Mathoverflow81327.models_T0)
    Mathoverflow81327.a0 Mathoverflow81327.b0
    Mathoverflow81327.isGeneric_a0 Mathoverflow81327.isGeneric_b0
    Mathoverflow81327.isIndep_a0_b0
  have hmem : Mathoverflow81327.cpElem p hp ∈
      OMA.S_mo_81327.aclN Mathoverflow81327.LGrp Mathoverflow81327.G0 {Mathoverflow81327.a0} 1 ∩
        OMA.S_mo_81327.aclN Mathoverflow81327.LGrp Mathoverflow81327.G0
          {Mathoverflow81327.b0} 1 :=
    ⟨Mathoverflow81327.cpElem_mem_acl1 p hp rfl, Mathoverflow81327.cpElem_mem_acl1 p hp rfl⟩
  exact Mathoverflow81327.cpElem_not_mem_aclN p hp (k * 1) hpK (hsub hmem)
