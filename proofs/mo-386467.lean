import OMAStatements.S_mo_386467
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Skolem
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.Tactic.FinCases

open Classical Cardinal FirstOrder Language OMA.S_mo_386467
open scoped FirstOrder Cardinal Ordinal

namespace MO386467

abbrev L : Language.{0, 0} := globalChoiceLanguage

instance : Countable L.Symbols := by
  have hF : Countable (Σ n, L.Functions n) := by
    refine Function.Injective.countable (f := fun _ => ()) ?_
    rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ _; rfl
  have hR : Countable (Σ n, L.Relations n) := by
    refine Function.Injective.countable (f := fun _ => ()) ?_
    rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ _; rfl
  exact inferInstanceAs (Countable ((Σ n, L.Functions n) ⊕ (Σ n, L.Relations n)))

lemma L_card_le_aleph0 : L.card ≤ ℵ₀ := Cardinal.mk_le_aleph0

/-! ### Part 1: First-order formula encodings for elementary transfer -/

def bvar {n : ℕ} (i : Fin n) : L.Term (Empty ⊕ Fin n) := Term.var (Sum.inr i)

def fMem {n : ℕ} (i j : Fin n) : L.BoundedFormula Empty n :=
  Relations.boundedFormula₂ MembershipSymbol.mem (bvar i) (bvar j)

def fEq {n : ℕ} (i j : Fin n) : L.BoundedFormula Empty n :=
  Term.bdEqual (bvar i) (bvar j)

def fAll {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) : L.BoundedFormula Empty n := φ.all
def fEx {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) : L.BoundedFormula Empty n := φ.ex

@[simp] lemma realize_fMem {M : Type*} [L.Structure M] {n : ℕ} (i j : Fin n) (xs : Fin n → M) :
    (fMem i j).Realize Empty.elim xs ↔ IsMem M (xs i) (xs j) := by
  simp only [fMem, Relations.boundedFormula₂, Relations.boundedFormula, BoundedFormula.Realize,
    bvar, IsMem]
  refine iff_of_eq (congrArg (Structure.RelMap (L := L) MembershipSymbol.mem) (funext fun k => ?_))
  fin_cases k <;> rfl

@[simp] lemma realize_fEq {M : Type*} [L.Structure M] {n : ℕ} (i j : Fin n) (xs : Fin n → M) :
    (fEq i j).Realize Empty.elim xs ↔ xs i = xs j := Iff.rfl

@[simp] lemma realize_fAll {M : Type*} [L.Structure M] {n : ℕ}
    (φ : L.BoundedFormula Empty (n + 1)) (xs : Fin n → M) :
    (fAll φ).Realize Empty.elim xs ↔ ∀ x : M, φ.Realize Empty.elim (Fin.snoc xs x) := Iff.rfl

@[simp] lemma realize_fEx {M : Type*} [L.Structure M] {n : ℕ}
    (φ : L.BoundedFormula Empty (n + 1)) (xs : Fin n → M) :
    (fEx φ).Realize Empty.elim xs ↔ ∃ x : M, φ.Realize Empty.elim (Fin.snoc xs x) :=
  BoundedFormula.realize_ex

def reindexTerm {k n : ℕ} (g : Fin k → Fin n) :
    L.Term (Empty ⊕ Fin k) → L.Term (Empty ⊕ Fin n)
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => .var (Sum.inr (g i))
  | .func f ts => .func f (fun a => reindexTerm g (ts a))

lemma realize_reindexTerm {M : Type*} [L.Structure M] {k n : ℕ} (g : Fin k → Fin n)
    (xs : Fin n → M) : ∀ (t : L.Term (Empty ⊕ Fin k)),
      (reindexTerm g t).realize (Sum.elim Empty.elim xs) =
        t.realize (Sum.elim Empty.elim (xs ∘ g))
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr _) => rfl
  | .func f ts =>
    congrArg (Structure.funMap f) (funext fun a => realize_reindexTerm g xs (ts a))

def liftFin {k n : ℕ} (g : Fin k → Fin n) : Fin (k + 1) → Fin (n + 1) :=
  Fin.lastCases (Fin.last n) (fun i => (g i).castSucc)

def reindex : ∀ {k n : ℕ}, (Fin k → Fin n) →
    L.BoundedFormula Empty k → L.BoundedFormula Empty n
  | _, _, _, .falsum => .falsum
  | _, _, g, .equal t₁ t₂ => .equal (reindexTerm g t₁) (reindexTerm g t₂)
  | _, _, g, .rel r ts => .rel r (fun a => reindexTerm g (ts a))
  | _, _, g, .imp φ₁ φ₂ => .imp (reindex g φ₁) (reindex g φ₂)
  | _, _, g, .all φ => .all (reindex (liftFin g) φ)

@[simp] lemma realize_reindex {M : Type*} [L.Structure M] :
    ∀ {k n : ℕ} (g : Fin k → Fin n) (φ : L.BoundedFormula Empty k) (xs : Fin n → M),
      (reindex g φ).Realize Empty.elim xs ↔ φ.Realize Empty.elim (xs ∘ g)
  | _, _, _, .falsum, _ => Iff.rfl
  | _, _, g, .equal t₁ t₂, xs => by
    simp only [reindex, BoundedFormula.Realize, realize_reindexTerm]
  | _, _, g, .rel r ts, xs => by
    simp only [reindex, BoundedFormula.Realize, realize_reindexTerm]
  | _, _, g, .imp φ₁ φ₂, xs => by
    simp only [reindex, BoundedFormula.Realize, realize_reindex g φ₁ xs, realize_reindex g φ₂ xs]
  | _, _, g, .all φ, xs => by
    simp only [reindex, BoundedFormula.Realize, realize_reindex (liftFin g) φ]
    refine forall_congr' fun x => iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
    funext i; refine Fin.lastCases (by simp [liftFin]) (fun j => by simp [liftFin]) i

/-- Explicit representation of a `k`-ary predicate by a `k`-variable bounded `L`-formula. -/
structure IsDefBy.{w} {k : ℕ} (P : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop) where
  fml : L.BoundedFormula Empty k
  spec : ∀ (M : Type w) [L.Structure M] (xs : Fin k → M), fml.Realize Empty.elim xs ↔ P M xs

def def_mem.{w} {n : ℕ} (i j : Fin n) :
    IsDefBy.{w} (k := n) (fun M _ xs => IsMem M (xs i) (xs j)) :=
  ⟨fMem i j, fun _ _ xs => realize_fMem i j xs⟩

def def_eq.{w} {n : ℕ} (i j : Fin n) : IsDefBy.{w} (k := n) (fun _ _ xs => xs i = xs j) :=
  ⟨fEq i j, fun _ _ _ => Iff.rfl⟩

def def_choiceMem.{w} {n : ℕ} (i : Fin n) :
    IsDefBy.{w} (k := n) (fun M _ xs => IsMem M (choiceFn M (xs i)) (xs i)) :=
  ⟨Relations.boundedFormula₂ MembershipSymbol.mem
    (Term.func ChoiceSymbol.choice ![bvar i]) (bvar i), fun M _ xs => by
    simp only [Relations.boundedFormula₂, Relations.boundedFormula, BoundedFormula.Realize,
      bvar, IsMem, choiceFn]
    refine iff_of_eq (congrArg (Structure.RelMap (L := L) MembershipSymbol.mem) (funext fun k => ?_))
    fin_cases k
    · change Structure.funMap (L := L) ChoiceSymbol.choice _ =
        Structure.funMap (L := L) ChoiceSymbol.choice ![xs i]
      exact congrArg (Structure.funMap (L := L) ChoiceSymbol.choice) (funext fun l => by fin_cases l; rfl)
    · rfl⟩

def def_not.{w} {n : ℕ} {P : ∀ (M : Type w) [L.Structure M], (Fin n → M) → Prop}
    (hP : IsDefBy.{w} P) : IsDefBy.{w} (fun M _ xs => ¬ P M xs) :=
  ⟨hP.fml.not, fun M _ xs => by simp [hP.spec M xs]⟩

def def_and.{w} {n : ℕ} {P Q : ∀ (M : Type w) [L.Structure M], (Fin n → M) → Prop}
    (hP : IsDefBy.{w} P) (hQ : IsDefBy.{w} Q) : IsDefBy.{w} (fun M _ xs => P M xs ∧ Q M xs) :=
  ⟨hP.fml ⊓ hQ.fml, fun M _ xs => by simp [hP.spec M xs, hQ.spec M xs]⟩

def def_or.{w} {n : ℕ} {P Q : ∀ (M : Type w) [L.Structure M], (Fin n → M) → Prop}
    (hP : IsDefBy.{w} P) (hQ : IsDefBy.{w} Q) : IsDefBy.{w} (fun M _ xs => P M xs ∨ Q M xs) :=
  ⟨hP.fml ⊔ hQ.fml, fun M _ xs => by simp [hP.spec M xs, hQ.spec M xs]⟩

def def_imp.{w} {n : ℕ} {P Q : ∀ (M : Type w) [L.Structure M], (Fin n → M) → Prop}
    (hP : IsDefBy.{w} P) (hQ : IsDefBy.{w} Q) : IsDefBy.{w} (fun M _ xs => P M xs → Q M xs) :=
  ⟨hP.fml.imp hQ.fml, fun M _ xs => by simp [hP.spec M xs, hQ.spec M xs]⟩

def def_iff.{w} {n : ℕ} {P Q : ∀ (M : Type w) [L.Structure M], (Fin n → M) → Prop}
    (hP : IsDefBy.{w} P) (hQ : IsDefBy.{w} Q) : IsDefBy.{w} (fun M _ xs => P M xs ↔ Q M xs) :=
  ⟨hP.fml.iff hQ.fml, fun M _ xs => by simp [hP.spec M xs, hQ.spec M xs]⟩

def def_all.{w} {n : ℕ} {P : ∀ (M : Type w) [L.Structure M], (Fin (n + 1) → M) → Prop}
    (hP : IsDefBy.{w} P) : IsDefBy.{w} (fun M _ xs => ∀ x : M, P M (Fin.snoc xs x)) :=
  ⟨hP.fml.all, fun M _ xs => forall_congr' fun x => hP.spec M (Fin.snoc xs x)⟩

def def_ex.{w} {n : ℕ} {P : ∀ (M : Type w) [L.Structure M], (Fin (n + 1) → M) → Prop}
    (hP : IsDefBy.{w} P) : IsDefBy.{w} (fun M _ xs => ∃ x : M, P M (Fin.snoc xs x)) :=
  ⟨hP.fml.ex, fun M _ xs => by
    rw [BoundedFormula.realize_ex]; exact exists_congr fun x => hP.spec M _⟩

def def_sub.{w} {k n : ℕ} {P : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop}
    (hP : IsDefBy.{w} P) (g : Fin k → Fin n) : IsDefBy.{w} (fun M _ xs => P M (xs ∘ g)) :=
  ⟨reindex g hP.fml, fun M _ xs => (realize_reindex g hP.fml xs).trans (hP.spec M (xs ∘ g))⟩

def def_app1.{w} {n : ℕ} {P : ∀ (M : Type w) [L.Structure M], M → Prop}
    (hP : IsDefBy.{w} (k := 1) (fun M _ xs => P M (xs 0))) (i : Fin n) :
    IsDefBy.{w} (k := n) (fun M _ xs => P M (xs i)) :=
  def_sub hP ![i]

def def_app2.{w} {n : ℕ} {P : ∀ (M : Type w) [L.Structure M], M → M → Prop}
    (hP : IsDefBy.{w} (k := 2) (fun M _ xs => P M (xs 0) (xs 1))) (i j : Fin n) :
    IsDefBy.{w} (k := n) (fun M _ xs => P M (xs i) (xs j)) :=
  def_sub hP ![i, j]

def def_app3.{w} {n : ℕ} {P : ∀ (M : Type w) [L.Structure M], M → M → M → Prop}
    (hP : IsDefBy.{w} (k := 3) (fun M _ xs => P M (xs 0) (xs 1) (xs 2))) (i j l : Fin n) :
    IsDefBy.{w} (k := n) (fun M _ xs => P M (xs i) (xs j) (xs l)) :=
  def_sub hP ![i, j, l]

def def_empty.{w} : IsDefBy.{w} (k := 1) (fun M _ xs => IsEmptySet M (xs 0)) :=
  def_all (def_not (def_mem 1 0))

def def_subset.{w} : IsDefBy.{w} (k := 2) (fun M _ xs => IsSubsetSet M (xs 0) (xs 1)) :=
  def_all (def_imp (def_mem 2 0) (def_mem 2 1))

def def_properSubset.{w} :
    IsDefBy.{w} (k := 2) (fun M _ xs => IsProperSubsetSet M (xs 0) (xs 1)) :=
  def_and def_subset (def_ex (def_and (def_mem 2 1) (def_not (def_mem 2 0))))

def def_upair.{w} : IsDefBy.{w} (k := 3) (fun M _ xs => IsUnorderedPair M (xs 0) (xs 1) (xs 2)) :=
  def_all (def_iff (def_mem 3 0) (def_or (def_eq 3 1) (def_eq 3 2)))

def def_opair.{w} : IsDefBy.{w} (k := 3) (fun M _ xs => IsOrderedPair M (xs 0) (xs 1) (xs 2)) :=
  def_ex (def_ex (def_and (def_app3 def_upair 3 1 1)
    (def_and (def_app3 def_upair 4 1 2) (def_app3 def_upair 0 3 4))))

def def_hasPair.{w} :
    IsDefBy.{w} (k := 3) (fun M _ xs => HasOrderedPair M (xs 0) (xs 1) (xs 2)) :=
  def_ex (def_and (def_mem 3 0) (def_app3 def_opair 3 1 2))

def def_funcOn.{w} : IsDefBy.{w} (k := 2) (fun M _ xs => IsFunctionOn M (xs 0) (xs 1)) :=
  def_and
    (def_all (def_imp (def_mem 2 0)
      (def_ex (def_ex (def_and (def_mem 3 1) (def_app3 def_opair 2 3 4))))))
    (def_all (def_imp (def_mem 2 1)
      (def_ex (def_and (def_app3 def_hasPair 0 2 3)
        (def_all (def_imp (def_app3 def_hasPair 0 2 4) (def_eq 4 3)))))))

def def_bij.{w} : IsDefBy.{w} (k := 3) (fun M _ xs => IsBijectionSet M (xs 0) (xs 1) (xs 2)) :=
  def_and (def_app2 def_funcOn 0 1) <| def_and
    (def_all (def_all (def_imp (def_app3 def_hasPair 0 3 4) (def_mem 4 2)))) <| def_and
    (def_all (def_all (def_all (def_imp (def_app3 def_hasPair 0 3 5)
      (def_imp (def_app3 def_hasPair 0 4 5) (def_eq 3 4))))))
    (def_all (def_imp (def_mem 3 2)
      (def_ex (def_and (def_mem 4 1) (def_app3 def_hasPair 0 4 3)))))

def def_trans.{w} : IsDefBy.{w} (k := 1) (fun M _ xs => IsTransitiveSet M (xs 0)) :=
  def_all (def_all (def_imp (def_mem 1 0) (def_imp (def_mem 2 1) (def_mem 2 0))))

def def_ord.{w} : IsDefBy.{w} (k := 1) (fun M _ xs => IsVonNeumannOrdinal M (xs 0)) :=
  def_and def_trans (def_all (def_imp (def_mem 1 0) (def_app1 def_trans 1)))

def def_succ.{w} : IsDefBy.{w} (k := 2) (fun M _ xs => IsSuccessorSet M (xs 0) (xs 1)) :=
  def_all (def_iff (def_mem 2 0) (def_or (def_mem 2 1) (def_eq 2 1)))

def def_lim.{w} : IsDefBy.{w} (k := 1) (fun M _ xs => IsLimitOrdinal M (xs 0)) :=
  def_and def_ord <| def_and (def_ex (def_mem 1 0))
    (def_not (def_ex (def_and (def_app1 def_ord 1) (def_app2 def_succ 0 1))))

def def_omega.{w} : IsDefBy.{w} (k := 1) (fun M _ xs => IsOmegaSet M (xs 0)) :=
  def_and def_lim <| def_all (def_imp (def_mem 1 0) (def_imp (def_ex (def_mem 2 1))
    (def_ex (def_and (def_app1 def_ord 2) (def_app2 def_succ 1 2)))))

def def_cntLim.{w} : IsDefBy.{w} (k := 1) (fun M _ xs => IsCountableLimitOrdinal M (xs 0)) :=
  def_and def_lim <| def_ex (def_ex (def_and (def_app1 def_omega 1) (def_app3 def_bij 2 1 0)))

def def_ordSum.{w} : IsDefBy.{w} (k := 3) (fun M _ xs => IsOrdinalSum M (xs 0) (xs 1) (xs 2)) :=
  def_and (def_app1 def_ord 0) <| def_and (def_app1 def_ord 1) <| def_and (def_app1 def_ord 2) <|
  def_and (def_or (def_mem 1 0) (def_eq 1 0)) <|
  def_ex (def_ex (def_and
    (def_all (def_iff (def_mem 5 3) (def_and (def_mem 5 0) (def_or (def_mem 1 5) (def_eq 1 5)))))
    (def_and (def_app3 def_bij 4 2 3)
      (def_all (def_all (def_all (def_all
        (def_imp (def_mem 5 2) (def_imp (def_mem 6 2)
          (def_imp (def_app3 def_hasPair 4 5 7) (def_imp (def_app3 def_hasPair 4 6 8)
            (def_iff (def_mem 5 6) (def_mem 7 8)))))))))))))

def def_vstage.{w} : IsDefBy.{w} (k := 2) (fun M _ xs => IsVonNeumannStage M (xs 0) (xs 1)) :=
  def_and (def_app1 def_ord 0) <|
  def_ex (def_ex (def_and (def_app2 def_succ 2 0) <|
    def_and (def_app2 def_funcOn 3 2) <|
    def_and (def_app3 def_hasPair 3 0 1) <|
    def_all (def_all (def_imp (def_mem 4 2) (def_imp (def_app3 def_hasPair 3 4 5) <|
      def_and (def_imp (def_app1 def_empty 4) (def_app1 def_empty 5)) <|
      def_and
        (def_all (def_all (def_imp (def_app1 def_ord 6) (def_imp (def_app2 def_succ 4 6)
          (def_imp (def_app3 def_hasPair 3 6 7)
            (def_all (def_iff (def_mem 8 5) (def_app2 def_subset 8 7))))))))
        (def_imp (def_app1 def_lim 4)
          (def_all (def_iff (def_mem 6 5)
            (def_ex (def_ex (def_and (def_mem 7 4)
              (def_and (def_app3 def_hasPair 3 7 8) (def_mem 6 8)))))))))))))

/-! ### Part 2: Standard `ZFSet.{0}` model of `ZF + Global Choice` -/

abbrev V0 : Type 1 := ZFSet.{0}

noncomputable instance instV0 : L.Structure V0 where
  funMap := fun {_} f => match f with
    | ChoiceSymbol.choice => fun xs => if h : ∃ y : V0, y ∈ xs 0 then h.choose else ∅
  RelMap := fun {_} r => match r with
    | MembershipSymbol.mem => fun xs => xs 0 ∈ xs 1

lemma empty_default (α : Type*) : (default : Empty → α) = Empty.elim :=
  funext fun e => e.elim

lemma elem_bf {M N : Type*} [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N)
    {r : ℕ} (φ : L.BoundedFormula Empty r) (xs : Fin r → M) :
    φ.Realize Empty.elim (e ∘ xs) ↔ φ.Realize Empty.elim xs := by
  have h := e.map_boundedFormula φ (v := Empty.elim) xs
  have he : (e ∘ Empty.elim : Empty → N) = Empty.elim := funext fun a => a.elim
  rwa [he] at h

lemma sentence_iff {N : Type*} [L.Structure N] (σ : L.Sentence) :
    N ⊨ σ ↔ BoundedFormula.Realize (M := N) σ Empty.elim Fin.elim0 := by
  rw [Sentence.Realize, Formula.Realize, empty_default]
  exact iff_of_eq (congrArg (BoundedFormula.Realize (M := N) σ Empty.elim) (Subsingleton.elim _ _))

/-- Transfer any 0-variable definable property from `V0 : Type 1` to `M : Type 0`. -/
lemma transfer0 {M : Type 0} [L.Structure M]
    {P1 : ∀ (N : Type 1) [L.Structure N], (Fin 0 → N) → Prop}
    {P0 : ∀ (N : Type 0) [L.Structure N], (Fin 0 → N) → Prop}
    (h1 : IsDefBy.{1} (k := 0) P1)
    (h0 : IsDefBy.{0} (k := 0) P0)
    (hf : h1.fml = h0.fml)
    (heq : ∀ σ : L.Sentence, V0 ⊨ σ ↔ M ⊨ σ) (hp : P1 V0 Fin.elim0) : P0 M Fin.elim0 := by
  have hs : V0 ⊨ h1.fml := (sentence_iff h1.fml).mpr ((h1.spec V0 Fin.elim0).mpr hp)
  have hsM : M ⊨ h0.fml := hf ▸ (heq h1.fml).mp hs
  exact (h0.spec M Fin.elim0).mp ((sentence_iff h0.fml).mp hsM)

@[simp] lemma v0_mem (x y : V0) : IsMem V0 x y ↔ x ∈ y := Iff.rfl

@[simp] lemma v0_empty (e : V0) : IsEmptySet V0 e ↔ e = ∅ := ZFSet.eq_empty e |>.symm

@[simp] lemma v0_subset (x y : V0) : IsSubsetSet V0 x y ↔ x ⊆ y := Iff.rfl

lemma v0_properSubset (x y : V0) : IsProperSubsetSet V0 x y ↔ x ⊂ y := by
  rw [ssubset_iff_subset_not_subset]
  simp only [IsProperSubsetSet, v0_subset, v0_mem, ZFSet.subset_def, not_forall, exists_prop]

@[simp] lemma v0_upair (p a b : V0) : IsUnorderedPair V0 p a b ↔ p = ({a, b} : V0) := by
  simp only [IsUnorderedPair, v0_mem, ZFSet.ext_iff, ZFSet.mem_insert_iff, ZFSet.mem_singleton]

@[simp] lemma v0_opair (q a b : V0) : IsOrderedPair V0 q a b ↔ q = a.pair b := by
  simp only [IsOrderedPair, v0_upair, ZFSet.pair, ZFSet.pair_eq_singleton]
  exact ⟨by rintro ⟨_, _, rfl, rfl, rfl⟩; rfl, fun h => ⟨{a}, {a, b}, rfl, rfl, h⟩⟩

@[simp] lemma v0_hasPair (f a b : V0) : HasOrderedPair V0 f a b ↔ a.pair b ∈ f := by
  simp [HasOrderedPair]

@[simp] lemma v0_succ (s a : V0) : IsSuccessorSet V0 s a ↔ s = insert a a := by
  simp only [IsSuccessorSet, v0_mem, ZFSet.ext_iff, ZFSet.mem_insert_iff, or_comm]

@[simp] lemma v0_trans (x : V0) : IsTransitiveSet V0 x ↔ x.IsTransitive :=
  ⟨fun h y hy z hz => h y z hy hz, fun h y _ hy hz => h y hy hz⟩

@[simp] lemma v0_ord (x : V0) : IsVonNeumannOrdinal V0 x ↔ x.IsOrdinal := by
  simp only [IsVonNeumannOrdinal, v0_trans, v0_mem, ZFSet.isOrdinal_iff_forall_mem_isTransitive]

lemma toZFSet_eq_iff (a b : Ordinal.{0}) : a.toZFSet = b.toZFSet ↔ a = b :=
  Ordinal.toZFSet_injective.eq_iff

lemma exists_toZFSet_of_isOrdinal {x : V0} (hx : x.IsOrdinal) : ∃ o : Ordinal.{0}, o.toZFSet = x :=
  ZFSet.isOrdinal_iff_mem_range_toZFSet.mp hx

lemma v0_lim_iff {x : V0} :
    IsLimitOrdinal V0 x ↔ ∃ o : Ordinal.{0}, Order.IsSuccLimit o ∧ o.toZFSet = x := by
  constructor
  · rintro ⟨hord, ⟨y, hy⟩, hnsucc⟩
    rw [v0_ord] at hord
    obtain ⟨o, rfl⟩ := exists_toZFSet_of_isOrdinal hord
    refine ⟨o, ⟨?_, ?_⟩, rfl⟩
    · intro hmin
      have ho : o = 0 := hmin.eq_bot
      rw [ho, Ordinal.toZFSet_zero] at hy; exact ZFSet.notMem_empty y hy
    · intro a hao
      have : o = a + 1 := (Order.succ_eq_of_covBy hao).symm
      subst this
      exact hnsucc ⟨a.toZFSet, (v0_ord _).mpr (ZFSet.isOrdinal_toZFSet a),
        (v0_succ _ _).mpr (Ordinal.toZFSet_add_one a)⟩
  · rintro ⟨o, hlim, rfl⟩
    refine ⟨(v0_ord _).mpr (ZFSet.isOrdinal_toZFSet o),
      ⟨(0 : Ordinal.{0}).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hlim.bot_lt⟩, ?_⟩
    rintro ⟨k, hk, hsk⟩
    obtain ⟨a, rfl⟩ := exists_toZFSet_of_isOrdinal ((v0_ord _).mp hk)
    rw [v0_succ, ← Ordinal.toZFSet_add_one, toZFSet_eq_iff] at hsk
    subst hsk
    exact Order.not_isSuccLimit_succ a hlim

lemma v0_lim_toZFSet (o : Ordinal.{0}) :
    IsLimitOrdinal V0 o.toZFSet ↔ Order.IsSuccLimit o := by
  rw [v0_lim_iff]
  exact ⟨fun ⟨a, ha, heq⟩ => Ordinal.toZFSet_injective heq ▸ ha, fun h => ⟨o, h, rfl⟩⟩

lemma graph_isFunctionOn {d : V0} (F : V0 → V0) :
    ∃ g : V0, (∀ q, q ∈ g ↔ ∃ a ∈ d, a.pair (F a) = q) ∧
      (∀ a b, a.pair b ∈ g ↔ a ∈ d ∧ F a = b) ∧
      IsFunctionOn V0 g d := by
  let g : V0 := ZFSet.range (fun a : d => a.1.pair (F a.1))
  have hmem : ∀ q : V0, q ∈ g ↔ ∃ a ∈ d, a.pair (F a) = q := fun q => by
    simp only [g, ZFSet.mem_range, Subtype.exists, exists_prop]
  refine ⟨g, hmem, ?_, ?_⟩
  · intro a b
    rw [hmem]
    refine ⟨?_, fun ⟨ha, hb⟩ => ⟨a, ha, hb ▸ rfl⟩⟩
    rintro ⟨a', ha', heq⟩
    rcases ZFSet.pair_injective heq with ⟨rfl, rfl⟩
    exact ⟨ha', rfl⟩
  · refine ⟨?_, ?_⟩
    · intro q hq
      rcases (hmem q).mp hq with ⟨a, ha, rfl⟩
      exact ⟨a, F a, ha, (v0_opair _ _ _).mpr rfl⟩
    · intro a ha
      refine ⟨F a, (v0_hasPair _ _ _).mpr ((hmem _).mpr ⟨a, ha, rfl⟩), ?_⟩
      intro b' hb'
      rw [v0_hasPair, hmem] at hb'
      rcases hb' with ⟨a', _, heq⟩
      rcases ZFSet.pair_injective heq with ⟨rfl, rfl⟩
      rfl

lemma v0_omega_eq : IsOmegaSet V0 (Ordinal.omega0 : Ordinal.{0}).toZFSet := by
  refine ⟨(v0_lim_toZFSet _).mpr Ordinal.isSuccLimit_omega0, ?_⟩
  intro m hm ⟨y, hy⟩
  rw [v0_mem, Ordinal.mem_toZFSet_iff] at hm
  rcases hm with ⟨a, ha, rfl⟩
  rcases Ordinal.lt_omega0.mp ha with ⟨n, rfl⟩
  cases n with
  | zero => simp [Ordinal.toZFSet_zero] at hy
  | succ n =>
    refine ⟨(n : Ordinal.{0}).toZFSet, (v0_ord _).mpr (ZFSet.isOrdinal_toZFSet _), ?_⟩
    rw [v0_succ, Nat.cast_succ, Ordinal.toZFSet_add_one]

lemma v0_cntLim_of_lt_omega1 {o : Ordinal.{0}} (hlim : Order.IsSuccLimit o)
    (hlt : o < (ℵ₁ : Cardinal.{0}).ord) : IsCountableLimitOrdinal V0 o.toZFSet := by
  refine ⟨(v0_lim_toZFSet o).mpr hlim, (Ordinal.omega0 : Ordinal.{0}).toZFSet, ?_⟩
  have hcard : o.card = ℵ₀ := by
    apply le_antisymm
    · have : o.card < ℵ₁ := Cardinal.lt_ord.mp hlt
      exact Order.le_of_lt_succ (by simpa [Cardinal.succ_aleph0] using this)
    · have : (Ordinal.omega0 : Ordinal.{0}) ≤ o := Ordinal.omega0_le_of_isSuccLimit hlim
      simpa using Ordinal.card_le_card this
  have heq : Nonempty (ℕ ≃ o.ToType) := by
    have h1 : #(o.ToType) = ℵ₀ := by rw [Cardinal.mk_toType, hcard]
    exact Cardinal.eq.mp (by rw [Cardinal.mk_nat, h1])
  obtain ⟨e⟩ := heq
  let iso : o.ToType ≃o Set.Iio o := Ordinal.ToType.mk.symm
  let F : V0 → V0 := fun a =>
    if h : ∃ n : ℕ, (n : Ordinal.{0}).toZFSet = a then
      (iso (e h.choose)).1.toZFSet else ∅
  have hFn : ∀ n : ℕ, F (n : Ordinal.{0}).toZFSet = (iso (e n)).1.toZFSet := by
    intro n
    have hex : ∃ m : ℕ, (m : Ordinal.{0}).toZFSet = (n : Ordinal.{0}).toZFSet := ⟨n, rfl⟩
    simp only [F, dif_pos hex]
    have hm : hex.choose = n := Nat.cast_injective (Ordinal.toZFSet_injective hex.choose_spec)
    rw [hm]
  obtain ⟨g, _, hgp, hgf⟩ := graph_isFunctionOn (d := (Ordinal.omega0 : Ordinal.{0}).toZFSet) F
  refine ⟨g, v0_omega_eq, hgf, ?_, ?_, ?_⟩
  · intro a b hab
    rw [v0_hasPair, hgp] at hab
    rcases hab with ⟨ha, rfl⟩
    rcases Ordinal.mem_toZFSet_iff.mp ha with ⟨c, hc, rfl⟩
    rcases Ordinal.lt_omega0.mp hc with ⟨n, rfl⟩
    rw [hFn n, v0_mem, Ordinal.toZFSet_mem_toZFSet_iff]
    exact (iso (e n)).2
  · intro a₁ a₂ b h₁ h₂
    rw [v0_hasPair, hgp] at h₁ h₂
    rcases Ordinal.mem_toZFSet_iff.mp h₁.1 with ⟨c₁, hc₁, rfl⟩
    rcases Ordinal.mem_toZFSet_iff.mp h₂.1 with ⟨c₂, hc₂, rfl⟩
    rcases Ordinal.lt_omega0.mp hc₁ with ⟨n₁, rfl⟩
    rcases Ordinal.lt_omega0.mp hc₂ with ⟨n₂, rfl⟩
    have he : F (n₁ : Ordinal.{0}).toZFSet = F (n₂ : Ordinal.{0}).toZFSet := h₁.2.trans h₂.2.symm
    rw [hFn n₁, hFn n₂, toZFSet_eq_iff] at he
    have hn : n₁ = n₂ := e.injective (iso.injective (Subtype.ext he))
    rw [hn]
  · intro b hb
    rcases Ordinal.mem_toZFSet_iff.mp hb with ⟨c, hc, rfl⟩
    let n : ℕ := e.symm (iso.symm ⟨c, hc⟩)
    refine ⟨(n : Ordinal.{0}).toZFSet,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n), ?_⟩
    rw [v0_hasPair, hgp]
    refine ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n), ?_⟩
    rw [hFn n]
    have ht : (iso (e n)).1 = c := by simp [n]
    rw [ht]

lemma v0_ordSum_zero (o : Ordinal.{0}) : IsOrdinalSum V0 o.toZFSet ∅ o.toZFSet := by
  have hor : (∅ : V0) ∈ o.toZFSet ∨ (∅ : V0) = o.toZFSet := by
    rcases eq_or_ne o 0 with rfl | hne
    · exact Or.inr Ordinal.toZFSet_zero.symm
    · left; rw [← Ordinal.toZFSet_zero, Ordinal.toZFSet_mem_toZFSet_iff]; exact pos_iff_ne_zero.mpr hne
  obtain ⟨g, _, hgp, hgf⟩ := graph_isFunctionOn (d := o.toZFSet) id
  refine ⟨(v0_ord _).mpr (ZFSet.isOrdinal_toZFSet o),
    (v0_ord _).mpr (Ordinal.toZFSet_zero ▸ ZFSet.isOrdinal_toZFSet 0),
    (v0_ord _).mpr (ZFSet.isOrdinal_toZFSet o), hor, o.toZFSet, g, ?_, ?_, ?_⟩
  · intro δ
    simp only [v0_mem, iff_self_and]
    intro hδ
    rcases Ordinal.mem_toZFSet_iff.mp hδ with ⟨a, _, rfl⟩
    rcases eq_or_ne a 0 with rfl | ha
    · exact Or.inr Ordinal.toZFSet_zero.symm
    · left; rw [← Ordinal.toZFSet_zero, Ordinal.toZFSet_mem_toZFSet_iff]; exact pos_iff_ne_zero.mpr ha
  · refine ⟨hgf, ?_, ?_, ?_⟩
    · intro a b h; rcases (hgp a b).mp ((v0_hasPair _ _ _).mp h) with ⟨ha, rfl⟩; exact ha
    · intro a₁ a₂ b h₁ h₂
      rcases (hgp a₁ b).mp ((v0_hasPair _ _ _).mp h₁) with ⟨_, rfl⟩
      rcases (hgp a₂ a₁).mp ((v0_hasPair _ _ _).mp h₂) with ⟨_, h⟩; exact h.symm
    · intro b hb; exact ⟨b, hb, (v0_hasPair _ _ _).mpr ((hgp b b).mpr ⟨hb, rfl⟩)⟩
  · intro ξ₁ ξ₂ δ₁ δ₂ _ _ h₁ h₂
    rcases (hgp ξ₁ δ₁).mp ((v0_hasPair _ _ _).mp h₁) with ⟨_, rfl⟩
    rcases (hgp ξ₂ δ₂).mp ((v0_hasPair _ _ _).mp h₂) with ⟨_, rfl⟩
    rfl

lemma v0_stage_toZFSet (o : Ordinal.{0}) :
    IsVonNeumannStage V0 o.toZFSet (ZFSet.vonNeumann o) := by
  let F : V0 → V0 := fun x => ZFSet.vonNeumann x.rank
  have hFo : ∀ a : Ordinal.{0}, F a.toZFSet = ZFSet.vonNeumann a := fun a => by
    simp [F, Ordinal.rank_toZFSet]
  let dom : V0 := (o + 1).toZFSet
  obtain ⟨h, _, hhp, hhf⟩ := graph_isFunctionOn (d := dom) F
  have hdom_mem : ∀ a : Ordinal.{0}, a.toZFSet ∈ dom ↔ a ≤ o := fun a => by
    rw [Ordinal.toZFSet_mem_toZFSet_iff, Order.lt_add_one_iff]
  refine ⟨(v0_ord _).mpr (ZFSet.isOrdinal_toZFSet o), dom, h,
    (v0_succ _ _).mpr (Ordinal.toZFSet_add_one o), hhf,
    (v0_hasPair _ _ _).mpr ((hhp _ _).mpr ⟨(hdom_mem o).mpr le_rfl, hFo o⟩), ?_⟩
  intro ξ w hξ hξw
  rcases Ordinal.mem_toZFSet_iff.mp hξ with ⟨a, ha, rfl⟩
  have hw : w = ZFSet.vonNeumann a := by
    rcases (hhp _ _).mp ((v0_hasPair _ _ _).mp hξw) with ⟨_, rfl⟩
    exact hFo a
  subst hw
  refine ⟨?_, ?_, ?_⟩
  · intro he
    rw [v0_empty, ← Ordinal.toZFSet_zero, toZFSet_eq_iff] at he
    subst he; rw [v0_empty, ZFSet.vonNeumann_zero]
  · intro η u hη hsu hηu z
    obtain ⟨b, rfl⟩ := exists_toZFSet_of_isOrdinal ((v0_ord _).mp hη)
    rw [v0_succ, ← Ordinal.toZFSet_add_one, toZFSet_eq_iff] at hsu
    subst hsu
    rcases (hhp _ _).mp ((v0_hasPair _ _ _).mp hηu) with ⟨_, rfl⟩
    rw [hFo b, ZFSet.vonNeumann_add_one, v0_mem, v0_subset, ZFSet.mem_powerset]
  · intro hlim z
    have halim : Order.IsSuccLimit a := (v0_lim_toZFSet a).mp hlim
    simp only [v0_mem, ZFSet.mem_vonNeumann]
    constructor
    · intro hzr
      have hlt : z.rank + 1 < a := halim.add_one_lt hzr
      refine ⟨(z.rank + 1).toZFSet, ZFSet.vonNeumann (z.rank + 1),
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt, ?_, ?_⟩
      · rw [v0_hasPair, hhp]
        exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_trans hlt ha), hFo _⟩
      · rw [ZFSet.mem_vonNeumann]; exact Order.lt_succ z.rank
    · rintro ⟨η, u, hη, hηu, hzu⟩
      rcases Ordinal.mem_toZFSet_iff.mp hη with ⟨b, hb, rfl⟩
      rcases (hhp _ _).mp ((v0_hasPair _ _ _).mp hηu) with ⟨_, rfl⟩
      rw [hFo b, ZFSet.mem_vonNeumann] at hzu
      exact lt_trans hzu hb

lemma v0_stage_unique {o : Ordinal.{0}} {v : V0}
    (hv : IsVonNeumannStage V0 o.toZFSet v) : v = ZFSet.vonNeumann o := by
  rcases hv with ⟨_, dom, h, hdom, hhf, hov, hrec⟩
  have hdom' : dom = (o + 1).toZFSet := by
    rw [v0_succ, ← Ordinal.toZFSet_add_one] at hdom; exact hdom
  have key : ∀ a ≤ o, ∀ w, HasOrderedPair V0 h a.toZFSet w → w = ZFSet.vonNeumann a := by
    intro a
    refine Ordinal.limitRecOn a ?_ ?_ ?_
    · intro _ w hw
      have hmem : (0 : Ordinal.{0}).toZFSet ∈ dom := by
        rw [hdom', Ordinal.toZFSet_mem_toZFSet_iff]; exact Order.lt_add_one_iff.mpr bot_le
      have he := (hrec _ w hmem hw).1 ((v0_empty _).mpr Ordinal.toZFSet_zero)
      rw [(v0_empty _).mp he, ZFSet.vonNeumann_zero]
    · intro b ih hbo w hw
      have hb_le : b ≤ o := le_of_lt (lt_of_lt_of_le (Order.lt_succ b) hbo)
      have hbm : b.toZFSet ∈ dom := by
        rw [hdom', Ordinal.toZFSet_mem_toZFSet_iff, Order.lt_add_one_iff]; exact hb_le
      have hsm : (b + 1).toZFSet ∈ dom := by
        rw [hdom', Ordinal.toZFSet_mem_toZFSet_iff, Order.lt_add_one_iff]; exact hbo
      obtain ⟨u, hu, _⟩ := hhf.2 b.toZFSet hbm
      have hub : u = ZFSet.vonNeumann b := ih hb_le u hu
      have hiff := (hrec _ w hsm hw).2.1 b.toZFSet u
        ((v0_ord _).mpr (ZFSet.isOrdinal_toZFSet b))
        ((v0_succ _ _).mpr (Ordinal.toZFSet_add_one b)) hu
      ext z
      rw [← v0_mem, hiff, v0_subset, hub, ZFSet.vonNeumann_add_one, ZFSet.mem_powerset]
    · intro a halim ih hao w hw
      have ham : a.toZFSet ∈ dom := by
        rw [hdom', Ordinal.toZFSet_mem_toZFSet_iff, Order.lt_add_one_iff]; exact hao
      have hiff := (hrec _ w ham hw).2.2 ((v0_lim_toZFSet a).mpr halim)
      ext z
      rw [← v0_mem, hiff, ZFSet.mem_vonNeumann]
      constructor
      · rintro ⟨η, u, hη, hηu, hzu⟩
        rcases Ordinal.mem_toZFSet_iff.mp hη with ⟨b, hb, rfl⟩
        rw [ih b hb (le_of_lt (lt_of_lt_of_le hb hao)) u hηu, v0_mem, ZFSet.mem_vonNeumann] at hzu
        exact lt_trans hzu hb
      · intro hzr
        have hlt : z.rank + 1 < a := halim.add_one_lt hzr
        have hbm : (z.rank + 1).toZFSet ∈ dom := by
          rw [hdom', Ordinal.toZFSet_mem_toZFSet_iff, Order.lt_add_one_iff]
          exact le_of_lt (lt_of_lt_of_le hlt hao)
        obtain ⟨u, hu, _⟩ := hhf.2 _ hbm
        refine ⟨(z.rank + 1).toZFSet, u, Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt, hu, ?_⟩
        rw [ih _ hlt (le_of_lt (lt_of_lt_of_le hlt hao)) u hu, v0_mem, ZFSet.mem_vonNeumann]
        exact Order.lt_succ z.rank
  exact key o le_rfl v hov

lemma v0_modelsZFGC : ModelsZFGlobalChoice V0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h; exact ZFSet.ext h
  · exact ⟨∅, fun z => ZFSet.notMem_empty z⟩
  · intro a b; exact ⟨{a, b}, (v0_upair _ a b).mpr rfl⟩
  · intro a; exact ⟨ZFSet.sUnion a, fun z => ZFSet.mem_sUnion⟩
  · intro a; exact ⟨ZFSet.powerset a, fun z => ZFSet.mem_powerset⟩
  · refine ⟨ZFSet.omega, ⟨∅, (v0_empty _).mpr rfl, ZFSet.omega_zero⟩, ?_⟩
    intro x hx; exact ⟨insert x x, (v0_succ _ x).mpr rfl, ZFSet.omega_succ hx⟩
  · intro a ⟨y, hy⟩
    have hne : a ≠ ∅ := fun h => ZFSet.notMem_empty y (h ▸ hy)
    obtain ⟨b, hba, hdisj⟩ := ZFSet.regularity a hne
    refine ⟨b, hba, fun z ⟨hzb, hza⟩ => ?_⟩
    have : z ∈ a ∩ b := ZFSet.mem_inter.mpr ⟨hza, hzb⟩
    rw [hdisj] at this; exact ZFSet.notMem_empty z this
  · intro k φ p a
    exact ⟨ZFSet.sep (fun x => φ.Realize Empty.elim (Fin.snoc p x)) a,
      fun x => by simp [ZFSet.mem_sep]⟩
  · intro k φ p a hfunc
    let dom : V0 := ZFSet.sep (fun x => ∃ y : V0, φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) y)) a
    let F : V0 → V0 := fun x =>
      if h : ∃ y : V0, φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) y) then h.choose else ∅
    refine ⟨ZFSet.range (fun x : dom => F x.1), fun y => ?_⟩
    simp only [v0_mem, ZFSet.mem_range, Subtype.exists, dom, ZFSet.mem_sep]
    constructor
    · rintro ⟨x, ⟨hxa, hex⟩, rfl⟩
      simp only [F, dif_pos hex]
      exact ⟨x, hxa, hex.choose_spec⟩
    · rintro ⟨x, hxa, hxy⟩
      have hex : ∃ z : V0, φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) z) := ⟨y, hxy⟩
      refine ⟨x, ⟨hxa, hex⟩, ?_⟩
      simp only [F, dif_pos hex]
      exact hfunc x hxa _ _ hex.choose_spec hxy
  · intro x hx
    have hx' : ∃ y : V0, y ∈ x := hx
    change (if h : ∃ y : V0, y ∈ x then h.choose else ∅) ∈ x
    rw [dif_pos hx']; exact hx'.choose_spec

def def_congr.{w} {k : ℕ} {P Q : ∀ (N : Type w) [L.Structure N], (Fin k → N) → Prop}
    (hP : IsDefBy.{w} P) (h : ∀ (N : Type w) [L.Structure N] (xs : Fin k → N), P N xs ↔ Q N xs) :
    IsDefBy.{w} Q :=
  ⟨hP.fml, fun N _ xs => (hP.spec N xs).trans (h N xs)⟩

def sepRep.{w} (k : ℕ) (φ : L.BoundedFormula Empty (k + 1)) :
    IsDefBy.{w} (k := k + 1) (fun N _ xs =>
      ∃ b : N, ∀ x : N, IsMem N x b ↔
        IsMem N x (xs (Fin.last k)) ∧ φ.Realize Empty.elim (Fin.snoc (Fin.init xs) x)) :=
  let g : Fin (k + 1) → Fin (k + 3) :=
    Fin.lastCases (Fin.last (k + 2)) (fun i => i.castSucc.castSucc.castSucc)
  let sub1 : IsDefBy.{w} (k := k + 3) (fun _ _ xs =>
      φ.Realize Empty.elim (Fin.snoc (fun i : Fin k => xs i.castSucc.castSucc.castSucc)
        (xs (Fin.last (k + 2))))) :=
    ⟨reindex g φ, fun _ _ xs => (realize_reindex g φ xs).trans
      (iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i =>
        Fin.lastCases (by simp [g]) (fun j => by simp [g]) i)))⟩
  def_congr
    (def_ex (def_all (def_iff (def_mem (Fin.last (k + 2)) (Fin.last (k + 1)).castSucc)
      (def_and (def_mem (Fin.last (k + 2)) (Fin.last k).castSucc.castSucc) sub1))))
    (fun _ _ xs => by simp; rfl)

def sub2Rep.{w} {k n : ℕ} (φ : L.BoundedFormula Empty (k + 2))
    (base : Fin k → Fin n) (ix iy : Fin n) :
    IsDefBy.{w} (k := n) (fun _ _ xs =>
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc (xs ∘ base) (xs ix)) (xs iy))) :=
  let g : Fin (k + 2) → Fin n := Fin.lastCases iy (Fin.lastCases ix base)
  ⟨reindex g φ, fun _ _ xs => (realize_reindex g φ xs).trans
    (iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i =>
      Fin.lastCases (by simp [g]) (fun j => by
        simp only [Fin.snoc_castSucc]
        exact Fin.lastCases (by simp [g]) (fun l => by simp [g]) j) i)))⟩

def repRep.{w} (k : ℕ) (φ : L.BoundedFormula Empty (k + 2)) :
    IsDefBy.{w} (k := k + 1) (fun N _ xs =>
      (∀ x : N, IsMem N x (xs (Fin.last k)) → ∀ y₁ y₂ : N,
        φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.init xs) x) y₁) →
        φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.init xs) x) y₂) → y₁ = y₂) →
      ∃ b : N, ∀ y : N, IsMem N y b ↔
        ∃ x : N, IsMem N x (xs (Fin.last k)) ∧
          φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.init xs) x) y)) :=
  def_congr
    (def_imp
      (def_all (def_imp (def_mem (Fin.last (k + 1)) (Fin.last k).castSucc)
        (def_all (def_all (def_imp
          (sub2Rep.{w} φ (fun i => i.castSucc.castSucc.castSucc.castSucc)
            (Fin.last (k + 1)).castSucc.castSucc (Fin.last (k + 2)).castSucc)
          (def_imp
            (sub2Rep.{w} φ (fun i => i.castSucc.castSucc.castSucc.castSucc)
              (Fin.last (k + 1)).castSucc.castSucc (Fin.last (k + 3)))
            (def_eq (Fin.last (k + 2)).castSucc (Fin.last (k + 3)))))))))
      (def_ex (def_all (def_iff
        (def_mem (Fin.last (k + 2)) (Fin.last (k + 1)).castSucc)
        (def_ex (def_and
          (def_mem (Fin.last (k + 3)) (Fin.last k).castSucc.castSucc.castSucc)
          (sub2Rep.{w} φ (fun i => i.castSucc.castSucc.castSucc.castSucc)
            (Fin.last (k + 3)) (Fin.last (k + 2)).castSucc)))))))
    (fun _ _ xs => by
      have h1 : ∀ (a b c : _),
          ((Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) ∘
            fun i : Fin k => i.castSucc.castSucc.castSucc.castSucc) = Fin.init xs := by
        intro a b c; funext i; simp [Fin.init]
      simp [h1])

lemma realize_alls0 {N : Type*} [L.Structure N] {m : ℕ} (ψ : L.BoundedFormula Empty m) :
    N ⊨ ψ.alls ↔ ∀ xs : Fin m → N, ψ.Realize Empty.elim xs := by
  rw [Sentence.Realize, BoundedFormula.realize_alls, empty_default]

lemma modelsZFGC_of_elemEquiv {M : Type 0} [L.Structure M]
    (heq : ∀ σ : L.Sentence, V0 ⊨ σ ↔ M ⊨ σ) : ModelsZFGlobalChoice M := by
  have h := v0_modelsZFGC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact transfer0 (def_all (def_all (def_imp
      (def_all (def_iff (def_mem 2 0) (def_mem 2 1))) (def_eq 0 1)))) (def_all (def_all (def_imp
      (def_all (def_iff (def_mem 2 0) (def_mem 2 1))) (def_eq 0 1)))) rfl heq h.1
  · exact transfer0 (def_ex def_empty) (def_ex def_empty) rfl heq h.2.1
  · exact transfer0 (def_all (def_all (def_ex (def_app3 def_upair 2 0 1))))
      (def_all (def_all (def_ex (def_app3 def_upair 2 0 1)))) rfl heq h.2.2.1
  · exact transfer0 (def_all (def_ex (def_all (def_iff (def_mem 2 1)
      (def_ex (def_and (def_mem 3 0) (def_mem 2 3))))))) (def_all (def_ex (def_all (def_iff
      (def_mem 2 1) (def_ex (def_and (def_mem 3 0) (def_mem 2 3))))))) rfl heq h.2.2.2.1
  · exact transfer0 (def_all (def_ex (def_all (def_iff (def_mem 2 1)
      (def_app2 def_subset 2 0))))) (def_all (def_ex (def_all (def_iff (def_mem 2 1)
      (def_app2 def_subset 2 0))))) rfl heq h.2.2.2.2.1
  · exact transfer0 (def_ex (def_and (def_ex (def_and (def_app1 def_empty 1) (def_mem 1 0)))
      (def_all (def_imp (def_mem 1 0)
        (def_ex (def_and (def_app2 def_succ 2 1) (def_mem 2 0)))))))
      (def_ex (def_and (def_ex (def_and (def_app1 def_empty 1) (def_mem 1 0)))
      (def_all (def_imp (def_mem 1 0)
        (def_ex (def_and (def_app2 def_succ 2 1) (def_mem 2 0))))))) rfl heq h.2.2.2.2.2.1
  · exact transfer0 (def_all (def_imp (def_ex (def_mem 1 0))
      (def_ex (def_and (def_mem 1 0)
        (def_all (def_not (def_and (def_mem 2 1) (def_mem 2 0))))))))
      (def_all (def_imp (def_ex (def_mem 1 0))
      (def_ex (def_and (def_mem 1 0)
        (def_all (def_not (def_and (def_mem 2 1) (def_mem 2 0)))))))) rfl heq h.2.2.2.2.2.2.1
  · intro k φ p a
    have hcl : M ⊨ (sepRep.{0} k φ).fml.alls :=
      (heq (sepRep.{1} k φ).fml.alls).mp ((realize_alls0 _).mpr fun xs =>
        (sepRep.{1} k φ).spec V0 xs |>.mpr (h.2.2.2.2.2.2.2.1 k φ (Fin.init xs) (xs (Fin.last k))))
    have hinst := ((sepRep.{0} k φ).spec M (Fin.snoc p a)).mp
      ((realize_alls0 _).mp hcl (Fin.snoc p a))
    simpa [Fin.init_snoc, Fin.snoc_last] using hinst
  · intro k φ p a
    have hcl : M ⊨ (repRep.{0} k φ).fml.alls :=
      (heq (repRep.{1} k φ).fml.alls).mp ((realize_alls0 _).mpr fun xs =>
        (repRep.{1} k φ).spec V0 xs |>.mpr
          (h.2.2.2.2.2.2.2.2.1 k φ (Fin.init xs) (xs (Fin.last k))))
    have hinst := ((repRep.{0} k φ).spec M (Fin.snoc p a)).mp
      ((realize_alls0 _).mp hcl (Fin.snoc p a))
    simpa [Fin.init_snoc, Fin.snoc_last] using hinst
  · exact transfer0 (def_all (def_imp (def_ex (def_mem 1 0)) (def_choiceMem 0)))
      (def_all (def_imp (def_ex (def_mem 1 0)) (def_choiceMem 0))) rfl heq h.2.2.2.2.2.2.2.2.2

/-! ### Part 3: Self-cofinal complete 1-type over `V0` via clubs in `ordOmega1` -/

noncomputable def ordOmega1 : Ordinal.{0} := (ℵ₁ : Cardinal.{0}).ord

lemma iSup_lt_ordOmega1 (f : ℕ → Ordinal.{0}) (hf : ∀ n, f n < ordOmega1) :
    (⨆ n, f n) < ordOmega1 := by
  refine Ordinal.iSup_lt_of_lt_cof ?_ hf
  rw [ordOmega1, Cardinal.isRegular_aleph_one.cof_ord, Cardinal.mk_nat]
  exact Cardinal.aleph0_lt_aleph_one

def IsClub (C : Set Ordinal.{0}) : Prop :=
  (∀ o ∈ C, o < ordOmega1) ∧
  (∀ η < ordOmega1, ∃ o ∈ C, η < o) ∧
  (∀ f : ℕ → Ordinal.{0}, StrictMono f → (∀ n, f n ∈ C) → (⨆ n, f n) ∈ C)

lemma isClub_lim : IsClub {o | o < ordOmega1 ∧ Order.IsSuccLimit o} := by
  have h1_lt : ∀ η < ordOmega1, η + 1 < ordOmega1 := fun η hη => by
    have hηc : η.card < ℵ₁ := Cardinal.lt_ord.mp hη
    have hle : η.card ≤ ℵ₀ := Order.le_of_lt_succ (by simpa [Cardinal.succ_aleph0] using hηc)
    apply Cardinal.lt_ord.mpr
    rw [Ordinal.card_add_one]
    exact lt_of_le_of_lt (by calc η.card + 1 ≤ ℵ₀ + 1 := add_le_add hle le_rfl
      _ = ℵ₀ := by simp) Cardinal.aleph0_lt_aleph_one
  have mk_lim : ∀ (f : ℕ → Ordinal.{0}), StrictMono f → Order.IsSuccLimit (⨆ n, f n) := by
    intro f hf
    refine ⟨fun hmin => not_lt_of_ge (hmin (Ordinal.le_iSup f 0))
      (lt_of_lt_of_le (hf Nat.zero_lt_one) (Ordinal.le_iSup f 1)), fun a ha => ?_⟩
    obtain ⟨n, hna⟩ := Ordinal.lt_iSup_iff.mp ha.lt
    exact ha.2 (lt_trans hna (hf (Nat.lt_succ_self n)))
      (lt_of_lt_of_le (hf (Nat.lt_succ_self (n + 1))) (Ordinal.le_iSup f (n + 2)))
  refine ⟨fun _ h => h.1, ?_, fun f hf hC => ⟨iSup_lt_ordOmega1 f (fun n => (hC n).1), mk_lim f hf⟩⟩
  intro η hη
  let f : ℕ → Ordinal.{0} := fun n => Nat.rec (η + 1) (fun _ a => a + 1) n
  have hflt : ∀ n, f n < ordOmega1 := fun n => by
    induction n with
    | zero => exact h1_lt η hη
    | succ _ ih => exact h1_lt _ ih
  have hfmono : StrictMono f := strictMono_nat_of_lt_succ fun n => Order.lt_succ (f n)
  exact ⟨⨆ n, f n, ⟨iSup_lt_ordOmega1 f hflt, mk_lim f hfmono⟩,
    lt_of_lt_of_le (Order.lt_succ η) (Ordinal.le_iSup f 0)⟩

lemma isClub_inter {C₁ C₂ : Set Ordinal.{0}} (h₁ : IsClub C₁) (h₂ : IsClub C₂) :
    IsClub (C₁ ∩ C₂) := by
  refine ⟨fun o ho => h₁.1 o ho.1, ?_, fun f hf hC =>
    ⟨h₁.2.2 f hf (fun n => (hC n).1), h₂.2.2 f hf (fun n => (hC n).2)⟩⟩
  intro η hη
  have step : ∀ a < ordOmega1, ∃ p : Ordinal.{0} × Ordinal.{0},
      p.1 ∈ C₁ ∧ p.2 ∈ C₂ ∧ a < p.1 ∧ p.1 < p.2 := fun a ha => by
    obtain ⟨b, hb, hab⟩ := h₁.2.1 a ha
    obtain ⟨c, hc, hbc⟩ := h₂.2.1 b (h₁.1 b hb)
    exact ⟨(b, c), hb, hc, hab, hbc⟩
  let seq : ℕ → {p : Ordinal.{0} × Ordinal.{0} // p.1 ∈ C₁ ∧ p.2 ∈ C₂ ∧ η < p.1 ∧ p.1 < p.2} :=
    fun n => Nat.rec
      (let h := step η hη; ⟨h.choose, h.choose_spec⟩)
      (fun _ prev =>
        let h := step prev.1.2 (h₂.1 _ prev.2.2.1)
        ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1,
          lt_trans prev.2.2.2.1 (lt_trans prev.2.2.2.2 h.choose_spec.2.2.1),
          h.choose_spec.2.2.2⟩) n
  let f₁ : ℕ → Ordinal.{0} := fun n => (seq n).1.1
  let f₂ : ℕ → Ordinal.{0} := fun n => (seq n).1.2
  have hf₁₂ : ∀ n, f₁ n < f₂ n := fun n => (seq n).2.2.2.2
  have hf₂₁ : ∀ n, f₂ n < f₁ (n + 1) := fun n =>
    (step (seq n).1.2 (h₂.1 _ (seq n).2.2.1)).choose_spec.2.2.1
  have hm₁ : StrictMono f₁ := strictMono_nat_of_lt_succ fun n => lt_trans (hf₁₂ n) (hf₂₁ n)
  have hm₂ : StrictMono f₂ := strictMono_nat_of_lt_succ fun n => lt_trans (hf₂₁ n) (hf₁₂ (n + 1))
  have heq : (⨆ n, f₁ n) = (⨆ n, f₂ n) := le_antisymm
    (ciSup_le fun n => le_trans (le_of_lt (hf₁₂ n)) (Ordinal.le_iSup f₂ n))
    (ciSup_le fun n => le_trans (le_of_lt (hf₂₁ n)) (Ordinal.le_iSup f₁ (n + 1)))
  refine ⟨⨆ n, f₁ n, ⟨h₁.2.2 f₁ hm₁ (fun n => (seq n).2.1),
    heq ▸ h₂.2.2 f₂ hm₂ (fun n => (seq n).2.2.1)⟩,
    lt_of_lt_of_le (seq 0).2.2.2.1 (Ordinal.le_iSup f₁ 0)⟩

lemma isClub_avoid_isolated (A : Set Ordinal.{0}) :
    ∃ C : Set Ordinal.{0}, IsClub C ∧
      ∀ o ∈ C, o ∈ A → ∀ ξ < o, ∃ w ∈ A, ξ < w ∧ w < o := by
  by_cases hbdd : ∃ η < ordOmega1, ∀ w ∈ A, w < ordOmega1 → w ≤ η
  · rcases hbdd with ⟨η, hη, hle⟩
    refine ⟨{o | o < ordOmega1 ∧ η < o}, ⟨fun _ h => h.1, ?_, ?_⟩, ?_⟩
    · intro β hβ
      have hm : max η β < ordOmega1 := max_lt hη hβ
      obtain ⟨o, ho, hmo⟩ := isClub_lim.2.1 _ hm
      exact ⟨o, ⟨ho.1, lt_of_le_of_lt (le_max_left _ _) hmo⟩,
        lt_of_le_of_lt (le_max_right _ _) hmo⟩
    · intro f _ hC
      exact ⟨iSup_lt_ordOmega1 f (fun n => (hC n).1), lt_of_lt_of_le (hC 0).2 (Ordinal.le_iSup f 0)⟩
    · intro o ho hoA
      exact absurd (hle o hoA ho.1) (not_le_of_gt ho.2)
  · have hunb : ∀ η < ordOmega1, ∃ w ∈ A, w < ordOmega1 ∧ η < w := by
      intro η hη; by_contra h
      exact hbdd ⟨η, hη, fun w hwA hw1 => le_of_not_gt fun hgt => h ⟨w, hwA, hw1, hgt⟩⟩
    refine ⟨{o | o < ordOmega1 ∧ ∀ ξ < o, ∃ w ∈ A, ξ < w ∧ w < o},
      ⟨fun _ h => h.1, ?_, ?_⟩, fun o ho _ => ho.2⟩
    · intro η hη
      let seq : ℕ → {w : Ordinal.{0} // w ∈ A ∧ w < ordOmega1} := fun n =>
        Nat.rec (let h := hunb η hη; ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩)
          (fun _ prev =>
            let h := hunb prev.1 prev.2.2; ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩) n
      have hstep : ∀ n, (seq n).1 < (seq (n + 1)).1 := fun n =>
        (hunb (seq n).1 (seq n).2.2).choose_spec.2.2
      let f : ℕ → Ordinal.{0} := fun n => (seq n).1
      refine ⟨⨆ n, f n, ⟨iSup_lt_ordOmega1 f (fun n => (seq n).2.2), ?_⟩,
        lt_of_lt_of_le (hunb η hη).choose_spec.2.2 (Ordinal.le_iSup f 0)⟩
      intro ξ hξ
      obtain ⟨n, hxn⟩ := Ordinal.lt_iSup_iff.mp hξ
      exact ⟨f (n + 1), (seq (n + 1)).2.1, lt_trans hxn (hstep n),
        lt_of_lt_of_le (hstep (n + 1)) (Ordinal.le_iSup f (n + 2))⟩
    · intro f _ hC
      refine ⟨iSup_lt_ordOmega1 f (fun n => (hC n).1), fun ξ hξ => ?_⟩
      obtain ⟨n, hxn⟩ := Ordinal.lt_iSup_iff.mp hξ
      obtain ⟨w, hwA, hxw, hwf⟩ := (hC n).2 ξ hxn
      exact ⟨w, hwA, hxw, lt_of_lt_of_le hwf (Ordinal.le_iSup f n)⟩

abbrev Fml1 : Type := L.BoundedFormula Empty 1

def holds1 (M : Type*) [L.Structure M] (φ : Fml1) (x : M) : Prop :=
  φ.Realize Empty.elim ![x]

/-- `denseFml φ` states `∀ ξ ∈ v, ∃ w ∈ v, ξ ∈ w ∧ φ(w)`. -/
def denseFml (φ : Fml1) : Fml1 :=
  (fImp_aux φ)
  where fImp_aux (ψ : Fml1) : Fml1 :=
    ((fMem 1 0).imp (((fMem 2 0) ⊓ ((fMem 1 2) ⊓ reindex ![2] ψ)).ex)).all

lemma holds1_denseFml {M : Type*} [L.Structure M] (φ : Fml1) (x : M) :
    holds1 M (denseFml φ) x ↔
      ∀ ξ : M, IsMem M ξ x → ∃ w : M, IsMem M w x ∧ IsMem M ξ w ∧ holds1 M φ w := by
  simp only [holds1, denseFml, denseFml.fImp_aux, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_fMem, realize_reindex]
  refine forall_congr' fun ξ => imp_congr (by simp) (exists_congr fun w => ?_)
  let t : Fin 3 → M := Fin.snoc (Fin.snoc ![x] ξ) w
  have ht0 : t 0 = x := rfl
  have ht1 : t 1 = ξ := rfl
  have ht2 : t 2 = w := rfl
  have h1 : IsMem M (t 2) (t 0) ↔ IsMem M w x := by rw [ht2, ht0]
  have h2 : IsMem M (t 1) (t 2) ↔ IsMem M ξ w := by rw [ht1, ht2]
  have h3 : φ.Realize Empty.elim (t ∘ ![2]) ↔ φ.Realize Empty.elim ![w] :=
    iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i => by fin_cases i; exact ht2))
  exact and_congr h1 (and_congr h2 h3)

def IsStat1 (φ : Fml1) : Prop :=
  ∀ C : Set Ordinal.{0}, IsClub C → ∃ o ∈ C, holds1 V0 φ o.toZFSet

def FinSat1 (S : Set Fml1) : Prop :=
  ∀ F : Finset Fml1, (F : Set Fml1) ⊆ S → ∃ x : V0, ∀ φ ∈ F, holds1 V0 φ x

def fmlCntLim : Fml1 := def_cntLim.{0}.fml

lemma holds1_fmlCntLim0 (M : Type 0) [L.Structure M] (x : M) :
    holds1 M fmlCntLim x ↔ IsCountableLimitOrdinal M x :=
  def_cntLim.{0}.spec M ![x]

lemma holds1_fmlCntLim1 (M : Type 1) [L.Structure M] (x : M) :
    holds1 M fmlCntLim x ↔ IsCountableLimitOrdinal M x :=
  def_cntLim.{1}.spec M ![x]

lemma exists_selfCofinal_type :
    ∃ p : Set Fml1,
      fmlCntLim ∈ p ∧
      FinSat1 p ∧
      (∀ φ : Fml1, φ ∈ p ∨ φ.not ∈ p) ∧
      (∀ φ ψ : Fml1, φ ∈ p → ψ ∈ p → φ ⊓ ψ ∈ p) ∧
      (∀ φ : Fml1, φ ∈ p → denseFml φ ∈ p) := by
  let S₀ : Set Fml1 := insert fmlCntLim {ψ | ∃ φ : Fml1, ¬ IsStat1 φ ∧ ψ = φ.not}
  have hClub_of_mem : ∀ ψ ∈ S₀, ∃ C : Set Ordinal.{0}, IsClub C ∧
      ∀ o ∈ C, holds1 V0 ψ o.toZFSet := by
    rintro ψ (rfl | ⟨φ, hnstat, rfl⟩)
    · exact ⟨_, isClub_lim, fun o ho =>
        (holds1_fmlCntLim1 V0 _).mpr (v0_cntLim_of_lt_omega1 ho.2 ho.1)⟩
    · simp only [IsStat1, not_forall, not_exists, not_and] at hnstat
      rcases hnstat with ⟨C, hC, hno⟩
      exact ⟨C, hC, fun o ho => hno o ho⟩
  have hS₀ : FinSat1 S₀ := by
    intro F hF
    have hclub : ∃ C : Set Ordinal.{0}, IsClub C ∧ ∀ o ∈ C, ∀ ψ ∈ F, holds1 V0 ψ o.toZFSet := by
      induction F using Finset.induction_on with
      | empty => exact ⟨_, isClub_lim, by simp⟩
      | @insert ψ F _ ih =>
        obtain ⟨C₁, hC₁, h₁⟩ := hClub_of_mem ψ (hF (Finset.mem_insert_self ψ F))
        obtain ⟨C₂, hC₂, h₂⟩ := ih (Set.Subset.trans (by simp) hF)
        refine ⟨C₁ ∩ C₂, isClub_inter hC₁ hC₂, fun o ho χ hχ => ?_⟩
        rcases Finset.mem_insert.mp hχ with rfl | hχF
        · exact h₁ o ho.1
        · exact h₂ o ho.2 χ hχF
    obtain ⟨C, hC, hall⟩ := hclub
    have h0lt : (0 : Ordinal.{0}) < ordOmega1 :=
      Cardinal.ord_pos.mpr (lt_trans Cardinal.aleph0_pos Cardinal.aleph0_lt_aleph_one)
    obtain ⟨o, ho, _⟩ := hC.2.1 0 h0lt
    exact ⟨o.toZFSet, hall o ho⟩
  let Coll : Set (Set Fml1) := {S | S₀ ⊆ S ∧ FinSat1 S}
  obtain ⟨p, hp_coll, hp_max⟩ := zorn_subset_nonempty Coll
    (fun c hc hchain ⟨s₀, hs₀⟩ => by
      refine ⟨⋃₀ c, ⟨Set.Subset.trans (hc hs₀).1 (Set.subset_sUnion_of_mem hs₀), ?_⟩,
        fun s hs => Set.subset_sUnion_of_mem hs⟩
      intro F hF
      have hmem : ∃ s ∈ c, (F : Set Fml1) ⊆ s := by
        induction F using Finset.induction_on with
        | empty => exact ⟨s₀, hs₀, by simp⟩
        | @insert ψ F _ ih =>
          obtain ⟨s₁, hs₁, h₁⟩ := hF (Finset.mem_insert_self ψ F)
          obtain ⟨s₂, hs₂, h₂⟩ := ih (Set.Subset.trans (by simp) hF)
          rcases hchain.total hs₁ hs₂ with h12 | h21
          · exact ⟨s₂, hs₂, fun χ hχ => by
              rcases Finset.mem_insert.mp hχ with rfl | h'
              · exact h12 h₁
              · exact h₂ h'⟩
          · exact ⟨s₁, hs₁, fun χ hχ => by
              rcases Finset.mem_insert.mp hχ with rfl | h'
              · exact h₁
              · exact h21 (h₂ h')⟩
      rcases hmem with ⟨s, hsc, hFs⟩
      exact (hc hsc).2 F hFs)
    S₀ ⟨Set.Subset.rfl, hS₀⟩
  have hS₀p : S₀ ⊆ p := hp_max.prop.1
  have hp_sat : FinSat1 p := hp_max.prop.2
  have hp_max' : ∀ S, S ∈ Coll → p ⊆ S → S = p := fun S hS hpS => (hp_max.eq_of_subset hS hpS).symm
  have hnot_both : ∀ φ : Fml1, ¬ (φ ∈ p ∧ φ.not ∈ p) := by
    rintro φ ⟨h1, h2⟩
    obtain ⟨x, hx⟩ := hp_sat {φ, φ.not} (by
      intro χ hχ; rcases Finset.mem_insert.mp hχ with rfl | h'
      · exact h1
      · exact Finset.mem_singleton.mp h' ▸ h2)
    exact hx φ.not (by simp) (hx φ (by simp))
  have hcomp : ∀ φ : Fml1, φ ∈ p ∨ φ.not ∈ p := by
    intro φ
    by_contra h
    push Not at h
    have h1 : ¬ FinSat1 (insert φ p) := fun hs =>
      h.1 ((hp_max' _ ⟨Set.Subset.trans hS₀p (Set.subset_insert _ _), hs⟩
        (Set.subset_insert _ _)) ▸ Set.mem_insert φ p)
    have h2 : ¬ FinSat1 (insert φ.not p) := fun hs =>
      h.2 ((hp_max' _ ⟨Set.Subset.trans hS₀p (Set.subset_insert _ _), hs⟩
        (Set.subset_insert _ _)) ▸ Set.mem_insert φ.not p)
    simp only [FinSat1, not_forall, not_exists] at h1 h2
    rcases h1 with ⟨F₁, hF₁, hn₁⟩
    rcases h2 with ⟨F₂, hF₂, hn₂⟩
    let G : Finset Fml1 := F₁.erase φ ∪ F₂.erase φ.not
    have hGp : (G : Set Fml1) ⊆ p := by
      intro χ hχ
      rcases Finset.mem_union.mp hχ with h' | h'
      · have hm : χ ∈ insert φ p := hF₁ (Finset.mem_of_mem_erase h')
        exact Or.resolve_left hm (Finset.ne_of_mem_erase h')
      · have hm : χ ∈ insert φ.not p := hF₂ (Finset.mem_of_mem_erase h')
        exact Or.resolve_left hm (Finset.ne_of_mem_erase h')
    obtain ⟨x, hx⟩ := hp_sat G hGp
    by_cases hφx : holds1 V0 φ x
    · rcases hn₁ x with ⟨χ, hχ, hnot⟩
      refine hnot ?_
      by_cases he : χ = φ
      · exact he ▸ hφx
      · exact hx χ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨he, hχ⟩))
    · rcases hn₂ x with ⟨χ, hχ, hnot⟩
      refine hnot ?_
      by_cases he : χ = φ.not
      · exact he ▸ hφx
      · exact hx χ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨he, hχ⟩))
  have hinf : ∀ φ ψ : Fml1, φ ∈ p → ψ ∈ p → φ ⊓ ψ ∈ p := by
    intro φ ψ hφ hψ
    refine (hcomp (φ ⊓ ψ)).resolve_right fun hn => ?_
    obtain ⟨x, hx⟩ := hp_sat {φ, ψ, (φ ⊓ ψ).not} (by
      intro χ hχ
      rcases Finset.mem_insert.mp hχ with rfl | h1
      · exact hφ
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact hψ
        · exact Finset.mem_singleton.mp h2 ▸ hn)
    have hboth : holds1 V0 (φ ⊓ ψ) x :=
      BoundedFormula.realize_inf.mpr ⟨hx φ (by simp), hx ψ (by simp)⟩
    exact hx (φ ⊓ ψ).not (by simp) hboth
  refine ⟨p, hS₀p (Set.mem_insert _ _), hp_sat, hcomp, hinf, ?_⟩
  intro φ hφ
  refine (hcomp (denseFml φ)).resolve_right fun hnd => ?_
  let bad : Fml1 := φ ⊓ (denseFml φ).not
  have hbad_p : bad ∈ p := hinf φ (denseFml φ).not hφ hnd
  have hnstat : ¬ IsStat1 bad := by
    obtain ⟨C, hC, havoid⟩ := isClub_avoid_isolated {o | holds1 V0 φ o.toZFSet}
    intro hst
    obtain ⟨o, hoC, hobad⟩ := hst C hC
    rcases BoundedFormula.realize_inf.mp hobad with ⟨hoφ, hond⟩
    refine hond ((holds1_denseFml φ o.toZFSet).mpr fun ξ hξ => ?_)
    rcases Ordinal.mem_toZFSet_iff.mp hξ with ⟨a, ha, rfl⟩
    obtain ⟨w, hwφ, haw, hwo⟩ := havoid o hoC hoφ a ha
    exact ⟨w.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hwo,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr haw, hwφ⟩
  have hnot_p : bad.not ∈ p := hS₀p (Set.mem_insert_of_mem _ ⟨bad, hnstat, rfl⟩)
  exact hnot_both bad ⟨hbad_p, hnot_p⟩

/-! ### Part 4: Countable homogeneous elementary chain and Cantor back-and-forth -/

/-- General countable realization lemma via Compactness + Downward Löwenheim–Skolem. -/
lemma exists_countable_realization {ι : Type} [Countable ι] (Γ : Set (L.Formula ι))
    (hfin : ∀ F : Finset (L.Formula ι), (F : Set (L.Formula ι)) ⊆ Γ →
      ∃ (w : Bool), if w then
        ∃ (v : ι → V0), ∀ ψ ∈ F, ψ.Realize v
      else
        ∃ (N : Type) (_ : Nonempty N) (_ : L.Structure N) (v : ι → N), ∀ ψ ∈ F, ψ.Realize v) :
    ∃ (K : Type) (_ : Countable K) (_ : Nonempty K) (_ : L.Structure K) (v : ι → K),
      ∀ ψ ∈ Γ, ψ.Realize v := by
  let Θ : L[[ι]].Theory := Formula.equivSentence '' Γ
  have hfs : Θ.IsFinitelySatisfiable := by
    intro T₀ hT₀
    have hsub : ∀ σ ∈ T₀, Formula.equivSentence.symm σ ∈ Γ := fun σ hσ => by
      rcases hT₀ hσ with ⟨ψ, hψ, rfl⟩; simpa using hψ
    let sym : L[[ι]].Sentence → L.Formula ι := fun σ => Formula.equivSentence.symm σ
    let F : Finset (L.Formula ι) := T₀.image sym
    have hFG : (F : Set (L.Formula ι)) ⊆ Γ := fun ψ hψ => by
      rcases Finset.mem_image.mp hψ with ⟨σ, hσ, rfl⟩; exact hsub σ hσ
    rcases hfin F hFG with ⟨_ | _, hw⟩
    · rcases hw with ⟨N, hne, hstr, v, hv⟩
      have : Nonempty N := hne
      let _ : L.Structure N := hstr
      let _ : (constantsOn ι).Structure N := constantsOn.structure v
      have hmod : N ⊨ (T₀ : L[[ι]].Theory) := ⟨fun σ hσ =>
        (Formula.realize_equivSentence_symm_con N σ).mp
          (hv (sym σ) (Finset.mem_image.mpr ⟨σ, hσ, rfl⟩))⟩
      exact Theory.Model.isSatisfiable N
    · rcases hw with ⟨v, hv⟩
      have : Nonempty V0 := ⟨∅⟩
      let _ : (constantsOn ι).Structure V0 := constantsOn.structure v
      have hmod : V0 ⊨ (T₀ : L[[ι]].Theory) := ⟨fun σ hσ =>
        (Formula.realize_equivSentence_symm_con V0 σ).mp
          (hv (sym σ) (Finset.mem_image.mpr ⟨σ, hσ, rfl⟩))⟩
      exact Theory.Model.isSatisfiable V0
  obtain ⟨N₀⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hfs
  have hLcard : L[[ι]].card ≤ ℵ₀ := by
    have hFn : Countable (Σ n, L[[ι]].Functions n) := by
      have h1 : ∀ n, Countable (L.Functions n) := fun n =>
        Function.Injective.countable (f := fun _ => (0 : ℕ)) (fun a b _ => by cases a; cases b; rfl)
      have h2 : ∀ n, Countable ((constantsOn ι).Functions n) := fun n => by
        cases n <;> dsimp [constantsOn] <;> infer_instance
      have h3 : ∀ n, Countable (L[[ι]].Functions n) := fun n =>
        @instCountableSum _ _ (h1 n) (h2 n)
      exact @instCountableSigma _ _ _ h3
    have hRl : Countable (Σ n, L[[ι]].Relations n) := by
      have h1 : ∀ n, Countable (L.Relations n) := fun n =>
        Function.Injective.countable (f := fun _ => (0 : ℕ)) (fun a b _ => by cases a; cases b; rfl)
      have h2 : ∀ n, Countable ((constantsOn ι).Relations n) := fun _ => by
        dsimp [constantsOn]; infer_instance
      have h3 : ∀ n, Countable (L[[ι]].Relations n) := fun n =>
        @instCountableSum _ _ (h1 n) (h2 n)
      exact @instCountableSigma _ _ _ h3
    have : Countable L[[ι]].Symbols := @instCountableSum _ _ hFn hRl
    exact Cardinal.mk_le_aleph0
  have extract : ∀ (K : Type) [Countable K] [Nonempty K] [L[[ι]].Structure K], K ⊨ Θ →
      ∃ (K' : Type) (_ : Countable K') (_ : Nonempty K') (_ : L.Structure K') (v : ι → K'),
        ∀ ψ ∈ Γ, ψ.Realize v := by
    intro K hcnt hne hstrK hmodK
    let strL : L.Structure K := (L.lhomWithConstants ι).reduct K
    have : @LHom.IsExpansionOn L L[[ι]] (L.lhomWithConstants ι) K strL hstrK :=
      LHom.isExpansionOn_reduct (L.lhomWithConstants ι) K
    refine ⟨K, hcnt, hne, strL, fun i => (L.con i : K), fun ψ hψ => ?_⟩
    have hσ : (Formula.equivSentence ψ).Realize K :=
      Theory.realize_sentence_of_mem Θ ⟨ψ, hψ, rfl⟩
    exact (@Formula.realize_equivSentence L K strL ι hstrK this ψ).mp hσ
  by_cases hfinN : Finite N₀
  · have : Countable N₀ := Finite.to_countable
    exact extract N₀ N₀.is_model
  · have : Infinite N₀ := not_finite_iff_infinite.mp hfinN
    obtain ⟨K, ⟨eK⟩, hKcard⟩ := exists_elementaryEmbedding_card_eq_of_le L[[ι]] N₀
      (ℵ₀ : Cardinal.{0}) le_rfl (by simpa using hLcard) (by simp [Cardinal.aleph0_le_mk])
    have hcnt : Countable K := Cardinal.mk_le_aleph0_iff.mp (le_of_eq hKcard)
    have hne : Nonempty K := Cardinal.mk_ne_zero_iff.mp (by rw [hKcard]; exact Cardinal.aleph0_ne_zero)
    have hmodK : K ⊨ Θ := (eK.theory_model_iff Θ).mpr N₀.is_model
    exact extract K hmodK

/-- Instantiate `φ : L.BoundedFormula Empty r` along `xs : Fin r → ι` as an `L.Formula ι`. -/
def bindTerm {ι : Type} {r l : ℕ} (xs : Fin r → ι) :
    L.Term (Empty ⊕ Fin (r + l)) → L.Term (ι ⊕ Fin l)
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr j) =>
    if h : j.1 < r then .var (Sum.inl (xs ⟨j.1, h⟩))
    else .var (Sum.inr ⟨j.1 - r, by omega⟩)
  | .func f ts => .func f (fun a => bindTerm xs (ts a))

lemma realize_bindTerm {M : Type*} [L.Structure M] {ι : Type} {r l : ℕ}
    (xs : Fin r → ι) (v : ι → M) (ys : Fin l → M) :
    ∀ t : L.Term (Empty ⊕ Fin (r + l)),
      (bindTerm xs t).realize (Sum.elim v ys) =
        t.realize (Sum.elim Empty.elim (Fin.append (v ∘ xs) ys))
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr j) => by
    have hval : (bindTerm xs (.var (Sum.inr j) : L.Term (Empty ⊕ Fin (r + l)))).realize
        (Sum.elim v ys) =
        (if h : j.1 < r then v (xs ⟨j.1, h⟩) else ys ⟨j.1 - r, by omega⟩) := by
      dsimp [bindTerm]; split_ifs <;> rfl
    rw [hval]
    split_ifs with h
    · have hj : j = Fin.castAdd l ⟨j.1, h⟩ := Fin.ext rfl
      have ha : Fin.append (v ∘ xs) ys j = v (xs ⟨j.1, h⟩) := by
        conv_lhs => rw [hj]
        exact Fin.append_left (v ∘ xs) ys ⟨j.1, h⟩
      exact ha.symm
    · have hj : j = Fin.natAdd r ⟨j.1 - r, by omega⟩ := Fin.ext (by dsimp; omega)
      have ha : Fin.append (v ∘ xs) ys j = ys ⟨j.1 - r, by omega⟩ := by
        conv_lhs => rw [hj]
        exact Fin.append_right (v ∘ xs) ys ⟨j.1 - r, by omega⟩
      exact ha.symm
  | .func f ts =>
    congrArg (Structure.funMap f) (funext fun a => realize_bindTerm xs v ys (ts a))

def bfSize : ∀ {n : ℕ}, L.BoundedFormula Empty n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ₁ φ₂ => bfSize φ₁ + bfSize φ₂ + 1
  | _, .all φ => bfSize φ + 1

@[simp] lemma bfSize_reindex : ∀ {k n : ℕ} (g : Fin k → Fin n) (φ : L.BoundedFormula Empty k),
    bfSize (reindex g φ) = bfSize φ
  | _, _, _, .falsum => rfl
  | _, _, _, .equal _ _ => rfl
  | _, _, _, .rel _ _ => rfl
  | _, _, g, .imp φ₁ φ₂ => by simp [reindex, bfSize, bfSize_reindex g φ₁, bfSize_reindex g φ₂]
  | _, _, g, .all φ => by simp [reindex, bfSize, bfSize_reindex (liftFin g) φ]

def bindBF {ι : Type} {r : ℕ} (xs : Fin r → ι) :
    ∀ {l : ℕ}, L.BoundedFormula Empty (r + l) → L.BoundedFormula ι l
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (bindTerm xs t₁) (bindTerm xs t₂)
  | _, .rel R ts => .rel R (fun a => bindTerm xs (ts a))
  | _, .imp φ₁ φ₂ => .imp (bindBF xs φ₁) (bindBF xs φ₂)
  | l, .all φ =>
    let g : Fin (r + l + 1) → Fin (r + (l + 1)) := fun j => ⟨j.1, by omega⟩
    .all (bindBF xs (reindex g φ))
termination_by _ φ => bfSize φ
decreasing_by all_goals simp [bfSize]; try omega

lemma realize_bindBF {M : Type*} [L.Structure M] {ι : Type} {r : ℕ}
    (xs : Fin r → ι) (v : ι → M) :
    ∀ {l : ℕ} (φ : L.BoundedFormula Empty (r + l)) (ys : Fin l → M),
      (bindBF xs φ).Realize v ys ↔ φ.Realize Empty.elim (Fin.append (v ∘ xs) ys)
  | _, .falsum, _ => by rw [bindBF]; rfl
  | _, .equal t₁ t₂, ys => by simp only [bindBF, BoundedFormula.Realize, realize_bindTerm]
  | _, .rel R ts, ys => by simp only [bindBF, BoundedFormula.Realize, realize_bindTerm]
  | _, .imp φ₁ φ₂, ys => by
    rw [bindBF]; exact imp_congr (realize_bindBF xs v φ₁ ys) (realize_bindBF xs v φ₂ ys)
  | l, .all φ, ys => by
    rw [bindBF]
    have ih := fun y : M => realize_bindBF xs v
      (reindex (fun j : Fin (r + l + 1) => (⟨j.1, by omega⟩ : Fin (r + (l + 1)))) φ)
      (Fin.snoc ys y)
    simp only [BoundedFormula.Realize, ih, realize_reindex]
    refine forall_congr' fun y => iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun j => ?_))
    by_cases h : j.1 < r + l
    · have hj : j = Fin.castSucc ⟨j.1, h⟩ := Fin.ext rfl
      rw [hj, Fin.snoc_castSucc]
      by_cases hr : j.1 < r
      · have h1 : (⟨j.1, by omega⟩ : Fin (r + (l + 1))) = Fin.castAdd (l + 1) ⟨j.1, hr⟩ := Fin.ext rfl
        have h2 : (⟨j.1, h⟩ : Fin (r + l)) = Fin.castAdd l ⟨j.1, hr⟩ := Fin.ext rfl
        change Fin.append (v ∘ xs) (Fin.snoc ys y) ⟨j.1, by omega⟩ = _
        rw [h1, h2, Fin.append_left, Fin.append_left]
      · have h1 : (⟨j.1, by omega⟩ : Fin (r + (l + 1))) =
            Fin.natAdd r (Fin.castSucc ⟨j.1 - r, by omega⟩) := Fin.ext (by dsimp; omega)
        have h2 : (⟨j.1, h⟩ : Fin (r + l)) = Fin.natAdd r ⟨j.1 - r, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        change Fin.append (v ∘ xs) (Fin.snoc ys y) ⟨j.1, by omega⟩ = _
        rw [h1, h2, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]
    · have hjeq : j.1 = r + l := by omega
      have hj : j = Fin.last (r + l) := Fin.ext hjeq
      have h1 : (⟨j.1, by omega⟩ : Fin (r + (l + 1))) = Fin.natAdd r (Fin.last l) :=
        Fin.ext (by dsimp; omega)
      change Fin.append (v ∘ xs) (Fin.snoc ys y) ⟨j.1, by omega⟩ = _
      rw [h1, hj, Fin.append_right, Fin.snoc_last, Fin.snoc_last]
termination_by _ φ _ => bfSize φ
decreasing_by all_goals simp [bfSize]; try omega

def bindFml {ι : Type} {r : ℕ} (φ : L.BoundedFormula Empty r) (xs : Fin r → ι) : L.Formula ι :=
  bindBF xs (l := 0) φ

lemma realize_bindFml {M : Type*} [L.Structure M] {ι : Type} {r : ℕ}
    (φ : L.BoundedFormula Empty r) (xs : Fin r → ι) (v : ι → M) :
    (bindFml φ xs).Realize v ↔ φ.Realize Empty.elim (v ∘ xs) := by
  simp only [bindFml, Formula.Realize, realize_bindBF]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i => ?_))
  have hi : i = Fin.castAdd 0 i := Fin.ext rfl
  conv_lhs => rw [hi]
  exact Fin.append_left (v ∘ xs) default i

def SameType (M : Type*) [L.Structure M] {r : ℕ} (a b : Fin r → M) : Prop :=
  ∀ φ : L.BoundedFormula Empty r, φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b

lemma sameType_symm {M : Type*} [L.Structure M] {r : ℕ} {a b : Fin r → M}
    (h : SameType M a b) : SameType M b a := fun φ => (h φ).symm

lemma relabel_formula_realize {P : Type*} [L.Structure P] {n : ℕ}
    (φ : L.Formula (Fin n)) (zs : Fin (n + 0) → P) :
    (BoundedFormula.relabel (g := fun i : Fin n => (Sum.inr i : Empty ⊕ Fin n)) φ).Realize
      Empty.elim zs ↔ φ.Realize (zs ∘ Fin.castAdd 0) := by
  rw [BoundedFormula.realize_relabel, Formula.Realize]
  have hv : (Sum.elim Empty.elim (zs ∘ Fin.castAdd 0) ∘
      (fun i : Fin n => (Sum.inr i : Empty ⊕ Fin n))) = (zs ∘ Fin.castAdd 0) := rfl
  have hw : (zs ∘ Fin.natAdd n) = (default : Fin 0 → P) := Subsingleton.elim _ _
  rw [hv, hw]

def elem_of_bf {M N : Type*} [L.Structure M] [L.Structure N] (g : M → N)
    (hg : ∀ {l : ℕ} (φ : L.BoundedFormula Empty l) (ys : Fin l → M),
      φ.Realize Empty.elim (g ∘ ys) ↔ φ.Realize Empty.elim ys) :
    M ↪ₑ[L] N where
  toFun := g
  map_formula' := by
    intro n φ xs
    let xs' : Fin (n + 0) → M := xs ∘ Fin.cast (Nat.add_zero n)
    exact (relabel_formula_realize φ (g ∘ xs')).symm.trans
      ((hg _ xs').trans (relabel_formula_realize φ xs'))

lemma sameType_map {M N : Type*} [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N)
    {r : ℕ} {a b : Fin r → M} : SameType N (e ∘ a) (e ∘ b) ↔ SameType M a b := by
  refine forall_congr' fun φ => ?_
  rw [elem_bf e φ a, elem_bf e φ b]

structure ChainNode (p : Set Fml1) where
  Carrier : Type
  instCnt : Countable Carrier
  instNe : Nonempty Carrier
  instStr : L.Structure Carrier
  alpha : Carrier
  helem : ∀ σ : L.Sentence, V0 ⊨ σ ↔ @Sentence.Realize L Carrier instStr σ
  halpha : ∀ φ ∈ p, @holds1 Carrier instStr φ alpha

instance (p : Set Fml1) (D : ChainNode p) : Countable D.Carrier := D.instCnt
instance (p : Set Fml1) (D : ChainNode p) : Nonempty D.Carrier := D.instNe
instance (p : Set Fml1) (D : ChainNode p) : L.Structure D.Carrier := D.instStr

lemma base_node (p : Set Fml1) (hsat : FinSat1 p) : Nonempty (ChainNode p) := by
  let Γ : Set (L.Formula Unit) :=
    {ψ | ∃ σ : L.Sentence, V0 ⊨ σ ∧ ψ = bindFml σ Fin.elim0} ∪
    {ψ | ∃ φ ∈ p, ψ = bindFml φ (fun _ => ())}
  obtain ⟨K, hcnt, hne, hstr, v, hv⟩ := exists_countable_realization Γ fun F hF => by

    have hmem : ∀ ψ ∈ F, (∃ σ : L.Sentence, V0 ⊨ σ ∧ ψ = bindFml σ Fin.elim0) ∨
        (∃ φ ∈ p, ψ = bindFml φ (fun _ => ())) := fun ψ hψ => hF hψ
    let pickP : L.Formula Unit → Option Fml1 := fun ψ =>
      if h : ∃ φ ∈ p, ψ = bindFml φ (fun _ => ()) then some h.choose else none
    let FP : Finset Fml1 := F.biUnion (fun ψ => match pickP ψ with | some φ => {φ} | none => ∅)
    have hFP : (FP : Set Fml1) ⊆ p := by
      intro φ hφ
      rcases Finset.mem_biUnion.mp hφ with ⟨ψ, _, hψφ⟩
      dsimp [pickP] at hψφ
      split_ifs at hψφ with hex
      · rw [Finset.mem_singleton.mp hψφ]; exact hex.choose_spec.1
      · simp at hψφ
    obtain ⟨x, hx⟩ := hsat FP hFP
    refine ⟨true, ⟨fun _ => x, fun ψ hψ => ?_⟩⟩
    by_cases hex : ∃ φ ∈ p, ψ = bindFml φ (fun _ => ())
    · have hφ : hex.choose ∈ FP := Finset.mem_biUnion.mpr ⟨ψ, hψ, by simp [pickP, dif_pos hex]⟩
      rw [hex.choose_spec.2, realize_bindFml]
      have hfn : ((fun _ : Unit => x) ∘ fun _ : Fin 1 => ()) = ![x] := by
        funext i; fin_cases i; rfl
      rw [hfn]; exact hx _ hφ
    · rcases (hmem ψ hψ).resolve_right hex with ⟨σ, hσ, rfl⟩
      rw [realize_bindFml]
      have hfn : ((fun _ : Unit => x) ∘ (Fin.elim0 : Fin 0 → Unit)) = Fin.elim0 :=
        funext fun i => i.elim0
      rw [hfn]; exact (sentence_iff σ).mp hσ
  let _ := hstr
  refine ⟨⟨K, hcnt, hne, hstr, v (), ?_, ?_⟩⟩
  · intro σ
    have hfn : (v ∘ (Fin.elim0 : Fin 0 → Unit)) = Fin.elim0 := funext fun i => i.elim0
    constructor
    · intro hσ
      have h1 := (realize_bindFml σ Fin.elim0 v).mp (hv _ (Or.inl ⟨σ, hσ, rfl⟩))
      rw [hfn] at h1; exact (sentence_iff σ).mpr h1
    · intro hσ
      by_contra hn
      have hns : V0 ⊨ σ.not := hn
      have h1 := (realize_bindFml σ.not Fin.elim0 v).mp (hv _ (Or.inl ⟨σ.not, hns, rfl⟩))
      rw [hfn] at h1; exact h1 ((sentence_iff σ).mp hσ)
  · intro φ hφ
    have := (realize_bindFml φ (fun _ => ()) v).mp (hv _ (Or.inr ⟨φ, hφ, rfl⟩))
    have hfn : (v ∘ fun _ : Fin 1 => ()) = ![v ()] := by funext i; fin_cases i; rfl
    rwa [hfn] at this

lemma step_node {p : Set Fml1}
    (hinf : ∀ φ ψ, φ ∈ p → ψ ∈ p → φ ⊓ ψ ∈ p)
    (hdense : ∀ φ, φ ∈ p → denseFml φ ∈ p)
    (hcomp : ∀ φ, φ ∈ p ∨ φ.not ∈ p)
    (D : ChainNode p) :
    ∃ (D' : ChainNode p) (e : D.Carrier ↪ₑ[L] D'.Carrier),
      e D.alpha = D'.alpha ∧
      (∀ ξ : D.Carrier, IsMem D.Carrier ξ D.alpha →
        ∃ w : D'.Carrier, IsMem D'.Carrier (e ξ) w ∧ IsMem D'.Carrier w D'.alpha ∧
          ∀ φ ∈ p, holds1 D'.Carrier φ w) ∧
      (∀ (r : ℕ) (a b : Fin r → D.Carrier) (c : D.Carrier), SameType D.Carrier a b →
        ∃ d : D'.Carrier, SameType D'.Carrier (Fin.snoc (e ∘ b) d) (Fin.snoc (e ∘ a) (e c))) := by
  let A : Type := {ξ : D.Carrier // IsMem D.Carrier ξ D.alpha}
  let B : Type := Σ (r : ℕ) (a b : Fin r → D.Carrier), {c : D.Carrier // SameType D.Carrier a b}
  let ι : Type := D.Carrier ⊕ (A ⊕ B)
  have : Countable A := inferInstance
  have : Countable B := inferInstance
  have : Countable ι := inferInstance
  let inD : D.Carrier → ι := Sum.inl
  let inA : A → ι := fun ξ => Sum.inr (Sum.inl ξ)
  let inB : B → ι := fun q => Sum.inr (Sum.inr q)
  let ΓD : Set (L.Formula ι) :=
    {ψ | ∃ (r : ℕ) (φ : L.BoundedFormula Empty r) (xs : Fin r → D.Carrier),
      φ.Realize Empty.elim xs ∧ ψ = bindFml φ (inD ∘ xs)}
  let ΓA : Set (L.Formula ι) :=
    {ψ | ∃ (ξ : A) (φ : Fml1), φ ∈ p ∧
      ψ = bindFml ((fMem 0 2) ⊓ ((fMem 2 1) ⊓ reindex ![2] φ)) ![inD ξ.1, inD D.alpha, inA ξ]}
  let ΓB : Set (L.Formula ι) :=
    {ψ | ∃ (q : B) (θ : L.BoundedFormula Empty (q.1 + 1)),
      θ.Realize Empty.elim (Fin.snoc q.2.1 q.2.2.2.1) ∧
      ψ = bindFml θ (Fin.snoc (inD ∘ q.2.2.1) (inB q))}
  have hconjP : ∀ G : Finset Fml1, (G : Set Fml1) ⊆ p →
      ∃ χ ∈ p, ∀ w : D.Carrier, holds1 D.Carrier χ w → ∀ φ ∈ G, holds1 D.Carrier φ w := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro _
      rcases hcomp (⊤ : Fml1) with h | h
      · exact ⟨⊤, h, by simp⟩
      · exact ⟨(⊤ : Fml1).not, h, by simp [holds1]⟩
    | @insert φ G _ ih =>
      intro hG
      obtain ⟨χ, hχp, hχ⟩ := ih (Set.Subset.trans (by simp) hG)
      refine ⟨φ ⊓ χ, hinf φ χ (hG (Finset.mem_insert_self φ G)) hχp, fun w hw ψ hψ => ?_⟩
      have hw' : holds1 D.Carrier φ w ∧ holds1 D.Carrier χ w := BoundedFormula.realize_inf.mp hw
      rcases Finset.mem_insert.mp hψ with rfl | h'
      · exact hw'.1
      · exact hχ w hw'.2 ψ h'
  have hconjB : ∀ {r : ℕ} (G : Finset (L.BoundedFormula Empty (r + 1))) (a : Fin r → D.Carrier)
      (c : D.Carrier), (∀ θ ∈ G, θ.Realize Empty.elim (Fin.snoc a c)) →
      ∃ χ : L.BoundedFormula Empty (r + 1),
        χ.Realize Empty.elim (Fin.snoc a c) ∧
        ∀ (xs : Fin (r + 1) → D.Carrier), χ.Realize Empty.elim xs →
          ∀ θ ∈ G, θ.Realize Empty.elim xs := by
    intro r G a c
    induction G using Finset.induction_on with
    | empty => intro _; exact ⟨⊤, by simp, by simp⟩
    | @insert θ G _ ih =>
      intro hG
      obtain ⟨χ, hχ1, hχ2⟩ := ih (fun ψ hψ => hG ψ (Finset.mem_insert_of_mem hψ))
      refine ⟨θ ⊓ χ, BoundedFormula.realize_inf.mpr ⟨hG θ (Finset.mem_insert_self θ G), hχ1⟩,
        fun xs hxs ψ hψ => ?_⟩
      have hxs' := BoundedFormula.realize_inf.mp hxs
      rcases Finset.mem_insert.mp hψ with rfl | h'
      · exact hxs'.1
      · exact hχ2 xs hxs'.2 ψ h'
  obtain ⟨K, hcnt, hne, hstr, v, hv⟩ := exists_countable_realization (ΓD ∪ ΓA ∪ ΓB) fun F hF => by
    let tagA : ∀ _ : L.Formula ι, Option (A × Fml1) := fun ψ =>
      if h : ψ ∈ ΓA then some (h.choose, h.choose_spec.choose) else none
    let tagB : ∀ _ : L.Formula ι, Option (Σ q : B, L.BoundedFormula Empty (q.1 + 1)) := fun ψ =>
      if h : ψ ∈ ΓB then some ⟨h.choose, h.choose_spec.choose⟩ else none
    have valA : ∀ ξ : A, ∃ w : D.Carrier, IsMem D.Carrier ξ.1 w ∧ IsMem D.Carrier w D.alpha ∧
        ∀ ψ ∈ F, ∀ φ : Fml1, tagA ψ = some (ξ, φ) → holds1 D.Carrier φ w := by
      intro ξ
      let G : Finset Fml1 := F.biUnion (fun ψ => match tagA ψ with
        | some (ξ', φ) => if ξ' = ξ then {φ} else ∅
        | none => ∅)
      have hGp : (G : Set Fml1) ⊆ p := by
        intro φ hφ
        rcases Finset.mem_biUnion.mp hφ with ⟨ψ, _, hm⟩
        by_cases h1 : ψ ∈ ΓA
        · simp only [tagA, dif_pos h1] at hm
          split_ifs at hm
          · rw [Finset.mem_singleton.mp hm]; exact h1.choose_spec.choose_spec.1
          · simp at hm
        · simp [tagA, dif_neg h1] at hm
      obtain ⟨χ, hχp, hχ⟩ := hconjP G hGp
      have hd : holds1 D.Carrier (denseFml χ) D.alpha := D.halpha _ (hdense χ hχp)
      obtain ⟨w, hwa, hxw, hwχ⟩ := (holds1_denseFml χ D.alpha).mp hd ξ.1 ξ.2
      refine ⟨w, hxw, hwa, fun ψ hψ φ htag => hχ w hwχ φ ?_⟩
      exact Finset.mem_biUnion.mpr ⟨ψ, hψ, by simp [htag]⟩
    have valB : ∀ q : B, ∃ d : D.Carrier, ∀ ψ ∈ F,
        ∀ θ : L.BoundedFormula Empty (q.1 + 1), tagB ψ = some ⟨q, θ⟩ →
          θ.Realize Empty.elim (Fin.snoc q.2.2.1 d) := by
      intro q
      let G : Finset (L.BoundedFormula Empty (q.1 + 1)) := F.biUnion (fun ψ =>
        match tagB ψ with
        | some ⟨q', θ⟩ => if h : q' = q then {h ▸ θ} else ∅
        | none => ∅)
      have hGa : ∀ θ ∈ G, θ.Realize Empty.elim (Fin.snoc q.2.1 q.2.2.2.1) := by
        intro θ hθ
        rcases Finset.mem_biUnion.mp hθ with ⟨ψ, _, hm⟩
        by_cases h1 : ψ ∈ ΓB
        · simp only [tagB, dif_pos h1] at hm
          split_ifs at hm with h2
          · rw [Finset.mem_singleton.mp hm]
            cases h2
            exact h1.choose_spec.choose_spec.1
          · simp at hm
        · simp [tagB, dif_neg h1] at hm
      obtain ⟨χ, hχ1, hχ2⟩ := hconjB G q.2.1 q.2.2.2.1 hGa
      have hex_a : χ.ex.Realize Empty.elim q.2.1 := BoundedFormula.realize_ex.mpr ⟨q.2.2.2.1, hχ1⟩
      have hex_b : χ.ex.Realize Empty.elim q.2.2.1 := (q.2.2.2.2 χ.ex).mp hex_a
      obtain ⟨d, hd⟩ := BoundedFormula.realize_ex.mp hex_b
      refine ⟨d, fun ψ hψ θ htag => hχ2 _ hd θ ?_⟩
      exact Finset.mem_biUnion.mpr ⟨ψ, hψ, by simp [htag]⟩
    let val : ι → D.Carrier := fun i => match i with
      | Sum.inl x => x
      | Sum.inr (Sum.inl ξ) => (valA ξ).choose
      | Sum.inr (Sum.inr q) => (valB q).choose
    refine ⟨false, ⟨D.Carrier, D.instNe, D.instStr, val, fun ψ hψ => ?_⟩⟩
    by_cases hB : ψ ∈ ΓB
    · let q := hB.choose
      let θ := hB.choose_spec.choose
      have hspec := hB.choose_spec.choose_spec
      have htag : tagB ψ = some ⟨q, θ⟩ := dif_pos hB
      have hd := (valB q).choose_spec ψ hψ θ htag
      rw [hspec.2, realize_bindFml]
      have hfn : val ∘ Fin.snoc (inD ∘ q.2.2.1) (inB q) = Fin.snoc q.2.2.1 (valB q).choose := by
        funext i; refine Fin.lastCases (by simp [val, inB]) (fun j => by simp [val, inD]) i
      rwa [hfn]
    · by_cases hA : ψ ∈ ΓA
      · let ξ := hA.choose
        let φ := hA.choose_spec.choose
        have hspec := hA.choose_spec.choose_spec
        have htag : tagA ψ = some (ξ, φ) := dif_pos hA
        have hw := (valA ξ).choose_spec
        rw [hspec.2, realize_bindFml]
        simp only [BoundedFormula.realize_inf, realize_fMem, realize_reindex]
        refine ⟨hw.1, hw.2.1, ?_⟩
        have hfn : ((val ∘ ![inD ξ.1, inD D.alpha, inA ξ]) ∘ (![2] : Fin 1 → Fin 3)) =
            ![(valA ξ).choose] := by
          funext i; fin_cases i; rfl
        rw [hfn]; exact hw.2.2 ψ hψ φ htag
      · have hD : ψ ∈ ΓD := (hF hψ).elim (fun h1 => h1.resolve_right hA) (fun h2 => (hB h2).elim)
        rcases hD with ⟨r, φ, xs, hxs, rfl⟩
        rw [realize_bindFml]; exact hxs
  let _ : L.Structure K := hstr
  let e : D.Carrier ↪ₑ[L] K := elem_of_bf (v ∘ inD) fun {r} ψ xs => by
    constructor
    · intro h
      by_contra hn
      have h1 : ψ.not.Realize Empty.elim xs := hn
      exact (realize_bindFml ψ.not (inD ∘ xs) v).mp
        (hv _ (Or.inl (Or.inl ⟨r, ψ.not, xs, h1, rfl⟩))) h
    · intro h
      exact (realize_bindFml ψ (inD ∘ xs) v).mp
        (hv _ (Or.inl (Or.inl ⟨r, ψ, xs, h, rfl⟩)))
  have helem' : ∀ σ : L.Sentence, V0 ⊨ σ ↔ K ⊨ σ := fun σ =>
    (D.helem σ).trans (e.map_sentence σ)
  have halpha' : ∀ φ ∈ p, holds1 K φ (e D.alpha) := fun φ hφ => by
    have h1 := (elem_bf e φ ![D.alpha]).mpr (D.halpha φ hφ)
    have hfn : (e ∘ ![D.alpha]) = ![e D.alpha] := by funext i; fin_cases i; rfl
    rwa [hfn] at h1
  let D' : ChainNode p := ⟨K, hcnt, hne, hstr, e D.alpha, helem', halpha'⟩
  refine ⟨D', e, rfl, ?_, ?_⟩
  · intro ξ hξ
    let a : A := ⟨ξ, hξ⟩
    let w : K := v (inA a)
    have hmemA : ∀ φ ∈ p, IsMem K (e ξ) w ∧ IsMem K w (e D.alpha) ∧ holds1 K φ w := by
      intro φ hφ
      have h1 := (realize_bindFml ((fMem 0 2) ⊓ ((fMem 2 1) ⊓ reindex ![2] φ))
        ![inD a.1, inD D.alpha, inA a] v).mp (hv _ (Or.inl (Or.inr ⟨a, φ, hφ, rfl⟩)))
      simp only [BoundedFormula.realize_inf, realize_fMem, realize_reindex] at h1
      exact ⟨h1.1, h1.2.1, by
        have hfn : ((v ∘ ![inD a.1, inD D.alpha, inA a]) ∘ (![2] : Fin 1 → Fin 3)) = ![w] := by
          funext i; fin_cases i; rfl
        simpa only [holds1, hfn] using h1.2.2⟩
    obtain ⟨φ₀, hφ₀⟩ : ∃ φ, φ ∈ p := by rcases hcomp (⊤ : Fml1) with h | h <;> exact ⟨_, h⟩
    exact ⟨w, (hmemA φ₀ hφ₀).1, (hmemA φ₀ hφ₀).2.1, fun φ hφ => (hmemA φ hφ).2.2⟩
  · intro r a b c hab
    let q : B := ⟨r, a, b, c, hab⟩
    let d : K := v (inB q)
    refine ⟨d, fun θ => ?_⟩
    have hsend : ∀ χ : L.BoundedFormula Empty (r + 1),
        χ.Realize Empty.elim (Fin.snoc a c) →
        χ.Realize Empty.elim (Fin.snoc (e ∘ b) d) := by
      intro χ hχ
      have h1 := (realize_bindFml χ (Fin.snoc (inD ∘ b) (inB q)) v).mp
        (hv _ (Or.inr ⟨q, χ, hχ, rfl⟩))
      have hfn : (v ∘ Fin.snoc (inD ∘ b) (inB q)) = Fin.snoc (e ∘ b) d := by
        funext i; refine Fin.lastCases (by simp [d]) (fun j => by simp; rfl) i
      rwa [hfn] at h1
    have hac : θ.Realize Empty.elim (Fin.snoc (e ∘ a) (e c)) ↔
        θ.Realize Empty.elim (Fin.snoc a c) := by
      have hfn : Fin.snoc (e ∘ a) (e c) = e ∘ Fin.snoc a c := by
        funext i; refine Fin.lastCases (by simp) (fun j => by simp) i
      rw [hfn]; exact elem_bf e θ (Fin.snoc a c)
    rw [hac]
    exact ⟨fun h => by_contra fun hn => hsend θ.not hn h, hsend θ⟩

/-! ### Part 5: Direct limit of the `ω`-chain and Cantor back-and-forth automorphisms -/

section ChainLimit

variable (D : ℕ → Type) [∀ k, L.Structure (D k)]
variable (emb : ∀ k, D k ↪ₑ[L] D (k + 1))

def embLe {k : ℕ} : ∀ {m : ℕ}, k ≤ m → (D k ↪ₑ[L] D m)
  | 0, h => (Nat.eq_zero_of_le_zero h) ▸ ElementaryEmbedding.refl L (D k)
  | m + 1, h =>
    if hk : k ≤ m then (emb m).comp (embLe hk)
    else (show k = m + 1 by omega) ▸ ElementaryEmbedding.refl L (D k)

lemma embLe_refl : ∀ k : ℕ, embLe D emb (le_refl k) = ElementaryEmbedding.refl L (D k)
  | 0 => rfl
  | _ + 1 => by simp [embLe]

lemma embLe_succ {k m : ℕ} (h : k ≤ m) :
    embLe D emb (Nat.le_succ_of_le h) = (emb m).comp (embLe D emb h) := by
  simp [embLe, dif_pos h]

lemma embLe_comp {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n) :
    embLe D emb (le_trans h₁ h₂) = (embLe D emb h₂).comp (embLe D emb h₁) := by
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    have hm : m = 0 := by omega
    subst hk; subst hm
    simp [embLe_refl]; rfl
  | succ n ih =>
    rcases Nat.of_le_succ h₂ with hle | rfl
    · rw [embLe_succ D emb (le_trans h₁ hle), embLe_succ D emb hle, ih hle]
      rfl
    · simp [embLe_refl]; rfl

def chainRel (x y : Σ k : ℕ, D k) : Prop :=
  embLe D emb (le_max_left x.1 y.1) x.2 = embLe D emb (le_max_right x.1 y.1) y.2

def chainSetoid : Setoid (Σ k : ℕ, D k) where
  r := chainRel D emb
  iseqv := by
    refine ⟨fun _ => rfl, fun {x y} h => ?_, fun {x y z} h₁ h₂ => ?_⟩
    · dsimp [chainRel] at h ⊢
      let N := max x.1 y.1
      have hN : max y.1 x.1 ≤ N := le_of_eq (max_comm _ _)
      apply (embLe D emb hN).injective
      simp only [← ElementaryEmbedding.comp_apply, ← embLe_comp]
      exact h.symm
    · dsimp [chainRel] at h₁ h₂ ⊢
      let N := max (max x.1 y.1) z.1
      have hxz : max x.1 z.1 ≤ N := max_le (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_max_right _ _)
      have hxy : max x.1 y.1 ≤ N := le_max_left _ _
      have hyz : max y.1 z.1 ≤ N := max_le (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_max_right _ _)
      apply (embLe D emb hxz).injective
      have hx := congrArg (embLe D emb hxy) h₁
      have hz := congrArg (embLe D emb hyz) h₂
      simp only [← ElementaryEmbedding.comp_apply, ← embLe_comp] at hx hz ⊢
      exact hx.trans hz

abbrev ChainLim : Type := Quotient (chainSetoid D emb)

def chainOf (k : ℕ) (x : D k) : ChainLim D emb :=
  Quotient.mk (chainSetoid D emb) ⟨k, x⟩

lemma chainOf_embLe {k m : ℕ} (h : k ≤ m) (x : D k) :
    chainOf D emb m (embLe D emb h x) = chainOf D emb k x := by
  apply Quotient.sound
  show chainRel D emb ⟨m, embLe D emb h x⟩ ⟨k, x⟩
  dsimp [chainRel]
  simp only [← ElementaryEmbedding.comp_apply, ← embLe_comp]

lemma chainOf_eq {k : ℕ} {x y : D k} (h : chainOf D emb k x = chainOf D emb k y) : x = y := by
  have hr : chainRel D emb ⟨k, x⟩ ⟨k, y⟩ := Quotient.exact h
  exact (embLe D emb (le_max_left k k)).injective hr

lemma exists_common_stage {n : ℕ} (xs : Fin n → ChainLim D emb) :
    ∃ (k : ℕ) (ys : Fin n → D k), ∀ i, chainOf D emb k (ys i) = xs i := by
  choose ps hps using fun i => Quotient.exists_rep (xs i)
  let K : ℕ := Finset.univ.sup (fun i => (ps i).1)
  have hle : ∀ i, (ps i).1 ≤ K := fun i => Finset.le_sup (f := fun i => (ps i).1) (Finset.mem_univ i)
  refine ⟨K, fun i => embLe D emb (hle i) (ps i).2, fun i => ?_⟩
  rw [chainOf_embLe]; exact hps i

noncomputable instance instChainLimStr : L.Structure (ChainLim D emb) where
  funMap := fun {_} f xs =>
    let h := exists_common_stage D emb xs
    chainOf D emb h.choose (Structure.funMap f h.choose_spec.choose)
  RelMap := fun {_} r xs =>
    let h := exists_common_stage D emb xs
    Structure.RelMap r h.choose_spec.choose

lemma chainOf_funMap {n : ℕ} (f : L.Functions n) (k : ℕ) (ys : Fin n → D k) :
    Structure.funMap f (fun i => chainOf D emb k (ys i)) =
      chainOf D emb k (Structure.funMap f ys) := by
  let h := exists_common_stage D emb (fun i => chainOf D emb k (ys i))
  change chainOf D emb h.choose (Structure.funMap f h.choose_spec.choose) = _
  let K := h.choose
  let zs := h.choose_spec.choose
  have hzs : ∀ i, chainOf D emb K (zs i) = chainOf D emb k (ys i) := h.choose_spec.choose_spec
  have h1 : ∀ i, embLe D emb (le_max_left K k) (zs i) = embLe D emb (le_max_right K k) (ys i) :=
    fun i => chainOf_eq D emb (by rw [chainOf_embLe, chainOf_embLe, hzs i])
  have hL := (embLe D emb (le_max_left K k)).map_fun f zs
  have hR := (embLe D emb (le_max_right K k)).map_fun f ys
  rw [← chainOf_embLe D emb (le_max_left K k), ← chainOf_embLe D emb (le_max_right K k), hL, hR]
  exact congrArg (chainOf D emb (max K k) ∘ Structure.funMap f) (funext h1)

lemma chainOf_relMap {n : ℕ} (r : L.Relations n) (k : ℕ) (ys : Fin n → D k) :
    Structure.RelMap r (fun i => chainOf D emb k (ys i)) ↔ Structure.RelMap r ys := by
  let h := exists_common_stage D emb (fun i => chainOf D emb k (ys i))
  change Structure.RelMap r h.choose_spec.choose ↔ _
  let K := h.choose
  let zs := h.choose_spec.choose
  have hzs : ∀ i, chainOf D emb K (zs i) = chainOf D emb k (ys i) := h.choose_spec.choose_spec
  have h1 : ∀ i, embLe D emb (le_max_left K k) (zs i) = embLe D emb (le_max_right K k) (ys i) :=
    fun i => chainOf_eq D emb (by rw [chainOf_embLe, chainOf_embLe, hzs i])
  rw [← (embLe D emb (le_max_left K k)).map_rel r zs,
    ← (embLe D emb (le_max_right K k)).map_rel r ys]
  exact iff_of_eq (congrArg (Structure.RelMap r) (funext h1))

lemma chainOf_term {l : ℕ} (k : ℕ) (ys : Fin l → D k) :
    ∀ t : L.Term (Empty ⊕ Fin l),
      t.realize (Sum.elim Empty.elim (fun i => chainOf D emb k (ys i))) =
        chainOf D emb k (t.realize (Sum.elim Empty.elim ys))
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr _) => rfl
  | .func f ts => by
    simp only [Term.realize, fun a => chainOf_term k ys (ts a), chainOf_funMap]

lemma chainOf_realize : ∀ {l : ℕ} (φ : L.BoundedFormula Empty l) (k : ℕ) (ys : Fin l → D k),
    φ.Realize Empty.elim (fun i => chainOf D emb k (ys i)) ↔ φ.Realize Empty.elim ys
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, k, ys => by
    simp only [BoundedFormula.Realize, chainOf_term]
    exact ⟨chainOf_eq D emb, congrArg _⟩
  | _, .rel r ts, k, ys => by
    simp only [BoundedFormula.Realize, chainOf_term, chainOf_relMap]
  | _, .imp φ₁ φ₂, k, ys =>
    imp_congr (chainOf_realize φ₁ k ys) (chainOf_realize φ₂ k ys)
  | _, .all φ, k, ys => by
    simp only [BoundedFormula.Realize]
    constructor
    · intro h y
      have h1 := h (chainOf D emb k y)
      have hfn : Fin.snoc (fun i => chainOf D emb k (ys i)) (chainOf D emb k y) =
          (fun i => chainOf D emb k ((Fin.snoc ys y : Fin _ → D k) i)) := by
        funext i; exact Fin.lastCases (by simp) (fun j => by simp) i
      rwa [hfn, chainOf_realize φ k] at h1
    · intro h x
      obtain ⟨⟨m, z⟩, rfl⟩ := Quotient.exists_rep x
      let M := max k m
      have h1 : ∀ y : D M, φ.Realize Empty.elim (Fin.snoc (embLe D emb (le_max_left k m) ∘ ys) y) :=
        (elem_bf (embLe D emb (le_max_left k m)) φ.all ys).mpr h
      have h2 := (chainOf_realize φ M _).mpr (h1 (embLe D emb (le_max_right k m) z))
      have hfn : (fun i => chainOf D emb M
          ((Fin.snoc (embLe D emb (le_max_left k m) ∘ ys)
            (embLe D emb (le_max_right k m) z) : Fin _ → D M) i)) =
          Fin.snoc (fun i => chainOf D emb k (ys i)) (chainOf D emb m z) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, chainOf_embLe]
        · simp only [Fin.snoc_castSucc, Function.comp_apply, chainOf_embLe]
      rwa [hfn] at h2

noncomputable def chainEmb (k : ℕ) : D k ↪ₑ[L] ChainLim D emb :=
  elem_of_bf (chainOf D emb k) (fun φ ys => chainOf_realize D emb φ k ys)

lemma chainEmb_emb (k : ℕ) (x : D k) :
    chainEmb D emb (k + 1) (emb k x) = chainEmb D emb k x := by
  have h := chainOf_embLe D emb (Nat.le_succ k) x
  rw [embLe_succ D emb (le_refl k), embLe_refl] at h
  exact h

instance instChainLimCnt [∀ k, Countable (D k)] : Countable (ChainLim D emb) :=
  Function.Surjective.countable (Quotient.mk_surjective)

instance instChainLimNe [Nonempty (D 0)] : Nonempty (ChainLim D emb) :=
  ⟨chainOf D emb 0 (Classical.arbitrary (D 0))⟩

end ChainLimit

/-- Cantor back-and-forth automorphism for a countable 1-step-homogeneous `L`-structure. -/
lemma exists_aut_of_homogeneous (M : Type) [Countable M] [Nonempty M] [L.Structure M]
    (hext : ∀ (r : ℕ) (a b : Fin r → M) (c : M), SameType M a b →
      ∃ d : M, SameType M (Fin.snoc b d) (Fin.snoc a c))
    (u v : M) (huv : SameType M ![u] ![v]) :
    ∃ j : M ≃[L] M, j u = v := by
  obtain ⟨enum, henum⟩ := exists_surjective_nat M
  let step : ∀ (s : ℕ), {ab : (Fin (s + 1) → M) × (Fin (s + 1) → M) // SameType M ab.1 ab.2} →
      {ab : (Fin (s + 2) → M) × (Fin (s + 2) → M) // SameType M ab.1 ab.2} := fun s ab =>
    if s % 2 = 0 then
      let c := enum (s / 2)
      let h := hext (s + 1) ab.1.1 ab.1.2 c ab.2
      ⟨(Fin.snoc ab.1.1 c, Fin.snoc ab.1.2 h.choose), sameType_symm h.choose_spec⟩
    else
      let d := enum (s / 2)
      let h := hext (s + 1) ab.1.2 ab.1.1 d (sameType_symm ab.2)
      ⟨(Fin.snoc ab.1.1 h.choose, Fin.snoc ab.1.2 d), h.choose_spec⟩
  let seq : ∀ s : ℕ, {ab : (Fin (s + 1) → M) × (Fin (s + 1) → M) // SameType M ab.1 ab.2} :=
    fun s => Nat.rec ⟨(![u], ![v]), huv⟩ step s
  have hprefix : ∀ (s₁ s₂ : ℕ) (h : s₁ ≤ s₂) (i : Fin (s₁ + 1)),
      (seq s₂).1.1 (Fin.castLE (by omega) i) = (seq s₁).1.1 i ∧
      (seq s₂).1.2 (Fin.castLE (by omega) i) = (seq s₁).1.2 i := by
    intro s₁ s₂ h i
    induction s₂ with
    | zero =>
      have hs : s₁ = 0 := by omega
      subst hs; exact ⟨rfl, rfl⟩
    | succ s₂ ih =>
      rcases Nat.of_le_succ h with hle | rfl
      · have hprev := ih hle
        have hstep : (seq (s₂ + 1)).1.1 (Fin.castSucc (Fin.castLE (by omega) i)) =
            (seq s₂).1.1 (Fin.castLE (by omega) i) ∧
            (seq (s₂ + 1)).1.2 (Fin.castSucc (Fin.castLE (by omega) i)) =
            (seq s₂).1.2 (Fin.castLE (by omega) i) := by
          let j : Fin (s₂ + 1) := Fin.castLE (by omega) i
          change (step s₂ (seq s₂)).1.1 j.castSucc = (seq s₂).1.1 j ∧
            (step s₂ (seq s₂)).1.2 j.castSucc = (seq s₂).1.2 j
          dsimp [step]; split_ifs <;> simp
        exact ⟨hstep.1.trans hprev.1, hstep.2.trans hprev.2⟩
      · exact ⟨rfl, rfl⟩
  let rel (x y : M) : Prop := ∃ (s : ℕ) (i : Fin (s + 1)), (seq s).1.1 i = x ∧ (seq s).1.2 i = y
  have lift2 : ∀ {x₁ y₁ x₂ y₂ : M}, rel x₁ y₁ → rel x₂ y₂ →
      ∃ (s : ℕ) (i₁ i₂ : Fin (s + 1)),
        (seq s).1.1 i₁ = x₁ ∧ (seq s).1.2 i₁ = y₁ ∧
        (seq s).1.1 i₂ = x₂ ∧ (seq s).1.2 i₂ = y₂ := by
    rintro x₁ y₁ x₂ y₂ ⟨s₁, i₁, hx₁, hy₁⟩ ⟨s₂, i₂, hx₂, hy₂⟩
    let s := max s₁ s₂
    have h1 := hprefix s₁ s (le_max_left _ _) i₁
    have h2 := hprefix s₂ s (le_max_right _ _) i₂
    exact ⟨s, Fin.castLE (by omega) i₁, Fin.castLE (by omega) i₂,
      h1.1.trans hx₁, h1.2.trans hy₁, h2.1.trans hx₂, h2.2.trans hy₂⟩
  have htotL : ∀ x : M, ∃ y : M, rel x y := fun x => by
    obtain ⟨t, rfl⟩ := henum x
    refine ⟨(seq (2 * t + 1)).1.2 (Fin.last (2 * t + 1)), 2 * t + 1, Fin.last (2 * t + 1), ?_, rfl⟩
    change (step (2 * t) (seq (2 * t))).1.1 (Fin.last (2 * t + 1)) = enum t
    have hev : (2 * t) % 2 = 0 := by omega
    have hdiv : (2 * t) / 2 = t := by omega
    simp [step, if_pos hev, hdiv]
  have htotR : ∀ y : M, ∃ x : M, rel x y := fun y => by
    obtain ⟨t, rfl⟩ := henum y
    refine ⟨(seq (2 * t + 2)).1.1 (Fin.last (2 * t + 2)), 2 * t + 2, Fin.last (2 * t + 2), rfl, ?_⟩
    change (step (2 * t + 1) (seq (2 * t + 1))).1.2 (Fin.last (2 * t + 2)) = enum t
    have hodd : ¬ (2 * t + 1) % 2 = 0 := by omega
    have hdiv : (2 * t + 1) / 2 = t := by omega
    simp [step, if_neg hodd, hdiv]
  have heq_iff : ∀ {x₁ y₁ x₂ y₂ : M}, rel x₁ y₁ → rel x₂ y₂ → (x₁ = x₂ ↔ y₁ = y₂) := by
    intro x₁ y₁ x₂ y₂ h₁ h₂
    obtain ⟨s, i₁, i₂, hx₁, hy₁, hx₂, hy₂⟩ := lift2 h₁ h₂
    have := (seq s).2 (fEq i₁ i₂)
    simpa [hx₁, hy₁, hx₂, hy₂] using this
  let toF : M → M := fun x => (htotL x).choose
  let invF : M → M := fun y => (htotR y).choose
  have hto : ∀ x, rel x (toF x) := fun x => (htotL x).choose_spec
  have hinv : ∀ y, rel (invF y) y := fun y => (htotR y).choose_spec
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun x => (heq_iff (hinv (toF x)) (hto x)).mpr rfl
    right_inv := fun y => (heq_iff (hto (invF y)) (hinv y)).mp rfl
    map_fun' := fun {n} f xs => by
      cases f
      obtain ⟨s, i₁, i₂, hx₁, hy₁, hx₂, hy₂⟩ := lift2 (hto (xs 0)) (hto (choiceFn M (xs 0)))
      let ψ : L.BoundedFormula Empty (s + 1) :=
        Term.bdEqual (Term.func ChoiceSymbol.choice ![bvar i₁]) (bvar i₂)
      have hψ := (seq s).2 ψ
      have hreal : ∀ zs : Fin (s + 1) → M,
          ψ.Realize Empty.elim zs ↔ choiceFn M (zs i₁) = zs i₂ := fun zs => by
        change Structure.funMap (L := L) ChoiceSymbol.choice _ = zs i₂ ↔
          Structure.funMap (L := L) ChoiceSymbol.choice ![zs i₁] = zs i₂
        refine iff_of_eq (congrArg (· = zs i₂)
          (congrArg (Structure.funMap (L := L) ChoiceSymbol.choice) (funext fun k => ?_)))
        fin_cases k; rfl
      rw [hreal, hreal, hx₁, hy₁, hx₂, hy₂] at hψ
      have hxs1 : xs = ![xs 0] := funext fun k => by fin_cases k; rfl
      have hxs2 : toF ∘ xs = ![toF (xs 0)] := funext fun k => by fin_cases k; rfl
      change toF (Structure.funMap (L := L) ChoiceSymbol.choice xs) =
        Structure.funMap (L := L) ChoiceSymbol.choice (toF ∘ xs)
      rw [hxs2, hxs1]; exact (hψ.mp rfl).symm
    map_rel' := fun {n} r xs => by
      cases r
      obtain ⟨s, i₁, i₂, hx₁, hy₁, hx₂, hy₂⟩ := lift2 (hto (xs 0)) (hto (xs 1))
      have hψ := (seq s).2 (fMem i₁ i₂)
      rw [realize_fMem, realize_fMem, hx₁, hy₁, hx₂, hy₂] at hψ
      have hxs1 : xs = ![xs 0, xs 1] := funext fun k => by fin_cases k <;> rfl
      have hxs2 : toF ∘ xs = ![toF (xs 0), toF (xs 1)] := funext fun k => by fin_cases k <;> rfl
      change Structure.RelMap (L := L) MembershipSymbol.mem (toF ∘ xs) ↔
        Structure.RelMap (L := L) MembershipSymbol.mem xs
      rw [hxs2, hxs1]; exact hψ.symm
  }, ?_⟩
  have h0 : rel u v := ⟨0, 0, rfl, rfl⟩
  exact (heq_iff (hto u) h0).mp rfl

/-! ### Part 6: Final assembly of the model and external automorphisms `(j_n)_{n ∈ ω}` -/

lemma m_dir {M : Type 0} [L.Structure M] (helem : ∀ σ : L.Sentence, V0 ⊨ σ ↔ M ⊨ σ) :
    ∀ x : M, IsLimitOrdinal M x → ∀ u v : M, IsMem M u x → IsMem M v x →
      ∃ m : M, IsMem M m x ∧ IsMem M u m ∧ IsMem M v m := by
  refine transfer0
    (def_all (def_imp (def_app1 def_lim 0)
      (def_all (def_all (def_imp (def_mem 1 0) (def_imp (def_mem 2 0)
        (def_ex (def_and (def_mem 3 0) (def_and (def_mem 1 3) (def_mem 2 3))))))))))
    (def_all (def_imp (def_app1 def_lim 0)
      (def_all (def_all (def_imp (def_mem 1 0) (def_imp (def_mem 2 0)
        (def_ex (def_and (def_mem 3 0) (def_and (def_mem 1 3) (def_mem 2 3)))))))))) rfl helem ?_
  intro x hx u v hu hv
  rcases v0_lim_iff.mp hx with ⟨o, hlim, rfl⟩
  rcases Ordinal.mem_toZFSet_iff.mp hu with ⟨a, ha, rfl⟩
  rcases Ordinal.mem_toZFSet_iff.mp hv with ⟨b, hb, rfl⟩
  have hm : max a b + 1 < o := hlim.add_one_lt (max_lt ha hb)
  exact ⟨(max a b + 1).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hm,
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_of_le_of_lt (le_max_left a b) (Order.lt_succ _)),
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_of_le_of_lt (le_max_right a b) (Order.lt_succ _))⟩

lemma m_sum0 {M : Type 0} [L.Structure M] (helem : ∀ σ : L.Sentence, V0 ⊨ σ ↔ M ⊨ σ) :
    ∀ x e : M, IsVonNeumannOrdinal M x → IsEmptySet M e → IsOrdinalSum M x e x := by
  refine transfer0
    (def_all (def_all (def_imp (def_app1 def_ord 0)
      (def_imp (def_app1 def_empty 1) (def_app3 def_ordSum 0 1 0)))))
    (def_all (def_all (def_imp (def_app1 def_ord 0)
      (def_imp (def_app1 def_empty 1) (def_app3 def_ordSum 0 1 0))))) rfl helem ?_
  intro x e hx he
  obtain ⟨o, ho⟩ := exists_toZFSet_of_isOrdinal ((v0_ord x).mp hx)
  have he' : e = ∅ := (v0_empty e).mp he
  change IsOrdinalSum V0 x e x
  rw [← ho, he']; exact v0_ordSum_zero o

lemma m_v_ex {M : Type 0} [L.Structure M] (helem : ∀ σ : L.Sentence, V0 ⊨ σ ↔ M ⊨ σ) :
    ∀ x : M, IsVonNeumannOrdinal M x → ∃ v : M, IsVonNeumannStage M x v := by
  refine transfer0
    (def_all (def_imp (def_app1 def_ord 0) (def_ex (def_app2 def_vstage 0 1))))
    (def_all (def_imp (def_app1 def_ord 0) (def_ex (def_app2 def_vstage 0 1)))) rfl helem ?_
  intro x hx
  obtain ⟨o, ho⟩ := exists_toZFSet_of_isOrdinal ((v0_ord x).mp hx)
  refine ⟨ZFSet.vonNeumann o, ?_⟩
  change IsVonNeumannStage V0 x (ZFSet.vonNeumann o)
  rw [← ho]; exact v0_stage_toZFSet o

lemma m_ord_mem {M : Type 0} [L.Structure M] (helem : ∀ σ : L.Sentence, V0 ⊨ σ ↔ M ⊨ σ) :
    ∀ x y : M, IsVonNeumannOrdinal M x → IsMem M y x → IsVonNeumannOrdinal M y := by
  refine transfer0
    (def_all (def_all (def_imp (def_app1 def_ord 0) (def_imp (def_mem 1 0) (def_app1 def_ord 1)))))
    (def_all (def_all (def_imp (def_app1 def_ord 0) (def_imp (def_mem 1 0) (def_app1 def_ord 1)))))
    rfl helem ?_
  intro x y hx hy
  exact (v0_ord y).mpr (((v0_ord x).mp hx).mem hy)

lemma m_succ_ex {M : Type 0} [L.Structure M] (helem : ∀ σ : L.Sentence, V0 ⊨ σ ↔ M ⊨ σ) :
    ∀ x : M, IsVonNeumannOrdinal M x →
      ∃ s : M, IsVonNeumannOrdinal M s ∧ IsSuccessorSet M s x := by
  refine transfer0
    (def_all (def_imp (def_app1 def_ord 0)
      (def_ex (def_and (def_app1 def_ord 1) (def_app2 def_succ 1 0)))))
    (def_all (def_imp (def_app1 def_ord 0)
      (def_ex (def_and (def_app1 def_ord 1) (def_app2 def_succ 1 0))))) rfl helem ?_
  intro x hx
  obtain ⟨o, ho⟩ := exists_toZFSet_of_isOrdinal ((v0_ord x).mp hx)
  refine ⟨(o + 1).toZFSet, (v0_ord _).mpr (ZFSet.isOrdinal_toZFSet _), ?_⟩
  change IsSuccessorSet V0 (o + 1).toZFSet x
  rw [← ho]; exact (v0_succ _ _).mpr (Ordinal.toZFSet_add_one o)

lemma m_v_ssub {M : Type 0} [L.Structure M] (helem : ∀ σ : L.Sentence, V0 ⊨ σ ↔ M ⊨ σ) :
    ∀ x y vx vy : M, IsVonNeumannOrdinal M x → IsVonNeumannOrdinal M y →
      IsMem M x y → IsVonNeumannStage M x vx → IsVonNeumannStage M y vy →
      IsProperSubsetSet M vx vy := by
  refine transfer0
    (def_all (def_all (def_all (def_all
      (def_imp (def_app1 def_ord 0) (def_imp (def_app1 def_ord 1)
        (def_imp (def_mem 0 1) (def_imp (def_app2 def_vstage 0 2)
          (def_imp (def_app2 def_vstage 1 3) (def_app2 def_properSubset 2 3))))))))))
    (def_all (def_all (def_all (def_all
      (def_imp (def_app1 def_ord 0) (def_imp (def_app1 def_ord 1)
        (def_imp (def_mem 0 1) (def_imp (def_app2 def_vstage 0 2)
          (def_imp (def_app2 def_vstage 1 3) (def_app2 def_properSubset 2 3)))))))))) rfl helem ?_
  intro x y vx vy hx hy hxy hvx hvy
  obtain ⟨a, ha⟩ := exists_toZFSet_of_isOrdinal ((v0_ord x).mp hx)
  obtain ⟨b, hb⟩ := exists_toZFSet_of_isOrdinal ((v0_ord y).mp hy)
  have hvx' : IsVonNeumannStage V0 a.toZFSet vx := ha ▸ hvx
  have hvy' : IsVonNeumannStage V0 b.toZFSet vy := hb ▸ hvy
  have hxy' : a.toZFSet ∈ b.toZFSet := ha ▸ hb ▸ hxy
  change IsProperSubsetSet V0 vx vy
  rw [v0_stage_unique hvx', v0_stage_unique hvy', v0_properSubset]
  exact ZFSet.vonNeumann_strictMono (Ordinal.toZFSet_mem_toZFSet_iff.mp hxy')

lemma m_succ_mono {M : Type 0} [L.Structure M] (helem : ∀ σ : L.Sentence, V0 ⊨ σ ↔ M ⊨ σ) :
    ∀ x y sx sy : M, IsVonNeumannOrdinal M x → IsVonNeumannOrdinal M y →
      IsMem M x y → IsSuccessorSet M sx x → IsSuccessorSet M sy y → IsMem M sx sy := by
  refine transfer0
    (def_all (def_all (def_all (def_all
      (def_imp (def_app1 def_ord 0) (def_imp (def_app1 def_ord 1)
        (def_imp (def_mem 0 1) (def_imp (def_app2 def_succ 2 0)
          (def_imp (def_app2 def_succ 3 1) (def_mem 2 3))))))))))
    (def_all (def_all (def_all (def_all
      (def_imp (def_app1 def_ord 0) (def_imp (def_app1 def_ord 1)
        (def_imp (def_mem 0 1) (def_imp (def_app2 def_succ 2 0)
          (def_imp (def_app2 def_succ 3 1) (def_mem 2 3)))))))))) rfl helem ?_
  intro x y sx sy hx hy hxy hsx hsy
  obtain ⟨a, ha⟩ := exists_toZFSet_of_isOrdinal ((v0_ord x).mp hx)
  obtain ⟨b, hb⟩ := exists_toZFSet_of_isOrdinal ((v0_ord y).mp hy)
  have hsx' : sx = (a + 1).toZFSet :=
    ((v0_succ sx x).mp hsx).trans (by rw [← ha, Ordinal.toZFSet_add_one])
  have hsy' : sy = (b + 1).toZFSet :=
    ((v0_succ sy y).mp hsy).trans (by rw [← hb, Ordinal.toZFSet_add_one])
  have hxy' : a.toZFSet ∈ b.toZFSet := ha ▸ hb ▸ hxy
  change sx ∈ sy
  rw [hsx', hsy', Ordinal.toZFSet_mem_toZFSet_iff]
  exact lt_of_le_of_lt (Order.add_one_le_of_lt (Ordinal.toZFSet_mem_toZFSet_iff.mp hxy'))
    (Order.lt_succ b)

lemma m_v_lim_mem {M : Type 0} [L.Structure M] (helem : ∀ σ : L.Sentence, V0 ⊨ σ ↔ M ⊨ σ) :
    ∀ x vx z : M, IsLimitOrdinal M x → IsVonNeumannStage M x vx →
      IsMem M z vx → ∃ ξ u : M, IsMem M ξ x ∧ IsVonNeumannStage M ξ u ∧ IsMem M z u := by
  refine transfer0
    (def_all (def_all (def_all
      (def_imp (def_app1 def_lim 0) (def_imp (def_app2 def_vstage 0 1)
        (def_imp (def_mem 2 1) (def_ex (def_ex
          (def_and (def_mem 3 0) (def_and (def_app2 def_vstage 3 4) (def_mem 2 4)))))))))))
    (def_all (def_all (def_all
      (def_imp (def_app1 def_lim 0) (def_imp (def_app2 def_vstage 0 1)
        (def_imp (def_mem 2 1) (def_ex (def_ex
          (def_and (def_mem 3 0) (def_and (def_app2 def_vstage 3 4) (def_mem 2 4)))))))))))
    rfl helem ?_
  intro x vx z hx hvx hz
  rcases v0_lim_iff.mp hx with ⟨o, hlim, ho⟩
  have hvx' : vx = ZFSet.vonNeumann o := v0_stage_unique (ho ▸ hvx)
  have hz' : z.rank < o := ZFSet.mem_vonNeumann.mp (hvx' ▸ hz)
  have hs : z.rank + 1 < o := hlim.add_one_lt hz'
  refine ⟨(z.rank + 1).toZFSet, ZFSet.vonNeumann (z.rank + 1), ?_,
    v0_stage_toZFSet (z.rank + 1), ZFSet.mem_vonNeumann.mpr (Order.lt_succ z.rank)⟩
  have ho' : o.toZFSet = x := ho
  change (z.rank + 1).toZFSet ∈ x
  rw [← ho']; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hs

lemma m_succ_lt_lim {M : Type 0} [L.Structure M] (helem : ∀ σ : L.Sentence, V0 ⊨ σ ↔ M ⊨ σ) :
    ∀ x y s : M, IsLimitOrdinal M x → IsMem M y x →
      IsSuccessorSet M s y → IsMem M s x := by
  refine transfer0
    (def_all (def_all (def_all
      (def_imp (def_app1 def_lim 0) (def_imp (def_mem 1 0)
        (def_imp (def_app2 def_succ 2 1) (def_mem 2 0)))))))
    (def_all (def_all (def_all
      (def_imp (def_app1 def_lim 0) (def_imp (def_mem 1 0)
        (def_imp (def_app2 def_succ 2 1) (def_mem 2 0))))))) rfl helem ?_
  intro x y s hx hy hs
  rcases v0_lim_iff.mp hx with ⟨o, hlim, ho⟩
  have hy' : y ∈ o.toZFSet := ho ▸ hy
  rcases Ordinal.mem_toZFSet_iff.mp hy' with ⟨a, ha, ha_eq⟩
  have hs' : s = (a + 1).toZFSet :=
    ((v0_succ s y).mp hs).trans (by rw [← ha_eq, Ordinal.toZFSet_add_one])
  have ho' : o.toZFSet = x := ho
  change s ∈ x
  rw [hs', ← ho', Ordinal.toZFSet_mem_toZFSet_iff]
  exact hlim.add_one_lt ha

theorem proof_main : type_of% @OMA.S_mo_386467.main := by
  obtain ⟨p, hcntP, hsatP, hcompP, hinfP, hdenseP⟩ := exists_selfCofinal_type
  obtain ⟨D₀⟩ := base_node p hsatP
  let nxt := fun D : ChainNode p => step_node hinfP hdenseP hcompP D
  let nodes : ℕ → ChainNode p := fun k => Nat.rec D₀ (fun _ D => (nxt D).choose) k
  let Dk : ℕ → Type := fun k => (nodes k).Carrier
  let embs : ∀ k, @ElementaryEmbedding L (Dk k) (Dk (k + 1))
      (nodes k).instStr (nodes (k + 1)).instStr :=
    fun k => (nxt (nodes k)).choose_spec.choose
  let M : Type := @ChainLim Dk (fun k => (nodes k).instStr) embs
  have : Countable M := @instChainLimCnt Dk (fun k => (nodes k).instStr) embs
    (fun k => (nodes k).instCnt)
  have : Nonempty M := @instChainLimNe Dk (fun k => (nodes k).instStr) embs D₀.instNe
  let _ : L.Structure M := @instChainLimStr Dk (fun k => (nodes k).instStr) embs
  let ι : ∀ k, @ElementaryEmbedding L (Dk k) M (nodes k).instStr inferInstance :=
    @chainEmb Dk (fun k => (nodes k).instStr) embs
  have hι_emb : ∀ k (x : (nodes k).Carrier), ι (k + 1) (embs k x) = ι k x :=
    fun k x => @chainEmb_emb Dk (fun k => (nodes k).instStr) embs k x
  have hαk : ∀ k, ι k (nodes k).alpha = ι 0 D₀.alpha := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have he : embs k (nodes k).alpha = (nodes (k + 1)).alpha :=
        (nxt (nodes k)).choose_spec.choose_spec.1
      rw [← he, hι_emb, ih]
  let α : M := ι 0 D₀.alpha
  have helem : ∀ σ : L.Sentence, V0 ⊨ σ ↔ M ⊨ σ := fun σ =>
    (D₀.helem σ).trans (@ElementaryEmbedding.map_sentence L D₀.Carrier M D₀.instStr _ (ι 0) σ)
  have hZF : ModelsZFGlobalChoice M := modelsZFGC_of_elemEquiv helem
  have hα_p : ∀ φ ∈ p, holds1 M φ α := fun φ hφ => by
    have := (elem_bf (ι 0) φ ![D₀.alpha]).mpr (D₀.halpha φ hφ)
    have hfn : (ι 0 ∘ ![D₀.alpha]) = ![α] := by funext i; fin_cases i; rfl
    rwa [hfn] at this
  have hsame_of_p : ∀ w : M, (∀ φ ∈ p, holds1 M φ w) → SameType M ![α] ![w] := by
    intro w hw φ
    rcases hcompP φ with hφ | hnφ
    · exact iff_of_true (hα_p φ hφ) (hw φ hφ)
    · exact iff_of_false (hα_p φ.not hnφ) (hw φ.not hnφ)
  have hcof : ∀ ξ : M, IsMem M ξ α →
      ∃ w : M, IsMem M ξ w ∧ IsMem M w α ∧ SameType M ![α] ![w] := by
    intro ξ hξ
    obtain ⟨⟨k, ξ₀⟩, rfl⟩ := Quotient.exists_rep ξ
    change IsMem M (ι k ξ₀) (ι 0 D₀.alpha) at hξ
    rw [← hαk k] at hξ
    have hξ₀ : @IsMem (nodes k).Carrier (nodes k).instStr ξ₀ (nodes k).alpha := by
      have h1 := (@elem_bf (Dk k) M (nodes k).instStr inferInstance (ι k) 2
        (fMem 0 1) ![ξ₀, (nodes k).alpha]).mp
      exact (@realize_fMem (Dk k) (nodes k).instStr 2 0 1 ![ξ₀, (nodes k).alpha]).mp
        (h1 ((realize_fMem 0 1 (ι k ∘ ![ξ₀, (nodes k).alpha])).mpr hξ))
    obtain ⟨w₁, h1, h2, h3⟩ := (nxt (nodes k)).choose_spec.choose_spec.2.1 ξ₀ hξ₀
    refine ⟨ι (k + 1) w₁, ?_, ?_, hsame_of_p _ fun φ hφ => ?_⟩
    · have hm := (@elem_bf (Dk (k + 1)) M (nodes (k + 1)).instStr inferInstance (ι (k + 1)) 2
        (fMem 0 1) ![embs k ξ₀, w₁]).mpr
        ((@realize_fMem (Dk (k + 1)) (nodes (k + 1)).instStr 2 0 1 ![embs k ξ₀, w₁]).mpr h1)
      have h' : IsMem M (ι (k + 1) (embs k ξ₀)) (ι (k + 1) w₁) :=
        (realize_fMem 0 1 _).mp hm
      rwa [hι_emb] at h'
    · have hm := (@elem_bf (Dk (k + 1)) M (nodes (k + 1)).instStr inferInstance (ι (k + 1)) 2
        (fMem 0 1) ![w₁, (nodes (k + 1)).alpha]).mpr
        ((@realize_fMem (Dk (k + 1)) (nodes (k + 1)).instStr 2 0 1
          ![w₁, (nodes (k + 1)).alpha]).mpr h2)
      have h' : IsMem M (ι (k + 1) w₁) (ι (k + 1) (nodes (k + 1)).alpha) :=
        (realize_fMem 0 1 _).mp hm
      rwa [hαk (k + 1)] at h'
    · have hm := (@elem_bf (Dk (k + 1)) M (nodes (k + 1)).instStr inferInstance (ι (k + 1)) 1
        φ ![w₁]).mpr (h3 φ hφ)
      have hfn : (ι (k + 1) ∘ ![w₁]) = ![ι (k + 1) w₁] := by funext i; fin_cases i; rfl
      rwa [hfn] at hm
  have hhom : ∀ (r : ℕ) (a b : Fin r → M) (c : M), SameType M a b →
      ∃ d : M, SameType M (Fin.snoc b d) (Fin.snoc a c) := by
    intro r a b c hab
    let all : Fin (r + r + 1) → M := Fin.snoc (Fin.append a b) c
    obtain ⟨k, ys, hys⟩ := @exists_common_stage Dk (fun k => (nodes k).instStr) embs _ all
    let a₀ : Fin r → (nodes k).Carrier := fun i => ys (Fin.castSucc (Fin.castAdd r i))
    let b₀ : Fin r → (nodes k).Carrier := fun i => ys (Fin.castSucc (Fin.natAdd r i))
    let c₀ : (nodes k).Carrier := ys (Fin.last (r + r))
    have ha₀ : ι k ∘ a₀ = a := funext fun i => (hys _).trans (by simp [all])
    have hb₀ : ι k ∘ b₀ = b := funext fun i => (hys _).trans (by
      simp only [all, Fin.snoc_castSucc, Fin.append_right])
    have hc₀ : ι k c₀ = c := (hys _).trans (by simp [all])
    have hab₀ : @SameType (Dk k) (nodes k).instStr r a₀ b₀ :=
      (@sameType_map (Dk k) M (nodes k).instStr inferInstance (ι k) r a₀ b₀).mp
        (by rwa [ha₀, hb₀])
    obtain ⟨d₁, hd₁⟩ := (nxt (nodes k)).choose_spec.choose_spec.2.2 r a₀ b₀ c₀ hab₀
    refine ⟨ι (k + 1) d₁, ?_⟩
    have hd₂ : SameType M (ι (k + 1) ∘ Fin.snoc (embs k ∘ b₀) d₁)
        (ι (k + 1) ∘ Fin.snoc (embs k ∘ a₀) (embs k c₀)) :=
      (@sameType_map (Dk (k + 1)) M (nodes (k + 1)).instStr inferInstance (ι (k + 1)) _ _ _).mpr hd₁
    have hl : (ι (k + 1) ∘ Fin.snoc (embs k ∘ b₀) d₁) = Fin.snoc b (ι (k + 1) d₁) := by
      funext i; refine Fin.lastCases (by simp) (fun j => ?_) i
      simp only [Function.comp_apply, Fin.snoc_castSucc, hι_emb]
      exact congrFun hb₀ j
    have hr : (ι (k + 1) ∘ Fin.snoc (embs k ∘ a₀) (embs k c₀)) = Fin.snoc a c := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Function.comp_apply, Fin.snoc_last, hι_emb]; exact hc₀
      · simp only [Function.comp_apply, Fin.snoc_castSucc, hι_emb]; exact congrFun ha₀ j
    rwa [hl, hr] at hd₂
  -- Properties of limit ordinals and V_α transferred from V0 to M
  have hα_cntLim : IsCountableLimitOrdinal M α :=
    (holds1_fmlCntLim0 M α).mp (hα_p fmlCntLim hcntP)
  have hα_lim : IsLimitOrdinal M α := hα_cntLim.1
  have hdir := m_dir helem
  have hsum0 := m_sum0 helem
  have hv_ex := m_v_ex helem
  have hord_mem := m_ord_mem helem
  have hsucc_ex := m_succ_ex helem
  have hv_ssub := m_v_ssub helem
  have hsucc_mono := m_succ_mono helem
  have hv_lim_mem := m_v_lim_mem helem
  have hsucc_lt_lim := m_succ_lt_lim helem
  -- Build a strictly increasing cofinal sequence αseq : ℕ → M below α of the same 1-type as α
  have : Nonempty {ξ : M // IsMem M ξ α} :=
    let ⟨y, hy⟩ := hα_lim.2.1; ⟨⟨y, hy⟩⟩
  obtain ⟨ξs, hξs⟩ := exists_surjective_nat {ξ : M // IsMem M ξ α}
  let αseq : ℕ → {w : M // IsMem M w α ∧ SameType M ![α] ![w]} := fun n =>
    Nat.rec
      (let h := hcof (ξs 0).1 (ξs 0).2; ⟨h.choose, h.choose_spec.2.1, h.choose_spec.2.2⟩)
      (fun m prev =>
        let hm := hdir α hα_lim prev.1 (ξs (m + 1)).1 prev.2.1 (ξs (m + 1)).2
        let hw := hcof hm.choose hm.choose_spec.1
        ⟨hw.choose, hw.choose_spec.2.1, hw.choose_spec.2.2⟩) n
  have hαseq_mono : ∀ n : ℕ, IsMem M (αseq n).1 (αseq (n + 1)).1 := fun n => by
    let hm := hdir α hα_lim (αseq n).1 (ξs (n + 1)).1 (αseq n).2.1 (ξs (n + 1)).2
    let hw := hcof hm.choose hm.choose_spec.1
    have hord_w : IsVonNeumannOrdinal M (αseq (n + 1)).1 := hord_mem α _ hα_lim.1 (αseq (n + 1)).2.1
    exact hord_w.1 hm.choose (αseq n).1 hw.choose_spec.1 hm.choose_spec.2.1
  have hαseq_cof : ∀ n : ℕ, IsMem M (ξs n).1 (αseq n).1 := fun n => by
    cases n with
    | zero => exact (hcof (ξs 0).1 (ξs 0).2).choose_spec.1
    | succ m =>
      let hm := hdir α hα_lim (αseq m).1 (ξs (m + 1)).1 (αseq m).2.1 (ξs (m + 1)).2
      let hw := hcof hm.choose hm.choose_spec.1
      have hord_w : IsVonNeumannOrdinal M (αseq (m + 1)).1 :=
        hord_mem α _ hα_lim.1 (αseq (m + 1)).2.1
      exact hord_w.1 hm.choose (ξs (m + 1)).1 hw.choose_spec.1 hm.choose_spec.2.2
  choose j hj using fun n : ℕ => exists_aut_of_homogeneous M hhom α (αseq n).1 (αseq n).2.2
  obtain ⟨e, he⟩ := hZF.2.1
  have he_ord : IsVonNeumannOrdinal M e :=
    ⟨fun _ _ h => (he _ h).elim, fun _ h => (he _ h).elim⟩
  obtain ⟨vα, hvα⟩ := hv_ex α hα_lim.1
  have hj_ord : ∀ n : ℕ, IsVonNeumannOrdinal M (j n α) := fun n =>
    hord_mem α _ hα_lim.1 ((hj n).symm ▸ (αseq n).2.1)
  choose vj hvj using fun n : ℕ => hv_ex (j n α) (hj_ord n)
  choose sj hsj_ord hsj using fun n : ℕ => hsucc_ex (j n α) (hj_ord n)
  choose vjSucc hvjSucc using fun n : ℕ => hv_ex (sj n) (hsj_ord n)
  refine ⟨M, inferInstance, inferInstance, hZF, j, α, e, α, vα, vj, vjSucc,
    hα_lim, he_ord, hα_cntLim, hsum0 α e hα_lim.1 he, hvα, ?_, ?_⟩
  · intro n
    have hjlt : IsMem M (j n α) α := by rw [hj n]; exact (αseq n).2.1
    have hjstep : IsMem M (j n α) (j (n + 1) α) := by
      rw [hj n, hj (n + 1)]; exact hαseq_mono n
    refine ⟨hjlt, hvj n,
      hv_ssub (j n α) α (vj n) vα (hj_ord n) hα_lim.1 hjlt (hvj n) hvα,
      ⟨sj n, hsj n, hvjSucc n⟩,
      hv_ssub (sj n) (sj (n + 1)) (vjSucc n) (vjSucc (n + 1)) (hsj_ord n) (hsj_ord (n + 1))
        (hsucc_mono (j n α) (j (n + 1) α) (sj n) (sj (n + 1)) (hj_ord n) (hj_ord (n + 1))
          hjstep (hsj n) (hsj (n + 1))) (hvjSucc n) (hvjSucc (n + 1))⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨ξ, u, hξ, hu, hxu⟩ := hv_lim_mem α vα x hα_lim hvα hx
      obtain ⟨n, hn⟩ := hξs ⟨ξ, hξ⟩
      have hξn : IsMem M ξ (j n α) := by
        rw [hj n]
        have : (ξs n).1 = ξ := congrArg Subtype.val hn
        rw [← this]; exact hαseq_cof n
      have hξ_ord : IsVonNeumannOrdinal M ξ := hord_mem α ξ hα_lim.1 hξ
      have hξs_lt : IsMem M ξ (sj n) := (hsj n ξ).mpr (Or.inl hξn)
      exact ⟨n, (hv_ssub ξ (sj n) u (vjSucc n) hξ_ord (hsj_ord n) hξs_lt hu (hvjSucc n)).1 x hxu⟩
    · rintro ⟨n, hx⟩
      have hjlt : IsMem M (j n α) α := by rw [hj n]; exact (αseq n).2.1
      have hslt : IsMem M (sj n) α := hsucc_lt_lim α (j n α) (sj n) hα_lim hjlt (hsj n)
      exact (hv_ssub (sj n) α (vjSucc n) vα (hsj_ord n) hα_lim.1 hslt (hvjSucc n) hvα).1 x hx

end MO386467

theorem OMA.solution : type_of% @OMA.S_mo_386467.main :=
  MO386467.proof_main
