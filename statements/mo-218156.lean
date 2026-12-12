import Mathlib

/-!
# Universal honest witness domains and sampling coNP sets

Source: https://mathoverflow.net/questions/218156
Credit: @treybeathard-jpg

A witness-domain sampler has a polynomial-time decidable domain and a
polynomial-time extractor whose range on that domain is the language.
Honesty bounds both word lengths by one polynomial. Inputs outside the
domain can be rejected. Full support has no uniformity, lower-probability,
or expected-rejection-time requirement. In particular, the set of honest
ranges of total extractors on all words differs from this notion.

Here all words are binary. Polynomial-time recognizers, transducers, and
verifiers use Mathlib's multitape Turing machine predicate on the explicit
encodings. The elementary machine-programming rules, uniform bounded trace
verification, and compilation of the displayed finite checking routines
are exposed as hypotheses. The statement otherwise gives the usual
verifier definition of NP and polynomial-time many-one completeness.
The witness tables encode their clock in unary. Each row certifies a
maximum accepted length and can carry an optional preferred witness.

With the witness-domain convention, all coNP languages are samplable
exactly when NP is closed under complementation. A common honest witness
domain forces every NP-complete language to hit each interval [n,p(n)]
for some polynomial p depending on the language. Under NP closure under
complement, that length condition is also sufficient. In particular,
P = NP rules out the proposed universal domain. Polynomial-time
isomorphism of all complete languages is a separate sufficient condition.

Strict length-increase means that every accepted input has strictly smaller
length than its output. For all NP-complete languages considered in the
source, a single complete language containing the empty word already
obstructs that requirement. The final clause isolates the issue with an
honest total extractor on every input, even for a singleton language.
-/

namespace OMA.S_mo_218156

open Set Polynomial

abbrev Word := List Bool

abbrev Language := Set Word

abbrev Bound := Polynomial ℕ

def unary (n : ℕ) : Word := List.replicate n true ++ [false]

def query (i n k : ℕ) : Word := unary i ++ unary n ++ unary k

def pairCode (x w : Word) : Word := unary x.length ++ x ++ w

structure Row where
  best : Option (Word × Word)
  negative : Word
  preferred : Option (Word × Word)

def rank (row : Row) : ℕ := (row.best.map fun p => p.1.length + 1).getD 0

structure Table where
  budget : ℕ
  rows : List Row

def PolynomialMap (f : Word → Word) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime id id f)

def PolynomialLanguage (A : Language) : Prop :=
  ∃ f : Word → Bool, Nonempty (Turing.TM2ComputableInPolyTime id (fun b => [b]) f) ∧
    ∀ x, x ∈ A ↔ f x = true

def PolynomialRelation (R : Word → Word → Prop) : Prop :=
  ∃ f : Word × Word → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (fun x => pairCode x.1 x.2) (fun b => [b]) f) ∧
    ∀ x w, R x w ↔ f (x, w) = true

structure Runtime : Prop where
  output_bound : ∀ f, PolynomialMap f → ∃ p : Bound, ∀ x, (f x).length ≤ p.eval x.length
  compose : ∀ f g, PolynomialMap f → PolynomialMap g → PolynomialMap (f ∘ g)
  prepend : ∀ b : Bool, PolynomialMap (List.cons b)
  finite_language : ∀ A : Language, A.Finite → PolynomialLanguage A
  decision_map : ∀ A : Language, PolynomialLanguage A →
    ∃ f, PolynomialMap f ∧ ∀ x, x ∈ A ↔ f x = [true]
  decision_rel : ∀ A : Language, PolynomialLanguage A → PolynomialRelation (fun x _ => x ∈ A)
  diagonal_rel : ∀ W : Language, PolynomialLanguage W → ∀ f, PolynomialMap f →
    PolynomialRelation (fun z w => w ∈ W ∧ f w = z)
  tag_rel : ∀ r, PolynomialRelation r → ∀ b₀ b₁ : Bool,
    PolynomialRelation (fun x w => x = [] ∧ b₀ = true ∨ (∃ y, x = b₁ :: y ∧ r y w))
  dense_tag_rel : ∀ r, PolynomialRelation r →
    PolynomialRelation (fun x w => (∃ y, x = false :: y) ∨ (∃ y, x = true :: y ∧ r y w))
  bounded_rel : ∀ V, PolynomialRelation V → ∀ p : Bound,
    PolynomialRelation (fun x w => w.length ≤ p.eval x.length ∧ V x w)

abbrev Runtime.pMap (_M : Runtime) := PolynomialMap

abbrev Runtime.pDec (_M : Runtime) := PolynomialLanguage

abbrev Runtime.pRel (_M : Runtime) := PolynomialRelation

def InNP (M : Runtime) (A : Language) : Prop :=
  ∃ V : Word → Word → Prop, M.pRel V ∧ ∃ p : Bound,
    ∀ x, x ∈ A ↔ ∃ w, w.length ≤ p.eval x.length ∧ V x w

def NPComplete (M : Runtime) (C : Language) : Prop :=
  InNP M C ∧ ∀ A : Language, InNP M A →
    ∃ f : Word → Word, M.pMap f ∧ ∀ x, x ∈ A ↔ f x ∈ C

def Honest (W : Language) (f : Word → Word) : Prop :=
  ∃ p : Bound, ∀ w ∈ W, w.length ≤ p.eval (f w).length ∧ (f w).length ≤ p.eval w.length

def Samplable (M : Runtime) (A : Language) : Prop :=
  ∃ (W : Language) (f : Word → Word),
    M.pDec W ∧ M.pMap f ∧ Honest W f ∧ A = f '' W

def Universal (M : Runtime) : Prop :=
  ∃ W : Language, M.pDec W ∧ ∀ C : Language, NPComplete M C →
    ∃ f : Word → Word, M.pMap f ∧ Honest W f ∧ C = f '' W

def StrictUniversal (M : Runtime) : Prop :=
  ∃ W : Language, M.pDec W ∧ ∀ C : Language, NPComplete M C →
    ∃ f : Word → Word, M.pMap f ∧ Honest W f ∧ C = f '' W ∧
      Set.InjOn f W ∧ ∀ w ∈ W, w.length < (f w).length

def LengthDense (C : Language) : Prop :=
  ∃ p : Bound, ∀ n : ℕ, ∃ x ∈ C, n ≤ x.length ∧ x.length ≤ p.eval n

def Collapse (M : Runtime) : Prop := ∀ A : Language, InNP M A → InNP M Aᶜ

structure BoundedVerifier (M : Runtime) where
  accept : ℕ → ℕ → Word → Word → Prop
  acceptance_lengths : ∀ i N x w, accept i N x w → x.length ≤ N ∧ w.length ≤ N
  acceptance_mono : ∀ i {N N'} x w, N ≤ N' → accept i N x w → accept i N' x w
  enumerates : ∀ C : Language, InNP M C →
    ∃ (i : ℕ) (p : Bound),
      (∀ x, x ∈ C ↔ ∃ N w, accept i N x w) ∧
      ∀ x ∈ C, ∃ w, accept i (p.eval x.length) x w
  test_longer : M.pRel (fun q z => ∃ i N k x w, q = query i N k ∧ z = pairCode x w ∧
    k < x.length + 1 ∧ accept i N x w)

def chooseOutput (i : ℕ) (guard : Bound) (fallback : Word) (t : Table) : Word :=
  match t.rows[i]? with
  | none => fallback
  | some r =>
    let preferred := r.preferred.filter (fun p => decide (t.budget ≤ guard.eval p.1.length))
    ((preferred.or r.best).map Prod.fst).getD fallback

def readUnary : Word → Option (ℕ × Word)
  | [] => none
  | false :: tail => some (0, tail)
  | true :: tail => (readUnary tail).map fun (n, w) => (n + 1, w)

def frame (x : Word) : Word := unary x.length ++ x

def readFrame (w : Word) : Option (Word × Word) := do
  let (n, rest) ← readUnary w
  if n ≤ rest.length then some (rest.take n, rest.drop n) else none

def encodeOptional : Option (Word × Word) → Word
  | none => [false]
  | some (x, w) => true :: (frame x ++ frame w)

def readOptional : Word → Option (Option (Word × Word) × Word)
  | [] => none
  | false :: tail => some (none, tail)
  | true :: tail => do
      let (x, tail) ← readFrame tail
      let (w, tail) ← readFrame tail
      some (some (x, w), tail)

def encodeRow (r : Row) : Word :=
  encodeOptional r.best ++ frame r.negative ++ encodeOptional r.preferred

def readRow (w : Word) : Option (Row × Word) := do
  let (best, w) ← readOptional w
  let (negative, w) ← readFrame w
  let (preferred, w) ← readOptional w
  some (⟨best, negative, preferred⟩, w)

def readRows : ℕ → Word → Option (List Row × Word)
  | 0, w => some ([], w)
  | n + 1, w => do
      let (r, w) ← readRow w
      let (rs, w) ← readRows n w
      some (r :: rs, w)

def encodeTable (t : Table) : Word :=
  unary t.budget ++ unary t.rows.length ++ t.rows.flatMap encodeRow

def readTable (w : Word) : Option Table := do
  let (budget, w) ← readUnary w
  let (n, w) ← readUnary w
  let (rows, w) ← readRows n w
  if w.isEmpty then some ⟨budget, rows⟩ else none

def tableOutput (i : ℕ) (guard : Bound) (fallback : Word) (w : Word) : Word :=
  ((readTable w).map (chooseOutput i guard fallback)).getD fallback

def pairOutput (z : Word) : Word := ((readFrame z).map Prod.fst).getD []

def checkOptional (accept : ℕ → ℕ → Word → Word → Bool) (i N : ℕ) :
    Option (Word × Word) → Bool
  | none => true
  | some (x, w) => accept i N x w

def checkRow (accept : ℕ → ℕ → Word → Word → Bool) (rejectLonger : Word → Word → Bool)
    (p : Bound) (i N : ℕ) (r : Row) : Bool :=
  checkOptional accept i N r.best && checkOptional accept i N r.preferred &&
    decide (r.negative.length ≤ p.eval (query i N (rank r)).length) &&
    rejectLonger (query i N (rank r)) r.negative

def checkTable (accept : ℕ → ℕ → Word → Word → Bool) (rejectLonger : Word → Word → Bool)
    (p : Bound) (w : Word) : Bool :=
  match readTable w with
  | none => false
  | some t =>
    decide (encodeTable t = w) && decide (t.rows.length = t.budget + 1) &&
      t.rows.zipIdx.all fun (r, i) => checkRow accept rejectLonger p i t.budget r

structure TablePrograms (M : Runtime) (V : BoundedVerifier M) : Prop where
  acceptance_decider : ∃ accept : ℕ → ℕ → Word → Word → Bool,
    (∀ i N x w, accept i N x w = true ↔ V.accept i N x w) ∧
    ∀ R, M.pRel R → ∀ p : Bound, ∃ negative : Word → Word → Bool,
      (∀ x w, negative x w = true ↔ R x w) ∧
        M.pDec {w | checkTable accept negative p w = true}
  read : ∀ i guard fallback, M.pMap (tableOutput i guard fallback)

def checkWitness (test : Word → Word → Bool) (p : Bound) (z : Word) : Bool :=
  match readFrame z with
  | none => false
  | some (x, w) =>
    decide (pairCode x w = z) && decide (w.length ≤ p.eval x.length) && test x w

structure PairPrograms (M : Runtime) : Prop where
  validate : ∀ R, M.pRel R → ∀ p : Bound, ∃ test : Word → Word → Bool,
    (∀ x w, test x w = true ↔ R x w) ∧ M.pDec {z | checkWitness test p z = true}
  read : M.pMap pairOutput

def CompleteIsomorphisms (M : Runtime) : Prop :=
  ∀ A B : Language, NPComplete M A → NPComplete M B →
    ∃ e : Word ≃ Word, M.pMap e ∧ M.pMap e.symm ∧ e '' A = B

theorem main :
    ∀ (M : Runtime) (V : BoundedVerifier M), TablePrograms M V → PairPrograms M →
    (∃ C : Language, NPComplete M C) →
      (∀ A : Language, Samplable M A ↔ InNP M A) ∧
      ((∀ A : Language, InNP M Aᶜ → Samplable M A) ↔ Collapse M) ∧
      (Universal M → ∀ C : Language, NPComplete M C → LengthDense C) ∧
      ((Collapse M ∧ Universal M) ↔
        (Collapse M ∧ ∀ C : Language, NPComplete M C → LengthDense C)) ∧
      (CompleteIsomorphisms M → Universal M) ∧
      ((∀ C : Language, InNP M C → M.pDec C) → ¬ Universal M) ∧
      ¬ StrictUniversal M ∧
      ¬ (∃ f : Word → Word, Honest Set.univ f ∧ f '' Set.univ = {[]}) := by
  sorry

end OMA.S_mo_218156
