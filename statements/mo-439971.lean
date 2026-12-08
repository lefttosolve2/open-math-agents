import Mathlib

/-!
# Comparing Mathias forcing notions relative to various filters

Source: https://mathoverflow.net/questions/439971
Credit: @bufoproover

Here ω is ℕ, starting at zero. Filters on ω are proper and free: they
contain every cofinite set. They need not be ultrafilters. A condition in
M(F) is a pair (s, X) with s a finite subset of ω and X belonging to F.
Every element of X must be strictly greater than every element of s;
the empty stem imposes no restriction. The condition (s, X) is stronger
than (t, Y) exactly when t ⊆ s, X ⊆ Y, and s \ t ⊆ Y.

The canonical real is the union of the stems in the generic filter. It is
an infinite pseudointersection of F, meaning it has finite difference from
each member of F. The post asks:

1. If F ⊆ G in the same ground model, when is the canonical M(G) real
   also M(F)-generic over that model? The criterion is F = G.
2. Let P be an auxiliary forcing and let (Xᵢ)ᵢ∈I be names for new infinite
   subsets of ω, with I an arbitrary ground-model index set. Suppose P
   forces that F together with these reals generates a proper filter H.
   In the P-extension, when does the canonical M(H) real give a generic
   for the original M(F), or equivalently, when is the natural inclusion
   complete over the ground model? The criterion is that every ground-model
   family of finite subsets of ω that has a member contained in each set
   of F still has a member contained in each set of H.

Completeness over the ground model means that each ground-model dense
subset of M(F) is predense in the larger forcing: every larger condition
has a common strengthening with some member of that dense subset. Dense
means that every condition has a strengthening in the subset.

For the second question, B is the Boolean completion of the auxiliary
forcing. The function X i n is the Boolean value of n belonging to Xᵢ.
The hypothesis on generation says that each A in F intersected with any
finite subfamily of the named reals is forced unbounded in ω. These
intersections form a base for H. For a stem s, trimming such a base set
above s gives the reservoirs of a dense family of M(H) conditions.
All quantifiers over the old conditions, dense sets, and families of
finite sets are ground-model quantifiers. The second criterion is an equality
of Boolean truth values, so it applies in the auxiliary extension without
requiring that the embedding hold in every auxiliary extension.
-/

namespace OMA.S_mo_439971

def stemTail (s : Finset ℕ) : Set ℕ :=
  {n | ∀ k ∈ s, k < n}

abbrev MathiasCondition (F : Filter ℕ) :=
  {p : Finset ℕ × Set ℕ // p.2 ∈ F ∧ p.2 ⊆ stemTail p.1}

def MathiasLE {F G : Filter ℕ} (p : MathiasCondition F)
    (q : MathiasCondition G) : Prop :=
  q.val.1 ⊆ p.val.1 ∧
    p.val.2 ⊆ q.val.2 ∧
    ((p.val.1 \ q.val.1 : Finset ℕ) : Set ℕ) ⊆ q.val.2

def MathiasDense {F : Filter ℕ} (D : Set (MathiasCondition F)) : Prop :=
  ∀ p : MathiasCondition F, ∃ d ∈ D, MathiasLE d p

def ForcesCanonicalGeneric (F G : Filter ℕ) : Prop :=
  ∀ D : Set (MathiasCondition F), MathiasDense D →
    ∀ p : MathiasCondition G, ∃ d ∈ D, ∃ q : MathiasCondition G,
      MathiasLE q p ∧ MathiasLE q d

def NewRealNames {B : Type*} [CompleteBooleanAlgebra B] {I : Type*}
    (X : I → ℕ → B) : Prop := by
  classical
  exact ∀ (i : I) (A : Set ℕ),
    (⨅ (n : ℕ), if n ∈ A then X i n else (X i n)ᶜ) = ⊥

noncomputable def generatesProperValue {B : Type*} [CompleteBooleanAlgebra B]
    {I : Type*} (F : Filter ℕ) (X : I → ℕ → B) : B :=
  ⨅ (A : Set ℕ) (_ : A ∈ F) (J : Finset I) (k : ℕ),
    ⨆ (n : ℕ) (_ : k < n) (_ : n ∈ A),
      ⨅ (i : I) (_ : i ∈ J), X i n

noncomputable def finiteContainmentValue {B : Type*} [CompleteBooleanAlgebra B]
    {I : Type*} (X : I → ℕ → B) (J : Finset I) (u : Finset ℕ) : B :=
  ⨅ (i : I) (_ : i ∈ J) (n : ℕ) (_ : n ∈ u), X i n

noncomputable def compatibilityValue {B : Type*} [CompleteBooleanAlgebra B]
    {I : Type*} {F : Filter ℕ} (X : I → ℕ → B) (s : Finset ℕ)
    (A : Set ℕ) (J : Finset I) (d : MathiasCondition F) : B :=
  (⨆ (_ : d.val.1 ⊆ s)
      (_ : ((s \ d.val.1 : Finset ℕ) : Set ℕ) ⊆ d.val.2), (⊤ : B)) ⊔
  (⨆ (_ : s ⊆ d.val.1)
      (_ : ((d.val.1 \ s : Finset ℕ) : Set ℕ) ⊆ A ∩ stemTail s),
    finiteContainmentValue X J (d.val.1 \ s))

noncomputable def completeInExtensionValue {B : Type*} [CompleteBooleanAlgebra B]
    {I : Type*} (F : Filter ℕ) (X : I → ℕ → B) : B :=
  ⨅ (D : Set (MathiasCondition F)) (_ : MathiasDense D)
      (s : Finset ℕ) (A : Set ℕ) (_ : A ∈ F) (J : Finset I),
    ⨆ (d : MathiasCondition F) (_ : d ∈ D), compatibilityValue X s A J d

def PositiveFamily (F : Filter ℕ) (U : Set (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∃ u ∈ U, (u : Set ℕ) ⊆ A

noncomputable def preservesPositiveFamiliesValue {B : Type*} [CompleteBooleanAlgebra B]
    {I : Type*} (F : Filter ℕ) (X : I → ℕ → B) : B :=
  ⨅ (U : Set (Finset ℕ)) (_ : PositiveFamily F U)
      (A : Set ℕ) (_ : A ∈ F) (J : Finset I),
    ⨆ (u : Finset ℕ) (_ : u ∈ U) (_ : (u : Set ℕ) ⊆ A),
      finiteContainmentValue X J u

theorem main :
    (∀ (F G : Filter ℕ),
      F.NeBot → G.NeBot →
      F ≤ Filter.cofinite → G ≤ Filter.cofinite →
      F.sets ⊆ G.sets →
      (ForcesCanonicalGeneric F G ↔ F = G)) ∧
    (∀ (B : Type*) [CompleteBooleanAlgebra B] [Nontrivial B]
      (I : Type*) (F : Filter ℕ) (X : I → ℕ → B),
      F.NeBot → F ≤ Filter.cofinite →
      NewRealNames X → generatesProperValue F X = ⊤ →
      completeInExtensionValue F X = preservesPositiveFamiliesValue F X) := by
  sorry

end OMA.S_mo_439971
