import Mathlib

/-! MO 483128. For a fixed continuous self-map of one compact interval,
the index on admissible opens takes every nonnegative integer value.
The interval index rules below are the restrictions of the usual Brown-Dold
index properties to the open sets and admissible homotopies used here.
The explicit one-dimensional signed degree is also computed independently.
Excision gives the converse boundedness criterion when the fixed set is
a finite union of connected sets. -/

namespace OMA.S_mo_483128
open Set

abbrev unitSeg := Set.Icc (0:ℝ) 1

noncomputable def oscillate (x : ℝ) : ℝ :=
  x + (x * (1-x)) * Real.sin (Real.pi / (2*x))

noncomputable def leftEnd (k : ℕ) : ℝ := 1/(4*(k:ℝ)+5)
noncomputable def rightEnd (k : ℕ) : ℝ := 1/(4*(k:ℝ)+3)
def window (k : ℕ) : Set ℝ := Ioo (leftEnd k) (rightEnd k)
def windows : ℕ → Set ℝ
  | 0 => ∅
  | n+1 => windows n ∪ window n

def admissible (f : ℝ → ℝ) (U : Set ℝ) : Prop :=
  IsOpen U ∧ U ⊆ Ioo 0 1 ∧ ∀ x ∈ frontier U, f x≠x

/-- The restrictions of the fixed point index axioms to interior opens of the unit interval.
All maps mentioned in the application are continuous self-maps of the interval. -/
structure IndexRules (I : (ℝ → ℝ) → Set ℝ → ℤ) : Prop where
  empty : ∀ f, I f ∅=0
  constant : ∀ {c a b : ℝ}, 0<a → a<c → c<b → b<1 → I (fun _ => c) (Ioo a b)=1
  add : ∀ {f U V}, Continuous f → MapsTo f unitSeg unitSeg →
    admissible f U → admissible f V → Disjoint U V → admissible f (U∪V) →
    I f (U∪V)=I f U + I f V
  homotopy : ∀ {f g : ℝ → ℝ} {a b : ℝ} (H : ℝ × ℝ → ℝ),
    0<a → a<b → b<1 → Continuous H →
    (∀ t∈unitSeg, MapsTo (fun x => H (t,x)) unitSeg unitSeg) →
    (∀ x∈unitSeg, H (0,x)=f x) → (∀ x∈unitSeg, H (1,x)=g x) →
    (∀ t∈unitSeg, H (t,a)≠a ∧ H (t,b)≠b) → I f (Ioo a b)=I g (Ioo a b)

/-- An admissible open set in an ambient space, for a given fixed point set F. -/
def avoids {X : Type*} [TopologicalSpace X] (F U : Set X) : Prop :=
  IsOpen U ∧ Disjoint F (frontier U)

noncomputable def localDegree (f : ℝ → ℝ) (a b : ℝ) : ℤ :=
  (if f b<b then 1 else 0) - (if f a<a then 1 else 0)


theorem main :
    Continuous oscillate ∧ MapsTo oscillate unitSeg unitSeg ∧
    (∀ n, admissible oscillate (windows n)) ∧
    (∀ I, IndexRules I → ∀ n, I oscillate (windows n)=(n:ℤ)) ∧
    (∀ n, ∑ k ∈ Finset.range n, localDegree oscillate (leftEnd k) (rightEnd k)=(n:ℤ)) ∧
    (∀ (X : Type) [TopologicalSpace X] (F : Set X) (m : ℕ) (C : Fin m → Set X),
      F=⋃ i, C i → (∀ i, IsPreconnected (C i)) → ∀ v : Set X → ℤ,
      (∀ U V, avoids F U → avoids F V → F∩U=F∩V → v U=v V) →
      ∃ M : ℤ, ∀ U, avoids F U → |v U|<M) := by
  sorry

end OMA.S_mo_483128
