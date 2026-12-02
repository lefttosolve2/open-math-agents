import Mathlib

/- Source: https://mathoverflow.net/questions/459636
The second question asks whether the set of parafinite congruences of a
countable algebra in a finite language can fail to be a countable union
of sets closed in the congruence space. The first question asks about
non-Borelness. A coloring by finitely many colors describes an arbitrary
equivalence relation with finitely many classes by equality of colors. -/

namespace OMA.S_mo_459636

structure Algebra (X : Type) where
  symbols : ℕ
  arity : Fin symbols → ℕ
  op : (i : Fin symbols) → (Fin (arity i) → X) → X

def Cong {X : Type} (A : Algebra X) (R : X → X → Prop) : Prop :=
  Equivalence R ∧ ∀ i u v, (∀ j, R (u j) (v j)) → R (A.op i u) (A.op i v)

def Parafinite {X : Type} (A : Algebra X) (R : X → X → Prop) : Prop :=
  Cong A R ∧ ∃ (k : ℕ) (c : X → Fin k),
    (∀ x y, R x y → c x = c y) ∧
    ∀ T : X → X → Prop, Cong A T → (∀ x y, T x y → c x = c y) →
      ∀ x y, T x y → R x y

def Fs {X : Type} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ S = ⋃ n, F n

def CongSpace (A : Algebra ℕ) :=
  {r : ℕ × ℕ → Bool // Cong A (fun x y => r (x, y) = true)}

instance (A : Algebra ℕ) : TopologicalSpace (CongSpace A) :=
  inferInstanceAs (TopologicalSpace {r : ℕ × ℕ → Bool // Cong A (fun x y => r (x, y) = true)})

theorem main : ∃ A : Algebra ℕ, ¬ Fs
    {r : CongSpace A | Parafinite A (fun x y => r.val (x, y) = true)} := by
  sorry

end OMA.S_mo_459636
