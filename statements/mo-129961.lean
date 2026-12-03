import Mathlib

/-! Source: https://mathoverflow.net/questions/129961

This treats the independence-oracle question explicitly posed by the author in the
comments. A transcript queried against two finite matroids cannot decide whether
all maximal common independent sets contain a distinguished element if fewer than
the indicated number of queries have been asked of the first oracle. The second
oracle is unchanged. This also applies to deterministic adaptive querying.
-/

namespace OMA.S_mo_129961

def FiniteMatroidOracle {E : Type} [DecidableEq E] (P : Finset E → Prop) : Prop :=
  P ∅ ∧
  (∀ I J, I ⊆ J → P J → P I) ∧
  (∀ I J, P I → P J → I.card < J.card → ∃ e ∈ J, e ∉ I ∧ P (insert e I))

def InEveryMaximalCommon {E : Type} [DecidableEq E]
    (P Q : Finset E → Prop) (x : E) : Prop :=
  ∀ I, P I → Q I → (∀ J, I ⊆ J → P J → Q J → J = I) → x ∈ I

theorem main :
    ∀ {E : Type} [Fintype E] [DecidableEq E] (x : E) (k : ℕ),
      ∃ P Q : Finset E → Prop,
        FiniteMatroidOracle P ∧ FiniteMatroidOracle Q ∧ InEveryMaximalCommon P Q x ∧
        ∀ queries : Finset (Finset E), queries.card < (Fintype.card E - 1).choose k →
        ∃ P' : Finset E → Prop,
          FiniteMatroidOracle P' ∧ (∀ I ∈ queries, P I ↔ P' I) ∧
          ¬ InEveryMaximalCommon P' Q x := by
  sorry

end OMA.S_mo_129961
