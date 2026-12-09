import Mathlib

/-!
# Simple integral fusion rings of rank four
Source: https://mathoverflow.net/questions/463008

The post asks whether there are infinitely many simple integral fusion rings of rank four
and whether any such ring is 1-Frobenius. The answers are yes and no, respectively, as
shown by Dong, Palcoux and Plessis in Classification of vanishing fusion rings of rank four,
Theorems 1.6 and 1.7, https://arxiv.org/html/2610.22000v2. The supplied post has no answers.

The four basis elements are indexed by Fin 4, with 0 the unit. The structure constants
encode the product in the distinguished basis. The positive dimension homomorphism is
the Frobenius–Perron dimension, since its values give a positive eigenvector for every basis
multiplication matrix. Simplicity is closure of no proper nontrivial subset of the basis
under products and duality. Based isomorphisms preserve the dimension homomorphism, which
is intrinsic. The theorem gives a pairwise nonisomorphic sequence and rules out simultaneous
divisibility of the global dimension by all four basis dimensions.
-/

namespace OMA.S_mo_463008

open scoped BigOperators

structure IntegralFusion where
  coeff : Fin 4 → Fin 4 → Fin 4 → ℤ
  dual : Fin 4 → Fin 4
  dim : Fin 4 → ℤ
  nonneg (i j k : Fin 4) : 0 ≤ coeff i j k
  involutive : Function.Involutive dual
  unit_left (i j : Fin 4) : coeff 0 i j = if i = j then 1 else 0
  unit_right (i j : Fin 4) : coeff i 0 j = if i = j then 1 else 0
  dual_unit (i j : Fin 4) : coeff i j 0 = if dual i = j then 1 else 0
  reciprocity_left (i j k : Fin 4) : coeff i j k = coeff (dual i) k j
  reciprocity_right (i j k : Fin 4) : coeff i j k = coeff k (dual j) i
  assoc (i j k l : Fin 4) :
    ∑ t, coeff i j t * coeff t k l = ∑ t, coeff j k t * coeff i t l
  dim_pos (i : Fin 4) : 0 < dim i
  dim_unit : dim 0 = 1
  dim_dual (i : Fin 4) : dim (dual i) = dim i
  dim_mul (i j : Fin 4) : ∑ k, coeff i j k * dim k = dim i * dim j

def IntegralFusion.Simple (R : IntegralFusion) : Prop :=
  ∀ S : Set (Fin 4), 0 ∈ S → (∀ i ∈ S, R.dual i ∈ S) →
    (∀ i ∈ S, ∀ j ∈ S, ∀ k, R.coeff i j k ≠ 0 → k ∈ S) →
    S ⊆ {0} ∨ S = Set.univ

def IntegralFusion.Isomorphic (R T : IntegralFusion) : Prop :=
  ∃ e : Equiv.Perm (Fin 4), e 0 = 0 ∧ (∀ i, e (R.dual i) = T.dual (e i)) ∧
    (∀ i j k, R.coeff i j k = T.coeff (e i) (e j) (e k)) ∧
    (∀ i, R.dim i = T.dim (e i))

def IntegralFusion.globalDim (R : IntegralFusion) : ℤ := ∑ i, R.dim i ^ 2

theorem main :
    (∃ family : ℕ → IntegralFusion, (∀ n, (family n).Simple) ∧
      ∀ m n, m ≠ n → ¬ (family m).Isomorphic (family n)) ∧
    (∀ R : IntegralFusion, R.Simple → ¬ (∀ i, R.dim i ∣ R.globalDim)) := by
  sorry

end OMA.S_mo_463008
