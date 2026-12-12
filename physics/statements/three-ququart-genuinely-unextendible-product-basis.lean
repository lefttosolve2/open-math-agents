import Mathlib

/-!
Formal statement of the physics problem three-ququart-genuinely-unextendible-product-basis:
Can 24 product states form a genuinely unextendible basis for three ququarts?
https://lefttosolve.com/physics/p/three-ququart-genuinely-unextendible-product-basis

Let $A = B = C = \mathbb{C}^4$ with the standard Hermitian inner product and let
$H = A \otimes B \otimes C$ have the induced product inner product. Does $H$ contain 24 pairwise
orthogonal nonzero vectors $a_i \otimes b_i \otimes c_i$ whose common orthogonal complement
contains no nonzero vector that is product across any of the cuts $A|BC$, $B|CA$, or $C|AB$?

For each cut $X|YZ$, require that for every nonzero $u \in X$ and every nonzero
$w \in Y \otimes Z$, there is an index $i$ with
$\langle u, x_i \rangle \langle w, y_i \otimes z_i \rangle \ne 0$, where $(x_i, y_i, z_i)$ is the
corresponding cyclic permutation of $(a_i, b_i, c_i)$.

The body of `main` stays `sorry`: people review the statement word by word before any proof counts.
Written by @mrkengos.
-/

namespace OMA.Physics.three_ququart_genuinely_unextendible_product_basis

/-- Standard Hermitian inner product on $\mathbb{C}^4$:
$\langle u, v \rangle = \sum_{k=0}^3 \overline{u_k} v_k$. -/
def inner4 (u v : Fin 4 → ℂ) : ℂ :=
  ∑ k : Fin 4, star (u k) * v k

/-- Tensor product of two vectors in $\mathbb{C}^4$, represented on $\mathrm{Fin}\,4 \times \mathrm{Fin}\,4$. -/
def tensor2 (y z : Fin 4 → ℂ) : Fin 4 × Fin 4 → ℂ :=
  fun p => y p.1 * z p.2

/-- Standard Hermitian inner product on $\mathbb{C}^4 \otimes \mathbb{C}^4$:
$\langle w, v \rangle = \sum_{p} \overline{w_p} v_p$. -/
def inner16 (w v : Fin 4 × Fin 4 → ℂ) : ℂ :=
  ∑ p : Fin 4 × Fin 4, star (w p) * v p

/-- Unextendibility across one bipartition $X|YZ$: for every nonzero $u \in \mathbb{C}^4$ and
every nonzero $w \in \mathbb{C}^4 \otimes \mathbb{C}^4$, there exists $i \in \mathrm{Fin}\,24$
such that $\langle u, x_i \rangle \langle w, y_i \otimes z_i \rangle \ne 0$. -/
def UnextendibleAcrossCut (x y z : Fin 24 → (Fin 4 → ℂ)) : Prop :=
  ∀ (u : Fin 4 → ℂ) (w : Fin 4 × Fin 4 → ℂ),
    u ≠ 0 → w ≠ 0 → ∃ i : Fin 24, inner4 u (x i) * inner16 w (tensor2 (y i) (z i)) ≠ 0

/-- A family of 24 product states $a_i \otimes b_i \otimes c_i \in (\mathbb{C}^4)^{\otimes 3}$
is a genuinely unextendible product basis (GUPB) if each product vector is nonzero, the 24 vectors
are pairwise orthogonal, and the family is unextendible across all three bipartitions
$A|BC$, $B|CA$, and $C|AB$. -/
def IsGUPB24 (a b c : Fin 24 → (Fin 4 → ℂ)) : Prop :=
  (∀ i : Fin 24, a i ≠ 0 ∧ b i ≠ 0 ∧ c i ≠ 0) ∧
  (∀ i j : Fin 24, i ≠ j →
    inner4 (a i) (a j) * inner4 (b i) (b j) * inner4 (c i) (c j) = 0) ∧
  UnextendibleAcrossCut a b c ∧
  UnextendibleAcrossCut b c a ∧
  UnextendibleAcrossCut c a b

/-- There exist 24 product states in $(\mathbb{C}^4)^{\otimes 3}$ forming a genuinely unextendible
product basis. -/
theorem main :
    ∃ (a b c : Fin 24 → (Fin 4 → ℂ)), IsGUPB24 a b c := by
  sorry

end OMA.Physics.three_ququart_genuinely_unextendible_product_basis
