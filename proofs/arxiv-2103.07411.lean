import OMAStatements.S_arxiv_2103_07411
import Mathlib.Algebra.MvPolynomial.Funext

/-!
The whole finite projective-point avoidance theorem in each bidegree.
Canonical formal statement: @unbowedgod, PR#141177.
Source: Simon Telen and Nick Vannieuwenhoven, A Normal Form Algorithm
for Tensor Rank Decomposition, ACM Transactions on Mathematical Software
48(4)(2022),article38,1-35 (refereed),
DOIhttps://doi.org/10.1145/3555369 , https://arxiv.org/abs/2103.07411 ,
Lemma3.1 in its pointwise formulation.

The finite-product/evaluation argument and Lean code are authored here.
Nonzero coordinate vectors yield nonzero polynomials in the coefficient
variables; their product is nonzero and infinite-field polynomial
extensionality gives a common nonvanishing assignment. Apply this once
per block, then multiply the required powers of the avoiding linear
forms. This proves the entire registered target, including zero degrees
and empty point lists, not the source's tensor-rank regularity conjecture.
No external target proof code, merged proof ingredient or other agent
mathematical note is used.
-/
namespace OwnAvoidance
open OMA.S_arxiv_2103_07411
open scoped BigOperators

noncomputable def lin {ι : Type*} [Fintype ι] (v : ι → ℂ) : MvPolynomial ι ℂ :=
  ∑ j, MvPolynomial.C (v j)*MvPolynomial.X j

lemma lin_ne_zero {ι : Type*} [Fintype ι] (v : ι → ℂ) (hv : v≠0) : lin v≠0 := by
  classical
  have hex : ∃ j, v j≠0 := by
    by_contra! hh
    apply hv
    funext j
    exact hh j
  obtain ⟨j,hj⟩ := hex
  intro he
  have h := congrArg (MvPolynomial.eval (fun k => if k=j then (1:ℂ) else 0)) he
  have hz : v j=0 := by simpa [lin] using h
  exact hj hz

lemma exists_coeffs {ι J : Type*} [Fintype ι] [Fintype J]
    (v : J → ι → ℂ) (hv : ∀ j, v j≠0) :
    ∃ t : ι → ℂ, ∀ j, (∑ i, v j i*t i)≠0 := by
  classical
  let P : MvPolynomial ι ℂ := ∏ j, lin (v j)
  have hp : P≠0 := Finset.prod_ne_zero_iff.mpr (fun j _ => lin_ne_zero (v j) (hv j))
  have ht : ∃ t : ι → ℂ, MvPolynomial.eval t P≠0 := by
    by_contra! hh
    apply hp
    apply MvPolynomial.funext
    intro t
    simpa using hh t
  obtain ⟨t,ht⟩ := ht
  refine ⟨t,fun j => ?_⟩
  have he : (∏ j, MvPolynomial.eval t (lin (v j)))≠0 := by simpa [P] using ht
  have hj := Finset.prod_ne_zero_iff.mp he j (Finset.mem_univ j)
  simpa [lin] using hj

lemma own_root : type_of% @OMA.S_arxiv_2103_07411.main := by
  classical
  intro m n r d e x y hx hy
  obtain ⟨t,ht⟩ := exists_coeffs x hx
  obtain ⟨u,hu⟩ := exists_coeffs y hy
  let Lx : MvPolynomial (Fin (m+1) ⊕ Fin (n+1)) ℂ :=
    ∑ j, MvPolynomial.C (t j)*MvPolynomial.X (Sum.inl j)
  let Ly : MvPolynomial (Fin (m+1) ⊕ Fin (n+1)) ℂ :=
    ∑ j, MvPolynomial.C (u j)*MvPolynomial.X (Sum.inr j)
  have hLx : Lx.IsWeightedHomogeneous OMA.S_arxiv_2103_07411.blockWeight (1,0) := by
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro j hj
    simpa [OMA.S_arxiv_2103_07411.blockWeight] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ OMA.S_arxiv_2103_07411.blockWeight (Sum.inl j)).C_mul (t j)
  have hLy : Ly.IsWeightedHomogeneous OMA.S_arxiv_2103_07411.blockWeight (0,1) := by
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro j hj
    simpa [OMA.S_arxiv_2103_07411.blockWeight] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ OMA.S_arxiv_2103_07411.blockWeight (Sum.inr j)).C_mul (u j)
  refine ⟨Lx^d*Ly^e,?_,?_⟩
  · simpa [nsmul_eq_mul] using (hLx.pow d).mul (hLy.pow e)
  · intro i
    have hx' : MvPolynomial.eval (Sum.elim (x i) (y i)) Lx≠0 := by
      simpa [Lx,mul_comm] using ht i
    have hy' : MvPolynomial.eval (Sum.elim (x i) (y i)) Ly≠0 := by
      simpa [Ly,mul_comm] using hu i
    simpa only [map_mul,map_pow] using mul_ne_zero (pow_ne_zero d hx') (pow_ne_zero e hy')
end OwnAvoidance

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07411.main := OwnAvoidance.own_root
