import OMAStatements.S_arxiv_2105_06043

/-!
The whole finite product-measure conditional-expectation composition.
Source: Kenichi Bannai and Makiko Sasada, A Decomposition Theorem of
Varadhan Type for Co-local Forms on Large Scale Interacting Systems,
arXiv2105.06043v1/v2,Lemma2.2, https://arxiv.org/abs/2105.06043 ,
DOI10.48550/arXiv.2105.06043. The cited arXiv version is a preprint.
The current metadata reports RIMS Kokyuroku Bessatsu B100(2026),3-28;
that edition's review status has not been independently verified here.
The v2 HTML title says Closed Co-local Forms. The site brief has no
other mathematical notes or canonical formalizer/PR credit.

The tensor-kernel argument and Lean code are authored here. Each kernel
is a coordinate product of agreement indicators or probability weights.
Finite product-of-sums factorizes convolution into four scalar membership
cases. This proves the whole finite operator identity, retaining all
hypotheses, not the source's L2 Varadhan-decomposition conjecture.
No external target proof code or merged proof ingredient is used.
-/
namespace OwnCondExp
open OMA.S_arxiv_2105_06043
open Finset
open scoped BigOperators

section
variable {S Λ : Type*} [Fintype S] [DecidableEq S] [Fintype Λ] [DecidableEq Λ]

def coordinate (ν : S → ℝ) (A : Finset Λ) (i : Λ) (u v : S) : ℝ :=
  if i∈A then (if v=u then 1 else 0) else ν v

def kernel (ν : S → ℝ) (A : Finset Λ) (η ξ : Λ → S) : ℝ :=
  ∏ i, coordinate ν A i (η i) (ξ i)

lemma kernel_eq (ν : S → ℝ) (A : Finset Λ) (η ξ : Λ → S) :
    kernel ν A η ξ = if ∀ i∈A, ξ i=η i then ∏ i∈Aᶜ,ν (ξ i) else 0 := by
  by_cases h : ∀ i∈A, ξ i=η i
  · rw [if_pos h]
    calc
      kernel ν A η ξ = ∏ i, if i∈Aᶜ then ν (ξ i) else 1 := by
        apply Finset.prod_congr rfl
        intro i hi
        by_cases ha : i∈A
        · simp [coordinate,ha,h i ha]
        · simp [coordinate,ha]
      _ = ∏ i∈Aᶜ,ν (ξ i) := Fintype.prod_ite_mem Aᶜ _
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i,hi,hne⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [coordinate,hi,hne])

lemma condExp_kernel (ν : S → ℝ) (A : Finset Λ) (f : (Λ → S) → ℝ) (η : Λ → S) :
    OMA.S_arxiv_2105_06043.condExp ν A f η = ∑ ξ, f ξ*kernel ν A η ξ := by
  simp only [OMA.S_arxiv_2105_06043.condExp,Finset.sum_filter,kernel_eq,mul_ite,mul_zero]

lemma kernel_comp (ν : S → ℝ) (hν : ∑ s,ν s=1) (A B : Finset Λ) (η ξ : Λ → S) :
    (∑ ζ : Λ → S, kernel ν A η ζ*kernel ν B ζ ξ)=kernel ν (A∩B) η ξ := by
  unfold kernel
  simp_rw [←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun i t =>
    coordinate ν A i (η i) t * coordinate ν B i t (ξ i))]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases ha : i∈A <;> by_cases hb : i∈B <;>
    simp [coordinate,ha,hb,mul_ite,ite_mul,←Finset.sum_mul,hν,eq_comm]
end

lemma own_root : type_of% @OMA.S_arxiv_2105_06043.main := by
  intro S Λ _ _ _ _ ν _hpos hν A B f
  funext η
  simp_rw [condExp_kernel]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ξ hξ
  calc
    (∑ ζ : Λ → S, f ξ*kernel ν B ζ ξ*kernel ν A η ζ) =
        f ξ*∑ ζ : Λ → S, kernel ν A η ζ*kernel ν B ζ ξ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ζ hζ
      ring
    _ = f ξ*kernel ν (A∩B) η ξ := by rw [kernel_comp ν hν]
end OwnCondExp

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06043.main := OwnCondExp.own_root
