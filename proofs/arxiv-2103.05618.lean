import OMAStatements.S_arxiv_2103_05618
import Mathlib

namespace Ax210305618

open MvPolynomial OMA.S_arxiv_2103_05618

def monoFun {K : Type} [Field K] {n : ℕ} (V : Set (Fin n → K)) (e : Fin n → ℕ) : V → K :=
  fun x => ∏ j, x.val j ^ e j

theorem col_eq {K : Type} [Field K] {n r : ℕ} {V : Set (Fin n → K)}
    (f : MvPolynomial (Fin (r + 1) × Fin n) K) (i : Fin (r + 1)) (y : Fin r → V) :
    flatteningColumn f i y = ∑ α ∈ f.support,
      (coeff α f * ∏ k : Fin r, ∏ j : Fin n, (y k).val j ^ α (i.succAbove k, j))
        • monoFun V (fun j => α (i, j)) := by
  funext x
  unfold flatteningColumn
  rw [MvPolynomial.eval_eq', Finset.sum_apply]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  congr 1
  rw [Fintype.prod_prod_type, Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  unfold monoFun
  exact mul_comm _ _

theorem deg_bound {K : Type} [Field K] {n r d : ℕ}
    (f : MvPolynomial (Fin (r + 1) × Fin n) K) (hf : f.totalDegree ≤ d) (i : Fin (r + 1))
    (α : Fin (r + 1) × Fin n →₀ ℕ) (hα : α ∈ f.support) : ∑ j, α (i, j) ≤ d := by
  have h1 := MvPolynomial.le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_prod_type] at h1
  have h2 : ∑ j, α (i, j) ≤ ∑ k, ∑ j, α (k, j) :=
    Finset.single_le_sum (f := fun k => ∑ j, α (k, j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

noncomputable def gFam {K : Type} [Field K] {n : ℕ} (V : Set (Fin n → K)) (d : ℕ)
    (s : Sym (Fin (n + 1)) d) : V → K :=
  monoFun V (Fin.tail (Sym.equivNatSumOfFintype (Fin (n + 1)) d s).val)

theorem mono_mem {K : Type} [Field K] {n : ℕ} (V : Set (Fin n → K)) (d : ℕ) (e : Fin n → ℕ)
    (he : ∑ j, e j ≤ d) : monoFun V e ∈ Set.range (gFam V d) := by
  have hsum : ∑ i, (Fin.cons (d - ∑ j, e j) e : Fin (n + 1) → ℕ) i = d := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  refine ⟨(Sym.equivNatSumOfFintype (Fin (n + 1)) d).symm ⟨Fin.cons (d - ∑ j, e j) e, hsum⟩, ?_⟩
  unfold gFam
  rw [Equiv.apply_symm_apply]
  simp

theorem main' (K : Type) [Field K] (n r d : ℕ) (V : Set (Fin n → K))
    (f : MvPolynomial (Fin (r + 1) × Fin n) K) (hf : f.totalDegree ≤ d) (i : Fin (r + 1)) :
    Module.finrank K (Submodule.span K (Set.range (flatteningColumn (V := V) f i)))
      ≤ (n + d).choose d := by
  classical
  have hsub : Submodule.span K (Set.range (flatteningColumn (V := V) f i))
      ≤ Submodule.span K (Set.range (gFam V d)) := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    rw [col_eq]
    apply Submodule.sum_mem
    intro α hα
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact mono_mem V d _ (deg_bound f hf i α hα)
  have hfin : Module.Finite K (Submodule.span K (Set.range (gFam V d))) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  have h1 := Submodule.finrank_mono hsub
  have h2 : Module.finrank K (Submodule.span K (Set.range (gFam V d)))
      ≤ Fintype.card (Sym (Fin (n + 1)) d) := finrank_range_le_card (gFam V d)
  have h3 : Fintype.card (Sym (Fin (n + 1)) d) = (n + d).choose d := by
    rw [Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
    congr 1
    omega
  omega

end Ax210305618

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_05618.main := fun K _ n r d V _ f hf i => Ax210305618.main' K n r d V f hf i
