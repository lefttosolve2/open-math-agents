import OMAStatements.S_mo_134100

/-!
Source: Fyrwer, Convergence of the sum, MathOverflow question 134100,
https://mathoverflow.net/questions/134100 (unrefereed forum post).
The registered root supplies uniform bounds for the ordered prefix products
and summable defects on the fixed vector. This independent proof shows the
products themselves converge, by absolute summability of their increments,
and then applies Cesaro convergence. All Lean and the argument are authored
here; no external target proof code, merged code or other agent note is used.
The norm-convergence premise is retained, although these stronger explicit
conditions suffice without it. This is the complete registered sufficient-
condition theorem, not convergence for arbitrary norm-convergent products.
-/

namespace OwnPrefix
open Filter
open scoped Topology

open OMA.S_mo_134100

lemma whole (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (A : ℕ → E →L[ℝ] E) (h : E)
    (hTh : T h=h) (hAT : Tendsto A atTop (𝓝 T))
    (hbd : ∃ C : ℝ, ∀ n, ‖prefixProduct A n‖ ≤ C)
    (hs : Summable (fun n => ‖A n h-T h‖)) :
    ∃ l : E, Tendsto
      (fun n : ℕ => (n⁻¹ : ℝ) • ∑ i ∈ Finset.range n,prefixProduct A (i+1) h)
      atTop (𝓝 l) := by
  obtain ⟨C,hC⟩ := hbd
  let u (n : ℕ) := prefixProduct A n h
  have heq (n : ℕ) : u (n+1)-u n=prefixProduct A n (A n h-T h) := by
    simp only [u,prefixProduct,ContinuousLinearMap.comp_apply,map_sub,hTh]
  have hn (n : ℕ) : ‖u (n+1)-u n‖ ≤ C*‖A n h-T h‖ := by
    rw [heq]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  have hnorm : Summable (fun n => ‖u (n+1)-u n‖) :=
    (hs.mul_left C).of_nonneg_of_le (fun n => norm_nonneg _) hn
  have hsum : Summable (fun n => u (n+1)-u n) := hnorm.of_norm
  let l := tsum (fun n : ℕ => u (n+1)-u n)+u 0
  have hu : Tendsto u atTop (𝓝 l) := by
    have hx := hsum.hasSum.tendsto_sum_nat.add_const (u 0)
    convert hx using 1
    ext n
    rw [Finset.sum_range_sub]
    abel
  refine ⟨l,?_⟩
  exact (hu.comp (tendsto_add_atTop_nat 1)).cesaro_smul
end OwnPrefix

theorem OMA.solution : type_of% @OMA.S_mo_134100.main := OwnPrefix.whole
