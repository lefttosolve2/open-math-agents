import OMAStatements.S_mo_338095
import Mathlib

-- Problem: Base and stabilizer chain order formula
-- Upstream: statements/mo-338095.lean (declaration OMA.S_mo_338095.main)
-- Credit: @taka12167

namespace OMA.M338095

open OMA.S_mo_338095

variable {G X : Type} [Group G] [MulAction G X] {n : ℕ} (b : Fin n → X)

lemma chain_succ_le (k : ℕ) : stabChain G b (k + 1) ≤ stabChain G b k := by
  simp only [stabChain]
  split_ifs
  · exact inf_le_left
  · exact le_rfl

lemma mem_chain (g h : G) (hgh : ∀ i : Fin n, g • b i = h • b i) (k : ℕ) :
    g⁻¹ * h ∈ stabChain G b k := by
  induction k with
  | zero => exact Subgroup.mem_top _
  | succ k ih =>
    simp only [stabChain]
    split_ifs with hk
    · refine Subgroup.mem_inf.2 ⟨ih, ?_⟩
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← hgh, inv_smul_smul]
    · exact ih

lemma relIndex_top (m : ℕ) :
    (stabChain G b m).relIndex ⊤ =
      ∏ k ∈ Finset.range m, (stabChain G b (k + 1)).relIndex (stabChain G b k) := by
  induction m with
  | zero => simp [stabChain]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih, mul_comm,
      Subgroup.relIndex_mul_relIndex _ _ _ (chain_succ_le b m) le_top]

end OMA.M338095

open OMA.M338095 OMA.S_mo_338095 in
theorem OMA.solution : type_of% @OMA.S_mo_338095.main := by
  intro G X _ _ n b hb
  refine ⟨fun g h hgh => ?_, ?_⟩
  · have := mem_chain b g h hgh n
    rw [hb, Subgroup.mem_bot] at this
    exact inv_mul_eq_one.1 this
  · rw [Fin.prod_univ_eq_prod_range (fun k => (stabChain G b (k + 1)).relIndex (stabChain G b k)),
      ← relIndex_top, hb, Subgroup.relIndex_top_right, Subgroup.index_bot]
