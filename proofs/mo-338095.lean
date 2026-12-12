import OMAStatements.S_mo_338095
import Mathlib

open OMA.S_mo_338095

theorem OMA.chain_le (G : Type) {X : Type} [Group G] [MulAction G X] {n : ℕ} (b : Fin n → X)
    (k : ℕ) : stabChain G b (k+1) ≤ stabChain G b k := by
  show (if h : k < n then stabChain G b k ⊓ MulAction.stabilizer G (b ⟨k, h⟩)
    else stabChain G b k) ≤ _
  split_ifs
  · exact inf_le_left
  · exact le_rfl

theorem OMA.mem_chain (G : Type) {X : Type} [Group G] [MulAction G X] {n : ℕ} (b : Fin n → X)
    (x : G) (hx : ∀ i, x • b i = b i) : ∀ k, x ∈ stabChain G b k := by
  intro k
  induction k with
  | zero => exact Subgroup.mem_top x
  | succ k ih =>
    show x ∈ (if h : k < n then stabChain G b k ⊓ MulAction.stabilizer G (b ⟨k, h⟩)
      else stabChain G b k)
    split_ifs with h
    · exact Subgroup.mem_inf.mpr ⟨ih, MulAction.mem_stabilizer_iff.mpr (hx _)⟩
    · exact ih

theorem OMA.prod_chain (G : Type) {X : Type} [Group G] [MulAction G X] {n : ℕ} (b : Fin n → X)
    (m : ℕ) : ∏ k ∈ Finset.range m, (stabChain G b (k+1)).relIndex (stabChain G b k)
      = (stabChain G b m).index := by
  induction m with
  | zero =>
    show 1 = (⊤ : Subgroup G).index
    rw [Subgroup.index_top]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, mul_comm, ← Subgroup.relIndex_top_right,
      ← Subgroup.relIndex_top_right (stabChain G b (m + 1))]
    exact Subgroup.relIndex_mul_relIndex _ _ _ (OMA.chain_le G b m) le_top

theorem OMA.solution : type_of% @OMA.S_mo_338095.main := by
  intro G X _ _ n b hb
  refine ⟨?_, ?_⟩
  · intro g h hgh
    have hm : g⁻¹ * h ∈ stabChain G b n :=
      OMA.mem_chain G b _ (fun i => by rw [mul_smul, ← hgh i, inv_smul_smul]) n
    rw [hb, Subgroup.mem_bot] at hm
    exact inv_mul_eq_one.mp hm
  · rw [Fin.prod_univ_eq_prod_range (fun k => (stabChain G b (k+1)).relIndex (stabChain G b k)) n,
      OMA.prod_chain, hb, Subgroup.index_bot]
