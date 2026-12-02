import OMAStatements.S_arxiv_2308_02186
import Mathlib

/-!
Write `S_l = S_p + Δ` with `Δ = Σ_{p < i ≤ l} w_i ≥ 0`; all three equivalences are statements about
`⌊S_p⌋` versus `⌊S_p + Δ⌋`, settled by `Int.le_floor` and `Int.fract = x - ⌊x⌋`.
-/

open OMA.S_arxiv_2308_02186

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02186.main := by
  intro M w hw hsum p l hp hpl hlM
  have hΔ0 : 0 ≤ ∑ i ∈ Finset.Ioc p l, w i :=
    Finset.sum_nonneg fun i hi => (hw i (by simp at hi ⊢; omega)).le
  have e : ∀ x : ℕ, Finset.Icc 1 x = Finset.Ioc 0 x := by
    intro x; ext i; simp; omega
  have hS : partialSum w l = partialSum w p + ∑ i ∈ Finset.Ioc p l, w i := by
    unfold partialSum
    rw [e, e, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le p) hpl.le]
  unfold μ u
  rw [hS]
  generalize ∑ i ∈ Finset.Ioc p l, w i = Δ at hΔ0 ⊢
  generalize partialSum w p = S
  have h1 : ⌊S⌋ < ⌊S + Δ⌋ ↔ 1 - Int.fract S ≤ Δ := by
    rw [Int.lt_iff_add_one_le, Int.le_floor, Int.fract]
    push_cast
    constructor <;> intro h <;> linarith
  have hmono : ⌊S⌋ ≤ ⌊S + Δ⌋ := Int.floor_mono (by linarith)
  refine ⟨by rw [add_lt_add_iff_right]; exact h1, ?_, ?_⟩
  · rw [add_left_inj]
    constructor
    · intro h
      by_contra h'
      have := h1.2 (le_of_not_gt h')
      omega
    · intro h
      by_contra h'
      have := h1.1 (lt_of_le_of_ne hmono h')
      linarith
  · rw [add_left_inj]
    unfold Int.fract
    constructor
    · intro h
      rw [← h]
      ring
    · intro h
      have : ((⌊S + Δ⌋ : ℤ) : ℝ) = ⌊S⌋ := by linarith
      exact_mod_cast this.symm
