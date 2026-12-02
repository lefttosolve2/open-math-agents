import OMAStatements.S_arxiv_2308_02186
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02186.main := by
  intro M w hw hsum p l hp hpl hlM
  set T := ∑ i ∈ Finset.Ioc p l, w i with hT
  have hTpos : 0 < T := by
    apply Finset.sum_pos
    · intro i hi
      simp only [Finset.mem_Ioc] at hi
      exact hw i (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    · exact ⟨l, Finset.mem_Ioc.2 ⟨hpl, le_rfl⟩⟩
  have hIcc : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := by
    intro n; ext i; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hS : OMA.S_arxiv_2308_02186.partialSum w l =
      OMA.S_arxiv_2308_02186.partialSum w p + T := by
    simp only [OMA.S_arxiv_2308_02186.partialSum, hIcc, hT]
    exact (Finset.sum_Ioc_consecutive w (Nat.zero_le p) hpl.le).symm
  simp only [OMA.S_arxiv_2308_02186.μ, OMA.S_arxiv_2308_02186.u, Int.fract]
  rw [hS]
  set S := OMA.S_arxiv_2308_02186.partialSum w p
  have h1 : ⌊S⌋ < ⌊S + T⌋ ↔ 1 - (S - ⌊S⌋) ≤ T := by
    rw [Int.lt_iff_add_one_le, Int.le_floor]; push_cast
    constructor <;> intro h <;> linarith
  have hle : ⌊S⌋ ≤ ⌊S + T⌋ := Int.floor_mono (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [add_lt_add_iff_right]; exact h1
  · constructor
    · intro h
      by_contra hc
      push Not at hc
      have := h1.2 hc
      omega
    · intro h
      have : ¬ ⌊S⌋ < ⌊S + T⌋ := fun h' => by have := h1.1 h'; linarith
      omega
  · constructor
    · intro h
      have h2 : ⌊S + T⌋ = ⌊S⌋ := by omega
      rw [h2]; ring
    · intro h
      have h2 : ((⌊S + T⌋ : ℤ) : ℝ) = ((⌊S⌋ : ℤ) : ℝ) := by linarith
      have := Int.cast_inj.1 h2
      omega
