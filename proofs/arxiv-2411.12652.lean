import OMAStatements.S_arxiv_2411_12652
import Mathlib

open OMA.S_arxiv_2411_12652

theorem excess_nonneg (C : Component) : 0 ≤ C.excess := by
  have h1 := C.attached
  have h2 := C.treeLegs
  have h3 := C.noOmegaEdge
  simp only [Component.excess, Component.genus]
  rcases Nat.eq_zero_or_pos C.loops with hl | hl
  · have h2' := h2 hl
    have h3' := h3 hl
    rcases Nat.eq_zero_or_pos C.epsilon with he | he
    · rcases Nat.eq_zero_or_pos C.numbered with hn | hn
      · have := h3' he hn
        omega
      · omega
    · omega
  · omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_12652.main := by
  intro ι s C g n hg hn hom
  refine ⟨?_, fun i _ => excess_nonneg (C i)⟩
  simp only [Component.excess]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  push_cast at hn
  linarith
