import OMAReductions.R_oeis_a238646_R1

/-! The finite case of Zhi-Wei Sun's A238646 (https://oeis.org/A238646).
The kernel checks the squarefree prefix counts once. For each n, the remaining
work is a single pass over p < n using those counts.
Formalization: AndrewG179, with OpenAI assistance. -/

namespace A238646Finite
open OMA.S_oeis_a238646

private def counts : Array ℕ := #[0, 1, 2, 3, 3, 4, 5, 6, 6, 6, 7, 8, 8, 9, 10, 11, 11, 12, 12, 13, 13, 14, 15, 16, 16, 16, 17, 17, 17, 18, 19, 20, 20, 21, 22, 23, 23, 24, 25, 26, 26, 27, 28, 29, 29, 29, 30, 31, 31, 31, 31, 32, 32, 33, 33, 34, 34, 35, 36, 37, 37, 38, 39, 39, 39, 40, 41, 42, 42, 43, 44, 45, 45, 46, 47, 47, 47, 48, 49, 50, 50, 50, 51, 52, 52, 53, 54, 55, 55, 56, 56, 57, 57, 58, 59, 60, 60, 61, 61, 61, 61]
private def C (n : ℕ) := counts[n]?.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem certified : ∀ i : Fin 101, squarefreeCount i.val = C i.val := by
  decide +kernel

private def tally (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun p => p.Prime ∧ (C (n - p)).Prime).card

private theorem agree (n : ℕ) (h : n ≤ 100) : a n = tally n := by
  unfold a tally
  congr 1
  apply Finset.filter_congr
  intro p hp
  rw [certified ⟨n-p, by omega⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem tested : ∀ i : Fin 101, 1 ≤ i.val →
    (3 < i.val → 0 < tally i.val) ∧
    (tally i.val = 1 ↔ i.val ∈ ([4, 10, 12, 14, 16, 24, 36] : List ℕ)) := by
  decide +kernel

theorem complete : OMA.R_oeis_a238646_R1.H1 := by
  intro n hn hcap
  rw [agree n hcap]
  exact tested ⟨n, by omega⟩ hn
end A238646Finite

theorem OMA.solution : OMA.R_oeis_a238646_R1.H1 := A238646Finite.complete
