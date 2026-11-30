import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Credit: @PerthMoose

/-!
The powered sequence is due to Seok Hyun Byun and Svetlana Poznanović
(arXiv:2604.14639), building on Stephen P. Glasby and G. R. Paseman.
Alex Chengyu Li, Theorem 1.1 (doi:10.5281/zenodo.22542574), already gives
the eventual cubic peak location at unit weight. No priority is claimed.
The target comes from wispiANt (#57991), following cj-55m (#26069) and
wispiANt (#51987, #57683). Zhihong Li's unimodality proof, ported by
marcusbuffett (#44702), informed the earlier analysis. Thanks to the Lean,
Mathlib and Formal Conjectures contributors.
OpenAI Codex assisted the derivation, Lean implementation and review.
The separate exact reproduction for m = 2 through 301 used ChatGPT.
-/

-- Unit-weight adjacent comparisons in the peak window of Byun and Poznanović.
-- The cubic branch has an explicit strict comparison at every index.
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1

open OMA.S_arxiv_2604_14639

def H1 : Prop := ∀ m r : ℕ, 2 ≤ m → (m + 3) / 3 ≤ r + 1 → r ≤ (m + 3) / 3 →
    x m 3 1 r ≠ x m 3 1 (r + 1)

def H2 : Prop := ∀ l m r : ℕ, 0 < l → l ≠ 3 → 2 ≤ m →
    (m + 3) / 3 ≤ r + 1 → r ≤ (m + 3) / 3 →
    x m l 1 r ≠ x m l 1 (r + 1)

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1.H2 := by
  intro hc ho l a m r hl ha hm hleft hright
  subst a
  have hL : (m + 3) / 3 ≤ r + 1 := by simpa only [one_mul, mul_one] using hleft
  have hR : r ≤ (m + 3) / 3 := by simpa only [one_mul, mul_one] using hright
  by_cases h : l = 3
  · subst l
    simpa using hc m r hm hL hR
  · simpa using ho l m r hl h hm hL hR

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1
