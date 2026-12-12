import OMAReductions.R_OeisA242775_conjecture_R1_H2_R1_H1_R1

/-!
# Certified prime concatenations for prime suffixes below 2593

The ranges separate the longest elliptic certificates at suffixes 1103, 1493 and 2087.
The witnesses use Peter J. C. Moses's table for OEIS A242775. Each certificate checks
primality of the integer formed by the indicated prefix and suffix.
-/
-- Credit: @rongou

namespace OMA.R_OeisA242775_conjecture_R1_H2_R1_H1_R1_H1_R1
open OeisA242775

/-- Prime witnesses for suffixes in [7, 1080). -/
def H1 : Prop :=
  ∀ p : ℕ,p.Prime → 7≤p → p<1080 → ∃ k : ℕ,0<k ∧ (concatThrees k p).Prime

/-- Prime witnesses for suffixes in [1080, 1493). -/
def H2 : Prop :=
  ∀ p : ℕ,p.Prime → 1080≤p → p<1493 → ∃ k : ℕ,0<k ∧ (concatThrees k p).Prime

/-- Prime witnesses for suffixes in [1493, 2001). -/
def H3 : Prop :=
  ∀ p : ℕ,p.Prime → 1493≤p → p<2001 → ∃ k : ℕ,0<k ∧ (concatThrees k p).Prime

/-- Prime witnesses for suffixes in [2001, 2593). -/
def H4 : Prop :=
  ∀ p : ℕ,p.Prime → 2001≤p → p<2593 → ∃ k : ℕ,0<k ∧ (concatThrees k p).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA242775_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro g₁ g₂ g₃ g₄ p hp lo hi
  by_cases first : p<1080
  · exact g₁ p hp lo first
  by_cases second : p<1493
  · exact g₂ p hp (by omega) second
  by_cases third : p<2001
  · exact g₃ p hp (by omega) third
  · exact g₄ p hp (by omega) hi

end OMA.R_OeisA242775_conjecture_R1_H2_R1_H1_R1_H1_R1
