import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1
import Mathlib

namespace OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r (Fin.ofNat 217 56) = false →
    r (Fin.ofNat 217 62) = true →
    r (Fin.ofNat 217 30) = false →
    r (Fin.ofNat 217 34) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r (Fin.ofNat 217 56) = false →
    r (Fin.ofNat 217 62) = true →
    r (Fin.ofNat 217 30) = false →
    r (Fin.ofNat 217 34) = false →
    r (Fin.ofNat 217 36) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r (Fin.ofNat 217 56) = false →
    r (Fin.ofNat 217 62) = true →
    r (Fin.ofNat 217 30) = false →
    r (Fin.ofNat 217 34) = false →
    r (Fin.ofNat 217 36) = false →
    r (Fin.ofNat 217 40) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r (Fin.ofNat 217 56) = false →
    r (Fin.ofNat 217 62) = true →
    r (Fin.ofNat 217 30) = false →
    r (Fin.ofNat 217 34) = false →
    r (Fin.ofNat 217 36) = false →
    r (Fin.ofNat 217 40) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro useH1 useH2 useH3 useH4 r p74 p77 p80 p83 p32 p38 p44 p50 p56 p62 p30 h108 h112 gap noRed noBlue
  by_cases b34 : r (Fin.ofNat 217 34) = true
  · exact useH1 r p74 p77 p80 p83 p32 p38 p44 p50 p56 p62 p30 b34 h108 h112 gap noRed noBlue
  · by_cases b36 : r (Fin.ofNat 217 36) = true
    · exact useH2 r p74 p77 p80 p83 p32 p38 p44 p50 p56 p62 p30 (Bool.eq_false_iff.mpr b34) b36 h108 h112 gap noRed noBlue
    · by_cases b40 : r (Fin.ofNat 217 40) = true
      · exact useH3 r p74 p77 p80 p83 p32 p38 p44 p50 p56 p62 p30 (Bool.eq_false_iff.mpr b34) (Bool.eq_false_iff.mpr b36) b40 h108 h112 gap noRed noBlue
      · exact useH4 r p74 p77 p80 p83 p32 p38 p44 p50 p56 p62 p30 (Bool.eq_false_iff.mpr b34) (Bool.eq_false_iff.mpr b36) (Bool.eq_false_iff.mpr b40) h108 h112 gap noRed noBlue

end OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1
