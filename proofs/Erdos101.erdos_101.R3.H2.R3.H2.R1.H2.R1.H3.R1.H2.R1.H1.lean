import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1
open Nat
open Finset

open EuclideanGeometry
open scoped Classical

lemma three_le_card_quad (a b c d : ℝ²) (hab : a ≠ b) (hcd : c ≠ d)
    (hne : line[ℝ, a, b] ≠ line[ℝ, c, d]) : 3 ≤ ({a, b, c, d} : Finset ℝ²).card := by
  by_contra hlt
  push_neg at hlt
  have hc : c = a ∨ c = b := by
    by_contra hc
    push_neg at hc
    have h3 : ({a, b, c} : Finset ℝ²).card = 3 :=
      card_eq_three.2 ⟨a, b, c, hab, hc.1.symm, hc.2.symm, rfl⟩
    have hsub : ({a, b, c} : Finset ℝ²) ⊆ {a, b, c, d} := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      tauto
    have := card_le_card hsub
    omega
  have hd : d = a ∨ d = b := by
    by_contra hd
    push_neg at hd
    have h3 : ({a, b, d} : Finset ℝ²).card = 3 :=
      card_eq_three.2 ⟨a, b, d, hab, hd.1.symm, hd.2.symm, rfl⟩
    have hsub : ({a, b, d} : Finset ℝ²) ⊆ {a, b, c, d} := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      tauto
    have := card_le_card hsub
    omega
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · exact hcd rfl
  · exact hne rfl
  · exact hne (congrArg (affineSpan ℝ) (Set.pair_comm d c))
  · exact hcd rfl

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro B S W hW p hp
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hWp, hab, hcd, hne, -, -⟩ := hW p hp
  rw [hWp]
  refine ⟨?_, three_le_card_quad a b c d hab hcd hne, ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · exact (card_insert_le _ _).trans (succ_le_succ ((card_insert_le _ _).trans
      (succ_le_succ ((card_insert_le _ _).trans (by simp)))))
