import OMAReductions.R_Erdos60_erdos_60_R1_H2_R1
import Mathlib.Tactic

/-!
Step Erdos60.erdos_60.R1.H2.R1.H1: double counting for the H1 hypothesis.
For each ordered pair of distinct vertices, let m be its number of common
neighbours.  Pointwise 2*m <= 2*(if m != 0 then 1 else 0) + m*(m-1), i.e.
(m-1)*(m-2) >= 0 for m >= 2; summing over the ordered pairs gives 2*P <= 2*U + T.
-/

namespace OMA.R_Erdos60_erdos_60_R1_H2_R1

open Finset SimpleGraph
open scoped BigOperators

lemma erdos60_pointwise (m : ℕ) :
    2 * m ≤ 2 * (if m = 0 then 0 else 1) + m * (m - 1) := by
  rcases m with _ | k
  · simp
  · rw [if_neg (Nat.succ_ne_zero k), Nat.succ_sub_one]
    have h1 : 2 * (k + 1) = 2 + 2 * k := by ring
    have h2 : (k + 1) * k = k * k + k := by ring
    have h3 : k ≤ k * k := Nat.le_mul_self k
    rw [h1, h2]
    omega

lemma erdos60_paths_eq (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ y : Fin n, (G.degree y * G.degree y - G.degree y)) =
      ∑ p ∈ (univ : Finset (Fin n)).offDiag,
        (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card := by
  classical
  have h1 : ∀ y : Fin n,
      G.degree y * G.degree y - G.degree y =
        ∑ p ∈ (univ : Finset (Fin n)).offDiag,
          (if G.Adj p.1 y ∧ G.Adj p.2 y then 1 else 0) := by
    intro y
    change #(G.neighborFinset y) * #(G.neighborFinset y) - #(G.neighborFinset y) = _
    rw [← Finset.offDiag_card (G.neighborFinset y)]
    rw [← Finset.card_filter (p := fun p : Fin n × Fin n => G.Adj p.1 y ∧ G.Adj p.2 y)
      (s := (univ : Finset (Fin n)).offDiag)]
    congr 1
    ext p
    simp only [mem_offDiag, mem_filter, mem_univ, true_and, mem_neighborFinset,
      G.adj_comm y]
    tauto
  calc (∑ y : Fin n, (G.degree y * G.degree y - G.degree y))
      = ∑ y : Fin n, ∑ p ∈ (univ : Finset (Fin n)).offDiag,
          (if G.Adj p.1 y ∧ G.Adj p.2 y then 1 else 0) := by
        exact Finset.sum_congr rfl (fun y _ => h1 y)
    _ = ∑ p ∈ (univ : Finset (Fin n)).offDiag, ∑ y : Fin n,
          (if G.Adj p.1 y ∧ G.Adj p.2 y then 1 else 0) := by
        rw [Finset.sum_comm]
    _ = ∑ p ∈ (univ : Finset (Fin n)).offDiag,
          (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card := by
        apply Finset.sum_congr rfl
        intro p _
        have h : (G.neighborFinset p.1 ∩ G.neighborFinset p.2) =
            (Finset.univ.filter fun y : Fin n => G.Adj p.1 y ∧ G.Adj p.2 y) := by
          ext y
          simp only [mem_inter, mem_filter, mem_univ, true_and, mem_neighborFinset]
        rw [h, ← Finset.card_filter (p := fun y : Fin n => G.Adj p.1 y ∧ G.Adj p.2 y)
          (s := (Finset.univ : Finset (Fin n)))]

lemma erdos60_four_cycles_eq (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Finset.univ.filter fun t : Fin n × Fin n × Fin n × Fin n =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
      G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
      G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1).card =
    ∑ p ∈ (univ : Finset (Fin n)).offDiag,
      (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card *
        ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).card - 1) := by
  classical
  let C : Fin n × Fin n → Finset (Fin n) := fun p => G.neighborFinset p.1 ∩ G.neighborFinset p.2
  let S := ((univ : Finset (Fin n)).offDiag).sigma fun p => (C p).offDiag
  trans S.card
  · refine Finset.card_bij'
      (fun t _ => ⟨(t.1, t.2.2.1), (t.2.1, t.2.2.2)⟩)
      (fun q _ => (q.1.1, q.2.1, q.1.2, q.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y, z, w⟩ h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨_, hxz, _, _, hyw, _, hxy, hyz, hzw, hwx⟩ := h
      simp only [S, C, mem_sigma, mem_offDiag, mem_univ, true_and, mem_inter,
        mem_neighborFinset]
      exact ⟨hxz, ⟨hxy, hyz.symm⟩, ⟨hwx.symm, hzw⟩, hyw⟩
    · rintro ⟨⟨x, z⟩, ⟨y, w⟩⟩ h
      simp only [S, C, mem_sigma, mem_offDiag, mem_univ, true_and] at h
      obtain ⟨hxz, hmem⟩ := h
      simp only [mem_inter, mem_neighborFinset] at hmem
      obtain ⟨⟨hxy, hzy⟩, ⟨hxw, hzw⟩, hyw⟩ := hmem
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨G.ne_of_adj hxy, hxz, G.ne_of_adj hxw, (G.ne_of_adj hzy).symm, hyw,
        G.ne_of_adj hzw, hxy, hzy.symm, hzw, hxw.symm⟩
    · rintro ⟨x, y, z, w⟩ _
      rfl
    · rintro ⟨⟨x, z⟩, ⟨y, w⟩⟩ _
      rfl
  · dsimp only [S]
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.offDiag_card]
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]

end OMA.R_Erdos60_erdos_60_R1_H2_R1

open Finset SimpleGraph
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos60_erdos_60_R1_H2_R1.H1 := by
  intro n G inst
  dsimp only
  classical
  have hP := OMA.R_Erdos60_erdos_60_R1_H2_R1.erdos60_paths_eq n G
  have hU := Finset.card_filter
    (p := fun p : Fin n × Fin n =>
      (G.neighborFinset p.1 ∩ G.neighborFinset p.2).Nonempty)
    (s := (univ : Finset (Fin n)).offDiag)
  have hT := OMA.R_Erdos60_erdos_60_R1_H2_R1.erdos60_four_cycles_eq n G
  have hpoint : ∀ p ∈ (univ : Finset (Fin n)).offDiag,
      2 * (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card ≤
        2 * (if (G.neighborFinset p.1 ∩ G.neighborFinset p.2).Nonempty then 1 else 0) +
          (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card *
            ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).card - 1) := by
    intro p _
    by_cases h : (G.neighborFinset p.1 ∩ G.neighborFinset p.2).Nonempty
    · have hc : (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card ≠ 0 :=
        Finset.card_ne_zero.mpr h
      rw [if_pos h]
      have hpw := OMA.R_Erdos60_erdos_60_R1_H2_R1.erdos60_pointwise
        (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card
      rw [if_neg hc] at hpw
      simpa using hpw
    · have hc : (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card = 0 := by
        rw [Finset.card_eq_zero]
        exact Finset.not_nonempty_iff_eq_empty.mp h
      rw [if_neg h, hc]
  calc 2 * (∑ y : Fin n, (G.degree y * G.degree y - G.degree y))
      = ∑ p ∈ (univ : Finset (Fin n)).offDiag,
          2 * (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card := by
        rw [hP, Finset.mul_sum]
    _ ≤ ∑ p ∈ (univ : Finset (Fin n)).offDiag,
          (2 * (if (G.neighborFinset p.1 ∩ G.neighborFinset p.2).Nonempty then 1 else 0) +
            (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card *
              ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).card - 1)) := by
        exact Finset.sum_le_sum hpoint
    _ = 2 * ((univ : Finset (Fin n)).offDiag.filter fun p =>
          (G.neighborFinset p.1 ∩ G.neighborFinset p.2).Nonempty).card +
          (Finset.univ.filter fun t : Fin n × Fin n × Fin n × Fin n =>
            t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
            t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
            G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
            G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1).card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hU, ← hT]
