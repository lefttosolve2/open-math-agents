import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2
import Mathlib

/-!
Greedy packing of the anchor sets. For a fixed anchor `b`, every `q ∈ A` with `b ∈ W q` lies on
a line `line[b, d]` with `d ∈ B \ {b}`; such a line meets `T` in at most four points, two of
which are `b` and `d`, so at most `2 (|B| - 1)` points of `A` use the anchor `b`. Choosing `p`,
discarding the at most `4 · 2|B|` points whose anchor set meets `W p`, and recursing gives a
pairwise disjoint subfamily `Q` with `A.card ≤ 8 * B.card * Q.card`.
-/

namespace OMA.P_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2_H1

open EuclideanGeometry Finset
open scoped Classical

theorem col_line (x y : ℝ²) : Collinear ℝ (line[ℝ, x, y] : Set ℝ²) := by
  rw [collinear_iff_rank_le_one, ← direction_affineSpan, AffineSubspace.affineSpan_coe,
    direction_affineSpan]
  exact collinear_pair ℝ x y

theorem card_le_four {T S : Finset ℝ²} (hT : NonCollinearFor 5 (T : Set ℝ²)) (hST : S ⊆ T)
    (x y : ℝ²) (hS : ∀ q ∈ S, q ∈ line[ℝ, x, y]) : S.card ≤ 4 := by
  by_contra h
  obtain ⟨U, hUS, hU⟩ := exists_subset_card_eq (show 5 ≤ S.card by omega)
  apply hT (U : Set ℝ²) (fun z hz => hST (hUS hz)) U.finite_toSet
    (by rw [Set.ncard_coe_finset]; exact hU)
  exact (col_line x y).subset (fun z hz => hS z (hUS hz))

theorem line_apices {T B A : Finset ℝ²} (hT : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T)
    (hAT : A ⊆ T \ B) {b d : ℝ²} (hb : b ∈ B) (hd : d ∈ B) (hbd : d ≠ b) :
    (A.filter (fun q => q ∈ line[ℝ, b, d])).card ≤ 2 := by
  set S := A.filter (fun q => q ∈ line[ℝ, b, d]) with hS
  have hdS : d ∉ S := fun h => (mem_sdiff.1 (hAT (mem_filter.1 h).1)).2 hd
  have hbS : b ∉ insert d S := by
    rw [mem_insert]
    rintro (h | h)
    · exact hbd h.symm
    · exact (mem_sdiff.1 (hAT (mem_filter.1 h).1)).2 hb
  have hsub : insert b (insert d S) ⊆ T := by
    intro z hz
    rw [mem_insert, mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact hBT hb
    · exact hBT hd
    · exact (mem_sdiff.1 (hAT (mem_filter.1 hz).1)).1
  have h4 := card_le_four hT hsub b d (by
    intro z hz
    rw [mem_insert, mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
    · exact (mem_filter.1 hz).2)
  rw [card_insert_of_notMem hbS, card_insert_of_notMem hdS] at h4
  omega

theorem anchor_bound {T B A : Finset ℝ²} {W : ℝ² → Finset ℝ²}
    (hT : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T) (hAT : A ⊆ T \ B)
    (hW : ∀ p ∈ A, (W p).card = 4 ∧ ∀ b ∈ W p, b ∈ B ∧
      ∃ d ∈ B, d ≠ b ∧ p ∈ line[ℝ, b, d]) {b : ℝ²} (hb : b ∈ B) :
    (A.filter (fun q => b ∈ W q)).card ≤ 2 * B.card := by
  have hsub : A.filter (fun q => b ∈ W q) ⊆
      (B.erase b).biUnion (fun d => A.filter (fun q => q ∈ line[ℝ, b, d])) := by
    intro q hq
    obtain ⟨hqA, hbq⟩ := mem_filter.1 hq
    obtain ⟨-, d, hd, hdb, hql⟩ := (hW q hqA).2 b hbq
    rw [mem_biUnion]
    exact ⟨d, mem_erase.2 ⟨hdb, hd⟩, mem_filter.2 ⟨hqA, hql⟩⟩
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le_card_mul (B.erase b)
    (fun d => A.filter (fun q => q ∈ line[ℝ, b, d])) 2 (by
      intro d hd
      obtain ⟨hdb, hdB⟩ := mem_erase.1 hd
      exact line_apices hT hBT hAT hb hdB hdb)
  have h3 := card_erase_le (s := B) (a := b)
  have h4 : (B.erase b).card * 2 ≤ B.card * 2 := Nat.mul_le_mul_right 2 h3
  omega

theorem greedy_pack {T B : Finset ℝ²} {W : ℝ² → Finset ℝ²}
    (hT : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T) :
    ∀ n : ℕ, ∀ A : Finset ℝ², A.card ≤ n → A ⊆ T \ B →
    (∀ p ∈ A, (W p).card = 4 ∧ ∀ b ∈ W p, b ∈ B ∧
      ∃ d ∈ B, d ≠ b ∧ p ∈ line[ℝ, b, d]) →
    ∃ Q ⊆ A, (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint (W p) (W q)) ∧
      A.card ≤ 8 * B.card * Q.card := by
  intro n
  induction n with
  | zero =>
    intro A hA _ _
    refine ⟨∅, empty_subset _, by simp, ?_⟩
    have : A.card = 0 := by omega
    rw [this]; exact Nat.zero_le _
  | succ n ih =>
    intro A hA hAT hW
    rcases A.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨∅, empty_subset _, by simp, by simp⟩
    have hWp : (W p).Nonempty := by
      rw [← card_pos, (hW p hp).1]; norm_num
    have hpp : ¬ Disjoint (W p) (W p) := by
      rw [disjoint_self_iff_empty]; exact hWp.ne_empty
    have hss : A.filter (fun q => Disjoint (W q) (W p)) ⊂ A :=
      filter_ssubset.2 ⟨p, hp, hpp⟩
    have hlt := card_lt_card hss
    obtain ⟨Q', hQ'A', hQ'prop, hQ'card⟩ :=
      ih (A.filter (fun q => Disjoint (W q) (W p))) (by omega)
        ((filter_subset _ _).trans hAT)
        (fun q hq => hW q (mem_filter.1 hq).1)
    have hpQ' : p ∉ Q' := fun h => hpp (mem_filter.1 (hQ'A' h)).2
    refine ⟨insert p Q', insert_subset hp (hQ'A'.trans (filter_subset _ _)),
      ?_, ?_⟩
    · intro a ha c hc hac
      rw [mem_insert] at ha hc
      rcases ha with rfl | ha <;> rcases hc with rfl | hc
      · exact absurd rfl hac
      · exact (mem_filter.1 (hQ'A' hc)).2.symm
      · exact (mem_filter.1 (hQ'A' ha)).2
      · exact hQ'prop a ha c hc hac
    · rw [card_insert_of_notMem hpQ']
      have hsplit : A ⊆ A.filter (fun q => Disjoint (W q) (W p)) ∪
          (W p).biUnion (fun b => A.filter (fun q => b ∈ W q)) := by
        intro q hq
        by_cases hd : Disjoint (W q) (W p)
        · exact mem_union_left _ (mem_filter.2 ⟨hq, hd⟩)
        · obtain ⟨b, hbq, hbp⟩ := not_disjoint_iff.1 hd
          exact mem_union_right _
            (mem_biUnion.2 ⟨b, hbp, mem_filter.2 ⟨hq, hbq⟩⟩)
      have h1 := card_le_card hsplit
      have h2 := card_union_le (A.filter (fun q => Disjoint (W q) (W p)))
          ((W p).biUnion (fun b => A.filter (fun q => b ∈ W q)))
      have h3 := card_biUnion_le_card_mul (W p)
          (fun b => A.filter (fun q => b ∈ W q)) (2 * B.card) (by
            intro b hb
            exact anchor_bound hT hBT hAT hW ((hW p hp).2 b hb).1)
      rw [(hW p hp).1] at h3
      have h4 : 8 * B.card * (Q'.card + 1) = 8 * B.card * Q'.card + 4 * (2 * B.card) := by ring
      rw [h4]
      omega

end OMA.P_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2_H1

open OMA.P_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2_H1 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2.H1 := by
  intro T B A W hT hBT hAT hW
  exact greedy_pack hT hBT A.card A le_rfl hAT hW
