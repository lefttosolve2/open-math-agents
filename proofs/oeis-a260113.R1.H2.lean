import OMAReductions.R_oeis_a260113_R1

-- Reused from the merged proof file proofs/oeis-a260113.lean of this repository (Apache 2.0): this step is
-- its upper bound, so only the upper-bound part of that file is kept.
import Mathlib

/-!
# Queens attacking at most one other queen

The upper bound counts occupied rows and columns.
-/

namespace OMA.Queens
open OMA.S_oeis_a260113 Finset

def line {α β : Type} [DecidableEq β] (s : Finset α) (f : α → β) (b : β) :=
  s.filter (fun x => f x = b)

lemma score_bound {α β : Type} [DecidableEq β] [Fintype β] (s : Finset α) (f : α → β) :
    (∑ x ∈ s, (3 - (line s f (f x)).card)) ≤ 2 * Fintype.card β := by
  classical
  calc
    _ = ∑ b : β, ∑ x ∈ line s f b, (3 - (line s f (f x)).card) := by
      symm
      exact sum_fiberwise_of_maps_to (fun x _ => mem_univ (f x)) _
    _ ≤ ∑ _b : β, 2 := by
      apply sum_le_sum
      intro b _
      calc
        _ = ∑ _x ∈ line s f b, (3 - (line s f b).card) := by
          exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
        _ = (line s f b).card * (3 - (line s f b).card) := by simp
        _ ≤ 2 := by
          generalize (line s f b).card = k
          rcases le_or_gt k 2 with h | h
          · interval_cases k <;> decide
          · simp [show 3-k=0 by omega]
    _ = _ := by simp [mul_comm]

lemma line_sizes {n : ℕ} {s : Finset (Fin n × Fin n)} (hs : valid s) {p} (hp : p ∈ s) :
    (line s Prod.fst p.1).card + (line s Prod.snd p.2).card ≤ 3 := by
  classical
  let neighbors := s.filter (attacks p)
  have hn : neighbors.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨has, hpa⟩ := mem_filter.mp ha
    obtain ⟨hbs, hpb⟩ := mem_filter.mp hb
    exact hs p hp a has b hbs hpa hpb
  let row := line s Prod.fst p.1
  let col := line s Prod.snd p.2
  have hu : row ∪ col ⊆ insert p neighbors := by
    intro q hq
    by_cases he : p = q
    · simp [he]
    apply mem_insert_of_mem
    rcases mem_union.mp hq with hr | hc
    · obtain ⟨hq,hrow⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨hq,he,Or.inl hrow.symm⟩
    · obtain ⟨hq,hcol⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨hq,he,Or.inr (Or.inl hcol.symm)⟩
  have hi : row ∩ col ⊆ {p} := by
    intro q hq
    obtain ⟨hr,hc⟩ := mem_inter.mp hq
    exact mem_singleton.mpr (Prod.ext (mem_filter.mp hr).2 (mem_filter.mp hc).2)
  have h1 := card_le_card hu
  have h2 := card_le_card hi
  have h3 := card_insert_le p neighbors
  have h4 := card_union_add_card_inter row col
  change row.card + col.card ≤ 3
  simp only [card_singleton] at h2
  omega

lemma upper {n : ℕ} {s : Finset (Fin n × Fin n)} (hs : valid s) :
    s.card ≤ 4*n/3 := by
  have h : ∑ _p ∈ s, (3 : ℕ) ≤ ∑ p ∈ s, ((3 - (line s Prod.fst p.1).card) +
      (3 - (line s Prod.snd p.2).card)) :=
    sum_le_sum fun p hp => by have := line_sizes hs hp; omega
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, sum_add_distrib] at h
  have hr := score_bound s Prod.fst
  have hc := score_bound s Prod.snd
  simp only [Fintype.card_fin] at hr hc
  omega

end OMA.Queens

theorem OMA.solution : OMA.R_oeis_a260113_R1.H2 := by
  unfold OMA.R_oeis_a260113_R1.H2
  rintro n hn k ⟨s,hs,rfl⟩
  exact OMA.Queens.upper hs
