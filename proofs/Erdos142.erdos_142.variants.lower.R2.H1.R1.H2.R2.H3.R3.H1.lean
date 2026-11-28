import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3
import Mathlib

-- Pre-verified proof of PR #37452 H1 (r k (4 * N) ≤ 4 * r k N)
-- Credit: @DPS0340

open Finset Erdos142

theorem test_37452_H1 : ∀ k : ℕ, 5 ≤ k → ∀ N : ℕ, r k (4 * N) ≤ 4 * r k N := by
  classical
  intro k hk N
  have hk1 : (1 : ℕ∞) < (k : ℕ∞) := Nat.one_lt_cast.mpr (by omega)
  have hcard_le_r : ∀ {M : ℕ} {S : Finset ℕ}, S ⊆ Icc 1 M →
      (S : Set ℕ).IsAPOfLengthFree k → S.card ≤ r k M := fun {M S} hS hf => by
    unfold r Set.IsAPOfLengthFree.maxCard
    refine le_csSup ⟨M, by rintro _ ⟨U, hU, -, rfl⟩; simpa using card_le_card hU⟩ ⟨S, hS, hf, rfl⟩
  have hadd : ∀ M L : ℕ, r k (M + L) ≤ r k M + r k L := by
    intro M L
    obtain ⟨S, hS, hf, hcard⟩ := Nat.sSup_mem
      (s := {card S | (S) (_ : S ⊆ Icc 1 (M + L)) (_ : (S : Set ℕ).IsAPOfLengthFree k)})
      ⟨0, ∅, empty_subset _, fun T hT h => (Set.not_isAPOfLength_empty
        (Nat.cast_pos.mpr (by omega)) (Set.subset_empty_iff.mp (by simpa using hT) ▸ h)).elim, rfl⟩
      ⟨M + L, by rintro _ ⟨U, hU, -, rfl⟩; simpa using card_le_card hU⟩
    let A := S.filter (· ≤ M)
    let B := S.filter (fun x => ¬ x ≤ M)
    let U := (Icc 1 L).filter (fun x => M + x ∈ S)
    have hA : A.card ≤ r k M := hcard_le_r
      (fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (hS (mem_filter.mp hx).1)).1, (mem_filter.mp hx).2⟩)
      (fun T hT hAP => hf T (hT.trans (filter_subset _ _)) hAP)
    have hU : U.card ≤ r k L := by
      refine hcard_le_r (filter_subset _ _) fun T hT ⟨a, d, hTc, hTeq⟩ => ?_
      have hshift : ((fun x => M + x) '' T).IsAPOfLength k :=
        ⟨M + a, d, by
          have hcard_eq : ENat.card ((fun x => M + x) '' T) = ENat.card T :=
            ENat.card_congr (Equiv.Set.image _ T (add_right_injective M)).symm
          exact hcard_eq.trans hTc, by
          ext y; simp [hTeq, add_assoc]⟩
      refine hf _ (fun y hy => ?_) hshift
      obtain ⟨x, hxT, rfl⟩ := hy
      exact (mem_filter.mp (hT hxT)).2
    have hB : B.card ≤ U.card := by
      refine card_le_card_of_injOn (fun x => x - M) (fun x hx => ?_) (fun x hx y hy he => by
        have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; dsimp at he; omega)
      have hxS := (mem_filter.mp hx).1
      have hxgt := (mem_filter.mp hx).2
      have hxle := (mem_Icc.mp (hS hxS)).2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
        by dsimp; rwa [show M + (x - M) = x by omega]⟩
    have hsplit : A.card + B.card = S.card := card_filter_add_card_filter_not _
    change sSup _ ≤ _
    rw [← hcard, ← hsplit]
    exact Nat.add_le_add hA (hB.trans hU)
  have h2 := hadd N N
  have h4 := hadd (N + N) (N + N)
  rw [show 4 * N = (N + N) + (N + N) by omega]
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3.H1 := test_37452_H1
