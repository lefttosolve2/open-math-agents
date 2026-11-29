import OMAReductions.R_Erdos101_erdos_101_R9_H2_R4_H3_R1_H3_R1
import Mathlib

namespace Go1

lemma peel {α β : Type*} [DecidableEq α] (P : Finset α) (I : α → β → Prop)
    [DecidableRel I] (d : ℝ) (hd : 0 ≤ d) (L : Finset β)
    (h : ∀ S ⊆ L, S.Nonempty → ∃ p ∈ P,
      (S.filter (I p)).Nonempty ∧ ((S.filter (I p)).card : ℝ) ≤ d) :
    ∀ n : ℕ, ∀ S : Finset β, S ⊆ L → S.card = n → ∀ Q : Finset α,
      (∀ p ∈ P, (S.filter (I p)).Nonempty → p ∈ Q) →
      (S.card : ℝ) ≤ Q.card * d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS hn Q hQ
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    obtain ⟨p, hp, hne', hcard⟩ := h S hS hne
    have hsplit : (S.filter (I p)).card + (S.filter (fun l => ¬ I p l)).card = S.card :=
      Finset.card_filter_add_card_filter_not (I p)
    have hTlt : (S.filter (fun l => ¬ I p l)).card < n := by
      have := hne'.card_pos
      omega
    have hpQ : p ∈ Q := hQ p hp hne'
    have key := ih _ hTlt (S.filter (fun l => ¬ I p l))
      ((Finset.filter_subset _ _).trans hS) rfl (Q.erase p) (by
        intro q hq hqne
        refine Finset.mem_erase.mpr ⟨?_, hQ q hq (hqne.mono ?_)⟩
        · rintro rfl
          obtain ⟨l, hl⟩ := hqne
          rw [Finset.mem_filter, Finset.mem_filter] at hl
          exact hl.1.2 hl.2
        · exact Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have hc : (Q.erase p).card + 1 = Q.card := Finset.card_erase_add_one hpQ
    have h1 : ((S.card : ℝ)) =
        (S.filter (I p)).card + (S.filter (fun l => ¬ I p l)).card := by
      exact_mod_cast hsplit.symm
    have h2 : (Q.card : ℝ) = (Q.erase p).card + 1 := by exact_mod_cast hc.symm
    have h3 : (((Q.erase p).card : ℝ) + 1) * d = (Q.erase p).card * d + d := by ring
    rw [h1, h2, h3]
    linarith

end Go1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R1_H3_R1.H1 := by
  intro P L I inst d hd h
  exact Go1.peel P I d hd L h L.card L (Finset.Subset.refl L) rfl P (fun p hp _ => hp)
