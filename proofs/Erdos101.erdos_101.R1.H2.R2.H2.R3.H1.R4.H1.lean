import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R4

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R4
-- Credit: @jaredwilder
-- H1 := ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),     ∃ A' ⊆ A,       (A.card : ℝ) ≤ (A'.card : ℝ) + δ * (n : ℝ) * (S.card : ℝ) ∧       ∀ p ∈ S, (∃ L ∈ A', p ∈ L) → δ * (n : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ)

open Finset
private theorem peel40 {α β : Type*} (S : Finset α) (A : Finset β)
    (R : α → β → Prop) [DecidableRel R] (t : ℝ) (ht : 0 ≤ t) :
    ∃ B : Finset β, B ⊆ A ∧ (A.card : ℝ) ≤ B.card + t * S.card ∧
      ∀ p ∈ S, (∃ L ∈ B, R p L) → t ≤ ((B.filter (R p)).card : ℝ) := by
  classical
  let F (T : Finset α) : Finset β := A.filter (fun L => ∀ p ∈ T, ¬R p L)
  let C : Finset (Finset α) := S.powerset.filter (fun T =>
    (A.card : ℝ) ≤ (F T).card + t * T.card)
  have hempty : (∅ : Finset α) ∈ C := by
    simp [C,F]
  obtain ⟨T,hT,hmax⟩ := C.exists_max_image Finset.card ⟨∅,hempty⟩
  have hTS : T ⊆ S := (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)
  have hbudget : (A.card : ℝ) ≤ (F T).card + t * T.card := (Finset.mem_filter.mp hT).2
  refine ⟨F T, Finset.filter_subset _ _, ?_, ?_⟩
  · calc
      (A.card : ℝ) ≤ (F T).card + t * T.card := hbudget
      _ ≤ (F T).card + t * S.card := by
        gcongr
  · intro p hp hpInc
    by_contra hnot
    have hdegpos : 0 < ((F T).filter (R p)).card := by
      obtain ⟨L,hLB,hRL⟩ := hpInc
      exact Finset.card_pos.mpr ⟨L,Finset.mem_filter.mpr ⟨hLB,hRL⟩⟩
    have hpnot : p ∉ T := by
      intro hpT
      obtain ⟨L,hLB,hRL⟩ := hpInc
      exact ((Finset.mem_filter.mp hLB).2 p hpT) hRL
    have hF : F (insert p T) = (F T).filter (fun L => ¬R p L) := by
      ext L
      simp only [F, Finset.mem_filter]
      constructor
      · rintro ⟨hLA,hfor⟩
        refine ⟨⟨hLA, ?_⟩, ?_⟩
        · intro q hq
          exact hfor q (Finset.mem_insert_of_mem hq)
        · exact hfor p (Finset.mem_insert_self p T)
      · rintro ⟨⟨hLA,hfor⟩,hpL⟩
        refine ⟨hLA, ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hpL
        · exact hfor q hq
    have hcards : ((F T).filter (fun L => ¬R p L)).card +
        ((F T).filter (R p)).card = (F T).card := by
      classical
      calc
        _ = ∑ L ∈ F T, ((if ¬R p L then 1 else 0) + (if R p L then 1 else 0)) := by
          rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        _ = ∑ L ∈ F T, (1:ℕ) := by
          apply Finset.sum_congr rfl
          intro L hL
          by_cases hRL : R p L <;> simp [hRL]
        _ = (F T).card := by simp
    have hcardR : ((↑((F T).filter (fun L => ¬R p L)).card : ℝ) +
        ↑((F T).filter (R p)).card) = (↑(F T).card : ℝ) := by
      exact_mod_cast hcards
    have hTplus : insert p T ∈ C := by
      simp only [C,Finset.mem_filter,Finset.mem_powerset]
      refine ⟨Finset.insert_subset hp hTS, ?_⟩
      have hcard : (insert p T).card = T.card + 1 := by simp [hpnot]
      rw [hF, hcard]
      have hlow : (↑((F T).filter (R p)).card : ℝ) < t := lt_of_not_ge hnot
      push_cast
      nlinarith [hbudget, hcardR, hlow]
    have hTcard : T.card < (insert p T).card := by
      simp [hpnot]
    exact (not_lt_of_ge (hmax (insert p T) hTplus)) hTcard
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R4.H1 := by
  classical
  intro δ hδ n S A
  have ht : 0 ≤ δ * (n : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg n)
  obtain ⟨B,hBA,hcost,hgood⟩ := peel40 S A (fun p L => p ∈ L) (δ*(n:ℝ)) ht
  refine ⟨B,hBA,?_,?_⟩
  · simpa only [mul_assoc] using hcost
  · exact hgood
