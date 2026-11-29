import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3
import Mathlib

namespace OMAProof66244H1
open EuclideanGeometry
open scoped Classical

theorem main : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3.H1 := by
  intro W A c hc
  suffices key : ∀ k : ℕ, ∀ A' ⊆ A, ∀ R ⊆ W, A'.card = k → (∀ L ∈ A', ∀ p ∈ R, p ∉ L) →
      (A.card : ℝ) - c * W.card * R.card ≤ A'.card →
      ∃ A'' ⊆ A', ∃ R' ⊆ W, (A.card : ℝ) - c * W.card * R'.card ≤ A''.card ∧
        ∀ L ∈ A'', ∀ p ∈ W, p ∈ L → c * (W.card : ℝ) ≤ ((A''.filter (fun L' => p ∈ L')).card : ℝ) by
    obtain ⟨A'', h1, R', hR', hden, hmin⟩ :=
      key A.card A subset_rfl ∅ (Finset.empty_subset _) rfl (by simp) (by simp)
    refine ⟨A'', h1, ?_, hmin⟩
    have h2 : (R'.card : ℝ) ≤ W.card := by exact_mod_cast Finset.card_le_card hR'
    have h3 : 0 ≤ c * (W.card : ℝ) := by positivity
    nlinarith
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A' hA' R hR hk hRA hden
  by_cases hall : ∀ L ∈ A', ∀ p ∈ W, p ∈ L →
      c * (W.card : ℝ) ≤ ((A'.filter (fun L' => p ∈ L')).card : ℝ)
  · exact ⟨A', subset_rfl, R, hR, hden, hall⟩
  · simp only [not_forall, not_le] at hall
    obtain ⟨L, hL, p, hpW, hpL, hlt⟩ := hall
    have hpR : p ∉ R := fun h => hRA L hL p h hpL
    have hsplit := Finset.card_filter_add_card_filter_not (s := A') (fun L' => p ∈ L')
    have hss : A'.filter (fun L' => p ∉ L') ⊂ A' :=
      Finset.filter_ssubset.mpr ⟨L, hL, by simp [hpL]⟩
    have hlt' : (A'.filter (fun L' => p ∉ L')).card < k := hk ▸ Finset.card_lt_card hss
    have hRA1 : ∀ L' ∈ A'.filter (fun L' => p ∉ L'), ∀ q ∈ insert p R, q ∉ L' := by
      intro L' hL' q hq
      obtain ⟨hL'A, hpL'⟩ := Finset.mem_filter.mp hL'
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hpL'
      · exact hRA L' hL'A q hq
    have hden1 : (A.card : ℝ) - c * W.card * (insert p R).card ≤
        (A'.filter (fun L' => p ∉ L')).card := by
      rw [Finset.card_insert_of_notMem hpR]
      have e2 : ((A'.filter (fun L' => p ∉ L')).card : ℝ) =
          A'.card - (A'.filter (fun L' => p ∈ L')).card := by
        rw [← hsplit]; push_cast; ring
      rw [e2]
      push_cast
      nlinarith
    obtain ⟨A'', h1, R', hR', b, d⟩ := ih _ hlt' (A'.filter (fun L' => p ∉ L'))
      ((Finset.filter_subset _ _).trans hA') (insert p R) (Finset.insert_subset hpW hR) rfl hRA1 hden1
    exact ⟨A'', h1.trans (Finset.filter_subset _ _), R', hR', b, d⟩

end OMAProof66244H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3.H1 := OMAProof66244H1.main
