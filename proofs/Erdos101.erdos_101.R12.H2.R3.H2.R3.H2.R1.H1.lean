import OMAReductions.R_Erdos101_erdos_101_R12_H2_R3_H2_R3_H2_R1
import Mathlib
namespace OMAProof104202H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R3_H2_R1.H1 := by
  intro δ hδ U Q hU hQ hcard
  have hδU : (0:ℝ) ≤ δ * U.card := by positivity
  have key : ∀ k : ℕ, ∀ T : Finset (ℝ² × ℝ² × ℝ² × ℝ²),
      (U.filter (fun y => (T.filter (fun q => y ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).Nonempty)).card = k →
      ∃ T' ⊆ T, (T' = T ∨ (T.card : ℝ) < T'.card + δ * U.card * k) ∧
        ∀ x ∈ U, (T'.filter (fun q => x ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).Nonempty →
          δ * U.card ≤ ((T'.filter (fun q => x ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).card : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro T hk
    by_cases hall : ∀ x ∈ U, (T.filter (fun q => x ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).Nonempty → δ * U.card ≤ ((T.filter (fun q => x ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).card : ℝ)
    · exact ⟨T, subset_refl _, Or.inl rfl, hall⟩
    · push Not at hall
      obtain ⟨x, hxU, hne, hlt⟩ := hall
      have hsub : (U.filter (fun y => ((T.filter (fun q => x ∉ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).filter (fun q => y ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).Nonempty)) ⊂ (U.filter (fun y => (T.filter (fun q => y ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).Nonempty)) := by
        refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨x, ?_, ?_⟩
        · intro y hy
          obtain ⟨hyU, q, hq⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨hyU, q, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1, (Finset.mem_filter.mp hq).2⟩⟩
        · exact Finset.mem_filter.mpr ⟨hxU, hne⟩
        · intro hx
          obtain ⟨-, q, hq⟩ := Finset.mem_filter.mp hx
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2 (Finset.mem_filter.mp hq).2
      have hk1 := Finset.card_lt_card hsub
      rw [hk] at hk1
      obtain ⟨T', hT'sub, hor, hgood⟩ := ih _ hk1 (T.filter (fun q => x ∉ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))) rfl
      refine ⟨T', hT'sub.trans (Finset.filter_subset _ _), Or.inr ?_, hgood⟩
      have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun q => x ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))
      have hs : (T.card : ℝ) = (T.filter (fun q => x ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).card + (T.filter (fun q => x ∉ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).card := by
        exact_mod_cast hsplit.symm
      have hk1' : ((U.filter (fun y => ((T.filter (fun q => x ∉ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).filter (fun q => y ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).Nonempty)).card : ℝ) + 1 ≤ k := by
        exact_mod_cast hk1
      have h0 : (0:ℝ) ≤ (U.filter (fun y => ((T.filter (fun q => x ∉ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).filter (fun q => y ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).Nonempty)).card := Nat.cast_nonneg _
      have hm := mul_le_mul_of_nonneg_left hk1' hδU
      rcases hor with heq | hlt2
      · rw [heq]
        nlinarith
      · nlinarith
  obtain ⟨T, hTQ, hor, hgood⟩ := key _ Q rfl
  refine ⟨T, hTQ, ?_, hgood⟩
  have hkU : ((U.filter (fun y => (Q.filter (fun q => y ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).Nonempty)).card : ℝ) ≤ U.card := by exact_mod_cast Finset.card_filter_le _ _
  have hUpos : (0:ℝ) < U.card := by exact_mod_cast hU
  have hQpos : (0:ℝ) < Q.card := lt_of_lt_of_le (by positivity) hcard
  rcases hor with heq | hlt
  · rw [heq]
    exact Finset.card_pos.mp (by exact_mod_cast hQpos)
  · have h1 : δ * U.card * ((U.filter (fun y => (Q.filter (fun q => y ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).Nonempty)).card : ℝ) ≤ δ * U.card * U.card :=
      mul_le_mul_of_nonneg_left hkU hδU
    have : (0:ℝ) < T.card := by nlinarith
    exact Finset.card_pos.mp (by exact_mod_cast this)

end OMAProof104202H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R3_H2_R1.H1 := OMAProof104202H1.main
