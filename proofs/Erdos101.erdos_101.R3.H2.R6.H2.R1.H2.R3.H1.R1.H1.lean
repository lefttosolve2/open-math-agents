import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3_H1_R1
import Mathlib
namespace OMAProof84421H1
open EuclideanGeometry
open scoped Classical
lemma l4_mono {S T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hTS : T ⊆ S)
    (hall : ∀ x ∈ S, x ∈ L → x ∈ T) : L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
  obtain ⟨⟨a, ha, b, hb, hab, he⟩, h2⟩ := h
  have haL : a ∈ L := by rw [← he]; exact left_mem_affineSpan_pair ℝ a b
  have hbL : b ∈ L := by rw [← he]; exact right_mem_affineSpan_pair ℝ a b
  refine ⟨⟨a, hall a ha haL, b, hall b hb hbL, hab, he⟩, ?_⟩
  have e : (L : Set ℝ²) ∩ (T : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hTS h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hall x h2 h1⟩⟩
  rw [e]
  exact h2

theorem main : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3_H1_R1.H1 := by
  intro s n U A hn hU hA hnA
  classical
  have key : ∀ V : Finset ℝ², ∀ E : Finset (AffineSubspace ℝ ℝ²), V ⊆ U → E ⊆ A →
      (∀ L ∈ E, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) → 0 < 4 * s * E.card →
      n * V.card ≤ 4 * s * E.card →
      ∃ V ⊆ U, V.Nonempty ∧ ∃ E ⊆ A, (∀ L ∈ E, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) ∧
        ∀ p ∈ V, n ≤ 4 * s * (E.filter (fun L => p ∈ L)).card := by
    intro V
    induction V using Finset.strongInduction with
    | H V ih =>
    intro E hVU hEA hEV hpos hinv
    by_cases hlow : ∃ p ∈ V, 4 * s * (E.filter (fun L => p ∈ L)).card < n
    · obtain ⟨p, hpV, hp⟩ := hlow
      set E' := E.filter (fun L => p ∉ L) with hE'
      have hsplit := Finset.card_filter_add_card_filter_not (s := E) (fun L => p ∈ L)
      have hcV := Finset.card_erase_add_one hpV
      have hEV' : ∀ L ∈ E', L ∈ linesWithPointsFor 4 ((V.erase p : Finset ℝ²) : Set ℝ²) := by
        intro L hL
        obtain ⟨hLE, hpL⟩ := Finset.mem_filter.mp hL
        exact l4_mono (hEV L hLE) (Finset.erase_subset p V)
          (fun x hx hxL => Finset.mem_erase.mpr ⟨fun h => hpL (h ▸ hxL), hx⟩)
      have e1 : n * V.card = n * (V.erase p).card + n := by rw [← hcV]; ring
      have e2 : 4 * s * E.card = 4 * s * (E.filter (fun L => p ∈ L)).card + 4 * s * E'.card := by
        rw [← hsplit]; ring
      have h3 : n * (V.erase p).card < 4 * s * E'.card := by linarith
      exact ih (V.erase p) (Finset.erase_ssubset hpV) E' ((Finset.erase_subset p V).trans hVU)
        ((Finset.filter_subset _ _).trans hEA) hEV' (lt_of_le_of_lt (Nat.zero_le _) h3) h3.le
    · push Not at hlow
      have hEpos : 0 < E.card := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hpos; exact lt_irrefl 0 hpos)
      obtain ⟨L, hL⟩ := Finset.card_pos.mp hEpos
      obtain ⟨⟨a, ha, -⟩, -⟩ := hEV L hL
      exact ⟨V, hVU, ⟨a, ha⟩, E, hEA, hEV, hlow⟩
  apply key U A (subset_refl _) (subset_refl _) hA
  · exact lt_of_lt_of_le (by positivity) hnA
  · calc n * U.card ≤ n * n := Nat.mul_le_mul_left _ hU
      _ = n ^ 2 := by ring
      _ ≤ _ := hnA

end OMAProof84421H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3_H1_R1.H1 := OMAProof84421H1.main
