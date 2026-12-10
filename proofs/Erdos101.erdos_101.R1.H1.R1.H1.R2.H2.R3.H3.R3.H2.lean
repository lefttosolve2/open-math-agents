import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R3
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Reusable geometry & algebraic-curve lemmas for Wave-6A Erdos101 Targets 1, 2, 3
-/

namespace Scratch101W6A1

open EuclideanGeometry MvPolynomial
open scoped Classical Polynomial BigOperators

theorem t2_curve_deg_pderiv :
    ∀ F : MvPolynomial (Fin 2) ℝ, (pderiv 1 F).totalDegree ≤ F.totalDegree := by
  intro F
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
  have hne : MvPolynomial.coeff (s + Finsupp.single 1 1) F ≠ 0 := by
    intro h0; rw [h0] at hs; simp at hs
  have hmem : s + Finsupp.single 1 1 ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (s + Finsupp.single 1 1).sum (fun _ e => e) ≤ F.totalDegree :=
    Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m.sum fun _ e => e) hmem
  have hsum : (s + Finsupp.single 1 1).sum (fun _ e => e) = s.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

-- ============================================================================
-- Target 3: Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R1.H2 (.R1, .R2, .R3)
-- ============================================================================
private lemma four_card_on_line {S : Finset ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, hnc⟩ := hL
  have hset : ((S.filter (fun p => p ∈ line[ℝ, a, b]) : Finset ℝ²) : Set ℝ²) =
      (line[ℝ, a, b] : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, hset, hnc]

theorem t3_nv_line_x_inj :
    ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
      ∀ L ∈ A, Set.InjOn (fun p : ℝ² => p 0) ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
  intro S A hA L hL p hp q hq hpq
  obtain ⟨hpS, hpL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
  obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
  by_contra hne
  exact hA L hL p hpS q hqS hpL hqL hne hpq

theorem t3_nv_four_ordered_x :
    ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
        ∀ L ∈ A, ∃ p₁ ∈ S, ∃ p₂ ∈ S, ∃ p₃ ∈ S, ∃ p₄ ∈ S,
          p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
          p₁ 0 < p₂ 0 ∧ p₂ 0 < p₃ 0 ∧ p₃ 0 < p₄ 0 := by
  intro S _ A hA L hL
  let F := S.filter (fun p => p ∈ L)
  have hcard : F.card = 4 := four_card_on_line (hA L hL).1
  have hinj : Set.InjOn (fun p : ℝ² => p 0) (F : Set ℝ²) :=
    t3_nv_line_x_inj S A (fun M hM => (hA M hM).2) L hL
  let xs := F.image (fun p : ℝ² => p 0)
  have hxcard : xs.card = 4 := by rw [Finset.card_image_of_injOn hinj, hcard]
  let l := xs.sort (· ≤ ·)
  have hlen : l.length = 4 := by rw [Finset.length_sort, hxcard]
  have hsorted : l.Pairwise (· ≤ ·) := Finset.pairwise_sort xs (· ≤ ·)
  have hnodup : l.Nodup := Finset.sort_nodup xs (· ≤ ·)
  have hlt : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i] < l[j] := by
    rw [List.pairwise_iff_getElem] at hsorted
    rw [List.nodup_iff_injective_getElem] at hnodup
    intro i j hi hj hij
    refine lt_of_le_of_ne (hsorted i j hi hj hij) fun heq => ?_
    have hfin : (⟨i, hi⟩ : Fin l.length) = ⟨j, hj⟩ := hnodup heq
    exact Nat.ne_of_lt hij (Fin.mk.inj hfin)
  have hmem : ∀ i (hi : i < l.length), ∃ p ∈ F, p 0 = l[i] := fun i hi => by
    have hx : l[i] ∈ xs := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    exact Finset.mem_image.mp hx
  obtain ⟨p₁, hp₁, h1⟩ := hmem 0 (by omega)
  obtain ⟨p₂, hp₂, h2⟩ := hmem 1 (by omega)
  obtain ⟨p₃, hp₃, h3⟩ := hmem 2 (by omega)
  obtain ⟨p₄, hp₄, h4⟩ := hmem 3 (by omega)
  have h12 : l[0]'(by omega) < l[1]'(by omega) := hlt 0 1 (by omega) (by omega) (by omega)
  have h23 : l[1]'(by omega) < l[2]'(by omega) := hlt 1 2 (by omega) (by omega) (by omega)
  have h34 : l[2]'(by omega) < l[3]'(by omega) := hlt 2 3 (by omega) (by omega) (by omega)
  obtain ⟨hp₁S, hp₁L⟩ := Finset.mem_filter.mp hp₁
  obtain ⟨hp₂S, hp₂L⟩ := Finset.mem_filter.mp hp₂
  obtain ⟨hp₃S, hp₃L⟩ := Finset.mem_filter.mp hp₃
  obtain ⟨hp₄S, hp₄L⟩ := Finset.mem_filter.mp hp₄
  exact ⟨p₁, hp₁S, p₂, hp₂S, p₃, hp₃S, p₄, hp₄S, hp₁L, hp₂L, hp₃L, hp₄L,
    h1.symm ▸ h2.symm ▸ h12, h2.symm ▸ h3.symm ▸ h23, h3.symm ▸ h4.symm ▸ h34⟩

end Scratch101W6A1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R3.H2 := Scratch101W6A1.t2_curve_deg_pderiv
