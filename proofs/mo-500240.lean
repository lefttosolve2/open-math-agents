import OMAStatements.S_mo_500240
import Mathlib

namespace OMA.Proof_mo_500240

open OMA.S_mo_500240

private def pA : ℝ × ℝ := (0, 5)
private def pB : ℝ × ℝ := (-4, -3)
private def pC : ℝ × ℝ := (4, -3)
private def pD : ℝ × ℝ := (0, -4)
private def pO : ℝ × ℝ := (0, 0)
private noncomputable def S4 : Finset (ℝ × ℝ) := {pA, pB, pC, pD}

private lemma edist2_le_iff {p q : ℝ × ℝ} {r : ℝ} (hr : 0 ≤ r) :
    edist2 p q ≤ r ↔ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ r ^ 2 := by
  unfold edist2
  constructor
  · intro h
    have hsq : (Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)) ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  · intro h
    rw [← Real.sqrt_sq hr]
    exact Real.sqrt_le_sqrt h

private lemma edist2_eq_sq {p q : ℝ × ℝ} :
    (edist2 p q) ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  unfold edist2
  exact Real.sq_sqrt (by positivity)

private lemma smallest_S4 : IsSmallestEnclosing S4 pO 5 := by
  constructor
  · intro p hp
    rw [edist2_le_iff (by norm_num)]
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num [pA, pB, pC, pD, pO]
  · intro c r hc
    have hr0 : 0 ≤ r := le_trans (Real.sqrt_nonneg _) (hc pA (by simp [S4]))
    have hA : (pA.1 - c.1) ^ 2 + (pA.2 - c.2) ^ 2 ≤ r ^ 2 :=
      (edist2_le_iff hr0).mp (hc pA (by simp [S4]))
    have hB : (pB.1 - c.1) ^ 2 + (pB.2 - c.2) ^ 2 ≤ r ^ 2 :=
      (edist2_le_iff hr0).mp (hc pB (by simp [S4]))
    have hC : (pC.1 - c.1) ^ 2 + (pC.2 - c.2) ^ 2 ≤ r ^ 2 :=
      (edist2_le_iff hr0).mp (hc pC (by simp [S4]))
    norm_num [pA, pB, pC] at hA hB hC
    nlinarith [sq_nonneg c.1, sq_nonneg c.2]

private lemma main_disproof : ¬ (∀ (S : Finset (ℝ × ℝ)), S.Nonempty →
    ∀ (c : ℝ × ℝ) (r : ℝ), IsSmallestEnclosing S c r →
      ∃ p ∈ S, ∃ q ∈ S, (∀ x ∈ S, ∀ y ∈ S, edist2 x y ≤ edist2 p q) ∧
        edist2 p c = r ∧ edist2 q c = r) := by
  intro hall
  obtain ⟨p, hp, q, hq, hmax, hp_on, hq_on⟩ :=
    hall S4 ⟨pA, by simp [S4]⟩ pO 5 smallest_S4
  have hAD_le : edist2 pA pD ≤ edist2 p q := hmax pA (by simp [S4]) pD (by simp [S4])
  have h81 : 81 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
    have hnn : 0 ≤ edist2 pA pD := Real.sqrt_nonneg _
    have hsq : edist2 pA pD ^ 2 ≤ edist2 p q ^ 2 := pow_le_pow_left₀ hnn hAD_le 2
    rw [edist2_eq_sq, edist2_eq_sq] at hsq
    norm_num [pA, pD] at hsq
    linarith
  have hp_not_D : p ≠ pD := by
    rintro rfl
    have hsq := congr_arg (fun t : ℝ => t ^ 2) hp_on
    rw [edist2_eq_sq] at hsq
    norm_num [pD, pO] at hsq
  have hq_not_D : q ≠ pD := by
    rintro rfl
    have hsq := congr_arg (fun t : ℝ => t ^ 2) hq_on
    rw [edist2_eq_sq] at hsq
    norm_num [pD, pO] at hsq
  simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl
  · rcases hq with rfl | rfl | rfl | rfl
    · norm_num [pA] at h81
    · norm_num [pA, pB] at h81
    · norm_num [pA, pC] at h81
    · exact hq_not_D rfl
  · rcases hq with rfl | rfl | rfl | rfl
    · norm_num [pA, pB] at h81
    · norm_num [pB] at h81
    · norm_num [pB, pC] at h81
    · exact hq_not_D rfl
  · rcases hq with rfl | rfl | rfl | rfl
    · norm_num [pA, pC] at h81
    · norm_num [pB, pC] at h81
    · norm_num [pC] at h81
    · exact hq_not_D rfl
  · exact hp_not_D rfl

end OMA.Proof_mo_500240

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500240.main) :=
  OMA.Proof_mo_500240.main_disproof
