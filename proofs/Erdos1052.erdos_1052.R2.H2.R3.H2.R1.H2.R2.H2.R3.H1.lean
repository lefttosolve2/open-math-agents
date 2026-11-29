import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R2.H2.R3.H1

Credit: @DPS0340
-/

namespace W26P_Erdos1052_R2H2R3H2R1H2R2H2R3H1

open scoped BigOperators

private lemma sq_not_dvd_rhs (b : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) (h3 : ∀ p ∈ S, 3 ≤ p) (r : ℕ) (hrS : r ∈ S) :
    ¬ r * r ∣ (2 * b) * ∏ p ∈ S, p := by
  have hr := (hS r hrS).1
  have hr2 : r ≠ 2 := by have := h3 r hrS; omega
  have hsplit : ∏ p ∈ S, p = r * ∏ p ∈ S.erase r, p :=
    (Finset.mul_prod_erase S (fun p => p) hrS).symm
  rw [hsplit]
  intro h
  have h1 : r * r ∣ r * (2 * b * ∏ p ∈ S.erase r, p) := by
    rw [show r * (2 * b * ∏ p ∈ S.erase r, p) = 2 * b * (r * ∏ p ∈ S.erase r, p) by ring]
    exact h
  have h' : r ∣ 2 * b * ∏ p ∈ S.erase r, p :=
    (Nat.mul_dvd_mul_iff_left hr.pos).mp h1
  rcases hr.dvd_mul.mp h' with h2b | hrest
  · rcases hr.dvd_mul.mp h2b with h2 | hb
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
    · exact (hS r hrS).2 hb
  · obtain ⟨p, hp, hrp⟩ := (hr.prime.dvd_finsetProd_iff _).mp hrest
    exact (Finset.ne_of_mem_erase hp) ((Nat.prime_dvd_prime_iff_eq hr (hS p (Finset.mem_of_mem_erase hp)).1).mp hrp).symm

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R3.H1 := by
  intro b u S hS h3 hbal q hqS r hrS hrq
  have hkey : ¬ r * r ∣ u * ∏ p ∈ S, (1 + p) := by
    rw [hbal]; exact sq_not_dvd_rhs b S hS h3 r hrS
  refine ⟨fun hru => hkey ?_, fun p hpS hpq hrp => hkey ?_⟩
  · exact mul_dvd_mul hru (hrq.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hqS))
  · have hsplit : ∏ x ∈ S, (1 + x) = (1 + q) * ((1 + p) * ∏ x ∈ (S.erase q).erase p, (1 + x)) := by
      rw [← Finset.mul_prod_erase S (fun x => 1 + x) hqS,
          ← Finset.mul_prod_erase (S.erase q) (fun x => 1 + x) (Finset.mem_erase.mpr ⟨hpq, hpS⟩)]
    rw [hsplit, ← mul_assoc (1 + q)]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (mul_dvd_mul hrq hrp) _) u

end W26P_Erdos1052_R2H2R3H2R1H2R2H2R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R3.H1 :=
  W26P_Erdos1052_R2H2R3H2R1H2R2H2R3H1.sol
