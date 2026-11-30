import OMAReductions.R_Erdos7_erdos_7_R1_H1_R1
import Mathlib

-- Reduction Erdos7.erdos_7.R1.H1.R1.H2.R2 of step Erdos7.erdos_7.R1.H1.R1.H2
-- Credit: @DataCraftsmanAU

/-!
# Covering by residue classes: reduce to prime moduli

The step says that no assignment of residues to a finite set of moduli that are all odd, greater
than one and coprime to three can cover the integers. This splits it at the one place where the
arithmetic of the moduli enters, which leaves one deep leaf and one elementary one.

* The first leaf is the case where every modulus is prime: residue classes at primes above three
  never cover `ℤ`, even when one prime serves several residues. That is Hough's theorem
  (arXiv:1703.02133, Theorem 1) in the shape Zudilin asked for, and it carries all the analytic
  content of the step.
* The second leaf is the elementary passage from composite moduli to prime ones: a cover by
  classes `x ≡ r d (mod d)` yields a cover by classes at one prime divisor of each `d`, with the
  residue left alone. The lemma `exists_prime_lift` below proves it in nine lines with
  `Nat.minFac`, so the leaf is stated exactly at the strength the passage needs.

The merged reduction at this node (the BBMST distortion method) keeps prime powers inside its
analytic leaf; this one moves them out in front, so the two routes do not share a leaf.
-/

namespace OMA.R_Erdos7_erdos_7_R1_H1_R1_H2_R2

/-- Classes at primes above three do not cover the integers. -/
def H1 : Prop := ∀ P : Finset (ℕ × ℤ),
  (∀ q ∈ P, q.1.Prime ∧ Odd q.1 ∧ ¬ 3 ∣ q.1) →
  ∃ z : ℤ, ∀ q ∈ P, ¬ (q.1 : ℤ) ∣ z - q.2

/-- One prime divisor of each modulus carries any cover the moduli carry. -/
def H2 : Prop := ∀ (D : Finset ℕ) (r : ℕ → ℤ), (∀ d ∈ D, 1 < d) →
  ∃ P : Finset (ℕ × ℤ),
    (∀ q ∈ P, ∃ d ∈ D, q.1.Prime ∧ q.1 ∣ d ∧ (q.1 : ℤ) ∣ r d - q.2) ∧
    (∀ x : ℤ, (∃ d ∈ D, (d : ℤ) ∣ x - r d) → ∃ q ∈ P, (q.1 : ℤ) ∣ x - q.2)

/-- The passage to prime moduli: keep one prime divisor of every modulus and leave the residue
alone. Each class is a subsequence of the class at that prime, so a cover survives the passage. -/
lemma exists_prime_lift {D : Finset ℕ} (hD : ∀ d ∈ D, 1 < d) (r : ℕ → ℤ) :
    ∃ P : Finset (ℕ × ℤ),
      (∀ q ∈ P, ∃ d ∈ D, q.1.Prime ∧ q.1 ∣ d ∧ (q.1 : ℤ) ∣ r d - q.2) ∧
      (∀ x : ℤ, (∃ d ∈ D, (d : ℤ) ∣ x - r d) → ∃ q ∈ P, (q.1 : ℤ) ∣ x - q.2) := by
  classical
  refine ⟨D.image (fun d => (Nat.minFac d, r d)), ?_, ?_⟩
  · intro q hq
    obtain ⟨d, hd, hfeq⟩ := Finset.mem_image.mp hq
    have hgt : 1 < d := hD d hd
    subst hfeq
    refine ⟨d, hd, Nat.minFac_prime (by omega : d ≠ 1), Nat.minFac_dvd d, ?_⟩
    simpa using (dvd_zero (Nat.minFac d : ℤ))
  · intro x hx
    obtain ⟨d, hd, hdiv⟩ := hx
    refine ⟨(Nat.minFac d, r d), Finset.mem_image_of_mem _ hd, ?_⟩
    refine Dvd.dvd.trans ?_ hdiv
    exact_mod_cast Nat.minFac_dvd d

theorem main : H1 → H2 → OMA.R_Erdos7_erdos_7_R1_H1_R1.H2 := by
  intro h1 h2 D r hD
  obtain ⟨P, hP, hcov⟩ := h2 D r fun d hd => (hD d hd).1
  have hPR : ∀ q ∈ P, q.1.Prime ∧ Odd q.1 ∧ ¬ 3 ∣ q.1 := by
    intro q hq
    obtain ⟨d, hd, hpr, hpd, _⟩ := hP q hq
    obtain ⟨-, hodd, h3⟩ := hD d hd
    have h2q : q.1 ≠ 2 := by
      intro h
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (by rwa [h] at hpd))
    rcases Nat.Prime.eq_two_or_odd hpr with heq | ho
    · exact absurd heq h2q
    · refine ⟨hpr, ⟨q.1 / 2, ?_⟩, fun h => h3 (dvd_trans h hpd)⟩
      omega
  obtain ⟨z, hz⟩ := h1 P hPR
  refine ⟨z, fun d hd hdiv => ?_⟩
  obtain ⟨q, hq, hqz⟩ := hcov z ⟨d, hd, hdiv⟩
  exact hz q hq hqz

end OMA.R_Erdos7_erdos_7_R1_H1_R1_H2_R2
