import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Finite checks for the wheel bound. Primality is replaced by a trial-division test
that every prime passes, so the prime sum is at most the sum over numbers passing the
test, which the kernel evaluates. The other two bounds are evaluated directly. -/

namespace OMA.P_AgohGiuga_giuga_R2_H1_R1_H2_R1_H2_R1_H1

/-- Trial division by `d, d+1, …` while `d * d ≤ p`, with `fuel` steps. -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if p < d * d then true else if p % d = 0 then false else noDiv p fuel (d + 1)

def passes (p : ℕ) : Bool := noDiv p p 2

theorem noDiv_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ fuel d, 2 ≤ d → noDiv p fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ n ih =>
    intro d hd
    simp only [noDiv]
    split
    · rfl
    · rename_i hlt
      split
      · rename_i hmod
        exfalso
        have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
        · omega
        · rw [h] at hlt
          exact hlt (by nlinarith [hp.two_le])
      · exact ih (d + 1) (by omega)

theorem passes_of_prime {p : ℕ} (hp : p.Prime) : passes p = true :=
  noDiv_of_prime hp p 2 le_rfl

end OMA.P_AgohGiuga_giuga_R2_H1_R1_H2_R1_H2_R1_H1

open OMA.P_AgohGiuga_giuga_R2_H1_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  calc _ ≤ ∑ p ∈ (Finset.range 30030).filter (fun p =>
          (p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29) ∧ passes p = true),
          (1000000000 / p + 1) := by
        apply Finset.sum_le_sum_of_subset
        intro p hp
        simp only [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, hp.2.2, passes_of_prime hp.2.1⟩
    _ ≤ 1085000000 := by decide +kernel
