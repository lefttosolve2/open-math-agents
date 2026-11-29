import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R3
import Mathlib

namespace OMAE1052Mod3

lemma pow_mod3 (p e : ℕ) :
    (p % 3 = 2 ∧ Odd e → p ^ e % 3 = 2) ∧
    (p % 3 = 1 → p ^ e % 3 = 1) ∧
    (p % 3 = 2 ∧ Even e → p ^ e % 3 = 1) := by
  induction e with
  | zero =>
    refine ⟨fun ⟨_, h⟩ => by simp at h, fun _ => by norm_num, fun _ => by norm_num⟩
  | succ e ih =>
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hp, ho⟩
      have he : Even e := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp ho)
      have h1 := ih.2.2 ⟨hp, he⟩
      rw [pow_succ, Nat.mul_mod, h1, hp]
    · intro hp
      have h1 := ih.2.1 hp
      rw [pow_succ, Nat.mul_mod, h1, hp]
    · rintro ⟨hp, he⟩
      have ho : Odd e := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp he)
      have h1 := ih.1 ⟨hp, ho⟩
      rw [pow_succ, Nat.mul_mod, h1, hp]

theorem mod3_iff : ∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  intro p e
  have h := pow_mod3 p e
  constructor
  · intro hc
    have hm := h.1 hc
    omega
  · rintro (h1 | h2)
    · have hm := h.2.1 h1; omega
    · have hm := h.2.2 h2; omega

theorem fac3_bound : ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  intro P e
  rw [Nat.factorization_prod (fun p _ => (by omega : 1 + p ^ e p ≠ 0)), Finsupp.finsetSum_apply]
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs with hc
  · exact (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp ((mod3_iff p (e p)).1 hc)
  · exact Nat.zero_le _

end OMAE1052Mod3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R3.H1 :=
  OMAE1052Mod3.fac3_bound
