import OMAReductions.R_Erdos387_erdos_387_variants_schinzel_R1
import Mathlib

-- Proof of Erdos387.erdos_387.variants.schinzel.R1.H1
-- Credit: @DiscoCharlie

open Filter Erdos387

namespace OMA.P_Erdos387_erdos_387_variants_schinzel_R1_H1

private lemma sub_dvd_descFactorial {n k i : ℕ} (hi : i < k) :
    n - i ∣ n.descFactorial k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rw [Nat.descFactorial_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact dvd_mul_of_dvd_right (ih hlt) (n - m)
    · exact dvd_mul_right (n - i) (n.descFactorial i)

private lemma small_prime_cover {k n : ℕ} (hk : 2 ≤ k)
    (h : ∀ i < k, ¬ n - i ∣ n.choose k) :
    k + 2 ≤ n ∧ ∀ i < k, ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ∣ (n - i) := by
  have hn_ge : k + 2 ≤ n := by
    by_contra hlt
    push_neg at hlt
    by_cases hlt_k : n < k
    · have h0 := h 0 (by omega)
      rw [Nat.choose_eq_zero_of_lt hlt_k] at h0
      exact h0 (dvd_zero _)
    · by_cases heq_k : n = k
      · subst heq_k
        have hi := h (n - 1) (by omega)
        rw [Nat.choose_self] at hi
        have h1 : n - (n - 1) = 1 := by omega
        rw [h1] at hi
        exact hi (one_dvd 1)
      · have heq : n = k + 1 := by omega
        subst heq
        have h0 := h 0 (by omega)
        rw [Nat.sub_zero, Nat.choose_succ_self_right] at h0
        exact h0 dvd_rfl
  refine ⟨hn_ge, fun i hi => ?_⟩
  have hdvd : n - i ∣ k.factorial * n.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact sub_dvd_descFactorial hi
  have hncop : ¬ Nat.Coprime (n - i) k.factorial := by
    intro hcop
    exact h i hi (hcop.dvd_of_dvd_mul_left hdvd)
  set g := Nat.gcd (n - i) k.factorial
  have hg_ne1 : g ≠ 1 := hncop
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (n - i) (Nat.factorial_pos k)
  have hp : g.minFac.Prime := Nat.minFac_prime hg_ne1
  have hpg : g.minFac ∣ g := Nat.minFac_dvd g
  have hpn : g.minFac ∣ n - i := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpf : g.minFac ∣ k.factorial := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  exact ⟨g.minFac, hp, hp.dvd_factorial.mp hpf, hpn⟩

theorem proof : OMA.R_Erdos387_erdos_387_variants_schinzel_R1.H1 := by
  constructor
  · intro h
    filter_upwards [h, eventually_ge_atTop 2] with k hk hk2 hnp
    obtain ⟨n, hn⟩ := hk hnp
    obtain ⟨hn_ge, hcov⟩ := small_prime_cover hk2 hn
    exact ⟨n, hn_ge, hcov, hn⟩
  · intro h
    filter_upwards [h] with k hk hnp
    obtain ⟨n, _, _, hn⟩ := hk hnp
    exact ⟨n, hn⟩

end OMA.P_Erdos387_erdos_387_variants_schinzel_R1_H1

theorem OMA.solution : OMA.R_Erdos387_erdos_387_variants_schinzel_R1.H1 :=
  OMA.P_Erdos387_erdos_387_variants_schinzel_R1_H1.proof
