import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H2_R2

/-- Greedily retaining an edge of a loopless partial injection costs at most
three edges, counting the retained edge and its predecessor and successor. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f (A : Set ℕ) →
    (∀ p ∈ A, f p ≠ p) →
    ∃ B ⊆ A, Disjoint B (B.image f) ∧ A.card ≤ 3 * B.card

/-- Uniform bound for pairs involving mutually distinct prime endpoints. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ (B : Finset ℕ) (f : ℕ → ℕ), Disjoint B (B.image f) →
    Set.InjOn f (B : Set ℕ) →
    (∀ p ∈ B, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p ≠ 1 ∧
      f p ∈ n.primeFactors ∧ f p ≠ 2 ∧ f p ∣ p ^ n.factorization p + 1 ∧
      orderOf (p : ZMod (f p)) = 2 * n.factorization p) → B.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5.H2 := by
  intro thin bounded
  obtain ⟨K, bound⟩ := bounded
  refine ⟨3 * K, ?_⟩
  intro n hn four A src f inj edge
  have noLoop (p : ℕ) (hp : p ∈ A) : f p ≠ p := by
    intro eq
    have pm := (src p hp).1
    have prime := Nat.prime_of_mem_primeFactors pm
    have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pm)
    have dv := (edge p hp).2.2.1
    rw [eq] at dv
    have one : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_pow_self p pos.ne')).mpr dv
    exact prime.not_dvd_one one
  obtain ⟨B, sub, disj, card⟩ := thin A f inj noLoop
  have small := bound n hn four B f disj (inj.mono (by exact_mod_cast sub)) (by
    intro p hp
    obtain ⟨pm, odd, rep⟩ := src p (sub hp)
    exact ⟨pm, odd, rep, edge p (sub hp)⟩)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H2_R2
