import FormalConjectures.ErdosProblems.«455»

/-! Inspired by the chain-count approach of https://satoru.net/math/455/
(section 5). Overlap allows us to count distinct starting primes. H1 is
deterministic. H2 concerns only finite chains, with arbitrary continuation
of the function a beyond k+1. The scarcity in H2 is unproved. -/

namespace OMA.R_Erdos455_erdos_455_R3
open Filter

def H1 : Prop :=
  ∀ (q : ℕ → ℕ), StrictMono q → Monotone (fun i => q (i+1) - q i) →
  ∀ C n k : ℕ, 4*(k+1) ≤ n → q n ≤ C*n^2 →
  ∃ F : Finset ℕ, n ≤ 8*F.card ∧ ∀ i ∈ F, 1 ≤ i ∧ i+k+1 ≤ n ∧
    q (i+k+1) - q (i+k) ≤ 2*C*n ∧
    (q (i+k+1) - q (i+k)) - (q (i+1) - q i) ≤ 16*C*k

def H2 : Prop :=
  ∀ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, k ≤ Nat.sqrt n ∧ 4*(k+1) ≤ n ∧
    ∀ S : Finset ℕ, (∀ x ∈ S, ∃ a : ℕ → ℕ, a 0 = x ∧ a (k+1) ≤ C*n^2 ∧
      (∀ j ≤ k+1, (a j).Prime) ∧ (∀ j ≤ k, a j < a (j+1)) ∧
      (∀ j < k, a (j+1) - a j ≤ a (j+2) - a (j+1)) ∧
      a (k+1) - a k ≤ 2*C*n ∧ (a (k+1) - a k) - (a 1 - a 0) ≤ 16*C*k) →
      8*S.card < n

theorem main : H1 → H2 → type_of% @Erdos455.erdos_455 := by
  intro hw hs q hq hp
  have hd : Monotone (fun i => q (i+1) - q i) :=
    monotone_nat_of_le_succ (fun i => (hp i).2)
  refine tendsto_atTop.mpr ?_
  intro b
  obtain ⟨C, hC⟩ := exists_nat_gt b
  filter_upwards [hs C, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  obtain ⟨k, _, hk, hrare⟩ := hn
  have hlarge : C*n^2 < q n := by
    by_contra! hsmall
    obtain ⟨F, hF, hgood⟩ := hw q hq hd C n k hk hsmall
    have hbad : 8*(F.image q).card < n := by
      apply hrare
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, hend, hgap, hspread⟩ := hgood i hi
      refine ⟨fun j => q (i+j), rfl, ?_, fun j _ => (hp (i+j)).1, ?_, ?_, ?_, ?_⟩
      · exact (hq.monotone (by omega)).trans hsmall
      · intro j _
        exact hq (by omega)
      · intro j _
        simpa only [Nat.add_assoc] using (hp (i+j)).2
      · simpa only [Nat.add_assoc] using hgap
      · simpa only [Nat.add_assoc, Nat.add_zero] using hspread
    rw [Finset.card_image_of_injective _ hq.injective] at hbad
    omega
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn1
  apply le_trans hC.le
  apply (le_div_iff₀ (sq_pos_of_pos hnpos)).2
  exact_mod_cast hlarge.le

end OMA.R_Erdos455_erdos_455_R3

