import InfoTheory.Problems.FiniteStateChannelCapacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-block estimates for the two suprema defining the catalogue's rates. -/

namespace InfoTheory.Solutions.FSC

open InfoTheory.Problems.FiniteStateChannelCapacity

private theorem eventually_intercept_lt (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → B < ε * (n : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (B / ε)
  refine ⟨k + 1, by omega, fun n hn => ?_⟩
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have h := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hk hkn)
  simpa [mul_comm] using h

/-- The bounds use a common input law for the lower estimate at all physical states.
For the upper estimate it suffices to test one fixed initial state. -/
theorem capacity_eq_of_block_bounds {kX kY kS : ℕ} (W : FiniteStateChannel kX kY kS)
    (s : Fin kS) (C B : ℝ)
    (lower : ∀ n : ℕ, ∃ P : ProbDist (Fin n → Fin kX),
      ∀ t : Fin kS, (n : ℝ) * C - B ≤ fscBlockMI W n t P)
    (upper : ∀ (n : ℕ) (P : ProbDist (Fin n → Fin kX)),
      fscBlockMI W n s P ≤ (n : ℝ) * C + B) :
    fscCapacity W = C := by
  have block (n : ℕ) : (n : ℝ) * C - B ≤ fscMaxMinMI W n ∧
      fscMaxMinMI W n ≤ (n : ℝ) * C + B := by
    obtain ⟨P, hP⟩ := lower n
    let S := {m : ℝ | ∃ P : ProbDist (Fin n → Fin kX), ∀ t : Fin kS, m ≤ fscBlockMI W n t P}
    have mem : (n : ℝ) * C - B ∈ S := ⟨P, hP⟩
    have ub : ∀ m ∈ S, m ≤ (n : ℝ) * C + B := fun _ ⟨Q, hQ⟩ => (hQ s).trans (upper n Q)
    exact ⟨le_csSup ⟨_, ub⟩ mem, csSup_le ⟨_, mem⟩ ub⟩
  let S := {r : ℝ | ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      r - ε ≤ fscMaxMinMI W n / (n : ℝ)}
  change sSup S = C
  have hmem : C ∈ S := by
    intro ε hε
    obtain ⟨N, hN, hB⟩ := eventually_intercept_lt B hε
    refine ⟨N, hN, fun n hn => ?_⟩
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hN.trans_le hn
    apply (le_div_iff₀ hn').mpr
    have hb := hB n hn
    have hl := (block n).1
    linarith only [hb, hl]
  have ub : ∀ r ∈ S, r ≤ C := by
    intro r hr
    by_contra! h
    let ε := (r - C) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨k, hk, hrate⟩ := hr ε hε
    obtain ⟨l, _, hB⟩ := eventually_intercept_lt B hε
    let n := max k l
    have hkn : k ≤ n := le_max_left _ _
    have hln : l ≤ n := le_max_right _ _
    have hn : 0 < (n : ℝ) := by exact_mod_cast hk.trans_le hkn
    have hrn := (le_div_iff₀ hn).mp (hrate n hkn)
    have hb := hB n hln
    have hu := (block n).2
    dsimp [ε] at hrn hb
    linarith only [hrn, hb, hu]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ ub) (le_csSup ⟨C, ub⟩ hmem)

/-- The catalogue's liminf quantifiers only require an upper bound along an
unbounded subsequence. The prefix of `M` symbols may have any initial law. -/
theorem markovRate_lt_of_block_loss {kX kY kS M : ℕ}
    (W : FiniteStateChannel kX kY kS) (Q : MarkovInput kX M)
    (D : ∀ (n : ℕ), M ≤ n → ProbDist (Fin n → Fin kX))
    (hD : ∀ (n : ℕ) (h : M ≤ n), (D n h).pmf = markovBlockProb Q n h)
    (s : Fin kS) {C B δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) {L : ℕ} (hL : 0 < L)
    (upper : ∀ j : ℕ, fscBlockMI W (M + j * L) s (D _ (Nat.le_add_right _ _)) ≤
      ((M + j * L : ℕ) : ℝ) * C + B - (j : ℝ) * δ) :
    fscMarkovRate W Q < C := by
  let S := {r : ℝ | ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (hMN : M ≤ N),
    ∀ (n : ℕ) (hn : N ≤ n) (t : Fin kS),
      r - ε ≤ fscBlockMI W n t (D n (hMN.trans hn)) / (n : ℝ)}
  have hS : fscMarkovRate W Q = sSup S := by
    simp only [S, fscMarkovRate, fscBlockMI, hD]
  rw [hS]
  rcases S.eq_empty_or_nonempty with hempty | hne
  · simpa [hempty, Real.sSup_empty] using hC
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  let R := C - δ / (L : ℝ)
  have hR : R < C := sub_lt_self _ (div_pos hδ hL')
  refine lt_of_le_of_lt (csSup_le hne ?_) hR
  intro r hr
  by_contra! h
  let ε := (r - R) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N, _, hrate⟩ := hr ε hε
  obtain ⟨k, hk, hint⟩ := eventually_intercept_lt (B + (M : ℝ) * (δ / L)) hε
  let j := max N k
  let n := M + j * L
  have hjn : j ≤ n := by
    have hj : j * 1 ≤ j * L := Nat.mul_le_mul_left j hL
    dsimp [n]; omega
  have hNn : N ≤ n := (le_max_left _ _).trans hjn
  have hkn : k ≤ n := (le_max_right _ _).trans hjn
  have hn : 0 < (n : ℝ) := by exact_mod_cast hk.trans_le hkn
  have hrn := (le_div_iff₀ hn).mp (hrate n hNn s)
  have hBn := hint n hkn
  have hu := upper j
  change fscBlockMI W n s _ ≤ (n : ℝ) * C + B - (j : ℝ) * δ at hu
  have hcross : ((j : ℝ) * (L : ℝ)) * (δ / L) = (j : ℝ) * δ := by
    rw [mul_assoc, mul_div_cancel₀ _ hL'.ne']
  have hform : (n : ℝ) * C + B - (j : ℝ) * δ =
      (n : ℝ) * R + (B + (M : ℝ) * (δ / L)) := by
    dsimp [n, R]
    push_cast
    linarith only [hcross]
  rw [hform] at hu
  dsimp [ε] at hrn hBn
  linarith only [hrn, hBn, hu]

end InfoTheory.Solutions.FSC
