import OMAReductions.R_Erdos647_erdos_647_variants_lim_R1

-- Reduction Erdos647.erdos_647.variants.lim.R1.H2.R2 of Erdos647.erdos_647.variants.lim.R1.H2
-- Credit: @torikunn
-- Reduces the pure-Nat divergence core of Erdős Problem 647 (lim variant) to:
--   H1: the 2,3-prime-power divisor lower bound (v_2(m)+1)*(v_3(m)+1)*2^(omega_{>3}(m)) <= tau(m)
--   H2: existence of an unbounded stepping-stone chain covered by the 2,3-boosted shadow.

namespace OMA.R_Erdos647_erdos_647_variants_lim_R1_H2_R2

open OMA.R_Erdos647_erdos_647_variants_lim_R1

/-- Lower bound on the divisor count retaining full exponents of primes 2 and 3 and squarefree
contributions from all primes greater than 3. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m →
    (m.factorization 2 + 1) * (m.factorization 3 + 1) *
      2 ^ (m.primeFactors.filter (fun p => 3 < p)).card ≤ m.divisors.card

/-- Stepping-stone chain: for every excess threshold M, there exists an unbounded strictly
increasing sequence of positive integers whose gaps are covered by the 2,3-boosted shadow. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ f : ℕ → ℕ,
    (∀ i, 0 < f i) ∧
    (∀ i, f i < f (i + 1)) ∧
    (∀ i, f (i + 1) + M ≤ f i +
      ((f i).factorization 2 + 1) * ((f i).factorization 3 + 1) *
        2 ^ ((f i).primeFactors.filter (fun p => 3 < p)).card)

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_variants_lim_R1.H2 := by
  intro h1 h2 M
  obtain ⟨f, hpos, hinc, hstep⟩ := h2 M
  refine ⟨f 0 + 1, fun n hn => ?_⟩
  have hgrow : ∀ i, f 0 + i ≤ f i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := hinc i
      omega
  have hex : ∃ j, n ≤ f j := ⟨n, by have := hgrow n; omega⟩
  classical
  let j := Nat.find hex
  have hj_le : n ≤ f j := Nat.find_spec hex
  have hj_pos : 0 < j := by
    by_contra hj0
    have h0 : j = 0 := by omega
    rw [h0] at hj_le
    omega
  let i := j - 1
  have hij : i + 1 = j := by omega
  have hfi_lt : f i < n := by
    have hlt : i < j := by omega
    have hnot : ¬ (n ≤ f i) := Nat.find_min hex hlt
    omega
  refine ⟨f i, hfi_lt, ?_⟩
  have hs := hstep i
  rw [hij] at hs
  have hd := h1 (f i) (hpos i)
  omega

end OMA.R_Erdos647_erdos_647_variants_lim_R1_H2_R2
