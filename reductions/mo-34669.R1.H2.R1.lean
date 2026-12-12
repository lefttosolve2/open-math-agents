import OMAReductions.R_mo_34669_R1

/-!
# A moving boundary for Gilbreath's triangle

Source: https://mathoverflow.net/questions/34669
Credit: @Topgrace

Index a cell by its row r and the index i+r of its last contributing prime.
In the interior, {0,2} is closed under absolute differences. On the left
edge, taking a difference against either value preserves 1.

A trusted row up to endpoint N can therefore be extended to endpoint 2N
by checking only the new band of endpoints (N, 2N] on a single later row.
The height can be chosen independently in each band, at most N/32.
In particular no infinite condition below examines the left edge.
-/

namespace OMA.R_mo_34669_R1_H2_R1

open OMA.S_mo_34669 (d)

/-- The first 4097 primes, compressed into a single test at row 64. -/
def H1 : Prop :=
  d 64 0 = 1 ∧ ∀ i : ℕ, 0 < i → i + 64 ≤ 4096 → d 64 i = 0 ∨ d 64 i = 2

/-- For each dyadic band, find one row on which its interior is binary. -/
def H2 : Prop :=
  ∀ j : ℕ, ∃ r : ℕ, 64 * 2^j ≤ r ∧ r ≤ 128 * 2^j ∧
    ∀ i : ℕ, 4096 * 2^j < i + r → i + r ≤ 8192 * 2^j → d r i = 0 ∨ d r i = 2

theorem advance {r N : ℕ} (h : d r 0 = 1 ∧
      ∀ i : ℕ, 0 < i → i + r ≤ N → d r i = 0 ∨ d r i = 2) (hr : r < N) : d (r + 1) 0 = 1 ∧
      ∀ i : ℕ, 0 < i → i + (r + 1) ≤ N → d (r + 1) i = 0 ∨ d (r + 1) i = 2 := by
  constructor
  · have h0 := h.1
    have h1 := h.2 1 (by omega) (by omega)
    change Nat.dist (d r 1) (d r 0) = 1
    rcases h1 with h1 | h1 <;> rw [h0, h1] <;> decide
  · intro i hi hiN
    have ha := h.2 i hi (by omega)
    have hb := h.2 (i+1) (by omega) (by omega)
    rw [d, Nat.dist]
    omega

theorem fill {r N : ℕ} (h : d r 0 = 1 ∧
      ∀ i : ℕ, 0 < i → i + r ≤ N → d r i = 0 ∨ d r i = 2) (s : ℕ) (hrs : r ≤ s) (hs : s ≤ N) :
    d s 0 = 1 ∧
      ∀ i : ℕ, 0 < i → i + s ≤ N → d s i = 0 ∨ d s i = 2 := by
  induction s, hrs using Nat.le_induction with
  | base => exact h
  | succ s _ ih => exact advance (ih (by omega)) (by omega)

theorem extend (ha : H1) (hb : H2) (j : ℕ) :
    d (64 * 2^j) 0 = 1 ∧
      ∀ i : ℕ, 0 < i → i + (64 * 2^j) ≤ (4096 * 2^j) → d (64 * 2^j) i = 0 ∨ d (64 * 2^j) i = 2 := by
  induction j with
  | zero => simp only [pow_zero, mul_one]; exact ha
  | succ j ih =>
    obtain ⟨r, hl, hu, band⟩ := hb j
    have old := fill ih r hl (by omega)
    have joined : d r 0 = 1 ∧
      ∀ i : ℕ, 0 < i → i + r ≤ (8192 * 2^j) → d r i = 0 ∨ d r i = 2 := by
      refine ⟨old.1, ?_⟩
      intro i hi hn
      rcases le_or_gt (i+r) (4096 * 2^j) with h | h
      · exact old.2 i hi h
      · exact band i h hn
    rw [pow_succ, show 64 * (2^j * 2) = 128 * 2^j by ring,
      show 4096 * (2^j * 2) = 8192 * 2^j by ring]
    exact fill joined (128 * 2^j) hu (by omega)

/-- The finite certificate alone settles all newly covered rows. -/
theorem through4096 (ha : H1) {k : ℕ} (hk : 64 ≤ k) (hu : k ≤ 4096) : d k 0 = 1 :=
  (fill (r := 64) (N := 4096) ha k hk hu).1

theorem main : H1 → H2 → OMA.R_mo_34669_R1.H2 := by
  intro ha hb k hk
  obtain ⟨j, hj, hprev⟩ : ∃ j : ℕ, k ≤ 4096 * 2^j ∧ 64 * 2^j ≤ k := by
    have e : ∃ j : ℕ, k ≤ 4096 * 2^j := ⟨k, by have := Nat.lt_two_pow_self (n := k); omega⟩
    refine ⟨Nat.find e, Nat.find_spec e, ?_⟩
    generalize hj : Nat.find e = j
    cases j with
    | zero => norm_num; omega
    | succ j =>
      have := Nat.find_min e (show j < Nat.find e by omega)
      rw [pow_succ]
      omega
  exact (fill (extend ha hb j) k hprev hj).1

end OMA.R_mo_34669_R1_H2_R1
