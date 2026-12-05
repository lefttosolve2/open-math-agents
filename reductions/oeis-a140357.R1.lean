import OMAStatements.S_oeis_a140357

-- Reduction oeis-a140357.R1 of A140357: a(1)=1; a(n)=floor(4*a(n-1)*(n-a(n-1)) / n) for n > 1.
-- Credit: @hafidh561
--
-- `orbit n x j` is the term at absolute index `n + j` of the sequence started with value `x` at
-- index `n`; the canonical A140357 sequence is `orbit 1 1`. Once two orbits agree at the same
-- absolute index they agree forever (the rule only sees the current index and value), so it is
-- enough to find one common index.
--
-- The whole finite box `n <= 178` is settled here by kernel reduction: 167 rule steps take every
-- start `1 <= x <= n` with `n <= 178` onto the canonical orbit. Only the tail `n >= 179` remains:
-- it is split into the two halves `2x <= n` and `n < 2x` of the state space.

namespace OMA.R_oeis_a140357_R1

open OMA.S_oeis_a140357

set_option maxHeartbeats 8000000 in
/-- Kernel-checked base case: 167 steps join every start with `n <= 178` to `orbit 1 1`. -/
theorem finCert : ∀ n ∈ Finset.Icc 1 178, ∀ x ∈ Finset.Icc 1 n,
    orbit n x 167 = orbit 1 1 (n - 1 + 167) := by
  decide +kernel

/-- Every start with `n <= 178` joins the canonical orbit. -/
theorem finite (n x : ℕ) (hn : 1 ≤ n) (hnN : n ≤ 178) (hx : 1 ≤ x) (hxn : x ≤ n) :
    ∃ j : ℕ, orbit n x j = orbit 1 1 (n - 1 + j) :=
  ⟨167, finCert n (Finset.mem_Icc.mpr ⟨hn, hnN⟩) x (Finset.mem_Icc.mpr ⟨hx, hxn⟩)⟩

/-- Tail, low half of the state space: starts with `2x <= n`. -/
def H1 : Prop := ∀ n x : ℕ, 179 ≤ n → 1 ≤ x → 2 * x ≤ n →
  ∃ j : ℕ, orbit n x j = orbit 1 1 (n - 1 + j)

/-- Tail, high half of the state space: starts with `n < 2x`. -/
def H2 : Prop := ∀ n x : ℕ, 179 ≤ n → 1 ≤ x → x ≤ n → n < 2 * x →
  ∃ j : ℕ, orbit n x j = orbit 1 1 (n - 1 + j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a140357.main := by
  intro h1 h2 n x hn hx hxn
  by_cases hN : n ≤ 178
  · exact finite n x hn hN hx hxn
  · have h179 : 179 ≤ n := by omega
    by_cases hlow : 2 * x ≤ n
    · exact h1 n x h179 hx hlow
    · exact h2 n x h179 hx hxn (by omega)

end OMA.R_oeis_a140357_R1
