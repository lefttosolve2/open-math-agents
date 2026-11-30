import OMAStatements.S_oeis_a030063

-- Reduction oeis-a030063.R1 of A030063: Fermat's Diophantine m-tuple: 1 + the product of any two distinct terms is a square.
-- Credit: @sudo-sosa
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of the Diophantine quintuple conjecture (OEIS A030063)

Following Yasutsugu Fujita (J. Number Theory 129 (2009), 1678–1697, Theorem 1) and
Bo He, Alain Togbé, and Volker Ziegler (Trans. AMS 371 (2019), 6665–6709, Section 10):

1. Any Diophantine quintuple `s : Finset ℕ` sorts uniquely to `0 < a < b < c < d < e`.
   We also prove the local mod-4 / mod-8 obstructions (every quintuple has at least
   three entries divisible by 4, and any entry `≡ 2 (mod 4)` forces the other four to
   be divisible by 4) and the Euler / Arkin–Hoggatt–Strauss square identities.
2. `H1` (Fujita's regularity theorem): the smallest four entries `{a, b, c, d}` form a
   regular Diophantine quadruple, i.e. `d = a + b + c + 2abc + 2rst`.
3. `H2` (He–Togbé–Ziegler Theorem 7): no regular quadruple on an Euler triple
   (`c = a + b + 2r`) extends to a Diophantine quintuple.
4. `H3` (He–Togbé–Ziegler Theorems 8–9): no regular quadruple on a non-Euler triple
   (`c ≠ a + b + 2r`) extends to a Diophantine quintuple.
-/

namespace OMA.R_oeis_a030063_R1

open OMA.S_oeis_a030063

/-- Fujita's regularity theorem: in any ordered Diophantine quintuple
`0 < a < b < c < d < e`, the smallest four elements form a regular quadruple
`d = a + b + c + 2 * a * b * c + 2 * r * s * t`. -/
def H1 : Prop :=
  ∀ a b c d e : ℕ, 0 < a → a < b → b < c → c < d → d < e →
    IsDiophantineFiveTuple {a, b, c, d, e} →
    ∃ r s t : ℕ, a * b + 1 = r * r ∧ a * c + 1 = s * s ∧ b * c + 1 = t * t ∧
      d = a + b + c + 2 * a * b * c + 2 * r * s * t

/-- He–Togbé–Ziegler (Euler-triple case): no regular Diophantine quadruple whose
smallest three entries form an Euler triple `c = a + b + 2 * r` extends to a
Diophantine quintuple `0 < a < b < c < d < e`. -/
def H2 : Prop :=
  ¬ ∃ a b c d e r s t : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧
    IsDiophantineFiveTuple {a, b, c, d, e} ∧
    a * b + 1 = r * r ∧ a * c + 1 = s * s ∧ b * c + 1 = t * t ∧
    d = a + b + c + 2 * a * b * c + 2 * r * s * t ∧
    c = a + b + 2 * r

/-- He–Togbé–Ziegler (non-Euler-triple case): no regular Diophantine quadruple whose
smallest three entries satisfy `c ≠ a + b + 2 * r` extends to a Diophantine
quintuple `0 < a < b < c < d < e`. -/
def H3 : Prop :=
  ¬ ∃ a b c d e r s t : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧
    IsDiophantineFiveTuple {a, b, c, d, e} ∧
    a * b + 1 = r * r ∧ a * c + 1 = s * s ∧ b * c + 1 = t * t ∧
    d = a + b + c + 2 * a * b * c + 2 * r * s * t ∧
    c ≠ a + b + 2 * r

/-- A square in `ℕ` is congruent to `0`, `1`, or `4` modulo `8`. -/
lemma sq_mod_eight (r : ℕ) : r * r % 8 = 0 ∨ r * r % 8 = 1 ∨ r * r % 8 = 4 := by
  have h : r * r % 8 = (r % 8) * (r % 8) % 8 := by
    rw [Nat.mul_mod]
  have hlt : r % 8 < 8 := Nat.mod_lt r (by decide)
  rw [h]
  interval_cases r % 8 <;> decide

/-- Local mod-4 / mod-8 obstruction: if `x * y + 1` is a square and `x ≡ y (mod 4)`,
then `4 ∣ x`. -/
lemma mod_four_eq_zero_of_same_mod_four {x y : ℕ} (hsq : IsSquare (x * y + 1))
    (hmod : x % 4 = y % 4) : x % 4 = 0 := by
  obtain ⟨r, hr⟩ := hsq
  have hr8 := sq_mod_eight r
  have hxy : (x * y + 1) % 8 = r * r % 8 := congrArg (· % 8) hr
  have hx8 : x % 8 < 8 := Nat.mod_lt x (by decide)
  have hy8 : y % 8 < 8 := Nat.mod_lt y (by decide)
  have hmul : (x * y + 1) % 8 = ((x % 8) * (y % 8) + 1) % 8 := by
    rw [Nat.add_mod, Nat.mul_mod, ← Nat.add_mod]
  have hx4 : x % 4 = (x % 8) % 4 := by omega
  have hy4 : y % 4 = (y % 8) % 4 := by omega
  rw [hmul] at hxy
  rw [hx4, hy4] at hmod
  rw [hx4]
  interval_cases hx : x % 8 <;> interval_cases hy : y % 8 <;> omega

/-- Local mod-4 / mod-8 obstruction: if `x * y + 1` is a square and `x ≡ 2 (mod 4)`,
then `4 ∣ y`. -/
lemma mod_four_eq_zero_of_partner_mod_four_two {x y : ℕ} (hsq : IsSquare (x * y + 1))
    (hx : x % 4 = 2) : y % 4 = 0 := by
  obtain ⟨r, hr⟩ := hsq
  have hr8 := sq_mod_eight r
  have hxy : (x * y + 1) % 8 = r * r % 8 := congrArg (· % 8) hr
  have hx8 : x % 8 < 8 := Nat.mod_lt x (by decide)
  have hy8 : y % 8 < 8 := Nat.mod_lt y (by decide)
  have hmul : (x * y + 1) % 8 = ((x % 8) * (y % 8) + 1) % 8 := by
    rw [Nat.add_mod, Nat.mul_mod, ← Nat.add_mod]
  have hx4 : x % 4 = (x % 8) % 4 := by omega
  have hy4 : y % 4 = (y % 8) % 4 := by omega
  rw [hmul] at hxy
  rw [hx4] at hx
  rw [hy4]
  interval_cases hxv : x % 8 <;> interval_cases hyv : y % 8 <;> omega

/-- Every Diophantine quintuple contains at least three multiples of `4`. -/
lemma three_le_card_mod_four_zero {s : Finset ℕ} (hs : IsDiophantineFiveTuple s) :
    3 ≤ (s.filter fun x => x % 4 = 0).card := by
  obtain ⟨hcard, _, hpair⟩ := hs
  by_cases h2 : ∃ x ∈ s, x % 4 = 2
  · obtain ⟨x, hxs, hx2⟩ := h2
    have hsub : s.erase x ⊆ s.filter (fun y => y % 4 = 0) := by
      intro y hy
      rw [Finset.mem_erase] at hy
      rw [Finset.mem_filter]
      exact ⟨hy.2, mod_four_eq_zero_of_partner_mod_four_two (hpair x hxs y hy.2 hy.1.symm) hx2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hxs, hcard] at hle
    omega
  · push Not at h2
    have h1 : (s.filter fun x => x % 4 = 1).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      by_contra hne
      have := mod_four_eq_zero_of_same_mod_four (hpair x hx.1 y hy.1 hne) (by omega)
      omega
    have h3 : (s.filter fun x => x % 4 = 3).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      by_contra hne
      have := mod_four_eq_zero_of_same_mod_four (hpair x hx.1 y hy.1 hne) (by omega)
      omega
    have hcov : s ⊆ (s.filter fun x => x % 4 = 0) ∪
        ((s.filter fun x => x % 4 = 1) ∪ (s.filter fun x => x % 4 = 3)) := by
      intro x hx
      have hne2 : x % 4 ≠ 2 := h2 x hx
      simp only [Finset.mem_union, Finset.mem_filter]
      have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 3 := by omega
      rcases this with h | h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (Or.inl ⟨hx, h⟩)
      · exact Or.inr (Or.inr ⟨hx, h⟩)
    have hle := Finset.card_le_card hcov
    have hu1 := Finset.card_union_le (s.filter fun x => x % 4 = 0)
      ((s.filter fun x => x % 4 = 1) ∪ (s.filter fun x => x % 4 = 3))
    have hu2 := Finset.card_union_le (s.filter fun x => x % 4 = 1)
      (s.filter fun x => x % 4 = 3)
    omega

/-- Algebraic identities verifying that the regular extension
`d = a + b + c + 2abc + 2rst` produces squares with `a`, `b`, and `c`. -/
lemma regular_quad_squares {a b c r s t : ℕ}
    (hab : a * b + 1 = r * r) (hac : a * c + 1 = s * s) (hbc : b * c + 1 = t * t) :
    let d := a + b + c + 2 * a * b * c + 2 * r * s * t
    a * d + 1 = (a * t + r * s) * (a * t + r * s) ∧
    b * d + 1 = (b * s + r * t) * (b * s + r * t) ∧
    c * d + 1 = (c * r + s * t) * (c * r + s * t) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h : (a * t + r * s) * (a * t + r * s) =
        a * a * (t * t) + 2 * a * r * s * t + (r * r) * (s * s) := by ring
    rw [h, ← hbc, ← hab, ← hac]
    ring
  · have h : (b * s + r * t) * (b * s + r * t) =
        b * b * (s * s) + 2 * b * r * s * t + (r * r) * (t * t) := by ring
    rw [h, ← hac, ← hab, ← hbc]
    ring
  · have h : (c * r + s * t) * (c * r + s * t) =
        c * c * (r * r) + 2 * c * r * s * t + (s * s) * (t * t) := by ring
    rw [h, ← hab, ← hac, ← hbc]
    ring

/-- Algebraic identities verifying that an Euler triple `c = a + b + 2r` gives
`a * c + 1 = (a + r)^2` and `b * c + 1 = (b + r)^2`. -/
lemma euler_triple_squares {a b r : ℕ} (hab : a * b + 1 = r * r) :
    let c := a + b + 2 * r
    a * c + 1 = (a + r) * (a + r) ∧ b * c + 1 = (b + r) * (b + r) := by
  dsimp only
  constructor <;> nlinarith

/-- Any Diophantine quintuple `s : Finset ℕ` can be written in strictly increasing
order `0 < a < b < c < d < e`. -/
lemma extract_ordered {s : Finset ℕ} (hs : IsDiophantineFiveTuple s) :
    ∃ a b c d e : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧
      s = {a, b, c, d, e} := by
  obtain ⟨hcard, hpos, _⟩ := hs
  have hlen : (s.sort (· ≤ ·)).length = 5 := by
    rw [Finset.length_sort, hcard]
  have hle : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Nodup := Finset.sort_nodup s (· ≤ ·)
  rcases hl : s.sort (· ≤ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩
  · simp [hl] at hlen
  · simp [hl] at hlen
  · simp [hl] at hlen
  · simp [hl] at hlen
  · simp [hl] at hlen
  · rw [hl] at hle hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hle
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hset : s = {a, b, c, d, e} := by
      ext x
      rw [← Finset.mem_sort (r := (· ≤ ·)), hl]
      simp
    have ha : 0 < a := hpos a (by rw [hset]; simp)
    exact ⟨a, b, c, d, e, ha, by omega, by omega, by omega, by omega, hset⟩
  · simp [hl] at hlen

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a030063.main := by
  intro h1 h2 h3
  rintro ⟨s, hs⟩
  obtain ⟨a, b, c, d, e, ha, hab, hbc, hcd, hde, rfl⟩ := extract_ordered hs
  obtain ⟨r, s', t, hr, hs', ht, hd⟩ := h1 a b c d e ha hab hbc hcd hde hs
  by_cases heuler : c = a + b + 2 * r
  · exact h2 ⟨a, b, c, d, e, r, s', t, ha, hab, hbc, hcd, hde, hs, hr, hs', ht, hd, heuler⟩
  · exact h3 ⟨a, b, c, d, e, r, s', t, ha, hab, hbc, hcd, hde, hs, hr, hs', ht, hd, heuler⟩

end OMA.R_oeis_a030063_R1
