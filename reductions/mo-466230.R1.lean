import OMAStatements.S_mo_466230

/-!
# Reduction mo-466230.R1: odd targets from even ones, split modulo 3

Write `P` for the lesser twin primes (`p` and `p + 2` both prime): `3, 5, 11, 17, 29, …`.
The smallest one, `3`, is odd, so an odd `n > 7` equals `3 + (n - 3)` with `n - 3` even and at least `6`.
`main` therefore needs only the even case, with one part fewer: every even `m ≥ 6` is a sum of at most
four members of `P`. The tail of `P` (every element after `3`) is `≡ 2 (mod 3)`, so the
residue of `m` modulo 3 controls how many copies of `3` a representation can use.
The steps split along it:

* `H1`: even `m ≥ 6` with `m ≡ 0 (mod 3)`;
* `H2`: even `m ≥ 6` with `m ≡ 1 (mod 3)`;
* `H3`: even `m ≥ 6` with `m ≡ 2 (mod 3)`.
-/

namespace OMA.R_mo_466230_R1

/-- Even `m ≥ 6`, `m ≡ 0 (mod 3)`: a sum of at most four lesser twin primes. -/
def H1 : Prop := ∀ m : ℕ, 6 ≤ m → Even m → m % 3 = 0 →
  ∃ parts : List ℕ, parts.length ≤ 4 ∧ parts.sum = m ∧ ∀ p ∈ parts, p.Prime ∧ (p + 2).Prime

/-- Even `m ≥ 6`, `m ≡ 1 (mod 3)`: a sum of at most four lesser twin primes. -/
def H2 : Prop := ∀ m : ℕ, 6 ≤ m → Even m → m % 3 = 1 →
  ∃ parts : List ℕ, parts.length ≤ 4 ∧ parts.sum = m ∧ ∀ p ∈ parts, p.Prime ∧ (p + 2).Prime

/-- Even `m ≥ 6`, `m ≡ 2 (mod 3)`: a sum of at most four lesser twin primes. -/
def H3 : Prop := ∀ m : ℕ, 6 ≤ m → Even m → m % 3 = 2 →
  ∃ parts : List ℕ, parts.length ≤ 4 ∧ parts.sum = m ∧ ∀ p ∈ parts, p.Prime ∧ (p + 2).Prime

theorem even_case (h1 : H1) (h2 : H2) (h3 : H3) (m : ℕ) (hm : 6 ≤ m) (he : Even m) :
    ∃ parts : List ℕ, parts.length ≤ 4 ∧ parts.sum = m ∧ ∀ p ∈ parts, p.Prime ∧ (p + 2).Prime := by
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
  · exact h1 m hm he h
  · exact h2 m hm he h
  · exact h3 m hm he h

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_466230.main := by
  intro h1 h2 h3 n hn
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨parts, hl, hs, hp⟩ := even_case h1 h2 h3 n (by omega) he
    exact ⟨parts, by omega, hs, hp⟩
  · obtain ⟨k, hk⟩ := ho
    have he' : Even (n - 3) := ⟨k - 1, by omega⟩
    obtain ⟨parts, hl, hs, hp⟩ := even_case h1 h2 h3 (n - 3) (by omega) he'
    refine ⟨3 :: parts, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · simp only [List.sum_cons, hs]
      omega
    · intro p hp'
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact ⟨by norm_num, by norm_num⟩
      · exact hp p hp'

end OMA.R_mo_466230_R1
