import OMAReductions.R_oeis_a283450_R1

/-!
For fixed n, write F(x) = n (xⁿ - 1) + 1. A prime-power sieve may count proper
powers on either side. Up to X, at most (√X + 1)(log₂ X + 1) different integers
can be powers of exponent at least two. On the output side H3 is the special
case of Schinzel–Tijdeman (1976, DOI 10.4064/aa-31-2-199-204), applied to the polynomial
n Tⁿ - n + 1, whose n complex roots are simple. H2 is the remaining abundance
estimate; it asks for more than the single witness in the original conjecture.
-/

namespace OMA.R_oeis_a283450_R1_H2_R1

private theorem extractPrime {X M : ℕ} (S : Finset ℕ)
    (hs : ∀ x ∈ S, x ≤ X ∧ IsPrimePow x)
    (hc : M + 1 + (Nat.sqrt X + 1) * (Nat.log 2 X + 1) < S.card) :
    ∃ p ∈ S, M < p ∧ p.Prime := by
  classical
  let pairs := Finset.range (Nat.sqrt X + 1) ×ˢ Finset.range (Nat.log 2 X + 1)
  let powers := pairs.image (fun z : ℕ × ℕ => z.1 ^ z.2)
  by_contra h
  have sub : S ⊆ Finset.range (M + 1) ∪ powers := by
    intro x hx
    by_cases hsmall : x ≤ M
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    apply Finset.mem_union_right
    obtain ⟨hxX, hpow⟩ := hs x hx
    obtain ⟨e, hel, he, q, _, hxe, hq⟩ := (isPrimePow_nat_iff_bounded_log x).mp hpow
    have he2 : 2 ≤ e := by
      by_contra! hle
      have he1 : e = 1 := by omega
      exact h ⟨x, hx, by omega, by simpa [hxe, he1] using hq⟩
    have hsq : q ^ 2 ≤ X := (Nat.pow_le_pow_right hq.pos he2).trans (hxe ▸ hxX)
    have hroot := Nat.le_sqrt'.mpr hsq
    have hlog := hel.trans (Nat.log_mono_right (b := 2) hxX)
    exact Finset.mem_image.mpr ⟨(q, e), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hxe.symm⟩
  have hcard := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have himage : powers.card ≤ pairs.card := Finset.card_image_le
  have hpairs : pairs.card = (Nat.sqrt X + 1) * (Nat.log 2 X + 1) := by
    simp [pairs]
  rw [Finset.card_range] at hcard
  omega

/-- The finite range with explicit primality certificates. -/
def H1 : Prop := ∀ n : ℕ, 100 < n → n ≤ 125 →
  ∃ p : ℕ, p.Prime ∧ (n * (p ^ n - 1) + 1).Prime

/-- Simultaneous prime powers outnumber the possible proper-power inputs
by an arbitrarily large margin. -/
def H2 : Prop := ∀ n : ℕ, 125 < n → ∀ C : ℕ, ∃ X : ℕ, ∃ S : Finset ℕ,
  (∀ x ∈ S, x ≤ X ∧ IsPrimePow x ∧ IsPrimePow (n * (x ^ n - 1) + 1)) ∧
  C + (Nat.sqrt X + 1) * (Nat.log 2 X + 1) < S.card

/-- For a fixed exponent, sufficiently large inputs give no proper-power outputs. -/
def H3 : Prop := ∀ n : ℕ, 125 < n → ∃ M : ℕ, ∀ x y e : ℕ, 2 ≤ y → 2 ≤ e →
  n * (x ^ n - 1) + 1 = y ^ e → x ≤ M

theorem main : H1 → H2 → H3 → OMA.R_oeis_a283450_R1.H2 := by
  intro finite abundance perfectPowers n hn
  by_cases low : n ≤ 125
  · exact finite n hn low
  have high : 125 < n := by omega
  obtain ⟨M, bound⟩ := perfectPowers n high
  obtain ⟨X, S, hs, hc⟩ := abundance n high (M + 1)
  obtain ⟨p, hpS, hpM, hp⟩ := extractPrime S (fun x hx => ⟨(hs x hx).1, (hs x hx).2.1⟩) hc
  obtain ⟨q, e, hq, he, hval⟩ := (isPrimePow_nat_iff _).mp (hs p hpS).2.2
  have he1 : e = 1 := by
    by_contra h
    have := bound p q e hq.two_le (by omega) hval.symm
    omega
  exact ⟨p, hp, by simpa [← hval, he1] using hq⟩

end OMA.R_oeis_a283450_R1_H2_R1
