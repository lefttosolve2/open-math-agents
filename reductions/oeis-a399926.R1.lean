import OMAStatements.S_oeis_a399926

-- Reduction oeis-a399926.R1 of A399926: primitive-root densities in progressions.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The `kronecker c m = 1` conjunct is unconditional and is proved here. `n` is divisible by `c`
(or by `4c`), so the Kronecker symbol `(c/·)` is periodic modulo `n` (H2). Hence every odd prime
`p ≡ m (mod n)` has `(c/p) = 1`, so `g = b^2 c` is a square mod `p`, so `g^((p-1)/2) = 1`, so `g`
is never a primitive root. Only `p = 2` can be counted, and the ratio is at most `1/π(x) → 0`.

H1 is the `kronecker c m = -1` density: Artin's primitive-root conjecture in progressions, which
Hooley and Moree prove under GRH for Kummer fields and which is open unconditionally.
-/

namespace OMA.R_oeis_a399926_R1

open OMA.S_oeis_a399926 Filter Topology

/-- Artin's conjecture in a progression on which `c` is a non-residue (the open half). -/
def H1 : Prop :=
  ∀ (c : ℤ) (b n m : ℕ),
    Squarefree c → c ≠ 1 → 0 < b → 0 < n →
    (if c % 4 = 1 then c else 4 * c) ∣ (n : ℤ) →
    Nat.Coprime m n →
    (b : ℤ) ^ 2 * c ≠ -1 → (¬ ∃ (d : ℤ) (k : ℕ), 1 < k ∧ (b : ℤ) ^ 2 * c = d ^ k) →
    kronecker c m = -1 →
    Tendsto (fun x : ℕ => (primeCount ((b : ℤ) ^ 2 * c) n m x : ℝ) / Nat.primeCounting x)
      atTop (𝓝 ((2 * (weight n m : ℝ) / normalizer n) * artinConstant))

/-- The Kronecker symbol `(c/·)` is periodic modulo `n` at odd primes, when `c` (if
`c ≡ 1 mod 4`) or `4c` (otherwise) divides `n`. -/
def H2 : Prop :=
  ∀ (c : ℤ) (n m p : ℕ), Squarefree c → 0 < n →
    (if c % 4 = 1 then c else 4 * c) ∣ (n : ℤ) → Nat.Coprime m n →
    p.Prime → p ≠ 2 → p ≡ m [MOD n] → jacobiSym c p = kronecker c m

/-- A square times `b^2` is never a primitive root modulo an odd prime. -/
private lemma not_primitive_of_jacobi_one {c : ℤ} {b p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hJ : jacobiSym c p = 1) : ¬ IsPrimitiveRoot ((((b : ℤ) ^ 2 * c : ℤ)) : ZMod p) (p - 1) := by
  have := Fact.mk hp
  intro hprim
  have hL : legendreSym p c = 1 := by rw [jacobiSym.legendreSym.to_jacobiSym]; exact hJ
  have hc0 : ((c : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have := (legendreSym.eq_zero_iff p c).2 h0
    rw [hL] at this
    exact one_ne_zero this
  obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff p hc0).1 hL
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hk : p - 1 ≠ 0 := by omega
  have hg0 := hprim.ne_zero hk
  have hg : ((((b : ℤ) ^ 2 * c : ℤ)) : ZMod p) = ((b : ZMod p) * r) ^ 2 := by
    push_cast
    rw [hr]
    ring
  rw [hg] at hg0 hprim
  have hbr : (b : ZMod p) * r ≠ 0 := by
    intro h
    apply hg0
    rw [h]
    ring
  have heven : Even (p - 1) := hp.even_sub_one hp2
  have htwo : 2 * ((p - 1) / 2) = p - 1 := Nat.two_mul_div_two_of_even heven
  have hpow : (((b : ZMod p) * r) ^ 2) ^ ((p - 1) / 2) = 1 := by
    rw [← pow_mul, htwo]
    exact ZMod.pow_card_sub_one_eq_one hbr
  exact hprim.pow_ne_one_of_pos_of_lt (by omega) (by omega) hpow

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399926.main := by
  intro h1 h2 c b n m hc hc1 hb hn hdiv hmn g hg hpow
  refine ⟨fun hk => h1 c b n m hc hc1 hb hn hdiv hmn hg hpow hk, fun hk => ?_⟩
  -- only `p = 2` can be counted
  have hsub : ∀ x : ℕ, {p : ℕ | p.Prime ∧ p ≤ x ∧ p ≡ m [MOD n] ∧
      IsPrimitiveRoot ((g : ℤ) : ZMod p) (p - 1)} ⊆ {2} := by
    rintro x p ⟨hp, -, hpm, hprim⟩
    by_contra hp2
    have hJ : jacobiSym c p = 1 := (h2 c n m p hc hn hdiv hmn hp hp2 hpm).trans hk
    exact not_primitive_of_jacobi_one hp hp2 hJ hprim
  have hle : ∀ x : ℕ, (primeCount g n m x : ℝ) ≤ 1 := by
    intro x
    have h := Set.ncard_le_ncard (hsub x) (Set.finite_singleton 2)
    rw [Set.ncard_singleton] at h
    exact_mod_cast h
  have hπ : Tendsto (fun x : ℕ => ((Nat.primeCounting x : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  have hinv : Tendsto (fun x : ℕ => ((Nat.primeCounting x : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hπ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
    (fun x => by positivity) (fun x => ?_)
  show (primeCount g n m x : ℝ) / Nat.primeCounting x ≤ ((Nat.primeCounting x : ℕ) : ℝ)⁻¹
  rw [div_eq_mul_inv]
  calc (primeCount g n m x : ℝ) * ((Nat.primeCounting x : ℕ) : ℝ)⁻¹
      ≤ 1 * ((Nat.primeCounting x : ℕ) : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (hle x) (by positivity)
    _ = ((Nat.primeCounting x : ℕ) : ℝ)⁻¹ := one_mul _

end OMA.R_oeis_a399926_R1
