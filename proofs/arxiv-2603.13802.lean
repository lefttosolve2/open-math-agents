import OMAStatements.S_arxiv_2603_13802
import Mathlib

/-!
Let `g` be an irreducible factor of `4 + 27 D²` of degree `d`, and `K = F[t]/(g)`, a field with
`q^d` elements. With `β = D(t mod g)` we have `4 + 27 β² = 0`, so `s = 9β/2` satisfies `s² = -3`
and `ω = (-1 + s)/2` satisfies `ω² + ω + 1 = 0`, `ω ≠ 1` (the characteristic is at least 5).
Hence `ω` has multiplicative order `3`, so `3 ∣ q^d - 1`; as `q ≡ 2 (mod 3)`, `d` is even.
-/

open OMA.S_arxiv_2603_13802 Polynomial

namespace OMA.P_arxiv_2603_13802

theorem parity (q d : ℕ) (hq : q % 3 = 2) (h : 3 ∣ q ^ d - 1) : Even d := by
  rcases Nat.even_or_odd d with he | ⟨k, rfl⟩
  · exact he
  · exfalso
    have hmod : q ^ (2 * k + 1) % 3 = 2 := by
      rw [Nat.pow_mod, hq, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have hpos : 1 ≤ q ^ (2 * k + 1) := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0] at hq; norm_num at hq
      · exact Nat.one_le_pow _ _ h0
    omega

theorem final : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F % 3 = 2 →
    ∀ (D : Polynomial F), 1 ≤ D.natDegree →
    ∀ g : Polynomial F, Irreducible g → g ∣ 4 + 27 * D ^ 2 → Even g.natDegree := by
  intro p _ hp5 F _ _ _ hq D _ g hg hdvd
  haveI : Fact (Irreducible g) := ⟨hg⟩
  have hg0 : g ≠ 0 := hg.ne_zero
  let pb := AdjoinRoot.powerBasis hg0
  haveI : Module.Finite F (AdjoinRoot g) := pb.finite
  haveI : Finite (AdjoinRoot g) := Module.finite_of_finite F
  letI : Fintype (AdjoinRoot g) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot g) = Fintype.card F ^ g.natDegree := by
    rw [Module.card_eq_pow_finrank (K := F), pb.finrank]
    rfl
  haveI : CharP (AdjoinRoot g) p :=
    charP_of_injective_algebraMap (algebraMap F (AdjoinRoot g)).injective p
  set α := AdjoinRoot.root g
  set β := aeval α D
  have hβ : 4 + 27 * β ^ 2 = 0 := by
    obtain ⟨h, hh⟩ := hdvd
    have e := congrArg (aeval α) hh
    have hgα : aeval α g = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [map_add, map_mul, map_pow, hgα, zero_mul, map_ofNat] at e
    simpa [β] using e
  have h2 : (2 : AdjoinRoot g) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : AdjoinRoot g) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (AdjoinRoot g) p] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h3 : (3 : AdjoinRoot g) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : AdjoinRoot g) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (AdjoinRoot g) p] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  set s := 9 * β / 2
  have hs : s ^ 2 = -3 := by
    have h27 : (27 : AdjoinRoot g) ≠ 0 := by
      have : (27 : AdjoinRoot g) = 3 ^ 3 := by norm_num
      rw [this]; exact pow_ne_zero _ h3
    have hb2 : β ^ 2 = -4 / 27 := by
      field_simp
      linear_combination hβ
    simp only [s]
    rw [div_pow, mul_pow, hb2]
    field_simp
    ring
  set ω := (-1 + s) / 2
  have hω2 : ω ^ 2 + ω + 1 = 0 := by
    simp only [ω]
    field_simp
    linear_combination hs
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω2
  have hω1 : ω ≠ 1 := by
    intro h
    rw [h] at hω2
    apply h3
    linear_combination hω2
  have hω0 : ω ≠ 0 := by
    intro h; rw [h] at hω3; norm_num at hω3
  set u : (AdjoinRoot g)ˣ := Units.mk0 ω hω0
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hu : orderOf u = 3 := by
    apply orderOf_eq_prime
    · ext; simp [u, hω3]
    · intro h; apply hω1; simpa [u] using congrArg Units.val h
  have hdvd3 : 3 ∣ Fintype.card (AdjoinRoot g) - 1 := by
    rw [← hu, ← Nat.card_eq_fintype_card, ← Nat.card_units]
    exact orderOf_dvd_natCard u
  rw [hcard] at hdvd3
  exact parity _ _ hq hdvd3

end OMA.P_arxiv_2603_13802

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_13802.main :=
  OMA.P_arxiv_2603_13802.final
