import OMAReductions.R_oeis_a205531_R1
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# Every prime has an Underwood witness (OEIS A205531, step `R1.H1`)

For each prime `p` we exhibit `y : ℕ` with `kronecker (y² - 4) p = -1`,
`X² - yX + 1 ∣ (X + 2)^(p+1) - (5 + 2y)` and `X² + yX + 1 ∣ (X + 2)^(p+1) - (5 - 2y)`
in `(ZMod p)[X]`.

* `p = 2`: take `y = 1`. The `2`-adic valuation of `2` is `1`, so the file's symbol is
  `kroneckerTwo (-3) = -1` (as `-3 ≡ 5 mod 8`). Over `ZMod 2` both quadratics are `X² + X + 1`,
  and `(X + 2)³ - 7 = (X + 2)³ - 3 = X³ + 1 = (X² + X + 1)(X + 1)`; the cofactor `X + 1` is
  checked with `linear_combination` using `2 = 0` in `(ZMod 2)[X]`.
* odd `p`, the symbol: the `2`-adic valuation of `p` is `0`, so the file's symbol is the Jacobi
  symbol `J(a | p)`, which is the Legendre symbol, and that is `-1` exactly when `a` is a
  nonsquare mod `p` (`legendreSym.eq_neg_one_iff`).
* odd `p`, the choice of `y`: pick a nonsquare `n` (`FiniteField.exists_nonsquare`); then `n ≠ 1`
  and `y = 2(n + 1)/(n - 1)` satisfies `y² - 4 = n · (4/(n - 1))²`, again a nonsquare. The witness
  is `y.val`, whose cast back to `ZMod p` is `y`.
* odd `p`, the divisibility (lemma `dvd_of_nonsquare`): let `c` with `c² - 4` a nonsquare and work
  in `R = AdjoinRoot (X² - cX + 1)`, a ring of characteristic `p` (`ZMod p` embeds since the
  degree is `2`), with root `α`. For `δ = 2α - c` we get `δ² = c² - 4`, so by Euler's criterion
  `δ^p = (c² - 4)^((p-1)/2) δ = -δ`. Frobenius fixes `ZMod p`, so `δ^p = 2α^p - c`, giving
  `α^p = c - α` (`2` is a unit). Hence `(α + 2)^(p+1) = (α^p + 2)(α + 2) = (c - α + 2)(α + 2)
  = 5 + 2c` because `α² = cα - 1`, which is the divisibility by `AdjoinRoot.mk_eq_zero`. The second
  divisibility is the case `c = -y`, since `(-y)² - 4 = y² - 4`.
-/

open Polynomial OMA.S_oeis_a205531

namespace A205531H1Proof

/-- At an odd prime `p` the file's Kronecker symbol is the Legendre symbol. -/
theorem kronecker_eq_legendreSym {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) :
    kronecker a p = legendreSym p a := by
  have hk : p.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h).symm
  rw [jacobiSym.legendreSym.to_jacobiSym]
  simp [kronecker, hp.out.ne_zero, hk]

/-- Frobenius computation in a ring of characteristic `p` containing a root `α` of
`X² - cX + 1`, where `c² - 4` is a nonsquare mod `p`. -/
theorem frobenius_identity {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [CommRing K]
    [CharP K p] (ι : ZMod p →+* K) (c : ZMod p) (hc : ¬IsSquare (c ^ 2 - 4)) (α : K)
    (hα : α ^ 2 - ι c * α + 1 = 0) : (α + 2) ^ (p + 1) = 5 + 2 * ι c := by
  have hpodd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  have hpe : p = 2 * (p / 2) + 1 := by omega
  have hd0 : c ^ 2 - 4 ≠ 0 := by
    intro h
    rw [h] at hc
    exact hc ⟨0, by ring⟩
  have hd : (c ^ 2 - 4) ^ (p / 2) = -1 :=
    (ZMod.pow_div_two_eq_neg_one_or_one p hd0).resolve_left
      (fun h => hc ((ZMod.euler_criterion p hd0).mpr h))
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h')
  have hfrob : ∀ a : ZMod p, ι a ^ p = ι a := fun a => by rw [← map_pow, ZMod.pow_card]
  have h2K : (2 : K) = ι 2 := (map_ofNat ι 2).symm
  have h4K : ι 4 = 4 := map_ofNat ι 4
  have h2p : (2 : K) ^ p = 2 := by rw [h2K]; exact hfrob 2
  have hsq : (2 * α - ι c) ^ 2 = ι (c ^ 2 - 4) := by
    rw [map_sub, map_pow, h4K]
    linear_combination 4 * hα
  have hδ : (2 * α - ι c) ^ p = -(2 * α - ι c) := by
    calc (2 * α - ι c) ^ p = (2 * α - ι c) ^ (2 * (p / 2) + 1) := by rw [← hpe]
      _ = ((2 * α - ι c) ^ 2) ^ (p / 2) * (2 * α - ι c) := by rw [pow_succ, pow_mul]
      _ = -(2 * α - ι c) := by rw [hsq, ← map_pow, hd, map_neg, map_one]; ring
  have hu : ι (2⁻¹) * 2 = 1 := by
    rw [h2K, ← map_mul, inv_mul_cancel₀ h2, map_one]
  have hαp : α ^ p = ι c - α := by
    have h := hδ
    rw [sub_pow_char, mul_pow, h2p, hfrob] at h
    linear_combination ι (2⁻¹) * h - (α ^ p + α - ι c) * hu
  rw [pow_succ, add_pow_char, h2p, hαp]
  linear_combination (-1 : K) * hα

/-- If `c² - 4` is a nonsquare mod an odd prime `p`, then `X² - cX + 1` divides
`(X + 2)^(p+1) - (5 + 2c)` in `(ZMod p)[X]`. -/
theorem dvd_of_nonsquare {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p)
    (hc : ¬IsSquare (c ^ 2 - 4)) (f : (ZMod p)[X]) (hf : f = X ^ 2 - C c * X + 1) :
    f ∣ (X + C 2) ^ (p + 1) - C (5 + 2 * c) := by
  have hdeg : f.degree = 2 := by rw [hf]; compute_degree!
  have hinj : Function.Injective (AdjoinRoot.of f) :=
    AdjoinRoot.of.injective_of_degree_ne_zero (by rw [hdeg]; decide)
  have : CharP (AdjoinRoot f) p := charP_of_injective_ringHom hinj p
  have hα : AdjoinRoot.root f ^ 2 - AdjoinRoot.of f c * AdjoinRoot.root f + 1 = 0 := by
    have h : AdjoinRoot.mk f (X ^ 2 - C c * X + 1) = 0 := by
      rw [← hf]; exact AdjoinRoot.mk_self
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, AdjoinRoot.mk_X,
      AdjoinRoot.mk_C] using h
  have key := frobenius_identity hp2 (AdjoinRoot.of f) c hc (AdjoinRoot.root f) hα
  apply AdjoinRoot.mk_eq_zero.mp
  simp only [map_sub, map_pow, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_ofNat]
  rw [key, sub_self]

end A205531H1Proof

open A205531H1Proof in
theorem OMA.solution : OMA.R_oeis_a205531_R1.H1 := by
  intro p hp
  rcases hp.eq_two_or_odd with rfl | hodd
  · -- p = 2: the witness y = 1
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      have h := congrArg C (show (2 : ZMod 2) = 0 by decide)
      rwa [map_zero, C_ofNat] at h
    refine ⟨1, ?_, ?_, ?_⟩
    · have hk : (2 : ℕ).factorization 2 = 1 := Nat.prime_two.factorization_self
      simp [kronecker, kroneckerTwo, hk]
    · refine ⟨X + 1, ?_⟩
      simp only [Nat.cast_one, map_add, map_mul, map_one, map_ofNat]
      linear_combination (3 * X ^ 2 + 6 * X) * h2
    · refine ⟨X + 1, ?_⟩
      simp only [Nat.cast_one, map_sub, map_mul, map_one, map_ofNat]
      linear_combination (2 * X ^ 2 + 5 * X + 2) * h2
  · -- odd p: build `y` with `y² - 4` a nonsquare from a nonsquare `n`
    have hp2 : p ≠ 2 := by omega
    have := Fact.mk hp
    obtain ⟨n, hn⟩ := FiniteField.exists_nonsquare (F := ZMod p)
      (by rw [ZMod.ringChar_zmod_n]; exact hp2)
    have hn1 : n - 1 ≠ 0 := by
      intro h
      apply hn
      rw [sub_eq_zero.mp h]
      exact ⟨1, (mul_one 1).symm⟩
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
    have h4 : (4 : ZMod p) ≠ 0 := by
      have h22 : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [h22]
      exact mul_ne_zero h2 h2
    obtain ⟨u, hu⟩ : ∃ u : ZMod p, (n - 1) * u = 1 := ⟨(n - 1)⁻¹, mul_inv_cancel₀ hn1⟩
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hu
      exact zero_ne_one hu
    obtain ⟨y, hy⟩ : ∃ y : ZMod p, y = 2 * (n + 1) * u := ⟨_, rfl⟩
    have hy2 : y ^ 2 - 4 = n * (4 * u) ^ 2 := by
      rw [hy]
      linear_combination 4 * ((n - 1) * u + 1) * hu
    have hns : ¬IsSquare (y ^ 2 - 4) := by
      rintro ⟨s, hs⟩
      apply hn
      obtain ⟨w, hw⟩ : ∃ w : ZMod p, (4 * u) * w = 1 :=
        ⟨_, mul_inv_cancel₀ (mul_ne_zero h4 hu0)⟩
      refine ⟨s * w, ?_⟩
      linear_combination (-n * ((4 * u) * w + 1)) * hw + w ^ 2 * (hy2.symm.trans hs)
    refine ⟨y.val, ?_, ?_, ?_⟩
    · rw [kronecker_eq_legendreSym hp2, legendreSym.eq_neg_one_iff]
      have e : ((((y.val : ℕ) : ℤ) ^ 2 - 4 : ℤ) : ZMod p) = y ^ 2 - 4 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [e]
      exact hns
    · rw [ZMod.natCast_zmod_val]
      exact dvd_of_nonsquare hp2 y hns _ rfl
    · rw [ZMod.natCast_zmod_val]
      have h := dvd_of_nonsquare hp2 (-y) (by rwa [neg_sq]) _ rfl
      have e1 : (X ^ 2 - C (-y) * X + 1 : (ZMod p)[X]) = X ^ 2 + C y * X + 1 := by
        rw [C_neg]; ring
      have e2 : (5 + 2 * -y : ZMod p) = 5 - 2 * y := by ring
      rwa [e1, e2] at h
