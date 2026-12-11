import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `TernaryGoldbachConjecture...H2.R1.H2.R1.H2.R1.H2.R1.H1` (`0 sorryAx`)

Proves Gauss–Ramanujan reduced-residue invariance on `AddCircle (1 : ℝ)` via Euler's totient theorem
`Nat.ModEq.pow_totient` and explicit two-sided modular inversion `s ↦ (s * r₀ ^ (φ(q) - 1)) % q`.
-/

namespace AuxMajorArcRamanujanInvariance

open Finset
open scoped BigOperators

lemma fourier_mul_eq_mod_one {q : ℕ} (hq : 1 ≤ q) (r r0 : ℕ) :
    fourier (T := (1 : ℝ)) (r : ℤ) (((r0 : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) =
      fourier (T := (1 : ℝ)) (((r * r0) % q : ℕ) : ℤ) (((1 : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) := by
  set quo : ℕ := (r * r0) / q
  set rem : ℕ := (r * r0) % q
  have hdiv : q * quo + rem = r * r0 := Nat.div_add_mod (r * r0) q
  have hzsmul : (r : ℤ) • (((r0 : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) =
      (rem : ℤ) • (((1 : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq,
      AddSubgroup.mem_zmultiples_iff]
    refine ⟨-(quo : ℤ), ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    have hdiv_R : (q : ℝ) * (quo : ℝ) + (rem : ℝ) = (r : ℝ) * (r0 : ℝ) := by exact_mod_cast hdiv
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    push_cast
    field_simp [hq_ne]
    rw [← hdiv_R]
    ring
  simp only [fourier_apply, hzsmul]

lemma coprime_mul_mod {q r a : ℕ} (hr : Nat.Coprime r q) (ha : Nat.Coprime a q) :
    Nat.Coprime ((r * a) % q) q := by
  have hm : Nat.Coprime (r * a) q := hr.mul_left ha
  rw [Nat.Coprime, ← Nat.gcd_rec q (r * a), Nat.gcd_comm]
  exact hm

lemma ramanujan_sum_shift_eq {q r0 : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime r0 q) :
    (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      fourier (T := (1 : ℝ)) (r : ℤ) (((r0 : ℝ) / q : ℝ) : AddCircle (1 : ℝ))) =
    ∑ s ∈ (Finset.range q).filter (fun s => Nat.Coprime s q),
      fourier (T := (1 : ℝ)) (s : ℤ) (((1 : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) := by
  have hphi_pos : 1 ≤ q.totient := Nat.totient_pos.mpr (by omega)
  set inv0 : ℕ := r0 ^ (q.totient - 1)
  have hcop_inv : Nat.Coprime inv0 q := hcop.pow_left _
  have hmul_one : r0 * inv0 ≡ 1 [MOD q] := by
    have hpow : r0 * inv0 = r0 ^ q.totient := by
      dsimp [inv0]
      rw [← pow_succ', Nat.sub_add_cancel hphi_pos]
    rw [hpow]
    exact Nat.ModEq.pow_totient hcop
  refine Finset.sum_nbij' (fun r => (r * r0) % q) (fun s => (s * inv0) % q) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    exact ⟨Nat.mod_lt _ (by omega), coprime_mul_mod hr.2 hcop⟩
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
    exact ⟨Nat.mod_lt _ (by omega), coprime_mul_mod hs.2 hcop_inv⟩
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    have h1 : ((r * r0) % q * inv0) ≡ r * (r0 * inv0) [MOD q] := by
      calc (r * r0) % q * inv0
          ≡ (r * r0) * inv0 [MOD q] := (Nat.mod_modEq (r * r0) q).mul_right inv0
        _ = r * (r0 * inv0) := by ring
    have h2 : r * (r0 * inv0) ≡ r * 1 [MOD q] := hmul_one.mul_left r
    have h3 : ((r * r0) % q * inv0) % q = (r * 1) % q := h1.trans h2
    rwa [mul_one, Nat.mod_eq_of_lt hr.1] at h3
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    have h1 : ((s * inv0) % q * r0) ≡ s * (r0 * inv0) [MOD q] := by
      calc (s * inv0) % q * r0
          ≡ (s * inv0) * r0 [MOD q] := (Nat.mod_modEq (s * inv0) q).mul_right r0
        _ = s * (r0 * inv0) := by ring
    have h2 : s * (r0 * inv0) ≡ s * 1 [MOD q] := hmul_one.mul_left s
    have h3 : ((s * inv0) % q * r0) % q = (s * 1) % q := h1.trans h2
    rwa [mul_one, Nat.mod_eq_of_lt hs.1] at h3
  · intro r _
    exact fourier_mul_eq_mod_one hq r r0

end AuxMajorArcRamanujanInvariance

open Finset AuxMajorArcRamanujanInvariance in
open scoped BigOperators in
theorem OMA.solution : OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q r0 f M hq hcop
  rw [← ramanujan_sum_shift_eq hq hcop, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring
