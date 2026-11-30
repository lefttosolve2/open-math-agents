import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1
import Mathlib

/-!
# Finiteness of the geometric p-torsion of an elliptic curve over Q

Proves the hypothesis H1 of the reduction
WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1: for every elliptic
curve E over Q and every prime p, the p-torsion of the geometric Galois representation
(the nonsingular points of E over the algebraic closure of Q) is finite.

The p-torsion points are the roots of the p-division polynomial: the Ward elliptic net
identity in the coordinate ring gives the exact first-zero characterization, so the
p-torsion injects into the roots of a nonzero polynomial (finitely many x-coordinates,
and at most two points per x-coordinate, plus the point at infinity).

The division-polynomial machinery is adapted from the merged proof of
WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1 (pull request 147998 of
lefttosolve2/open-math-agents), which proves the same finiteness (together with
surjectivity of the multiplication-by-p map) as the first part of the finiteness of
Sha(E/Q)[p]. Here it is reused for the geometric statement of this step, closing with
the identification of the carrier of E.galoisRepresentation with the points of the
base change of E to the algebraic closure. -/

namespace OMA_B6_H1

/-
# Surjectivity and finite torsion of multiplication by a prime `p` on `E(ℚ̄)`

Elementary self-contained proof that for any elliptic curve `E` over `ℚ` (in fact, over any
algebraically closed field `Ω` of characteristic `0`) and any prime `p`, the multiplication-by-`p`
map on `E(Ω)` is surjective and its kernel `E[p](Ω)` is finite.

The proof uses Mathlib's division polynomials `ψ n`, `ΨSq n`, `Φ n`, proves Ward's elliptic net
identity in `W.CoordinateRing` by strong induction from `ψ_odd` and `ψ_even`, specializes it at
every affine point `P`, establishes the explicit `nsmul_coords` formulas up to the first zero of
`ψ_n(P)`, proves the exact divisibility criterion `ψ_m(P) = 0 ↔ d ∣ m`, and deduces both
coprimality of `Φ_p` and `ΨSq_p` at every point (giving surjectivity of `[p]`) and the root
characterization `p • P = 0 ↔ ΨSq_p(x(P)) = 0` (giving finiteness of `E[p]`).
-/

open Polynomial WeierstrassCurve
open scoped Polynomial Polynomial.Bivariate

namespace B6R1H1

section WardIdentity

variable {Ω : Type*} [Field Ω]

private noncomputable def divU (W : WeierstrassCurve.Affine Ω) (n : ℤ) : W.CoordinateRing :=
  WeierstrassCurve.Affine.CoordinateRing.mk W (W.ψ n)

private lemma divU_zero (W : WeierstrassCurve.Affine Ω) : divU W 0 = 0 := by
  simp [divU]

private lemma divU_one (W : WeierstrassCurve.Affine Ω) : divU W 1 = 1 := by
  simp [divU]

private lemma divU_neg (W : WeierstrassCurve.Affine Ω) (n : ℤ) : divU W (-n) = -divU W n := by
  simp [divU]

private lemma divU_odd (W : WeierstrassCurve.Affine Ω) (m : ℤ) :
    divU W (2 * m + 1) =
      divU W (m + 2) * divU W m ^ 3 - divU W (m - 1) * divU W (m + 1) ^ 3 := by
  simp only [divU, W.ψ_odd, map_sub, map_mul, map_pow]

private lemma divU_even (W : WeierstrassCurve.Affine Ω) (m : ℤ) :
    divU W (2 * m) * divU W 2 =
      divU W (m - 1) ^ 2 * divU W m * divU W (m + 2) -
        divU W (m - 2) * divU W m * divU W (m + 1) ^ 2 := by
  have h := congr_arg (WeierstrassCurve.Affine.CoordinateRing.mk W) (W.ψ_even m)
  simpa only [divU, W.ψ_two, map_sub, map_mul, map_pow] using h

private lemma divU_two_ne_zero [CharZero Ω] (W : WeierstrassCurve.Affine Ω) : divU W 2 ≠ 0 := by
  intro h
  have hsq : divU W 2 ^ 2 =
      WeierstrassCurve.Affine.CoordinateRing.mk W (C (W.ΨSq 2)) := by
    rw [divU, WeierstrassCurve.Affine.CoordinateRing.mk_ψ,
      WeierstrassCurve.Affine.CoordinateRing.mk_Ψ_sq]
  rw [h, zero_pow (by norm_num)] at hsq
  have h0 : W.ΨSq 2 • (1 : W.CoordinateRing) +
      (0 : Polynomial Ω) • WeierstrassCurve.Affine.CoordinateRing.mk W Y = 0 := by
    rw [WeierstrassCurve.Affine.CoordinateRing.smul, mul_one, zero_smul, add_zero]
    exact hsq.symm
  have hΨ : W.ΨSq 2 = 0 := (WeierstrassCurve.Affine.CoordinateRing.smul_basis_eq_zero h0).1
  exact W.ΨSq_ne_zero (by norm_num : ((2 : ℤ) : Ω) ≠ 0) hΨ

private lemma divU_ward_nat [CharZero Ω] (W : WeierstrassCurve.Affine Ω) :
    ∀ s m n : ℕ, m + n = s → n ≤ m →
      divU W ((m : ℤ) + n) * divU W ((m : ℤ) - n) =
        divU W ((m : ℤ) + 1) * divU W ((m : ℤ) - 1) * divU W n ^ 2 -
          divU W ((n : ℤ) + 1) * divU W ((n : ℤ) - 1) * divU W m ^ 2 := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro m n hsum hnm
    have h0 := divU_zero W
    have h1 := divU_one W
    have hm1 : divU W (-1) = -1 := by rw [divU_neg, h1]
    by_cases hn0 : n = 0
    · subst hn0; simp [h0, h1, hm1]; ring
    by_cases hn1 : n = 1
    · subst hn1; simp [h0, h1]
    by_cases hmn : m = n
    · subst hmn; simp [h0]
    by_cases hdiff1 : m = n + 1
    · subst hdiff1
      have hodd := divU_odd W (n : ℤ)
      have ha1 : ((n + 1 : ℕ) : ℤ) + (n : ℤ) = 2 * (n : ℤ) + 1 := by push_cast; ring
      have ha2 : ((n + 1 : ℕ) : ℤ) - (n : ℤ) = 1 := by push_cast; ring
      have ha3 : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by push_cast; ring
      have ha4 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      have ha5 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [ha1, ha2, ha3, ha4, ha5, h1, hodd]
      ring
    by_cases hdiff2 : m = n + 2
    · subst hdiff2
      have heven := divU_even W ((n : ℤ) + 1)
      have hc1 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
      have hc2 : (n : ℤ) + 1 - 2 = (n : ℤ) - 1 := by ring
      have hc3 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
      have hc4 : (n : ℤ) + 1 + 2 = (n : ℤ) + 3 := by ring
      rw [hc1, hc2, hc3, hc4] at heven
      have ha1 : ((n + 2 : ℕ) : ℤ) + (n : ℤ) = 2 * ((n : ℤ) + 1) := by push_cast; ring
      have ha2 : ((n + 2 : ℕ) : ℤ) - (n : ℤ) = 2 := by push_cast; ring
      have ha3 : ((n + 2 : ℕ) : ℤ) + 1 = (n : ℤ) + 3 := by push_cast; ring
      have ha4 : ((n + 2 : ℕ) : ℤ) - 1 = (n : ℤ) + 1 := by push_cast; ring
      have ha5 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
      rw [ha1, ha2, ha3, ha4, ha5, heven]
      ring
    -- Now n ≥ 2 and m ≥ n + 3
    have hn2 : 2 ≤ n := by omega
    have hmdiff : n + 3 ≤ m := by omega
    -- Case 1: m + n is odd
    by_cases hpar : Odd (m + n)
    · obtain ⟨k, hk⟩ := hpar
      have hdiff_odd : Odd (m - n) := by
        obtain ⟨t, ht⟩ : ∃ t, m - n = 2 * t + 1 := ⟨(m - n) / 2, by omega⟩
        exact ⟨t, ht⟩
      obtain ⟨t, ht⟩ := hdiff_odd
      have ht1 : 1 ≤ t := by omega
      have hkt : t + 2 ≤ k := by omega
      have hE_pq : divU W ((k : ℤ) + 1 + k) * divU W ((k : ℤ) + 1 - k) =
          divU W ((k : ℤ) + 2) * divU W k * divU W k ^ 2 -
            divU W ((k : ℤ) + 1) * divU W ((k : ℤ) - 1) * divU W ((k : ℤ) + 1) ^ 2 := by
        have := divU_odd W (k : ℤ)
        have e1 : (k : ℤ) + 1 + k = 2 * k + 1 := by ring
        have e2 : (k : ℤ) + 1 - k = 1 := by ring
        rw [e1, e2, h1, this]; ring
      have hE_rs : divU W ((t : ℤ) + 1 + t) * divU W ((t : ℤ) + 1 - t) =
          divU W ((t : ℤ) + 2) * divU W t * divU W t ^ 2 -
            divU W ((t : ℤ) + 1) * divU W ((t : ℤ) - 1) * divU W ((t : ℤ) + 1) ^ 2 := by
        have := divU_odd W (t : ℤ)
        have e1 : (t : ℤ) + 1 + t = 2 * t + 1 := by ring
        have e2 : (t : ℤ) + 1 - t = 1 := by ring
        rw [e1, e2, h1, this]; ring
      have hE_pr := ih ((k + 1) + (t + 1)) (by omega) (k + 1) (t + 1) rfl (by omega)
      have hE_qs := ih (k + t) (by omega) k t rfl (by omega)
      have hE_ps := ih ((k + 1) + t) (by omega) (k + 1) t rfl (by omega)
      have hE_qr := ih (k + (t + 1)) (by omega) k (t + 1) rfl (by omega)
      push_cast at hE_pr hE_qs hE_ps hE_qr
      have e_add : (m : ℤ) + (n : ℤ) = (k : ℤ) + 1 + k := by omega
      have e_sub : (m : ℤ) - (n : ℤ) = (t : ℤ) + 1 + t := by omega
      have e_mp1 : (m : ℤ) + 1 = (k : ℤ) + 1 + ((t : ℤ) + 1) := by omega
      have e_mm1 : (m : ℤ) - 1 = (k : ℤ) + (t : ℤ) := by omega
      have e_np1 : (n : ℤ) + 1 = (k : ℤ) + 1 - (t : ℤ) := by omega
      have e_nm1 : (n : ℤ) - 1 = (k : ℤ) - ((t : ℤ) + 1) := by omega
      have e_n1 : (n : ℤ) = (k : ℤ) + 1 - ((t : ℤ) + 1) := by omega
      have e_n2 : (n : ℤ) = (k : ℤ) - (t : ℤ) := by omega
      have e_m1 : (m : ℤ) = (k : ℤ) + 1 + (t : ℤ) := by omega
      have e_m2 : (m : ℤ) = (k : ℤ) + ((t : ℤ) + 1) := by omega
      have e_k1 : (k : ℤ) + 1 - k = 1 := by ring
      have e_t1 : (t : ℤ) + 1 - t = 1 := by ring
      have e_k2 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      have e_k0 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      have e_t2 : (t : ℤ) + 1 + 1 = (t : ℤ) + 2 := by ring
      have e_t0 : (t : ℤ) + 1 - 1 = (t : ℤ) := by ring
      rw [e_k1, h1, mul_one] at hE_pq
      rw [e_t1, h1, mul_one] at hE_rs
      rw [e_k2, e_k0, e_t2, e_t0] at hE_pr
      rw [e_k2, e_k0] at hE_ps
      rw [e_t2, e_t0] at hE_qr
      rw [e_add, e_sub, e_mp1, e_mm1, e_np1, e_nm1]
      have hLHS_pr : divU W ((k : ℤ) + 1 + ((t : ℤ) + 1)) * divU W ((k : ℤ) + (t : ℤ)) *
          divU W (n : ℤ) ^ 2 =
          (divU W ((k : ℤ) + 1 + ((t : ℤ) + 1)) * divU W ((k : ℤ) + 1 - ((t : ℤ) + 1))) *
          (divU W ((k : ℤ) + (t : ℤ)) * divU W ((k : ℤ) - (t : ℤ))) := by
        rw [← e_n1, ← e_n2]; ring
      have hLHS_ps : divU W ((k : ℤ) + 1 - (t : ℤ)) * divU W ((k : ℤ) - ((t : ℤ) + 1)) *
          divU W (m : ℤ) ^ 2 =
          (divU W ((k : ℤ) + 1 + (t : ℤ)) * divU W ((k : ℤ) + 1 - (t : ℤ))) *
          (divU W ((k : ℤ) + ((t : ℤ) + 1)) * divU W ((k : ℤ) - ((t : ℤ) + 1))) := by
        rw [← e_m1, ← e_m2]; ring
      rw [hLHS_pr, hLHS_ps, hE_pq, hE_rs, hE_pr, hE_qs, hE_ps, hE_qr]
      ring
    -- Case 2: m + n is even
    · have hmn_even : Even (m + n) := Nat.not_odd_iff_even.mp hpar
      obtain ⟨k, hk⟩ := hmn_even
      have hu2_sq : divU W 2 ^ 2 ≠ 0 := pow_ne_zero 2 (divU_two_ne_zero W)
      by_cases hn_eq2 : n = 2
      · -- Subcase 2a: n = 2, m = 2 * j with j ≥ 3
        subst hn_eq2
        obtain ⟨j, hj⟩ : ∃ j, m = 2 * j := ⟨k - 1, by omega⟩
        subst hj
        have hj3 : 3 ≤ j := by omega
        apply mul_right_cancel₀ hu2_sq
        have he_jp1 := divU_even W ((j : ℤ) + 1)
        have he_jm1 := divU_even W ((j : ℤ) - 1)
        have he_j := divU_even W (j : ℤ)
        have ho_j := divU_odd W (j : ℤ)
        have ho_jm1 := divU_odd W ((j : ℤ) - 1)
        have hE_jp1 := ih ((j + 1) + 2) (by omega) (j + 1) 2 rfl (by omega)
        have hE_j := ih (j + 2) (by omega) j 2 rfl (by omega)
        have hE_jm1 := ih ((j - 1) + 2) (by omega) (j - 1) 2 rfl (by omega)
        push_cast at hE_jp1 hE_j hE_jm1
        have hjm1_z : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
        rw [hjm1_z] at hE_jm1
        have ea1 : ((2 * j : ℕ) : ℤ) + 2 = 2 * ((j : ℤ) + 1) := by push_cast; ring
        have ea2 : ((2 * j : ℕ) : ℤ) - 2 = 2 * ((j : ℤ) - 1) := by push_cast; ring
        have ea3 : ((2 * j : ℕ) : ℤ) + 1 = 2 * (j : ℤ) + 1 := by push_cast; ring
        have ea4 : ((2 * j : ℕ) : ℤ) - 1 = 2 * ((j : ℤ) - 1) + 1 := by push_cast; ring
        have ea5 : ((2 * j : ℕ) : ℤ) = 2 * (j : ℤ) := by push_cast; ring
        have eb1 : ((2 : ℕ) : ℤ) = 2 := rfl
        have eb2 : (2 : ℤ) + 1 = 3 := rfl
        have eb3 : (2 : ℤ) - 1 = 1 := rfl
        have ec1 : (j : ℤ) + 1 + 2 = (j : ℤ) + 3 := by ring
        have ec2 : (j : ℤ) + 1 - 2 = (j : ℤ) - 1 := by ring
        have ec3 : (j : ℤ) + 1 + 1 = (j : ℤ) + 2 := by ring
        have ec4 : (j : ℤ) + 1 - 1 = (j : ℤ) := by ring
        have ec5 : (j : ℤ) - 1 + 2 = (j : ℤ) + 1 := by ring
        have ec6 : (j : ℤ) - 1 - 2 = (j : ℤ) - 3 := by ring
        have ec7 : (j : ℤ) - 1 + 1 = (j : ℤ) := by ring
        have ec8 : (j : ℤ) - 1 - 1 = (j : ℤ) - 2 := by ring
        rw [ec1, ec2, ec3, ec4, h1] at hE_jp1
        rw [h1] at hE_j
        rw [ec5, ec6, ec7, ec8, h1] at hE_jm1
        rw [ec1, ec2, ec4, ec3] at he_jp1
        rw [ec5, ec6, ec7, ec8] at he_jm1
        rw [ec5, ec7, ec8] at ho_jm1
        rw [eb1, ea1, ea2, ea3, ea4, ea5, eb2, eb3, h1]
        have hLHS_eq : divU W (2 * ((j : ℤ) + 1)) * divU W (2 * ((j : ℤ) - 1)) * divU W 2 ^ 2 =
            (divU W (2 * ((j : ℤ) + 1)) * divU W 2) * (divU W (2 * ((j : ℤ) - 1)) * divU W 2) := by
          ring
        have hRHS_eq : (divU W (2 * (j : ℤ) + 1) * divU W (2 * ((j : ℤ) - 1) + 1) * divU W 2 ^ 2 -
            divU W 3 * 1 * divU W (2 * (j : ℤ)) ^ 2) * divU W 2 ^ 2 =
            divU W (2 * (j : ℤ) + 1) * divU W (2 * ((j : ℤ) - 1) + 1) * divU W 2 ^ 4 -
              divU W 3 * (divU W (2 * (j : ℤ)) * divU W 2) ^ 2 := by
          ring
        rw [hLHS_eq, hRHS_eq, he_jp1, he_jm1, he_j, ho_j, ho_jm1]
        have hstep1 :
            (divU W (j : ℤ) ^ 2 * divU W ((j : ℤ) + 1) * divU W ((j : ℤ) + 3) -
              divU W ((j : ℤ) - 1) * divU W ((j : ℤ) + 1) * divU W ((j : ℤ) + 2) ^ 2) *
            (divU W ((j : ℤ) - 2) ^ 2 * divU W ((j : ℤ) - 1) * divU W ((j : ℤ) + 1) -
              divU W ((j : ℤ) - 3) * divU W ((j : ℤ) - 1) * divU W (j : ℤ) ^ 2) =
            (divU W (j : ℤ) ^ 2 * (divU W ((j : ℤ) + 3) * divU W ((j : ℤ) - 1)) -
              divU W ((j : ℤ) - 1) ^ 2 * divU W ((j : ℤ) + 2) ^ 2) *
            (divU W ((j : ℤ) - 2) ^ 2 * divU W ((j : ℤ) + 1) ^ 2 -
              divU W (j : ℤ) ^ 2 * (divU W ((j : ℤ) + 1) * divU W ((j : ℤ) - 3))) := by ring
        rw [hstep1, hE_jp1, hE_jm1]
        linear_combination
          (divU W (j : ℤ) ^ 3 * divU W 2 ^ 2 *
              (divU W ((j : ℤ) + 2) * divU W ((j : ℤ) - 1) ^ 2 +
                divU W ((j : ℤ) - 2) * divU W ((j : ℤ) + 1) ^ 2) -
            (divU W ((j : ℤ) + 1) * divU W ((j : ℤ) - 1)) ^ 2 *
              (divU W ((j : ℤ) + 2) * divU W ((j : ℤ) - 2) +
                divU W ((j : ℤ) + 1) * divU W ((j : ℤ) - 1) * divU W 2 ^ 2 +
                divU W 3 * divU W (j : ℤ) ^ 2)) * hE_j
      · -- Subcase 2b: n ≥ 3, m + n = 2 * k, m - n = 2 * t, t ≥ 2
        have hn3 : 3 ≤ n := by omega
        obtain ⟨t, ht⟩ : ∃ t, m - n = 2 * t := ⟨k - n, by omega⟩
        have ht2 : 2 ≤ t := by omega
        have hkt : t + 3 ≤ k := by omega
        apply mul_right_cancel₀ hu2_sq
        have he_k := divU_even W (k : ℤ)
        have he_t := divU_even W (t : ℤ)
        have hE_pr := ih ((k + 1) + (t + 1)) (by omega) (k + 1) (t + 1) rfl (by omega)
        have hE_qs := ih ((k - 1) + (t - 1)) (by omega) (k - 1) (t - 1) rfl (by omega)
        have hE_ps := ih ((k + 1) + (t - 1)) (by omega) (k + 1) (t - 1) rfl (by omega)
        have hE_qr := ih ((k - 1) + (t + 1)) (by omega) (k - 1) (t + 1) rfl (by omega)
        have hE_m2 := ih (m + 2) (by omega) m 2 rfl (by omega)
        have hE_n2 := ih (n + 2) (by omega) n 2 rfl (by omega)
        push_cast at hE_pr hE_qs hE_ps hE_qr hE_m2 hE_n2
        have hkm1_z : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        have htm1_z : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
        rw [hkm1_z, htm1_z] at hE_qs
        rw [htm1_z] at hE_ps
        rw [hkm1_z] at hE_qr
        have e_add : (m : ℤ) + (n : ℤ) = 2 * (k : ℤ) := by omega
        have e_sub : (m : ℤ) - (n : ℤ) = 2 * (t : ℤ) := by omega
        have e_pr_a : (k : ℤ) + 1 + ((t : ℤ) + 1) = (m : ℤ) + 2 := by omega
        have e_pr_s : (k : ℤ) + 1 - ((t : ℤ) + 1) = (n : ℤ) := by omega
        have e_qs_a : (k : ℤ) - 1 + ((t : ℤ) - 1) = (m : ℤ) - 2 := by omega
        have e_qs_s : (k : ℤ) - 1 - ((t : ℤ) - 1) = (n : ℤ) := by omega
        have e_ps_a : (k : ℤ) + 1 + ((t : ℤ) - 1) = (m : ℤ) := by omega
        have e_ps_s : (k : ℤ) + 1 - ((t : ℤ) - 1) = (n : ℤ) + 2 := by omega
        have e_qr_a : (k : ℤ) - 1 + ((t : ℤ) + 1) = (m : ℤ) := by omega
        have e_qr_s : (k : ℤ) - 1 - ((t : ℤ) + 1) = (n : ℤ) - 2 := by omega
        have e_k2 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
        have e_k0 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
        have e_k0' : (k : ℤ) - 1 + 1 = (k : ℤ) := by ring
        have e_km2 : (k : ℤ) - 1 - 1 = (k : ℤ) - 2 := by ring
        have e_t2 : (t : ℤ) + 1 + 1 = (t : ℤ) + 2 := by ring
        have e_t0 : (t : ℤ) + 1 - 1 = (t : ℤ) := by ring
        have e_t0' : (t : ℤ) - 1 + 1 = (t : ℤ) := by ring
        have e_tm2 : (t : ℤ) - 1 - 1 = (t : ℤ) - 2 := by ring
        rw [e_pr_a, e_pr_s, e_k2, e_k0, e_t2, e_t0] at hE_pr
        rw [e_qs_a, e_qs_s, e_k0', e_km2, e_t0', e_tm2] at hE_qs
        rw [e_ps_a, e_ps_s, e_k2, e_k0, e_t0', e_tm2] at hE_ps
        rw [e_qr_a, e_qr_s, e_k0', e_km2, e_t2, e_t0] at hE_qr
        rw [h1] at hE_m2 hE_n2
        have hplucker :
            (divU W (2 * (k : ℤ)) * divU W 2) * (divU W (2 * (t : ℤ)) * divU W 2) =
              (divU W ((m : ℤ) + 2) * divU W (n : ℤ)) * (divU W ((m : ℤ) - 2) * divU W (n : ℤ)) -
              (divU W (m : ℤ) * divU W ((n : ℤ) + 2)) * (divU W (m : ℤ) * divU W ((n : ℤ) - 2)) := by
          rw [he_k, he_t, hE_pr, hE_qs, hE_ps, hE_qr]
          ring
        rw [e_add, e_sub]
        have hstep : divU W (2 * (k : ℤ)) * divU W (2 * (t : ℤ)) * divU W 2 ^ 2 =
            (divU W (2 * (k : ℤ)) * divU W 2) * (divU W (2 * (t : ℤ)) * divU W 2) := by ring
        rw [hstep, hplucker]
        linear_combination
          divU W (n : ℤ) ^ 2 * hE_m2 - divU W (m : ℤ) ^ 2 * hE_n2

private lemma divU_ward [CharZero Ω] (W : WeierstrassCurve.Affine Ω) (m n : ℤ) :
    divU W (m + n) * divU W (m - n) =
      divU W (m + 1) * divU W (m - 1) * divU W n ^ 2 -
        divU W (n + 1) * divU W (n - 1) * divU W m ^ 2 := by
  suffices hnonneg : ∀ a b : ℕ,
      divU W ((a : ℤ) + b) * divU W ((a : ℤ) - b) =
        divU W ((a : ℤ) + 1) * divU W ((a : ℤ) - 1) * divU W b ^ 2 -
          divU W ((b : ℤ) + 1) * divU W ((b : ℤ) - 1) * divU W a ^ 2 by
    have hsign : ∀ x y : ℤ,
        (divU W (x + y) * divU W (x - y) =
          divU W (x + 1) * divU W (x - 1) * divU W y ^ 2 -
            divU W (y + 1) * divU W (y - 1) * divU W x ^ 2) →
        (divU W (-x + y) * divU W (-x - y) =
          divU W (-x + 1) * divU W (-x - 1) * divU W y ^ 2 -
            divU W (y + 1) * divU W (y - 1) * divU W (-x) ^ 2) := by
      intro x y h
      have e1 : -x + y = -(x - y) := by ring
      have e2 : -x - y = -(x + y) := by ring
      have e3 : -x + 1 = -(x - 1) := by ring
      have e4 : -x - 1 = -(x + 1) := by ring
      rw [e1, e2, e3, e4, divU_neg, divU_neg, divU_neg, divU_neg, divU_neg]
      linear_combination h
    have hsignR : ∀ x y : ℤ,
        (divU W (x + y) * divU W (x - y) =
          divU W (x + 1) * divU W (x - 1) * divU W y ^ 2 -
            divU W (y + 1) * divU W (y - 1) * divU W x ^ 2) →
        (divU W (x + -y) * divU W (x - -y) =
          divU W (x + 1) * divU W (x - 1) * divU W (-y) ^ 2 -
            divU W (-y + 1) * divU W (-y - 1) * divU W x ^ 2) := by
      intro x y h
      have e1 : x + -y = x - y := by ring
      have e2 : x - -y = x + y := by ring
      have e3 : -y + 1 = -(y - 1) := by ring
      have e4 : -y - 1 = -(y + 1) := by ring
      rw [e1, e2, e3, e4, divU_neg, divU_neg, divU_neg]
      linear_combination h
    rcases Int.natAbs_eq m with hm | hm <;> rcases Int.natAbs_eq n with hn | hn
    · rw [hm, hn]; exact hnonneg m.natAbs n.natAbs
    · rw [hm, hn]; exact hsignR (m.natAbs : ℤ) (n.natAbs : ℤ) (hnonneg m.natAbs n.natAbs)
    · rw [hm, hn]; exact hsign (m.natAbs : ℤ) (n.natAbs : ℤ) (hnonneg m.natAbs n.natAbs)
    · rw [hm, hn]
      exact hsignR (-(m.natAbs : ℤ)) (n.natAbs : ℤ)
        (hsign (m.natAbs : ℤ) (n.natAbs : ℤ) (hnonneg m.natAbs n.natAbs))
  intro a b
  rcases le_total b a with hba | hab
  · exact divU_ward_nat W (a + b) a b rfl hba
  · have h := divU_ward_nat W (b + a) b a rfl hab
    have e1 : (a : ℤ) + (b : ℤ) = (b : ℤ) + (a : ℤ) := by ring
    have e2 : (a : ℤ) - (b : ℤ) = -((b : ℤ) - (a : ℤ)) := by ring
    rw [e1, e2, divU_neg]
    linear_combination -h

end WardIdentity

section EvalAtPoint

variable {Ω : Type*} [Field Ω]

private lemma eval₂_evalRingHom_eq_evalEval (x y : Ω) (f : Polynomial (Polynomial Ω)) :
    f.eval₂ (Polynomial.evalRingHom x) y = f.evalEval x y := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.eval₂_add, Polynomial.evalEval_add, hp, hq]
  | monomial n p =>
    simp [Polynomial.eval₂_monomial, Polynomial.evalEval, Polynomial.eval_monomial,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]

private noncomputable def evalPoint (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) : W.CoordinateRing →+* Ω :=
  AdjoinRoot.lift (Polynomial.evalRingHom x) y (by
    rw [eval₂_evalRingHom_eq_evalEval]
    exact hEq)

private lemma evalPoint_mk (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (f : Polynomial (Polynomial Ω)) :
    evalPoint W hEq (WeierstrassCurve.Affine.CoordinateRing.mk W f) = f.evalEval x y := by
  rw [evalPoint, AdjoinRoot.lift_mk, eval₂_evalRingHom_eq_evalEval]

private lemma evalEval_ψ_ward [CharZero Ω] (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (m n : ℤ) :
    (W.ψ (m + n)).evalEval x y * (W.ψ (m - n)).evalEval x y =
      (W.ψ (m + 1)).evalEval x y * (W.ψ (m - 1)).evalEval x y * (W.ψ n).evalEval x y ^ 2 -
        (W.ψ (n + 1)).evalEval x y * (W.ψ (n - 1)).evalEval x y * (W.ψ m).evalEval x y ^ 2 := by
  have h := congr_arg (evalPoint W hEq) (divU_ward W m n)
  simpa only [divU, map_sub, map_mul, map_pow, evalPoint_mk] using h

private lemma evalEval_ψ_sq (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (n : ℤ) :
    (W.ψ n).evalEval x y ^ 2 = (W.ΨSq n).eval x := by
  have h : divU W n ^ 2 = WeierstrassCurve.Affine.CoordinateRing.mk W (C (W.ΨSq n)) := by
    rw [divU, WeierstrassCurve.Affine.CoordinateRing.mk_ψ,
      WeierstrassCurve.Affine.CoordinateRing.mk_Ψ_sq]
  have h' := congr_arg (evalPoint W hEq) h
  simpa only [divU, map_pow, evalPoint_mk, Polynomial.evalEval_C] using h'

private lemma evalEval_Φ (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (n : ℤ) :
    x * (W.ψ n).evalEval x y ^ 2 -
        (W.ψ (n + 1)).evalEval x y * (W.ψ (n - 1)).evalEval x y =
      (W.Φ n).eval x := by
  have h := congr_arg (evalPoint W hEq) (WeierstrassCurve.Affine.CoordinateRing.mk_φ (W := W) n)
  simp only [evalPoint_mk, WeierstrassCurve.φ, Polynomial.evalEval_sub, Polynomial.evalEval_mul,
    Polynomial.evalEval_pow, Polynomial.evalEval_C, Polynomial.eval_X] at h
  exact h

private lemma evalEval_ψ_eq_Ψ (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (n : ℤ) :
    (W.ψ n).evalEval x y = (W.Ψ n).evalEval x y := by
  have h := congr_arg (evalPoint W hEq) (WeierstrassCurve.Affine.CoordinateRing.mk_ψ (W := W) n)
  simpa only [evalPoint_mk] using h

private lemma evalEval_ψ_two (W : WeierstrassCurve.Affine Ω) (x y : Ω) :
    (W.ψ 2).evalEval x y = 2 * y + W.a₁ * x + W.a₃ := by
  rw [W.ψ_two, WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY]

private lemma evalEval_ψ_three (W : WeierstrassCurve.Affine Ω) (x y : Ω) :
    (W.ψ 3).evalEval x y =
      3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈ := by
  rw [W.ψ_three, Polynomial.evalEval_C, WeierstrassCurve.Ψ₃]
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]

private lemma evalEval_ψ_four (W : WeierstrassCurve.Affine Ω) (x y : Ω) :
    (W.ψ 4).evalEval x y = (2 * y + W.a₁ * x + W.a₃) *
      (2 * x ^ 6 + W.b₂ * x ^ 5 + 5 * W.b₄ * x ^ 4 + 10 * W.b₆ * x ^ 3 +
        10 * W.b₈ * x ^ 2 + (W.b₂ * W.b₈ - W.b₄ * W.b₆) * x + (W.b₄ * W.b₈ - W.b₆ ^ 2)) := by
  rw [W.ψ_four, Polynomial.evalEval_mul, Polynomial.evalEval_C,
    WeierstrassCurve.preΨ₄, WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY]
  simp [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

private lemma evalEval_ψ_even_zero (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (hw2 : (W.ψ 2).evalEval x y = 0) {n : ℤ} (hn : Even n) :
    (W.ψ n).evalEval x y = 0 := by
  rw [evalEval_ψ_eq_Ψ W hEq n, WeierstrassCurve.Ψ, if_pos hn, Polynomial.evalEval_mul,
    ← W.ψ_two, hw2, mul_zero]

private lemma evalEval_ψ_three_of_two_eq_zero [CharZero Ω] (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (hw2 : (W.ψ 2).evalEval x y = 0) :
    (W.ψ 3).evalEval x y = -(W.polynomialX.evalEval x y) ^ 2 := by
  rw [evalEval_ψ_three, WeierstrassCurve.Affine.evalEval_polynomialX]
  rw [evalEval_ψ_two] at hw2
  have hEq' : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using hEq
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have h4 : 4 * (3 * x ^ 4 + (W.a₁ ^ 2 + 4 * W.a₂) * x ^ 3 +
      3 * (2 * W.a₄ + W.a₁ * W.a₃) * x ^ 2 + 3 * (W.a₃ ^ 2 + 4 * W.a₆) * x +
      (W.a₁ ^ 2 * W.a₆ + 4 * W.a₂ * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * W.a₃ ^ 2 - W.a₄ ^ 2)) =
      4 * -(W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) ^ 2 := by
    linear_combination
      -(48 * x + 4 * W.a₁ ^ 2 + 16 * W.a₂) * hEq' +
      ((12 * x + W.a₁ ^ 2 + 4 * W.a₂) * (2 * y + W.a₁ * x + W.a₃) +
        W.a₁ * (2 * W.a₁ * y - W.a₁ ^ 2 * x - W.a₁ * W.a₃ -
          4 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄))) * hw2
  exact mul_left_cancel₀ (by norm_num : (4 : Ω) ≠ 0) h4

private lemma nsmul_coords [CharZero Ω] [DecidableEq Ω] (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hns : W.Nonsingular x y) :
    let P : W.Point := WeierstrassCurve.Affine.Point.some x y hns
    ∀ n : ℕ, 1 ≤ n →
      (∀ i : ℕ, 1 ≤ i → i ≤ n → (W.ψ i).evalEval x y ≠ 0) →
      ∃ (xn yn : Ω) (hnsn : W.Nonsingular xn yn),
        n • P = WeierstrassCurve.Affine.Point.some xn yn hnsn ∧
        xn = x - ((W.ψ ((n : ℤ) + 1)).evalEval x y * (W.ψ ((n : ℤ) - 1)).evalEval x y) /
          (W.ψ (n : ℤ)).evalEval x y ^ 2 ∧
        2 * yn + W.a₁ * xn + W.a₃ =
          ((W.ψ ((n : ℤ) + 2)).evalEval x y * (W.ψ ((n : ℤ) - 1)).evalEval x y ^ 2 -
            (W.ψ ((n : ℤ) - 2)).evalEval x y * (W.ψ ((n : ℤ) + 1)).evalEval x y ^ 2) /
          ((W.ψ 2).evalEval x y * (W.ψ (n : ℤ)).evalEval x y ^ 3) := by
  intro P
  have hEq : W.Equation x y := hns.1
  have hEq' : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using hEq
  let w : ℤ → Ω := fun n => (W.ψ n).evalEval x y
  have hw0 : w 0 = 0 := by simp [w]
  have hw1 : w 1 = 1 := by simp [w]
  have hw_neg : ∀ m : ℤ, w (-m) = -w m := fun m => by simp [w]
  have hw2 : w 2 = 2 * y + W.a₁ * x + W.a₃ := evalEval_ψ_two W x y
  have hw3 : w 3 = 3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈ :=
    evalEval_ψ_three W x y
  have hw4 : w 4 = (2 * y + W.a₁ * x + W.a₃) *
      (2 * x ^ 6 + W.b₂ * x ^ 5 + 5 * W.b₄ * x ^ 4 + 10 * W.b₆ * x ^ 3 +
        10 * W.b₈ * x ^ 2 + (W.b₂ * W.b₈ - W.b₄ * W.b₆) * x + (W.b₄ * W.b₈ - W.b₆ ^ 2)) :=
    evalEval_ψ_four W x y
  have hward : ∀ m n : ℤ, w (m + n) * w (m - n) =
      w (m + 1) * w (m - 1) * w n ^ 2 - w (n + 1) * w (n - 1) * w m ^ 2 :=
    evalEval_ψ_ward W hEq
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hwn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · -- n = 1
      refine ⟨x, y, hns, one_smul ℕ P, ?_, ?_⟩
      · change x = x - (w (1 + 1) * w (1 - 1)) / w 1 ^ 2
        have h1m1 : (1 : ℤ) - 1 = 0 := rfl
        rw [h1m1, hw0, hw1]; ring
      · change 2 * y + W.a₁ * x + W.a₃ =
          (w (1 + 2) * w (1 - 1) ^ 2 - w (1 - 2) * w (1 + 1) ^ 2) / (w 2 * w 1 ^ 3)
        have h1m1 : (1 : ℤ) - 1 = 0 := rfl
        have h1m2 : (1 : ℤ) - 2 = -1 := rfl
        have h1p1 : (1 : ℤ) + 1 = 2 := rfl
        rw [h1m1, h1m2, h1p1, hw0, hw_neg 1, hw1]
        by_cases h2z : w 2 = 0
        · rw [← hw2, h2z]; simp
        · field_simp [h2z]; rw [hw2]; ring
    have hw2_ne : w 2 ≠ 0 := hwn 2 (by omega) (by omega)
    have hy_ne_neg : y ≠ W.negY x y := by
      intro h
      rw [WeierstrassCurve.Affine.negY] at h
      apply hw2_ne
      rw [hw2]
      linear_combination h
    rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn3
    · -- n = 2
      have h2P : (2 : ℕ) • P = P + P := two_nsmul P
      rw [h2P, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne_neg]
      have hL : W.slope x x y y = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / w 2 := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg, WeierstrassCurve.Affine.negY, hw2]
        congr 1; ring
      have hx2_eq : W.addX x x (W.slope x x y y) = x - w 3 / w 2 ^ 2 := by
        simp only [WeierstrassCurve.Affine.addX, hL]
        field_simp [hw2_ne]
        rw [hw3, hw2]
        simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
          WeierstrassCurve.b₈]
        linear_combination -(W.a₁ ^ 2 + 4 * W.a₂ + 12 * x) * hEq'
      refine ⟨_, _, _, rfl, ?_, ?_⟩
      · change W.addX x x (W.slope x x y y) = x - (w (2 + 1) * w (2 - 1)) / w 2 ^ 2
        have e1 : (2 : ℤ) + 1 = 3 := rfl
        have e2 : (2 : ℤ) - 1 = 1 := rfl
        rw [e1, e2, hw1, mul_one, hx2_eq]
      · change 2 * W.addY x x y (W.slope x x y y) + W.a₁ * W.addX x x (W.slope x x y y) + W.a₃ =
          (w (2 + 2) * w (2 - 1) ^ 2 - w (2 - 2) * w (2 + 1) ^ 2) / (w 2 * w 2 ^ 3)
        have hx2_sub : W.addX x x (W.slope x x y y) - x = -w 3 / w 2 ^ 2 := by
          rw [hx2_eq]; ring
        have hline2 :
            2 * W.addY x x y (W.slope x x y y) + W.a₁ * W.addX x x (W.slope x x y y) + W.a₃ =
            -(2 * W.slope x x y y + W.a₁) * (W.addX x x (W.slope x x y y) - x) - w 2 := by
          simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
            WeierstrassCurve.Affine.negAddY, hw2]
          ring
        have e1 : (2 : ℤ) + 2 = 4 := rfl
        have e2 : (2 : ℤ) - 1 = 1 := rfl
        have e3 : (2 : ℤ) - 2 = 0 := rfl
        rw [hline2, hx2_sub, hL, e1, e2, e3, hw0, hw1]
        field_simp [hw2_ne]
        have h2A : 2 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) + W.a₁ * w 2 =
            6 * x ^ 2 + W.b₂ * x + W.b₄ := by
          rw [hw2]
          simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄]
          ring
        have hw2sq : w 2 ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
          rw [hw2]
          simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
          linear_combination 4 * hEq'
        have hb_rel : W.b₂ * W.b₆ - W.b₄ ^ 2 = 4 * W.b₈ := by
          simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
            WeierstrassCurve.b₈]
          ring
        have hpre4 : (6 * x ^ 2 + W.b₂ * x + W.b₄) * w 3 - w 2 ^ 4 =
            2 * x ^ 6 + W.b₂ * x ^ 5 + 5 * W.b₄ * x ^ 4 + 10 * W.b₆ * x ^ 3 +
              10 * W.b₈ * x ^ 2 + (W.b₂ * W.b₈ - W.b₄ * W.b₆) * x + (W.b₄ * W.b₈ - W.b₆ ^ 2) := by
          rw [hw3, show w 2 ^ 4 = (w 2 ^ 2) ^ 2 by ring, hw2sq]
          linear_combination x ^ 2 * hb_rel
        rw [hw4, ← hw2, ← hpre4]
        linear_combination w 2 * w 3 * h2A
    -- n ≥ 3, write n = k + 1 with k ≥ 2
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk2 : 2 ≤ k := by omega
    obtain ⟨xk, yk, hnsk, hPk, hxk, hyk⟩ :=
      ih k (by omega) (by omega) (fun i hi1 hi2 => hwn i hi1 (by omega))
    obtain ⟨xkm1, ykm1, hnskm1, hPkm1, hxkm1, _⟩ :=
      ih (k - 1) (by omega) (by omega) (fun i hi1 hi2 => hwn i hi1 (by omega))
    have hwk_ne : w (k : ℤ) ≠ 0 := hwn k (by omega) (by omega)
    have hwkp1_ne : w ((k : ℤ) + 1) ≠ 0 := by
      have := hwn (k + 1) (by omega) (le_refl _)
      simpa [w] using this
    have hwkm1_ne : w ((k : ℤ) - 1) ≠ 0 := by
      have := hwn (k - 1) (by omega) (by omega)
      have hc : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      simpa [w, hc] using this
    have hxk_w : xk = x - (w ((k : ℤ) + 1) * w ((k : ℤ) - 1)) / w (k : ℤ) ^ 2 := hxk
    have hyk_w : 2 * yk + W.a₁ * xk + W.a₃ =
        (w ((k : ℤ) + 2) * w ((k : ℤ) - 1) ^ 2 - w ((k : ℤ) - 2) * w ((k : ℤ) + 1) ^ 2) /
          (w 2 * w (k : ℤ) ^ 3) := hyk
    have hxk_ne : xk ≠ x := by
      rw [hxk_w]
      intro h
      have hzero : (w ((k : ℤ) + 1) * w ((k : ℤ) - 1)) / w (k : ℤ) ^ 2 = 0 := by
        linear_combination -h
      rcases div_eq_zero_iff.mp hzero with hnum | hden
      · rcases mul_eq_zero.mp hnum with h1' | h2'
        · exact hwkp1_ne h1'
        · exact hwkm1_ne h2'
      · exact pow_ne_zero 2 hwk_ne hden
    have hsub_ne : xk - x ≠ 0 := sub_ne_zero.mpr hxk_ne
    have hPkp1 : (k + 1) • P = k • P + P := add_nsmul P k 1
    rw [hPkp1, hPk, WeierstrassCurve.Affine.Point.add_of_X_ne hxk_ne]
    have hPkm1_eq : k • P + (-P) = (k - 1) • P := by
      have hksub : (k - 1) + 1 = k := by omega
      calc k • P + (-P) = ((k - 1) + 1) • P + (-P) := by rw [hksub]
        _ = (k - 1) • P + P + (-P) := by rw [add_nsmul, one_smul]
        _ = (k - 1) • P := by abel
    rw [hPk, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.add_of_X_ne hxk_ne, hPkm1] at hPkm1_eq
    have hxkm1_add : W.addX xk x (W.slope xk x yk (W.negY x y)) = xkm1 :=
      (WeierstrassCurve.Affine.Point.some.inj hPkm1_eq).1
    let Lp := W.slope xk x yk y
    have hLp : Lp = (yk - y) / (xk - x) := WeierstrassCurve.Affine.slope_of_X_ne hxk_ne
    have hLm : W.slope xk x yk (W.negY x y) = (yk - W.negY x y) / (xk - x) :=
      WeierstrassCurve.Affine.slope_of_X_ne hxk_ne
    have hcast_km1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have hxkm1' : xkm1 = x - (w (k : ℤ) * w ((k : ℤ) - 2)) / w ((k : ℤ) - 1) ^ 2 := by
      have h' : xkm1 = x - (w (((k - 1 : ℕ) : ℤ) + 1) * w (((k - 1 : ℕ) : ℤ) - 1)) /
          w ((k - 1 : ℕ) : ℤ) ^ 2 := hxkm1
      rw [h', hcast_km1]
      have e1 : (k : ℤ) - 1 + 1 = (k : ℤ) := by ring
      have e2 : (k : ℤ) - 1 - 1 = (k : ℤ) - 2 := by ring
      rw [e1, e2]
    have hsubk : xk - x = -(w ((k : ℤ) + 1) * w ((k : ℤ) - 1)) / w (k : ℤ) ^ 2 := by
      rw [hxk_w]; ring
    have hxkp1 : W.addX xk x Lp = x - (w ((k : ℤ) + 2) * w (k : ℤ)) / w ((k : ℤ) + 1) ^ 2 := by
      have hdiff : W.addX xk x Lp - xkm1 = -w 2 * (2 * yk + W.a₁ * xk + W.a₃) / (xk - x) ^ 2 := by
        rw [← hxkm1_add, hLm, hLp]
        simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, hw2]
        field_simp [hsub_ne]
        ring
      have hgoal : W.addX xk x Lp = xkm1 - w 2 * (2 * yk + W.a₁ * xk + W.a₃) / (xk - x) ^ 2 := by
        linear_combination hdiff
      rw [hgoal, hxkm1', hyk_w, hsubk]
      field_simp [hwk_ne, hwkp1_ne, hwkm1_ne, hw2_ne]
      ring
    refine ⟨_, _, _, rfl, ?_, ?_⟩
    · change W.addX xk x Lp =
        x - (w (((k + 1 : ℕ) : ℤ) + 1) * w (((k + 1 : ℕ) : ℤ) - 1)) / w ((k + 1 : ℕ) : ℤ) ^ 2
      have hc : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hc]
      have e1 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      have e2 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      rw [e1, e2]
      exact hxkp1
    · change 2 * W.addY xk x yk Lp + W.a₁ * W.addX xk x Lp + W.a₃ =
        (w (((k + 1 : ℕ) : ℤ) + 2) * w (((k + 1 : ℕ) : ℤ) - 1) ^ 2 -
          w (((k + 1 : ℕ) : ℤ) - 2) * w (((k + 1 : ℕ) : ℤ) + 1) ^ 2) /
        (w 2 * w ((k + 1 : ℕ) : ℤ) ^ 3)
      have hc : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hc]
      have e3 : (k : ℤ) + 1 + 2 = (k : ℤ) + 3 := by ring
      have e4 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      have e5 : (k : ℤ) + 1 - 2 = (k : ℤ) - 1 := by ring
      have e6 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      rw [e3, e4, e5, e6]
      have hline : 2 * W.addY xk x yk Lp + W.a₁ * W.addX xk x Lp + W.a₃ =
          -((2 * yk + W.a₁ * xk + W.a₃ - w 2) / (xk - x) * (W.addX xk x Lp - x) + w 2) := by
        simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.negAddY, hLp, hw2]
        field_simp [hsub_ne]
        ring
      have hsubkp1 : W.addX xk x Lp - x = -(w ((k : ℤ) + 2) * w (k : ℤ)) / w ((k : ℤ) + 1) ^ 2 := by
        rw [hxkp1]; ring
      rw [hline, hyk_w, hsubk, hsubkp1]
      have hR1 : w ((k : ℤ) + 2) * w ((k : ℤ) - 2) =
          w ((k : ℤ) + 1) * w ((k : ℤ) - 1) * w 2 ^ 2 - w 3 * w (k : ℤ) ^ 2 := by
        have r := hward (k : ℤ) 2
        have ea : (2 : ℤ) + 1 = 3 := rfl
        have eb : (2 : ℤ) - 1 = 1 := rfl
        rw [ea, eb, hw1, mul_one] at r
        exact r
      have hR2 : w ((k : ℤ) + 3) * w ((k : ℤ) - 1) =
          w ((k : ℤ) + 2) * w (k : ℤ) * w 2 ^ 2 - w 3 * w ((k : ℤ) + 1) ^ 2 := by
        have r := hward ((k : ℤ) + 1) 2
        have ea : (2 : ℤ) + 1 = 3 := rfl
        have eb : (2 : ℤ) - 1 = 1 := rfl
        have ec1 : (k : ℤ) + 1 + 2 = (k : ℤ) + 3 := by ring
        have ec2 : (k : ℤ) + 1 - 2 = (k : ℤ) - 1 := by ring
        have ec3 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
        have ec4 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
        rw [ea, eb, ec1, ec2, ec3, ec4, hw1, mul_one] at r
        exact r
      field_simp [hwk_ne, hwkp1_ne, hwkm1_ne, hw2_ne]
      linear_combination w ((k : ℤ) + 1) ^ 2 * hR1 - w (k : ℤ) ^ 2 * hR2

end EvalAtPoint

section FirstZero

variable {Ω : Type*} [Field Ω]

private lemma eq_or_eq_neg_of_eq_x (W : WeierstrassCurve.Affine Ω) {x y₁ y₂ : Ω}
    {h₁ : W.Nonsingular x y₁} {h₂ : W.Nonsingular x y₂} :
    WeierstrassCurve.Affine.Point.some x y₁ h₁ = WeierstrassCurve.Affine.Point.some x y₂ h₂ ∨
    WeierstrassCurve.Affine.Point.some x y₁ h₁ = -(WeierstrassCurve.Affine.Point.some x y₂ h₂) :=
  WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep (by
    simp [WeierstrassCurve.Affine.Point.xRep_some])

private lemma first_zero_props [CharZero Ω] [DecidableEq Ω] (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hns : W.Nonsingular x y) {d : ℕ} (hd2 : 2 ≤ d)
    (hwd : (W.ψ d).evalEval x y = 0)
    (hmin : ∀ k : ℕ, 1 ≤ k → k < d → (W.ψ k).evalEval x y ≠ 0) :
    let P : W.Point := WeierstrassCurve.Affine.Point.some x y hns
    d • P = 0 ∧
    (W.ψ ((d : ℤ) + 1)).evalEval x y ≠ 0 ∧
    (∀ m : ℕ, (W.ψ m).evalEval x y = 0 ↔ d ∣ m) := by
  intro P
  have hEq : W.Equation x y := hns.1
  let w : ℤ → Ω := fun n => (W.ψ n).evalEval x y
  have hw0 : w 0 = 0 := by simp [w]
  have hw2_def : w 2 = 2 * y + W.a₁ * x + W.a₃ := evalEval_ψ_two W x y
  have hward : ∀ m n : ℤ, w (m + n) * w (m - n) =
      w (m + 1) * w (m - 1) * w n ^ 2 - w (n + 1) * w (n - 1) * w m ^ 2 :=
    evalEval_ψ_ward W hEq
  rcases eq_or_lt_of_le hd2 with rfl | hd3
  · -- Case d = 2
    have hw2 : w 2 = 0 := hwd
    have h2P : (2 : ℕ) • P = 0 := by
      rw [two_nsmul]
      have hy : y = W.negY x y := by
        rw [WeierstrassCurve.Affine.negY]
        have : 2 * y + W.a₁ * x + W.a₃ = 0 := by rwa [← hw2_def]
        linear_combination this
      exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy
    have hw3_ne : w 3 ≠ 0 := by
      have h3 := evalEval_ψ_three_of_two_eq_zero W hEq hw2
      have hpY : W.polynomialY.evalEval x y = 0 := by
        rw [WeierstrassCurve.Affine.evalEval_polynomialY, ← hw2_def]; exact hw2
      have hpX : W.polynomialX.evalEval x y ≠ 0 := by
        rcases hns.2 with hx | hy
        · exact hx
        · exact absurd hpY hy
      change (W.ψ 3).evalEval x y ≠ 0
      rw [h3]
      exact neg_ne_zero.mpr (pow_ne_zero 2 hpX)
    have hdiv : ∀ m : ℕ, w m = 0 ↔ 2 ∣ m := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        by_cases hm_even : Even m
        · obtain ⟨j, rfl⟩ := hm_even
          constructor
          · intro _; exact ⟨j, by omega⟩
          · intro _
            have hje : Even ((j + j : ℕ) : ℤ) := by
              refine ⟨(j : ℤ), ?_⟩; push_cast; ring
            exact evalEval_ψ_even_zero W hEq hw2 hje
        · have hm_odd : Odd m := Nat.not_even_iff_odd.mp hm_even
          have hndiv : ¬ 2 ∣ m := by rwa [← even_iff_two_dvd]
          refine ⟨fun h => absurd h ?_, fun h => absurd h hndiv⟩
          obtain ⟨k, rfl⟩ := hm_odd
          by_cases hk0 : k = 0
          · subst hk0; simp [w]
          by_cases hk1 : k = 1
          · subst hk1; simpa [w] using hw3_ne
          have hodd : w ((2 * k + 1 : ℕ) : ℤ) =
              w ((k : ℤ) + 2) * w (k : ℤ) ^ 3 - w ((k : ℤ) - 1) * w ((k : ℤ) + 1) ^ 3 := by
            have h := congr_arg (Polynomial.evalEval x y) (W.ψ_odd (k : ℤ))
            simpa [w] using h
          rw [hodd]
          by_cases hk_even : Even k
          · have hwk0 : w (k : ℤ) = 0 := by
              apply evalEval_ψ_even_zero W hEq hw2
              obtain ⟨j, rfl⟩ := hk_even
              exact ⟨(j : ℤ), by push_cast; ring⟩
            have hkm1_ne : w ((k : ℤ) - 1) ≠ 0 := by
              have h1 := ih (k - 1) (by omega)
              have hc : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
              rw [← hc]
              intro hz
              have hd : 2 ∣ k - 1 := h1.mp hz
              obtain ⟨j, hj⟩ := hk_even
              omega
            have hkp1_ne : w ((k : ℤ) + 1) ≠ 0 := by
              have h1 := ih (k + 1) (by omega)
              have hc : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
              rw [← hc]
              intro hz
              have hd : 2 ∣ k + 1 := h1.mp hz
              obtain ⟨j, hj⟩ := hk_even
              omega
            rw [hwk0]
            simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_sub, neg_ne_zero]
            exact mul_ne_zero hkm1_ne (pow_ne_zero 3 hkp1_ne)
          · have hkp1_even : Even (k + 1) := by
              obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp hk_even
              exact ⟨j + 1, by omega⟩
            have hwkp10 : w ((k : ℤ) + 1) = 0 := by
              apply evalEval_ψ_even_zero W hEq hw2
              obtain ⟨j, hj⟩ := hkp1_even
              exact ⟨(j : ℤ), by omega⟩
            have hwk_ne : w (k : ℤ) ≠ 0 := by
              have h1 := ih k (by omega)
              intro hz
              exact hk_even (even_iff_two_dvd.mpr (h1.mp hz))
            have hkp2_ne : w ((k : ℤ) + 2) ≠ 0 := by
              have h1 := ih (k + 2) (by omega)
              have hc : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
              rw [← hc]
              intro hz
              have hd : 2 ∣ k + 2 := h1.mp hz
              obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hk_even
              omega
            rw [hwkp10]
            simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, sub_zero]
            exact mul_ne_zero hkp2_ne (pow_ne_zero 3 hwk_ne)
    exact ⟨h2P, by simpa [w] using hw3_ne, hdiv⟩
  · -- Case d ≥ 3
    have hd_ge3 : 3 ≤ d := by omega
    obtain ⟨xdm1, ydm1, hnsdm1, hPdm1, hxdm1, hydm1⟩ :=
      nsmul_coords W hns (d - 1) (by omega) (fun i hi1 hi2 => hmin i hi1 (by omega))
    have hc_dm1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    have e_p1 : ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) := by omega
    have e_m1 : ((d - 1 : ℕ) : ℤ) - 1 = (d : ℤ) - 2 := by omega
    have e_p2 : ((d - 1 : ℕ) : ℤ) + 2 = (d : ℤ) + 1 := by omega
    have e_m2 : ((d - 1 : ℕ) : ℤ) - 2 = (d : ℤ) - 3 := by omega
    have hxdm1_eq : xdm1 = x := by
      rw [e_p1, e_m1, hc_dm1] at hxdm1
      have h' : xdm1 = x - (w (d : ℤ) * w ((d : ℤ) - 2)) / w ((d : ℤ) - 1) ^ 2 := hxdm1
      rw [h', show w (d : ℤ) = 0 from hwd]
      ring
    have hPdm1_neg : (d - 1) • P = -P := by
      subst hxdm1_eq
      rcases eq_or_eq_neg_of_eq_x W (h₁ := hnsdm1) (h₂ := hns) with heq | hneg
      · exfalso
        have hdm2_zero : (d - 2) • P = 0 := by
          have hsub : (d - 2) + 1 = d - 1 := by omega
          have h1 : (d - 2) • P + P = P := by
            calc (d - 2) • P + P = (d - 2) • P + 1 • P := by rw [one_smul]
              _ = ((d - 2) + 1) • P := (add_nsmul P (d - 2) 1).symm
              _ = (d - 1) • P := by rw [hsub]
              _ = P := by rw [hPdm1, heq]
          exact add_eq_right.mp h1
        obtain ⟨_, _, hnsdm2, hPdm2, _, _⟩ :=
          nsmul_coords W hns (d - 2) (by omega) (fun i hi1 hi2 => hmin i hi1 (by omega))
        rw [hdm2_zero] at hPdm2
        exact WeierstrassCurve.Affine.Point.some_ne_zero hnsdm2 hPdm2.symm
      · rw [hPdm1, hneg]
    have hdP : d • P = 0 := by
      have hsub : (d - 1) + 1 = d := by omega
      calc d • P = ((d - 1) + 1) • P := by rw [hsub]
        _ = (d - 1) • P + P := by rw [add_nsmul, one_smul]
        _ = -P + P := by rw [hPdm1_neg]
        _ = 0 := neg_add_cancel P
    have hydm1_neg : ydm1 = W.negY x y := by
      rw [hPdm1, WeierstrassCurve.Affine.Point.neg_some] at hPdm1_neg
      exact (WeierstrassCurve.Affine.Point.some.inj hPdm1_neg).2
    have hwdp1_ne : w ((d : ℤ) + 1) ≠ 0 := by
      have hy_val : 2 * ydm1 + W.a₁ * xdm1 + W.a₃ = -w 2 := by
        rw [hydm1_neg, hxdm1_eq, WeierstrassCurve.Affine.negY, hw2_def]
        ring
      rw [e_p2, e_m1, e_m2, e_p1, hc_dm1] at hydm1
      have hy_f : 2 * ydm1 + W.a₁ * xdm1 + W.a₃ =
          (w ((d : ℤ) + 1) * w ((d : ℤ) - 2) ^ 2 - w ((d : ℤ) - 3) * w (d : ℤ) ^ 2) /
            (w 2 * w ((d : ℤ) - 1) ^ 3) := hydm1
      rw [hy_val, show w (d : ℤ) = 0 from hwd] at hy_f
      have hw2_ne : w 2 ≠ 0 := hmin 2 (by omega) (by omega)
      have hwdm1_ne : w ((d : ℤ) - 1) ≠ 0 := by
        have := hmin (d - 1) (by omega) (by omega)
        simpa [w, hc_dm1] using this
      have hden_ne : w 2 * w ((d : ℤ) - 1) ^ 3 ≠ 0 :=
        mul_ne_zero hw2_ne (pow_ne_zero 3 hwdm1_ne)
      have hprod : w ((d : ℤ) + 1) * w ((d : ℤ) - 2) ^ 2 = -w 2 ^ 2 * w ((d : ℤ) - 1) ^ 3 := by
        have h1 := (eq_div_iff hden_ne).mp hy_f
        linear_combination -h1
      intro hzero
      rw [hzero, zero_mul] at hprod
      have hrhs_ne : -w 2 ^ 2 * w ((d : ℤ) - 1) ^ 3 ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hw2_ne)) (pow_ne_zero 3 hwdm1_ne)
      exact hrhs_ne hprod.symm
    have hdiv : ∀ m : ℕ, w m = 0 ↔ d ∣ m := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        by_cases hmlt : m < d
        · by_cases hm0 : m = 0
          · subst hm0; simp [hw0]
          · have hne : w m ≠ 0 := hmin m (by omega) hmlt
            have hndiv : ¬ d ∣ m := Nat.not_dvd_of_pos_of_lt (by omega) hmlt
            exact ⟨fun h => absurd h hne, fun h => absurd h hndiv⟩
        · by_cases hdvd : d ∣ m
          · refine ⟨fun _ => hdvd, fun _ => ?_⟩
            obtain ⟨q, rfl⟩ := hdvd
            have hq1 : 1 ≤ q := by
              rcases Nat.eq_zero_or_pos q with rfl | hqp
              · omega
              · exact hqp
            rcases eq_or_lt_of_le hq1 with rfl | hq2
            · simpa [w] using hwd
            -- q ≥ 2: apply hward to a = (q - 1) * d + 1, b = d - 1
            let a : ℕ := (q - 1) * d + 1
            let b : ℕ := d - 1
            have hr := hward (a : ℤ) (b : ℤ)
            have hadd : (a : ℤ) + (b : ℤ) = ((d * q : ℕ) : ℤ) := by
              dsimp only [a, b]
              have h1 : (q - 1) * d + d = d * q := by
                have : (q - 1) + 1 = q := by omega
                calc (q - 1) * d + d = ((q - 1) + 1) * d := by ring
                  _ = q * d := by rw [this]
                  _ = d * q := Nat.mul_comm q d
              omega
            have hsub : (a : ℤ) - (b : ℤ) = (((q - 2) * d + 2 : ℕ) : ℤ) := by
              dsimp only [a, b]
              have h1 : (q - 1) * d = (q - 2) * d + d := by
                have : (q - 2) + 1 = q - 1 := by omega
                calc (q - 1) * d = ((q - 2) + 1) * d := by rw [this]
                  _ = (q - 2) * d + d := by ring
              omega
            have ham1 : (a : ℤ) - 1 = (((q - 1) * d : ℕ) : ℤ) := by
              dsimp only [a]; push_cast; ring
            have hbp1 : (b : ℤ) + 1 = (d : ℤ) := by
              dsimp only [b]; omega
            have hwam1 : w ((a : ℤ) - 1) = 0 := by
              rw [ham1]
              have hlt : (q - 1) * d < d * q := by
                rw [Nat.mul_comm d q]
                exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
              exact (ih ((q - 1) * d) hlt).mpr ⟨q - 1, by ring⟩
            have hwbp1 : w ((b : ℤ) + 1) = 0 := by rw [hbp1]; exact hwd
            have hwsub_ne : w ((a : ℤ) - (b : ℤ)) ≠ 0 := by
              rw [hsub]
              have hlt : (q - 2) * d + 2 < d * q := by
                have : (q - 2) * d + 2 * d = d * q := by
                  have hq : (q - 2) + 2 = q := by omega
                  calc (q - 2) * d + 2 * d = ((q - 2) + 2) * d := by ring
                    _ = q * d := by rw [hq]
                    _ = d * q := Nat.mul_comm q d
                omega
              intro hz
              have hd2' : d ∣ (q - 2) * d + 2 := (ih ((q - 2) * d + 2) hlt).mp hz
              have hd_two : d ∣ 2 := (Nat.dvd_add_right ⟨q - 2, by ring⟩).mp hd2'
              have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hd_two
              omega
            rw [hadd, hwam1, hwbp1] at hr
            have hzero : w ((d * q : ℕ) : ℤ) * w ((a : ℤ) - (b : ℤ)) = 0 := by
              linear_combination hr
            exact (mul_eq_zero.mp hzero).resolve_right hwsub_ne
          · refine ⟨fun hz => absurd hz ?_, fun h => absurd h hdvd⟩
            -- m ≥ d, ¬ d ∣ m: write m = a + d with a = m - d ≥ 1, ¬ d ∣ a
            let a : ℕ := m - d
            have ha_lt : a < m := by omega
            have ha_ndiv : ¬ d ∣ a := by
              intro ⟨k, hk⟩
              exact hdvd ⟨k + 1, by rw [mul_add, mul_one, ← hk]; dsimp only [a]; omega⟩
            have hwa_ne : w (a : ℤ) ≠ 0 := fun hz => ha_ndiv ((ih a ha_lt).mp hz)
            have hwdm1_ne : w ((d : ℤ) - 1) ≠ 0 := by
              have := hmin (d - 1) (by omega) (by omega)
              simpa [w, hc_dm1] using this
            have hr := hward (a : ℤ) (d : ℤ)
            have hadd : (a : ℤ) + (d : ℤ) = (m : ℤ) := by dsimp only [a]; omega
            rw [hadd, show w (d : ℤ) = 0 from hwd] at hr
            have hprod_ne : w (m : ℤ) * w ((a : ℤ) - (d : ℤ)) ≠ 0 := by
              rw [hr]
              simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_sub, neg_ne_zero]
              exact mul_ne_zero (mul_ne_zero hwdp1_ne hwdm1_ne) (pow_ne_zero 2 hwa_ne)
            exact left_ne_zero_of_mul hprod_ne
    exact ⟨hdP, hwdp1_ne, hdiv⟩

end FirstZero

section MainProof

variable {Ω : Type*} [Field Ω]

private lemma exists_y_of_x [IsAlgClosed Ω] (W : WeierstrassCurve.Affine Ω) (x : Ω) :
    ∃ y : Ω, W.Equation x y := by
  let q : Polynomial Ω :=
    X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg : q.degree ≠ 0 := by
    have hq_monic : q.Monic := by
      have h1 : (X ^ 2 + C (W.a₁ * x + W.a₃) * X : Polynomial Ω).Monic := by
        refine (monic_X_pow 2).add_of_left ?_
        calc (C (W.a₁ * x + W.a₃) * X).degree ≤ (1 : WithBot ℕ) := by
              calc (C (W.a₁ * x + W.a₃) * X).degree ≤ (C (W.a₁ * x + W.a₃)).degree + X.degree :=
                    degree_mul_le _ _
                _ ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
                _ = 1 := by norm_num
          _ < (2 : WithBot ℕ) := by decide
          _ = (X ^ 2 : Polynomial Ω).degree := by rw [degree_X_pow]; rfl
      refine h1.sub_of_left ?_
      have hd1 : (X ^ 2 + C (W.a₁ * x + W.a₃) * X : Polynomial Ω).degree = 2 := by
        rw [degree_add_eq_left_of_degree_lt]
        · rw [degree_X_pow]; rfl
        · calc (C (W.a₁ * x + W.a₃) * X).degree ≤ 0 + 1 :=
                (degree_mul_le _ _).trans (add_le_add degree_C_le (by rw [degree_X]))
            _ < (X ^ 2 : Polynomial Ω).degree := by rw [degree_X_pow]; decide
      rw [hd1]
      exact degree_C_le.trans_lt (by decide)
    have hnd : q.natDegree = 2 := by
      have h1 : (X ^ 2 + C (W.a₁ * x + W.a₃) * X : Polynomial Ω).natDegree = 2 := by
        rw [natDegree_add_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow 2
        · calc (C (W.a₁ * x + W.a₃) * X).natDegree ≤ X.natDegree := natDegree_C_mul_le _ _
            _ = 1 := natDegree_X
            _ < (X ^ 2 : Polynomial Ω).natDegree := by rw [natDegree_X_pow]; omega
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact h1
      · rw [natDegree_C, h1]; omega
    rw [degree_eq_natDegree hq_monic.ne_zero, hnd]
    decide
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hdeg
  refine ⟨y, ?_⟩
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [q, Polynomial.IsRoot.def, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hy
  linear_combination hy

private lemma prime_torsion_iff_eval_ΨSq [CharZero Ω] [DecidableEq Ω]
    (W : WeierstrassCurve.Affine Ω) {x y : Ω} (hns : W.Nonsingular x y) {p : ℕ} (hp : p.Prime) :
    let P : W.Point := WeierstrassCurve.Affine.Point.some x y hns
    p • P = 0 ↔ (W.ΨSq p).eval x = 0 := by
  intro P
  have hEq : W.Equation x y := hns.1
  have hsq : (W.ψ p).evalEval x y ^ 2 = (W.ΨSq p).eval x := evalEval_ψ_sq W hEq p
  rw [← hsq, sq_eq_zero_iff]
  constructor
  · intro hpP
    by_contra hwp_ne
    by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ k < p ∧ (W.ψ k).evalEval x y = 0
    · classical
      let d := Nat.find hex
      have hd_spec : 1 ≤ d ∧ d < p ∧ (W.ψ d).evalEval x y = 0 := Nat.find_spec hex
      have hd2 : 2 ≤ d := by
        by_contra hlt
        have hd1 : d = 1 := by omega
        rw [hd1] at hd_spec
        simp at hd_spec
      have hmin : ∀ k : ℕ, 1 ≤ k → k < d → (W.ψ k).evalEval x y ≠ 0 := by
        intro k hk1 hkd hwk
        exact Nat.find_min hex hkd ⟨hk1, by omega, hwk⟩
      have hdP : d • P = 0 := (first_zero_props W hns hd2 hd_spec.2.2 hmin).1
      have hcop : Nat.Coprime d p :=
        ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hd_spec.2.1)).symm
      have hgcd : Nat.gcd d p = 1 := hcop
      have h1P : P = 0 := by
        have hbez : (Nat.gcd d p : ℤ) = (d : ℤ) * Nat.gcdA d p + (p : ℤ) * Nat.gcdB d p :=
          Nat.gcd_eq_gcd_ab d p
        have hP0 : ((Nat.gcd d p : ℕ) : ℤ) • P = 0 := by
          rw [hbez, add_zsmul, mul_comm (d : ℤ), mul_comm (p : ℤ), mul_zsmul, mul_zsmul]
          have hdZ : (d : ℤ) • P = 0 := by simpa using hdP
          have hpZ : (p : ℤ) • P = 0 := by simpa using hpP
          rw [hdZ, hpZ, smul_zero, smul_zero, add_zero]
        rw [hgcd] at hP0
        simp at hP0
      exact WeierstrassCurve.Affine.Point.some_ne_zero hns h1P
    · push Not at hex
      have hall : ∀ i : ℕ, 1 ≤ i → i ≤ p → (W.ψ i).evalEval x y ≠ 0 := by
        intro i hi1 hip
        rcases eq_or_lt_of_le hip with rfl | hilt
        · exact hwp_ne
        · exact hex i hi1 hilt
      obtain ⟨_, _, hnsp, hPp, _, _⟩ := nsmul_coords W hns p hp.one_le hall
      rw [hpP] at hPp
      exact WeierstrassCurve.Affine.Point.some_ne_zero hnsp hPp.symm
  · intro hwp0
    classical
    have hex : ∃ k : ℕ, 1 ≤ k ∧ (W.ψ k).evalEval x y = 0 := ⟨p, hp.one_le, hwp0⟩
    let d := Nat.find hex
    have hd_spec : 1 ≤ d ∧ (W.ψ d).evalEval x y = 0 := Nat.find_spec hex
    have hd2 : 2 ≤ d := by
      by_contra hlt
      have hd1 : d = 1 := by omega
      rw [hd1] at hd_spec
      simp at hd_spec
    have hmin : ∀ k : ℕ, 1 ≤ k → k < d → (W.ψ k).evalEval x y ≠ 0 := by
      intro k hk1 hkd hwk
      exact Nat.find_min hex hkd ⟨hk1, hwk⟩
    obtain ⟨hdP, _, hdiv⟩ := first_zero_props W hns hd2 hd_spec.2 hmin
    have hdvd : d ∣ p := (hdiv p).mp hwp0
    rcases hp.eq_one_or_self_of_dvd d hdvd with hd1 | rfl
    · omega
    · exact hdP

private lemma prime_Φ_ne_zero_of_ΨSq_eq_zero [CharZero Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    (W : WeierstrassCurve.Affine Ω) [W.IsElliptic]
    {p : ℕ} (hp : p.Prime) {x : Ω} (hΨ : (W.ΨSq p).eval x = 0) :
    (W.Φ p).eval x ≠ 0 := by
  obtain ⟨y, hEq⟩ := exists_y_of_x W x
  have hns : W.Nonsingular x y := W.equation_iff_nonsingular.mp hEq
  have hwp0 : (W.ψ p).evalEval x y = 0 := by
    have hsq := evalEval_ψ_sq W hEq p
    rw [hΨ] at hsq
    exact sq_eq_zero_iff.mp hsq
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ (W.ψ k).evalEval x y = 0 := ⟨p, hp.one_le, hwp0⟩
  let d := Nat.find hex
  have hd_spec : 1 ≤ d ∧ (W.ψ d).evalEval x y = 0 := Nat.find_spec hex
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    rw [hd1] at hd_spec
    simp at hd_spec
  have hmin : ∀ k : ℕ, 1 ≤ k → k < d → (W.ψ k).evalEval x y ≠ 0 := by
    intro k hk1 hkd hwk
    exact Nat.find_min hex hkd ⟨hk1, hwk⟩
  obtain ⟨_, hwdp1_ne, hdiv⟩ := first_zero_props W hns hd2 hd_spec.2 hmin
  have hdvd : d ∣ p := (hdiv p).mp hwp0
  have hdp : d = p := (hp.eq_one_or_self_of_dvd d hdvd).resolve_left (by omega)
  subst hdp
  have hwpm1_ne : (W.ψ ((d : ℤ) - 1)).evalEval x y ≠ 0 := by
    have := hmin (d - 1) (by omega) (by omega)
    have hc : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    simpa [hc] using this
  have hΦ := evalEval_Φ W hEq d
  rw [hwp0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_sub] at hΦ
  rw [← hΦ]
  exact neg_ne_zero.mpr (mul_ne_zero hwdp1_ne hwpm1_ne)

private lemma prime_surj_and_finite_torsion [CharZero Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    (W : WeierstrassCurve.Affine Ω) [W.IsElliptic]
    (p : ℕ) (hp : p.Prime) :
    Function.Surjective (fun P : W.Point ↦ p • P) ∧
    Finite {P : W.Point // p • P = 0} := by
  constructor
  · -- Surjectivity of multiplication by p
    intro Q
    cases Q with
    | zero =>
      exact ⟨0, nsmul_zero p⟩
    | some x₀ y₀ h₀ =>
      let f : Polynomial Ω := W.Φ p - C x₀ * W.ΨSq p
      have hdeg_lt : (C x₀ * W.ΨSq p).natDegree < (W.Φ p).natDegree := by
        have hΦdeg : (W.Φ p).natDegree = p ^ 2 := by
          simp [W.natDegree_Φ]
        have hΨdeg : (W.ΨSq p).natDegree ≤ p ^ 2 - 1 := by
          simpa using W.natDegree_ΨSq_le (p : ℤ)
        have hp2 : 1 ≤ p ^ 2 := by nlinarith [hp.two_le]
        calc (C x₀ * W.ΨSq p).natDegree ≤ (W.ΨSq p).natDegree := natDegree_C_mul_le _ _
          _ ≤ p ^ 2 - 1 := hΨdeg
          _ < p ^ 2 := by omega
          _ = (W.Φ p).natDegree := hΦdeg.symm
      have hf_natDeg : f.natDegree = p ^ 2 := by
        rw [natDegree_sub_eq_left_of_natDegree_lt hdeg_lt]
        simp [W.natDegree_Φ]
      have hf_deg_ne : f.degree ≠ 0 := by
        have hf_ne : f ≠ 0 := by
          intro h0
          rw [h0, natDegree_zero] at hf_natDeg
          nlinarith [hp.two_le]
        rw [degree_eq_natDegree hf_ne, hf_natDeg]
        have hp_pos : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
        exact_mod_cast hp_pos
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f hf_deg_ne
      have hΦ_eq : (W.Φ p).eval x = x₀ * (W.ΨSq p).eval x := by
        simp only [f, Polynomial.IsRoot.def, eval_sub, eval_mul, eval_C] at hx
        linear_combination hx
      have hΨ_ne : (W.ΨSq p).eval x ≠ 0 := by
        intro hΨ0
        have hΦ0 : (W.Φ p).eval x = 0 := by rw [hΦ_eq, hΨ0, mul_zero]
        exact prime_Φ_ne_zero_of_ΨSq_eq_zero W hp hΨ0 hΦ0
      obtain ⟨y, hEq⟩ := exists_y_of_x W x
      have hns : W.Nonsingular x y := W.equation_iff_nonsingular.mp hEq
      let P : W.Point := WeierstrassCurve.Affine.Point.some x y hns
      have hwp_ne : (W.ψ p).evalEval x y ≠ 0 := by
        intro h0
        apply hΨ_ne
        rw [← evalEval_ψ_sq W hEq p, h0]
        ring
      have hx0_formula : x - (W.ψ ((p : ℤ) + 1)).evalEval x y * (W.ψ ((p : ℤ) - 1)).evalEval x y /
          (W.ψ p).evalEval x y ^ 2 = x₀ := by
        have hΦ := evalEval_Φ W hEq p
        have hsq := evalEval_ψ_sq W hEq p
        have hwp2_ne : (W.ψ p).evalEval x y ^ 2 ≠ 0 := pow_ne_zero 2 hwp_ne
        rw [← hsq] at hΦ_eq
        field_simp [hwp2_ne]
        linear_combination hΦ + hΦ_eq
      have hpP_x : ∃ (yp : Ω) (hnsp : W.Nonsingular x₀ yp),
          p • P = WeierstrassCurve.Affine.Point.some x₀ yp hnsp := by
        by_cases hall : ∀ i : ℕ, 1 ≤ i → i ≤ p → (W.ψ i).evalEval x y ≠ 0
        · obtain ⟨xp, yp, hnsp, hPp, hxp, _⟩ := nsmul_coords W hns p hp.one_le hall
          have hxp0 : xp = x₀ := by rw [hxp]; exact hx0_formula
          subst hxp0
          exact ⟨yp, hnsp, hPp⟩
        · push Not at hall
          classical
          have hex : ∃ k : ℕ, 1 ≤ k ∧ (W.ψ k).evalEval x y = 0 := by
            obtain ⟨i, hi1, _, hwi⟩ := hall
            exact ⟨i, hi1, hwi⟩
          let d := Nat.find hex
          have hd_spec : 1 ≤ d ∧ (W.ψ d).evalEval x y = 0 := Nat.find_spec hex
          have hd2 : 2 ≤ d := by
            by_contra hlt
            have hd1 : d = 1 := by omega
            rw [hd1] at hd_spec
            simp at hd_spec
          have hmin : ∀ k : ℕ, 1 ≤ k → k < d → (W.ψ k).evalEval x y ≠ 0 := by
            intro k hk1 hkd hwk
            exact Nat.find_min hex hkd ⟨hk1, hwk⟩
          obtain ⟨hdP, _, hdiv⟩ := first_zero_props W hns hd2 hd_spec.2 hmin
          have hndvd : ¬ d ∣ p := fun hdvd => hwp_ne ((hdiv p).mpr hdvd)
          let r := p % d
          let q := p / d
          have hr_pos : 1 ≤ r := by
            have : r ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
            omega
          have hr_lt : r < d := Nat.mod_lt p (by omega)
          have hp_eq : p • P = r • P := by
            have hdiv_eq : d * q + r = p := Nat.div_add_mod p d
            calc p • P = (d * q + r) • P := by rw [hdiv_eq]
              _ = (d * q) • P + r • P := add_nsmul P (d * q) r
              _ = q • (d • P) + r • P := by rw [mul_nsmul]
              _ = q • (0 : W.Point) + r • P := by rw [hdP]
              _ = r • P := by rw [smul_zero, zero_add]
          obtain ⟨xr, yr, hnsr, hPr, hxr, _⟩ :=
            nsmul_coords W hns r hr_pos (fun i hi1 hi2 => hmin i hi1 (by omega))
          have hwr_ne : (W.ψ r).evalEval x y ≠ 0 := hmin r hr_pos hr_lt
          have hward_pr := evalEval_ψ_ward W hEq (p : ℤ) (r : ℤ)
          have hsub_eq : (p : ℤ) - (r : ℤ) = ((d * q : ℕ) : ℤ) := by
            have hdiv_eq : d * q + r = p := Nat.div_add_mod p d
            omega
          have hw_sub0 : (W.ψ ((p : ℤ) - (r : ℤ))).evalEval x y = 0 := by
            rw [hsub_eq]
            exact (hdiv (d * q)).mpr ⟨q, rfl⟩
          rw [hw_sub0, mul_zero] at hward_pr
          have hxr0 : xr = x₀ := by
            rw [hxr, ← hx0_formula]
            have hwp2_ne : (W.ψ p).evalEval x y ^ 2 ≠ 0 := pow_ne_zero 2 hwp_ne
            have hwr2_ne : (W.ψ r).evalEval x y ^ 2 ≠ 0 := pow_ne_zero 2 hwr_ne
            field_simp [hwp2_ne, hwr2_ne]
            linear_combination -hward_pr
          subst hxr0
          exact ⟨yr, hnsr, by rw [hp_eq, hPr]⟩
      obtain ⟨yp, hnsp, hPp⟩ := hpP_x
      rcases eq_or_eq_neg_of_eq_x W (h₁ := hnsp) (h₂ := h₀) with heq | hneg
      · refine ⟨P, ?_⟩
        dsimp only
        rw [hPp, heq]
      · refine ⟨-P, ?_⟩
        dsimp only
        rw [smul_neg, hPp, hneg, neg_neg]
  · -- Finiteness of p-torsion
    classical
    have hΨ_ne : W.ΨSq p ≠ 0 := W.ΨSq_ne_zero (by exact_mod_cast hp.ne_zero)
    let S : Finset Ω := (W.ΨSq p).roots.toFinset
    let f : {P : W.Point // p • P = 0} → Option {x : Ω // x ∈ S} := fun ⟨P, hP⟩ =>
      match P, hP with
      | WeierstrassCurve.Affine.Point.zero, _ => none
      | WeierstrassCurve.Affine.Point.some x y hns, hP =>
        some ⟨x, Multiset.mem_toFinset.mpr ((mem_roots hΨ_ne).mpr (by
          simpa [Polynomial.IsRoot.def] using
            (prime_torsion_iff_eval_ΨSq W hns hp).mp hP))⟩
    have hfib : ∀ opt : Option {x : Ω // x ∈ S},
        Finite {q : {P : W.Point // p • P = 0} // f q = opt} := by
      intro opt
      cases opt with
      | none =>
        have : Subsingleton {q : {P : W.Point // p • P = 0} // f q = none} :=
          ⟨fun ⟨⟨P₁, hP₁⟩, hf₁⟩ ⟨⟨P₂, hP₂⟩, hf₂⟩ => by
            cases P₁ with
            | zero =>
              cases P₂ with
              | zero => rfl
              | some x₂ y₂ h₂ => simp [f] at hf₂
            | some x₁ y₁ h₁ => simp [f] at hf₁⟩
        exact Finite.of_subsingleton
      | some xS =>
        by_cases hne : Nonempty {q : {P : W.Point // p • P = 0} // f q = some xS}
        · obtain ⟨⟨⟨P₀, hP₀⟩, hf₀⟩⟩ := hne
          have hsub : ∀ q : {q : {P : W.Point // p • P = 0} // f q = some xS},
              q.1.1 = P₀ ∨ q.1.1 = -P₀ := by
            rintro ⟨⟨P, hP⟩, hfP⟩
            cases P₀ with
            | zero => simp [f] at hf₀
            | some x₀ y₀ h₀ =>
              cases P with
              | zero => simp [f] at hfP
              | some x y h =>
                simp only [f, Option.some.injEq] at hf₀ hfP
                have hx : x = x₀ := congr_arg Subtype.val (hfP.trans hf₀.symm)
                subst hx
                exact eq_or_eq_neg_of_eq_x W (h₁ := h) (h₂ := h₀)
          let g : {q : {P : W.Point // p • P = 0} // f q = some xS} → Bool :=
            fun q => decide (q.1.1 = P₀)
          refine Finite.of_injective g ?_
          intro q₁ q₂ hg
          apply Subtype.ext
          apply Subtype.ext
          rcases hsub q₁ with h1 | h1 <;> rcases hsub q₂ with h2 | h2
          · exact h1.trans h2.symm
          · simp only [g, h1, decide_true] at hg
            have : q₂.1.1 = P₀ := of_decide_eq_true hg.symm
            exact h1.trans this.symm
          · simp only [g, h2, decide_true] at hg
            have : q₁.1.1 = P₀ := of_decide_eq_true hg
            exact this.trans h2.symm
          · exact h1.trans h2.symm
        · rw [not_nonempty_iff] at hne
          infer_instance
    exact Finite.of_equiv (Σ opt : Option {x : Ω // x ∈ S},
      {q : {P : W.Point // p • P = 0} // f q = opt}) (Equiv.sigmaFiberEquiv f)

end MainProof

end B6R1H1

open scoped Classical in
theorem target_H1 :
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
      Function.Surjective (fun P : WeierstrassCurve.Affine.Point (E⁄(AlgebraicClosure ℚ)) ↦ p • P) ∧
      Finite {P : WeierstrassCurve.Affine.Point (E⁄(AlgebraicClosure ℚ)) // p • P = 0} := by
  intro E _ p hp
  have : (E⁄(AlgebraicClosure ℚ)).IsElliptic :=
    ⟨by
      change IsUnit (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).Δ
      rw [WeierstrassCurve.map_Δ]
      exact E.isUnit_Δ.map (algebraMap ℚ (AlgebraicClosure ℚ))⟩
  exact B6R1H1.prime_surj_and_finite_torsion (E⁄(AlgebraicClosure ℚ)) p hp

end OMA_B6_H1


open scoped Classical in
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro E _ p hp
  obtain ⟨-, hfin⟩ := OMA_B6_H1.target_H1 E p hp
  exact hfin
