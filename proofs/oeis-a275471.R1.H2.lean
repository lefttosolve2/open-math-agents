import OMAReductions.R_oeis_a275471_R1

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
The Legendre three-square theorem below is adapted from ATLAS, commit
bbef716f89863df0205ca6a4cbb8512e5c894d09, file
MathlibExt/NumberTheory/QuadraticForms/LegendreThreeSquare.lean.
The only changes to the imported proof are integration into this proof file,
and any compatibility adjustments for the pinned mathlib version.
Source: https://github.com/Deicyde/atlas-lean/blob/bbef716f89863df0205ca6a4cbb8512e5c894d09/MathlibExt/NumberTheory/QuadraticForms/LegendreThreeSquare.lean
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
namespace Nat

/-- Divisibility step of Ankeny's proof: a small nonzero lattice value divisible
by both `m` and `k` (which are coprime since `m ∣ k + 1`) and below `2 * m * k`
must equal `m * k`. -/
private theorem al {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (fa : m ∣ k + 1) {b : ℤ} (hb : (k : ℤ) ∣ b ^ 2 + (m : ℤ))
    {R X T : ℤ} (fb : ¬ (R = 0 ∧ X = 0 ∧ T = 0))
    (fc : (m : ℤ) ∣ R - X) (fd : (k : ℤ) ∣ X - b * T)
    (fe : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 < 2 * (m : ℤ) * (k : ℤ)) :
    (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 = (m : ℤ) * (k : ℤ) := by
  have ff : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have fg : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have c0 : (0 : ℤ) ≤ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    positivity
  have c1 : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 ≠ 0 := by
    intro fh
    have e1 : (0 : ℤ) ≤ (k : ℤ) * R ^ 2 := by positivity
    have e2 : (0 : ℤ) ≤ X ^ 2 := by positivity
    have e3 : (0 : ℤ) ≤ (m : ℤ) * T ^ 2 := by positivity
    have g1 : (k : ℤ) * R ^ 2 = 0 := le_antisymm (by linarith) e1
    have g2 : X ^ 2 = 0 := le_antisymm (by linarith) e2
    have g3 : (m : ℤ) * T ^ 2 = 0 := le_antisymm (by linarith) e3
    obtain ⟨hR, hX, hT⟩ : (k : ℤ) * R ^ 2 = 0 ∧ X ^ 2 = 0 ∧ (m : ℤ) * T ^ 2 = 0 :=
      ⟨g1, g2, g3⟩
    have fi : R = 0 := by
      by_contra hR
      have be : (0 : ℤ) < (k : ℤ) * R ^ 2 :=
        mul_pos fg (sq_pos_of_ne_zero hR)
      linarith
    have fj : X = 0 := by
      by_contra hX
      have c2 : (0 : ℤ) < X ^ 2 := sq_pos_of_ne_zero hX
      linarith
    have fk : T = 0 := by
      by_contra hT
      have be : (0 : ℤ) < (m : ℤ) * T ^ 2 :=
        mul_pos ff (sq_pos_of_ne_zero hT)
      linarith
    exact fb ⟨fi, fj, fk⟩
  have bf : (0 : ℤ) < (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 :=
    lt_of_le_of_ne c0 (Ne.symm c1)
  -- `k` divides the value, via `X ≡ b * T`.
  have hX : b * T ≡ X [ZMOD (k : ℤ)] := Int.modEq_iff_dvd.mpr fd
  have fl : (k : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    have e1 : (b * T) ^ 2 ≡ X ^ 2 [ZMOD (k : ℤ)] := hX.pow 2
    have e2 : (b * T) ^ 2 + (m : ℤ) * T ^ 2 ≡ X ^ 2 + (m : ℤ) * T ^ 2
        [ZMOD (k : ℤ)] := e1.add_right _
    have fm : (b * T) ^ 2 + (m : ℤ) * T ^ 2 = (b ^ 2 + (m : ℤ)) * T ^ 2 := by
      ring
    rw [fm] at e2
    have bg : (b ^ 2 + (m : ℤ)) * T ^ 2 ≡ 0 [ZMOD (k : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hb _)
    have c3 : X ^ 2 + (m : ℤ) * T ^ 2 ≡ 0 [ZMOD (k : ℤ)] := e2.symm.trans bg
    have c4 : (k : ℤ) ∣ X ^ 2 + (m : ℤ) * T ^ 2 := by
      have h := c3.dvd
      rwa [zero_sub, dvd_neg] at h
    have h1 : (k : ℤ) ∣ (k : ℤ) * R ^ 2 := dvd_mul_right _ _
    have h := h1.add c4
    rwa [← add_assoc] at h
  -- `m` divides the value, via `R ≡ X` and `k + 1 ≡ 0`.
  have hR : X ≡ R [ZMOD (m : ℤ)] := Int.modEq_iff_dvd.mpr fc
  have fn : (m : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    have e1 : (k : ℤ) * X ^ 2 ≡ (k : ℤ) * R ^ 2 [ZMOD (m : ℤ)] :=
      (Int.ModEq.refl _).mul (hR.pow 2)
    have c5 : (k : ℤ) * X ^ 2 + X ^ 2 ≡ (k : ℤ) * R ^ 2 + X ^ 2
        [ZMOD (m : ℤ)] := e1.add (Int.ModEq.refl _)
    have bh : (k : ℤ) * X ^ 2 + X ^ 2 = ((k : ℤ) + 1) * X ^ 2 := by ring
    rw [bh] at c5
    have fo : ((k : ℤ) + 1) * X ^ 2 ≡ 0 [ZMOD (m : ℤ)] := by
      have bi : (m : ℤ) ∣ ((k : ℤ) + 1) := by exact_mod_cast fa
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left bi _)
    have c3 : (k : ℤ) * R ^ 2 + X ^ 2 ≡ 0 [ZMOD (m : ℤ)] :=
      c5.symm.trans fo
    have c4 : (m : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 := by
      have h := c3.dvd
      rwa [zero_sub, dvd_neg] at h
    have h2 : (m : ℤ) ∣ (m : ℤ) * T ^ 2 := dvd_mul_right _ _
    exact c4.add h2
  -- `(m : ℤ)` and `(k : ℤ)` are coprime since `m ∣ k + 1`, so their product
  -- divides the value.
  have c6 : IsCoprime (m : ℤ) (k : ℤ) := by
    obtain ⟨t, ht⟩ := fa
    refine ⟨(t : ℤ), -1, ?_⟩
    have h2 : ((k + 1 : ℕ) : ℤ) = ((m * t : ℕ) : ℤ) := by exact_mod_cast ht
    push_cast at h2
    linear_combination -h2
  have c7 : (m : ℤ) * (k : ℤ)
      ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := c6.mul_dvd fn fl
  have c8 : (0 : ℤ) < (m : ℤ) * (k : ℤ) := mul_pos ff fg
  obtain ⟨j, hj⟩ := c7
  have bj : 0 < j := by
    by_contra h
    push Not at h
    have fp : (m : ℤ) * (k : ℤ) * j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt c8) h
    linarith
  have c9 : j < 2 := by
    by_contra h
    push Not at h
    have fp : 2 * ((m : ℤ) * (k : ℤ)) ≤ (m : ℤ) * (k : ℤ) * j := by
      calc 2 * ((m : ℤ) * (k : ℤ)) = ((m : ℤ) * (k : ℤ)) * 2 := by ring
        _ ≤ ((m : ℤ) * (k : ℤ)) * j :=
          mul_le_mul_of_nonneg_left h (le_of_lt c8)
    linarith
  have fq : j = 1 := by omega
  rw [fq, mul_one] at hj
  exact hj

/-- Valuation step: if `-d` is not a square in `ZMod p`, then every value of
`X ^ 2 + d * T ^ 2` has even `p`-adic valuation. -/
private theorem ab {p : ℕ} [Fact p.Prime]
    {d : ℤ} (hd : ¬ IsSquare (-(d : ZMod p))) (X T : ℤ) :
    Even (padicValInt p (X ^ 2 + d * T ^ 2)) := by
  have fr : 1 < p := (Fact.out : p.Prime).one_lt
  have fs : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have key : ∀ N : ℕ, ∀ X T : ℤ, X.natAbs + T.natAbs = N →
      Even (padicValInt p (X ^ 2 + d * T ^ 2)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro X T ft
      by_cases h0 : X ^ 2 + d * T ^ 2 = 0
      · rw [h0, padicValInt.zero]
        exact ⟨0, rfl⟩
      by_cases c4 : (p : ℤ) ∣ X ^ 2 + d * T ^ 2
      · have hT : (p : ℤ) ∣ T := by
          by_contra hT
          have fu : (T : ZMod p) ≠ 0 := fun hz =>
            hT ((ZMod.intCast_zmod_eq_zero_iff_dvd T p).mp hz)
          have bi : (X : ZMod p) ^ 2 + (d : ZMod p) * (T : ZMod p) ^ 2 = 0 := by
            have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr c4
            push_cast at h
            exact h
          set x : ZMod p := (X : ZMod p) with hx
          set t : ZMod p := (T : ZMod p) with ht
          set δ : ZMod p := (d : ZMod p) with hδ
          have fv : x ^ 2 = -(δ * t ^ 2) := by linear_combination bi
          have e2 : (t⁻¹) ^ 2 * t ^ 2 = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ fu, one_pow]
          have e3 : -(δ * t ^ 2) * (t⁻¹) ^ 2 = -δ := by
            have e4 : -(δ * t ^ 2) * (t⁻¹) ^ 2 = -δ * ((t⁻¹) ^ 2 * t ^ 2) := by
              ring
            rw [e4, e2, mul_one]
          have fw : -(δ) = (x * t⁻¹) * (x * t⁻¹) := by
            have e : (x * t⁻¹) * (x * t⁻¹) = x ^ 2 * (t⁻¹) ^ 2 := by ring
            rw [e, fv, e3]
          exact hd ⟨x * t⁻¹, fw⟩
        have fx : (p : ℤ) ∣ d * T ^ 2 :=
          dvd_mul_of_dvd_right (dvd_pow hT two_ne_zero) _
        have fy : (p : ℤ) ∣ X ^ 2 := (dvd_add_left fx).mp c4
        have hX : (p : ℤ) ∣ X := fs.dvd_of_dvd_pow fy
        obtain ⟨X', fz⟩ := hX
        obtain ⟨T', f0⟩ := hT
        have ar : X ^ 2 + d * T ^ 2
            = (p : ℤ) ^ 2 * (X' ^ 2 + d * T' ^ 2) := by
          rw [fz, f0]
          ring
        have da : X' ^ 2 + d * T' ^ 2 ≠ 0 := by
          intro db
          apply h0
          rw [ar, db, mul_zero]
        have f1 : padicValInt p ((p : ℤ) ^ 2) = 2 := by
          have h1 : (p : ℤ) ^ 2 = (p : ℤ) * (p : ℤ) := by ring
          have f2 : (p : ℤ) ≠ 0 := by
            have := fr
            omega
          rw [h1, padicValInt.mul f2 f2, padicValInt.self fr]
        have dc : padicValInt p (X ^ 2 + d * T ^ 2)
            = 2 + padicValInt p (X' ^ 2 + d * T' ^ 2) := by
          rw [ar, padicValInt.mul (by positivity) da, f1]
        have eX : X.natAbs = p * X'.natAbs := by
          rw [fz, Int.natAbs_mul, Int.natAbs_natCast]
        have eT : T.natAbs = p * T'.natAbs := by
          rw [f0, Int.natAbs_mul, Int.natAbs_natCast]
        have dd : X'.natAbs ≤ X.natAbs := by
          rw [eX]
          exact le_mul_of_one_le_left (Nat.zero_le _) fr.le
        have de : T'.natAbs ≤ T.natAbs := by
          rw [eT]
          exact le_mul_of_one_le_left (Nat.zero_le _) fr.le
        have bk : X ≠ 0 ∨ T ≠ 0 := by
          by_contra db
          push Not at db
          apply h0
          rw [db.1, db.2]
          simp
        have df : X'.natAbs + T'.natAbs < N := by
          have dg : X ≠ 0 → X'.natAbs < X.natAbs := by
            intro dh
            have bl : X' ≠ 0 := by
              intro db
              apply dh
              rw [fz, db, mul_zero]
            rw [eX]
            have c2 : 0 < X'.natAbs := Int.natAbs_pos.mpr bl
            calc X'.natAbs = 1 * X'.natAbs := (one_mul _).symm
              _ < p * X'.natAbs := by
                rw [one_mul]
                exact lt_mul_of_one_lt_left c2 fr
          have di : T ≠ 0 → T'.natAbs < T.natAbs := by
            intro dj
            have bm : T' ≠ 0 := by
              intro db
              apply dj
              rw [f0, db, mul_zero]
            rw [eT]
            have c2 : 0 < T'.natAbs := Int.natAbs_pos.mpr bm
            calc T'.natAbs = 1 * T'.natAbs := (one_mul _).symm
              _ < p * T'.natAbs := by
                rw [one_mul]
                exact lt_mul_of_one_lt_left c2 fr
          rcases bk with dh | dj
          · have := dg dh
            omega
          · have := di dj
            omega
        have ihE := ih _ df X' T' rfl
        rw [dc]
        obtain ⟨r, hr⟩ := ihE
        exact ⟨r + 1, by omega⟩
      · rw [padicValInt.eq_zero_of_not_dvd c4]
        exact ⟨0, rfl⟩
  exact key _ X T rfl

/-- Two-square step: from `m = R ^ 2 + N` and `k * N = X ^ 2 + m * T ^ 2`,
with `m` squarefree and no prime factor of `k` congruent to `3 mod 4`,
conclude `N` is a sum of two natural squares. -/
private theorem aj {m k : ℕ} (hm : Squarefree m)
    (hk : 0 < k) (fa : m ∣ k + 1)
    (f3 : ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3)
    {R X T : ℤ} {N : ℕ} (f4 : (m : ℤ) = R ^ 2 + (N : ℤ))
    (dk : (k : ℤ) * (N : ℤ) = X ^ 2 + (m : ℤ) * T ^ 2) :
    ∃ a c : ℕ, N = a ^ 2 + c ^ 2 := by
  by_cases f5 : N = 0
  · subst f5
    exact ⟨0, 0, by simp⟩
  rw [Nat.eq_sq_add_sq_iff]
  intro q hq f6
  have as : q.Prime := Nat.prime_of_mem_primeFactors hq
  have ax : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨as⟩
  have dl : _root_.Prime (q : ℤ) := Nat.prime_iff_prime_int.mp as
  have f7 : (q : ℤ) ∣ (N : ℤ) := by exact_mod_cast ax
  have f8 : (q : ℤ) ≠ 0 := by exact_mod_cast as.ne_zero
  by_cases f9 : (q : ℤ) ∣ (m : ℤ)
  · -- Case `q ∣ m`: derive a contradiction from `-1` being a square mod `q`.
    have dm : q ∣ m := Int.natCast_dvd_natCast.mp f9
    have dn : q ∣ k + 1 := dvd_trans dm fa
    rcases dm with ⟨m₁, hm₁⟩
    have dp : ¬ q ∣ m₁ := by
      intro hd
      obtain ⟨t, ht⟩ := hd
      have ga : q * q ∣ m := ⟨t, by rw [hm₁, ht]; ring⟩
      exact (Nat.squarefree_iff_prime_squarefree.mp hm) q as ga
    have gb : (q : ℤ) ∣ R ^ 2 := by
      have e : R ^ 2 = (m : ℤ) - (N : ℤ) := by omega
      rw [e]
      obtain ⟨a, ha⟩ := f9
      obtain ⟨b, hb⟩ := f7
      exact ⟨a - b, by linear_combination ha - hb⟩
    have hR : (q : ℤ) ∣ R := dl.dvd_of_dvd_pow gb
    have fy : (q : ℤ) ∣ X ^ 2 := by
      have e : X ^ 2 = (k : ℤ) * (N : ℤ) - (m : ℤ) * T ^ 2 := by omega
      rw [e]
      obtain ⟨a, ha⟩ := dvd_mul_of_dvd_right f7 ((k : ℤ))
      obtain ⟨b, hb⟩ := dvd_mul_of_dvd_right f9 (T ^ 2)
      exact ⟨a - b, by linear_combination ha - hb⟩
    have hX : (q : ℤ) ∣ X := dl.dvd_of_dvd_pow fy
    obtain ⟨R₁, hR₁⟩ := hR
    obtain ⟨X₁, hX₁⟩ := hX
    obtain ⟨N₁, hN₁⟩ := ax
    have dq : (k : ℤ) * (N₁ : ℤ) = (q : ℤ) * X₁ ^ 2 + (m₁ : ℤ) * T ^ 2 := by
      have h := dk
      rw [hN₁, hm₁, hX₁] at h
      push_cast at h
      have h2 : ((k : ℤ) * (N₁ : ℤ)) * (q : ℤ)
          = ((q : ℤ) * X₁ ^ 2 + (m₁ : ℤ) * T ^ 2) * (q : ℤ) := by
        linear_combination h
      exact mul_right_cancel₀ f8 h2
    have gc : (N₁ : ℤ) = (m₁ : ℤ) - (q : ℤ) * R₁ ^ 2 := by
      have h := f4
      rw [hN₁, hm₁, hR₁] at h
      push_cast at h
      have dr : ((m₁ : ℤ) - (N₁ : ℤ)) * (q : ℤ)
          = ((q : ℤ) * R₁ ^ 2) * (q : ℤ) := by
        linear_combination h
      have bn := mul_right_cancel₀ f8 dr
      omega
    have bo : (k : ZMod q) * ((N₁ : ℕ) : ZMod q)
        = ((m₁ : ℕ) : ZMod q) * (T : ZMod q) ^ 2 := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) dq
      simpa using h
    have ds : ((N₁ : ℕ) : ZMod q) = ((m₁ : ℕ) : ZMod q) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) gc
      simpa using h
    rw [ds] at bo
    have dt : ((m₁ : ℕ) : ZMod q) ≠ 0 := by
      intro hz
      apply dp
      have gd : ((((m₁ : ℕ)) : ℤ) : ZMod q) = 0 := by exact_mod_cast hz
      have c4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp gd
      exact Int.natCast_dvd_natCast.mp c4
    have ge : (k : ZMod q) = (T : ZMod q) ^ 2 := by
      have h := bo
      rw [mul_comm ((m₁ : ℕ) : ZMod q) _] at h
      exact mul_right_cancel₀ dt h
    have gf : ((k : ℕ) : ZMod q) = -1 := by
      have c4 : (q : ℤ) ∣ ((k : ℕ) : ℤ) + 1 := by exact_mod_cast dn
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr c4
      have gg : ((k : ℕ) : ZMod q) + 1 = 0 := by
        simpa using hz
      linear_combination gg
    have du : IsSquare (-1 : ZMod q) := ⟨(T : ZMod q), by rw [← gf, ge, pow_two]⟩
    exact absurd f6 (ZMod.exists_sq_eq_neg_one_iff.mp du)
  · -- Case `¬ q ∣ m`: the valuation of `N` is even.
    have dv : ¬ q ∣ m := fun hd => f9 (by exact_mod_cast hd)
    have gh : ¬ q ∣ k := fun hd => (f3 q as hd) f6
    have gi : ((N : ℕ) : ZMod q) = 0 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr f7
      exact_mod_cast h
    have dw : ((m : ℕ) : ZMod q) = (R : ZMod q) ^ 2 + ((N : ℕ) : ZMod q) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) f4
      simpa using h
    have bp : ¬ IsSquare (-((((m : ℕ)) : ℤ) : ZMod q)) := by
      intro hs
      have gj : (R : ZMod q) ≠ 0 := by
        intro hz
        apply dv
        have h : ((m : ℕ) : ZMod q) = 0 := by
          rw [dw, hz, gi]
          simp
        have h' : ((((m : ℕ)) : ℤ) : ZMod q) = 0 := by exact_mod_cast h
        have c4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
        exact Int.natCast_dvd_natCast.mp c4
      obtain ⟨s, hs⟩ := hs
      have dx : (R : ZMod q) ^ 2 = ((((m : ℕ)) : ℤ) : ZMod q) := by
        have h := dw
        rw [gi, add_zero] at h
        exact_mod_cast h.symm
      have dy : (-1 : ZMod q)
          = (s * (R : ZMod q)⁻¹) * (s * (R : ZMod q)⁻¹) := by
        have eR : (R : ZMod q) * (R : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ gj
        have e : (s * (R : ZMod q)⁻¹) * (s * (R : ZMod q)⁻¹)
            = (s * s) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) := by ring
        have e3 : ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2 = 1 := by
          have e4 : ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2
              = ((R : ZMod q) * (R : ZMod q)⁻¹) ^ 2 := by ring
          rw [e4, eR, one_pow]
        have e6 : -((R : ZMod q) ^ 2) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹)
            = -1 := by
          have e7 : -((R : ZMod q) ^ 2) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹)
              = -(((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2) := by
            ring
          rw [e7, e3]
        rw [e, ← hs, ← dx]
        exact e6.symm
      exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨_, dy⟩) f6
    have dz : padicValInt q ((k : ℤ) * (N : ℤ))
        = padicValNat q k + padicValNat q N := by
      have gk : (k : ℤ) ≠ 0 := by
        have := hk
        omega
      have d0 : (N : ℤ) ≠ 0 := by
        have := f5
        omega
      rw [padicValInt.mul gk d0, padicValInt.of_nat, padicValInt.of_nat]
    have bq := ab (p := q) bp X T
    rw [← dk, dz, padicValNat.eq_zero_of_not_dvd gh, zero_add] at bq
    exact bq

/-- Jacobi step, case `m ≡ 1 (mod 4)`: `-m` is a nonzero square in `ZMod q`. -/
private theorem ae {q m : ℕ} [Fact q.Prime]
    (hq : q % 4 = 1) (hm : m % 4 = 1) (c4 : m ∣ q + 1) :
    IsSquare (-((m : ℕ) : ZMod q)) ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have as : q.Prime := Fact.out
  have br : Odd q := Nat.odd_iff.mpr (by omega)
  have bs : Odd m := Nat.odd_iff.mpr (by omega)
  have gl := as.two_le
  -- `q` does not divide `m`.
  have d1 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have bt : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have bu : q ∣ m := Int.natCast_dvd_natCast.mp bt
    obtain ⟨s, hs⟩ := c4
    rcases bu with ⟨t, ht⟩
    have d2 : q ∣ q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have bv : (q : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast d2
    have d3 : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := bv
      exact ⟨a - 1, by linear_combination ha⟩
    have gm : q ∣ 1 := Int.natCast_dvd_natCast.mp d3
    have fp := Nat.le_of_dvd (by norm_num : 0 < 1) gm
    omega
  -- `q ≡ -1 (mod m)` as integers.
  have d4 : (q : ℤ) % ((m : ℕ) : ℤ) = (-1 : ℤ) % ((m : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have bi : ((m : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast c4
    have h0 : ((q : ℤ) + 1) % ((m : ℕ) : ℤ) = 0 := Int.emod_eq_zero_of_dvd bi
    have gn : (q : ℤ) - (-1) = (q : ℤ) + 1 := by ring
    rw [gn]
    exact h0
  have bw : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq
  have bx : ZMod.χ₄ (↑m : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hm
  have d5 : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.neg _ br, bw, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four hm br,
      jacobiSym.mod_left' d4, jacobiSym.at_neg_one bs, bx]
  have d6 : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply d1
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have fw : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q d6).mp d5
    simpa using h
  exact ⟨fw, by simpa using d1⟩

/-- Jacobi step, case `m ≡ 3 (mod 8)`: `-m` is a nonzero square in `ZMod q`. -/
private theorem ac {q m : ℕ} [Fact q.Prime]
    (hq : q % 4 = 1) (hm : m % 8 = 3) (c4 : m ∣ 2 * q + 1) :
    IsSquare (-((m : ℕ) : ZMod q)) ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have as : q.Prime := Fact.out
  have br : Odd q := Nat.odd_iff.mpr (by omega)
  have bs : Odd m := Nat.odd_iff.mpr (by omega)
  have gl := as.two_le
  -- `q` does not divide `m`.
  have d1 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have bt : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have bu : q ∣ m := Int.natCast_dvd_natCast.mp bt
    obtain ⟨s, hs⟩ := c4
    rcases bu with ⟨t, ht⟩
    have d2 : q ∣ 2 * q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have bv : (q : ℤ) ∣ 2 * (q : ℤ) + 1 := by exact_mod_cast d2
    have d3 : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := bv
      exact ⟨a - 2, by linear_combination ha⟩
    have gm : q ∣ 1 := Int.natCast_dvd_natCast.mp d3
    have fp := Nat.le_of_dvd (by norm_num : 0 < 1) gm
    omega
  -- `-2 * q ≡ 1 (mod m)` as integers.
  have bz : (-2 * (q : ℤ)) % ((m : ℕ) : ℤ) = (1 : ℤ) % ((m : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have b0 : ((m : ℕ) : ℤ) ∣ (-2 * (q : ℤ)) - 1 := by
      have bi : ((m : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 := by exact_mod_cast c4
      obtain ⟨a, ha⟩ := bi
      exact ⟨-a, by linear_combination -ha⟩
    exact Int.emod_eq_zero_of_dvd b0
  have bw : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq
  have b1 : ZMod.χ₈' (↑m : ZMod 8) = 1 := by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight, if_neg (by omega : ¬ m % 2 = 0),
      if_pos (Or.inr hm)]
  have go : jacobiSym ((q : ℤ)) m = 1 := by
    have d7 : jacobiSym (-2 * (q : ℤ)) m = 1 := by
      rw [jacobiSym.mod_left' bz, jacobiSym.one_left]
    have ay := jacobiSym.mul_left (-2 : ℤ) ((q : ℤ)) m
    have b2 : jacobiSym (-2 : ℤ) m = 1 := by
      rw [jacobiSym.at_neg_two bs]
      exact b1
    rw [ay, b2, one_mul] at d7
    exact d7
  have d5 : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.neg _ br, bw, one_mul,
      (jacobiSym.quadratic_reciprocity_one_mod_four hq bs).symm, go]
  have d6 : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply d1
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have fw : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q d6).mp d5
    simpa using h
  exact ⟨fw, by simpa using d1⟩

/-- Jacobi step, case `m ≡ 2 (mod 4)`: then `q ≡ 1 (mod 4)` and `-m` is a
nonzero square in `ZMod q`. Here `m = 2 * m'` with `m'` odd. -/
private theorem af {q m : ℕ} [Fact q.Prime]
    (hm : m % 4 = 2) (c4 : m ∣ q + 1) (gp : q % 8 = (m - 1) % 8) :
    q % 4 = 1 ∧ IsSquare (-((m : ℕ) : ZMod q))
      ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have as : q.Prime := Fact.out
  have f6 : q % 4 = 1 := by omega
  have br : Odd q := Nat.odd_iff.mpr (by omega)
  have az : Even m := Nat.even_iff.mpr (by omega)
  obtain ⟨m', gq⟩ := az
  have gr : m = 2 * m' := by omega
  have a0 : Odd m' := by
    rw [Nat.odd_iff]
    omega
  have gl := as.two_le
  -- `q` does not divide `m`.
  have d1 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have bt : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have bu : q ∣ m := Int.natCast_dvd_natCast.mp bt
    obtain ⟨s, hs⟩ := c4
    rcases bu with ⟨t, ht⟩
    have d2 : q ∣ q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have bv : (q : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast d2
    have d3 : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := bv
      exact ⟨a - 1, by linear_combination ha⟩
    have gm : q ∣ 1 := Int.natCast_dvd_natCast.mp d3
    have fp := Nat.le_of_dvd (by norm_num : 0 < 1) gm
    omega
  have ff : ((m : ℕ) : ℤ) = 2 * ((m' : ℕ) : ℤ) := by exact_mod_cast gr
  -- `q ≡ -1 (mod m')` as integers.
  have b3 : (q : ℤ) % ((m' : ℕ) : ℤ) = (-1 : ℤ) % ((m' : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have b4 : m' ∣ q + 1 :=
      dvd_trans ⟨2, by rw [gr]; ring⟩ c4
    have bi : ((m' : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast b4
    have h0 : ((q : ℤ) + 1) % ((m' : ℕ) : ℤ) = 0 := Int.emod_eq_zero_of_dvd bi
    have gn : (q : ℤ) - (-1) = (q : ℤ) + 1 := by ring
    rw [gn]
    exact h0
  have e1 : (-((m : ℕ) : ℤ)) = -(2 * ((m' : ℕ) : ℤ)) := by rw [ff]
  have bw : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four f6
  have d5 : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, e1, jacobiSym.neg _ br,
      jacobiSym.mul_left, jacobiSym.at_two br,
      (jacobiSym.quadratic_reciprocity_one_mod_four f6 a0).symm,
      jacobiSym.mod_left' b3, jacobiSym.at_neg_one a0]
    have h2 : m' % 2 = 1 := Nat.odd_iff.mp a0
    have d8 : m' % 4 = 1 ∨ m' % 4 = 3 := by omega
    rcases d8 with h1 | h3
    · have e41 : ZMod.χ₄ (↑q : ZMod 4) = 1 := bw
      have e81 : ZMod.χ₈ (↑q : ZMod 8) = 1 := by
        have d9 : q % 8 = 1 := by omega
        rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega : ¬ q % 2 = 0),
          if_pos (by omega : q % 8 = 1 ∨ q % 8 = 7)]
      have e4m : ZMod.χ₄ (↑m' : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four h1
      rw [e41, e81, e4m]
      norm_num
    · have e41 : ZMod.χ₄ (↑q : ZMod 4) = 1 := bw
      have e85 : ZMod.χ₈ (↑q : ZMod 8) = -1 := by
        have ea : q % 8 = 5 := by omega
        rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega : ¬ q % 2 = 0),
          if_neg (by omega : ¬ (q % 8 = 1 ∨ q % 8 = 7))]
      have e4m : ZMod.χ₄ (↑m' : ZMod 4) = -1 := by
        rw [ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega : ¬ m' % 2 = 0),
          if_neg (by omega : ¬ m' % 4 = 1)]
      rw [e41, e85, e4m]
      norm_num
  have d6 : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply d1
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have fw : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q d6).mp d5
    simpa using h
  exact ⟨f6, fw, by simpa using d1⟩

/-- An odd `a` coprime to `n` is coprime to `4 * n`. -/
private theorem an {a n : ℕ} (eb : Odd a)
    (ec : Nat.Coprime a n) : Nat.Coprime a (4 * n) := by
  have h2 : Nat.Coprime a 2 := by
    obtain ⟨t, ht⟩ := eb
    have ed : IsCoprime (((a : ℕ)) : ℤ) (((2 : ℕ)) : ℤ) := by
      refine ⟨1, -(t : ℤ), ?_⟩
      have gs : ((a : ℕ) : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
      omega
    have h := Int.isCoprime_iff_nat_coprime.mp ed
    simpa using h
  have h4 : Nat.Coprime a 4 := by
    have h := Nat.coprime_mul_iff_right.mpr ⟨h2, h2⟩
    rwa [show (2 : ℕ) * 2 = 4 from rfl] at h
  exact Nat.coprime_mul_iff_right.mpr ⟨h4, ec⟩

/-- Dirichlet helper: a residue `a` coprime to `4 * m` yields a prime
`q ≡ a (mod 4 * m)` exceeding `4 * m`. -/
private theorem am {m a : ℕ} (hm : 0 < m)
    (ec : Nat.Coprime a (4 * m)) :
    ∃ q : ℕ, q.Prime ∧ (4 * m) < q ∧ q % (4 * m) = a % (4 * m) := by
  have fb : NeZero (4 * m) := ⟨by omega⟩
  have b5 : IsUnit ((a : ℕ) : ZMod (4 * m)) :=
    (ZMod.isUnit_iff_coprime a (4 * m)).mpr ec
  obtain ⟨q, ee, as, ef⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * m) b5 (4 * m)
  exact ⟨q, as, ee,
    (ZMod.natCast_eq_natCast_iff' q a (4 * m)).mp ef⟩

/-- From `-m` a square mod `q`, get an integer root `b₀` with `q ∣ b₀ ^ 2 + m`. -/
private theorem ao {q m : ℕ} [NeZero q]
    (fw : IsSquare (-((m : ℕ) : ZMod q))) :
    ∃ b₀ : ℤ, (q : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
  obtain ⟨s, hs⟩ := fw
  refine ⟨((s.val : ℕ) : ℤ), ?_⟩
  have eg : (((s.val : ℕ)) : ZMod q) = s := ZMod.natCast_zmod_val s
  have bi : (s ^ 2 + ((m : ℕ) : ZMod q)) = 0 := by
    rw [pow_two, ← hs, neg_add_cancel]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add, Int.cast_pow, Int.cast_natCast, eg]
  exact bi

/-- The sum-of-squares ball in `Fin 3 → ℝ`: volume, convexity, symmetry,
openness. It is the preimage of the Euclidean ball under `WithLp.toLp`. -/
private theorem ah {r : ℝ} (hr : 0 < r) :
    MeasureTheory.volume {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
        = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)
    ∧ Convex ℝ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
    ∧ (∀ x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2},
      -x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2})
    ∧ IsOpen {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
  have eh : ∀ x : Fin 3 → ℝ,
      (∑ i, (x i) ^ 2 < r ^ 2)
        ↔ WithLp.toLp 2 x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
    intro x
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 x
    change (∑ i, (x i) ^ 2 < r ^ 2) ↔ Dist.dist v 0 < r
    have hd : Dist.dist v 0 = ‖v‖ := _root_.dist_zero_right v
    rw [hd, EuclideanSpace.norm_eq]
    simp only [v, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    rw [Real.sqrt_lt' hr]
  have ei : {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
      = WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
    ext x
    simp only [Set.mem_preimage]
    exact eh x
  have ej : MeasureTheory.volume {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
      = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    rw [ei, (PiLp.volume_preserving_toLp (ι := Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet]
    exact EuclideanSpace.volume_ball_fin_three _ _
  have b6 : Convex ℝ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    rw [ei]
    exact Convex.linear_preimage (convex_ball _ _)
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  have b7 : ∀ x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2},
      -x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    intro x hx
    change ∑ i, ((-x) i) ^ 2 < r ^ 2
    simp only [Pi.neg_apply, neg_sq]
    exact hx
  have b8 : IsOpen {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    rw [ei]
    exact Continuous.isOpen_preimage (PiLp.continuous_toLp 2 _) _ Metric.isOpen_ball
  exact ⟨ej, b6, b7, b8⟩

/-- Minkowski for an ellipsoid in `ℝ³`: a real `3 × 3` matrix with nonzero
determinant sends some nonzero integer vector into the ball of radius `r`,
provided `8 * |det M| < (π * 4 / 3) * r ^ 3`. -/
private theorem ad
    (M : Matrix (Fin 3) (Fin 3) ℝ) (ek : M.det ≠ 0)
    (r : ℝ) (hr : 0 < r)
    (ej : 8 * |M.det| < (Real.pi * 4 / 3) * r ^ 3) :
    ∃ u : Fin 3 → ℤ, u ≠ 0 ∧
      ∑ i, ((M.mulVec (fun i => ((u i : ℤ) : ℝ))) i) ^ 2 < r ^ 2 := by
  obtain ⟨b9, a1, a2, -⟩ := ah hr
  set f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M with hf
  set S : Set (Fin 3 → ℝ) := f ⁻¹' {x | ∑ i, (x i) ^ 2 < r ^ 2} with hS
  have a3 : Convex ℝ S := a1.linear_preimage f
  have a4 : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    have gt : f x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := hx
    have el : f (-x) ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
      rw [map_neg]
      exact a2 _ gt
    exact el
  have ca : LinearMap.det f ≠ 0 := by
    rw [hf, LinearMap.det_toLin']
    exact ek
  have cb : MeasureTheory.volume S = ENNReal.ofReal (|M.det|⁻¹) *
      (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    rw [hS,
      MeasureTheory.Measure.addHaar_preimage_linearMap MeasureTheory.volume ca,
      b9]
    congr 1
    rw [hf, LinearMap.det_toLin', abs_inv]
  have cc : MeasureTheory.volume
      (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico]
    simp
  have c3 : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have cd : 0 < |M.det| := abs_pos.mpr ek
  have em : MeasureTheory.volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < MeasureTheory.volume S := by
    rw [cc, c3, one_mul]
    have h2 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num,
        ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
    rw [h2, cb, ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r ^ 3),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ |M.det|⁻¹),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have dz := mul_lt_mul_of_pos_right ej (inv_pos.mpr cd)
    have en : (8 : ℝ) = 8 * |M.det| * |M.det|⁻¹ := by field_simp
    rw [en]
    linear_combination dz
  have : Countable
      ↥((Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup) :=
    inferInstanceAs
      (Countable ↥(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x, gu, gv⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) MeasureTheory.volume)
      a4 a3 em
  have ce : (↑x : Fin 3 → ℝ) ∈
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) :=
    x.2
  rw [Module.Basis.mem_span_iff_repr_mem] at ce
  choose u hu using ce
  have eo : ∀ n : ℤ, (algebraMap ℤ ℝ) n = (((n : ℤ)) : ℝ) := fun n => by simp
  have gw : ∀ i, (((u i : ℤ)) : ℝ) = (↑x : Fin 3 → ℝ) i := by
    intro i
    have h1 := hu i
    rw [Pi.basisFun_repr, eo] at h1
    exact h1
  refine ⟨u, ?_, ?_⟩
  · intro gx
    apply gu
    have gy : (↑x : Fin 3 → ℝ) = 0 := by
      funext i
      have h1 : u i = 0 := by simp [gx]
      simp only [← gw i, h1, Int.cast_zero, Pi.zero_apply]
    exact Subtype.ext (by simpa using gy)
  · have hM : M.mulVec (fun i => ((u i : ℤ) : ℝ)) = f (↑x : Fin 3 → ℝ) := by
      rw [hf, Matrix.toLin'_apply]
      congr 1
      funext i
      exact gw i
    rw [hM]
    simpa [hS] using gv

/-- Small lattice point step of Ankeny's proof: for `m > 0`, `k > 0` and `b : ℤ`
there are integers `R, X, T`, not all zero, with `m ∣ R - X`, `k ∣ X - b * T`
and `k * R ^ 2 + X ^ 2 + m * T ^ 2 < 2 * m * k`. -/
private theorem ag {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (b : ℤ) :
    ∃ R X T : ℤ, ¬ (R = 0 ∧ X = 0 ∧ T = 0) ∧ (m : ℤ) ∣ R - X ∧ (k : ℤ) ∣ X - b * T ∧
      (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 < 2 * (m : ℤ) * (k : ℤ) := by
  have gz : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have g0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![Real.sqrt (k : ℝ) * (m : ℝ), Real.sqrt (k : ℝ) * (k : ℝ),
        Real.sqrt (k : ℝ) * ((b : ℤ) : ℝ);
       0, (k : ℝ), ((b : ℤ) : ℝ);
       0, 0, Real.sqrt (m : ℝ)] with hM
  set r : ℝ := Real.sqrt (2 * (m : ℝ) * (k : ℝ)) with a5
  have a6 : 0 < r := by
    rw [a5]
    exact Real.sqrt_pos.mpr (by positivity)
  have cf : M.det
      = Real.sqrt (k : ℝ) * (m : ℝ) * ((k : ℝ) * Real.sqrt (m : ℝ)) := by
    rw [Matrix.det_fin_three, hM]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have g4 : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr g0
  have g5 : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr gz
  have au : 0 < M.det := by
    rw [cf]
    positivity
  have ek : M.det ≠ 0 := ne_of_gt au
  have fw : Real.sqrt (k : ℝ) * Real.sqrt (m : ℝ)
      = Real.sqrt ((m : ℝ) * (k : ℝ)) := by
    rw [mul_comm ((m : ℝ)) ((k : ℝ))]
    exact (Real.sqrt_mul g0.le _).symm
  have ep : Real.sqrt (2 * (m : ℝ) * (k : ℝ))
      = Real.sqrt 2 * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
    rw [show 2 * (m : ℝ) * (k : ℝ) = 2 * ((m : ℝ) * (k : ℝ)) by ring,
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)]
  have g6 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)]
    norm_num
  have h8 : (8 : ℝ) < Real.pi * 4 / 3 * 2 * Real.sqrt 2 := by
    have g7 := Real.pi_gt_three
    have h3 : (3 : ℝ) < Real.pi * Real.sqrt 2 := by
      nlinarith [g7, g6, Real.pi_pos,
        Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
    linarith
  have g8 : r ^ 2 = 2 * (m : ℝ) * (k : ℝ) := by
    rw [a5]
    exact Real.sq_sqrt (by positivity)
  have ej : 8 * |M.det| < (Real.pi * 4 / 3) * r ^ 3 := by
    have e1 : |M.det|
        = (m : ℝ) * (k : ℝ) * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
      have e1' : Real.sqrt (k : ℝ) * (m : ℝ) * ((k : ℝ) * Real.sqrt (m : ℝ))
          = (m : ℝ) * (k : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt (m : ℝ)) := by ring
      rw [abs_of_pos au, cf, e1', fw]
    have e2 : r ^ 3
        = 2 * ((m : ℝ) * (k : ℝ))
          * (Real.sqrt 2 * Real.sqrt ((m : ℝ) * (k : ℝ))) := by
      have er3 : r ^ 3 = r ^ 2 * r := by ring
      rw [er3, g8, a5, ep]
      ring
    have hP : (0 : ℝ) < (m : ℝ) * (k : ℝ) * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
      positivity
    have cg := mul_lt_mul_of_pos_left h8 hP
    rw [e1, e2]
    linear_combination cg
  obtain ⟨u, gx, eq⟩ := ad M ek r a6 ej
  set T : ℤ := u 2 with hT
  set X : ℤ := (k : ℤ) * u 1 + b * u 2 with hX
  set R : ℤ := (m : ℤ) * u 0 + X with hR
  have e0 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 0
      = Real.sqrt (k : ℝ) * ((R : ℤ) : ℝ) := by
    rw [hR, hX]
    push_cast
    rw [hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have e1 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 1 = ((X : ℤ) : ℝ) := by
    rw [hX]
    push_cast
    rw [hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have e2 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 2
      = Real.sqrt (m : ℝ) * ((T : ℤ) : ℝ) := by
    rw [hT, hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have er : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt g0.le
  have es : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt gz.le
  rw [Fin.sum_univ_three, e0, e1, e2, mul_pow, mul_pow, er, es, g8] at eq
  have et : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2
      < 2 * (m : ℤ) * (k : ℤ) := by
    exact_mod_cast eq
  have ch : (m : ℤ) ∣ R - X := ⟨u 0, by rw [hR]; ring⟩
  have ci : (k : ℤ) ∣ X - b * T := ⟨u 1, by rw [hX, hT]; ring⟩
  have fb : ¬ (R = 0 ∧ X = 0 ∧ T = 0) := by
    rintro ⟨fi, fj, fk⟩
    apply gx
    have gk : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
    have g9 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have hg : u 2 = 0 := by
      rw [hT] at fk
      exact fk
    have hh : u 1 = 0 := by
      have fz : (k : ℤ) * u 1 + b * u 2 = 0 := by
        rw [← hX]
        exact fj
      rw [hg, mul_zero, add_zero] at fz
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero gk fz
    have eu : u 0 = 0 := by
      have hi : (m : ℤ) * u 0 + X = 0 := by
        rw [← hR]
        exact fi
      rw [fj, add_zero] at hi
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero g9 hi
    funext i
    fin_cases i
    · simpa using eu
    · simpa using hh
    · simpa using hg
  exact ⟨R, X, T, fb, ch, ci, et⟩

/-- Three-square assembly: from the auxiliary modulus (`m ∣ k + 1`,
`k ∣ b ^ 2 + m`, no prime factor of `k` is `3 mod 4`), the small lattice value
`m * k` yields `m` as a sum of three natural squares. -/
private theorem ai {m k : ℕ} (hm : Squarefree m)
    (hk : 0 < k) (fa : m ∣ k + 1) {b : ℤ} (hb : (k : ℤ) ∣ b ^ 2 + (m : ℤ))
    (f3 : ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  have cj : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  obtain ⟨R, X, T, fb, fc, fd, fe⟩ :=
    ag cj hk b
  have dc := al cj hk fa hb fb fc fd fe
  have ff : (0 : ℤ) < (m : ℤ) := by exact_mod_cast cj
  have fg : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have ev : R ^ 2 ≤ (m : ℤ) := by
    have h1 : (k : ℤ) * R ^ 2 ≤ (k : ℤ) * (m : ℤ) := by
      have hl : (0 : ℤ) ≤ X ^ 2 + (m : ℤ) * T ^ 2 := by positivity
      linarith
    exact le_of_mul_le_mul_left h1 fg
  have fw : ((((R.natAbs ^ 2 : ℕ))) : ℤ) = R ^ 2 := by
    exact_mod_cast Int.natAbs_sq R
  have ck : R.natAbs ^ 2 ≤ m := by
    have h2 : (((R.natAbs ^ 2 : ℕ)) : ℤ) ≤ ((m : ℕ) : ℤ) := by
      rw [fw]
      exact ev
    exact_mod_cast h2
  set N : ℕ := m - R.natAbs ^ 2 with hN
  have cl : R.natAbs ^ 2 + N = m := Nat.add_sub_cancel' ck
  have f4 : (m : ℤ) = R ^ 2 + (N : ℤ) := by
    have h2 : (N : ℤ) = (m : ℤ) - R ^ 2 := by
      rw [hN, Nat.cast_sub ck, fw]
    linarith
  have dk : (k : ℤ) * (N : ℤ) = X ^ 2 + (m : ℤ) * T ^ 2 := by
    linear_combination -dc - (k : ℤ) * f4
  obtain ⟨a, c, ho⟩ := aj hm hk fa f3 f4 dk
  exact ⟨R.natAbs, a, c, by omega⟩

/-- Auxiliary modulus (Dirichlet plus reciprocity): for `m` with
`m % 8 ∈ {1, 2, 3, 5, 6}` there are `k > 0` and `b` with `m ∣ k + 1`,
`k ∣ b ^ 2 + m`, and no prime factor of `k` is `3 mod 4`. -/
private theorem ak {m : ℕ} (hm : 0 < m)
    (d4 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    ∃ k : ℕ, 0 < k ∧ ∃ b : ℤ, m ∣ k + 1 ∧ (k : ℤ) ∣ b ^ 2 + (m : ℤ)
      ∧ ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3 := by
  have cm : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases cm with h4 | h4 | h8
  · -- Case `m % 4 = 1`: `a = 2 * m - 1`, `k = q`.
    have hw : 1 ≤ m := by omega
    have eb : Odd (2 * m - 1) := Nat.odd_iff.mpr (by omega)
    have cn : Nat.Coprime (2 * m - 1) m := by
      have hy : (((2 * m - 1 : ℕ)) : ℤ) = 2 * (m : ℤ) - 1 := by omega
      have ed : IsCoprime (((2 * m - 1 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-1, 2, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp ed
      simpa using h
    have ec := an eb cn
    obtain ⟨q, as, ee, a7⟩ := am hm ec
    have h5 : (2 * m - 1) % 4 = 1 := by omega
    have co : 2 * m - 1 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt co] at a7
    have f6 : q % 4 = 1 := by
      have dq := Nat.div_add_mod q (4 * m)
      rw [a7] at dq
      have hq : q = (2 * m - 1) + 4 * (m * (q / (4 * m))) := by
        linear_combination -dq
      rw [hq, Nat.add_mul_mod_self_left, h5]
    have cp : m ∣ q + 1 := by
      have dq := Nat.div_add_mod q (4 * m)
      rw [a7] at dq
      refine ⟨4 * (q / (4 * m)) + 2, ?_⟩
      calc q + 1 = (4 * m * (q / (4 * m)) + (2 * m - 1)) + 1 := by omega
        _ = 4 * m * (q / (4 * m)) + 2 * m := by
          rw [add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
        _ = m * (4 * (q / (4 * m)) + 2) := by ring
    have : Fact q.Prime := ⟨as⟩
    have : NeZero q := ⟨as.ne_zero⟩
    obtain ⟨fw, fb⟩ := ae f6 h4 cp
    obtain ⟨b₀, h6⟩ := ao fw
    refine ⟨q, as.pos, b₀, cp, h6, ?_⟩
    intro p av h9
    have h2 := av.two_le
    rcases (Nat.dvd_prime as).mp h9 with h | h
    · omega
    · rw [h]
      omega
  · -- Case `m % 4 = 2`: `a = m - 1`, `k = q`.
    have gr : 2 ≤ m := by omega
    have eb : Odd (m - 1) := Nat.odd_iff.mpr (by omega)
    have cn : Nat.Coprime (m - 1) m := by
      have hy : (((m - 1 : ℕ)) : ℤ) = (m : ℤ) - 1 := by omega
      have ed : IsCoprime (((m - 1 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-1, 1, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp ed
      simpa using h
    have ec := an eb cn
    obtain ⟨q, as, ee, a7⟩ := am hm ec
    have h5 : (m - 1) % 4 = 1 := by omega
    have co : m - 1 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt co] at a7
    have f6 : q % 4 = 1 := by
      have dq := Nat.div_add_mod q (4 * m)
      rw [a7] at dq
      have hq : q = (m - 1) + 4 * (m * (q / (4 * m))) := by
        linear_combination -dq
      rw [hq, Nat.add_mul_mod_self_left, h5]
    have cp : m ∣ q + 1 := by
      have dq := Nat.div_add_mod q (4 * m)
      rw [a7] at dq
      refine ⟨4 * (q / (4 * m)) + 1, ?_⟩
      calc q + 1 = (4 * m * (q / (4 * m)) + (m - 1)) + 1 := by omega
        _ = 4 * m * (q / (4 * m)) + m := by
          rw [add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ m)]
        _ = m * (4 * (q / (4 * m)) + 1) := by ring
    have gp : q % 8 = (m - 1) % 8 := by
      have dq := Nat.div_add_mod q (4 * m)
      rw [a7] at dq
      have e8 : 8 * ((m / 2) * (q / (4 * m))) = 4 * (m * (q / (4 * m))) := by
        have cq : m = 2 * (m / 2) := by omega
        calc 8 * ((m / 2) * (q / (4 * m)))
            = 4 * ((2 * (m / 2)) * (q / (4 * m))) := by ring
          _ = 4 * (m * (q / (4 * m))) := by rw [← cq]
      have hq : q = (m - 1) + 8 * ((m / 2) * (q / (4 * m))) := by
        linear_combination -dq - e8
      rw [hq, Nat.add_mul_mod_self_left]
    have : Fact q.Prime := ⟨as⟩
    have : NeZero q := ⟨as.ne_zero⟩
    obtain ⟨ew, fw, fb⟩ := af h4 cp gp
    obtain ⟨b₀, h6⟩ := ao fw
    refine ⟨q, as.pos, b₀, cp, h6, ?_⟩
    intro p av h9
    have h2 := av.two_le
    rcases (Nat.dvd_prime as).mp h9 with h | h
    · omega
    · rw [h]
      omega
  · -- Case `m % 8 = 3`: `a = (m - 1) / 2`, `k = 2 * q`.
    have bs : Odd m := Nat.odd_iff.mpr (by omega)
    have eb : Odd ((m - 1) / 2) := Nat.odd_iff.mpr (by omega)
    have cn : Nat.Coprime ((m - 1) / 2) m := by
      have hy : 2 * ((((m - 1) / 2 : ℕ)) : ℤ) = (m : ℤ) - 1 := by omega
      have ed : IsCoprime ((((m - 1) / 2 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-2, 1, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp ed
      simpa only [Int.natAbs_natCast] using h
    have ec := an eb cn
    obtain ⟨q, as, ee, a7⟩ := am hm ec
    have h5 : ((m - 1) / 2) % 4 = 1 := by omega
    have co : (m - 1) / 2 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt co] at a7
    have f6 : q % 4 = 1 := by
      have dq := Nat.div_add_mod q (4 * m)
      rw [a7] at dq
      have hq : q = ((m - 1) / 2) + 4 * (m * (q / (4 * m))) := by
        linear_combination -dq
      rw [hq, Nat.add_mul_mod_self_left, h5]
    have cp : m ∣ 2 * q + 1 := by
      have dq := Nat.div_add_mod q (4 * m)
      rw [a7] at dq
      have e : 2 * ((m - 1) / 2) + 1 = m := by omega
      refine ⟨8 * (q / (4 * m)) + 1, ?_⟩
      calc 2 * q + 1 = 2 * (4 * m * (q / (4 * m)) + (m - 1) / 2) + 1 := by
            omega
        _ = 8 * m * (q / (4 * m)) + (2 * ((m - 1) / 2) + 1) := by ring
        _ = 8 * m * (q / (4 * m)) + m := by rw [e]
        _ = m * (8 * (q / (4 * m)) + 1) := by ring
    have : Fact q.Prime := ⟨as⟩
    have : NeZero q := ⟨as.ne_zero⟩
    obtain ⟨fw, fb⟩ := ac f6 h8 cp
    obtain ⟨b₀, h6⟩ := ao fw
    have br : Odd q := Nat.odd_iff.mpr (by omega)
    obtain ⟨tq, ia⟩ := br
    have a8 : Odd (((q : ℕ)) : ℤ) := ⟨(tq : ℤ), by exact_mod_cast ia⟩
    obtain ⟨tm, ib⟩ := bs
    have a9 : Odd (((m : ℕ)) : ℤ) := ⟨(tm : ℤ), by exact_mod_cast ib⟩
    have cr : 0 < q := as.pos
    have ba : IsCoprime (((2 : ℕ)) : ℤ) (((q : ℕ)) : ℤ) := ⟨-tq, 1, by omega⟩
    have cs : ∀ p : ℕ, p.Prime → p ∣ 2 * q → p % 4 ≠ 3 := by
      intro p av h9
      have h2 := av.two_le
      rcases (Nat.Prime.dvd_mul av).mp h9 with h | h
      · rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | ic
        · omega
        · rw [ic]
          decide
      · rcases (Nat.dvd_prime as).mp h with h1 | ic
        · omega
        · rw [ic]
          omega
    by_cases ct : Odd b₀
    · have cu : (2 : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
        have aw : Odd (b₀ ^ 2) := by
          rw [pow_two]
          exact ct.mul ct
        have bb : Even (b₀ ^ 2 + (m : ℤ)) := aw.add_odd a9
        obtain ⟨r, hr⟩ := bb
        exact ⟨r, by omega⟩
      have gl : (((2 * q : ℕ)) : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
        have h := ba.mul_dvd cu h6
        have e : (((2 * q : ℕ)) : ℤ) = ((2 : ℕ) : ℤ) * (((q : ℕ)) : ℤ) := by simp
        rw [e]
        exact h
      exact ⟨2 * q, mul_pos (by norm_num) as.pos, b₀, cp, gl, cs⟩
    · have bq : Even b₀ := Int.not_odd_iff_even.mp ct
      have bc : Odd (b₀ + ((q : ℕ) : ℤ)) := bq.add_odd a8
      have id : (q : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have e : (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ)
            = (b₀ ^ 2 + (m : ℤ)) + (q : ℤ) * (2 * b₀ + (q : ℤ)) := by ring
        rw [e]
        exact dvd_add h6 (dvd_mul_right _ _)
      have cu : (2 : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have aw : Odd ((b₀ + ((q : ℕ) : ℤ)) ^ 2) := by
          rw [pow_two]
          exact bc.mul bc
        have bb : Even ((b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ)) :=
          aw.add_odd a9
        obtain ⟨r, hr⟩ := bb
        exact ⟨r, by omega⟩
      have gl : (((2 * q : ℕ)) : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have h := ba.mul_dvd cu id
        have e : (((2 * q : ℕ)) : ℤ) = ((2 : ℕ) : ℤ) * (((q : ℕ)) : ℤ) := by simp
        rw [e]
        exact h
      exact ⟨2 * q, mul_pos (by norm_num) as.pos, b₀ + ((q : ℕ) : ℤ), cp, gl, cs⟩

/-- Squarefree case: every squarefree `m` with `m % 8 ≠ 7` is a sum of three
natural squares. -/
private theorem aa {m : ℕ}
    (hm : Squarefree m) (h7 : m % 8 ≠ 7) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  have cj : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have h4 : ¬ 4 ∣ m := by
    intro c4
    have ie : 2 * 2 ∣ m := by
      have ig : (4 : ℕ) = 2 * 2 := rfl
      rwa [ig] at c4
    exact (Nat.squarefree_iff_prime_squarefree.mp hm) 2 Nat.prime_two ie
  have d4 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6 := by
    have h8 : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have h0 : m % 8 ≠ 0 := by
      intro h0
      apply h4
      have cv : 8 ∣ m := Nat.dvd_of_mod_eq_zero h0
      omega
    have ig : m % 8 ≠ 4 := by
      intro ig
      apply h4
      have dq := Nat.div_add_mod m 8
      omega
    omega
  obtain ⟨k, hk, b, fa, hb, f3⟩ := ak cj d4
  exact ai hm hk fa hb f3

/-- An odd natural is `1`, `3`, `5`, or `7` mod `8`. -/
private theorem aq {c : ℕ} (h : Odd c) :
    c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7 := by
  obtain ⟨t, ht⟩ := h
  omega

/-- Legendre's three-square theorem: a natural number `n` is a sum of three
    squares provided it is not of the form `4 ^ a * (8 * b + 7)`.
    Source: Soufiane Mezroui, Abdelmalek Azizi, and M'hammed Ziane,
    "On a Conjecture of Farhi", Journal of Integer Sequences 17 (2014),
    source TeX lines 122-127,
    https://cs.uwaterloo.ca/journals/JIS/VOL17/Mezroui/soufiane4.tex
    (full source SHA-256
    `e3121b115a35156b3aae46f175bfb165ab45588165b59569ce5d9061c52c104f`,
    normalized theorem-span SHA-256
    `fd5d4315a995eda1995848786e22b3563ea1dd2080f3a1598e907d36082a6180`).

    Proves `Wanted` entry `exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven`. -/
theorem exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven
    (n : Nat)
    (h : ¬ ∃ a b : Nat, n = 4 ^ a * (8 * b + 7)) :
    ∃ x y z : Nat, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, 0, by simp⟩
  obtain ⟨e, n', ii, cw⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 4 (by norm_num)
  have bd : 0 < n' := Nat.pos_of_ne_zero fun h0 => hn.ne' (by rw [cw, h0, mul_zero])
  obtain ⟨m, c, cj, hc, ij, es⟩ := Nat.sq_mul_squarefree_of_pos bd
  have cx : Odd c := by
    by_contra db
    rw [Nat.not_odd_iff_even] at db
    obtain ⟨t, ht⟩ := db
    apply ii
    have ik : 4 ∣ c ^ 2 := ⟨t * t, by rw [ht]; ring⟩
    have ex : c ^ 2 ∣ n' := ⟨m, ij.symm⟩
    exact dvd_trans ik ex
  have il : c ^ 2 % 8 = 1 := by
    have cy := aq cx
    rw [Nat.pow_mod]
    rcases cy with h | h | h | h <;> rw [h]
  have im : n' % 8 = m % 8 := by
    have e : (c ^ 2 * m) % 8 = m % 8 := by
      rw [Nat.mul_mod, il, Nat.one_mul]
      omega
    rwa [ij] at e
  have io : m % 8 ≠ 7 := by
    intro io
    apply h
    have ey : n' % 8 = 7 := im.trans io
    have ez : n' = 8 * (n' / 8) + 7 := by omega
    refine ⟨e, n' / 8, ?_⟩
    rw [cw, ← ez]
  obtain ⟨x, y, z, e5⟩ :=
    aa es io
  have ip : (4 : ℕ) ^ e = (2 ^ e) ^ 2 := by
    have g1 : (4 : ℕ) ^ e = 2 ^ (2 * e) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have g2 : (2 ^ e) ^ 2 = 2 ^ (e * 2) := by
      rw [← pow_mul]
    rw [g1, g2, mul_comm e 2]
  have c3 : (2 ^ e * c * x) ^ 2 + (2 ^ e * c * y) ^ 2 + (2 ^ e * c * z) ^ 2
      = 4 ^ e * n' := by
    rw [← ij, ← e5, ip]
    ring
  refine ⟨2 ^ e * c * x, 2 ^ e * c * y, 2 ^ e * c * z, ?_⟩
  rw [cw]
  exact c3

end Nat

open OMA.S_oeis_a275471

private theorem ap (v : ℕ) : v ^ 2 % 4 = v % 2 := by
  have hv : v % 4 < 4 := Nat.mod_lt _ (by decide)
  calc
    v ^ 2 % 4 = (v % 4) ^ 2 % 4 := Nat.pow_mod _ _ _
    _ = v % 4 % 2 := by
      generalize v % 4 = t at hv ⊢
      interval_cases t <;> decide
    _ = v % 2 := Nat.mod_mod_of_dvd _ (by decide)

theorem OMA.solution : OMA.R_oeis_a275471_R1.H2 := by
  intro n hn
  have iq : (n - 1) % 4 = 1 := by omega
  have cz : ¬ ∃ a b : ℕ, n - 1 = 4 ^ a * (8 * b + 7) := by
    rintro ⟨a, b, ir⟩
    cases a with
    | zero => simp at ir; omega
    | succ a =>
      have hd : 4 ∣ n - 1 := ⟨4 ^ a * (8 * b + 7), by rw [ir, pow_succ]; ring⟩
      exact (Nat.dvd_iff_mod_eq_zero.mp hd).not_gt (by omega)
  obtain ⟨x, y, z, he⟩ := Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven (n-1) cz
  have e9 : (x % 2 + y % 2 + z % 2) % 4 = 1 := by
    have d4 := congrArg (· % 4) he
    rw [Nat.add_mod (x^2 + y^2) _, Nat.add_mod (x^2) (y^2),
      ap, ap, ap, Nat.mod_add_mod, iq] at d4
    exact d4
  have pack (a b c : ℕ) (hp : a % 2 = b % 2)
      (h : a ^ 2 + b ^ 2 + c ^ 2 = n - 1) : ∃ k x y z : ℕ, P n k x y z := by
    rcases le_total a b with ir | it
    · exact ⟨0, a, b, c, ir, hp, by simp; omega⟩
    · exact ⟨0, b, a, c, it, hp.symm, by simp; omega⟩
  by_cases iu : x % 2 = y % 2
  · exact pack x y z iu he
  by_cases iv : x % 2 = z % 2
  · exact pack x z y iv (by omega)
  · exact pack y z x (by omega) (by omega)

