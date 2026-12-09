import OMAReductions.R_SatoTateConjecture_satoTate_conjecture_R2
import Mathlib

/-!
# SatoTateConjecture.satoTate_conjecture.R2.H1: Short Weierstrass integral model + Legendre trace

Given any elliptic curve `E : WeierstrassCurve ℚ` (`[E.IsElliptic]`), we depress `E` into the
rational short Weierstrass model `Y₁² = X₁³ + A₀ X₁ + B₀` with `A₀ = -E.c₄ / 48` and
`B₀ = -E.c₆ / 864`, and clear denominators using `m = A₀.den * B₀.den` to obtain integral
coefficients `A = m⁴ A₀` and `B = m⁶ B₀`. Then `4A³ + 27B² = -m¹² E.Δ / 16 ≠ 0` and the
`j`-invariant matches `E.j` identically. For every prime `p ≥ 5` not dividing
`D = 6 * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den * m`, the affine change of variables
completing the square in `y`, depressing the cubic in `x`, and scaling by `(m², m³)` induces a
bijection between `setOfPointsModN E p` and `{(X, Y) : ZMod p × ZMod p | Y² = X³ + A X + B}`.
Counting solutions to `Y² = c` over `ZMod p` via `1 + legendreSym p c` yields
`ap E p = -(∑ x ∈ Finset.range p, legendreSym p (x³ + A x + B))`.
-/

namespace OMA.Proof_SatoTateConjecture_satoTate_conjecture_R2_H1

open ModularityConjecture

/-- `ratRed q p` agrees with the canonical ring homomorphism when `p ∤ q.den`. -/
private lemma ratRed_eq_div {p : ℕ} [Fact p.Prime] (q : ℚ) :
    ratRed q p = (q.num : ZMod p) / (q.den : ZMod p) := by
  rfl

private lemma ratRed_mul_den {p : ℕ} [Fact p.Prime] (q : ℚ) (hq : ¬ p ∣ q.den) :
    ratRed q p * (q.den : ZMod p) = (q.num : ZMod p) := by
  have hne : (q.den : ZMod p) ≠ 0 := by
    intro h0
    exact hq ((ZMod.natCast_eq_zero_iff q.den p).mp h0)
  dsimp [ratRed]
  rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- Number of solutions `y : ZMod p` to `y^2 = (a : ZMod p)` equals `1 + legendreSym p a` for odd prime `p`. -/
private lemma card_sq_eq_legendreSym (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) :
    ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = (a : ZMod p))).card : ℤ) =
      1 + legendreSym p a := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hge : 2 ≤ p := hp.out.two_le
    exact hp2 (by omega)
  by_cases ha0 : (a : ZMod p) = 0
  · rw [ha0]
    have hleg : legendreSym p a = 0 := (legendreSym.eq_zero_iff p a).mpr ha0
    rw [hleg, add_zero]
    have hfilt : Finset.univ.filter (fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, sq_eq_zero_iff]
    rw [hfilt, Finset.card_singleton]
    rfl
  · by_cases hsq : IsSquare (a : ZMod p)
    · obtain ⟨r, hr⟩ := hsq
      have hr_sq : r ^ 2 = (a : ZMod p) := by rw [sq]; exact hr.symm
      have hr0 : r ≠ 0 := by
        intro h0; rw [h0, zero_pow (by omega)] at hr_sq; exact ha0 hr_sq.symm
      have hrne : r ≠ -r := by
        intro h
        have : (2 : ZMod p) * r = 0 := by
          calc (2 : ZMod p) * r = r + r := by ring
            _ = r + (-r) := by nth_rw 2 [h]
            _ = 0 := add_neg_cancel r
        exact (mul_eq_zero.mp this).elim h2ne hr0
      have hleg : legendreSym p a = 1 :=
        (legendreSym.eq_one_iff p ha0).mpr ⟨r, hr⟩
      rw [hleg]
      have hfilt : Finset.univ.filter (fun y : ZMod p => y ^ 2 = (a : ZMod p)) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [← hr_sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hfilt, Finset.card_pair hrne]
      norm_num
    · have hleg : legendreSym p a = -1 := legendreSym.eq_neg_one_iff p |>.mpr hsq
      rw [hleg]
      have hfilt : Finset.univ.filter (fun y : ZMod p => y ^ 2 = (a : ZMod p)) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy
        exact hsq ⟨y, by rw [← sq, hy]⟩
      rw [hfilt, Finset.card_empty]
      norm_num

end OMA.Proof_SatoTateConjecture_satoTate_conjecture_R2_H1

theorem OMA.solution : OMA.R_SatoTateConjecture_satoTate_conjecture_R2.H1 := by
  classical
  open ModularityConjecture OMA.Proof_SatoTateConjecture_satoTate_conjecture_R2_H1 in
  intro E hEll
  -- Rational short Weierstrass invariants A₀ = -c₄ / 48, B₀ = -c₆ / 864
  set A₀ : ℚ := -E.c₄ / 48
  set B₀ : ℚ := -E.c₆ / 864
  set m : ℕ := A₀.den * B₀.den
  have hm_pos : 0 < m := Nat.mul_pos A₀.pos B₀.pos
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  let A : ℤ := A₀.num * ((A₀.den ^ 3 * B₀.den ^ 4 : ℕ) : ℤ)
  let B : ℤ := B₀.num * ((A₀.den ^ 6 * B₀.den ^ 5 : ℕ) : ℤ)
  have hA_cast : (A : ℚ) = (m : ℚ) ^ 4 * A₀ := by
    dsimp [A, m]
    have hnum := A₀.mul_den_eq_num
    push_cast
    rw [← hnum]
    ring
  have hB_cast : (B : ℚ) = (m : ℚ) ^ 6 * B₀ := by
    dsimp [B, m]
    have hnum := B₀.mul_den_eq_num
    push_cast
    rw [← hnum]
    ring
  have hΔ_rel : (1728 : ℚ) * E.Δ = E.c₄ ^ 3 - E.c₆ ^ 2 := by
    unfold WeierstrassCurve.Δ WeierstrassCurve.c₄ WeierstrassCurve.c₆
      WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆ WeierstrassCurve.b₈
    ring
  have hΔ_ne : E.Δ ≠ 0 := hEll.isUnit.ne_zero
  have hdisc0 : 4 * A₀ ^ 3 + 27 * B₀ ^ 2 = -E.Δ / 16 := by
    dsimp [A₀, B₀]
    linarith [hΔ_rel]
  have hdiscQ : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = (m : ℚ) ^ 12 * (-E.Δ / 16) := by
    rw [hA_cast, hB_cast, ← hdisc0]
    ring
  have hdiscQ_ne : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 ≠ 0 := by
    rw [hdiscQ]
    have h1 : (m : ℚ) ^ 12 ≠ 0 := pow_ne_zero 12 hm_ne
    have h2 : (-E.Δ / 16 : ℚ) ≠ 0 := by
      intro h0
      exact hΔ_ne (by linarith)
    exact mul_ne_zero h1 h2
  have hdiscZ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0
    apply hdiscQ_ne
    exact_mod_cast h0
  have hj_eq : 1728 * (4 * (A : ℚ) ^ 3) / (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) = E.j := by
    rw [hdiscQ, hA_cast]
    unfold WeierstrassCurve.j
    dsimp [A₀]
    rw [Units.val_inv_eq_inv_val]
    change _ = E.Δ⁻¹ * E.c₄ ^ 3
    field_simp [hm_ne, hΔ_ne]
    ring
  set u : ℕ := E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den
  have hu_pos : 0 < u :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos E.a₁.pos E.a₂.pos) E.a₃.pos) E.a₄.pos) E.a₆.pos
  set D : ℕ := 6 * u * m
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos (by omega) hu_pos) hm_pos
  refine ⟨A, B, D, hD_pos, hdiscZ, hj_eq, ?_⟩
  intro p hp hp5 hpD
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd; omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd; omega
  have h12ne : (12 : ZMod p) ≠ 0 := by
    have : (12 : ZMod p) = 2 * 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2ne h2ne) h3ne
  have hm_ndvd : ¬ p ∣ m := fun h => hpD (dvd_mul_of_dvd_right h (6 * u))
  have hm_zmod_ne : (m : ZMod p) ≠ 0 := fun h0 =>
    hm_ndvd ((ZMod.natCast_eq_zero_iff m p).mp h0)
  have hu_ndvd : ¬ p ∣ u := fun h =>
    hpD (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 6) m)
  have ha1_ndvd : ¬ p ∣ E.a₁.den := fun h => hu_ndvd (by
    dsimp [u]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _) _)
  have ha2_ndvd : ¬ p ∣ E.a₂.den := fun h => hu_ndvd (by
    dsimp [u]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
  have ha3_ndvd : ¬ p ∣ E.a₃.den := fun h => hu_ndvd (by
    dsimp [u]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have ha4_ndvd : ¬ p ∣ E.a₄.den := fun h => hu_ndvd (by
    dsimp [u]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have ha6_ndvd : ¬ p ∣ E.a₆.den := fun h => hu_ndvd (by
    dsimp [u]; exact dvd_mul_of_dvd_right h _)
  -- Local shorthand for reduced coefficients in ZMod p
  let r1 : ZMod p := ratRed E.a₁ p
  let r2 : ZMod p := ratRed E.a₂ p
  let r3 : ZMod p := ratRed E.a₃ p
  let r4 : ZMod p := ratRed E.a₄ p
  let r6 : ZMod p := ratRed E.a₆ p
  let rb2 : ZMod p := r1 ^ 2 + 4 * r2
  let rb4 : ZMod p := 2 * r4 + r1 * r3
  let rb6 : ZMod p := r3 ^ 2 + 4 * r6
  let rc4 : ZMod p := rb2 ^ 2 - 24 * rb4
  let rc6 : ZMod p := -rb2 ^ 3 + 36 * rb2 * rb4 - 216 * rb6
  -- Show (A : ZMod p) = (m : ZMod p)^4 * (-rc4 / 48) and (B : ZMod p) = (m : ZMod p)^6 * (-rc6 / 864)
  -- by clearing denominators with u in ℤ!
  have hcast_eq : ∀ q : ℚ, ¬ p ∣ q.den → (q.num : ZMod p) = ratRed q p * (q.den : ZMod p) :=
    fun q hq => (ratRed_mul_den q hq).symm
  -- Embed ℤ[1/D] into ZMod p via the unique ring hom from Localization.Away (D : ℤ),
  -- or directly clear denominators by u^6 * 864!
  have hu_zmod_ne : (u : ZMod p) ≠ 0 := fun h0 =>
    hu_ndvd ((ZMod.natCast_eq_zero_iff u p).mp h0)
  have hU_mul : ∀ (q : ℚ), q.den ∣ u →
      ∃ z : ℤ, (z : ℚ) = (u : ℚ) * q ∧ (z : ZMod p) = (u : ZMod p) * ratRed q p := by
    intro q hqd
    refine ⟨q.num * ((u / q.den : ℕ) : ℤ), ?_, ?_⟩
    · have hmul_nat : (u / q.den) * q.den = u := Nat.div_mul_cancel hqd
      have hmul_q : ((u / q.den : ℕ) : ℚ) * (q.den : ℚ) = (u : ℚ) := by
        rw [← Nat.cast_mul, hmul_nat]
      have hnum := q.mul_den_eq_num
      rw [Int.cast_mul, Int.cast_natCast, ← hnum]
      calc q * (q.den : ℚ) * ((u / q.den : ℕ) : ℚ)
          = q * (((u / q.den : ℕ) : ℚ) * (q.den : ℚ)) := by ring
        _ = (u : ℚ) * q := by rw [hmul_q, mul_comm]
    · have hqnd : ¬ p ∣ q.den := fun h => hu_ndvd (h.trans hqd)
      have hmul_nat : (u / q.den) * q.den = u := Nat.div_mul_cancel hqd
      have hmul_z : ((u / q.den : ℕ) : ZMod p) * (q.den : ZMod p) = (u : ZMod p) := by
        rw [← Nat.cast_mul, hmul_nat]
      rw [Int.cast_mul, Int.cast_natCast, hcast_eq q hqnd]
      calc ratRed q p * (q.den : ZMod p) * ((u / q.den : ℕ) : ZMod p)
          = ratRed q p * (((u / q.den : ℕ) : ZMod p) * (q.den : ZMod p)) := by ring
        _ = (u : ZMod p) * ratRed q p := by rw [hmul_z, mul_comm]
  obtain ⟨z1, hz1Q, hz1Z⟩ := hU_mul E.a₁ (by dsimp [u]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _) _) _)
  obtain ⟨z2, hz2Q, hz2Z⟩ := hU_mul E.a₂ (by dsimp [u]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _) _) _)
  obtain ⟨z3, hz3Q, hz3Z⟩ := hU_mul E.a₃ (by dsimp [u]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _) _)
  obtain ⟨z4, hz4Q, hz4Z⟩ := hU_mul E.a₄ (by dsimp [u]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _)
  obtain ⟨z6, hz6Q, hz6Z⟩ := hU_mul E.a₆ (by dsimp [u]; exact dvd_mul_of_dvd_right dvd_rfl _)
  -- Prove the exact integer identity for 48 * u^4 * A and 864 * u^6 * B
  have hA_zmod : (A : ZMod p) = (m : ZMod p) ^ 4 * (-rc4 / 48) := by
    have hQ : (48 * (u : ℚ) ^ 4 * (A : ℚ)) =
        -(m : ℚ) ^ 4 * (((z1 : ℚ) ^ 2 + 4 * (u : ℚ) * (z2 : ℚ)) ^ 2 -
          24 * (u : ℚ) ^ 2 * (2 * (u : ℚ) * (z4 : ℚ) + (z1 : ℚ) * (z3 : ℚ))) := by
      rw [hA_cast]
      dsimp [A₀]
      unfold WeierstrassCurve.c₄ WeierstrassCurve.b₂ WeierstrassCurve.b₄
      rw [hz1Q, hz2Q, hz3Q, hz4Q]
      ring
    have hZ : (48 * (u : ℤ) ^ 4 * A : ℤ) =
        -(m : ℤ) ^ 4 * ((z1 ^ 2 + 4 * (u : ℤ) * z2) ^ 2 -
          24 * (u : ℤ) ^ 2 * (2 * (u : ℤ) * z4 + z1 * z3)) := by
      exact_mod_cast hQ
    have hZp : ((48 * (u : ℤ) ^ 4 * A : ℤ) : ZMod p) =
        ((-(m : ℤ) ^ 4 * ((z1 ^ 2 + 4 * (u : ℤ) * z2) ^ 2 -
          24 * (u : ℤ) ^ 2 * (2 * (u : ℤ) * z4 + z1 * z3)) : ℤ) : ZMod p) :=
      congrArg (Int.cast : ℤ → ZMod p) hZ
    push_cast at hZp
    rw [hz1Z, hz2Z, hz3Z, hz4Z] at hZp
    have hu4_ne : ((u : ZMod p) ^ 4) ≠ 0 := pow_ne_zero 4 hu_zmod_ne
    have h48_ne : (48 : ZMod p) ≠ 0 := by
      have : (48 : ZMod p) = 2 ^ 4 * 3 := by norm_num
      rw [this]; exact mul_ne_zero (pow_ne_zero 4 h2ne) h3ne
    have hLHS : (48 : ZMod p) * (u : ZMod p) ^ 4 * (A : ZMod p) =
        (48 : ZMod p) * (u : ZMod p) ^ 4 * ((m : ZMod p) ^ 4 * (-rc4 / 48)) := by
      rw [hZp]
      dsimp [rc4, rb2, rb4, r1, r2, r3, r4]
      field_simp [h48_ne]
    exact mul_left_cancel₀ (mul_ne_zero h48_ne hu4_ne) hLHS
  have hB_zmod : (B : ZMod p) = (m : ZMod p) ^ 6 * (-rc6 / 864) := by
    have hQ : (864 * (u : ℚ) ^ 6 * (B : ℚ)) =
        -(m : ℚ) ^ 6 * (-((z1 : ℚ) ^ 2 + 4 * (u : ℚ) * (z2 : ℚ)) ^ 3 +
          36 * (u : ℚ) ^ 2 * ((z1 : ℚ) ^ 2 + 4 * (u : ℚ) * (z2 : ℚ)) *
            (2 * (u : ℚ) * (z4 : ℚ) + (z1 : ℚ) * (z3 : ℚ)) -
          216 * (u : ℚ) ^ 4 * ((z3 : ℚ) ^ 2 + 4 * (u : ℚ) * (z6 : ℚ))) := by
      rw [hB_cast]
      dsimp [B₀]
      unfold WeierstrassCurve.c₆ WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
      rw [hz1Q, hz2Q, hz3Q, hz4Q, hz6Q]
      ring
    have hZ : (864 * (u : ℤ) ^ 6 * B : ℤ) =
        -(m : ℤ) ^ 6 * (-(z1 ^ 2 + 4 * (u : ℤ) * z2) ^ 3 +
          36 * (u : ℤ) ^ 2 * (z1 ^ 2 + 4 * (u : ℤ) * z2) * (2 * (u : ℤ) * z4 + z1 * z3) -
          216 * (u : ℤ) ^ 4 * (z3 ^ 2 + 4 * (u : ℤ) * z6)) := by
      exact_mod_cast hQ
    have hZp : ((864 * (u : ℤ) ^ 6 * B : ℤ) : ZMod p) =
        ((-(m : ℤ) ^ 6 * (-(z1 ^ 2 + 4 * (u : ℤ) * z2) ^ 3 +
          36 * (u : ℤ) ^ 2 * (z1 ^ 2 + 4 * (u : ℤ) * z2) * (2 * (u : ℤ) * z4 + z1 * z3) -
          216 * (u : ℤ) ^ 4 * (z3 ^ 2 + 4 * (u : ℤ) * z6)) : ℤ) : ZMod p) :=
      congrArg (Int.cast : ℤ → ZMod p) hZ
    push_cast at hZp
    rw [hz1Z, hz2Z, hz3Z, hz4Z, hz6Z] at hZp
    have hu6_ne : ((u : ZMod p) ^ 6) ≠ 0 := pow_ne_zero 6 hu_zmod_ne
    have h864_ne : (864 : ZMod p) ≠ 0 := by
      have : (864 : ZMod p) = 2 ^ 5 * 3 ^ 3 := by norm_num
      rw [this]; exact mul_ne_zero (pow_ne_zero 5 h2ne) (pow_ne_zero 3 h3ne)
    have hLHS : (864 : ZMod p) * (u : ZMod p) ^ 6 * (B : ZMod p) =
        (864 : ZMod p) * (u : ZMod p) ^ 6 * ((m : ZMod p) ^ 6 * (-rc6 / 864)) := by
      rw [hZp]
      dsimp [rc6, rb2, rb4, rb6, r1, r2, r3, r4, r6]
      field_simp [h864_ne]
    exact mul_left_cancel₀ (mul_ne_zero h864_ne hu6_ne) hLHS
  -- Explicit affine bijection on ZMod p × ZMod p carrying E(ZMod p) to Y² = X³ + A X + B
  let M : ZMod p := (m : ZMod p)
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hm_zmod_ne
  have hM3 : M ^ 3 ≠ 0 := pow_ne_zero 3 hm_zmod_ne
  let fwd : ZMod p × ZMod p → ZMod p × ZMod p := fun ⟨x, y⟩ =>
    (M ^ 2 * (x + rb2 / 12), M ^ 3 * (y + r1 / 2 * x + r3 / 2))
  let inv : ZMod p × ZMod p → ZMod p × ZMod p := fun ⟨X, Y⟩ =>
    let x := X / M ^ 2 - rb2 / 12
    (x, Y / M ^ 3 - r1 / 2 * x - r3 / 2)
  let eqv : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    { toFun := fwd
      invFun := inv
      left_inv := fun ⟨x, y⟩ => by
        dsimp [fwd, inv, M]
        ext
        · field_simp [hm_zmod_ne]; ring
        · field_simp [hm_zmod_ne]; ring
      right_inv := fun ⟨X, Y⟩ => by
        dsimp [fwd, inv, M]
        ext
        · field_simp [hm_zmod_ne]; ring
        · field_simp [hm_zmod_ne]; ring }
  have heqv_iff : ∀ P : ZMod p × ZMod p,
      P ∈ setOfPointsModN E p ↔
        (eqv P).2 ^ 2 = (eqv P).1 ^ 3 + (A : ZMod p) * (eqv P).1 + (B : ZMod p) := by
    rintro ⟨x, y⟩
    change (y ^ 2 + r1 * x * y + r3 * y = x ^ 3 + r2 * x ^ 2 + r4 * x + r6) ↔
      (M ^ 3 * (y + r1 / 2 * x + r3 / 2)) ^ 2 =
        (M ^ 2 * (x + rb2 / 12)) ^ 3 + (A : ZMod p) * (M ^ 2 * (x + rb2 / 12)) + (B : ZMod p)
    have hpoly :
        (M ^ 3 * (y + r1 / 2 * x + r3 / 2)) ^ 2 -
          ((M ^ 2 * (x + rb2 / 12)) ^ 3 + (A : ZMod p) * (M ^ 2 * (x + rb2 / 12)) + (B : ZMod p)) =
        M ^ 6 * ((y ^ 2 + r1 * x * y + r3 * y) - (x ^ 3 + r2 * x ^ 2 + r4 * x + r6)) := by
      rw [hA_zmod, hB_zmod]
      dsimp [M, rc4, rc6, rb2, rb4, rb6]
      have h48_ne : (48 : ZMod p) ≠ 0 := by
        have : (48 : ZMod p) = 2 ^ 4 * 3 := by norm_num
        rw [this]; exact mul_ne_zero (pow_ne_zero 4 h2ne) h3ne
      have h864_ne : (864 : ZMod p) ≠ 0 := by
        have : (864 : ZMod p) = 2 ^ 5 * 3 ^ 3 := by norm_num
        rw [this]; exact mul_ne_zero (pow_ne_zero 5 h2ne) (pow_ne_zero 3 h3ne)
      field_simp [h2ne, h3ne, h12ne, h48_ne, h864_ne]
      ring
    have hM6 : M ^ 6 ≠ 0 := pow_ne_zero 6 hm_zmod_ne
    constructor
    · intro h
      have h0 : (M ^ 3 * (y + r1 / 2 * x + r3 / 2)) ^ 2 -
          ((M ^ 2 * (x + rb2 / 12)) ^ 3 + (A : ZMod p) * (M ^ 2 * (x + rb2 / 12)) + (B : ZMod p)) = 0 := by
        rw [hpoly, h, sub_self, mul_zero]
      exact sub_eq_zero.mp h0
    · intro h
      have h0 : M ^ 6 * ((y ^ 2 + r1 * x * y + r3 * y) - (x ^ 3 + r2 * x ^ 2 + r4 * x + r6)) = 0 := by
        rw [← hpoly, h, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hM6)
  -- Transfer cardinality via eqv
  let S_short := {Q : ZMod p × ZMod p | Q.2 ^ 2 = Q.1 ^ 3 + (A : ZMod p) * Q.1 + (B : ZMod p)}
  have hsub_eqv : setOfPointsModN E p ≃ S_short :=
    Equiv.subtypeEquiv eqv heqv_iff
  have hcard_eq : Cardinal.toNat (Cardinal.mk (setOfPointsModN E p)) =
      (Finset.univ.filter (fun Q : ZMod p × ZMod p =>
        Q.2 ^ 2 = Q.1 ^ 3 + (A : ZMod p) * Q.1 + (B : ZMod p))).card := by
    rw [Cardinal.mk_congr hsub_eqv, Cardinal.mk_fintype, Cardinal.toNat_natCast, Fintype.card_subtype]
    rfl
  have hsum_card : ((Finset.univ.filter (fun Q : ZMod p × ZMod p =>
      Q.2 ^ 2 = Q.1 ^ 3 + (A : ZMod p) * Q.1 + (B : ZMod p))).card : ℤ) =
      (p : ℤ) + ∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x : ℤ) ^ 3 + A * (x : ℤ) + B) := by
    have hsplit : (Finset.univ.filter (fun Q : ZMod p × ZMod p =>
        Q.2 ^ 2 = Q.1 ^ 3 + (A : ZMod p) * Q.1 + (B : ZMod p))).card =
        ∑ X : ZMod p, (Finset.univ.filter (fun Y : ZMod p =>
          Y ^ 2 = X ^ 3 + (A : ZMod p) * X + (B : ZMod p))).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun Q _ => ⟨Q.1, Q.2⟩) ?_ ?_ ?_
      · intro Q hQ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        exact hQ
      · intro Q₁ _ Q₂ _ h
        ext
        · exact congrArg Sigma.fst h
        · exact congrArg Sigma.snd h
      · rintro ⟨X, Y⟩ hXY
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hXY
        exact ⟨(X, Y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXY⟩, rfl⟩
    rw [hsplit, Nat.cast_sum]
    have : NeZero p := ⟨hp.ne_zero⟩
    have hbij : Function.Bijective (fun i : Fin p => (i.val : ZMod p)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun i j hij => Fin.ext ?_, by rw [Fintype.card_fin, ZMod.card]⟩
      have h1 := congrArg ZMod.val hij
      rwa [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at h1
    rw [← Fintype.sum_bijective (fun i : Fin p => (i.val : ZMod p)) hbij
      (fun i : Fin p => ((Finset.univ.filter (fun Y : ZMod p =>
        Y ^ 2 = (i.val : ZMod p) ^ 3 + (A : ZMod p) * (i.val : ZMod p) + (B : ZMod p))).card : ℤ))
      (fun X : ZMod p => ((Finset.univ.filter (fun Y : ZMod p =>
        Y ^ 2 = X ^ 3 + (A : ZMod p) * X + (B : ZMod p))).card : ℤ))
      (fun _ => rfl)]
    rw [Fin.sum_univ_eq_sum_range (fun x : ℕ =>
      ((Finset.univ.filter (fun Y : ZMod p =>
        Y ^ 2 = (x : ZMod p) ^ 3 + (A : ZMod p) * (x : ZMod p) + (B : ZMod p))).card : ℤ)) p]
    have hterm : ∀ x ∈ Finset.range p,
        ((Finset.univ.filter (fun Y : ZMod p =>
          Y ^ 2 = (x : ZMod p) ^ 3 + (A : ZMod p) * (x : ZMod p) + (B : ZMod p))).card : ℤ) =
        1 + @legendreSym p ⟨hp⟩ ((x : ℤ) ^ 3 + A * (x : ℤ) + B) := by
      intro x _
      have hcast : (((x : ℤ) ^ 3 + A * (x : ℤ) + B : ℤ) : ZMod p) =
          (x : ZMod p) ^ 3 + (A : ZMod p) * (x : ZMod p) + (B : ZMod p) := by
        push_cast; rfl
      rw [← hcast]
      exact card_sq_eq_legendreSym p hp2 ((x : ℤ) ^ 3 + A * (x : ℤ) + B)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
  unfold ModularityConjecture.WeierstrassCurve.ap
  rw [hcard_eq, hsum_card]
  ring
