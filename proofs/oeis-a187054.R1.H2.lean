import OMAReductions.R_oeis_a187054_R1
import Mathlib

/-!
# Positive three-square representations of m or 2m

Credit: @deepqntm. We prove the stronger bound m > 5 for m ≡ 1 (mod 4).
A reflection with denominator 3 turns a binary representation of m into a
positive ternary representation of m or 2m. Its exceptional directions have
squarefree norm 1 or 5. For these two cores, multiplication of a pure quaternion
v on the left by q and on the right by q̄ provides a new representation whenever
q has odd prime norm.

The squarefree case of Legendre's theorem below uses the Ankeny proof by
@amurthy04 in the merged proofs/OeisA241898.conjecture_2.lean (PR #1166),
as reused by @ivillar in proofs/OeisA280831.conjecture.R1.H1.lean.
Only the auxiliary prime construction for m ≡ 1 (mod 4) is needed here.
-/

open MeasureTheory

namespace A187054.Legendre

private def S3 (m : ℕ) : Prop := ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m

private lemma dvd_of_dvd_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) (e y : ℤ)
    (h : (p : ℤ) ∣ e ^ 2 + m * y ^ 2) : (p : ℤ) ∣ e ∧ (p : ℤ) ∣ y := by
  have hm' : (m : ZMod p) = (R : ZMod p) ^ 2 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - R ^ 2) p).mpr hmR
    push_cast at h0
    linear_combination h0
  have hR : (R : ZMod p) ≠ 0 := by
    intro hR
    apply hpm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hm', hR]
    simp
  have h' : (e : ZMod p) ^ 2 + (R : ZMod p) ^ 2 * (y : ZMod p) ^ 2 = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 2 + m * y ^ 2) p).mpr h
    push_cast at h0
    rw [hm'] at h0
    exact h0
  have hy : (y : ZMod p) = 0 := by
    by_contra hy
    have hRy : (R : ZMod p) * (y : ZMod p) ≠ 0 := mul_ne_zero hR hy
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(e : ZMod p) * ((R : ZMod p) * (y : ZMod p))⁻¹, ?_⟩
      field_simp
      linear_combination -h'
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp
  have he : (e : ZMod p) = 0 := by
    rw [hy] at h'
    simpa using h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

private lemma even_padicValNat_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) :
    ∀ (N : ℕ) (e y : ℤ), (N : ℤ) = e ^ 2 + m * y ^ 2 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e y hN
    by_cases hN0 : N = 0
    · subst hN0; simp
    by_cases hpN : p ∣ N
    · have hpN' : (p : ℤ) ∣ e ^ 2 + m * y ^ 2 := by rw [← hN]; exact_mod_cast hpN
      obtain ⟨⟨e', rfl⟩, ⟨y', rfl⟩⟩ := dvd_of_dvd_sq_add p hp m R hmR hpm e y hpN'
      have hpp : p.Prime := Fact.out
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hdvd : (p ^ 2 : ℕ) ∣ N := by
        have : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) :=
          ⟨e' ^ 2 + m * y' ^ 2, by rw [hN]; push_cast; ring⟩
        exact_mod_cast this
      obtain ⟨N', rfl⟩ := hdvd
      have hN'0 : N' ≠ 0 := by rintro rfl; simp at hN0
      have hN' : (N' : ℤ) = e' ^ 2 + m * y' ^ 2 := by
        have h2 : (p : ℤ) ^ 2 * (N' : ℤ) = (p : ℤ) ^ 2 * (e' ^ 2 + m * y' ^ 2) := by
          have := hN; push_cast at this; linear_combination this
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h2
      have hlt : N' < p ^ 2 * N' := by
        have h1 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hpp.one_lt
        nlinarith [Nat.pos_of_ne_zero hN'0]
      have hev := ih N' hlt e' y' hN'
      rw [padicValNat.mul (pow_ne_zero 2 hpp.ne_zero) hN'0, padicValNat.prime_pow]
      exact Even.add even_two hev
    · rw [padicValNat.eq_zero_of_not_dvd hpN]; exact Even.zero

private lemma form_is_two_squares (m Q : ℕ) (hQ0 : 0 < Q) (hm : Squarefree m) (hQm : m ∣ Q + 1)
    (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) (G : ℕ) (R e y : ℤ)
    (h1 : (m : ℤ) = R ^ 2 + G) (h2 : (Q : ℤ) * G = e ^ 2 + m * y ^ 2) (h3 : (m : ℤ) ∣ R - e) :
    ∃ u w : ℕ, G = u ^ 2 + w ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hp4
  obtain ⟨hpp, hpG, hG0⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpG' : (p : ℤ) ∣ (G : ℤ) := by exact_mod_cast hpG
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro hpm
    have hpR : (p : ℤ) ∣ R := by
      have hR2 : (p : ℤ) ∣ R ^ 2 := by
        have : R ^ 2 = m - G := by linear_combination -h1
        rw [this]; exact dvd_sub hpm hpG'
      exact hprime.dvd_of_dvd_pow hR2
    have hpe : (p : ℤ) ∣ e := by
      have hRe : (p : ℤ) ∣ R - e := dvd_trans hpm h3
      have h := dvd_sub hpR hRe
      simpa using h
    obtain ⟨R', rfl⟩ := hpR
    obtain ⟨e', rfl⟩ := hpe
    obtain ⟨G', hG'⟩ := hpG'
    obtain ⟨m', hm'⟩ := hpm
    have e1 : m' = p * R' ^ 2 + G' := by
      apply mul_left_cancel₀ hp0
      rw [← hm', h1, hG']; ring
    have e2 : G' * (Q - y ^ 2) = p * (e' ^ 2 + R' ^ 2 * y ^ 2) := by
      apply mul_left_cancel₀ hp0
      have h2' := h2
      rw [hG', hm', e1] at h2'
      linear_combination h2'
    have hdvd : (p : ℤ) ∣ G' * (Q - y ^ 2) := ⟨_, e2⟩
    rcases hprime.dvd_or_dvd hdvd with hG'p | hQy
    · have hm'p : (p : ℤ) ∣ m' := by rw [e1]; exact dvd_add (dvd_mul_right _ _) hG'p
      obtain ⟨m'', rfl⟩ := hm'p
      have hsq : p * p ∣ m := by
        have : ((p * p : ℕ) : ℤ) ∣ (m : ℤ) := ⟨m'', by rw [hm']; push_cast; ring⟩
        exact_mod_cast this
      have hu := hm p hsq
      rw [Nat.isUnit_iff] at hu
      exact hpp.one_lt.ne' hu
    · have hQ1 : (p : ℤ) ∣ (Q : ℤ) + 1 := by
        have hmQ : (m : ℤ) ∣ ((Q + 1 : ℕ) : ℤ) := by exact_mod_cast hQm
        have hpm' : (p : ℤ) ∣ (m : ℤ) := ⟨m', hm'⟩
        have := dvd_trans hpm' hmQ
        simpa using this
      have hy1 : (p : ℤ) ∣ y ^ 2 + 1 := by
        have h := dvd_sub hQ1 hQy
        have e : (Q : ℤ) + 1 - (Q - y ^ 2) = y ^ 2 + 1 := by ring
        rwa [e] at h
      have hz : ((y : ZMod p)) ^ 2 + 1 = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 2 + 1) p).mpr hy1
        push_cast at h; exact h
      have hsq : IsSquare (-1 : ZMod p) := ⟨(y : ZMod p), by linear_combination -hz⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  have hmR : (p : ℤ) ∣ m - R ^ 2 := by
    have : (m : ℤ) - R ^ 2 = G := by linear_combination h1
    rw [this]; exact hpG'
  have hev := even_padicValNat_sq_add p hp4 m R hmR hpm (Q * G) e y (by push_cast; exact h2)
  rw [padicValNat.mul hQ0.ne' hG0, padicValNat.eq_zero_of_not_dvd (hQ p hpp hp4), zero_add] at hev
  exact hev



private lemma mink (m Q : ℕ) (b : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      (Q : ℤ) * (Q * x + b * y + m * z) ^ 2 + (Q * x + b * y) ^ 2 + m * y ^ 2 < 2 * m * Q := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨a, ha0, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = Q :=
    ⟨Real.sqrt Q, Real.sqrt_pos.mpr hQr, Real.sq_sqrt hQr.le⟩
  obtain ⟨c, hc0, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = m :=
    ⟨Real.sqrt m, Real.sqrt_pos.mpr hmr, Real.sq_sqrt hmr.le⟩
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 2 * m * Q :=
    ⟨Real.sqrt (2 * m * Q), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a * Q, a * b, a * m; Q, b, 0; 0, c, 0]
  have hdet : M.det = a * c * m * Q := by
    simp [M, Matrix.det_fin_three]
    ring
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M
  have hfdet : LinearMap.det f = a * c * m * Q := by
    rw [LinearMap.det_toLin', hdet]
  have hdpos : 0 < a * c * m * Q := by positivity
  let g : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  let B : Set (Fin 3 → ℝ) := g ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)
  let s : Set (Fin 3 → ℝ) := f ⁻¹' B
  have hBvol : volume B = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := r)).nullMeasurableSet
    rw [EuclideanSpace.volume_ball_fin_three] at h1
    exact h1
  have hsvol : volume s =
      ENNReal.ofReal |(a * c * m * Q)⁻¹| * (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    have h1 := Measure.addHaar_preimage_linearMap (volume : Measure (Fin 3 → ℝ)) (f := f)
      (by rw [hfdet]; exact hdpos.ne') B
    rw [hfdet, hBvol] at h1
    exact h1
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) (volume : Measure (Fin 3 → ℝ))
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  have h_symm : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    simp only [s, B, Set.mem_preimage, mem_ball_zero_iff, map_neg, norm_neg] at hv ⊢
    exact hv
  have h_conv : Convex ℝ s :=
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).linear_preimage g).linear_preimage f
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s := by
    rw [hF, hsvol, Module.finrank_fin_fun, one_mul, ← ENNReal.ofReal_pow hr0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [abs_of_pos (by positivity)]
    have hac : (a * c) ^ 2 = m * Q := by rw [mul_pow, ha2, hc2]; ring
    have hr3 : r ^ 3 = 2 * (a * c) ^ 2 * r := by
      have : r ^ 3 = r ^ 2 * r := by ring
      rw [this, hr2, hac]; ring
    have hrac : 14 / 10 * (a * c) < r := by
      have h0 : 0 < a * c := by positivity
      by_contra hcon
      have hcon' := not_lt.mp hcon
      have h1 : r ^ 2 ≤ (14 / 10 * (a * c)) ^ 2 := by gcongr
      have h2 : (14 / 10 * (a * c)) ^ 2 = 196 / 100 * ((m : ℝ) * Q) := by
        rw [mul_pow, hac]; norm_num
      have hmQ : 0 < (m : ℝ) * Q := by positivity
      rw [hr2, h2] at h1
      nlinarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hden : a * c * m * Q = (a * c) ^ 3 := by
      have : a * c * m * Q = (a * c) * (m * Q) := by ring
      rw [this, ← hac]; ring
    rw [hden, hr3]
    have h0 : 0 < a * c := by positivity
    rw [show ((a * c) ^ 3)⁻¹ * (2 * (a * c) ^ 2 * r * (Real.pi * 4 / 3)) =
      (8 * (r * Real.pi)) / (3 * (a * c)) by field_simp; ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hcount : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
    infer_instance
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm h_conv hvol
  have hxmem := x.2
  have hint := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ (x : Fin 3 → ℝ)).mp hxmem
  obtain ⟨n0, hn0⟩ := hint 0
  obtain ⟨n1, hn1⟩ := hint 1
  obtain ⟨n2, hn2⟩ := hint 2
  rw [Pi.basisFun_repr] at hn0 hn1 hn2
  simp only [algebraMap_int_eq, eq_intCast] at hn0 hn1 hn2
  refine ⟨n0, n1, n2, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    apply Subtype.ext
    funext i
    fin_cases i
    · simp [← hn0, h0]
    · simp [← hn1, h1]
    · simp [← hn2, h2]
  · have hnorm : ‖g (f (x : Fin 3 → ℝ))‖ < r := by
      simpa [s, B] using hxs
    have hsq : ‖g (f (x : Fin 3 → ℝ))‖ ^ 2 < r ^ 2 := by
      gcongr
    rw [EuclideanSpace.real_norm_sq_eq, hr2, Fin.sum_univ_three] at hsq
    have e0 : (g (f (x : Fin 3 → ℝ))) 0 = a * Q * n0 + a * b * n1 + a * m * n2 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1, hn2]
    have e1 : (g (f (x : Fin 3 → ℝ))) 1 = Q * n0 + b * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1]
    have e2 : (g (f (x : Fin 3 → ℝ))) 2 = c * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn1]
    rw [e0, e1, e2] at hsq
    have key : ((Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2) <
        2 * m * Q := by
      have : (a * Q * n0 + a * b * n1 + a * m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + (c * n1) ^ 2 =
          (Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2 := by
        rw [← ha2, ← hc2]; ring
      rw [← this]; exact hsq
    exact_mod_cast key

/-- The heart of the three-square theorem: from the auxiliary data `Q, b, h` to a
representation of the squarefree number `m`. -/
private lemma three_squares_core (m Q : ℕ) (b h : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) (hm : Squarefree m)
    (hQm : m ∣ Q + 1) (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q)
    (hb : (Q : ℤ) * h = b ^ 2 + m) : S3 m := by
  obtain ⟨x, y, z, hne, hlt⟩ := mink m Q b hm0 hQ0
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ0
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm0
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = Q * x + b * y := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = e + m * z := ⟨_, rfl⟩
  obtain ⟨Gi, hGi⟩ : ∃ Gi : ℤ, Gi = Q * x ^ 2 + 2 * b * x * y + h * y ^ 2 := ⟨_, rfl⟩
  have hlt' : (Q : ℤ) * R ^ 2 + e ^ 2 + m * y ^ 2 < 2 * m * Q := by
    rw [hR, he]; exact hlt
  have hQG : (Q : ℤ) * Gi = e ^ 2 + m * y ^ 2 := by
    rw [hGi, he]; linear_combination y ^ 2 * hb
  have hG0 : 0 ≤ Gi := by
    by_contra hneg
    have h1 : (Q : ℤ) * Gi < 0 := mul_neg_of_pos_of_neg hQz (lt_of_not_ge hneg)
    have h2 : 0 ≤ e ^ 2 + (m : ℤ) * y ^ 2 := by positivity
    linarith
  have hF2 : R ^ 2 + Gi < 2 * m := by
    by_contra hcon
    have h1 : (Q : ℤ) * (2 * m) ≤ Q * (R ^ 2 + Gi) :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) hQz.le
    nlinarith
  have hFpos : 0 < R ^ 2 + Gi := by
    by_contra hcon
    have hR2 : R ^ 2 = 0 := by nlinarith [sq_nonneg R]
    have hGi0 : Gi = 0 := by nlinarith [sq_nonneg R]
    have hR0 : R = 0 := by simpa using hR2
    have hsum : e ^ 2 + (m : ℤ) * y ^ 2 = 0 := by rw [← hQG, hGi0]; ring
    have hy0 : y = 0 := by
      by_contra hy
      have h1 : 0 < y ^ 2 := by positivity
      have h2 : 0 < (m : ℤ) * y ^ 2 := mul_pos hmz h1
      nlinarith [sq_nonneg e]
    have he0 : e = 0 := by
      rw [hy0] at hsum
      have : e ^ 2 = 0 := by linarith
      simpa using this
    have hx0 : x = 0 := by
      rw [he0, hy0] at he
      have h1 : (Q : ℤ) * x = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hQz.ne'
      · exact h2
    have hz0 : z = 0 := by
      rw [hR0, he0] at hR
      have h1 : (m : ℤ) * z = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hmz.ne'
      · exact h2
    exact hne ⟨hx0, hy0, hz0⟩
  obtain ⟨k, hk⟩ := hQm
  have hk' : (Q : ℤ) + 1 = m * k := by exact_mod_cast hk
  have hmF : (m : ℤ) ∣ R ^ 2 + Gi := by
    have h1 : (m : ℤ) ∣ Q * (R ^ 2 + Gi) := by
      refine ⟨k * e ^ 2 + 2 * Q * e * z + Q * m * z ^ 2 + y ^ 2, ?_⟩
      rw [hR]
      linear_combination hQG + e ^ 2 * hk'
    have hcop : IsCoprime (m : ℤ) (Q : ℤ) := ⟨k, -1, by linear_combination -hk'⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hFm : R ^ 2 + Gi = m := by
    obtain ⟨t, ht⟩ := hmF
    have ht0 : 0 < t := by
      by_contra hcon
      have : (m : ℤ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmz.le (not_lt.mp hcon)
      linarith
    have ht2 : t < 2 := by
      by_contra hcon
      have : (m : ℤ) * 2 ≤ m * t := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hmz.le
      linarith
    have ht1 : t = 1 := by omega
    rw [ht, ht1, mul_one]
  obtain ⟨G, hG⟩ : ∃ G : ℕ, (G : ℤ) = Gi := ⟨Gi.toNat, Int.toNat_of_nonneg hG0⟩
  obtain ⟨u, w, huw⟩ := form_is_two_squares m Q hQ0 hm ⟨k, hk⟩ hQ G R e y
    (by rw [hG]; exact hFm.symm) (by rw [hG]; exact hQG) ⟨z, by rw [hR]; ring⟩
  refine ⟨R.natAbs, u, w, ?_⟩
  have hcast : ((R.natAbs ^ 2 + u ^ 2 + w ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
    have hG' : (G : ℤ) = (u : ℤ) ^ 2 + (w : ℤ) ^ 2 := by exact_mod_cast huw
    push_cast
    rw [sq_abs]
    linarith
  exact_mod_cast hcast

/-- A square root of `-m` modulo `q` gives an integer `b` with `q ∣ b ^ 2 + m`. -/
private lemma exists_sq_add_dvd (q : ℕ) (m : ℤ) (hsq : IsSquare ((-m : ℤ) : ZMod q)) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + m := by
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨b, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  linear_combination -hr

/-- If `m ∣ a + 1` then the Jacobi symbols of `a` and `-1` over `m` agree. -/
private lemma jacobi_eq_neg_one (a : ℤ) (m : ℕ) (hdvd : (m : ℤ) ∣ a + 1) :
    jacobiSym a m = jacobiSym (-1) m := by
  apply jacobiSym.mod_left'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have : a - -1 = a + 1 := by ring
  rw [this]; exact hdvd

/-- Case `m ≡ 1 (mod 4)`. -/
private lemma exists_aux_one (m : ℕ) (hm4 : m % 4 = 1) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 1 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (8 * (j : ℤ) + 1) ((4 * (4 * j + 1) : ℕ) : ℤ) :=
    ⟨-(8 * j + 3), 4 * j + 1, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (4 * j + 1) * t := ⟨_, rfl⟩
  have hq4 : q % 4 = 1 := by
    have : (q : ℤ) = 8 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
    omega
  have hdvd : ((4 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 - 4 * t, by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (4 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 1 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 1 : ℕ) : ℤ) = (-1) * ((4 * j + 1 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,
      jacobi_eq_neg_one _ _ hdvd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₄_nat_one_mod_four (by omega)]
    norm_num
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 1 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Legendre representation for the squarefree core used below. -/
theorem squarefree_one {m : ℕ} (hm : Squarefree m) (hr : m % 4 = 1) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  obtain ⟨Q, b, c, hQ, hd, hb, hs⟩ := exists_aux_one m hr
  exact three_squares_core m Q b c (by omega) hQ hm hd hb hs

end A187054.Legendre

namespace A187054

private def Positive (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = x ^ 2 + y ^ 2 + z ^ 2

private def Paired (n : ℕ) : Prop := Positive n ∨ Positive (2 * n)

private lemma positive_of_int {n : ℕ} (a b c : ℤ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : (n : ℤ) = a ^ 2 + b ^ 2 + c ^ 2) :
    Positive n := by
  refine ⟨a.natAbs, b.natAbs, c.natAbs, Int.natAbs_pos.mpr ha, Int.natAbs_pos.mpr hb,
    Int.natAbs_pos.mpr hc, ?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  simpa only [sq_abs] using h

private lemma scale_positive {n : ℕ} (k : ℕ) (hk : 0 < k) (h : Positive n) :
    Positive (k ^ 2 * n) := by
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := h
  exact ⟨k * x, k * y, k * z, by positivity, by positivity, by positivity, by ring⟩

private lemma scale_paired {n : ℕ} (k : ℕ) (hk : 0 < k) (h : Paired n) :
    Paired (k ^ 2 * n) := by
  rcases h with h | h
  · exact Or.inl (scale_positive k hk h)
  · exact Or.inr (by simpa only [mul_left_comm] using scale_positive k hk h)

/-- Reflect (a,b,0) in the plane perpendicular to (1,1,1). -/
private lemma reflect {n : ℕ} (a b : ℤ) (hn : (n : ℤ) = a ^ 2 + b ^ 2)
    (hd : 3 ∣ a + b) (hs : a + b ≠ 0) (ha : a ≠ 2 * b) (hb : b ≠ 2 * a) : Positive n := by
  obtain ⟨u, hu⟩ := hd
  refine positive_of_int (a - 2 * u) (b - 2 * u) (2 * u) (by omega) (by omega) (by omega) ?_
  rw [hn]
  linear_combination 4 * u * hu

/-- If a = 3u then 2(a²+b²) = (b+u)² + (b-u)² + (4u)². -/
private lemma double_of_three {a b n : ℕ} (hn : n = a ^ 2 + b ^ 2) (ha : a ≠ 0)
    (hpar : a % 2 ≠ b % 2) (hd : 3 ∣ a) : Positive (2 * n) := by
  obtain ⟨u, rfl⟩ := hd
  refine positive_of_int ((b : ℤ) + u) ((b : ℤ) - u) (4 * (u : ℤ)) (by omega) (by omega)
    (by omega) ?_
  rw [hn]
  push_cast
  ring

private lemma square_mod_two (x : ℕ) : x ^ 2 % 2 = x % 2 := by
  rw [Nat.pow_mod]
  have hx := Nat.mod_lt x (by decide : 0 < 2)
  interval_cases x % 2 <;> decide

/-- The only binary directions where the construction can fail are
the coordinate axes and the slopes 2 and 1/2. -/
private lemma from_binary {n a b : ℕ} (hn : n = a ^ 2 + b ^ 2) (hm : n % 4 = 1)
    (avoid : ∀ t : ℕ, t ∣ a → t ∣ b → (n = t ^ 2 ∨ n = 5 * t ^ 2) → False) : Paired n := by
  have hn2 : (a ^ 2 % 2 + b ^ 2 % 2) % 2 = 1 := by rw [← Nat.add_mod, ← hn]; omega
  rw [square_mod_two, square_mod_two] at hn2
  have hpar : a % 2 ≠ b % 2 := by omega
  by_cases ha : a = 0
  · subst a
    exact (avoid b (dvd_zero _) dvd_rfl (Or.inl (by simpa using hn))).elim
  by_cases hb : b = 0
  · subst b
    exact (avoid a dvd_rfl (dvd_zero _) (Or.inl (by simpa using hn))).elim
  by_cases h1 : a = 2 * b
  · exact (avoid b (h1 ▸ dvd_mul_left b 2) dvd_rfl (Or.inr (by rw [hn, h1]; ring))).elim
  by_cases h2 : b = 2 * a
  · exact (avoid a dvd_rfl (h2 ▸ dvd_mul_left a 2) (Or.inr (by rw [hn, h2]; ring))).elim
  by_cases h3a : 3 ∣ a
  · exact Or.inr (double_of_three hn ha hpar h3a)
  by_cases h3b : 3 ∣ b
  · exact Or.inr (double_of_three (by simpa [add_comm] using hn) hb hpar.symm h3b)
  have he : (n : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast hn
  by_cases hd : (3 : ℤ) ∣ (a : ℤ) + b
  · exact Or.inl (reflect a b he hd (by omega) (by omega) (by omega))
  · have hd' : (3 : ℤ) ∣ (a : ℤ) - b := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
      rw [Int.dvd_iff_emod_eq_zero, Int.add_emod] at hd
      have ha3 : (a : ℤ) % 3 = 1 ∨ (a : ℤ) % 3 = 2 := by omega
      have hb3 : (b : ℤ) % 3 = 1 ∨ (b : ℤ) % 3 = 2 := by omega
      rcases ha3 with ha3 | ha3 <;> rcases hb3 with hb3 | hb3 <;> simp_all
    exact Or.inl (reflect a (-(b : ℤ)) (by simpa using he) (by simpa [sub_eq_add_neg] using hd')
      (by omega) (by omega) (by omega))

private lemma from_three {n x y z : ℕ} (hn : n = x ^ 2 + y ^ 2 + z ^ 2) (hm : n % 4 = 1)
    (avoid : ∀ t : ℕ, t ∣ x → t ∣ y → t ∣ z → (n = t ^ 2 ∨ n = 5 * t ^ 2) → False) :
    Paired n := by
  by_cases hx : x = 0
  · subst x
    exact from_binary (by simpa using hn) hm (fun t hy hz => avoid t (dvd_zero t) hy hz)
  by_cases hy : y = 0
  · subst y
    exact from_binary (by simpa using hn) hm (fun t hx hz => avoid t hx (dvd_zero t) hz)
  by_cases hz : z = 0
  · subst z
    exact from_binary (by simpa using hn) hm (fun t hx hy => avoid t hx hy (dvd_zero t))
  exact Or.inl ⟨x, y, z, by omega, by omega, by omega, hn⟩

/-- Arrange a four-square decomposition of a prime so that each pair has positive norm. -/
private lemma split_norm {p : ℕ} (hp : p.Prime) :
    ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) ∧ 0 < a ^ 2 + b ^ 2 ∧ 0 < c ^ 2 + d ^ 2 := by
  obtain ⟨a, b, c, d, he⟩ := hp.sum_four_squares
  have nonsquare (k : ℕ) : k ^ 2 ≠ p := fun h =>
    hp.prime.not_isSquare ⟨k, by simpa [pow_two] using h.symm⟩
  have pack (a b c d : ℕ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = p)
      (h₁ : 0 < a ^ 2 + b ^ 2) (h₂ : 0 < c ^ 2 + d ^ 2) :
      ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) ∧ 0 < a ^ 2 + b ^ 2 ∧ 0 < c ^ 2 + d ^ 2 :=
    ⟨a, b, c, d, by exact_mod_cast h, by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  by_cases h : 0 < a ^ 2 + b ^ 2 ∧ 0 < c ^ 2 + d ^ 2
  · exact pack a b c d he h.1 h.2
  have := nonsquare a
  have := nonsquare b
  have := nonsquare c
  have := nonsquare d
  exact pack a c b d (by omega) (by omega) (by omega)

/-- For q of norm p, the pure quaternion q v q̄ has norm p² times the norm of v.
Taking v = (1,±u,0), at least one sign gives a first coordinate nonzero modulo p. -/
private lemma quaternion_lift {p e : ℕ} (hp : p.Prime) (ho : p % 2 = 1)
    (u : ℤ) (he : (e : ℤ) = 1 + u ^ 2) :
    ∃ x y z : ℕ, e * p ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧ ¬ p ∣ x := by
  obtain ⟨a, b, c, d, hn, hab, hcd⟩ := split_norm hp
  let A := a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2
  let B := 2 * (b * c - a * d)
  have hA : ¬ (p : ℤ) ∣ A := by
    intro h
    have hsmall : |A| < (p : ℤ) := by
      apply abs_lt.mpr
      dsimp [A]
      constructor <;> linarith
    have hz := Int.eq_zero_of_abs_lt_dvd h hsmall
    dsimp [A] at hz
    omega
  have htwo : ¬ (p : ℤ) ∣ 2 := by
    have hp2 := hp.two_le
    exact_mod_cast (show ¬ p ∣ 2 by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega)
  obtain ⟨t, ht, hgood⟩ : ∃ t : ℤ, t ^ 2 = u ^ 2 ∧ ¬ (p : ℤ) ∣ A + t * B := by
    by_cases h : (p : ℤ) ∣ A + u * B
    · refine ⟨-u, by ring, ?_⟩
      intro hneg
      have hd : (p : ℤ) ∣ 2 * A := by
        rw [show 2 * A = (A + u * B) + (A + (-u) * B) by ring]
        exact dvd_add h hneg
      exact hA (((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd).resolve_left htwo)
    · exact ⟨u, rfl, h⟩
  let X := A + t * B
  let Y := 2 * (b * c + a * d) + t * (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2)
  let Z := 2 * (b * d - a * c) + t * (2 * (c * d + a * b))
  have norm_id : X ^ 2 + Y ^ 2 + Z ^ 2 = (1 + t ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 := by
    dsimp [X, Y, Z, A, B]
    ring
  refine ⟨X.natAbs, Y.natAbs, Z.natAbs, ?_, ?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    simp only [sq_abs, norm_id, hn, ht, he]
  · intro h
    exact hgood (Int.natAbs_dvd_natAbs.mp (by simpa [X] using h))

private lemma prime_at_exception {p t n : ℕ} (hp : p.Prime) (hd : p ^ 2 ∣ n)
    (hn : n = t ^ 2 ∨ n = 5 * t ^ 2) : p ∣ t := by
  have hp1 : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
  apply hp.dvd_of_dvd_pow (n := 2)
  rcases hn with rfl | rfl
  · exact hp1
  · by_cases hf : p = 5
    · subst p
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) (by simpa [pow_two] using hd)
    · exact (hp.dvd_mul.mp hp1).resolve_left (fun h =>
        hf ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h))

private lemma odd_square_mod_four {p : ℕ} (h : p % 2 = 1) : p ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod with h | h <;> rw [h]

private lemma prime_pair {e p : ℕ} (he : e = 1 ∨ e = 5) (hp : p.Prime) (ho : p % 2 = 1) :
    Paired (e * p ^ 2) := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ, (e : ℤ) = 1 + u ^ 2 := by
    rcases he with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
  obtain ⟨x, y, z, hn, hpx⟩ := quaternion_lift hp ho u hu
  have hr : (e * p ^ 2) % 4 = 1 := by
    rw [Nat.mul_mod, odd_square_mod_four ho]
    rcases he with rfl | rfl <;> decide
  refine from_three hn hr (fun t hx _ _ ht => ?_)
  exact hpx ((prime_at_exception hp (dvd_mul_left _ _) ht).trans hx)

/-- Every 1 mod 4 integer above 5 has a positive triple, either at its
own norm or after doubling the norm. -/
theorem paired_of_one_mod_four {m : ℕ} (hm : 5 < m) (hr : m % 4 = 1) : Paired m := by
  obtain ⟨e, k, hk, hsf⟩ := Nat.sq_mul_squarefree m
  have ho : k % 2 = 1 := by
    by_contra! h
    obtain ⟨d, rfl⟩ : 2 ∣ k := by omega
    have h4 : 4 ∣ m := ⟨d ^ 2 * e, by rw [← hk]; ring⟩
    omega
  have her : e % 4 = 1 := by
    rw [← hk, Nat.mul_mod, odd_square_mod_four ho, one_mul, Nat.mod_mod] at hr
    exact hr
  have hkpos : 0 < k := by omega
  by_cases he : e = 1 ∨ e = 5
  · have hk1 : k ≠ 1 := by
      rintro rfl
      rcases he with rfl | rfl <;> norm_num at hk <;> omega
    obtain ⟨p, hp, d, hkd⟩ := Nat.exists_prime_and_dvd hk1
    have hpodd : p % 2 = 1 := by
      apply hp.eq_two_or_odd.resolve_left
      rintro rfl
      omega
    have hdpos : 0 < d := Nat.pos_of_ne_zero (fun hz =>
      (Nat.ne_of_gt hkpos) (hkd.trans (by rw [hz, Nat.mul_zero])))
    have heq : m = d ^ 2 * (e * p ^ 2) := by rw [← hk, hkd]; ring
    rw [heq]
    exact scale_paired d hdpos (prime_pair he hp hpodd)
  · obtain ⟨x, y, z, hn⟩ := Legendre.squarefree_one hsf her
    rw [← hk]
    apply scale_paired k hkpos
    refine from_three hn.symm her (fun t _ _ _ ht => ?_)
    have hd : t * t ∣ e := by
      rcases ht with ht | ht
      · rw [ht, pow_two]
      · rw [ht, pow_two]
        exact dvd_mul_left _ _
    have ht1 := Nat.isUnit_iff.mp (hsf t hd)
    subst t
    exact he (by simpa using ht)

end A187054

theorem OMA.solution : OMA.R_oeis_a187054_R1.H2 := by
  intro m hm hr
  exact A187054.paired_of_one_mod_four (by omega) hr
