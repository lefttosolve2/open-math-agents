import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2
import Mathlib

/-!
Step `Erdos1107.erdos_1107.variants.two.R2.H2.R2.H3`: hypothesis `H3` of reduction
`Erdos1107.erdos_1107.variants.two.R2.H2.R2`.

Credit: @kili1.
Reuses the merged Ankeny/Minkowski proof of Legendre's three-square theorem from
`proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean` by @R0kett
(crediting @amurthy04 and @JamesSlash).
-/

open MeasureTheory

namespace OMA1107R2H1Legendre

/-- `k` is a sum of three natural squares. -/
def S3 (k : ℕ) : Prop := ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k

/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → S3 m) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → S3 k := by
  intro k hk
  obtain ⟨m, s, hsm, hm⟩ := Nat.sq_mul_squarefree k
  have hs : s % 2 = 1 := by
    by_contra hs
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
    have : k = 4 * (t ^ 2 * m) := by rw [← hsm]; ring
    omega
  have hs8 : s ^ 2 % 8 = 1 := by
    have h8 : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
    rcases h8 with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hmk : m % 8 = k % 8 := by
    rw [← hsm, Nat.mul_mod, hs8]; simp
  obtain ⟨x, y, z, hxyz⟩ := T m hm (by omega)
  exact ⟨s * x, s * y, s * z, by rw [← hsm, ← hxyz]; ring⟩



lemma dvd_of_dvd_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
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

lemma even_padicValNat_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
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

lemma form_is_two_squares (m Q : ℕ) (hQ0 : 0 < Q) (hm : Squarefree m) (hQm : m ∣ Q + 1)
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



lemma mink (m Q : ℕ) (b : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) :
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
lemma three_squares_core (m Q : ℕ) (b h : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) (hm : Squarefree m)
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
lemma exists_sq_add_dvd (q : ℕ) (m : ℤ) (hsq : IsSquare ((-m : ℤ) : ZMod q)) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + m := by
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨b, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  linear_combination -hr

/-- If `m ∣ a + 1` then the Jacobi symbols of `a` and `-1` over `m` agree. -/
lemma jacobi_eq_neg_one (a : ℤ) (m : ℕ) (hdvd : (m : ℤ) ∣ a + 1) :
    jacobiSym a m = jacobiSym (-1) m := by
  apply jacobiSym.mod_left'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have : a - -1 = a + 1 := by ring
  rw [this]; exact hdvd

/-- Case `m ≡ 1 (mod 4)`. -/
lemma exists_aux_one (m : ℕ) (hm4 : m % 4 = 1) :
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

/-- Case `m ≡ 2 (mod 4)`. -/
lemma exists_aux_two (m : ℕ) (hm4 : m % 4 = 2) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (4 * j + 2) : ℕ) : ℤ) :=
    ⟨4 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (2 * j + 1) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 8 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((4 * j + 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨1 - 4 * t, by push_cast; linear_combination -ht⟩
  have hdvd1 : ((2 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 * (1 - 4 * t), by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hm1odd : Odd (2 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 2 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 2 : ℕ) : ℤ) = (-1) * (2 * ((2 * j + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [h1, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd,
      ZMod.χ₄_nat_one_mod_four hq4, jacobiSym.at_two hqodd,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm1odd hq4,
      jacobi_eq_neg_one _ _ hdvd1, jacobiSym.at_neg_one hm1odd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
    have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj with hj | hj
    · have e1 : q % 8 = 1 := by omega
      have e2 : (2 * j + 1) % 4 = 1 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
    · have e1 : q % 8 = 5 := by omega
      have e2 : (2 * j + 1) % 4 = 3 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 2 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 3 (mod 8)`. -/
lemma exists_aux_three (m : ℕ) (hm8 : m % 8 = 3) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 8 * j + 3 := ⟨m / 8, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (8 * j + 3) : ℕ) : ℤ) :=
    ⟨8 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (8 * j + 3) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((8 * j + 3 : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 :=
    ⟨1 - 8 * t, by push_cast; linear_combination -2 * ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (8 * j + 3) := Nat.odd_iff.mpr (by omega)
  have hJq : jacobiSym (q : ℤ) (8 * j + 3) = 1 := by
    have h2 : jacobiSym (2 * (q : ℤ)) (8 * j + 3) = jacobiSym (-1) (8 * j + 3) :=
      jacobi_eq_neg_one _ _ hdvd
    rw [jacobiSym.mul_left, jacobiSym.at_two hmodd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h2
    have e1 : (8 * j + 3) % 8 = 3 := by omega
    have e2 : (8 * j + 3) % 4 = 3 := by omega
    have e3 : (8 * j + 3) % 2 = 1 := by omega
    simp [e1, e2, e3] at h2
    linarith
  have hJ : jacobiSym (-((8 * j + 3 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((8 * j + 3 : ℕ) : ℤ) = (-1) * ((8 * j + 3 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4, hJq]
    norm_num
  obtain ⟨b0, hb0⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  -- make `b` odd
  obtain ⟨b, hbodd, hb⟩ : ∃ b : ℤ, b % 2 = 1 ∧ (q : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    by_cases hpar : b0 % 2 = 1
    · exact ⟨b0, hpar, hb0⟩
    · refine ⟨b0 + q, by omega, ?_⟩
      obtain ⟨c, hc⟩ := hb0
      exact ⟨c + 2 * b0 + q, by linear_combination hc⟩
  have h2dvd : (2 : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    exact ⟨2 * k ^ 2 + 2 * k + 4 * j + 2, by rw [hk]; push_cast; ring⟩
  have hcop2 : IsCoprime (2 : ℤ) (q : ℤ) := by
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (q : ℤ) = 2 * s + 1 := ⟨(q : ℤ) / 2, by omega⟩
    exact ⟨-s, 1, by rw [hs]; ring⟩
  obtain ⟨h, hh⟩ := hcop2.mul_dvd h2dvd hb
  refine ⟨2 * q, b, h, by have := hq.pos; omega, ?_, ?_, by push_cast at hh ⊢; linarith⟩
  · have : ((8 * j + 3 : ℕ) : ℤ) ∣ ((2 * q + 1 : ℕ) : ℤ) := by
      push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    rcases (Nat.Prime.dvd_mul hp).mp hpq with h2 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
      omega

/-- **Legendre's three-square theorem** for squarefree numbers. -/
theorem three_squares_squarefree (m : ℕ) (hm : Squarefree m)
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : S3 m := by
  have hm0 : 0 < m := by omega
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb



/-- Full sufficiency of Legendre's three-square theorem for all `n : ℕ`. -/
theorem legendre_three_squares :
    ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → S3 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hne
    rcases n.eq_zero_or_pos with rfl | hpos
    · exact ⟨0, 0, 0, by norm_num⟩
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm_lt : m < 4 * m := by omega
      have hm_ne : ∀ a b : ℕ, m ≠ 4 ^ a * (8 * b + 7) := by
        intro a b hm
        apply hne (a + 1) b
        rw [hm, pow_succ]
        ring
      obtain ⟨x, y, z, hxyz⟩ := ih m hm_lt hm_ne
      exact ⟨2 * x, 2 * y, 2 * z, by linarith [hxyz]⟩
    · have hmod8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6 := by
        have hnot4 : n % 4 ≠ 0 := fun h0 => h4 (Nat.dvd_of_mod_eq_zero h0)
        have hnot7 : n % 8 ≠ 7 := by
          intro h7
          apply hne 0 (n / 8)
          simp only [pow_zero, one_mul]
          omega
        omega
      exact three_squares_of_squarefree three_squares_squarefree n hmod8

end OMA1107R2H1Legendre


namespace Erdos1107R2H2R2H3

open OMA.R_Erdos1107_erdos_1107_variants_two_R2 (full_sq full_cube_mul_sq)

/-- Odd numbers not congruent to 7 mod 8 are not of the form 4^a * (8*b + 7). -/
lemma not_exc_of_mod8 (n : ℕ) (hn : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5) :
    ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7) := by
  intro a b h
  cases a with
  | zero =>
    simp only [pow_zero, one_mul] at h
    omega
  | succ a =>
    rw [pow_succ, Nat.mul_right_comm] at h
    omega

/-- Any odd number not congruent to 7 mod 8 is a sum of three natural squares. -/
lemma three_squares_of_mod8 (n : ℕ) (hn : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n :=
  OMA1107R2H1Legendre.legendre_three_squares n (not_exc_of_mod8 n hn)

/-- If three integer squares sum to a multiple of 5, one of them is divisible by 5. -/
lemma five_dvd_coordinate_int {x y z : ℤ} (h : (5 : ℤ) ∣ x ^ 2 + y ^ 2 + z ^ 2) :
    (5 : ℤ) ∣ x ∨ (5 : ℤ) ∣ y ∨ (5 : ℤ) ∣ z := by
  have hx : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  have hy : y % 5 = 0 ∨ y % 5 = 1 ∨ y % 5 = 2 ∨ y % 5 = 3 ∨ y % 5 = 4 := by omega
  have hz : z % 5 = 0 ∨ z % 5 = 1 ∨ z % 5 = 2 ∨ z % 5 = 3 ∨ z % 5 = 4 := by omega
  have h0 : (x ^ 2 + y ^ 2 + z ^ 2) % 5 = 0 := Int.emod_eq_zero_of_dvd h
  have hmod : ((x % 5) ^ 2 + (y % 5) ^ 2 + (z % 5) ^ 2) % 5 = 0 := by
    have h1 : (x ^ 2 + y ^ 2 + z ^ 2) % 5 = ((x % 5) ^ 2 + (y % 5) ^ 2 + (z % 5) ^ 2) % 5 := by
      simp [Int.add_emod, Int.mul_emod, pow_two]
    omega
  rcases hx with hx | hx | hx | hx | hx <;>
  rcases hy with hy | hy | hy | hy | hy <;>
  rcases hz with hz | hz | hz | hz | hz
  all_goals first
    | (left; exact Int.dvd_of_emod_eq_zero hx)
    | (right; left; exact Int.dvd_of_emod_eq_zero hy)
    | (right; right; exact Int.dvd_of_emod_eq_zero hz)
    | (rw [hx, hy, hz] at hmod; norm_num at hmod)

/-- Dividing X^2 + Y^2 + (25*W)^2 = 5*N by 5 produces U^2 + V^2 + 125*W^2 = N. -/
lemma div_five_two_squares {N : ℕ} {X Y Z : ℤ}
    (hsum : X ^ 2 + Y ^ 2 + Z ^ 2 = 5 * (N : ℤ))
    (hZ : (25 : ℤ) ∣ Z) :
    ∃ U V W : ℕ, U ^ 2 + V ^ 2 + 125 * W ^ 2 = N := by
  obtain ⟨W, rfl⟩ := hZ
  have h5xy : (5 : ℤ) ∣ X ^ 2 + Y ^ 2 := by
    refine ⟨(N : ℤ) - 125 * W ^ 2, ?_⟩
    linarith
  have hprod : (5 : ℤ) ∣ (X - 2 * Y) * (X + 2 * Y) := by
    obtain ⟨m, hm⟩ := h5xy
    refine ⟨m - Y ^ 2, ?_⟩
    linear_combination hm
  have h5p : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
  have finish (A B : ℤ) (hAB : A ^ 2 + B ^ 2 = X ^ 2 + Y ^ 2) (hdiv : (5 : ℤ) ∣ A - 2 * B) :
      ∃ U V W : ℕ, U ^ 2 + V ^ 2 + 125 * W ^ 2 = N := by
    obtain ⟨U, hU⟩ := hdiv
    have h25 : (25 : ℤ) ∣ (A - 2 * B) ^ 2 + (2 * A + B) ^ 2 := by
      obtain ⟨m, hm⟩ := h5xy
      refine ⟨m, ?_⟩
      linear_combination 5 * hAB + 5 * hm
    have h25b : (25 : ℤ) ∣ (2 * A + B) ^ 2 := by
      have h1 : (25 : ℤ) ∣ (A - 2 * B) ^ 2 := ⟨U ^ 2, by rw [hU]; ring⟩
      have h2 := dvd_sub h25 h1
      simpa using h2
    have h5b2 : (5 : ℤ) ∣ (2 * A + B) ^ 2 := dvd_trans (by decide : (5 : ℤ) ∣ 25) h25b
    have h5b : (5 : ℤ) ∣ 2 * A + B := h5p.dvd_of_dvd_pow h5b2
    obtain ⟨V, hV⟩ := h5b
    refine ⟨U.natAbs, V.natAbs, W.natAbs, ?_⟩
    have hcast : ((U.natAbs ^ 2 + V.natAbs ^ 2 + 125 * W.natAbs ^ 2 : ℕ) : ℤ) = (N : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs, sq_abs]
      have hkey : 25 * (U ^ 2 + V ^ 2) = 5 * (A ^ 2 + B ^ 2) := by
        have h1 : (5 * U) ^ 2 + (5 * V) ^ 2 = 5 * (A ^ 2 + B ^ 2) := by
          rw [← hU, ← hV]; ring
        linarith
      linarith
    exact_mod_cast hcast
  rcases h5p.dvd_or_dvd hprod with h1 | h2
  · exact finish X Y rfl h1
  · exact finish X (-Y) (by ring) (by simpa [sub_neg_eq_add] using h2)

/-- Multiplying X^2 + Y^2 + (5*W)^2 = N by 5 produces U^2 + V^2 + 125*W^2 = 5*N. -/
lemma mul_five_two_squares {N : ℕ} {X Y Z : ℤ}
    (hsum : X ^ 2 + Y ^ 2 + Z ^ 2 = (N : ℤ))
    (hZ : (5 : ℤ) ∣ Z) :
    ∃ U V W : ℕ, U ^ 2 + V ^ 2 + 125 * W ^ 2 = 5 * N := by
  obtain ⟨W, rfl⟩ := hZ
  let U : ℤ := X - 2 * Y
  let V : ℤ := 2 * X + Y
  refine ⟨U.natAbs, V.natAbs, W.natAbs, ?_⟩
  have hcast : ((U.natAbs ^ 2 + V.natAbs ^ 2 + 125 * W.natAbs ^ 2 : ℕ) : ℤ) = ((5 * N : ℕ) : ℤ) := by
    push_cast
    rw [sq_abs, sq_abs, sq_abs]
    dsimp [U, V]
    linear_combination 5 * hsum
  exact_mod_cast hcast

/-- Quaternion conjugation on pure imaginary vectors (x, y, z) by q = (a, b, c, d). -/
def qConj (a b c d x y z : ℤ) : ℤ × ℤ × ℤ :=
  ((a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * x + 2 * (b * c - a * d) * y + 2 * (b * d + a * c) * z,
   2 * (b * c + a * d) * x + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) * y + 2 * (c * d - a * b) * z,
   2 * (b * d - a * c) * x + 2 * (c * d + a * b) * y + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * z)

lemma qConj_norm (a b c d x y z : ℤ) :
    let v := qConj a b c d x y z
    v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  simp only [qConj]
  ring

lemma qConj_even {a b c d x y z : ℤ} (h : (2 : ℤ) ∣ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :
    let v := qConj a b c d x y z
    (2 : ℤ) ∣ v.1 ∧ (2 : ℤ) ∣ v.2.1 ∧ (2 : ℤ) ∣ v.2.2 := by
  obtain ⟨k, hk⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(k - c ^ 2 - d ^ 2) * x + (b * c - a * d) * y + (b * d + a * c) * z, ?_⟩
    simp only [qConj]; linear_combination hk * x
  · refine ⟨(b * c + a * d) * x + (k - b ^ 2 - d ^ 2) * y + (c * d - a * b) * z, ?_⟩
    simp only [qConj]; linear_combination hk * y
  · refine ⟨(b * d - a * c) * x + (c * d + a * b) * y + (k - b ^ 2 - c ^ 2) * z, ?_⟩
    simp only [qConj]; linear_combination hk * z

def qConjHalf (a b c d x y z : ℤ) : ℤ × ℤ × ℤ :=
  let v := qConj a b c d x y z
  (v.1 / 2, v.2.1 / 2, v.2.2 / 2)

lemma qConjHalf_two_mul {a b c d x y z : ℤ} (h : (2 : ℤ) ∣ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :
    let w := qConjHalf a b c d x y z
    let v := qConj a b c d x y z
    2 * w.1 = v.1 ∧ 2 * w.2.1 = v.2.1 ∧ 2 * w.2.2 = v.2.2 := by
  obtain ⟨h1, h2, h3⟩ := qConj_even (x := x) (y := y) (z := z) h
  exact ⟨Int.mul_ediv_cancel' h1, Int.mul_ediv_cancel' h2, Int.mul_ediv_cancel' h3⟩

lemma qConjHalf_norm {a b c d p x y z : ℤ} (hp : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 2 * p) :
    let w := qConjHalf a b c d x y z
    w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = p ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  have hev : (2 : ℤ) ∣ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := ⟨p, hp⟩
  obtain ⟨h1, h2, h3⟩ := qConjHalf_two_mul (x := x) (y := y) (z := z) hev
  have hn := qConj_norm a b c d x y z
  rw [hp] at hn
  dsimp only at h1 h2 h3 hn ⊢
  have h4 : 4 * ((qConjHalf a b c d x y z).1 ^ 2 + (qConjHalf a b c d x y z).2.1 ^ 2 +
      (qConjHalf a b c d x y z).2.2 ^ 2) = 4 * (p ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)) := by
    have hs1 : (2 * (qConjHalf a b c d x y z).1) ^ 2 = (qConj a b c d x y z).1 ^ 2 := by rw [h1]
    have hs2 : (2 * (qConjHalf a b c d x y z).2.1) ^ 2 = (qConj a b c d x y z).2.1 ^ 2 := by rw [h2]
    have hs3 : (2 * (qConjHalf a b c d x y z).2.2) ^ 2 = (qConj a b c d x y z).2.2 ^ 2 := by rw [h3]
    linear_combination hs1 + hs2 + hs3 + hn
  linarith

/-- Four coordinate permutations of (a, b, c, d), preserving sum of squares. -/
def qGen (g : Fin 4) (a b c d : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  match g with
  | ⟨0, _⟩ => (a, b, c, d)
  | ⟨1, _⟩ => (b, a, c, d)
  | ⟨2, _⟩ => (c, b, a, d)
  | ⟨3, _⟩ => (d, b, c, a)

lemma qGen_norm (g : Fin 4) (a b c d : ℤ) :
    let q := qGen g a b c d
    q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  fin_cases g <;> simp [qGen] <;> ring

def applySeq (a b c d : ℤ) : List (Fin 4) → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | [], v => v
  | g :: gs, v =>
    let q := qGen g a b c d
    applySeq a b c d gs (qConj q.1 q.2.1 q.2.2.1 q.2.2.2 v.1 v.2.1 v.2.2)

lemma applySeq_norm {a b c d p : ℤ} (hp : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = p)
    (gs : List (Fin 4)) (v : ℤ × ℤ × ℤ) :
    let w := applySeq a b c d gs v
    w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = (p ^ gs.length) ^ 2 * (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) := by
  induction gs generalizing v with
  | nil => simp [applySeq]
  | cons g gs ih =>
    simp only [applySeq, List.length_cons]
    have hq := qGen_norm g a b c d
    have hstep := qConj_norm (qGen g a b c d).1 (qGen g a b c d).2.1 (qGen g a b c d).2.2.1 (qGen g a b c d).2.2.2 v.1 v.2.1 v.2.2
    rw [hq, hp] at hstep
    have hrec := ih (qConj (qGen g a b c d).1 (qGen g a b c d).2.1 (qGen g a b c d).2.2.1 (qGen g a b c d).2.2.2 v.1 v.2.1 v.2.2)
    dsimp only at hstep hrec ⊢
    rw [hrec, hstep]
    ring

def applySeqHalf (a b c d : ℤ) : List (Fin 4) → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | [], v => v
  | g :: gs, v =>
    let q := qGen g a b c d
    applySeqHalf a b c d gs (qConjHalf q.1 q.2.1 q.2.2.1 q.2.2.2 v.1 v.2.1 v.2.2)

lemma applySeqHalf_norm {a b c d p : ℤ} (hp : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 2 * p)
    (gs : List (Fin 4)) (v : ℤ × ℤ × ℤ) :
    let w := applySeqHalf a b c d gs v
    w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = (p ^ gs.length) ^ 2 * (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) := by
  induction gs generalizing v with
  | nil => simp [applySeqHalf]
  | cons g gs ih =>
    simp only [applySeqHalf, List.length_cons]
    have hq := qGen_norm g a b c d
    have hp' : (qGen g a b c d).1 ^ 2 + (qGen g a b c d).2.1 ^ 2 +
        (qGen g a b c d).2.2.1 ^ 2 + (qGen g a b c d).2.2.2 ^ 2 = 2 * p := by
      rw [hq, hp]
    have hstep := qConjHalf_norm (x := v.1) (y := v.2.1) (z := v.2.2) hp'
    have hrec := ih (qConjHalf (qGen g a b c d).1 (qGen g a b c d).2.1 (qGen g a b c d).2.2.1 (qGen g a b c d).2.2.2 v.1 v.2.1 v.2.2)
    dsimp only at hstep hrec ⊢
    rw [hrec, hstep]
    ring

/-- Quaternion conjugation over ZMod m. -/
def qConjZMod {m : ℕ} (a b c d x y z : ZMod m) : ZMod m × ZMod m × ZMod m :=
  ((a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * x + 2 * (b * c - a * d) * y + 2 * (b * d + a * c) * z,
   2 * (b * c + a * d) * x + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) * y + 2 * (c * d - a * b) * z,
   2 * (b * d - a * c) * x + 2 * (c * d + a * b) * y + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * z)

def qGenZMod {m : ℕ} (g : Fin 4) (a b c d : ZMod m) : ZMod m × ZMod m × ZMod m × ZMod m :=
  match g with
  | ⟨0, _⟩ => (a, b, c, d)
  | ⟨1, _⟩ => (b, a, c, d)
  | ⟨2, _⟩ => (c, b, a, d)
  | ⟨3, _⟩ => (d, b, c, a)

def applySeqZMod {m : ℕ} (a b c d : ZMod m) : List (Fin 4) → ZMod m × ZMod m × ZMod m → ZMod m × ZMod m × ZMod m
  | [], v => v
  | g :: gs, v =>
    let q := qGenZMod g a b c d
    applySeqZMod a b c d gs (qConjZMod q.1 q.2.1 q.2.2.1 q.2.2.2 v.1 v.2.1 v.2.2)

lemma qConjZMod_smul {m : ℕ} (u a b c d x y z : ZMod m) :
    let w := qConjZMod a b c d x y z
    qConjZMod a b c d (u * x) (u * y) (u * z) = (u * w.1, u * w.2.1, u * w.2.2) := by
  simp only [qConjZMod, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

lemma applySeqZMod_smul {m : ℕ} (u a b c d : ZMod m) (gs : List (Fin 4)) (x y z : ZMod m) :
    let w := applySeqZMod a b c d gs (x, y, z)
    applySeqZMod a b c d gs (u * x, u * y, u * z) = (u * w.1, u * w.2.1, u * w.2.2) := by
  induction gs generalizing x y z with
  | nil => simp [applySeqZMod]
  | cons g gs ih =>
    simp only [applySeqZMod]
    rw [qConjZMod_smul]
    exact ih _ _ _

lemma cast_qConj {m : ℕ} (a b c d x y z : ℤ) :
    let v := qConj a b c d x y z
    ((v.1 : ZMod m), (v.2.1 : ZMod m), (v.2.2 : ZMod m)) =
      qConjZMod (a : ZMod m) (b : ZMod m) (c : ZMod m) (d : ZMod m) (x : ZMod m) (y : ZMod m) (z : ZMod m) := by
  simp only [qConj, qConjZMod, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

lemma cast_applySeq {m : ℕ} (a b c d : ℤ) (gs : List (Fin 4)) (v : ℤ × ℤ × ℤ) :
    let w := applySeq a b c d gs v
    ((w.1 : ZMod m), (w.2.1 : ZMod m), (w.2.2 : ZMod m)) =
      applySeqZMod (a : ZMod m) (b : ZMod m) (c : ZMod m) (d : ZMod m) gs ((v.1 : ZMod m), (v.2.1 : ZMod m), (v.2.2 : ZMod m)) := by
  induction gs generalizing v with
  | nil => simp [applySeq, applySeqZMod]
  | cons g gs ih =>
    simp only [applySeq, applySeqZMod]
    rw [ih]
    have hg : ((qGen g a b c d).1 : ZMod m) = (qGenZMod g (a : ZMod m) (b : ZMod m) (c : ZMod m) (d : ZMod m)).1 ∧
        ((qGen g a b c d).2.1 : ZMod m) = (qGenZMod g (a : ZMod m) (b : ZMod m) (c : ZMod m) (d : ZMod m)).2.1 ∧
        ((qGen g a b c d).2.2.1 : ZMod m) = (qGenZMod g (a : ZMod m) (b : ZMod m) (c : ZMod m) (d : ZMod m)).2.2.1 ∧
        ((qGen g a b c d).2.2.2 : ZMod m) = (qGenZMod g (a : ZMod m) (b : ZMod m) (c : ZMod m) (d : ZMod m)).2.2.2 := by
      fin_cases g <;> simp [qGen, qGenZMod]
    rw [cast_qConj, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2]

lemma cast_qConjHalf_mod5 {a b c d x y z : ℤ} (h : (2 : ℤ) ∣ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :
    let w := qConjHalf a b c d x y z
    let u := qConjZMod (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) (x : ZMod 5) (y : ZMod 5) (z : ZMod 5)
    ((w.1 : ZMod 5), (w.2.1 : ZMod 5), (w.2.2 : ZMod 5)) = (3 * u.1, 3 * u.2.1, 3 * u.2.2) := by
  obtain ⟨h1, h2, h3⟩ := qConjHalf_two_mul (x := x) (y := y) (z := z) h
  have hc := cast_qConj (m := 5) a b c d x y z
  have hc1 : ((qConj a b c d x y z).1 : ZMod 5) =
      (qConjZMod (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) (x : ZMod 5) (y : ZMod 5) (z : ZMod 5)).1 :=
    congrArg Prod.fst hc
  have hc2 : ((qConj a b c d x y z).2.1 : ZMod 5) =
      (qConjZMod (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) (x : ZMod 5) (y : ZMod 5) (z : ZMod 5)).2.1 :=
    congrArg (fun p => p.2.1) hc
  have hc3 : ((qConj a b c d x y z).2.2 : ZMod 5) =
      (qConjZMod (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) (x : ZMod 5) (y : ZMod 5) (z : ZMod 5)).2.2 :=
    congrArg (fun p => p.2.2) hc
  simp only [Prod.mk.injEq]
  have mul3 (t s : ℤ) (ht : 2 * t = s) : (t : ZMod 5) = 3 * (s : ZMod 5) := by
    have h' : (2 : ZMod 5) * (t : ZMod 5) = (s : ZMod 5) := by
      simpa using congrArg (Int.cast (R := ZMod 5)) ht
    have h32 : (3 : ZMod 5) * 2 = 1 := by decide
    calc (t : ZMod 5) = 1 * (t : ZMod 5) := (one_mul _).symm
      _ = 3 * 2 * (t : ZMod 5) := by rw [h32]
      _ = 3 * (2 * (t : ZMod 5)) := by ring
      _ = 3 * (s : ZMod 5) := by rw [h']
  exact ⟨by rw [mul3 _ _ h1, hc1], by rw [mul3 _ _ h2, hc2], by rw [mul3 _ _ h3, hc3]⟩

lemma cast_applySeqHalf_mod5 {a b c d : ℤ} (h : (2 : ℤ) ∣ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
    (gs : List (Fin 4)) (v : ℤ × ℤ × ℤ) :
    let w := applySeqHalf a b c d gs v
    let u := applySeqZMod (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) gs ((v.1 : ZMod 5), (v.2.1 : ZMod 5), (v.2.2 : ZMod 5))
    ((w.1 : ZMod 5), (w.2.1 : ZMod 5), (w.2.2 : ZMod 5)) =
      ((3 : ZMod 5) ^ gs.length * u.1, (3 : ZMod 5) ^ gs.length * u.2.1, (3 : ZMod 5) ^ gs.length * u.2.2) := by
  induction gs generalizing v with
  | nil => simp [applySeqHalf, applySeqZMod]
  | cons g gs ih =>
    simp only [applySeqHalf, applySeqZMod, List.length_cons]
    have hq : (2 : ℤ) ∣ (qGen g a b c d).1 ^ 2 + (qGen g a b c d).2.1 ^ 2 +
        (qGen g a b c d).2.2.1 ^ 2 + (qGen g a b c d).2.2.2 ^ 2 := by
      rw [qGen_norm]; exact h
    have hrec := ih (qConjHalf (qGen g a b c d).1 (qGen g a b c d).2.1 (qGen g a b c d).2.2.1 (qGen g a b c d).2.2.2 v.1 v.2.1 v.2.2)
    have hstep := cast_qConjHalf_mod5 (x := v.1) (y := v.2.1) (z := v.2.2) hq
    have hg : ((qGen g a b c d).1 : ZMod 5) = (qGenZMod g (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5)).1 ∧
        ((qGen g a b c d).2.1 : ZMod 5) = (qGenZMod g (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5)).2.1 ∧
        ((qGen g a b c d).2.2.1 : ZMod 5) = (qGenZMod g (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5)).2.2.1 ∧
        ((qGen g a b c d).2.2.2 : ZMod 5) = (qGenZMod g (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5)).2.2.2 := by
      fin_cases g <;> simp [qGen, qGenZMod]
    dsimp only at hrec hstep ⊢
    rw [hrec, hstep, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2, applySeqZMod_smul]
    simp only [Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩

/-- Fast pure-Nat modular quaternion step for kernel decidability. -/
def qStepMod (m a b c d x y z : ℕ) : ℕ × ℕ × ℕ :=
  let M := m * m
  let r00 := (a * a + b * b + 2 * M - c * c - d * d) % m
  let r01 := (2 * (b * c + M - a * d)) % m
  let r02 := (2 * (b * d + a * c)) % m
  let r10 := (2 * (b * c + a * d)) % m
  let r11 := (a * a + c * c + 2 * M - b * b - d * d) % m
  let r12 := (2 * (c * d + M - a * b)) % m
  let r20 := (2 * (b * d + M - a * c)) % m
  let r21 := (2 * (c * d + a * b)) % m
  let r22 := (a * a + d * d + 2 * M - b * b - c * c) % m
  ((r00 * x + r01 * y + r02 * z) % m,
   (r10 * x + r11 * y + r12 * z) % m,
   (r20 * x + r21 * y + r22 * z) % m)

def qGenNat (g : Fin 4) (a b c d : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match g with
  | ⟨0, _⟩ => (a, b, c, d)
  | ⟨1, _⟩ => (b, a, c, d)
  | ⟨2, _⟩ => (c, b, a, d)
  | ⟨3, _⟩ => (d, b, c, a)

def applySeqMod (m a b c d : ℕ) : List (Fin 4) → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | [], v => v
  | g :: gs, v =>
    let q := qGenNat g a b c d
    applySeqMod m a b c d gs (qStepMod m q.1 q.2.1 q.2.2.1 q.2.2.2 v.1 v.2.1 v.2.2)

lemma qStepMod_cast {m : ℕ} [NeZero m] {a b c d x y z : ℕ}
    (ha : a < m) (hb : b < m) (hc : c < m) (hd : d < m) :
    let v := qStepMod m a b c d x y z
    ((v.1 : ZMod m), (v.2.1 : ZMod m), (v.2.2 : ZMod m)) =
      qConjZMod (a : ZMod m) (b : ZMod m) (c : ZMod m) (d : ZMod m) (x : ZMod m) (y : ZMod m) (z : ZMod m) := by
  have h1 : c * c ≤ a * a + b * b + 2 * (m * m) := by nlinarith
  have h2 : d * d ≤ a * a + b * b + 2 * (m * m) - c * c := by
    have : c * c + d * d ≤ 2 * (m * m) := by nlinarith
    omega
  have h3 : a * d ≤ b * c + m * m := by nlinarith
  have h4 : b * b ≤ a * a + c * c + 2 * (m * m) := by nlinarith
  have h5 : d * d ≤ a * a + c * c + 2 * (m * m) - b * b := by
    have : b * b + d * d ≤ 2 * (m * m) := by nlinarith
    omega
  have h6 : a * b ≤ c * d + m * m := by nlinarith
  have h7 : a * c ≤ b * d + m * m := by nlinarith
  have h8 : b * b ≤ a * a + d * d + 2 * (m * m) := by nlinarith
  have h9 : c * c ≤ a * a + d * d + 2 * (m * m) - b * b := by
    have : b * b + c * c ≤ 2 * (m * m) := by nlinarith
    omega
  simp only [qStepMod, qConjZMod, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h2, Nat.cast_sub h1,
      Nat.cast_sub h3, ZMod.natCast_self, mul_zero, add_zero, Nat.cast_ofNat]
    ring
  · simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h5, Nat.cast_sub h4,
      Nat.cast_sub h6, ZMod.natCast_self, mul_zero, add_zero, Nat.cast_ofNat]
    ring
  · simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h9, Nat.cast_sub h8,
      Nat.cast_sub h7, ZMod.natCast_self, mul_zero, add_zero, Nat.cast_ofNat]
    ring

lemma applySeqMod_cast {m : ℕ} [NeZero m] {a b c d : ℕ}
    (ha : a < m) (hb : b < m) (hc : c < m) (hd : d < m)
    (gs : List (Fin 4)) (v : ℕ × ℕ × ℕ) :
    let w := applySeqMod m a b c d gs v
    ((w.1 : ZMod m), (w.2.1 : ZMod m), (w.2.2 : ZMod m)) =
      applySeqZMod (a : ZMod m) (b : ZMod m) (c : ZMod m) (d : ZMod m) gs ((v.1 : ZMod m), (v.2.1 : ZMod m), (v.2.2 : ZMod m)) := by
  induction gs generalizing v with
  | nil => simp [applySeqMod, applySeqZMod]
  | cons g gs ih =>
    simp only [applySeqMod, applySeqZMod]
    rw [ih]
    have hq : (qGenNat g a b c d).1 < m ∧ (qGenNat g a b c d).2.1 < m ∧
        (qGenNat g a b c d).2.2.1 < m ∧ (qGenNat g a b c d).2.2.2 < m := by
      fin_cases g <;> simp [qGenNat, ha, hb, hc, hd]
    have hg : ((qGenNat g a b c d).1 : ZMod m) = (qGenZMod g (a : ZMod m) (b : ZMod m) (c : ZMod m) (d : ZMod m)).1 ∧
        ((qGenNat g a b c d).2.1 : ZMod m) = (qGenZMod g (a : ZMod m) (b : ZMod m) (c : ZMod m) (d : ZMod m)).2.1 ∧
        ((qGenNat g a b c d).2.2.1 : ZMod m) = (qGenZMod g (a : ZMod m) (b : ZMod m) (c : ZMod m) (d : ZMod m)).2.2.1 ∧
        ((qGenNat g a b c d).2.2.2 : ZMod m) = (qGenZMod g (a : ZMod m) (b : ZMod m) (c : ZMod m) (d : ZMod m)).2.2.2 := by
      fin_cases g <;> simp [qGenNat, qGenZMod]
    rw [qStepMod_cast hq.1 hq.2.1 hq.2.2.1 hq.2.2.2, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2]

def hasZeroNat (v : ℕ × ℕ × ℕ) : Bool :=
  v.1 == 0 || v.2.1 == 0 || v.2.2 == 0

def seqs5 : List (List (Fin 4)) :=
  [[0], [3], [2], [1], [3, 0], [2, 1], [1, 1]]

def starts5 : List (ℕ × ℕ × ℕ) :=
  [(1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2)]

def check5Triple (d norm a b c : ℕ) : Bool :=
  if (a * a + b * b + c * c + d * d) % 5 != norm then true
  else starts5.all fun st =>
    seqs5.any fun gs => hasZeroNat (applySeqMod 5 a b c d gs st)

def check5Pair (d norm : ℕ) : Bool :=
  (List.range 5).all fun a =>
    (List.range 5).all fun b =>
      (List.range 5).all fun c =>
        check5Triple d norm a b c

lemma check5_ok :
    check5Pair 2 2 = true ∧ check5Pair 4 3 = true ∧
    check5Pair 1 3 = true ∧ check5Pair 3 2 = true := by
  decide

lemma exists_seq_mod5 {d norm : ℕ} (hpair : check5Pair d norm = true)
    (a b c : ZMod 5) (hd : d < 5)
    (hnorm : (a.val * a.val + b.val * b.val + c.val * c.val + d * d) % 5 = norm)
    (st : ℕ × ℕ × ℕ) (hst : st ∈ starts5) :
    ∃ gs : List (Fin 4),
      let w := applySeqZMod a b c (d : ZMod 5) gs ((st.1 : ZMod 5), (st.2.1 : ZMod 5), (st.2.2 : ZMod 5))
      w.1 = 0 ∨ w.2.1 = 0 ∨ w.2.2 = 0 := by
  have ha : a.val ∈ List.range 5 := List.mem_range.mpr a.val_lt
  have hb : b.val ∈ List.range 5 := List.mem_range.mpr b.val_lt
  have hc : c.val ∈ List.range 5 := List.mem_range.mpr c.val_lt
  simp only [check5Pair, List.all_eq_true] at hpair
  have htr := hpair a.val ha b.val hb c.val hc
  simp only [check5Triple, bne_iff_ne, ne_eq, hnorm, not_true_eq_false, ↓reduceIte, List.all_eq_true] at htr
  have hst' := htr st hst
  rw [List.any_eq_true] at hst'
  obtain ⟨gs, _, hgs⟩ := hst'
  refine ⟨gs, ?_⟩
  have hcast := applySeqMod_cast (m := 5) a.val_lt b.val_lt c.val_lt hd gs st
  simp only [ZMod.natCast_zmod_val] at hcast
  simp only [hasZeroNat, Bool.or_eq_true, beq_iff_eq] at hgs
  have h1 : ((applySeqMod 5 a.val b.val c.val d gs st).1 : ZMod 5) =
      (applySeqZMod a b c (d : ZMod 5) gs ((st.1 : ZMod 5), (st.2.1 : ZMod 5), (st.2.2 : ZMod 5))).1 :=
    congrArg Prod.fst hcast
  have h2 : ((applySeqMod 5 a.val b.val c.val d gs st).2.1 : ZMod 5) =
      (applySeqZMod a b c (d : ZMod 5) gs ((st.1 : ZMod 5), (st.2.1 : ZMod 5), (st.2.2 : ZMod 5))).2.1 :=
    congrArg (fun p => p.2.1) hcast
  have h3 : ((applySeqMod 5 a.val b.val c.val d gs st).2.2 : ZMod 5) =
      (applySeqZMod a b c (d : ZMod 5) gs ((st.1 : ZMod 5), (st.2.1 : ZMod 5), (st.2.2 : ZMod 5))).2.2 :=
    congrArg (fun p => p.2.2) hcast
  rcases hgs with (h0 | h0) | h0
  · left; rw [← h1, h0]; simp
  · right; left; rw [← h2, h0]; simp
  · right; right; rw [← h3, h0]; simp

def seqs25 : List (List (Fin 4)) :=
  [[0], [2], [3], [1], [0, 2], [2, 0], [2, 2], [3, 3], [3, 1], [1, 0],
   [2, 3], [1, 1], [0, 3], [1, 2], [3, 0], [3, 2], [0, 1], [2, 1], [1, 3], [0, 0],
   [0, 1, 0], [1, 3, 2], [0, 2, 3], [0, 0, 2], [3, 2, 2], [2, 0, 2], [0, 3, 3], [1, 0, 3],
   [2, 1, 1], [0, 2, 1], [3, 3, 1], [3, 0, 1], [3, 3, 3], [2, 1, 0], [0, 1, 1], [0, 1, 2],
   [2, 2, 0], [3, 0, 3], [0, 3, 0, 2], [0, 3, 2, 0], [1, 2, 2, 3], [0, 0, 2, 2]]

def starts25 : List (ℕ × ℕ × ℕ) :=
  [(1, 2, 5), (1, 2, 10), (1, 12, 5), (1, 12, 10),
   (1, 17, 5), (1, 17, 10), (1, 22, 5), (1, 22, 10)]

def check25Triple (d bad1 bad2 bad3 a b c : ℕ) : Bool :=
  let p := (a * a + b * b + c * c + d * d) % 25
  if p % 5 == 0 || p == bad1 || p == bad2 || p == bad3 then true
  else starts25.all fun st =>
    seqs25.any fun gs => hasZeroNat (applySeqMod 25 a b c d gs st)

def check25All (d bad1 bad2 bad3 : ℕ) : Bool :=
  (List.range 13).all fun a =>
    (List.range 13).all fun b =>
      if b < a then true
      else (List.range 13).all fun c =>
        if c < b then true
        else check25Triple d bad1 bad2 bad3 a b c

set_option maxHeartbeats 4000000 in
lemma check25_ok :
    check25All 2 4 8 16 = true ∧
    check25All 4 7 14 16 = true ∧
    check25All 6 11 19 22 = true := by
  decide

lemma exists_seq_mod25 {d bad1 bad2 bad3 : ℕ} (hall : check25All d bad1 bad2 bad3 = true)
    (a b c : ZMod 25) (hd : d < 25)
    (ha12 : a.val ≤ 12) (hb12 : b.val ≤ 12) (hc12 : c.val ≤ 12)
    (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val)
    (hp5 : (a.val * a.val + b.val * b.val + c.val * c.val + d * d) % 25 % 5 ≠ 0)
    (hp1 : (a.val * a.val + b.val * b.val + c.val * c.val + d * d) % 25 ≠ bad1)
    (hp2 : (a.val * a.val + b.val * b.val + c.val * c.val + d * d) % 25 ≠ bad2)
    (hp3 : (a.val * a.val + b.val * b.val + c.val * c.val + d * d) % 25 ≠ bad3)
    (st : ℕ × ℕ × ℕ) (hst : st ∈ starts25) :
    ∃ gs : List (Fin 4),
      let w := applySeqZMod a b c (d : ZMod 25) gs ((st.1 : ZMod 25), (st.2.1 : ZMod 25), (st.2.2 : ZMod 25))
      w.1 = 0 ∨ w.2.1 = 0 ∨ w.2.2 = 0 := by
  have ha : a.val ∈ List.range 13 := List.mem_range.mpr (by omega)
  have hb : b.val ∈ List.range 13 := List.mem_range.mpr (by omega)
  have hc : c.val ∈ List.range 13 := List.mem_range.mpr (by omega)
  simp only [check25All, List.all_eq_true] at hall
  have h1 := hall a.val ha b.val hb
  have hba : ¬ b.val < a.val := by omega
  simp only [hba, ↓reduceIte, List.all_eq_true] at h1
  have h2 := h1 c.val hc
  have hcb : ¬ c.val < b.val := by omega
  simp only [hcb, ↓reduceIte] at h2
  simp only [check25Triple] at h2
  have hp5' : (a.val * a.val + b.val * b.val + c.val * c.val + d * d) % 5 ≠ 0 := by omega
  have hcond :
      (((a.val * a.val + b.val * b.val + c.val * c.val + d * d) % 25 % 5 == 0 ||
        (a.val * a.val + b.val * b.val + c.val * c.val + d * d) % 25 == bad1 ||
        (a.val * a.val + b.val * b.val + c.val * c.val + d * d) % 25 == bad2 ||
        (a.val * a.val + b.val * b.val + c.val * c.val + d * d) % 25 == bad3)) = false := by
    simp [hp5', hp1, hp2, hp3]
  rw [hcond] at h2
  simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h2
  have hst' := h2 st hst
  rw [List.any_eq_true] at hst'
  obtain ⟨gs, _, hgs⟩ := hst'
  refine ⟨gs, ?_⟩
  have hcast := applySeqMod_cast (m := 25) a.val_lt b.val_lt c.val_lt hd gs st
  simp only [ZMod.natCast_zmod_val] at hcast
  simp only [hasZeroNat, Bool.or_eq_true, beq_iff_eq] at hgs
  have hf1 : ((applySeqMod 25 a.val b.val c.val d gs st).1 : ZMod 25) =
      (applySeqZMod a b c (d : ZMod 25) gs ((st.1 : ZMod 25), (st.2.1 : ZMod 25), (st.2.2 : ZMod 25))).1 :=
    congrArg Prod.fst hcast
  have hf2 : ((applySeqMod 25 a.val b.val c.val d gs st).2.1 : ZMod 25) =
      (applySeqZMod a b c (d : ZMod 25) gs ((st.1 : ZMod 25), (st.2.1 : ZMod 25), (st.2.2 : ZMod 25))).2.1 :=
    congrArg (fun p => p.2.1) hcast
  have hf3 : ((applySeqMod 25 a.val b.val c.val d gs st).2.2 : ZMod 25) =
      (applySeqZMod a b c (d : ZMod 25) gs ((st.1 : ZMod 25), (st.2.1 : ZMod 25), (st.2.2 : ZMod 25))).2.2 :=
    congrArg (fun p => p.2.2) hcast
  rcases hgs with (h0 | h0) | h0
  · left; rw [← hf1, h0]; simp
  · right; left; rw [← hf2, h0]; simp
  · right; right; rw [← hf3, h0]; simp

/-- Negate an integer if needed so its residue in ZMod 25 is at most 12. -/
lemma exists_sign_le12 (x : ℤ) : ∃ x' : ℤ, x' ^ 2 = x ^ 2 ∧ (x' : ZMod 25).val ≤ 12 := by
  by_cases h : (x : ZMod 25).val ≤ 12
  · exact ⟨x, rfl, h⟩
  · refine ⟨-x, by ring, ?_⟩
    have hval : ((-x : ℤ) : ZMod 25) = -(x : ZMod 25) := by push_cast; rfl
    rw [hval, ZMod.neg_val']
    have hlt := (x : ZMod 25).val_lt
    omega

/-- Normalize (a, b, c) so their ZMod 25 values are sorted and at most 12. -/
lemma normalize_abc25 (a b c : ℤ) :
    ∃ a' b' c' : ℤ, a' ^ 2 + b' ^ 2 + c' ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 ∧
      (a' : ZMod 25).val ≤ 12 ∧ (b' : ZMod 25).val ≤ 12 ∧ (c' : ZMod 25).val ≤ 12 ∧
      (a' : ZMod 25).val ≤ (b' : ZMod 25).val ∧ (b' : ZMod 25).val ≤ (c' : ZMod 25).val := by
  obtain ⟨a1, ha1, ha1l⟩ := exists_sign_le12 a
  obtain ⟨b1, hb1, hb1l⟩ := exists_sign_le12 b
  obtain ⟨c1, hc1, hc1l⟩ := exists_sign_le12 c
  have hsum : a1 ^ 2 + b1 ^ 2 + c1 ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by rw [ha1, hb1, hc1]
  by_cases h1 : (a1 : ZMod 25).val ≤ (b1 : ZMod 25).val
  · by_cases h2 : (b1 : ZMod 25).val ≤ (c1 : ZMod 25).val
    · exact ⟨a1, b1, c1, hsum, ha1l, hb1l, hc1l, h1, h2⟩
    · by_cases h3 : (a1 : ZMod 25).val ≤ (c1 : ZMod 25).val
      · exact ⟨a1, c1, b1, by linarith, ha1l, hc1l, hb1l, h3, by omega⟩
      · exact ⟨c1, a1, b1, by linarith, hc1l, ha1l, hb1l, by omega, h1⟩
  · by_cases h2 : (a1 : ZMod 25).val ≤ (c1 : ZMod 25).val
    · exact ⟨b1, a1, c1, by linarith, hb1l, ha1l, hc1l, by omega, h2⟩
    · by_cases h3 : (b1 : ZMod 25).val ≤ (c1 : ZMod 25).val
      · exact ⟨b1, c1, a1, by linarith, hb1l, hc1l, ha1l, h3, by omega⟩
      · exact ⟨c1, b1, a1, by linarith, hc1l, hb1l, ha1l, by omega, by omega⟩

/-- Extract three powerful summands from X^2 + Y^2 + Z^2 = 5 * (p^k)^2 * s with 25 ∣ X ∨ Y ∨ Z. -/
lemma finish_of_dvd25 {s p k : ℕ} {X Y Z : ℤ}
    (hsum : X ^ 2 + Y ^ 2 + Z ^ 2 = ((p ^ k) ^ 2 : ℤ) * (5 * (s : ℤ)))
    (hdvd : (25 : ℤ) ∣ X ∨ (25 : ℤ) ∣ Y ∨ (25 : ℤ) ∣ Z) :
    ∃ k a b c : ℕ, Nat.Full 2 a ∧ Nat.Full 2 b ∧ Nat.Full 2 c ∧ a + b + c = (p ^ k) ^ 2 * s := by
  have hsum' : X ^ 2 + Y ^ 2 + Z ^ 2 = 5 * (((p ^ k) ^ 2 * s : ℕ) : ℤ) := by
    push_cast; linarith
  have hUV : ∃ U V W : ℕ, U ^ 2 + V ^ 2 + 125 * W ^ 2 = (p ^ k) ^ 2 * s := by
    rcases hdvd with hX | hY | hZ
    · exact div_five_two_squares (X := Y) (Y := Z) (Z := X) (by linarith) hX
    · exact div_five_two_squares (X := X) (Y := Z) (Z := Y) (by linarith) hY
    · exact div_five_two_squares hsum' hZ
  obtain ⟨U, V, W, hUVW⟩ := hUV
  exact ⟨k, U ^ 2, V ^ 2, 5 ^ 3 * W ^ 2, full_sq U, full_sq V, full_cube_mul_sq 5 W, by linarith⟩

/-- Extract three powerful summands from X^2 + Y^2 + Z^2 = (p^k)^2 * t with s = 5*t and 5 ∣ X ∨ Y ∨ Z. -/
lemma finish_of_dvd5 {t p k : ℕ} {X Y Z : ℤ}
    (hsum : X ^ 2 + Y ^ 2 + Z ^ 2 = ((p ^ k) ^ 2 : ℤ) * (t : ℤ))
    (hdvd : (5 : ℤ) ∣ X ∨ (5 : ℤ) ∣ Y ∨ (5 : ℤ) ∣ Z) :
    ∃ k a b c : ℕ, Nat.Full 2 a ∧ Nat.Full 2 b ∧ Nat.Full 2 c ∧ a + b + c = (p ^ k) ^ 2 * (5 * t) := by
  have hsum' : X ^ 2 + Y ^ 2 + Z ^ 2 = (((p ^ k) ^ 2 * t : ℕ) : ℤ) := by
    push_cast; linarith
  have hUV : ∃ U V W : ℕ, U ^ 2 + V ^ 2 + 125 * W ^ 2 = 5 * ((p ^ k) ^ 2 * t) := by
    rcases hdvd with hX | hY | hZ
    · exact mul_five_two_squares (X := Y) (Y := Z) (Z := X) (by linarith) hX
    · exact mul_five_two_squares (X := X) (Y := Z) (Z := Y) (by linarith) hY
    · exact mul_five_two_squares hsum' hZ
  obtain ⟨U, V, W, hUVW⟩ := hUV
  exact ⟨k, U ^ 2, V ^ 2, 5 ^ 3 * W ^ 2, full_sq U, full_sq V, full_cube_mul_sq 5 W, by linarith⟩

/-- Every element of ZMod 25 not divisible by 5 has a multiplicative inverse. -/
lemma zmod25_exists_inv (x : ZMod 25) (hx : x.val % 5 ≠ 0) : ∃ u : ZMod 25, u * x = 1 := by
  have hcop : Nat.Coprime x.val 25 := by
    change Nat.Coprime x.val (5 ^ 2)
    have h5 : Nat.Coprime 5 x.val := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
    exact h5.symm.pow_right 2
  have hu : IsUnit x := (ZMod.isUnit_iff_coprime x.val 25).mpr hcop |> fun h => by
    rwa [ZMod.natCast_zmod_val] at h
  obtain ⟨u, hu'⟩ := hu
  exact ⟨↑u⁻¹, by rw [← hu']; simp⟩

/-- Every nonzero element of ZMod 5 has a multiplicative inverse. -/
lemma zmod5_exists_inv (x : ZMod 5) (hx : x ≠ 0) : ∃ u : ZMod 5, u * x = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨x⁻¹, inv_mul_cancel₀ hx⟩

/-- Case 2A: p % 8 = 1 and ¬ 5 ∣ s. -/
lemma solve_not_dvd5 (s p : ℕ) (hs8 : s % 8 = 7) (hs5 : ¬ 5 ∣ s)
    (hp8 : p % 8 = 1) (hp : p.Prime) :
    ∃ k a b c : ℕ, Nat.Full 2 a ∧ Nat.Full 2 b ∧ Nat.Full 2 c ∧ a + b + c = (p ^ k) ^ 2 * s := by
  have hp17 : 17 ≤ p := by
    by_contra h
    have hlt : p < 17 := by omega
    have hcases : p = 1 ∨ p = 9 := by omega
    rcases hcases with rfl | rfl
    · exact hp.ne_one rfl
    · exact absurd hp (by decide)
  have hp5 : p % 5 ≠ 0 := by
    intro h0
    have h5p : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have h5eq : 5 = p := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h5p
    omega
  have hq_exists : ∃ (d bad1 bad2 bad3 : ℕ) (a b c : ℤ),
      check25All d bad1 bad2 bad3 = true ∧ d < 25 ∧
      p % 25 ≠ bad1 ∧ p % 25 ≠ bad2 ∧ p % 25 ≠ bad3 ∧
      a ^ 2 + b ^ 2 + c ^ 2 + (d : ℤ) ^ 2 = (p : ℤ) := by
    by_cases h1 : p % 25 ≠ 4 ∧ p % 25 ≠ 8 ∧ p % 25 ≠ 16
    · obtain ⟨a, b, c, habc⟩ := three_squares_of_mod8 (p - 4) (by omega)
      refine ⟨2, 4, 8, 16, a, b, c, check25_ok.1, by decide, h1.1, h1.2.1, h1.2.2, ?_⟩
      have hnat : a ^ 2 + b ^ 2 + c ^ 2 + 2 ^ 2 = p := by omega
      exact_mod_cast hnat
    · by_cases h2 : p % 25 = 4 ∨ p % 25 = 8
      · obtain ⟨a, b, c, habc⟩ := three_squares_of_mod8 (p - 16) (by omega)
        refine ⟨4, 7, 14, 16, a, b, c, check25_ok.2.1, by decide, by omega, by omega, by omega, ?_⟩
        have hnat : a ^ 2 + b ^ 2 + c ^ 2 + 4 ^ 2 = p := by omega
        exact_mod_cast hnat
      · have hp16 : p % 25 = 16 := by omega
        have hp41 : 41 ≤ p := by omega
        obtain ⟨a, b, c, habc⟩ := three_squares_of_mod8 (p - 36) (by omega)
        refine ⟨6, 11, 19, 22, a, b, c, check25_ok.2.2, by decide, by omega, by omega, by omega, ?_⟩
        have hnat : a ^ 2 + b ^ 2 + c ^ 2 + 6 ^ 2 = p := by omega
        exact_mod_cast hnat
  obtain ⟨d, bad1, bad2, bad3, a0, b0, c0, hcheck, hd25, hb1, hb2, hb3, hqsum⟩ := hq_exists
  obtain ⟨a, b, c, habc_eq, ha12, hb12, hc12, hab, hbc⟩ := normalize_abc25 a0 b0 c0
  have hp_eq : a ^ 2 + b ^ 2 + c ^ 2 + (d : ℤ) ^ 2 = (p : ℤ) := by linarith
  obtain ⟨x0n, y0n, z0n, h5s⟩ := three_squares_of_mod8 (5 * s) (by omega)
  have h5sZ : (x0n : ℤ) ^ 2 + (y0n : ℤ) ^ 2 + (z0n : ℤ) ^ 2 = 5 * (s : ℤ) := by exact_mod_cast h5s
  have h5dvd : (5 : ℤ) ∣ (x0n : ℤ) ^ 2 + (y0n : ℤ) ^ 2 + (z0n : ℤ) ^ 2 := ⟨s, h5sZ⟩
  have hperm : ∃ x0 y0 z0 : ℤ, x0 ^ 2 + y0 ^ 2 + z0 ^ 2 = 5 * (s : ℤ) ∧ (5 : ℤ) ∣ z0 := by
    rcases five_dvd_coordinate_int h5dvd with hx | hy | hz
    · exact ⟨y0n, z0n, x0n, by linarith, hx⟩
    · exact ⟨x0n, z0n, y0n, by linarith, hy⟩
    · exact ⟨x0n, y0n, z0n, h5sZ, hz⟩
  obtain ⟨x0, y0, z0, hxyz0, hz5⟩ := hperm
  by_cases hz25 : (25 : ℤ) ∣ z0
  · exact finish_of_dvd25 (k := 0) (by simpa using hxyz0) (Or.inr (Or.inr hz25))
  have hx5 : ¬ (5 : ℤ) ∣ x0 := by
    intro hx
    have h25x : (25 : ℤ) ∣ x0 ^ 2 := by obtain ⟨t, rfl⟩ := hx; exact ⟨t ^ 2, by ring⟩
    have h25z : (25 : ℤ) ∣ z0 ^ 2 := by obtain ⟨t, rfl⟩ := hz5; exact ⟨t ^ 2, by ring⟩
    have h5y2 : (5 : ℤ) ∣ y0 ^ 2 := by
      have : y0 ^ 2 = 5 * (s : ℤ) - x0 ^ 2 - z0 ^ 2 := by linarith
      rw [this]
      exact dvd_sub (dvd_sub (dvd_mul_right 5 _) (dvd_trans (by decide : (5 : ℤ) ∣ 25) h25x))
        (dvd_trans (by decide : (5 : ℤ) ∣ 25) h25z)
    have h5p : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
    have hy5 : (5 : ℤ) ∣ y0 := h5p.dvd_of_dvd_pow h5y2
    have h25y : (25 : ℤ) ∣ y0 ^ 2 := by obtain ⟨t, rfl⟩ := hy5; exact ⟨t ^ 2, by ring⟩
    have h25s : (25 : ℤ) ∣ 5 * (s : ℤ) := by
      rw [← hxyz0]; exact dvd_add (dvd_add h25x h25y) h25z
    obtain ⟨m, hm⟩ := h25s
    have h5s' : (5 : ℤ) ∣ (s : ℤ) := ⟨m, by linarith⟩
    exact hs5 (by exact_mod_cast h5s')
  have hx_val5 : (x0 : ZMod 25).val % 5 ≠ 0 := by
    intro h0
    apply hx5
    have h5z : (x0 : ZMod 5) = 0 := by
      have hcast : ((x0 : ZMod 25).val : ZMod 5) = (x0 : ZMod 5) := by
        have h1 : ((x0 : ZMod 25).val : ZMod 25) = (x0 : ZMod 25) := ZMod.natCast_zmod_val _
        have h2 := congrArg (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) h1
        simpa only [map_natCast, map_intCast] using h2
      rw [← hcast, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd x0 5).mp h5z
  obtain ⟨u, hu⟩ := zmod25_exists_inv (x0 : ZMod 25) hx_val5
  have hz_adj : ∃ z1 : ℤ, z1 ^ 2 = z0 ^ 2 ∧
      ((u * (z1 : ZMod 25)).val = 5 ∨ (u * (z1 : ZMod 25)).val = 10) := by
    have hz0_ne : (z0 : ZMod 25) ≠ 0 := by
      intro h0; exact hz25 ((ZMod.intCast_zmod_eq_zero_iff_dvd z0 25).mp h0)
    have huz_ne : u * (z0 : ZMod 25) ≠ 0 := by
      intro h0
      apply hz0_ne
      calc (z0 : ZMod 25) = 1 * (z0 : ZMod 25) := (one_mul _).symm
        _ = (x0 : ZMod 25) * u * (z0 : ZMod 25) := by rw [mul_comm (x0 : ZMod 25) u, hu]
        _ = (x0 : ZMod 25) * (u * (z0 : ZMod 25)) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have huz_dvd5 : 5 ∣ (u * (z0 : ZMod 25)).val := by
      obtain ⟨k, rfl⟩ := hz5
      have h1 : u * ((5 * k : ℤ) : ZMod 25) = 5 * (u * (k : ZMod 25)) := by push_cast; ring
      rw [h1]
      have h5v : (5 : ZMod 25).val = 5 := rfl
      rw [ZMod.val_mul, h5v]
      exact Nat.dvd_mod_iff (by decide : 5 ∣ 25) |>.mpr (dvd_mul_right 5 _)
    have hlt := (u * (z0 : ZMod 25)).val_lt
    have hval_ne0 : (u * (z0 : ZMod 25)).val ≠ 0 := by
      intro h0; apply huz_ne; rw [← ZMod.natCast_zmod_val (u * (z0 : ZMod 25)), h0]; simp
    have hcases : (u * (z0 : ZMod 25)).val = 5 ∨ (u * (z0 : ZMod 25)).val = 10 ∨
        (u * (z0 : ZMod 25)).val = 15 ∨ (u * (z0 : ZMod 25)).val = 20 := by
      obtain ⟨m, hm⟩ := huz_dvd5
      omega
    rcases hcases with h5 | h10 | h15 | h20
    · exact ⟨z0, rfl, Or.inl h5⟩
    · exact ⟨z0, rfl, Or.inr h10⟩
    · refine ⟨-z0, by ring, Or.inr ?_⟩
      have hneg : u * ((-z0 : ℤ) : ZMod 25) = -(u * (z0 : ZMod 25)) := by push_cast; ring
      rw [hneg, ZMod.neg_val', h15]
    · refine ⟨-z0, by ring, Or.inl ?_⟩
      have hneg : u * ((-z0 : ℤ) : ZMod 25) = -(u * (z0 : ZMod 25)) := by push_cast; ring
      rw [hneg, ZMod.neg_val', h20]
  obtain ⟨z1, hz1sq, hz1v⟩ := hz_adj
  have hy_adj : ∃ y1 : ℤ, y1 ^ 2 = y0 ^ 2 ∧
      ((u * (y1 : ZMod 25)).val = 2 ∨ (u * (y1 : ZMod 25)).val = 12 ∨
       (u * (y1 : ZMod 25)).val = 17 ∨ (u * (y1 : ZMod 25)).val = 22) := by
    have hsum25 : (1 : ZMod 25) + (u * (y0 : ZMod 25)) ^ 2 = u ^ 2 * (5 * (s : ZMod 25)) := by
      have h1 : (u * (x0 : ZMod 25)) ^ 2 + (u * (y0 : ZMod 25)) ^ 2 + (u * (z0 : ZMod 25)) ^ 2 =
          u ^ 2 * (5 * (s : ZMod 25)) := by
        have hz : ((x0 : ZMod 25)) ^ 2 + ((y0 : ZMod 25)) ^ 2 + ((z0 : ZMod 25)) ^ 2 = 5 * (s : ZMod 25) := by
          simpa using congrArg (Int.cast (R := ZMod 25)) hxyz0
        linear_combination u ^ 2 * hz
      have hzsq : (u * (z0 : ZMod 25)) ^ 2 = 0 := by
        obtain ⟨k, rfl⟩ := hz5
        have : (u * ((5 * k : ℤ) : ZMod 25)) ^ 2 = (25 : ZMod 25) * (u * (k : ZMod 25)) ^ 2 := by
          push_cast; ring
        have h25z : (25 : ZMod 25) = 0 := by decide
        rw [this, h25z, zero_mul]
      rw [hu, one_pow, hzsq, add_zero] at h1
      exact h1
    have hne0 : (1 : ZMod 25) + (u * (y0 : ZMod 25)) ^ 2 ≠ 0 := by
      rw [hsum25]
      intro h0
      have h5s0 : (5 : ZMod 25) * (s : ZMod 25) = 0 := by
        calc (5 : ZMod 25) * (s : ZMod 25)
            = ((x0 : ZMod 25) * u) ^ 2 * (5 * (s : ZMod 25)) := by
              rw [mul_comm (x0 : ZMod 25) u, hu, one_pow, one_mul]
          _ = (x0 : ZMod 25) ^ 2 * (u ^ 2 * (5 * (s : ZMod 25))) := by ring
          _ = 0 := by rw [h0, mul_zero]
      have h25dvd : 25 ∣ 5 * s := by
        have : ((5 * s : ℕ) : ZMod 25) = 0 := by push_cast; exact h5s0
        exact (ZMod.natCast_eq_zero_iff (5 * s) 25).mp this
      obtain ⟨m, hm⟩ := h25dvd
      exact hs5 ⟨m, by omega⟩
    have hdvd5 : (1 + (u * (y0 : ZMod 25)).val ^ 2) % 5 = 0 := by
      have h5z : ((1 : ZMod 25) + (u * (y0 : ZMod 25)) ^ 2) = 5 * (u ^ 2 * (s : ZMod 25)) := by
        rw [hsum25]; ring
      have hmap := congrArg (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) h5z
      simp only [map_add, map_one, map_pow, map_mul, map_ofNat] at hmap
      have h5zero : (5 : ZMod 5) = 0 := by decide
      rw [h5zero, zero_mul] at hmap
      have hval : ((1 + (u * (y0 : ZMod 25)).val ^ 2 : ℕ) : ZMod 5) = 0 := by
        push_cast
        have hcast : ((u * (y0 : ZMod 25)).val : ZMod 5) =
            ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5) (u * (y0 : ZMod 25)) := by
          have h1 := congrArg (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) (ZMod.natCast_zmod_val (u * (y0 : ZMod 25)))
          simpa only [map_natCast] using h1
        rw [hcast, map_mul]
        exact hmap
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 5).mp hval)
    have hval25 : (1 + (u * (y0 : ZMod 25)).val ^ 2) % 25 ≠ 0 := by
      intro h0
      apply hne0
      have : ((1 + (u * (y0 : ZMod 25)).val ^ 2 : ℕ) : ZMod 25) = 0 :=
        (ZMod.natCast_eq_zero_iff _ 25).mpr (Nat.dvd_of_mod_eq_zero h0)
      push_cast at this
      rwa [ZMod.natCast_zmod_val] at this
    have hcheck_y : ∀ t : Fin 25, (1 + t.val ^ 2) % 5 = 0 → (1 + t.val ^ 2) % 25 ≠ 0 →
        t.val = 2 ∨ t.val = 12 ∨ t.val = 17 ∨ t.val = 22 ∨
        t.val = 3 ∨ t.val = 8 ∨ t.val = 13 ∨ t.val = 23 := by decide
    have hycases := hcheck_y ⟨(u * (y0 : ZMod 25)).val, (u * (y0 : ZMod 25)).val_lt⟩ hdvd5 hval25
    dsimp only at hycases
    rcases hycases with h | h | h | h | h | h | h | h
    · exact ⟨y0, rfl, Or.inl h⟩
    · exact ⟨y0, rfl, Or.inr (Or.inl h)⟩
    · exact ⟨y0, rfl, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨y0, rfl, Or.inr (Or.inr (Or.inr h))⟩
    · refine ⟨-y0, by ring, Or.inr (Or.inr (Or.inr ?_))⟩
      have hneg : u * ((-y0 : ℤ) : ZMod 25) = -(u * (y0 : ZMod 25)) := by push_cast; ring
      rw [hneg, ZMod.neg_val', h]
    · refine ⟨-y0, by ring, Or.inr (Or.inr (Or.inl ?_))⟩
      have hneg : u * ((-y0 : ℤ) : ZMod 25) = -(u * (y0 : ZMod 25)) := by push_cast; ring
      rw [hneg, ZMod.neg_val', h]
    · refine ⟨-y0, by ring, Or.inr (Or.inl ?_)⟩
      have hneg : u * ((-y0 : ℤ) : ZMod 25) = -(u * (y0 : ZMod 25)) := by push_cast; ring
      rw [hneg, ZMod.neg_val', h]
    · refine ⟨-y0, by ring, Or.inl ?_⟩
      have hneg : u * ((-y0 : ℤ) : ZMod 25) = -(u * (y0 : ZMod 25)) := by push_cast; ring
      rw [hneg, ZMod.neg_val', h]
  obtain ⟨y1, hy1sq, hy1v⟩ := hy_adj
  have hp_mod25 : ((a : ZMod 25).val * (a : ZMod 25).val + (b : ZMod 25).val * (b : ZMod 25).val +
      (c : ZMod 25).val * (c : ZMod 25).val + d * d) % 25 = p % 25 := by
    have hz : (((a : ZMod 25).val * (a : ZMod 25).val + (b : ZMod 25).val * (b : ZMod 25).val +
        (c : ZMod 25).val * (c : ZMod 25).val + d * d : ℕ) : ZMod 25) = (p : ZMod 25) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      have hcast : ((a : ZMod 25)) ^ 2 + ((b : ZMod 25)) ^ 2 + ((c : ZMod 25)) ^ 2 + (d : ZMod 25) ^ 2 = (p : ZMod 25) := by
        simpa using congrArg (Int.cast (R := ZMod 25)) hp_eq
      linear_combination hcast
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval
    exact hval
  have hst_mem : (1, (u * (y1 : ZMod 25)).val, (u * (z1 : ZMod 25)).val) ∈ starts25 := by
    rcases hy1v with hy | hy | hy | hy <;> rcases hz1v with hz | hz <;> simp [starts25, hy, hz]
  have hp25_5 : p % 25 % 5 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd p (by decide : 5 ∣ 25)]
    exact hp5
  obtain ⟨gs, hgs⟩ := exists_seq_mod25 hcheck (a : ZMod 25) (b : ZMod 25) (c : ZMod 25) hd25
    ha12 hb12 hc12 hab hbc (by rw [hp_mod25]; exact hp25_5) (by rw [hp_mod25]; exact hb1)
    (by rw [hp_mod25]; exact hb2) (by rw [hp_mod25]; exact hb3)
    (1, (u * (y1 : ZMod 25)).val, (u * (z1 : ZMod 25)).val) hst_mem
  simp only [Nat.cast_one, ZMod.natCast_zmod_val] at hgs
  rw [← hu] at hgs
  rw [applySeqZMod_smul] at hgs
  have hzero :
      (applySeqZMod (a : ZMod 25) (b : ZMod 25) (c : ZMod 25) (d : ZMod 25) gs
        ((x0 : ZMod 25), (y1 : ZMod 25), (z1 : ZMod 25))).1 = 0 ∨
      (applySeqZMod (a : ZMod 25) (b : ZMod 25) (c : ZMod 25) (d : ZMod 25) gs
        ((x0 : ZMod 25), (y1 : ZMod 25), (z1 : ZMod 25))).2.1 = 0 ∨
      (applySeqZMod (a : ZMod 25) (b : ZMod 25) (c : ZMod 25) (d : ZMod 25) gs
        ((x0 : ZMod 25), (y1 : ZMod 25), (z1 : ZMod 25))).2.2 = 0 := by
    have cancel_u (t : ZMod 25) (ht : u * t = 0) : t = 0 := by
      calc t = 1 * t := (one_mul _).symm
        _ = (x0 : ZMod 25) * u * t := by rw [mul_comm (x0 : ZMod 25) u, hu]
        _ = (x0 : ZMod 25) * (u * t) := by ring
        _ = 0 := by rw [ht, mul_zero]
    rcases hgs with h | h | h
    · exact Or.inl (cancel_u _ h)
    · exact Or.inr (Or.inl (cancel_u _ h))
    · exact Or.inr (Or.inr (cancel_u _ h))
  let W := applySeq a b c (d : ℤ) gs (x0, y1, z1)
  have hWnorm := applySeq_norm hp_eq gs (x0, y1, z1)
  have hWcast := cast_applySeq (m := 25) a b c (d : ℤ) gs (x0, y1, z1)
  have hWdvd : (25 : ℤ) ∣ W.1 ∨ (25 : ℤ) ∣ W.2.1 ∨ (25 : ℤ) ∣ W.2.2 := by
    have h1 : (W.1 : ZMod 25) = (applySeqZMod (a : ZMod 25) (b : ZMod 25) (c : ZMod 25) (d : ZMod 25) gs
        ((x0 : ZMod 25), (y1 : ZMod 25), (z1 : ZMod 25))).1 := by
      simpa [W] using congrArg Prod.fst hWcast
    have h2 : (W.2.1 : ZMod 25) = (applySeqZMod (a : ZMod 25) (b : ZMod 25) (c : ZMod 25) (d : ZMod 25) gs
        ((x0 : ZMod 25), (y1 : ZMod 25), (z1 : ZMod 25))).2.1 := by
      simpa [W] using congrArg (fun q => q.2.1) hWcast
    have h3 : (W.2.2 : ZMod 25) = (applySeqZMod (a : ZMod 25) (b : ZMod 25) (c : ZMod 25) (d : ZMod 25) gs
        ((x0 : ZMod 25), (y1 : ZMod 25), (z1 : ZMod 25))).2.2 := by
      simpa [W] using congrArg (fun q => q.2.2) hWcast
    rcases hzero with h | h | h
    · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd W.1 25).mp (h1.trans h))
    · exact Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd W.2.1 25).mp (h2.trans h)))
    · exact Or.inr (Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd W.2.2 25).mp (h3.trans h)))
  have hWsum : W.1 ^ 2 + W.2.1 ^ 2 + W.2.2 ^ 2 = ((p ^ gs.length) ^ 2 : ℤ) * (5 * (s : ℤ)) := by
    have hbase : x0 ^ 2 + y1 ^ 2 + z1 ^ 2 = 5 * (s : ℤ) := by rw [hy1sq, hz1sq]; exact hxyz0
    simpa [W, hbase] using hWnorm
  exact finish_of_dvd25 hWsum hWdvd

/-- Case 2B: p % 8 = 1 and 5 ∣ s. -/
lemma solve_dvd5 (s p : ℕ) (hs : Squarefree s) (hs8 : s % 8 = 7) (hs5 : 5 ∣ s)
    (hp8 : p % 8 = 1) (hp : p.Prime) :
    ∃ k a b c : ℕ, Nat.Full 2 a ∧ Nat.Full 2 b ∧ Nat.Full 2 c ∧ a + b + c = (p ^ k) ^ 2 * s := by
  obtain ⟨t, rfl⟩ := hs5
  have ht8 : t % 8 = 3 := by omega
  have hp17 : 17 ≤ p := by
    by_contra h
    have hlt : p < 17 := by omega
    have hcases : p = 1 ∨ p = 9 := by omega
    rcases hcases with rfl | rfl
    · exact hp.ne_one rfl
    · exact absurd hp (by decide)
  have hp5 : p % 5 ≠ 0 := by
    intro h0
    have h5p : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have h5eq : 5 = p := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h5p
    omega
  obtain ⟨x0n, y0n, z0n, ht3⟩ := three_squares_of_mod8 t (by omega)
  have htZ : (x0n : ℤ) ^ 2 + (y0n : ℤ) ^ 2 + (z0n : ℤ) ^ 2 = (t : ℤ) := by exact_mod_cast ht3
  let x0 : ℤ := x0n
  let y0 : ℤ := y0n
  let z0 : ℤ := z0n
  by_cases h0 : (5 : ℤ) ∣ x0 ∨ (5 : ℤ) ∣ y0 ∨ (5 : ℤ) ∣ z0
  · exact finish_of_dvd5 (k := 0) (by simpa [x0, y0, z0] using htZ) h0
  push Not at h0
  obtain ⟨hx5, hy5, hz5⟩ := h0
  have hxne : (x0 : ZMod 5) ≠ 0 := fun h => hx5 ((ZMod.intCast_zmod_eq_zero_iff_dvd x0 5).mp h)
  have hyne : (y0 : ZMod 5) ≠ 0 := fun h => hy5 ((ZMod.intCast_zmod_eq_zero_iff_dvd y0 5).mp h)
  have hzne : (z0 : ZMod 5) ≠ 0 := fun h => hz5 ((ZMod.intCast_zmod_eq_zero_iff_dvd z0 5).mp h)
  obtain ⟨u, hu⟩ := zmod5_exists_inv (x0 : ZMod 5) hxne
  have adj5 (w : ℤ) (hw : (w : ZMod 5) ≠ 0) :
      ∃ w1 : ℤ, w1 ^ 2 = w ^ 2 ∧ ((u * (w1 : ZMod 5)).val = 1 ∨ (u * (w1 : ZMod 5)).val = 2) := by
    have huw : u * (w : ZMod 5) ≠ 0 := by
      intro h
      apply hw
      calc (w : ZMod 5) = 1 * (w : ZMod 5) := (one_mul _).symm
        _ = (x0 : ZMod 5) * u * (w : ZMod 5) := by rw [mul_comm (x0 : ZMod 5) u, hu]
        _ = (x0 : ZMod 5) * (u * (w : ZMod 5)) := by ring
        _ = 0 := by rw [h, mul_zero]
    have hlt := (u * (w : ZMod 5)).val_lt
    have hvne : (u * (w : ZMod 5)).val ≠ 0 := by
      intro h; apply huw; rw [← ZMod.natCast_zmod_val (u * (w : ZMod 5)), h]; simp
    have hcases : (u * (w : ZMod 5)).val = 1 ∨ (u * (w : ZMod 5)).val = 2 ∨
        (u * (w : ZMod 5)).val = 3 ∨ (u * (w : ZMod 5)).val = 4 := by omega
    rcases hcases with h1 | h2 | h3 | h4
    · exact ⟨w, rfl, Or.inl h1⟩
    · exact ⟨w, rfl, Or.inr h2⟩
    · refine ⟨-w, by ring, Or.inr ?_⟩
      have hneg : u * ((-w : ℤ) : ZMod 5) = -(u * (w : ZMod 5)) := by push_cast; ring
      rw [hneg, ZMod.neg_val', h3]
    · refine ⟨-w, by ring, Or.inl ?_⟩
      have hneg : u * ((-w : ℤ) : ZMod 5) = -(u * (w : ZMod 5)) := by push_cast; ring
      rw [hneg, ZMod.neg_val', h4]
  obtain ⟨y1, hy1sq, hy1v⟩ := adj5 y0 hyne
  obtain ⟨z1, hz1sq, hz1v⟩ := adj5 z0 hzne
  have hst_mem : (1, (u * (y1 : ZMod 5)).val, (u * (z1 : ZMod 5)).val) ∈ starts5 := by
    rcases hy1v with hy | hy <;> rcases hz1v with hz | hz <;> simp [starts5, hy, hz]
  have hbase : x0 ^ 2 + y1 ^ 2 + z1 ^ 2 = (t : ℤ) := by rw [hy1sq, hz1sq]; exact htZ
  have hp_cases : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 ∨ p % 5 = 1 := by omega
  have run_norm_p (d norm : ℕ) (hpair : check5Pair d norm = true) (hd5 : d < 5)
      (hpmod : p % 5 = norm) (a b c : ℤ) (habc : a ^ 2 + b ^ 2 + c ^ 2 + (d : ℤ) ^ 2 = (p : ℤ)) :
      ∃ k a b c : ℕ, Nat.Full 2 a ∧ Nat.Full 2 b ∧ Nat.Full 2 c ∧ a + b + c = (p ^ k) ^ 2 * (5 * t) := by
    have hnorm : ((a : ZMod 5).val * (a : ZMod 5).val + (b : ZMod 5).val * (b : ZMod 5).val +
        (c : ZMod 5).val * (c : ZMod 5).val + d * d) % 5 = norm := by
      have hz : (((a : ZMod 5).val * (a : ZMod 5).val + (b : ZMod 5).val * (b : ZMod 5).val +
          (c : ZMod 5).val * (c : ZMod 5).val + d * d : ℕ) : ZMod 5) = (p : ZMod 5) := by
        push_cast
        simp only [ZMod.natCast_zmod_val]
        have hcast : ((a : ZMod 5)) ^ 2 + ((b : ZMod 5)) ^ 2 + ((c : ZMod 5)) ^ 2 + (d : ZMod 5) ^ 2 = (p : ZMod 5) := by
          simpa using congrArg (Int.cast (R := ZMod 5)) habc
        linear_combination hcast
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast] at hval
      exact hval.trans hpmod
    obtain ⟨gs, hgs⟩ := exists_seq_mod5 hpair (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) hd5 hnorm
      (1, (u * (y1 : ZMod 5)).val, (u * (z1 : ZMod 5)).val) hst_mem
    simp only [Nat.cast_one, ZMod.natCast_zmod_val] at hgs
    rw [← hu, applySeqZMod_smul] at hgs
    have cancel_u (r : ZMod 5) (hr : u * r = 0) : r = 0 := by
      calc r = 1 * r := (one_mul _).symm
        _ = (x0 : ZMod 5) * u * r := by rw [mul_comm (x0 : ZMod 5) u, hu]
        _ = (x0 : ZMod 5) * (u * r) := by ring
        _ = 0 := by rw [hr, mul_zero]
    let W := applySeq a b c (d : ℤ) gs (x0, y1, z1)
    have hWnorm := applySeq_norm habc gs (x0, y1, z1)
    have hWcast := cast_applySeq (m := 5) a b c (d : ℤ) gs (x0, y1, z1)
    have hWdvd : (5 : ℤ) ∣ W.1 ∨ (5 : ℤ) ∣ W.2.1 ∨ (5 : ℤ) ∣ W.2.2 := by
      have h1 : (W.1 : ZMod 5) = (applySeqZMod (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) gs
          ((x0 : ZMod 5), (y1 : ZMod 5), (z1 : ZMod 5))).1 := by simpa [W] using congrArg Prod.fst hWcast
      have h2 : (W.2.1 : ZMod 5) = (applySeqZMod (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) gs
          ((x0 : ZMod 5), (y1 : ZMod 5), (z1 : ZMod 5))).2.1 := by simpa [W] using congrArg (fun q => q.2.1) hWcast
      have h3 : (W.2.2 : ZMod 5) = (applySeqZMod (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) gs
          ((x0 : ZMod 5), (y1 : ZMod 5), (z1 : ZMod 5))).2.2 := by simpa [W] using congrArg (fun q => q.2.2) hWcast
      rcases hgs with h | h | h
      · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd W.1 5).mp (h1.trans (cancel_u _ h)))
      · exact Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd W.2.1 5).mp (h2.trans (cancel_u _ h))))
      · exact Or.inr (Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd W.2.2 5).mp (h3.trans (cancel_u _ h))))
    exact finish_of_dvd5 (by simpa [W, hbase] using hWnorm) hWdvd
  have run_norm_2p (d norm : ℕ) (hpair : check5Pair d norm = true) (hd5 : d < 5)
      (hpmod : (2 * p) % 5 = norm) (a b c : ℤ) (habc : a ^ 2 + b ^ 2 + c ^ 2 + (d : ℤ) ^ 2 = 2 * (p : ℤ)) :
      ∃ k a b c : ℕ, Nat.Full 2 a ∧ Nat.Full 2 b ∧ Nat.Full 2 c ∧ a + b + c = (p ^ k) ^ 2 * (5 * t) := by
    have hnorm : ((a : ZMod 5).val * (a : ZMod 5).val + (b : ZMod 5).val * (b : ZMod 5).val +
        (c : ZMod 5).val * (c : ZMod 5).val + d * d) % 5 = norm := by
      have hz : (((a : ZMod 5).val * (a : ZMod 5).val + (b : ZMod 5).val * (b : ZMod 5).val +
          (c : ZMod 5).val * (c : ZMod 5).val + d * d : ℕ) : ZMod 5) = ((2 * p : ℕ) : ZMod 5) := by
        push_cast
        simp only [ZMod.natCast_zmod_val]
        have hcast : ((a : ZMod 5)) ^ 2 + ((b : ZMod 5)) ^ 2 + ((c : ZMod 5)) ^ 2 + (d : ZMod 5) ^ 2 = 2 * (p : ZMod 5) := by
          simpa using congrArg (Int.cast (R := ZMod 5)) habc
        linear_combination hcast
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast] at hval
      exact hval.trans hpmod
    obtain ⟨gs, hgs⟩ := exists_seq_mod5 hpair (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) hd5 hnorm
      (1, (u * (y1 : ZMod 5)).val, (u * (z1 : ZMod 5)).val) hst_mem
    simp only [Nat.cast_one, ZMod.natCast_zmod_val] at hgs
    rw [← hu, applySeqZMod_smul] at hgs
    have cancel_u (r : ZMod 5) (hr : u * r = 0) : r = 0 := by
      calc r = 1 * r := (one_mul _).symm
        _ = (x0 : ZMod 5) * u * r := by rw [mul_comm (x0 : ZMod 5) u, hu]
        _ = (x0 : ZMod 5) * (u * r) := by ring
        _ = 0 := by rw [hr, mul_zero]
    let W := applySeqHalf a b c (d : ℤ) gs (x0, y1, z1)
    have hWnorm := applySeqHalf_norm habc gs (x0, y1, z1)
    have hWcast := cast_applySeqHalf_mod5 (⟨(p : ℤ), habc⟩) gs (x0, y1, z1)
    have hWdvd : (5 : ℤ) ∣ W.1 ∨ (5 : ℤ) ∣ W.2.1 ∨ (5 : ℤ) ∣ W.2.2 := by
      have h1 : (W.1 : ZMod 5) = (3 : ZMod 5) ^ gs.length *
          (applySeqZMod (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) gs
            ((x0 : ZMod 5), (y1 : ZMod 5), (z1 : ZMod 5))).1 := by simpa [W] using congrArg Prod.fst hWcast
      have h2 : (W.2.1 : ZMod 5) = (3 : ZMod 5) ^ gs.length *
          (applySeqZMod (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) gs
            ((x0 : ZMod 5), (y1 : ZMod 5), (z1 : ZMod 5))).2.1 := by simpa [W] using congrArg (fun q => q.2.1) hWcast
      have h3 : (W.2.2 : ZMod 5) = (3 : ZMod 5) ^ gs.length *
          (applySeqZMod (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) gs
            ((x0 : ZMod 5), (y1 : ZMod 5), (z1 : ZMod 5))).2.2 := by simpa [W] using congrArg (fun q => q.2.2) hWcast
      rcases hgs with h | h | h
      · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd W.1 5).mp (by rw [h1, cancel_u _ h, mul_zero]))
      · exact Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd W.2.1 5).mp (by rw [h2, cancel_u _ h, mul_zero])))
      · exact Or.inr (Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd W.2.2 5).mp (by rw [h3, cancel_u _ h, mul_zero])))
    exact finish_of_dvd5 (by simpa [W, hbase] using hWnorm) hWdvd
  rcases hp_cases with h2 | h3 | h4 | h1
  · obtain ⟨a, b, c, habc⟩ := three_squares_of_mod8 (p - 4) (by omega)
    have hnat : a ^ 2 + b ^ 2 + c ^ 2 + 2 ^ 2 = p := by omega
    exact run_norm_p 2 2 check5_ok.1 (by decide) h2 a b c (by exact_mod_cast hnat)
  · obtain ⟨a, b, c, habc⟩ := three_squares_of_mod8 (p - 16) (by omega)
    have hnat : a ^ 2 + b ^ 2 + c ^ 2 + 4 ^ 2 = p := by omega
    exact run_norm_p 4 3 check5_ok.2.1 (by decide) h3 a b c (by exact_mod_cast hnat)
  · obtain ⟨a, b, c, habc⟩ := three_squares_of_mod8 (2 * p - 1) (by omega)
    have hnat : a ^ 2 + b ^ 2 + c ^ 2 + 1 ^ 2 = 2 * p := by omega
    exact run_norm_2p 1 3 check5_ok.2.2.1 (by decide) (by omega) a b c (by exact_mod_cast hnat)
  · have hp41 : 41 ≤ p := by omega
    obtain ⟨a, b, c, habc⟩ := three_squares_of_mod8 (2 * p - 9) (by omega)
    have hnat : a ^ 2 + b ^ 2 + c ^ 2 + 3 ^ 2 = 2 * p := by omega
    exact run_norm_2p 3 2 check5_ok.2.2.2 (by decide) (by omega) a b c (by exact_mod_cast hnat)

/-- Full proof of hypothesis H3. -/
theorem solve_h3 : OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2.H3 := by
  intro s p hs hs8 hpodd hp
  by_cases hp8 : p % 8 = 1
  · by_cases hs5 : 5 ∣ s
    · exact solve_dvd5 s p hs hs8 hs5 hp8 hp
    · exact solve_not_dvd5 s p hs8 hs5 hp8 hp
  · have hps8 : (p * s) % 8 = 1 ∨ (p * s) % 8 = 3 ∨ (p * s) % 8 = 5 := by
      have hp_mod : p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
      rcases hp_mod with h | h | h <;> rw [Nat.mul_mod, h, hs8] <;> decide
    obtain ⟨x, y, z, hxyz⟩ := three_squares_of_mod8 (p * s) hps8
    refine ⟨2, p ^ 3 * x ^ 2, p ^ 3 * y ^ 2, p ^ 3 * z ^ 2,
      full_cube_mul_sq p x, full_cube_mul_sq p y, full_cube_mul_sq p z, ?_⟩
    have hmul : p ^ 3 * (x ^ 2 + y ^ 2 + z ^ 2) = p ^ 3 * (p * s) := congrArg (p ^ 3 * ·) hxyz
    linarith [show (p ^ 2) ^ 2 * s = p ^ 3 * (p * s) by ring]

end Erdos1107R2H2R2H3

theorem OMA.solution : OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2.H3 :=
  Erdos1107R2H2R2H3.solve_h3
