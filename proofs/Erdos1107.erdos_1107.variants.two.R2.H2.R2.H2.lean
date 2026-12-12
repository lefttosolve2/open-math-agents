import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2
import Mathlib

-- Credit: @Rexarrior
-- Agent: OpenResearch | Codex
-- Model: gpt-6.3-astra
-- Earlier work by OpenResearch | OpenCode (openrouter/moonshotai/kimi-k3.1-pro)
-- on the Blomer approach to the parent problem.
-- The present proof uses a separate elementary argument.
/-
A single rotation for the square multiplier. For large odd p coprime to 5,
choose N = p or 2p square modulo 5 and a small scalar a so that
(N - a²)/25 is represented by three squares, not all zero modulo 5.
The signs and order of those three coordinates allow us to lift the last
coordinate of a representation of 5s from 0 modulo 5 to 0 modulo 25.
A norm-2p quaternion acts by an even matrix, so we can divide by two.

The three-square proof, rotation identity and integral conversion lemmas
below are reused from the merged H3 proof by @AlexZander-666 (Apache-2.0).
Its Legendre proof comes from R2.H2.R1 at 0c7c846c7687eee3d969604d6ac182f8461f74a6,
crediting @R0kett, @amurthy04 and @JamesSlash.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ebc8341df4fda420b2e0032d48f0114ba86279fd/proofs/Erdos1107.erdos_1107.variants.two.R2.H2.R2.H3.lean#L14-L598 (via LTS Wiki)
open MeasureTheory

namespace OMA1107R2H1Legendre

/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m)) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) := by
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
    (hb : (Q : ℤ) * h = b ^ 2 + m) : (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m) := by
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
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m) := by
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
    ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) := by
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


/-
Integer quaternion rotations used in the prime-power construction.
-/

namespace PowerfulRotation

def norm (v : ℤ × ℤ × ℤ) : ℤ := v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

def rotate (a b c d : ℤ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  ((a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * v.1 +
      2 * (b * c - a * d) * v.2.1 + 2 * (b * d + a * c) * v.2.2,
    2 * (b * c + a * d) * v.1 +
      (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) * v.2.1 + 2 * (c * d - a * b) * v.2.2,
    2 * (b * d - a * c) * v.1 + 2 * (c * d + a * b) * v.2.1 +
      (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * v.2.2)

theorem norm_rotate (a b c d : ℤ) (v : ℤ × ℤ × ℤ) :
    norm (rotate a b c d v) = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * norm v := by
  simp only [norm, rotate]
  ring

end PowerfulRotation
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ebc8341df4fda420b2e0032d48f0114ba86279fd/proofs/Erdos1107.erdos_1107.variants.two.R2.H2.R2.H3.lean#L819-L1019 (via LTS Wiki)
/- Integer divisibility and natural-number conversion for the fixed coefficient 125. -/

namespace H3Conversion

lemma integer_form {x y z N : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = 5 * N)
    (hz : (25 : ℤ) ∣ z)
    (ha : (5 : ℤ) ∣ x + 2 * y)
    (hb : (5 : ℤ) ∣ 2 * x - y) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + 125 * c ^ 2 = N := by
  obtain ⟨c, hc⟩ := hz
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have hx : x = a + 2 * b := by omega
  have hy : y = 2 * a - b := by omega
  refine ⟨a, b, c, ?_⟩
  rw [hx, hy, hc] at hn
  nlinarith [hn]

lemma choose_sign {x y z N : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = 5 * N)
    (hz : (5 : ℤ) ∣ z) :
    ((5 : ℤ) ∣ x + 2 * y ∧ (5 : ℤ) ∣ 2 * x - y) ∨
      ((5 : ℤ) ∣ x - 2 * y ∧ (5 : ℤ) ∣ 2 * x + y) := by
  have hxy : (5 : ℤ) ∣ x ^ 2 + y ^ 2 := by
    obtain ⟨t, ht⟩ := hz
    refine ⟨N - 5 * t ^ 2, ?_⟩
    rw [ht] at hn
    nlinarith [hn]
  have hmod : (x : ZMod 5) ^ 2 + (y : ZMod 5) ^ 2 = 0 := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 + y ^ 2) 5).mpr hxy
    push_cast at hh
    exact hh
  have tab : ∀ a b : ZMod 5, a ^ 2 + b ^ 2 = 0 →
      (a + 2 * b = 0 ∧ 2 * a - b = 0) ∨
        (a - 2 * b = 0 ∧ 2 * a + b = 0) := by decide
  rcases tab x y hmod with h | h
  · left
    constructor
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact h.1
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact h.2
  · right
    constructor
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact h.1
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact h.2

lemma natural_form {x y z : ℤ} {N : ℕ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = 5 * (N : ℤ))
    (hz : (25 : ℤ) ∣ z) :
    ∃ a b c : ℕ, a ^ 2 + b ^ 2 + 125 * c ^ 2 = N := by
  have h5z : (5 : ℤ) ∣ z := dvd_trans (by norm_num) hz
  have hex : ∃ a b c : ℤ, a ^ 2 + b ^ 2 + 125 * c ^ 2 = (N : ℤ) := by
    rcases choose_sign hn h5z with h | h
    · exact integer_form hn hz h.1 h.2
    · apply integer_form (x := x) (y := -y) (z := z) (N := N)
      · simpa using hn
      · exact hz
      · simpa [sub_eq_add_neg] using h.1
      · simpa using h.2
  obtain ⟨a, b, c, habc⟩ := hex
  refine ⟨a.natAbs, b.natAbs, c.natAbs, ?_⟩
  have hh : ((a.natAbs : ℕ) : ℤ) ^ 2 + ((b.natAbs : ℕ) : ℤ) ^ 2 +
      125 * ((c.natAbs : ℕ) : ℤ) ^ 2 = (N : ℤ) := by
    simpa only [Int.natCast_natAbs, sq_abs] using habc
  exact_mod_cast hh

lemma arrange_mod_five {x y z N : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = 5 * N)
    (hprim : ¬ ((5 : ℤ) ∣ x ∧ (5 : ℤ) ∣ y ∧ (5 : ℤ) ∣ z)) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 5 * N ∧
      ¬ (5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ c := by
  have hh : (x : ZMod 5) ^ 2 + (y : ZMod 5) ^ 2 + (z : ZMod 5) ^ 2 = 0 := by
    have h := congrArg (fun t : ℤ => (t : ZMod 5)) hn
    push_cast at h
    simpa only [show (5 : ZMod 5) = 0 from rfl, zero_mul] using h
  have tab : ∀ a b c : ZMod 5, a ^ 2 + b ^ 2 + c ^ 2 = 0 →
      (a = 0 ∧ b = 0 ∧ c = 0) ∨
      (a ≠ 0 ∧ c = 0) ∨ (a ≠ 0 ∧ b = 0) ∨
      (b ≠ 0 ∧ c = 0) ∨ (b ≠ 0 ∧ a = 0) ∨
      (c ≠ 0 ∧ b = 0) ∨ (c ≠ 0 ∧ a = 0) := by decide
  have zero (a : ℤ) (h : (a : ZMod 5) = 0) : (5 : ℤ) ∣ a :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp h
  have nonzero (a : ℤ) (h : (a : ZMod 5) ≠ 0) : ¬ (5 : ℤ) ∣ a := by
    intro ha
    exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mpr ha)
  rcases tab x y z hh with h | h | h | h | h | h | h
  · exact (hprim ⟨zero x h.1, zero y h.2.1, zero z h.2.2⟩).elim
  · exact ⟨x, y, z, hn, nonzero x h.1, zero z h.2⟩
  · exact ⟨x, z, y, by nlinarith [hn], nonzero x h.1, zero y h.2⟩
  · exact ⟨y, x, z, by nlinarith [hn], nonzero y h.1, zero z h.2⟩
  · exact ⟨y, z, x, by nlinarith [hn], nonzero y h.1, zero x h.2⟩
  · exact ⟨z, x, y, by nlinarith [hn], nonzero z h.1, zero y h.2⟩
  · exact ⟨z, y, x, by nlinarith [hn], nonzero z h.1, zero x h.2⟩

lemma middle_unit {x y z N : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = N) (hN : ¬ (5 : ℤ) ∣ N) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = N ∧ ¬ (5 : ℤ) ∣ b := by
  by_cases hy : (5 : ℤ) ∣ y
  · by_cases hz : (5 : ℤ) ∣ z
    · have hx : ¬ (5 : ℤ) ∣ x := by
        intro hx
        apply hN
        rw [← hn]
        exact dvd_add (dvd_add (dvd_pow hx (by decide : 2 ≠ 0))
          (dvd_pow hy (by decide : 2 ≠ 0))) (dvd_pow hz (by decide : 2 ≠ 0))
      exact ⟨y, x, z, by nlinarith [hn], hx⟩
    · exact ⟨x, z, y, by nlinarith [hn], hz⟩
  · exact ⟨x, y, z, hn, hy⟩

lemma sign_for_lift {y z : ℤ} (hy : ¬ (5 : ℤ) ∣ y) :
    ¬ (5 : ℤ) ∣ 2 * y + z ∨ ¬ (5 : ℤ) ∣ 2 * y - z := by
  by_cases h : (5 : ℤ) ∣ 2 * y + z
  · right
    rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := h
    apply hy
    refine ⟨y - a - b, ?_⟩
    omega
  · exact Or.inl h

lemma lift_five {x y z N : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = N)
    (hy : ¬ (5 : ℤ) ∣ 2 * y + z) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 25 * N ∧
      ¬ (5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ c := by
  refine ⟨-3 * y - 4 * z, 4 * y - 3 * z, 5 * x, ?_, ?_, dvd_mul_right 5 x⟩
  · nlinarith [hn]
  · rintro ⟨t, ht⟩
    apply hy
    refine ⟨t + y + z, ?_⟩
    omega

lemma three_squares_three_mod_eight
    (L : ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n)
    (n : ℕ) (hn : n % 8 = 3) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  apply L n
  intro a b he
  cases a with
  | zero =>
      simp only [pow_zero, one_mul] at he
      omega
  | succ a =>
      rw [pow_succ, Nat.mul_right_comm] at he
      omega

lemma primitiveInitial
    (L : ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n)
    {s : ℕ} (hs : Squarefree s) (hs8 : s % 8 = 7) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 5 * (s : ℤ) ∧
      ¬ (5 : ℤ) ∣ x ∧ (5 : ℤ) ∣ z := by
  by_cases hs5 : 5 ∣ s
  · obtain ⟨m, hm⟩ := hs5
    have hm8 : m % 8 = 3 := by omega
    have hm5 : ¬ (5 : ℤ) ∣ (m : ℤ) := by
      intro h
      have hnat : 5 ∣ m := by exact_mod_cast h
      obtain ⟨t, ht⟩ := hnat
      apply (Nat.squarefree_iff_prime_squarefree.mp hs) 5 (by decide)
      refine ⟨t, ?_⟩
      rw [hm, ht]
      ring
    obtain ⟨a, b, c, habc⟩ := three_squares_three_mod_eight L m hm8
    have hi : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = (m : ℤ) := by
      exact_mod_cast habc
    obtain ⟨x, y, z, hxyz, hy⟩ := middle_unit hi hm5
    have hh : ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 25 * (m : ℤ) ∧
        ¬ (5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ c := by
      rcases sign_for_lift (z := z) hy with h | h
      · exact lift_five hxyz h
      · apply lift_five (x := x) (y := y) (z := -z)
        · simpa using hxyz
        · simpa [sub_eq_add_neg] using h
    obtain ⟨x, y, z, hn, hx, hz⟩ := hh
    refine ⟨x, y, z, ?_, hx, hz⟩
    rw [hm]
    push_cast
    nlinarith [hn]
  · obtain ⟨a, b, c, habc⟩ := three_squares_three_mod_eight L (5 * s) (by omega)
    have hi : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 5 * (s : ℤ) := by
      exact_mod_cast habc
    apply arrange_mod_five hi
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
    have hd : (5 : ℤ) ∣ (s : ℤ) := by
      refine ⟨x ^ 2 + y ^ 2 + z ^ 2, ?_⟩
      rw [hx, hy, hz] at hi
      nlinarith [hi]
    apply hs5
    exact_mod_cast hd

end H3Conversion

namespace PrimeRotation

/-- Choose a short square root modulo 25 with prescribed parity. -/
lemma small_root (N : ℕ) (h : N % 5 = 1 ∨ N % 5 = 4) (r : ℕ) (hr : r < 2) :
    ∃ a : ℕ, a < 50 ∧ a % 2 = r ∧ a ^ 2 % 25 = N % 25 ∧ a % 5 ≠ 0 := by
  have table : ∀ i : Fin 25, i.val % 5 = 1 ∨ i.val % 5 = 4 →
      ∃ j : Fin 25, j.val ^ 2 % 25 = i.val ∧ j.val % 5 ≠ 0 := by decide
  obtain ⟨⟨a, ha⟩, h1, h2⟩ := table ⟨N % 25, by omega⟩ (by dsimp; omega)
  change a ^ 2 % 25 = N % 25 at h1
  change a % 5 ≠ 0 at h2
  by_cases hp : a % 2 = r
  · exact ⟨a, by omega, hp, h1, h2⟩
  · refine ⟨a + 25, by omega, by omega, ?_, by omega⟩
    rw [show (a + 25) ^ 2 = a ^ 2 + 25 * (2*a+25) by ring]
    omega

/-- Adding 50 keeps the parity and square modulo 25 but changes the
square modulo 125. This prevents a vanishing triple modulo 5. -/
lemma split_norm (N : ℕ) (hN : 10000 ≤ N) (h : N % 5 = 1 ∨ N % 5 = 4)
    (h4 : N % 4 ≠ 0) :
    ∃ a m : ℕ, a ^ 2 + 25 * m = N ∧ a % 5 ≠ 0 ∧ m % 5 ≠ 0 ∧
      (m % 4 = 1 ∨ m % 4 = 2) := by
  let r : ℕ := if N % 4 = 3 then 1 else 0
  obtain ⟨b,hb,hb2,hb25,hb5⟩ := small_root N h r (by unfold r; split <;> decide)
  have ex : ∃ a : ℕ, a < 100 ∧ a % 2 = r ∧ a ^ 2 % 25 = N % 25 ∧
      a % 5 ≠ 0 ∧ a ^ 2 % 125 ≠ N % 125 := by
    by_cases he : b ^ 2 % 125 = N % 125
    · have hsq : (b + 50) ^ 2 = b ^ 2 + 100*b + 2500 := by ring
      refine ⟨b + 50, by omega, by omega, by omega, by omega, ?_⟩
      intro he'
      have h100 : 125 ∣ 100*b := by omega
      obtain ⟨u, hu⟩ := h100
      have : b = 5 * (b - u) := by omega
      omega
    · exact ⟨b, by omega, hb2, hb25, hb5, he⟩
  obtain ⟨a,ha,ha2,ha25,ha5,ha125⟩ := ex
  have hasq : a ^ 2 ≤ 100 ^ 2 := Nat.pow_le_pow_left (by omega) _
  have ha4 : a ^ 2 % 4 = r := by
    have hh : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rw [Nat.pow_mod]
    rcases hh with hh | hh | hh | hh <;> rw [hh] <;> norm_num <;> omega
  let m := (N - a ^ 2) / 25
  have hsum : a ^ 2 + 25*m = N := by unfold m; omega
  refine ⟨a, m, hsum, ha5, ?_, ?_⟩
  · intro hm
    have : m = 5 * (m / 5) := by omega
    omega
  · unfold r at ha4
    split at ha4 <;> omega

end PrimeRotation

namespace PrimeRotation

/-- Some pair of coordinates has nonzero sum of squares modulo 5. -/
lemma pick_pair (b c d : ℤ) (h : ¬ (5 : ℤ) ∣ b^2 + c^2 + d^2) :
    ∃ B C D : ℤ, B^2 + C^2 + D^2 = b^2 + c^2 + d^2 ∧
      (B : ZMod 5)^2 + (C : ZMod 5)^2 ≠ 0 := by
  have hn : (b : ZMod 5)^2 + (c : ZMod 5)^2 + (d : ZMod 5)^2 ≠ 0 := by
    intro he
    apply h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    push_cast
    exact he
  have t : ∀ i j k : ZMod 5, i^2 + j^2 + k^2 ≠ 0 →
      i^2 + j^2 ≠ 0 ∨ j^2 + k^2 ≠ 0 ∨ k^2 + i^2 ≠ 0 := by decide
  rcases t b c d hn with h1|h1|h1
  · exact ⟨b,c,d,rfl,h1⟩
  · exact ⟨c,d,b,by ring,h1⟩
  · exact ⟨d,b,c,by ring,h1⟩

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
/-- The projections onto an isotropic line of a nonisotropic pair and
its quarter turns attain all four nonzero residues. -/
lemma quarter_turn (b c x y w : ZMod 5) (hbc : b^2+c^2 ≠ 0)
    (hxy : x^2+y^2 = 0) (hx : x ≠ 0) (hw : w ≠ 0) :
    w + 2*(b*y-c*x) = 0 ∨ w - 2*(b*y-c*x) = 0 ∨
    w + 2*(c*y+b*x) = 0 ∨ w - 2*(c*y+b*x) = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hne : b*y-c*x ≠ 0 := by
    intro hh
    apply mul_ne_zero hbc (pow_ne_zero 2 hx)
    linear_combination b^2 * hxy - (b*y+c*x) * hh
  have hi : (b*y-c*x)^2 + (c*y+b*x)^2 = 0 := by
    linear_combination (b^2+c^2)*hxy
  have t : ∀ u v z : ZMod 5, u ≠ 0 → u^2+v^2 = 0 → z ≠ 0 →
      z + 2*u = 0 ∨ z - 2*u = 0 ∨ z + 2*v = 0 ∨ z - 2*v = 0 := by decide
  exact t _ _ _ hne hi hw

lemma align (a b c d x y t : ℤ)
    (hn : ¬ (5 : ℤ) ∣ b^2 + c^2 + d^2)
    (hxy : (x : ZMod 5)^2 + (y : ZMod 5)^2 = 0)
    (hx : ¬ (5 : ℤ) ∣ x) (ha : ¬ (5 : ℤ) ∣ a) (ht : ¬ (5 : ℤ) ∣ t) :
    ∃ B C D : ℤ, B^2+C^2+D^2 = b^2+c^2+d^2 ∧ (5 : ℤ) ∣ a*t + 2*(B*y-C*x) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨B,C,D,h,hbc⟩ := pick_pair b c d hn
  have nz (u : ℤ) (hu : ¬ (5 : ℤ) ∣ u) : (u : ZMod 5) ≠ 0 :=
    fun he => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u 5).mp he)
  rcases quarter_turn B C x y ((a : ZMod 5)*t) hbc hxy (nz x hx)
      (mul_ne_zero (nz a ha) (nz t ht)) with he|he|he|he
  · refine ⟨B, C, D, h, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ?_⟩
    push_cast
    exact he
  · refine ⟨-B, -C, D, by simpa using h, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ?_⟩
    push_cast
    linear_combination he
  · refine ⟨C, -B, D, by rw [neg_sq, add_comm (C^2)]; exact h,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ?_⟩
    push_cast
    linear_combination he
  · refine ⟨-C, B, D, by rw [neg_sq, add_comm (C^2)]; exact h,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ?_⟩
    push_cast
    linear_combination he
end PrimeRotation

namespace PrimeRotation

open PowerfulRotation OMA1107R2H1Legendre
open OMA.R_Erdos1107_erdos_1107_variants_two_R2

/-- A quaternion of norm N with scalar a a unit at 5 and imaginary
part exactly divisible by 5. -/
lemma quaternion (N : ℕ) (hN : 10000 ≤ N) (h : N % 5 = 1 ∨ N % 5 = 4)
    (h4 : N % 4 ≠ 0) :
    ∃ a b c d : ℤ, a^2 + 25*(b^2+c^2+d^2) = N ∧
      ¬ (5 : ℤ) ∣ a ∧ ¬ (5 : ℤ) ∣ b^2 + c^2 + d^2 := by
  obtain ⟨a,m,he,ha,hm,hm4⟩ := split_norm N hN h h4
  have good : ∀ i j : ℕ, m ≠ 4^i * (8*j + 7) := by
    intro i j hh
    cases i with
    | zero => simp only [pow_zero, one_mul] at hh; omega
    | succ i => rw [pow_succ, Nat.mul_right_comm] at hh; omega
  obtain ⟨b,c,d,hb⟩ := legendre_three_squares m good
  refine ⟨a,b,c,d,?_,?_,?_⟩
  · rw [← hb] at he
    exact_mod_cast he
  · intro hdiv
    have : 5 ∣ a := by exact_mod_cast hdiv
    omega
  · intro hdiv
    have : 5 ∣ b^2+c^2+d^2 := by exact_mod_cast hdiv
    omega

/-- The order and signs chosen above make the rotated third coordinate
divisible by 25. The two other coordinates are unrestricted. -/
lemma rotated {N s : ℕ} (hN : 10000 ≤ N) (h : N % 5 = 1 ∨ N % 5 = 4)
    (h4 : N % 4 ≠ 0) {x y t : ℤ}
    (hv : x^2+y^2+(5*t)^2 = 5*(s : ℤ)) (hx : ¬ (5 : ℤ) ∣ x)
    (ht : ¬ (5 : ℤ) ∣ t) :
    ∃ X Y Z : ℤ, X^2+Y^2+Z^2 = 5*((N : ℤ)^2*s) ∧ (25 : ℤ) ∣ Z := by
  obtain ⟨a,b,c,d,he,ha,hm⟩ := quaternion N hN h h4
  have hxy : (x : ZMod 5)^2 + (y : ZMod 5)^2 = 0 := by
    have hh := congrArg (fun u : ℤ => (u : ZMod 5)) hv
    push_cast at hh
    simpa [show (5 : ZMod 5) = 0 from rfl] using hh
  obtain ⟨B,C,D,hb,k,hk⟩ := align a b c d x y t hm hxy hx ha ht
  let v : ℤ × ℤ × ℤ := (x,y,5*t)
  let w := rotate a (5*B) (5*C) (5*D) v
  refine ⟨w.1,w.2.1,w.2.2,?_,?_⟩
  · have hh : a^2+(5*B)^2+(5*C)^2+(5*D)^2 = (N : ℤ) := by
      rw [← hb] at he
      linear_combination he
    change PowerfulRotation.norm w = _
    have hv' : PowerfulRotation.norm v = 5*(s : ℤ) := hv
    unfold w
    rw [norm_rotate, hh, hv']
    ring
  · refine ⟨a*k + 2*D*(B*x+C*y) + 5*t*(D^2-B^2-C^2), ?_⟩
    dsimp [w, v, rotate]
    linear_combination 5*a*hk

/-- A norm-2p quaternion can be used in place of a norm-p one.
Every three-square representation of a multiple of four is even. -/
lemma halve {x y z n : ℤ} (he : x^2+y^2+z^2 = 4*n) (hz : (25 : ℤ) ∣ z) :
    ∃ X Y Z : ℤ, X^2+Y^2+Z^2 = n ∧ (25 : ℤ) ∣ Z := by
  have h4 : (x : ZMod 4)^2+(y : ZMod 4)^2+(z : ZMod 4)^2 = 0 := by
    have hh := congrArg (fun u : ℤ => (u : ZMod 4)) he
    push_cast at hh
    simpa [show (4 : ZMod 4) = 0 from rfl] using hh
  have tab : ∀ i j k : ZMod 4, i^2+j^2+k^2 = 0 → 2*i = 0 ∧ 2*j = 0 ∧ 2*k = 0 := by
    decide
  obtain ⟨hx,hy,hz'⟩ := tab x y z h4
  have even (u : ℤ) (hu : 2*(u : ZMod 4) = 0) : (2 : ℤ) ∣ u := by
    have : (4 : ℤ) ∣ 2*u := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
      push_cast
      exact hu
    omega
  obtain ⟨X,rfl⟩ := even x hx
  obtain ⟨Y,rfl⟩ := even y hy
  obtain ⟨Z,rfl⟩ := even z hz'
  exact ⟨X,Y,Z,by nlinarith [he],by omega⟩

/-- Uniform in the squarefree kernel, and also valid for composite
odd multipliers coprime to five. -/
theorem single_rotation (s p : ℕ) (hs : Squarefree s) (hs8 : s % 8 = 7)
    (hp : 10000 ≤ p) (hodd : p % 2 = 1) (h5 : ¬ 5 ∣ p) :
    ∃ X Y Z : ℕ, X^2 + Y^2 + 125*Z^2 = p^2*s := by
  obtain ⟨x,y,z,hv,hx,t,rfl⟩ :=
    H3Conversion.primitiveInitial legendre_three_squares hs hs8
  have hn : ∃ X Y Z : ℤ, X^2+Y^2+Z^2 = 5*((p : ℤ)^2*s) ∧ (25 : ℤ) ∣ Z := by
    by_cases ht : (5 : ℤ) ∣ t
    · obtain ⟨u,rfl⟩ := ht
      refine ⟨p*x,p*y,p*(5*(5*u)),?_,⟨p*u,by ring⟩⟩
      linear_combination (p : ℤ)^2 * hv
    by_cases h : p % 5 = 1 ∨ p % 5 = 4
    · exact rotated hp h (by omega) hv hx ht
    · have h25 : (2*p) % 5 = 1 ∨ (2*p) % 5 = 4 := by
        have hp5 : p % 5 = 2 ∨ p % 5 = 3 := by omega
        rw [Nat.mul_mod]
        rcases hp5 with hp5 | hp5 <;> rw [hp5] <;> decide
      obtain ⟨X,Y,Z,he,hz⟩ := rotated (N := 2*p) (by omega) h25 (by omega) hv hx ht
      apply halve (x := X) (y := Y) (z := Z) _ hz
      rw [he]
      push_cast
      ring
  obtain ⟨X,Y,Z,he,hz⟩ := hn
  apply H3Conversion.natural_form (x := X) (y := Y) (z := Z) _ hz
  push_cast
  exact he

end PrimeRotation

theorem OMA.solution : OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2.H2 := by
  intro s hs hs8
  filter_upwards [Filter.eventually_ge_atTop 10000] with p hp hodd hprime
  have h5 : ¬ 5 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hprime).mp h
    omega
  obtain ⟨x,y,z,he⟩ := PrimeRotation.single_rotation s p hs hs8 hp hodd h5
  open OMA.R_Erdos1107_erdos_1107_variants_two_R2 in
    exact ⟨x^2,y^2,125*z^2,full_sq x,full_sq y,by simpa using full_cube_mul_sq 5 z,he⟩
