import OMAStatements.S_mo_284994
import Mathlib

-- Problem: mo-284994. An integer polynomial f taking integer values at all n-th roots of unity
-- satisfies f(zeta^(p^e)) = f(zeta^(p^(e-1))) modulo p^e.
-- Proof idea: the value of f at a root of unity depends only on its order (cyclotomic
-- polynomials are minimal polynomials). Averaging f(x) and f(x) * x^m over the p-th roots x of
-- a point y (m the prime-to-p part of n) gives integer polynomials in y; from them we build
-- g and q, integer valued on the (n/p)-th roots of unity, with g(order d) = f(order p*d),
-- q(order d) = (f(order d) - f(order p*d)) / p for d prime to p and q(order d) = 0 for p | d.
-- Strong induction on n then yields: p^e * d | n implies f(order d) = f(order p*d) mod p^e.

namespace OMA.P_mo_284994

open OMA.S_mo_284994 Polynomial

/-- Integer valued on all n-th roots of unity. -/
def IV (n : ℕ) (f : ℤ[X]) : Prop := ∀ z : ℂ, z ^ n = 1 → ∃ a : ℤ, aeval z f = (a : ℂ)

lemma same_val {d : ℕ} (hd : 0 < d) {z z' : ℂ} (hz : IsPrimitiveRoot z d)
    (hz' : IsPrimitiveRoot z' d) {f : ℤ[X]} {a : ℤ} (h : aeval z f = (a : ℂ)) :
    aeval z' f = (a : ℂ) := by
  have h0 : aeval z (f - C a) = 0 := by simp [h]
  have hdvd : cyclotomic d ℤ ∣ f - C a := by
    rw [cyclotomic_eq_minpoly hz hd]
    exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hd) h0
  obtain ⟨r, hr⟩ := hdvd
  have hroot : aeval z' (cyclotomic d ℤ) = 0 := by
    have := (isRoot_cyclotomic_iff_charZero (R := ℂ) hd).2 hz'
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact this
  have h1 : aeval z' (f - C a) = 0 := by rw [hr, map_mul, hroot, zero_mul]
  simpa [sub_eq_zero] using h1

lemma trace_poly {p : ℕ} (g : ℤ[X]) : ∃ q : ℤ[X], ∀ ω η : ℂ, IsPrimitiveRoot ω p →
    ∑ i ∈ Finset.range p, aeval (ω ^ i * η) g = p * aeval (η ^ p) q := by
  induction g using Polynomial.induction_on' with
  | add g1 g2 h1 h2 =>
    obtain ⟨q1, h1⟩ := h1
    obtain ⟨q2, h2⟩ := h2
    exact ⟨q1 + q2, fun ω η h => by
      simp [Finset.sum_add_distrib, h1 ω η h, h2 ω η h, mul_add]⟩
  | monomial k a =>
    by_cases hk : p ∣ k
    · obtain ⟨j, rfl⟩ := hk
      refine ⟨monomial j a, fun ω η h => ?_⟩
      have e : ∀ i, (ω ^ i * η) ^ (p * j) = (η ^ p) ^ j := by
        intro i
        rw [mul_pow, ← pow_mul, mul_comm i, mul_assoc, pow_mul ω p, h.pow_eq_one, one_pow,
          one_mul, pow_mul]
      simp [aeval_monomial, e]
    · refine ⟨0, fun ω η h => ?_⟩
      have hne : ω ^ k ≠ 1 := fun h1 => hk ((h.pow_eq_one_iff_dvd k).1 h1)
      have hs : ∑ i ∈ Finset.range p, (ω ^ k) ^ i = 0 := by
        have h2 := geom_sum_mul (ω ^ k) p
        have h3 : (ω ^ k) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
        rw [h3, sub_self] at h2
        exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hne)
      have e : ∀ i, (ω ^ i * η) ^ k = (ω ^ k) ^ i * η ^ k := by
        intro i
        rw [mul_pow, ← pow_mul, mul_comm i, pow_mul]
      simp [aeval_monomial, e, ← Finset.mul_sum, ← Finset.sum_mul, hs]

lemma prim_of_dvd {p d : ℕ} (hp : p.Prime) (hpd : p ∣ d) {θ : ℂ}
    (hθ : IsPrimitiveRoot θ (p * d)) (i : ℕ) : IsPrimitiveRoot ((θ ^ d) ^ i * θ) (p * d) := by
  have e : (θ ^ d) ^ i * θ = θ ^ (1 + d * i) := by ring
  rw [e]
  apply hθ.pow_of_coprime
  apply Nat.Coprime.mul_right
  · rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro h
    have h1 : p ∣ 1 := (Nat.dvd_add_left (hpd.mul_right i)).1 h
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
  · simp [Nat.coprime_add_mul_left_left]

lemma prim_of_not_dvd {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hpd : ¬ p ∣ d) {θ : ℂ}
    (hθ : IsPrimitiveRoot θ (p * d)) : ∃ i0 < p, IsPrimitiveRoot ((θ ^ d) ^ i0 * θ) d ∧
      ∀ i < p, i ≠ i0 → IsPrimitiveRoot ((θ ^ d) ^ i * θ) (p * d) := by
  have := Fact.mk hp
  have hd0 : (d : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hi0 : ((1 + d * (-(d : ZMod p)⁻¹).val : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    field_simp
    ring
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hi0
  refine ⟨(-(d : ZMod p)⁻¹).val, ZMod.val_lt _, ?_, ?_⟩
  · have e : (θ ^ d) ^ (-(d : ZMod p)⁻¹).val * θ = (θ ^ p) ^ c := by
      rw [← pow_mul θ p c, ← hc]
      ring
    rw [e]
    apply (hθ.pow (Nat.mul_pos hp.pos hd) rfl).pow_of_coprime
    have h1 : Nat.Coprime (1 + d * (-(d : ZMod p)⁻¹).val) d := by
      simp [Nat.coprime_add_mul_left_left]
    rw [hc] at h1
    exact h1.coprime_mul_left
  · intro i hi hne
    have e : (θ ^ d) ^ i * θ = θ ^ (1 + d * i) := by ring
    rw [e]
    apply hθ.pow_of_coprime
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro h
      have h1 : ((1 + d * i : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
      push_cast at h1
      have h2 : (i : ZMod p) = -(d : ZMod p)⁻¹ := by
        field_simp
        linear_combination h1
      apply hne
      rw [← h2, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
    · simp [Nat.coprime_add_mul_left_left]

lemma gq_vals {p n m k : ℕ} (hp : p.Prime) (hn : n = p ^ k * m) (hm : ¬ p ∣ m) (f : ℤ[X]) :
    ∃ g q : ℤ[X], ∀ (d : ℕ) (θ : ℂ) (b : ℤ), 0 < d → p * d ∣ n → IsPrimitiveRoot θ (p * d) →
      (∀ z : ℂ, IsPrimitiveRoot z (p * d) → aeval z f = (b : ℂ)) →
      (p ∣ d → aeval (θ ^ p) g = (b : ℂ) ∧ aeval (θ ^ p) q = 0) ∧
      (¬ p ∣ d → ∃ z0 : ℂ, IsPrimitiveRoot z0 d ∧ aeval (θ ^ p) g = (b : ℂ) ∧
        (p : ℂ) * aeval (θ ^ p) q = aeval z0 f - b) := by
  obtain ⟨q0, h0⟩ := trace_poly (p := p) f
  obtain ⟨q, h1⟩ := trace_poly (p := p) (f * X ^ m)
  refine ⟨q0 - q, q, fun d θ b hd hdn hθ hb => ?_⟩
  have hω : IsPrimitiveRoot (θ ^ d) p := hθ.pow (Nat.mul_pos hp.pos hd) (mul_comm p d)
  have e0 := h0 (θ ^ d) θ hω
  have e1 := h1 (θ ^ d) θ hω
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hgeom : ∑ i ∈ Finset.range p, ((θ ^ d) ^ i * θ) ^ m = 0 := by
    have hωm : IsPrimitiveRoot ((θ ^ d) ^ m) p :=
      hω.pow_of_coprime m ((hp.coprime_iff_not_dvd.2 hm).symm)
    have h2 := hωm.geom_sum_eq_zero hp.one_lt
    have e : ∀ i, ((θ ^ d) ^ i * θ) ^ m = ((θ ^ d) ^ m) ^ i * θ ^ m := by
      intro i
      ring
    simp only [e, ← Finset.sum_mul, h2, zero_mul]
  simp only [map_mul, aeval_X_pow] at e1
  constructor
  · intro hpd
    have hv : ∀ i, aeval ((θ ^ d) ^ i * θ) f = (b : ℂ) :=
      fun i => hb _ (prim_of_dvd hp hpd hθ i)
    simp only [hv] at e0 e1
    rw [← Finset.mul_sum, hgeom, mul_zero] at e1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at e0
    have hq : aeval (θ ^ p) q = 0 := by
      rcases mul_eq_zero.1 e1.symm with h | h
      · exact absurd h hpC
      · exact h
    have hq0 : aeval (θ ^ p) q0 = (b : ℂ) := (mul_left_cancel₀ hpC e0).symm
    exact ⟨by rw [map_sub, hq, hq0, sub_zero], hq⟩
  · intro hpd
    obtain ⟨i0, hi0, hz0, hrest⟩ := prim_of_not_dvd hp hd hpd hθ
    refine ⟨_, hz0, ?_⟩
    have hz0m : ((θ ^ d) ^ i0 * θ) ^ m = 1 := by
      have hdm : d ∣ m := by
        apply Nat.Coprime.dvd_of_dvd_mul_left
          (Nat.Coprime.pow_right k ((hp.coprime_iff_not_dvd.2 hpd).symm))
        rw [← hn]
        exact dvd_trans (dvd_mul_left d p) hdn
      obtain ⟨c, rfl⟩ := hdm
      rw [pow_mul, hz0.pow_eq_one, one_pow]
    have key : ∀ F : ℂ → ℂ,
        ∑ i ∈ Finset.range p, aeval ((θ ^ d) ^ i * θ) f * F ((θ ^ d) ^ i * θ) =
          (b : ℂ) * ∑ i ∈ Finset.range p, F ((θ ^ d) ^ i * θ) +
            (aeval ((θ ^ d) ^ i0 * θ) f - b) * F ((θ ^ d) ^ i0 * θ) := by
      intro F
      rw [Finset.mul_sum, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i0]
      · ring
      · intro i hi hne
        rw [hb _ (hrest i (Finset.mem_range.1 hi) hne)]
        ring
      · intro h
        exact absurd (Finset.mem_range.2 hi0) h
    have k0 := key (fun _ => 1)
    have k1 := key (fun z => z ^ m)
    simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at k0
    simp only [hgeom, hz0m, mul_zero, zero_add, mul_one] at k1
    rw [k0] at e0
    rw [k1] at e1
    constructor
    · rw [map_sub]
      apply mul_left_cancel₀ hpC
      rw [mul_sub, ← e0, ← e1]
      ring
    · rw [← e1]

lemma int_of_mul {p : ℕ} (hp : p ≠ 0) {x : ℂ} (hx : IsIntegral ℤ x) {k : ℤ}
    (h : (p : ℂ) * x = k) : ∃ c : ℤ, x = c := by
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have hx' : x = (((k : ℚ) / (p : ℚ) : ℚ) : ℂ) := by
    push_cast
    field_simp
    linear_combination h
  rw [hx'] at hx
  have h1 : IsIntegral ℤ ((k : ℚ) / (p : ℚ)) :=
    (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).1 hx
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  exact ⟨c, by rw [hx', ← hc]; simp⟩

lemma isIntegral_aeval {x : ℂ} (hx : IsIntegral ℤ x) (q : ℤ[X]) : IsIntegral ℤ (aeval x q) := by
  induction q using Polynomial.induction_on' with
  | add g1 g2 h1 h2 => rw [map_add]; exact h1.add h2
  | monomial k a =>
    rw [aeval_monomial]
    exact (isIntegral_algebraMap).mul (hx.pow k)

lemma gq {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hpn : p ∣ n) {f : ℤ[X]} (hf : IV n f) :
    ∃ g q : ℤ[X], IV (n / p) g ∧ IV (n / p) q ∧
      (∀ (d : ℕ) (θ : ℂ), p * d ∣ n → IsPrimitiveRoot θ (p * d) →
        aeval (θ ^ p) g = aeval θ f) ∧
      (∀ (d : ℕ) (θ : ℂ), p * d ∣ n → p ∣ d → IsPrimitiveRoot θ (p * d) →
        aeval (θ ^ p) q = 0) ∧
      (∀ (d : ℕ) (θ z : ℂ) (a b : ℤ), p * d ∣ n → ¬ p ∣ d → IsPrimitiveRoot θ (p * d) →
        IsPrimitiveRoot z d → aeval z f = (a : ℂ) → aeval θ f = (b : ℂ) →
        (p : ℂ) * aeval (θ ^ p) q = a - b) := by
  obtain ⟨k, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  obtain ⟨g, q, H⟩ := gq_vals hp hnm hm f
  have main : ∀ (d : ℕ) (θ : ℂ), p * d ∣ n → IsPrimitiveRoot θ (p * d) →
      ∃ b : ℤ, aeval θ f = (b : ℂ) ∧ 0 < d ∧
        (p ∣ d → aeval (θ ^ p) g = (b : ℂ) ∧ aeval (θ ^ p) q = 0) ∧
        (¬ p ∣ d → ∃ z0 : ℂ, IsPrimitiveRoot z0 d ∧ aeval (θ ^ p) g = (b : ℂ) ∧
          (p : ℂ) * aeval (θ ^ p) q = aeval z0 f - b) := by
    intro d θ hdn hθ
    have hpd : 0 < p * d := Nat.pos_of_dvd_of_pos hdn hn
    have hd : 0 < d := Nat.pos_of_mul_pos_left hpd
    obtain ⟨b, hb⟩ := hf θ ((hθ.pow_eq_one_iff_dvd n).2 hdn)
    exact ⟨b, hb, hd, H d θ b hd hdn hθ (fun z hz => same_val hpd hθ hz hb)⟩
  have hG : ∀ (d : ℕ) (θ : ℂ), p * d ∣ n → IsPrimitiveRoot θ (p * d) →
      aeval (θ ^ p) g = aeval θ f := by
    intro d θ hdn hθ
    obtain ⟨b, hb, hd, h1, h2⟩ := main d θ hdn hθ
    by_cases hpd : p ∣ d
    · rw [(h1 hpd).1, hb]
    · obtain ⟨z0, -, h3, -⟩ := h2 hpd
      rw [h3, hb]
  have hQ : ∀ (d : ℕ) (θ z : ℂ) (a b : ℤ), p * d ∣ n → ¬ p ∣ d → IsPrimitiveRoot θ (p * d) →
      IsPrimitiveRoot z d → aeval z f = (a : ℂ) → aeval θ f = (b : ℂ) →
      (p : ℂ) * aeval (θ ^ p) q = a - b := by
    intro d θ z a b hdn hpd hθ hz ha hb
    obtain ⟨b', hb', hd, -, h2⟩ := main d θ hdn hθ
    obtain ⟨z0, hz0, -, h3⟩ := h2 hpd
    have hbb : b' = b := by
      have h4 : (b' : ℂ) = (b : ℂ) := by rw [← hb', hb]
      exact_mod_cast h4
    rw [h3, same_val hd hz hz0 ha, hbb]
  have hroots : ∀ y : ℂ, y ^ (n / p) = 1 → ∃ (d : ℕ) (θ : ℂ), 0 < d ∧ p * d ∣ n ∧
      IsPrimitiveRoot θ (p * d) ∧ IsPrimitiveRoot y d := by
    intro y hy
    have hd1 : orderOf y ∣ n / p := orderOf_dvd_of_pow_eq_one hy
    have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
    have hd : 0 < orderOf y := Nat.pos_of_dvd_of_pos hd1 hpos
    have hne : p * orderOf y ≠ 0 := (Nat.mul_pos hp.pos hd).ne'
    exact ⟨orderOf y, _, hd, Nat.mul_dvd_of_dvd_div hpn hd1,
      Complex.isPrimitiveRoot_exp (p * orderOf y) hne, IsPrimitiveRoot.orderOf y⟩
  refine ⟨g, q, ?_, ?_, hG, ?_, hQ⟩
  · intro y hy
    obtain ⟨d, θ, hd, hdn, hθ, hyd⟩ := hroots y hy
    obtain ⟨b, hb⟩ := hf θ ((hθ.pow_eq_one_iff_dvd n).2 hdn)
    exact ⟨b, same_val hd (hθ.pow (Nat.mul_pos hp.pos hd) rfl) hyd
      (by rw [hG d θ hdn hθ, hb])⟩
  · intro y hy
    obtain ⟨d, θ, hd, hdn, hθ, hyd⟩ := hroots y hy
    have hθp : IsPrimitiveRoot (θ ^ p) d := hθ.pow (Nat.mul_pos hp.pos hd) rfl
    obtain ⟨b, hb, -, h1, h2⟩ := main d θ hdn hθ
    by_cases hpd : p ∣ d
    · exact ⟨0, same_val hd hθp hyd (by rw [(h1 hpd).2]; simp)⟩
    · obtain ⟨z0, hz0, -, h3⟩ := h2 hpd
      obtain ⟨a, ha⟩ := hf z0
        ((hz0.pow_eq_one_iff_dvd n).2 (dvd_trans (dvd_mul_left d p) hdn))
      have h4 : (p : ℂ) * aeval (θ ^ p) q = ((a - b : ℤ) : ℂ) := by
        rw [h3, ha]
        push_cast
        ring
      obtain ⟨c, hc⟩ := int_of_mul hp.ne_zero (isIntegral_aeval (hθp.isIntegral hd) q) h4
      exact ⟨c, same_val hd hθp hyd hc⟩
  · intro d θ hdn hpd hθ
    obtain ⟨b, hb, -, h1, -⟩ := main d θ hdn hθ
    exact (h1 hpd).2

lemma core {p : ℕ} (hp : p.Prime) : ∀ n : ℕ, 0 < n → ∀ (f : ℤ[X]) (e d : ℕ) (z z' : ℂ)
    (a b : ℤ), IV n f → p ^ e * d ∣ n → IsPrimitiveRoot z d → IsPrimitiveRoot z' (p * d) →
    aeval z f = (a : ℂ) → aeval z' f = (b : ℂ) → a ≡ b [ZMOD (p : ℤ) ^ e] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn f e d z z' a b hf hdvd hz hz' ha hb
    rcases e with _ | e
    · simp [Int.modEq_one]
    have hpd : p * d ∣ n := dvd_trans ⟨p ^ e, by ring⟩ hdvd
    have hpn : p ∣ n := dvd_trans (dvd_mul_right p d) hpd
    have hlt : n / p < n := Nat.div_lt_self hn hp.one_lt
    have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
    have hpdpos : 0 < p * d := Nat.pos_of_dvd_of_pos hpd hn
    obtain ⟨g, q, hg, hq, Hg, Hq0, Hq⟩ := gq hp hn hpn hf
    by_cases hd : p ∣ d
    · obtain ⟨d1, rfl⟩ := hd
      have hd1pos : 0 < p * d1 := Nat.pos_of_mul_pos_left hpdpos
      refine ih (n / p) hlt hpos g (e + 1) d1 (z ^ p) (z' ^ p) a b hg ?_
        (hz.pow hd1pos rfl) (hz'.pow hpdpos rfl) ?_ ?_
      · apply Nat.dvd_div_of_mul_dvd
        have e1 : p * (p ^ (e + 1) * d1) = p ^ (e + 1) * (p * d1) := by ring
        rw [e1]
        exact hdvd
      · rw [Hg d1 z (dvd_trans (dvd_mul_left _ p) hpd) hz, ha]
      · rw [Hg (p * d1) z' hpd hz', hb]
    · have hq1 := Hq d z' z a b hpd hd hz' hz ha hb
      have hz'p : IsPrimitiveRoot (z' ^ p) d := hz'.pow hpdpos rfl
      obtain ⟨c, hc⟩ := hq (z' ^ p) (by
        rw [← pow_mul, Nat.mul_div_cancel' hpn]
        exact (hz'.pow_eq_one_iff_dvd n).2 hpd)
      have hab : a - b = p * c := by
        rw [hc] at hq1
        exact_mod_cast hq1.symm
      rcases e with _ | e
      · rw [Int.modEq_iff_dvd]
        exact ⟨-c, by rw [zero_add, pow_one]; linear_combination -hab⟩
      · have h2 : p * (p * d) ∣ n := dvd_trans ⟨p ^ e, by ring⟩ hdvd
        have h2pos : 0 < p * (p * d) := Nat.pos_of_dvd_of_pos h2 hn
        have hθ2 := Complex.isPrimitiveRoot_exp (p * (p * d)) h2pos.ne'
        have hv := Hq0 (p * d) _ h2 (dvd_mul_right p d) hθ2
        have hc0 := ih (n / p) hlt hpos q (e + 1) d (z' ^ p) _ c 0 hq
          (by
            apply Nat.dvd_div_of_mul_dvd
            have e1 : p * (p ^ (e + 1) * d) = p ^ (e + 1 + 1) * d := by ring
            rw [e1]
            exact hdvd)
          hz'p (hθ2.pow h2pos rfl) hc (by rw [hv]; simp)
        rw [Int.modEq_iff_dvd] at hc0 ⊢
        obtain ⟨t, ht⟩ := hc0
        exact ⟨t, by rw [pow_succ]; linear_combination -hab + (p : ℤ) * ht⟩

lemma gcd_eq {p n e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (h : ¬ p ^ e ∣ n) :
    Nat.gcd n (p ^ e) = Nat.gcd n (p ^ (e - 1)) := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right n (p ^ e))
    rw [hk']
    apply pow_dvd_pow
    by_contra hcon
    have hke : k = e := by omega
    rw [hke] at hk'
    exact h (hk' ▸ Nat.gcd_dvd_left n (p ^ e))
  · exact Nat.gcd_dvd_gcd_of_dvd_right n (pow_dvd_pow p (Nat.sub_le e 1))

lemma prim_pow {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {k : ℕ} (hk : k ≠ 0) :
    IsPrimitiveRoot (ζ ^ k) (n / Nat.gcd n k) := by
  have h := IsPrimitiveRoot.orderOf (ζ ^ k)
  rwa [orderOf_pow' _ hk, ← hζ.eq_orderOf] at h

end OMA.P_mo_284994

open OMA.S_mo_284994 OMA.P_mo_284994 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_284994.main := by
  intro n hn f hf p e hp he
  have hζ : IsPrimitiveRoot (root n) n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hIV : IV n f := by
    intro z hz
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rcases Nat.eq_zero_or_pos i with rfl | h
    · obtain ⟨a, ha⟩ := hf n hn le_rfl
      exact ⟨a, by rw [pow_zero, ← hζ.pow_eq_one]; exact ha⟩
    · exact hf i h hi.le
  obtain ⟨a, ha⟩ := hIV (root n ^ (p ^ e))
    (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  obtain ⟨b, hb⟩ := hIV (root n ^ (p ^ (e - 1)))
    (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  refine ⟨a, b, ha, hb, ?_⟩
  by_cases hdiv : p ^ e ∣ n
  · obtain ⟨d, hd⟩ := hdiv
    have hd2 : n = p ^ (e - 1) * (p * d) := by
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      rw [hd, Nat.add_sub_cancel]
      ring
    exact core hp n hn f e d _ _ a b hIV (hd ▸ dvd_rfl) (hζ.pow hn hd) (hζ.pow hn hd2) ha hb
  · have h1 := prim_pow hζ (pow_ne_zero e hp.ne_zero)
    have h2 := prim_pow hζ (pow_ne_zero (e - 1) hp.ne_zero)
    rw [gcd_eq hp he hdiv] at h1
    have hpos : 0 < n / Nat.gcd n (p ^ (e - 1)) :=
      Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hn)
    have h3 := same_val hpos h1 h2 ha
    have h4 : (a : ℂ) = (b : ℂ) := by rw [← h3, hb]
    have h5 : a = b := by exact_mod_cast h4
    rw [h5]
