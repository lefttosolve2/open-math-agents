import OMAStatements.S_mo_93859
import Mathlib

/-!
All five parts are elementary algebra. Part 1 is Cramer's rule in one direction and, in the
other, explicit kernel vectors built from the cofactors (and from the rows when all cofactors
vanish). Parts 2 and 3 are computations with 2-jets; the resultant statements are proved by
elimination between the two binary quadratic forms, the converse using the points
(Q, -P) and (S, -Q) built from the 2x2 minors of the coefficient matrix. Parts 4 and 5 are
ring identities.
-/

open OMA.S_mo_93859 in
theorem OMA.solution : type_of% @OMA.S_mo_93859.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ h2 M
    obtain ⟨a, b, c, d, e, f⟩ := M
    simp only [sym3Det, gradQuad, Prod.mk.injEq]
    constructor
    · rintro hdet x0 x1 x2 ⟨h0, h1, h3⟩
      have e0 : a * x0 + b * x1 + c * x2 = 0 := (mul_eq_zero.mp h0).resolve_left h2
      have e1 : b * x0 + d * x1 + e * x2 = 0 := (mul_eq_zero.mp h1).resolve_left h2
      have e2 : c * x0 + e * x1 + f * x2 = 0 := (mul_eq_zero.mp h3).resolve_left h2
      have k0 : (a * d * f + 2 * b * e * c - a * e ^ 2 - d * c ^ 2 - f * b ^ 2) * x0 = 0 := by
        linear_combination (d * f - e ^ 2) * e0 + (c * e - b * f) * e1 + (b * e - c * d) * e2
      have k1 : (a * d * f + 2 * b * e * c - a * e ^ 2 - d * c ^ 2 - f * b ^ 2) * x1 = 0 := by
        linear_combination (c * e - b * f) * e0 + (a * f - c ^ 2) * e1 + (b * c - a * e) * e2
      have k2 : (a * d * f + 2 * b * e * c - a * e ^ 2 - d * c ^ 2 - f * b ^ 2) * x2 = 0 := by
        linear_combination (b * e - c * d) * e0 + (b * c - a * e) * e1 + (a * d - b ^ 2) * e2
      exact ⟨(mul_eq_zero.mp k0).resolve_left hdet, (mul_eq_zero.mp k1).resolve_left hdet,
        (mul_eq_zero.mp k2).resolve_left hdet⟩
    · intro H hdet
      have c0 := H (d * f - e ^ 2) (c * e - b * f) (b * e - c * d)
        ⟨by linear_combination 2 * hdet, by ring, by ring⟩
      have c1 := H (c * e - b * f) (a * f - c ^ 2) (b * c - a * e)
        ⟨by ring, by linear_combination 2 * hdet, by ring⟩
      have p4 : a * f - c ^ 2 = 0 := c1.2.1
      have p5 : b * c - a * e = 0 := c1.2.2
      have c2 := H (b * e - c * d) (b * c - a * e) (a * d - b ^ 2)
        ⟨by ring, by ring, by linear_combination 2 * hdet⟩
      have p6 : a * d - b ^ 2 = 0 := c2.2.2
      have v1 := H b (-a) 0
        ⟨by ring, by linear_combination (-2 : K) * p6, by linear_combination (2 : K) * p5⟩
      have hb : b = 0 := v1.1
      have ha : a = 0 := neg_eq_zero.mp v1.2.1
      have v2 := H c 0 (-a)
        ⟨by ring, by linear_combination (2 : K) * p5, by linear_combination (-2 : K) * p4⟩
      have hc : c = 0 := v2.1
      have v6 := H 1 0 0
        ⟨by linear_combination (2 : K) * ha, by linear_combination (2 : K) * hb,
          by linear_combination (2 : K) * hc⟩
      exact one_ne_zero v6.1
  · intro K _ h2 a0 a1 a2 h0 h1 h20
    obtain ⟨p0, pu, pv, puu, puv, pvv⟩ := a0
    obtain ⟨q0, qu, qv, quu, quv, qvv⟩ := a1
    obtain ⟨r0, ru, rv, ruu, ruv, rvv⟩ := a2
    have hp : p0 ≠ 0 := h0
    have hq : q0 ≠ 0 := h1
    have hr : r0 = 0 := h20
    subst hr
    simp only [jet2IsSmooth, sym3DetJet2, sym3DiagJet2, jet2Sub, jet2Add, jet2Mul, jet2Two,
      jet2Zero]
    have hpq : p0 * q0 ≠ 0 := mul_ne_zero hp hq
    constructor
    · rintro ⟨-, h⟩
      refine ⟨by ring, ?_⟩
      rcases h with h | h
      · left
        intro hc
        have h3 : p0 * q0 * ru = 0 := by linear_combination hc
        exact h ((mul_eq_zero.mp h3).resolve_left hpq)
      · right
        intro hc
        have h3 : p0 * q0 * rv = 0 := by linear_combination hc
        exact h ((mul_eq_zero.mp h3).resolve_left hpq)
    · rintro ⟨-, h⟩
      refine ⟨trivial, ?_⟩
      rcases h with h | h
      · left
        intro hc
        apply h
        linear_combination (p0 * q0) * hc
      · right
        intro hc
        apply h
        linear_combination (p0 * q0) * hc
  · intro K _ h2 M h00 h01 h02 h11 h12 h22
    have resLemma : ∀ b1 m1 d1 b2 m2 d2 x y : K,
        b1 * x ^ 2 + m1 * x * y + d1 * y ^ 2 = 0 →
        b2 * x ^ 2 + m2 * x * y + d2 * y ^ 2 = 0 →
        (b1 * d2 - b2 * d1) ^ 2 - (b1 * m2 - b2 * m1) * (m1 * d2 - m2 * d1) ≠ 0 →
        x = 0 ∧ y = 0 := by
      intro b1 m1 d1 b2 m2 d2 x y g1 g2 hR
      by_contra hne
      apply hR
      have e1 : y * ((b1 * m2 - b2 * m1) * x + (b1 * d2 - b2 * d1) * y) = 0 := by
        linear_combination b1 * g2 - b2 * g1
      have e2 : x * ((b1 * d2 - b2 * d1) * x + (m1 * d2 - m2 * d1) * y) = 0 := by
        linear_combination d2 * g1 - d1 * g2
      by_cases hx : x = 0
      · have hy : y ≠ 0 := fun hy => hne ⟨hx, hy⟩
        have t1 : d1 * y ^ 2 = 0 := by linear_combination g1 - (b1 * x + m1 * y) * hx
        have t2 : d2 * y ^ 2 = 0 := by linear_combination g2 - (b2 * x + m2 * y) * hx
        have hd1 : d1 = 0 := (mul_eq_zero.mp t1).resolve_right (pow_ne_zero 2 hy)
        have hd2 : d2 = 0 := (mul_eq_zero.mp t2).resolve_right (pow_ne_zero 2 hy)
        rw [hd1, hd2]
        ring
      · by_cases hy : y = 0
        · have t1 : b1 * x ^ 2 = 0 := by linear_combination g1 - (m1 * x + d1 * y) * hy
          have t2 : b2 * x ^ 2 = 0 := by linear_combination g2 - (m2 * x + d2 * y) * hy
          have hb1 : b1 = 0 := (mul_eq_zero.mp t1).resolve_right (pow_ne_zero 2 hx)
          have hb2 : b2 = 0 := (mul_eq_zero.mp t2).resolve_right (pow_ne_zero 2 hx)
          rw [hb1, hb2]
          ring
        · have f1 : (b1 * m2 - b2 * m1) * x + (b1 * d2 - b2 * d1) * y = 0 :=
            (mul_eq_zero.mp e1).resolve_left hy
          have f2 : (b1 * d2 - b2 * d1) * x + (m1 * d2 - m2 * d1) * y = 0 :=
            (mul_eq_zero.mp e2).resolve_left hx
          have f3 : ((b1 * d2 - b2 * d1) ^ 2 - (b1 * m2 - b2 * m1) * (m1 * d2 - m2 * d1)) *
              (x * y) = 0 := by
            linear_combination (-((m1 * d2 - m2 * d1) * y)) * f1 + ((b1 * d2 - b2 * d1) * y) * f2
          exact (mul_eq_zero.mp f3).resolve_right (mul_ne_zero hx hy)
    have resConv : (∀ a b c : K, ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧
          a * x ^ 2 + b * x * y + c * y ^ 2 = 0) →
        ∀ b1 m1 d1 b2 m2 d2 : K,
        (b1 * d2 - b2 * d1) ^ 2 - (b1 * m2 - b2 * m1) * (m1 * d2 - m2 * d1) = 0 →
        ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ b1 * x ^ 2 + m1 * x * y + d1 * y ^ 2 = 0 ∧
          b2 * x ^ 2 + m2 * x * y + d2 * y ^ 2 = 0 := by
      intro hclosed b1 m1 d1 b2 m2 d2 hR
      have pt : ∀ x y : K,
          (b1 * m2 - b2 * m1) * x + (b1 * d2 - b2 * d1) * y = 0 →
          (b1 * d2 - b2 * d1) * x + (m1 * d2 - m2 * d1) * y = 0 →
          (b1 * m2 - b2 * m1) * x ^ 2 - (m1 * d2 - m2 * d1) * y ^ 2 = 0 →
          (b1 * m2 - b2 * m1 ≠ 0 ∨ b1 * d2 - b2 * d1 ≠ 0 ∨ m1 * d2 - m2 * d1 ≠ 0) →
          b1 * x ^ 2 + m1 * x * y + d1 * y ^ 2 = 0 ∧
            b2 * x ^ 2 + m2 * x * y + d2 * y ^ 2 = 0 := by
        intro x y f1 f2 f3 hne
        have E1 : b2 * (b1 * x ^ 2 + m1 * x * y + d1 * y ^ 2) -
            b1 * (b2 * x ^ 2 + m2 * x * y + d2 * y ^ 2) = 0 := by
          linear_combination (-y) * f1
        have E2 : d2 * (b1 * x ^ 2 + m1 * x * y + d1 * y ^ 2) -
            d1 * (b2 * x ^ 2 + m2 * x * y + d2 * y ^ 2) = 0 := by
          linear_combination x * f2
        have E3 : m2 * (b1 * x ^ 2 + m1 * x * y + d1 * y ^ 2) -
            m1 * (b2 * x ^ 2 + m2 * x * y + d2 * y ^ 2) = 0 := by
          linear_combination f3
        have A1 : (b1 * d2 - b2 * d1) * (b1 * x ^ 2 + m1 * x * y + d1 * y ^ 2) = 0 := by
          linear_combination b1 * E2 - d1 * E1
        have A2 : (b1 * m2 - b2 * m1) * (b1 * x ^ 2 + m1 * x * y + d1 * y ^ 2) = 0 := by
          linear_combination b1 * E3 - m1 * E1
        have A3 : (m1 * d2 - m2 * d1) * (b1 * x ^ 2 + m1 * x * y + d1 * y ^ 2) = 0 := by
          linear_combination m1 * E2 - d1 * E3
        have B1 : (b1 * d2 - b2 * d1) * (b2 * x ^ 2 + m2 * x * y + d2 * y ^ 2) = 0 := by
          linear_combination b2 * E2 - d2 * E1
        have B2 : (b1 * m2 - b2 * m1) * (b2 * x ^ 2 + m2 * x * y + d2 * y ^ 2) = 0 := by
          linear_combination b2 * E3 - m2 * E1
        have B3 : (m1 * d2 - m2 * d1) * (b2 * x ^ 2 + m2 * x * y + d2 * y ^ 2) = 0 := by
          linear_combination m2 * E2 - d2 * E3
        rcases hne with h | h | h
        · exact ⟨(mul_eq_zero.mp A2).resolve_left h, (mul_eq_zero.mp B2).resolve_left h⟩
        · exact ⟨(mul_eq_zero.mp A1).resolve_left h, (mul_eq_zero.mp B1).resolve_left h⟩
        · exact ⟨(mul_eq_zero.mp A3).resolve_left h, (mul_eq_zero.mp B3).resolve_left h⟩
      by_cases hPQ : b1 * m2 - b2 * m1 ≠ 0 ∨ b1 * d2 - b2 * d1 ≠ 0
      · refine ⟨b1 * d2 - b2 * d1, -(b1 * m2 - b2 * m1), ?_,
          pt (b1 * d2 - b2 * d1) (-(b1 * m2 - b2 * m1)) (by ring) (by linear_combination hR)
            (by linear_combination (b1 * m2 - b2 * m1) * hR) ?_⟩
        · rcases hPQ with h | h
          · exact Or.inr (neg_ne_zero.mpr h)
          · exact Or.inl h
        · rcases hPQ with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      · have hP : b1 * m2 - b2 * m1 = 0 := by
          by_contra h
          exact hPQ (Or.inl h)
        have hQ : b1 * d2 - b2 * d1 = 0 := by
          by_contra h
          exact hPQ (Or.inr h)
        by_cases hS : m1 * d2 - m2 * d1 = 0
        · by_cases hz : b1 = 0 ∧ m1 = 0 ∧ d1 = 0
          · obtain ⟨x, y, hxy, hq⟩ := hclosed b2 m2 d2
            refine ⟨x, y, hxy, ?_, hq⟩
            rw [hz.1, hz.2.1, hz.2.2]
            ring
          · obtain ⟨x, y, hxy, hq⟩ := hclosed b1 m1 d1
            refine ⟨x, y, hxy, hq, ?_⟩
            have i1 : b1 * (b2 * x ^ 2 + m2 * x * y + d2 * y ^ 2) = 0 := by
              linear_combination b2 * hq + (x * y) * hP + y ^ 2 * hQ
            have i2 : m1 * (b2 * x ^ 2 + m2 * x * y + d2 * y ^ 2) = 0 := by
              linear_combination m2 * hq - x ^ 2 * hP + y ^ 2 * hS
            have i3 : d1 * (b2 * x ^ 2 + m2 * x * y + d2 * y ^ 2) = 0 := by
              linear_combination d2 * hq - x ^ 2 * hQ - (x * y) * hS
            by_contra hq2
            exact hz ⟨(mul_eq_zero.mp i1).resolve_right hq2, (mul_eq_zero.mp i2).resolve_right hq2,
              (mul_eq_zero.mp i3).resolve_right hq2⟩
        · exact ⟨m1 * d2 - m2 * d1, -(b1 * d2 - b2 * d1), Or.inl hS,
            pt (m1 * d2 - m2 * d1) (-(b1 * d2 - b2 * d1)) (by linear_combination (-1 : K) * hR)
              (by ring) (by linear_combination (-(m1 * d2 - m2 * d1)) * hR)
              (Or.inr (Or.inr hS))⟩
    obtain ⟨A00, A01, A02, A11, A12, A22⟩ := M
    have h01' : A01 = jet2Zero := h01
    have h02' : A02 = jet2Zero := h02
    subst h01'
    subst h02'
    obtain ⟨z0, zu, zv, zuu, zuv, zvv⟩ := A00
    obtain ⟨n0, Au, Av, Auu, Auv, Avv⟩ := A11
    obtain ⟨c0, Cu, Cv, Cuu, Cuv, Cvv⟩ := A12
    obtain ⟨k0, Bu, Bv, Buu, Buv, Bvv⟩ := A22
    have hz0 : z0 ≠ 0 := h00
    have h11' : n0 = 0 := h11
    have h12' : c0 = 0 := h12
    have h22' : k0 = 0 := h22
    subst h11'
    subst h12'
    subst h22'
    simp only [sym3DetJet2, jet2Sub, jet2Add, jet2Mul, jet2Two, jet2Zero, jet2IsODP,
      binQuadRes, binQuadEval]
    refine ⟨by ring, by ring, by ring, by ring, ?_, ?_⟩
    · intro hODP x1 x2 hq1 hq2
      exact resLemma Au (2 * Cu) Bu Av (2 * Cv) Bv x1 x2 hq1 hq2
        (fun hc => hODP.2.2.2 (by linear_combination z0 ^ 2 * hc))
    · intro hclosed
      constructor
      · intro hODP x1 x2 hq1 hq2
        exact resLemma Au (2 * Cu) Bu Av (2 * Cv) Bv x1 x2 hq1 hq2
          (fun hc => hODP.2.2.2 (by linear_combination z0 ^ 2 * hc))
      · intro H
        refine ⟨by ring, by ring, by ring, fun hdisc => ?_⟩
        have h3 : z0 ^ 2 * ((Au * Bv - Av * Bu) ^ 2 -
            (Au * (2 * Cv) - Av * (2 * Cu)) * (2 * Cu * Bv - 2 * Cv * Bu)) = 0 := by
          linear_combination hdisc
        have hR : (Au * Bv - Av * Bu) ^ 2 -
            (Au * (2 * Cv) - Av * (2 * Cu)) * (2 * Cu * Bv - 2 * Cv * Bu) = 0 :=
          (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hz0)
        obtain ⟨x, y, hxy, hq1, hq2⟩ := resConv hclosed Au (2 * Cu) Bu Av (2 * Cv) Bv hR
        have hxy0 := H x y hq1 hq2
        rcases hxy with h | h
        · exact h hxy0.1
        · exact h hxy0.2
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro R _ t s x0 x1 x2 hts
      simp only [arithConicEq]
      linear_combination (-(t * x1 ^ 2)) * hts
    · intro t ht
      simp only [sym3Det, arithConicMat]
      intro hc
      apply ht
      linear_combination hc
    · intro K _ h2 x y t h
      simp only [arithConicEq] at h
      by_cases hy : y ^ 2 = 0
      · by_cases hx : 2 * x = 0
        · have hx' : x = 0 := (mul_eq_zero.mp hx).resolve_left h2
          have h1 : (1 : K) = 0 := by linear_combination h - t * hy - x * hx'
          exact absurd h1 one_ne_zero
        · exact Or.inl hx
      · exact Or.inr (Or.inr hy)
    · intro K _ h2 x y t h
      simp only [arithConicEq] at h
      by_cases hy : y = 0
      · right
        refine ⟨hy, ?_⟩
        have h1 : (x - 1) ^ 2 = 0 := by linear_combination h - (t * y) * hy - x * h2
        exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)
      · exact Or.inl (pow_ne_zero 2 hy)
    · intro u y t
      simp only [arithConicEq]
      ring
  · intro K _ h2 t r hr
    refine ⟨fun x0 x1 x2 => ?_, ?_⟩
    · simp only [arithConicEq]
      linear_combination (-(x1 ^ 2)) * hr - (x0 * r * x1 + x0 * x2 + r * x1 * x2) * h2
    · simp only [sym3Det, arithConicMat]
      linear_combination (2 * t) * h2
