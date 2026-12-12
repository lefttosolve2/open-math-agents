import OMAStatements.S_mo_93859

namespace OMA

open OMA.S_mo_93859

private lemma jet2Add_zero {K : Type*} [CommRing K] (f : Jet2 K) :
    jet2Add f jet2Zero = f := by
  cases f; unfold jet2Add jet2Zero; simp

private lemma jet2Sub_zero {K : Type*} [CommRing K] (f : Jet2 K) :
    jet2Sub f jet2Zero = f := by
  cases f; unfold jet2Sub jet2Zero; simp

private lemma jet2Mul_zero {K : Type*} [CommRing K] (f : Jet2 K) :
    jet2Mul f jet2Zero = jet2Zero := by
  cases f; unfold jet2Mul jet2Zero; simp

private lemma zero_jet2Mul {K : Type*} [CommRing K] (f : Jet2 K) :
    jet2Mul jet2Zero f = jet2Zero := by
  cases f; unfold jet2Mul jet2Zero; simp

private lemma jet2Two_zero {K : Type*} [CommRing K] :
    jet2Two (jet2Zero : Jet2 K) = jet2Zero := by
  unfold jet2Two jet2Add jet2Zero; simp

private lemma sym3DetJet2_block {K : Type*} [CommRing K] (M : Sym3 (Jet2 K))
    (ha01 : M.a01 = jet2Zero) (ha02 : M.a02 = jet2Zero) :
    sym3DetJet2 M =
      jet2Sub (jet2Mul (jet2Mul M.a00 M.a11) M.a22)
        (jet2Mul M.a00 (jet2Mul M.a12 M.a12)) := by
  unfold sym3DetJet2
  rw [ha01, ha02, zero_jet2Mul, jet2Mul_zero, jet2Two_zero, jet2Add_zero,
    jet2Mul_zero, jet2Sub_zero, jet2Mul_zero, jet2Sub_zero]

private lemma sym3_smooth_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (M : Sym3 K) :
    sym3Det M ≠ 0 ↔
      ∀ x0 x1 x2 : K, gradQuad M x0 x1 x2 = (0, 0, 0) → x0 = 0 ∧ x1 = 0 ∧ x2 = 0 := by
  constructor
  · intro hdet x0 x1 x2 hgrad
    unfold gradQuad at hgrad
    have h0 : 2 * (M.a00 * x0 + M.a01 * x1 + M.a02 * x2) = 0 := congrArg Prod.fst hgrad
    have h1 : 2 * (M.a01 * x0 + M.a11 * x1 + M.a12 * x2) = 0 :=
      congrArg (fun p => p.2.1) hgrad
    have h2' : 2 * (M.a02 * x0 + M.a12 * x1 + M.a22 * x2) = 0 :=
      congrArg (fun p => p.2.2) hgrad
    have e0 : M.a00 * x0 + M.a01 * x1 + M.a02 * x2 = 0 := (mul_eq_zero.mp h0).resolve_left h2
    have e1 : M.a01 * x0 + M.a11 * x1 + M.a12 * x2 = 0 := (mul_eq_zero.mp h1).resolve_left h2
    have e2 : M.a02 * x0 + M.a12 * x1 + M.a22 * x2 = 0 := (mul_eq_zero.mp h2').resolve_left h2
    have hx0 : sym3Det M * x0 = 0 := by
      have hid :
          sym3Det M * x0 =
            (M.a11 * M.a22 - M.a12 ^ 2) * (M.a00 * x0 + M.a01 * x1 + M.a02 * x2) +
            (M.a02 * M.a12 - M.a01 * M.a22) * (M.a01 * x0 + M.a11 * x1 + M.a12 * x2) +
            (M.a01 * M.a12 - M.a02 * M.a11) * (M.a02 * x0 + M.a12 * x1 + M.a22 * x2) := by
        unfold sym3Det
        ring
      rw [hid, e0, e1, e2]
      ring
    have hx1 : sym3Det M * x1 = 0 := by
      have hid :
          sym3Det M * x1 =
            (M.a02 * M.a12 - M.a01 * M.a22) * (M.a00 * x0 + M.a01 * x1 + M.a02 * x2) +
            (M.a00 * M.a22 - M.a02 ^ 2) * (M.a01 * x0 + M.a11 * x1 + M.a12 * x2) +
            (M.a01 * M.a02 - M.a00 * M.a12) * (M.a02 * x0 + M.a12 * x1 + M.a22 * x2) := by
        unfold sym3Det
        ring
      rw [hid, e0, e1, e2]
      ring
    have hx2 : sym3Det M * x2 = 0 := by
      have hid :
          sym3Det M * x2 =
            (M.a01 * M.a12 - M.a02 * M.a11) * (M.a00 * x0 + M.a01 * x1 + M.a02 * x2) +
            (M.a01 * M.a02 - M.a00 * M.a12) * (M.a01 * x0 + M.a11 * x1 + M.a12 * x2) +
            (M.a00 * M.a11 - M.a01 ^ 2) * (M.a02 * x0 + M.a12 * x1 + M.a22 * x2) := by
        unfold sym3Det
        ring
      rw [hid, e0, e1, e2]
      ring
    exact ⟨(mul_eq_zero.mp hx0).resolve_left hdet,
      (mul_eq_zero.mp hx1).resolve_left hdet,
      (mul_eq_zero.mp hx2).resolve_left hdet⟩
  · intro hker hdet
    set c00 := M.a11 * M.a22 - M.a12 ^ 2
    set c01 := M.a02 * M.a12 - M.a01 * M.a22
    set c02 := M.a01 * M.a12 - M.a02 * M.a11
    set c11 := M.a00 * M.a22 - M.a02 ^ 2
    set c12 := M.a01 * M.a02 - M.a00 * M.a12
    set c22 := M.a00 * M.a11 - M.a01 ^ 2
    have hcol0 : gradQuad M c00 c01 c02 = (0, 0, 0) := by
      unfold gradQuad
      have r0 : M.a00 * c00 + M.a01 * c01 + M.a02 * c02 = sym3Det M := by
        unfold sym3Det; ring
      have r1 : M.a01 * c00 + M.a11 * c01 + M.a12 * c02 = 0 := by ring
      have r2 : M.a02 * c00 + M.a12 * c01 + M.a22 * c02 = 0 := by ring
      rw [r0, r1, r2, hdet]
      simp
    have hcol1 : gradQuad M c01 c11 c12 = (0, 0, 0) := by
      unfold gradQuad
      have r0 : M.a00 * c01 + M.a01 * c11 + M.a02 * c12 = 0 := by ring
      have r1 : M.a01 * c01 + M.a11 * c11 + M.a12 * c12 = sym3Det M := by
        unfold sym3Det; ring
      have r2 : M.a02 * c01 + M.a12 * c11 + M.a22 * c12 = 0 := by ring
      rw [r0, r1, r2, hdet]
      simp
    have hcol2 : gradQuad M c02 c12 c22 = (0, 0, 0) := by
      unfold gradQuad
      have r0 : M.a00 * c02 + M.a01 * c12 + M.a02 * c22 = 0 := by ring
      have r1 : M.a01 * c02 + M.a11 * c12 + M.a12 * c22 = 0 := by ring
      have r2 : M.a02 * c02 + M.a12 * c12 + M.a22 * c22 = sym3Det M := by
        unfold sym3Det; ring
      rw [r0, r1, r2, hdet]
      simp
    have z1 := hker c01 c11 c12 hcol1
    have z2 := hker c02 c12 c22 hcol2
    have hm11 : c11 = 0 := z1.2.1
    have hm12 : c12 = 0 := z1.2.2
    have hm22 : c22 = 0 := z2.2.2
    by_cases ha0 : M.a00 = 0 ∧ M.a01 = 0 ∧ M.a02 = 0
    · have hker1 : gradQuad M 1 0 0 = (0, 0, 0) := by
        unfold gradQuad
        rw [ha0.1, ha0.2.1, ha0.2.2]
        simp
      exact one_ne_zero (hker 1 0 0 hker1).1
    · by_cases ha01 : M.a00 ≠ 0 ∨ M.a01 ≠ 0
      · have hker2 : gradQuad M (-M.a01) M.a00 0 = (0, 0, 0) := by
          unfold gradQuad
          have r0 : M.a00 * -M.a01 + M.a01 * M.a00 + M.a02 * 0 = 0 := by ring
          have r1 : M.a01 * -M.a01 + M.a11 * M.a00 + M.a12 * 0 = c22 := by ring
          have r2 : M.a02 * -M.a01 + M.a12 * M.a00 + M.a22 * 0 = -c12 := by ring
          rw [r0, r1, r2, hm22, hm12]
          simp
        have hz := hker (-M.a01) M.a00 0 hker2
        rcases ha01 with hne | hne
        · exact hne hz.2.1
        · exact hne (neg_eq_zero.mp hz.1)
      · push Not at ha01
        have ha02 : M.a02 ≠ 0 := by
          intro h02
          exact ha0 ⟨ha01.1, ha01.2, h02⟩
        have hker3 : gradQuad M (-M.a02) 0 M.a00 = (0, 0, 0) := by
          unfold gradQuad
          have r0 : M.a00 * -M.a02 + M.a01 * 0 + M.a02 * M.a00 = 0 := by ring
          have r1 : M.a01 * -M.a02 + M.a11 * 0 + M.a12 * M.a00 = -c12 := by ring
          have r2 : M.a02 * -M.a02 + M.a12 * 0 + M.a22 * M.a00 = c11 := by ring
          rw [r0, r1, r2, hm12, hm11]
          simp
        have hz := hker (-M.a02) 0 M.a00 hker3
        exact ha02 (neg_eq_zero.mp hz.1)

private lemma rank2_smooth_iff {K : Type*} [Field K] (a0 a1 a2 : Jet2 K)
    (ha0 : a0.c0 ≠ 0) (ha1 : a1.c0 ≠ 0) (ha2 : a2.c0 = 0) :
    jet2IsSmooth a2 ↔ jet2IsSmooth (sym3DetJet2 (sym3DiagJet2 a0 a1 a2)) := by
  have hdet : sym3DetJet2 (sym3DiagJet2 a0 a1 a2) = jet2Mul (jet2Mul a0 a1) a2 := by
    rw [sym3DetJet2_block _ rfl rfl]
    dsimp only [sym3DiagJet2]
    rw [jet2Mul_zero, jet2Mul_zero, jet2Sub_zero]
  rw [hdet]
  unfold jet2IsSmooth jet2Mul
  dsimp only
  rw [ha2]
  have hc0 : a0.c0 * a1.c0 * 0 = 0 := by ring
  have hcu : a0.c0 * a1.c0 * a2.cu + (a0.c0 * a1.cu + a0.cu * a1.c0) * 0 =
      a0.c0 * a1.c0 * a2.cu := by ring
  have hcv : a0.c0 * a1.c0 * a2.cv + (a0.c0 * a1.cv + a0.cv * a1.c0) * 0 =
      a0.c0 * a1.c0 * a2.cv := by ring
  rw [hc0, hcu, hcv]
  have h01 : a0.c0 * a1.c0 ≠ 0 := mul_ne_zero ha0 ha1
  constructor
  · rintro ⟨_, hu | hv⟩
    · exact ⟨rfl, Or.inl (mul_ne_zero h01 hu)⟩
    · exact ⟨rfl, Or.inr (mul_ne_zero h01 hv)⟩
  · rintro ⟨_, hu | hv⟩
    · exact ⟨rfl, Or.inl (right_ne_zero_of_mul hu)⟩
    · exact ⟨rfl, Or.inr (right_ne_zero_of_mul hv)⟩

private lemma no_common_root_of_res_ne_zero {K : Type*} [Field K]
    (b1 m1 d1 b2 m2 d2 : K) (hres : binQuadRes b1 m1 d1 b2 m2 d2 ≠ 0) :
    ∀ x y : K, binQuadEval b1 m1 d1 x y = 0 → binQuadEval b2 m2 d2 x y = 0 →
      x = 0 ∧ y = 0 := by
  intro x y hq1 hq2
  unfold binQuadEval at hq1 hq2
  by_cases hx : x = 0
  · refine ⟨hx, ?_⟩
    by_contra hy
    have hd1 : d1 = 0 := by
      rw [hx] at hq1
      have hdy : d1 * y ^ 2 = 0 := by
        calc d1 * y ^ 2 = b1 * 0 ^ 2 + m1 * 0 * y + d1 * y ^ 2 := by ring
          _ = 0 := hq1
      exact (mul_eq_zero.mp hdy).resolve_right (pow_ne_zero 2 hy)
    have hd2 : d2 = 0 := by
      rw [hx] at hq2
      have hdy : d2 * y ^ 2 = 0 := by
        calc d2 * y ^ 2 = b2 * 0 ^ 2 + m2 * 0 * y + d2 * y ^ 2 := by ring
          _ = 0 := hq2
      exact (mul_eq_zero.mp hdy).resolve_right (pow_ne_zero 2 hy)
    apply hres
    unfold binQuadRes
    rw [hd1, hd2]
    ring
  · by_cases hy : y = 0
    · exfalso
      have hb1 : b1 = 0 := by
        rw [hy] at hq1
        have hbx : b1 * x ^ 2 = 0 := by
          calc b1 * x ^ 2 = b1 * x ^ 2 + m1 * x * 0 + d1 * 0 ^ 2 := by ring
            _ = 0 := hq1
        exact (mul_eq_zero.mp hbx).resolve_right (pow_ne_zero 2 hx)
      have hb2 : b2 = 0 := by
        rw [hy] at hq2
        have hbx : b2 * x ^ 2 = 0 := by
          calc b2 * x ^ 2 = b2 * x ^ 2 + m2 * x * 0 + d2 * 0 ^ 2 := by ring
            _ = 0 := hq2
        exact (mul_eq_zero.mp hbx).resolve_right (pow_ne_zero 2 hx)
      apply hres
      unfold binQuadRes
      rw [hb1, hb2]
      ring
    · exfalso
      have he1_mul : y * ((b2 * m1 - b1 * m2) * x + (b2 * d1 - b1 * d2) * y) = 0 := by
        calc y * ((b2 * m1 - b1 * m2) * x + (b2 * d1 - b1 * d2) * y)
            = b2 * (b1 * x ^ 2 + m1 * x * y + d1 * y ^ 2) -
                b1 * (b2 * x ^ 2 + m2 * x * y + d2 * y ^ 2) := by ring
          _ = b2 * 0 - b1 * 0 := by rw [hq1, hq2]
          _ = 0 := by ring
      have he1 : (b2 * m1 - b1 * m2) * x + (b2 * d1 - b1 * d2) * y = 0 :=
        (mul_eq_zero.mp he1_mul).resolve_left hy
      have he2_mul : x * ((b1 * d2 - b2 * d1) * x + (m1 * d2 - m2 * d1) * y) = 0 := by
        calc x * ((b1 * d2 - b2 * d1) * x + (m1 * d2 - m2 * d1) * y)
            = d2 * (b1 * x ^ 2 + m1 * x * y + d1 * y ^ 2) -
                d1 * (b2 * x ^ 2 + m2 * x * y + d2 * y ^ 2) := by ring
          _ = d2 * 0 - d1 * 0 := by rw [hq1, hq2]
          _ = 0 := by ring
      have he2 : (b1 * d2 - b2 * d1) * x + (m1 * d2 - m2 * d1) * y = 0 :=
        (mul_eq_zero.mp he2_mul).resolve_left hx
      have hrx : binQuadRes b1 m1 d1 b2 m2 d2 * x = 0 := by
        calc binQuadRes b1 m1 d1 b2 m2 d2 * x
            = (m1 * d2 - m2 * d1) *
                ((b2 * m1 - b1 * m2) * x + (b2 * d1 - b1 * d2) * y) -
              (b2 * d1 - b1 * d2) *
                ((b1 * d2 - b2 * d1) * x + (m1 * d2 - m2 * d1) * y) := by
              unfold binQuadRes; ring
          _ = (m1 * d2 - m2 * d1) * 0 - (b2 * d1 - b1 * d2) * 0 := by rw [he1, he2]
          _ = 0 := by ring
      exact hres ((mul_eq_zero.mp hrx).resolve_right hx)

private lemma res_ne_zero_of_no_common_root {K : Type*} [Field K]
    (hsplit : ∀ a b c : K, ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ binQuadEval a b c x y = 0)
    (b1 m1 d1 b2 m2 d2 : K)
    (hno : ∀ x y : K, binQuadEval b1 m1 d1 x y = 0 → binQuadEval b2 m2 d2 x y = 0 →
      x = 0 ∧ y = 0) :
    binQuadRes b1 m1 d1 b2 m2 d2 ≠ 0 := by
  intro hres
  by_cases hb : b1 = 0 ∧ b2 = 0
  · have h10 := hno 1 0 (by unfold binQuadEval; rw [hb.1]; ring)
      (by unfold binQuadEval; rw [hb.2]; ring)
    exact one_ne_zero h10.1
  · by_cases hlin : b1 * d2 - b2 * d1 ≠ 0 ∨ b2 * m1 - b1 * m2 ≠ 0
    · set x0 := b1 * d2 - b2 * d1
      set y0 := b2 * m1 - b1 * m2
      have hq1 : binQuadEval b1 m1 d1 x0 y0 = 0 := by
        have hid : binQuadEval b1 m1 d1 x0 y0 = b1 * binQuadRes b1 m1 d1 b2 m2 d2 := by
          unfold binQuadEval binQuadRes
          ring
        rw [hid, hres, mul_zero]
      have hq2 : binQuadEval b2 m2 d2 x0 y0 = 0 := by
        have hid : binQuadEval b2 m2 d2 x0 y0 = b2 * binQuadRes b1 m1 d1 b2 m2 d2 := by
          unfold binQuadEval binQuadRes
          ring
        rw [hid, hres, mul_zero]
      have hz := hno x0 y0 hq1 hq2
      rcases hlin with hx0 | hy0
      · exact hx0 hz.1
      · exact hy0 hz.2
    · push Not at hlin
      by_cases hb1 : b1 ≠ 0
      · rcases hsplit b1 m1 d1 with ⟨x, y, hxy, hq1⟩
        have hq2 : binQuadEval b2 m2 d2 x y = 0 := by
          have hmul : b1 * binQuadEval b2 m2 d2 x y = 0 := by
            unfold binQuadEval at hq1 ⊢
            calc b1 * (b2 * x ^ 2 + m2 * x * y + d2 * y ^ 2)
                = b2 * (b1 * x ^ 2 + m1 * x * y + d1 * y ^ 2) -
                    x * y * (b2 * m1 - b1 * m2) + y ^ 2 * (b1 * d2 - b2 * d1) := by ring
              _ = b2 * 0 - x * y * 0 + y ^ 2 * 0 := by rw [hq1, hlin.2, hlin.1]
              _ = 0 := by ring
          exact (mul_eq_zero.mp hmul).resolve_left hb1
        have hz := hno x y hq1 hq2
        rcases hxy with hx | hy
        · exact hx hz.1
        · exact hy hz.2
      · push Not at hb1
        have hb2 : b2 ≠ 0 := by
          intro h2'
          exact hb ⟨hb1, h2'⟩
        rcases hsplit b2 m2 d2 with ⟨x, y, hxy, hq2⟩
        have hq1 : binQuadEval b1 m1 d1 x y = 0 := by
          have hmul : b2 * binQuadEval b1 m1 d1 x y = 0 := by
            unfold binQuadEval at hq2 ⊢
            calc b2 * (b1 * x ^ 2 + m1 * x * y + d1 * y ^ 2)
                = b1 * (b2 * x ^ 2 + m2 * x * y + d2 * y ^ 2) +
                    x * y * (b2 * m1 - b1 * m2) - y ^ 2 * (b1 * d2 - b2 * d1) := by ring
              _ = b1 * 0 + x * y * 0 - y ^ 2 * 0 := by rw [hq2, hlin.2, hlin.1]
              _ = 0 := by ring
          exact (mul_eq_zero.mp hmul).resolve_left hb2
        have hz := hno x y hq1 hq2
        rcases hxy with hx | hy
        · exact hx hz.1
        · exact hy hz.2

private lemma rank1_beauville {K : Type*} [Field K] (M : Sym3 (Jet2 K))
    (ha00 : M.a00.c0 ≠ 0) (ha01 : M.a01 = jet2Zero) (ha02 : M.a02 = jet2Zero)
    (ha11 : M.a11.c0 = 0) (ha12 : M.a12.c0 = 0) (ha22 : M.a22.c0 = 0) :
    let Δ := sym3DetJet2 M
    Δ.c0 = 0 ∧ Δ.cu = 0 ∧ Δ.cv = 0 ∧
    Δ.cuv ^ 2 - 4 * Δ.cuu * Δ.cvv =
      M.a00.c0 ^ 2 *
        binQuadRes M.a11.cu (2 * M.a12.cu) M.a22.cu M.a11.cv (2 * M.a12.cv) M.a22.cv ∧
    (jet2IsODP Δ →
      ∀ x1 x2 : K,
        binQuadEval M.a11.cu (2 * M.a12.cu) M.a22.cu x1 x2 = 0 →
        binQuadEval M.a11.cv (2 * M.a12.cv) M.a22.cv x1 x2 = 0 →
        x1 = 0 ∧ x2 = 0) ∧
    ((∀ a b c : K, ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ binQuadEval a b c x y = 0) →
      (jet2IsODP Δ ↔
        ∀ x1 x2 : K,
          binQuadEval M.a11.cu (2 * M.a12.cu) M.a22.cu x1 x2 = 0 →
          binQuadEval M.a11.cv (2 * M.a12.cv) M.a22.cv x1 x2 = 0 →
          x1 = 0 ∧ x2 = 0)) := by
  dsimp only
  set Δ := sym3DetJet2 M
  have hblk : Δ = jet2Sub (jet2Mul (jet2Mul M.a00 M.a11) M.a22)
      (jet2Mul M.a00 (jet2Mul M.a12 M.a12)) := sym3DetJet2_block M ha01 ha02
  have hc0 : Δ.c0 = 0 := by
    rw [hblk]; unfold jet2Sub jet2Mul; dsimp only; rw [ha11, ha12, ha22]; ring
  have hcu : Δ.cu = 0 := by
    rw [hblk]; unfold jet2Sub jet2Mul; dsimp only; rw [ha11, ha12, ha22]; ring
  have hcv : Δ.cv = 0 := by
    rw [hblk]; unfold jet2Sub jet2Mul; dsimp only; rw [ha11, ha12, ha22]; ring
  have hdisc :
      Δ.cuv ^ 2 - 4 * Δ.cuu * Δ.cvv =
        M.a00.c0 ^ 2 *
          binQuadRes M.a11.cu (2 * M.a12.cu) M.a22.cu M.a11.cv (2 * M.a12.cv) M.a22.cv := by
    rw [hblk]; unfold jet2Sub jet2Mul binQuadRes; dsimp only; rw [ha11, ha12, ha22]; ring
  have hfwd :
      jet2IsODP Δ →
        ∀ x1 x2 : K,
          binQuadEval M.a11.cu (2 * M.a12.cu) M.a22.cu x1 x2 = 0 →
          binQuadEval M.a11.cv (2 * M.a12.cv) M.a22.cv x1 x2 = 0 →
          x1 = 0 ∧ x2 = 0 := by
    intro hodp
    have hne : Δ.cuv ^ 2 - 4 * Δ.cuu * Δ.cvv ≠ 0 := hodp.2.2.2
    rw [hdisc] at hne
    have hres :
        binQuadRes M.a11.cu (2 * M.a12.cu) M.a22.cu M.a11.cv (2 * M.a12.cv) M.a22.cv ≠ 0 :=
      right_ne_zero_of_mul hne
    exact no_common_root_of_res_ne_zero _ _ _ _ _ _ hres
  refine ⟨hc0, hcu, hcv, hdisc, hfwd, ?_⟩
  intro hsplit
  refine ⟨hfwd, ?_⟩
  intro hno
  refine ⟨hc0, hcu, hcv, ?_⟩
  rw [hdisc]
  exact mul_ne_zero (pow_ne_zero 2 ha00)
    (res_ne_zero_of_no_common_root hsplit _ _ _ _ _ _ hno)

end OMA

open OMA OMA.S_mo_93859 in
theorem OMA.solution : type_of% @OMA.S_mo_93859.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ h2 M
    exact sym3_smooth_iff h2 M
  · intro K _ _ a0 a1 a2 ha0 ha1 ha2
    exact rank2_smooth_iff a0 a1 a2 ha0 ha1 ha2
  · intro K _ _ M ha00 ha01 ha02 ha11 ha12 ha22
    exact rank1_beauville M ha00 ha01 ha02 ha11 ha12 ha22
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro R _ t s x0 x1 x2 hts
      unfold arithConicEq
      have hts' : s * (t * x1) ^ 2 = t * x1 ^ 2 := by
        calc
          s * (t * x1) ^ 2 = (t * s) * (t * x1 ^ 2) := by ring
          _ = 1 * (t * x1 ^ 2) := by rw [hts]
          _ = t * x1 ^ 2 := one_mul _
      rw [hts']
    · intro t ht
      unfold sym3Det arithConicMat
      have hdet : (1 : ℚ) * t * 1 + 2 * 0 * 0 * 0 - 1 * 0 ^ 2 - t * 0 ^ 2 - 1 * 0 ^ 2 = t := by
        ring
      rw [hdet]
      exact ht
    · intro K _ h2 x y t heq
      unfold arithConicEq at heq
      by_cases hy : y = 0
      · left
        have hx2 : x ^ 2 + 1 = 0 := by
          rw [hy] at heq
          calc x ^ 2 + 1 = x ^ 2 + t * 0 ^ 2 + 1 ^ 2 := by ring
            _ = 0 := heq
        have hx : x ≠ 0 := by
          intro hx0
          rw [hx0] at hx2
          have h10 : (1 : K) = 0 := by
            calc (1 : K) = 0 ^ 2 + 1 := by ring
              _ = 0 := hx2
          exact one_ne_zero h10
        exact mul_ne_zero h2 hx
      · right
        right
        exact pow_ne_zero 2 hy
    · intro K _ h2 x y t heq
      unfold arithConicEq at heq
      by_cases hy : y = 0
      · right
        refine ⟨hy, ?_⟩
        rw [hy] at heq
        have hsq : (x - 1) ^ 2 = 0 := by
          calc (x - 1) ^ 2 = (x ^ 2 + t * 0 ^ 2 + 1 ^ 2) - x * (2 : K) := by ring
            _ = 0 - x * 0 := by rw [heq, h2]
            _ = 0 := by ring
        rw [sq] at hsq
        exact sub_eq_zero.mp (mul_self_eq_zero.mp hsq)
      · left
        exact pow_ne_zero 2 hy
    · intro u y t
      unfold arithConicEq
      ring
  · intro K _ h2 t r hr
    refine ⟨?_, ?_⟩
    · intro x0 x1 x2
      unfold arithConicEq
      calc x0 ^ 2 + t * x1 ^ 2 + x2 ^ 2
          = (x0 + r * x1 + x2) ^ 2 - x1 ^ 2 * (r ^ 2 - t) -
              (x0 * r * x1 + x0 * x2 + r * x1 * x2) * (2 : K) := by ring
        _ = (x0 + r * x1 + x2) ^ 2 - x1 ^ 2 * (t - t) -
              (x0 * r * x1 + x0 * x2 + r * x1 * x2) * 0 := by rw [hr, h2]
        _ = (x0 + r * x1 + x2) ^ 2 := by ring
    · unfold sym3Det arithConicMat
      calc 4 * (1 * t * 1 + 2 * 0 * 0 * 0 - 1 * 0 ^ 2 - t * 0 ^ 2 - 1 * 0 ^ 2)
          = 2 * t * (2 : K) := by ring
        _ = 2 * t * 0 := by rw [h2]
        _ = 0 := by ring
