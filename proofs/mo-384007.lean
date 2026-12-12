import OMAStatements.S_mo_384007

namespace OMA

open OMA.S_mo_384007

private lemma quadricHurwitz_gl2 {R : Type*} [CommRing R] (α β γ δ b00 b01 b11 : R) :
    let g := gl2ActSym2 α β γ δ b00 b01 b11
    quadricHurwitz g.1 g.2.1 g.2.2 =
      (α * δ - β * γ) ^ 2 * quadricHurwitz b00 b01 b11 := by
  dsimp only
  unfold quadricHurwitz binQuadDisc quadricRestrict gl2ActSym2
  dsimp only
  ring

private lemma quadricHurwitz_eq_zero_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (b00 b01 b11 : K) :
    quadricHurwitz b00 b01 b11 = 0 ↔
      ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧
        2 * (b00 * u + b01 * v) = 0 ∧ 2 * (b01 * u + b11 * v) = 0 := by
  unfold quadricHurwitz binQuadDisc quadricRestrict
  dsimp only
  have h4 : (4 : K) ≠ 0 := by
    have h4eq : (4 : K) = 2 * 2 := by ring
    rw [h4eq]
    exact mul_ne_zero h2 h2
  have hdet_iff : (2 * b01) ^ 2 - 4 * b00 * b11 = 0 ↔ b01 ^ 2 - b00 * b11 = 0 := by
    have hf : (2 * b01) ^ 2 - 4 * b00 * b11 = 4 * (b01 ^ 2 - b00 * b11) := by ring
    rw [hf, mul_eq_zero]
    exact ⟨fun h => h.resolve_left h4, Or.inr⟩
  rw [hdet_iff]
  constructor
  · intro hdet
    by_cases h00 : b00 = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩
      · rw [h00]; ring
      · have hb01 : b01 = 0 := by
          rw [h00] at hdet
          have hsq : b01 * b01 = 0 := by
            calc b01 * b01 = b01 ^ 2 - 0 * b11 := by ring
              _ = 0 := hdet
          exact mul_self_eq_zero.mp hsq
        rw [hb01]; ring
    · refine ⟨-b01, b00, Or.inr h00, ?_, ?_⟩
      · ring
      · calc 2 * (b01 * -b01 + b11 * b00) = -2 * (b01 ^ 2 - b00 * b11) := by ring
          _ = -2 * 0 := by rw [hdet]
          _ = 0 := by ring
  · rintro ⟨u, v, huv, he1, he2⟩
    have e1 : b00 * u + b01 * v = 0 := (mul_eq_zero.mp he1).resolve_left h2
    have e2 : b01 * u + b11 * v = 0 := (mul_eq_zero.mp he2).resolve_left h2
    rcases huv with hu | hv
    · have hmul : (b01 ^ 2 - b00 * b11) * u = 0 := by
        calc (b01 ^ 2 - b00 * b11) * u
            = b01 * (b01 * u + b11 * v) - b11 * (b00 * u + b01 * v) := by ring
          _ = b01 * 0 - b11 * 0 := by rw [e2, e1]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hmul).resolve_right hu
    · have hmul : (b01 ^ 2 - b00 * b11) * v = 0 := by
        calc (b01 ^ 2 - b00 * b11) * v
            = b01 * (b00 * u + b01 * v) - b00 * (b01 * u + b11 * v) := by ring
          _ = b01 * 0 - b00 * 0 := by rw [e1, e2]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hmul).resolve_right hv

private lemma gl2ActCubic_comp {R : Type*} [CommRing R]
    (a1 b1 c1 d1 a2 b2 c2 d2 : R) (f : BinCubic R) :
    gl2ActCubic a2 b2 c2 d2 (gl2ActCubic a1 b1 c1 d1 f) =
      gl2ActCubic (a1 * a2 + b1 * c2) (a1 * b2 + b1 * d2)
        (c1 * a2 + d1 * c2) (c1 * b2 + d1 * d2) f := by
  unfold gl2ActCubic
  congr 1 <;> ring

private lemma binCubicDisc_diag {R : Type*} [CommRing R] (a d : R) (f : BinCubic R) :
    binCubicDisc (gl2ActCubic a 0 0 d f) = (a * d) ^ 6 * binCubicDisc f := by
  unfold binCubicDisc gl2ActCubic
  dsimp only
  ring

private lemma binCubicDisc_upper {R : Type*} [CommRing R] (t : R) (f : BinCubic R) :
    binCubicDisc (gl2ActCubic 1 t 0 1 f) = binCubicDisc f := by
  unfold binCubicDisc gl2ActCubic
  dsimp only
  ring

private lemma binCubicDisc_swap {R : Type*} [CommRing R] (f : BinCubic R) :
    binCubicDisc (gl2ActCubic 0 1 1 0 f) = binCubicDisc f := by
  unfold binCubicDisc gl2ActCubic
  dsimp only
  ring

private lemma binCubicDisc_lower {R : Type*} [CommRing R] (t : R) (f : BinCubic R) :
    binCubicDisc (gl2ActCubic 1 0 t 1 f) = binCubicDisc f := by
  have hcomp :
      gl2ActCubic 1 0 t 1 f =
        gl2ActCubic 0 1 1 0 (gl2ActCubic 1 t 0 1 (gl2ActCubic 0 1 1 0 f)) := by
    rw [gl2ActCubic_comp, gl2ActCubic_comp]
    congr 1 <;> ring
  rw [hcomp, binCubicDisc_swap, binCubicDisc_upper, binCubicDisc_swap]

private lemma binCubicDisc_gl2 {K : Type*} [Field K] (α β γ δ : K) (f : BinCubic K) :
    binCubicDisc (gl2ActCubic α β γ δ f) = (α * δ - β * γ) ^ 6 * binCubicDisc f := by
  by_cases hα : α ≠ 0
  · set Δ := α * δ - β * γ
    have hfact :
        gl2ActCubic α β γ δ f =
          gl2ActCubic 1 (β / α) 0 1
            (gl2ActCubic α 0 0 (Δ / α) (gl2ActCubic 1 0 (γ / α) 1 f)) := by
      rw [gl2ActCubic_comp, gl2ActCubic_comp]
      congr 1
      · ring
      · simp only [add_zero, one_mul, zero_mul]
        exact (mul_div_cancel₀ β hα).symm
      · simp only [mul_one, mul_zero, add_zero]
        exact (div_mul_cancel₀ γ hα).symm
      · simp only [add_zero, zero_add, mul_one, one_mul, zero_mul]
        calc δ = (γ * β + (α * δ - β * γ)) / α := by
                have hnum : γ * β + (α * δ - β * γ) = α * δ := by ring
                rw [hnum, mul_div_cancel_left₀ δ hα]
          _ = γ / α * (α * (β / α)) + Δ / α := by
                rw [mul_div_cancel₀ β hα, add_div]
                unfold Δ
                ring
    rw [hfact, binCubicDisc_upper, binCubicDisc_diag, binCubicDisc_lower]
    rw [mul_div_cancel₀ Δ hα]
  · push Not at hα
    subst hα
    by_cases hγ : γ ≠ 0
    · have hfact :
          gl2ActCubic 0 β γ δ f =
            gl2ActCubic 1 (δ / γ) 0 1
              (gl2ActCubic γ 0 0 β (gl2ActCubic 0 1 1 0 f)) := by
        rw [gl2ActCubic_comp, gl2ActCubic_comp]
        congr 1
        · ring
        · ring
        · ring
        · simp only [add_zero, zero_add, mul_one, one_mul, zero_mul]
          exact (mul_div_cancel₀ δ hγ).symm
      rw [hfact, binCubicDisc_upper, binCubicDisc_diag, binCubicDisc_swap]
      have hpow : (γ * β) ^ 6 = (0 * δ - β * γ) ^ 6 := by ring
      rw [hpow]
    · push Not at hγ
      subst hγ
      unfold binCubicDisc gl2ActCubic
      dsimp only
      ring

private lemma pluckerBound_genus (δ g : ℕ) (hδ : 1 ≤ δ) (hg : 2 * g ≤ (δ - 1) * (δ - 2)) :
    2 * δ + 2 * g - 2 ≤ pluckerBound δ := by
  unfold pluckerBound
  rcases δ with _ | k
  · omega
  · rcases k with _ | m
    · simp only [Nat.sub_self, zero_mul] at hg ⊢
      omega
    · have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
      have hsub2 : m + 1 + 1 - 2 = m := by omega
      rw [hsub1, hsub2] at hg
      rw [hsub1]
      have h1 : (m + 1 + 1) * (m + 1) + 2 = 2 * (m + 1 + 1) + (m + 1) * m := by ring
      omega

private lemma pluckerBound_add (a b : ℕ) :
    pluckerBound a + pluckerBound b ≤ pluckerBound (a + b) := by
  unfold pluckerBound
  rcases a with _ | a'
  · simp
  · rcases b with _ | b'
    · simp
    · have hsub : a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
      have hsubA : a' + 1 - 1 = a' := by omega
      have hsubB : b' + 1 - 1 = b' := by omega
      rw [hsub, hsubA, hsubB]
      have hid : (a' + 1 + (b' + 1)) * (a' + b' + 1) =
          (a' + 1) * a' + (b' + 1) * b' + (2 * a' * b' + 2 * a' + 2 * b' + 2) := by ring
      omega

private lemma pluckerBound_list (ds : List ℕ) :
    (ds.map pluckerBound).sum ≤ pluckerBound ds.sum := by
  induction ds with
  | nil => simp [pluckerBound]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.le_trans (Nat.add_le_add_left ih _) (pluckerBound_add a t.sum)

private lemma pluckerBound_mono {a b : ℕ} (h : a ≤ b) :
    pluckerBound a ≤ pluckerBound b :=
  Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)

end OMA

open OMA OMA.S_mo_384007 in
theorem OMA.solution : type_of% @OMA.S_mo_384007.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro R _ α β γ δ b00 b01 b11
      exact quadricHurwitz_gl2 α β γ δ b00 b01 b11
    · intro K _ h2 b00 b01 b11
      exact quadricHurwitz_eq_zero_iff h2 b00 b01 b11
  · refine ⟨?_, ?_⟩
    · intro K _ α β γ δ f
      exact binCubicDisc_gl2 α β γ δ f
    · intro R _ p q r s
      unfold binCubicDisc cubicWithDoubleRoot
      dsimp only
      ring
  · refine ⟨pluckerBound_genus, pluckerBound_list, ?_⟩
    intro r d δ hδ
    have hpb := pluckerBound_mono hδ
    exact ⟨hpb, Nat.mul_le_mul_left (2 * (r + 1)) hpb⟩
  · intro K _ p hp _ x y z
    have hp_prime : Nat.Prime p := hp.out
    have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
    have hp1 : ((p + 1 : ℕ) : K) = 1 := by
      rw [Nat.cast_add, Nat.cast_one, hp0, zero_add]
    refine ⟨?_, ?_, ?_⟩
    · unfold fermatGrad
      rw [hp1, one_mul, one_mul, one_mul]
    · intro hform
      unfold fermatForm at hform ⊢
      have hpow : (x ^ p) ^ (p + 1) + (y ^ p) ^ (p + 1) + (z ^ p) ^ (p + 1) =
          (x ^ (p + 1) + y ^ (p + 1) + z ^ (p + 1)) ^ p := by
        rw [add_pow_char, add_pow_char, ← pow_mul, ← pow_mul, ← pow_mul,
          ← pow_mul, ← pow_mul, ← pow_mul, mul_comm p (p + 1)]
      rw [hpow, hform, zero_pow hp_prime.ne_zero]
    · unfold pluckerBound
      have hsub : p + 1 - 1 = p := by omega
      rw [hsub]
      have h2p : 1 < p := Nat.lt_of_lt_of_le (by decide) hp_prime.two_le
      calc p + 1 = (p + 1) * 1 := (Nat.mul_one _).symm
        _ < (p + 1) * p := Nat.mul_lt_mul_of_pos_left h2p (Nat.succ_pos p)
