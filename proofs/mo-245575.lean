import OMAStatements.S_mo_245575

namespace OMA

open OMA.S_mo_245575

private lemma add_self_eq_zero_of_two_eq_zero {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    (z : K) : z + z = 0 := by
  calc z + z = 2 * z := by ring
    _ = 0 * z := by rw [h2]
    _ = 0 := zero_mul z

private lemma part1_mo_birational {K : Type*} [Field K] (h2 : (2 : K) = 0) (s : K) (hs : s ≠ 0) :
    (∀ p : K × K, moPhi s (moPhiInv s p) = p) ∧
    (∀ p : K × K, moPhiInv s (moPhi s p) = p) ∧
    (∀ p : K × K, moSurfaceX (s ^ 2) (moPhi s p) ↔ moSurfaceJ (s ^ 2) p) := by
  have hs2 : (s ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hs)
  have hchar : ∀ z : K, z + z = 0 := add_self_eq_zero_of_two_eq_zero h2
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩
    unfold moPhi moPhiInv
    dsimp only
    have hx : ((s ^ 2) ^ 2 * x + s + s) / (s ^ 2) ^ 2 = x := by
      rw [add_assoc, hchar s, add_zero, mul_div_cancel_left₀ x hs2]
    refine Prod.ext hx ?_
    rw [hx, mul_div_cancel_left₀ _ hs2, add_assoc, hchar _, add_zero]
  · rintro ⟨x2, y2⟩
    unfold moPhi moPhiInv
    dsimp only
    have hx2 : (s ^ 2) ^ 2 * ((x2 + s) / (s ^ 2) ^ 2) + s = x2 := by
      rw [mul_div_cancel₀ _ hs2, add_assoc, hchar s, add_zero]
    refine Prod.ext hx2 ?_
    dsimp only
    rw [add_assoc, hchar _, add_zero, mul_div_cancel₀ _ hs2]
  · rintro ⟨x2, y2⟩
    unfold moSurfaceX moSurfaceJ moPhi
    dsimp only
    set x : K := (x2 + s) / (s ^ 2) ^ 2
    set y : K := y2 / (s ^ 2) ^ 2 + ((s ^ 2) ^ 2 + 1 + x ^ 2) * s
    have hs14 : s ^ 14 ≠ 0 := pow_ne_zero 14 hs
    have hs6 : s ^ 6 ≠ 0 := pow_ne_zero 6 hs
    have hx_clear : s ^ 4 * x = x2 + s := by
      show s ^ 4 * ((x2 + s) / (s ^ 2) ^ 2) = x2 + s
      have hpow4 : (s ^ 2) ^ 2 = s ^ 4 := by ring
      rw [hpow4, mul_div_cancel₀ _ (pow_ne_zero 4 hs)]
    have hy_clear : s ^ 7 * y = s ^ 3 * y2 + s ^ 8 * (s ^ 4 + 1) + (x2 + s) ^ 2 := by
      have h1 : s ^ 7 * (y2 / (s ^ 2) ^ 2) = s ^ 3 * y2 := by
        have hpow : s ^ 7 = s ^ 3 * (s ^ 2) ^ 2 := by ring
        rw [hpow, mul_assoc, mul_div_cancel₀ _ hs2]
      have h2' : s ^ 7 * (x ^ 2 * s) = (x2 + s) ^ 2 := by
        calc s ^ 7 * (x ^ 2 * s) = (s ^ 4 * x) ^ 2 := by ring
          _ = (x2 + s) ^ 2 := by rw [hx_clear]
      calc s ^ 7 * y
          = s ^ 7 * (y2 / (s ^ 2) ^ 2) + s ^ 7 * (((s ^ 2) ^ 2 + 1) * s) + s ^ 7 * (x ^ 2 * s) := by
            show s ^ 7 * (y2 / (s ^ 2) ^ 2 + ((s ^ 2) ^ 2 + 1 + x ^ 2) * s) = _
            ring
        _ = s ^ 3 * y2 + s ^ 8 * (s ^ 4 + 1) + (x2 + s) ^ 2 := by
            rw [h1, h2']
            ring
    have hLHS : s ^ 14 * (y ^ 2 + y) =
        (s ^ 3 * y2 + s ^ 8 * (s ^ 4 + 1) + (x2 + s) ^ 2) ^ 2 +
          s ^ 7 * (s ^ 3 * y2 + s ^ 8 * (s ^ 4 + 1) + (x2 + s) ^ 2) := by
      calc s ^ 14 * (y ^ 2 + y) = (s ^ 7 * y) ^ 2 + s ^ 7 * (s ^ 7 * y) := by ring
        _ = _ := by rw [hy_clear]
    have hRHS : s ^ 14 * (s ^ 2 * (((x ^ 2) ^ 2 + x * x ^ 2 * s ^ 2 + x ^ 2 * (s ^ 2) ^ 2 +
          x * (s ^ 2) ^ 3 + (s ^ 2) ^ 4) + (x ^ 2 + x * s ^ 2 + (s ^ 2) ^ 2))) =
        (((x2 + s) ^ 2) ^ 2 + s ^ 6 * (x2 + s) * (x2 + s) ^ 2 + s ^ 12 * (x2 + s) ^ 2 +
          s ^ 18 * (x2 + s) + s ^ 24) +
          (s ^ 8 * (x2 + s) ^ 2 + s ^ 14 * (x2 + s) + s ^ 20) := by
      calc s ^ 14 * (s ^ 2 * (((x ^ 2) ^ 2 + x * x ^ 2 * s ^ 2 + x ^ 2 * (s ^ 2) ^ 2 +
              x * (s ^ 2) ^ 3 + (s ^ 2) ^ 4) + (x ^ 2 + x * s ^ 2 + (s ^ 2) ^ 2)))
          = (((s ^ 4 * x) ^ 2) ^ 2 + s ^ 6 * (s ^ 4 * x) * (s ^ 4 * x) ^ 2 +
              s ^ 12 * (s ^ 4 * x) ^ 2 + s ^ 18 * (s ^ 4 * x) + s ^ 24) +
            (s ^ 8 * (s ^ 4 * x) ^ 2 + s ^ 14 * (s ^ 4 * x) + s ^ 20) := by ring
        _ = _ := by rw [hx_clear]
    have hrel :
        s ^ 14 * ((y ^ 2 + y) - (s ^ 2 * (((x ^ 2) ^ 2 + x * x ^ 2 * s ^ 2 + x ^ 2 * (s ^ 2) ^ 2 +
          x * (s ^ 2) ^ 3 + (s ^ 2) ^ 4) + (x ^ 2 + x * s ^ 2 + (s ^ 2) ^ 2)))) =
        s ^ 6 * ((y2 ^ 2 + (s ^ 2) ^ 2 * y2) -
          (x2 ^ 3 + s ^ 2 * ((s ^ 2) ^ 2 + 1) * x2 ^ 2 +
            s ^ 2 * ((s ^ 2) ^ 5 + (s ^ 2) ^ 3 + 1) * x2 +
            (s ^ 2) ^ 2 * ((s ^ 2) ^ 5 + (s ^ 2) ^ 3 + (s ^ 2) ^ 2 + 1))) := by
      rw [mul_sub, hLHS, hRHS]
      have hdiff :
          ((s ^ 3 * y2 + s ^ 8 * (s ^ 4 + 1) + (x2 + s) ^ 2) ^ 2 +
            s ^ 7 * (s ^ 3 * y2 + s ^ 8 * (s ^ 4 + 1) + (x2 + s) ^ 2) -
            ((((x2 + s) ^ 2) ^ 2 + s ^ 6 * (x2 + s) * (x2 + s) ^ 2 + s ^ 12 * (x2 + s) ^ 2 +
              s ^ 18 * (x2 + s) + s ^ 24) +
              (s ^ 8 * (x2 + s) ^ 2 + s ^ 14 * (x2 + s) + s ^ 20))) -
          s ^ 6 * ((y2 ^ 2 + (s ^ 2) ^ 2 * y2) -
            (x2 ^ 3 + s ^ 2 * ((s ^ 2) ^ 2 + 1) * x2 ^ 2 +
              s ^ 2 * ((s ^ 2) ^ 5 + (s ^ 2) ^ 3 + 1) * x2 +
              (s ^ 2) ^ 2 * ((s ^ 2) ^ 5 + (s ^ 2) ^ 3 + (s ^ 2) ^ 2 + 1))) =
          2 * (s ^ 20 + s ^ 16 + s ^ 15 * y2 + s ^ 14 + s ^ 13 * x2 + s ^ 12 * x2 ^ 2 +
            s ^ 11 * y2 + s ^ 10 + s ^ 9 * x2 + s ^ 8 * x2 ^ 2 - s ^ 7 * x2 ^ 2 +
            s ^ 5 * y2 + 2 * s ^ 4 * x2 * y2 + s ^ 3 * x2 ^ 2 * y2) := by ring
      rw [h2, zero_mul] at hdiff
      exact sub_eq_zero.mp hdiff
    constructor
    · intro hX
      have h0 : s ^ 14 * ((y ^ 2 + y) - (s ^ 2 * (((x ^ 2) ^ 2 + x * x ^ 2 * s ^ 2 +
          x ^ 2 * (s ^ 2) ^ 2 + x * (s ^ 2) ^ 3 + (s ^ 2) ^ 4) +
          (x ^ 2 + x * s ^ 2 + (s ^ 2) ^ 2)))) = 0 := by
        rw [sub_eq_zero.mpr hX, mul_zero]
      rw [hrel] at h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hs6)
    · intro hJ
      have h0 : s ^ 6 * ((y2 ^ 2 + (s ^ 2) ^ 2 * y2) -
          (x2 ^ 3 + s ^ 2 * ((s ^ 2) ^ 2 + 1) * x2 ^ 2 +
            s ^ 2 * ((s ^ 2) ^ 5 + (s ^ 2) ^ 3 + 1) * x2 +
            (s ^ 2) ^ 2 * ((s ^ 2) ^ 5 + (s ^ 2) ^ 3 + (s ^ 2) ^ 2 + 1))) = 0 := by
        rw [sub_eq_zero.mpr hJ, mul_zero]
      rw [← hrel] at h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hs14)

private lemma part2_j_reduction {K : Type*} [Field K] (h2 : (2 : K) = 0) :
    (∀ (t x y2 : K), moSurfaceJ t (x + t ^ 3 + t, y2) ↔ moSurfaceJReduced t (x, y2)) ∧
    (∀ (w : Polynomial K), w.natDegree ≤ 4 →
      9 ≤ (w ^ 2 + Polynomial.X ^ 2 * w + (Polynomial.X ^ 9 + Polynomial.X ^ 7)).natDegree) := by
  constructor
  · intro t x y2
    unfold moSurfaceJ moSurfaceJReduced
    dsimp only
    have hrhs :
        (x + t ^ 3 + t) ^ 3 + t * (t ^ 2 + 1) * (x + t ^ 3 + t) ^ 2 +
          t * (t ^ 5 + t ^ 3 + 1) * (x + t ^ 3 + t) +
          t ^ 2 * (t ^ 5 + t ^ 3 + t ^ 2 + 1) =
        x ^ 3 + (t ^ 4 + t ^ 2 + t) * x + (t ^ 9 + t ^ 7) := by
      have hdiff :
          ((x + t ^ 3 + t) ^ 3 + t * (t ^ 2 + 1) * (x + t ^ 3 + t) ^ 2 +
            t * (t ^ 5 + t ^ 3 + 1) * (x + t ^ 3 + t) +
            t ^ 2 * (t ^ 5 + t ^ 3 + t ^ 2 + 1)) -
          (x ^ 3 + (t ^ 4 + t ^ 2 + t) * x + (t ^ 9 + t ^ 7)) =
          2 * (t ^ 9 + 4 * t ^ 7 + 3 * t ^ 6 * x + 4 * t ^ 5 + 5 * t ^ 4 * x +
            t ^ 4 + 2 * t ^ 3 * x ^ 2 + t ^ 3 + 2 * t ^ 2 * x + t ^ 2 + 2 * t * x ^ 2) := by ring
      rw [h2, zero_mul] at hdiff
      exact sub_eq_zero.mp hdiff
    rw [hrhs]
  · intro w hw
    apply Polynomial.le_natDegree_of_ne_zero
    have hw2_deg : (w ^ 2).natDegree < 9 := by
      have hle : (w ^ 2).natDegree ≤ 2 * w.natDegree := Polynomial.natDegree_pow_le
      omega
    have hxw_deg : (Polynomial.X ^ 2 * w).natDegree < 9 := by
      have hle : (Polynomial.X ^ 2 * w).natDegree ≤
          (Polynomial.X ^ 2 : Polynomial K).natDegree + w.natDegree := Polynomial.natDegree_mul_le
      rw [Polynomial.natDegree_X_pow] at hle
      omega
    have hc1 : (w ^ 2).coeff 9 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hw2_deg
    have hc2 : (Polynomial.X ^ 2 * w).coeff 9 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hxw_deg
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, hc1, hc2,
      Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
    simp

private lemma part3_twist_noniso {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (a b d : K) (ha : a ≠ 0) (hb : b ≠ 0) (hd : ∀ u : K, u ^ 2 ≠ d) :
    ¬ IsWeierstrassIso a b (a * d ^ 2) (b * d ^ 3) := by
  rintro ⟨u, r, s, w, hu, h⟩
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have h6 : (6 : K) ≠ 0 := by
    have : (6 : K) = 2 * 3 := by ring
    rw [this]; exact mul_ne_zero h2 h3
  have hw : w = 0 := by
    have h01 := h 0 1
    have h0m1 := h 0 (-1)
    have hsub : 4 * u ^ 3 * w = 0 := by
      calc 4 * u ^ 3 * w
          = ((u ^ 3 * 1 + s * u ^ 2 * 0 + w) ^ 2 -
              ((u ^ 2 * 0 + r) ^ 3 + a * d ^ 2 * (u ^ 2 * 0 + r) + b * d ^ 3)) -
            ((u ^ 3 * (-1) + s * u ^ 2 * 0 + w) ^ 2 -
              ((u ^ 2 * 0 + r) ^ 3 + a * d ^ 2 * (u ^ 2 * 0 + r) + b * d ^ 3)) := by ring
        _ = u ^ 6 * (1 ^ 2 - (0 ^ 3 + a * 0 + b)) -
            u ^ 6 * ((-1) ^ 2 - (0 ^ 3 + a * 0 + b)) := by rw [h01, h0m1]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero h4 (pow_ne_zero 3 hu))
  subst hw
  have hs : s = 0 := by
    have h11 := h 1 1
    have h1m1 := h 1 (-1)
    have hsub : 4 * u ^ 5 * s = 0 := by
      calc 4 * u ^ 5 * s
          = ((u ^ 3 * 1 + s * u ^ 2 * 1 + 0) ^ 2 -
              ((u ^ 2 * 1 + r) ^ 3 + a * d ^ 2 * (u ^ 2 * 1 + r) + b * d ^ 3)) -
            ((u ^ 3 * (-1) + s * u ^ 2 * 1 + 0) ^ 2 -
              ((u ^ 2 * 1 + r) ^ 3 + a * d ^ 2 * (u ^ 2 * 1 + r) + b * d ^ 3)) := by ring
        _ = u ^ 6 * (1 ^ 2 - (1 ^ 3 + a * 1 + b)) -
            u ^ 6 * ((-1) ^ 2 - (1 ^ 3 + a * 1 + b)) := by rw [h11, h1m1]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero h4 (pow_ne_zero 5 hu))
  subst hs
  have hr : r = 0 := by
    have h10 := h 1 0
    have hm10 := h (-1) 0
    have h00 := h 0 0
    have hsub : -(6 * u ^ 4 * r) = 0 := by
      calc -(6 * u ^ 4 * r)
          = ((u ^ 3 * 0 + 0 * u ^ 2 * 1 + 0) ^ 2 -
              ((u ^ 2 * 1 + r) ^ 3 + a * d ^ 2 * (u ^ 2 * 1 + r) + b * d ^ 3)) +
            ((u ^ 3 * 0 + 0 * u ^ 2 * (-1) + 0) ^ 2 -
              ((u ^ 2 * (-1) + r) ^ 3 + a * d ^ 2 * (u ^ 2 * (-1) + r) + b * d ^ 3)) -
            2 * ((u ^ 3 * 0 + 0 * u ^ 2 * 0 + 0) ^ 2 -
              ((u ^ 2 * 0 + r) ^ 3 + a * d ^ 2 * (u ^ 2 * 0 + r) + b * d ^ 3)) := by ring
        _ = u ^ 6 * (0 ^ 2 - (1 ^ 3 + a * 1 + b)) +
            u ^ 6 * (0 ^ 2 - ((-1) ^ 3 + a * (-1) + b)) -
            2 * (u ^ 6 * (0 ^ 2 - (0 ^ 3 + a * 0 + b))) := by rw [h10, hm10, h00]
        _ = 0 := by ring
    have hpos : 6 * u ^ 4 * r = 0 := neg_eq_zero.mp hsub
    exact (mul_eq_zero.mp hpos).resolve_left (mul_ne_zero h6 (pow_ne_zero 4 hu))
  subst hr
  have hu6 : u ^ 6 = d ^ 3 := by
    have h00 := h 0 0
    have hb_eq : b * (u ^ 6 - d ^ 3) = 0 := by
      calc b * (u ^ 6 - d ^ 3)
          = ((u ^ 3 * 0 + 0 * u ^ 2 * 0 + 0) ^ 2 -
              ((u ^ 2 * 0 + 0) ^ 3 + a * d ^ 2 * (u ^ 2 * 0 + 0) + b * d ^ 3)) -
            u ^ 6 * (0 ^ 2 - (0 ^ 3 + a * 0 + b)) := by ring
        _ = 0 := by rw [h00, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hb_eq).resolve_left hb)
  have hu4 : u ^ 4 = d ^ 2 := by
    have h10 := h 1 0
    have h00 := h 0 0
    have ha_eq : a * u ^ 2 * (u ^ 4 - d ^ 2) = 0 := by
      calc a * u ^ 2 * (u ^ 4 - d ^ 2)
          = (((u ^ 3 * 0 + 0 * u ^ 2 * 1 + 0) ^ 2 -
                ((u ^ 2 * 1 + 0) ^ 3 + a * d ^ 2 * (u ^ 2 * 1 + 0) + b * d ^ 3)) -
              u ^ 6 * (0 ^ 2 - (1 ^ 3 + a * 1 + b))) -
            (((u ^ 3 * 0 + 0 * u ^ 2 * 0 + 0) ^ 2 -
                ((u ^ 2 * 0 + 0) ^ 3 + a * d ^ 2 * (u ^ 2 * 0 + 0) + b * d ^ 3)) -
              u ^ 6 * (0 ^ 2 - (0 ^ 3 + a * 0 + b))) := by ring
        _ = 0 := by rw [h10, h00, sub_self, sub_self, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp ha_eq).resolve_left (mul_ne_zero ha (pow_ne_zero 2 hu)))
  have hu2 : u ^ 2 = d := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hu)
    calc u ^ 4 * u ^ 2 = u ^ 6 := by ring
      _ = d ^ 3 := hu6
      _ = d ^ 2 * d := by ring
      _ = u ^ 4 * d := by rw [hu4]
  exact hd u hu2

end OMA

open OMA OMA.S_mo_245575 in
theorem OMA.solution : type_of% @OMA.S_mo_245575.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ h2 s hs
    exact part1_mo_birational h2 s hs
  · intro K _ h2
    exact part2_j_reduction h2
  · intro K _ h2 h3 a b d ha hb hd
    exact part3_twist_noniso h2 h3 a b d ha hb hd
  · intro L _ a b s hs x y
    unfold weierstrassCurve
    dsimp only
    have hs6 : s ^ 6 ≠ 0 := pow_ne_zero 6 hs
    constructor
    · intro h
      calc (s ^ 3 * y) ^ 2 = s ^ 6 * y ^ 2 := by ring
        _ = s ^ 6 * (x ^ 3 + a * x + b) := by rw [h]
        _ = (s ^ 2 * x) ^ 3 + a * (s ^ 2) ^ 2 * (s ^ 2 * x) + b * (s ^ 2) ^ 3 := by ring
    · intro h
      have h0 : s ^ 6 * (y ^ 2 - (x ^ 3 + a * x + b)) = 0 := by
        calc s ^ 6 * (y ^ 2 - (x ^ 3 + a * x + b))
            = (s ^ 3 * y) ^ 2 - ((s ^ 2 * x) ^ 3 + a * (s ^ 2) ^ 2 * (s ^ 2 * x) + b * (s ^ 2) ^ 3) := by ring
          _ = 0 := sub_eq_zero.mpr h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hs6)
  · intro K _ a b d
    unfold weierstrassDisc
    constructor <;> ring
