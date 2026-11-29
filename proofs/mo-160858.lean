import OMAStatements.S_mo_160858
import Mathlib

namespace Mo160858

open Polynomial Finset

section RingHelpers

variable {p r : ℕ}

private def redHom (p r : ℕ) (hr : 1 ≤ r) : ZMod (p ^ r) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)

private noncomputable def redPoly (p r : ℕ) (hr : 1 ≤ r) :
    (ZMod (p ^ r))[X] →+* (ZMod p)[X] :=
  Polynomial.mapRingHom (redHom p r hr)

private lemma redPoly_apply (hr : 1 ≤ r) (q : (ZMod (p ^ r))[X]) :
    redPoly p r hr q = q.map (redHom p r hr) := rfl

private lemma redPoly_coeff (hr : 1 ≤ r) (q : (ZMod (p ^ r))[X]) (j : ℕ) :
    (redPoly p r hr q).coeff j = redHom p r hr (q.coeff j) :=
  Polynomial.coeff_map (redHom p r hr) j

private lemma redPoly_C (hr : 1 ≤ r) (x : ZMod (p ^ r)) :
    redPoly p r hr (C x) = C (redHom p r hr x) :=
  Polynomial.map_C (redHom p r hr)

private lemma redHom_p (hr : 1 ≤ r) : redHom p r hr (p : ZMod (p ^ r)) = 0 := by
  simp [redHom]

private lemma neZero_pow_of_prime (hp : p.Prime) (r : ℕ) : NeZero (p ^ r) :=
  ⟨pow_ne_zero r hp.ne_zero⟩

private lemma nontrivial_zmod_pow (hp : p.Prime) (hr : 1 ≤ r) :
    Nontrivial (ZMod (p ^ r)) := by
  have h1 : 1 < p ^ r := one_lt_pow₀ hp.one_lt (by omega : r ≠ 0)
  have : Fact (1 < p ^ r) := ⟨h1⟩
  infer_instance

private lemma redHom_eq_zero_iff (hp : p.Prime) (hr : 1 ≤ r) (x : ZMod (p ^ r)) :
    redHom p r hr x = 0 ↔ p ∣ x.val := by
  have : NeZero (p ^ r) := neZero_pow_of_prime hp r
  have hx : redHom p r hr x = (x.val : ZMod p) := by
    calc
      redHom p r hr x = redHom p r hr (x.val : ZMod (p ^ r)) := by
        rw [ZMod.natCast_zmod_val]
      _ = (x.val : ZMod p) := map_natCast (redHom p r hr) x.val
  rw [hx, ZMod.natCast_eq_zero_iff]

private lemma isUnit_zmod_pow_iff (hp : p.Prime) (hr : 1 ≤ r) (x : ZMod (p ^ r)) :
    IsUnit x ↔ redHom p r hr x ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ r) := neZero_pow_of_prime hp r
  constructor
  · intro hx
    exact (hx.map (redHom p r hr)).ne_zero
  · intro hne
    rw [ne_eq, redHom_eq_zero_iff hp hr] at hne
    have hcop : Nat.Coprime x.val (p ^ r) :=
      ((hp.coprime_iff_not_dvd.mpr hne).symm).pow_right r
    rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.isUnit_iff_coprime x.val (p ^ r)).mpr hcop

private lemma redPoly_eq_zero_iff (hp : p.Prime) (hr : 1 ≤ r) (q : (ZMod (p ^ r))[X]) :
    redPoly p r hr q = 0 ↔ ∃ s : (ZMod (p ^ r))[X], q = C (p : ZMod (p ^ r)) * s := by
  have : NeZero (p ^ r) := neZero_pow_of_prime hp r
  constructor
  · intro hq
    refine ⟨∑ i ∈ Finset.range (q.natDegree + 1),
      C (((q.coeff i).val / p : ℕ) : ZMod (p ^ r)) * X ^ i, ?_⟩
    ext j
    rw [coeff_C_mul, finsetSum_coeff]
    by_cases hj : j < q.natDegree + 1
    · have hsum : (∑ i ∈ Finset.range (q.natDegree + 1),
          (C (((q.coeff i).val / p : ℕ) : ZMod (p ^ r)) * X ^ i).coeff j) =
          (((q.coeff j).val / p : ℕ) : ZMod (p ^ r)) := by
        rw [Finset.sum_eq_single j]
        · simp [coeff_X_pow]
        · intro i _ hij
          simp [coeff_X_pow, hij.symm]
        · intro hj'
          exact absurd (Finset.mem_range.mpr hj) hj'
      rw [hsum]
      have hdvd : p ∣ (q.coeff j).val := by
        rw [← redHom_eq_zero_iff hp hr, ← redPoly_coeff hr q j, hq, coeff_zero]
      calc
        q.coeff j = ((q.coeff j).val : ZMod (p ^ r)) := (ZMod.natCast_zmod_val _).symm
        _ = ((p * ((q.coeff j).val / p) : ℕ) : ZMod (p ^ r)) := by
          rw [Nat.mul_div_cancel' hdvd]
        _ = (p : ZMod (p ^ r)) * (((q.coeff j).val / p : ℕ) : ZMod (p ^ r)) := by
          push_cast; rfl
    · have hsum : (∑ i ∈ Finset.range (q.natDegree + 1),
          (C (((q.coeff i).val / p : ℕ) : ZMod (p ^ r)) * X ^ i).coeff j) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hij : i ≠ j := by
          have := Finset.mem_range.mp hi
          omega
        simp [coeff_X_pow, hij.symm]
      rw [hsum, mul_zero]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rintro ⟨s, rfl⟩
    rw [map_mul, redPoly_C, redHom_p, map_zero, zero_mul]

private lemma C_p_pow_eq_zero (p r : ℕ) :
    (C (p : ZMod (p ^ r)) : (ZMod (p ^ r))[X]) ^ r = 0 := by
  rw [← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]

private lemma isUnit_one_add_of_pow_eq_zero {R : Type*} [CommRing R] {x : R} {r : ℕ}
    (hx : x ^ r = 0) : IsUnit (1 + x) := by
  rw [isUnit_iff_exists_inv]
  refine ⟨∑ i ∈ Finset.range r, (-x) ^ i, ?_⟩
  have hgeom : (∑ i ∈ Finset.range r, (-x) ^ i) * (-x - 1) = (-x) ^ r - 1 :=
    geom_sum_mul (-x) r
  have hpow : (-x) ^ r = 0 := by
    rw [neg_pow, hx, mul_zero]
  rw [hpow, zero_sub] at hgeom
  have hneg : (1 + x) * (∑ i ∈ Finset.range r, (-x) ^ i) =
      -((∑ i ∈ Finset.range r, (-x) ^ i) * (-x - 1)) := by ring
  rw [hneg, hgeom, neg_neg]

private lemma isUnit_poly_iff (hp : p.Prime) (hr : 1 ≤ r) (q : (ZMod (p ^ r))[X]) :
    IsUnit q ↔ IsUnit (redPoly p r hr q) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · exact fun hq => hq.map (redPoly p r hr)
  · intro hq
    have hdeg0 : (redPoly p r hr q).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hq
    have hne : redPoly p r hr q ≠ 0 := hq.ne_zero
    have hC : redPoly p r hr q = C ((redPoly p r hr q).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0_ne : redHom p r hr (q.coeff 0) ≠ 0 := by
      intro h0
      apply hne
      rw [hC, redPoly_coeff hr q 0, h0, map_zero]
    have hu0 : IsUnit (q.coeff 0) := (isUnit_zmod_pow_iff hp hr (q.coeff 0)).mpr hc0_ne
    obtain ⟨u0, hu0_eq⟩ := hu0
    have hdiff0 : redPoly p r hr (q - C (q.coeff 0)) = 0 := by
      rw [map_sub, hC, redPoly_coeff hr q 0, redPoly_C hr (q.coeff 0), sub_self]
    obtain ⟨s, hs⟩ := (redPoly_eq_zero_iff hp hr (q - C (q.coeff 0))).mp hdiff0
    have hq_eq : q = C (u0 : ZMod (p ^ r)) *
        (1 + C (p : ZMod (p ^ r)) * (C ((u0⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * s)) := by
      have hsub : q = C (u0 : ZMod (p ^ r)) + C (p : ZMod (p ^ r)) * s := by
        rw [hu0_eq, ← hs]; ring
      calc
        q = C (u0 : ZMod (p ^ r)) + C (p : ZMod (p ^ r)) * s := hsub
        _ = C (u0 : ZMod (p ^ r)) * 1 +
            (C (u0 : ZMod (p ^ r)) * C ((u0⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r))) *
              (C (p : ZMod (p ^ r)) * s) := by
          rw [mul_one, ← map_mul, Units.mul_inv, map_one, one_mul]
        _ = C (u0 : ZMod (p ^ r)) *
            (1 + C (p : ZMod (p ^ r)) *
              (C ((u0⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * s)) := by ring
    rw [hq_eq]
    refine (u0.isUnit.map C).mul (isUnit_one_add_of_pow_eq_zero (r := r) ?_)
    rw [mul_pow, C_p_pow_eq_zero, zero_mul]

private lemma weierstrass_prep (hp : p.Prime) (hr : 1 ≤ r) (a : (ZMod (p ^ r))[X])
    (ha : redPoly p r hr a ≠ 0) :
    ∃ w g : (ZMod (p ^ r))[X], IsUnit w ∧ g.Monic ∧
      g.natDegree = (redPoly p r hr a).natDegree ∧ a = w * g := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (ZMod (p ^ r)) := nontrivial_zmod_pow hp hr
  set d := (redPoly p r hr a).natDegree
  have hlc_ne : redHom p r hr (a.coeff d) ≠ 0 := by
    rw [← redPoly_coeff hr a d]
    exact Polynomial.leadingCoeff_ne_zero.mpr ha
  obtain ⟨c, hc⟩ := (isUnit_zmod_pow_iff hp hr (a.coeff d)).mpr hlc_ne
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ∃ w g s : (ZMod (p ^ r))[X],
        redPoly p r hr w = C (redHom p r hr (c : ZMod (p ^ r))) ∧
        g.Monic ∧ g.natDegree = d ∧ a = w * g + C (p : ZMod (p ^ r)) ^ k * s := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      let g0 : (ZMod (p ^ r))[X] :=
        X ^ d + ∑ i ∈ Finset.range d,
          C (((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * a.coeff i) * X ^ i
      have hg0_coeff : ∀ j : ℕ,
          g0.coeff j =
            if j < d then ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * a.coeff j
            else if j = d then 1 else 0 := by
        intro j
        simp only [g0, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul]
        by_cases hj : j < d
        · have hjne : j ≠ d := by omega
          have hsum : (∑ i ∈ Finset.range d,
              ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * a.coeff i *
                (if j = i then 1 else 0)) =
              ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * a.coeff j := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij
              simp [hij.symm]
            · intro hj'
              exact absurd (Finset.mem_range.mpr hj) hj'
          rw [if_neg hjne, zero_add, hsum, if_pos hj]
        · have hsum : (∑ i ∈ Finset.range d,
              ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * a.coeff i *
                (if j = i then 1 else 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            have hij : j ≠ i := by
              have := Finset.mem_range.mp hi
              omega
            simp [hij]
          rw [hsum, add_zero, if_neg hj]
      have hg0_deg : g0.natDegree = d := by
        apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro j hj
          rw [hg0_coeff]
          have h1 : ¬ j < d := by omega
          have h2 : j ≠ d := by omega
          simp [h1, h2]
        · rw [hg0_coeff]
          simp
      have hg0_monic : g0.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hg0_deg, hg0_coeff]
        simp
      have hdiff0 : redPoly p r hr (a - C (c : ZMod (p ^ r)) * g0) = 0 := by
        ext j
        rw [redPoly_coeff, coeff_zero, coeff_sub, coeff_C_mul, map_sub, sub_eq_zero]
        by_cases hj : j < d
        · rw [hg0_coeff, if_pos hj, ← mul_assoc, Units.mul_inv, one_mul]
        · by_cases hjd : j = d
          · subst hjd
            rw [hg0_coeff, if_neg hj, if_pos rfl, mul_one, hc]
          · rw [hg0_coeff, if_neg hj, if_neg hjd, mul_zero, map_zero, ← redPoly_coeff hr a j]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (p := redPoly p r hr a) (by omega)
      obtain ⟨s0, hs0⟩ := (redPoly_eq_zero_iff hp hr _).mp hdiff0
      refine ⟨C (c : ZMod (p ^ r)), g0, s0, redPoly_C hr _, hg0_monic, hg0_deg, ?_⟩
      rw [pow_one, ← hs0]; ring
    | succ k hk ih =>
      obtain ⟨w, g, s, hw_red, hg_monic, hg_deg, ha_eq⟩ := ih
      have hw_diff : redPoly p r hr (w - C (c : ZMod (p ^ r))) = 0 := by
        rw [map_sub, hw_red, redPoly_C, sub_self]
      obtain ⟨t, ht⟩ := (redPoly_eq_zero_iff hp hr _).mp hw_diff
      have hw_eq : w = C (c : ZMod (p ^ r)) + C (p : ZMod (p ^ r)) * t := by
        rw [← ht]; ring
      let q := s /ₘ g
      let rem := s %ₘ g
      have hdiv : rem + g * q = s := Polynomial.modByMonic_add_div s g
      have hrem_deg : rem.degree < g.degree := Polynomial.degree_modByMonic_lt s hg_monic
      have hrem_coeff : ∀ j : ℕ, d ≤ j → rem.coeff j = 0 := by
        intro j hj
        by_contra hne
        have hle : (j : WithBot ℕ) ≤ rem.degree := Polynomial.le_degree_of_ne_zero hne
        have hgd : g.degree = (d : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero, hg_deg]
        have hlt : (j : WithBot ℕ) < (d : WithBot ℕ) := lt_of_le_of_lt hle (hgd ▸ hrem_deg)
        have : j < d := WithBot.coe_lt_coe.mp hlt
        omega
      let P : (ZMod (p ^ r))[X] := C (p : ZMod (p ^ r))
      let w' := w + P ^ k * q
      let g' := g + P ^ k * (C ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * rem)
      have hw'_red : redPoly p r hr w' = C (redHom p r hr (c : ZMod (p ^ r))) := by
        have hP0 : redPoly p r hr P = 0 := by
          rw [show P = C (p : ZMod (p ^ r)) from rfl, redPoly_C, redHom_p, map_zero]
        have hk0 : k ≠ 0 := by omega
        simp [w', map_add, map_mul, map_pow, hP0, zero_pow hk0, hw_red]
      have hg'_coeff_ge : ∀ j : ℕ, d ≤ j → g'.coeff j = g.coeff j := by
        intro j hj
        simp only [g', P, coeff_add, ← map_pow, coeff_C_mul, hrem_coeff j hj, mul_zero, add_zero]
      have hg'_deg : g'.natDegree = d := by
        apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro j hj
          rw [hg'_coeff_ge j (by omega)]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · rw [hg'_coeff_ge d le_rfl]
          have : g.coeff d = 1 := by
            rw [← hg_deg]; exact hg_monic.leadingCoeff
          rw [this]
          exact one_ne_zero
      have hg'_monic : g'.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hg'_deg, hg'_coeff_ge d le_rfl, ← hg_deg]
        exact hg_monic.leadingCoeff
      let s' : (ZMod (p ^ r))[X] :=
        -(t * (C ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * rem) +
          P ^ (k - 1) * q * (C ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * rem))
      have hcc : C (c : ZMod (p ^ r)) * C ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have hpow_split : P ^ k * P ^ k = P ^ (k + 1) * P ^ (k - 1) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      have ha'_eq : a = w' * g' + P ^ (k + 1) * s' := by
        have hwg' : w' * g' =
            w * g + P ^ k * (rem + g * q) +
              P ^ (k + 1) * (t * (C ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * rem) +
                P ^ (k - 1) * q * (C ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * rem)) := by
          calc
            w' * g' = w * g + P ^ k * q * g +
                P ^ k * (w * (C ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * rem)) +
                (P ^ k * P ^ k) * (q * (C ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * rem)) := by
              dsimp only [w', g']; ring
            _ = w * g + P ^ k * q * g +
                P ^ k * ((C (c : ZMod (p ^ r)) * C ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r))) * rem +
                  P * (t * (C ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * rem))) +
                (P ^ (k + 1) * P ^ (k - 1)) *
                  (q * (C ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * rem)) := by
              rw [hpow_split]
              congr 2
              congr 1
              rw [hw_eq]
              ring
            _ = w * g + P ^ k * (rem + g * q) +
                P ^ (k + 1) * (t * (C ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * rem) +
                  P ^ (k - 1) * q * (C ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * rem)) := by
              rw [hcc, one_mul, pow_succ]
              ring
        rw [hwg', hdiv]
        dsimp only [s']
        rw [ha_eq]
        ring
      exact ⟨w', g', s', hw'_red, hg'_monic, hg'_deg, ha'_eq⟩
  obtain ⟨w, g, s, hw_red, hg_monic, hg_deg, ha_eq⟩ := hstep r hr
  have hw_unit : IsUnit w := by
    rw [isUnit_poly_iff hp hr, hw_red]
    have hcu : IsUnit (redHom p r hr (c : ZMod (p ^ r))) := c.isUnit.map (redHom p r hr)
    exact hcu.map C
  have ha_exact : a = w * g := by
    rw [ha_eq, C_p_pow_eq_zero, zero_mul, add_zero]
  exact ⟨w, g, hw_unit, hg_monic, hg_deg, ha_exact⟩

private lemma monic_deg2_X2_add_C {R : Type*} [CommRing R] [Nontrivial R] (c : R) :
    (X ^ 2 + C c).Monic ∧ (X ^ 2 + C c).natDegree = 2 := by
  have hdeg : (X ^ 2 + C c).natDegree = 2 := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      simp only [coeff_add, coeff_X_pow, coeff_C]
      have h1 : j ≠ 2 := by omega
      have h2 : j ≠ 0 := by omega
      simp [h1, h2]
    · simp [coeff_add, coeff_X_pow]
  have hmonic : (X ^ 2 + C c).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [coeff_add, coeff_X_pow]
  exact ⟨hmonic, hdeg⟩

private lemma biquadratic_monic_deg4 {R : Type*} [CommRing R] [Nontrivial R] (u v : R) :
    (X ^ 4 + C u * X ^ 2 + C v).Monic ∧ (X ^ 4 + C u * X ^ 2 + C v).natDegree = 4 := by
  have hdeg : (X ^ 4 + C u * X ^ 2 + C v).natDegree = 4 := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
      have h1 : j ≠ 4 := by omega
      have h2 : j ≠ 2 := by omega
      have h3 : j ≠ 0 := by omega
      simp [h1, h2, h3]
    · simp [coeff_add, coeff_C_mul, coeff_X_pow]
  have hmonic : (X ^ 4 + C u * X ^ 2 + C v).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [coeff_add, coeff_C_mul, coeff_X_pow]
  exact ⟨hmonic, hdeg⟩

private lemma biquadratic_factor_of_linear {R : Type*} [CommRing R] [Nontrivial R]
    {u v : R} {k q : R[X]} (hk_monic : k.Monic) (hk_deg : k.natDegree = 1)
    (hf : X ^ 4 + C u * X ^ 2 + C v = k * q) :
    ∃ g h : R[X], g.Monic ∧ h.Monic ∧ g.natDegree = 2 ∧ h.natDegree = 2 ∧
      X ^ 4 + C u * X ^ 2 + C v = g * h := by
  let α : R := -(k.coeff 0)
  have hk_eq : k = X - C α := by
    ext j
    rcases j with _ | _ | j
    · simp [α]
    · have h1 : k.coeff 1 = 1 := by
        rw [← hk_deg]; exact hk_monic.leadingCoeff
      simp [h1]
    · have hgt : k.natDegree < j + 2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      simp [coeff_X]
  have heval0 : (X ^ 4 + C u * X ^ 2 + C v).eval α = 0 := by
    rw [hf, eval_mul, hk_eq, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hroot : α ^ 4 + u * α ^ 2 + v = 0 := by
    simpa [eval_add, eval_mul, eval_pow, eval_X, eval_C] using heval0
  have hv : v = -(α ^ 2 * (u + α ^ 2)) := by
    linear_combination hroot
  refine ⟨X ^ 2 + C (-(α ^ 2)), X ^ 2 + C (u + α ^ 2),
    (monic_deg2_X2_add_C (-(α ^ 2))).1, (monic_deg2_X2_add_C (u + α ^ 2)).1,
    (monic_deg2_X2_add_C (-(α ^ 2))).2, (monic_deg2_X2_add_C (u + α ^ 2)).2, ?_⟩
  have hmul : (X ^ 2 + C (-(α ^ 2))) * (X ^ 2 + C (u + α ^ 2)) =
      X ^ 4 + C (-(α ^ 2) + (u + α ^ 2)) * X ^ 2 + C (-(α ^ 2) * (u + α ^ 2)) := by
    simp only [map_add, map_mul, map_neg]
    ring
  rw [hmul]
  have hu_eq : -(α ^ 2) + (u + α ^ 2) = u := by ring
  have hv_eq : -(α ^ 2) * (u + α ^ 2) = v := by
    rw [hv]; ring
  rw [hu_eq, hv_eq]

private theorem main_aux (p r : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (u v : ℤ)
    (hred : ¬ Irreducible (X ^ 4 + C (u : ZMod (p ^ r)) * X ^ 2 + C (v : ZMod (p ^ r)))) :
    ∃ g h : (ZMod (p ^ r))[X], g.Monic ∧ h.Monic ∧ g.natDegree = 2 ∧ h.natDegree = 2 ∧
      X ^ 4 + C (u : ZMod (p ^ r)) * X ^ 2 + C (v : ZMod (p ^ r)) = g * h := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (ZMod (p ^ r)) := nontrivial_zmod_pow hp hr
  set f : (ZMod (p ^ r))[X] := X ^ 4 + C (u : ZMod (p ^ r)) * X ^ 2 + C (v : ZMod (p ^ r))
  have ⟨hf_monic, hf_deg⟩ := biquadratic_monic_deg4 (u : ZMod (p ^ r)) (v : ZMod (p ^ r))
  have hrf_deg : (redPoly p r hr f).natDegree = 4 := by
    rw [redPoly_apply, hf_monic.natDegree_map, hf_deg]
  have hf_not_unit : ¬ IsUnit f := by
    intro hfu
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit (hfu.map (redPoly p r hr))
    omega
  rw [irreducible_iff] at hred
  push Not at hred
  obtain ⟨a, b, hfab, ha_nu, hb_nu⟩ := hred hf_not_unit
  have hrf_ne : redPoly p r hr f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hrf_deg
    omega
  have hrab : redPoly p r hr f = redPoly p r hr a * redPoly p r hr b := by
    rw [hfab, map_mul]
  have hra_ne : redPoly p r hr a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hrab
    exact hrf_ne hrab
  have hrb_ne : redPoly p r hr b ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hrab
    exact hrf_ne hrab
  have hdeg_sum : (redPoly p r hr a).natDegree + (redPoly p r hr b).natDegree = 4 := by
    rw [← Polynomial.natDegree_mul hra_ne hrb_ne, ← hrab, hrf_deg]
  have hra_pos : 1 ≤ (redPoly p r hr a).natDegree := by
    by_contra hle
    have h0 : (redPoly p r hr a).natDegree = 0 := by omega
    have hC : redPoly p r hr a = C ((redPoly p r hr a).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc_ne : (redPoly p r hr a).coeff 0 ≠ 0 := by
      intro hc0
      apply hra_ne
      rw [hC, hc0, map_zero]
    have hru : IsUnit (redPoly p r hr a) := by
      rw [hC]
      exact (isUnit_iff_ne_zero.mpr hc_ne).map C
    exact ha_nu ((isUnit_poly_iff hp hr a).mpr hru)
  have hrb_pos : 1 ≤ (redPoly p r hr b).natDegree := by
    by_contra hle
    have h0 : (redPoly p r hr b).natDegree = 0 := by omega
    have hC : redPoly p r hr b = C ((redPoly p r hr b).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc_ne : (redPoly p r hr b).coeff 0 ≠ 0 := by
      intro hc0
      apply hrb_ne
      rw [hC, hc0, map_zero]
    have hru : IsUnit (redPoly p r hr b) := by
      rw [hC]
      exact (isUnit_iff_ne_zero.mpr hc_ne).map C
    exact hb_nu ((isUnit_poly_iff hp hr b).mpr hru)
  obtain ⟨w, g, _, hg_monic, hg_deg, ha_eq⟩ := weierstrass_prep hp hr a hra_ne
  let h : (ZMod (p ^ r))[X] := w * b
  have hf_gh : f = g * h := by
    calc
      f = a * b := hfab
      _ = (w * g) * b := by rw [ha_eq]
      _ = g * (w * b) := by ring
  have hh_ne : h ≠ 0 := by
    intro hh0
    rw [hh0, mul_zero] at hf_gh
    exact hf_monic.ne_zero hf_gh
  have hlc_ne : g.leadingCoeff * h.leadingCoeff ≠ 0 := by
    rw [hg_monic.leadingCoeff, one_mul]
    exact Polynomial.leadingCoeff_ne_zero.mpr hh_ne
  have hh_monic : h.Monic := by
    have hlc := Polynomial.leadingCoeff_mul' hlc_ne
    rw [← hf_gh, hf_monic.leadingCoeff, hg_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hh_deg : g.natDegree + h.natDegree = 4 := by
    have hdeg := Polynomial.natDegree_mul' hlc_ne
    rw [← hf_gh, hf_deg] at hdeg
    exact hdeg.symm
  have hcases : g.natDegree = 1 ∨ g.natDegree = 2 ∨ g.natDegree = 3 := by omega
  rcases hcases with hd1 | hd2 | hd3
  · exact biquadratic_factor_of_linear hg_monic hd1 hf_gh
  · exact ⟨g, h, hg_monic, hh_monic, hd2, by omega, hf_gh⟩
  · have hhd1 : h.natDegree = 1 := by omega
    exact biquadratic_factor_of_linear hh_monic hhd1 (hf_gh.trans (mul_comm g h))

end RingHelpers

end Mo160858

theorem OMA.solution : type_of% @OMA.S_mo_160858.main :=
  Mo160858.main_aux
