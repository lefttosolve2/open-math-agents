import OMAStatements.S_oeis_a389476
import Mathlib

/-!
# Proof of Hanna's parity conjecture for A389476

Reduce modulo 2. Over `𝔽₂`, let `B = Σ_{n ∈ S} x^n` with `S = {3·2^m - 2, 4·2^m - 2}` (A027383);
`S = {1, 2} ∪ {2s + 2 : s ∈ S}` and Frobenius give `B = x + x² + x²B²`.
With `u = B/(1-B)` and `C = x - u²` one checks `u = (1+x)C`, hence `x = C + C² + C²x²`;
substituting `C` into `B = x + x² + x²B²` shows `y = B(C)` satisfies the same fixed-point equation,
and `d = y - x` satisfies `d = C²d²` (characteristic 2), so `d = 0`: `B(x - B²/(1-B)²) = x`.
Uniqueness: if `y` also satisfies the equation and `y - B = x^n e` with `e(0) ≠ 0`, then
`G_y - G_B = (u_B - u_y)²` is divisible by `x^{2n}`, so `B(G_y) - B(G_B)` is divisible by `x^{n+1}`,
while `(y - B)(G_y) = G_y^n e(G_y)` has nonzero coefficient at `x^n`; contradiction.
Hence `A mod 2 = B`, i.e. `a(n)` is odd iff `n ∈ A027383`.
-/

namespace OMA.A389476Proof

open PowerSeries
open Classical

abbrev R2 := PowerSeries (ZMod 2)

lemma two_eq_zero_R : (2 : R2) = 0 := by
  rw [← map_ofNat (C (R := ZMod 2)) 2]
  have : (OfNat.ofNat 2 : ZMod 2) = 0 := rfl
  rw [this, map_zero]

lemma sub_sq_char2 (a b : R2) : (a - b) ^ 2 = a ^ 2 - b ^ 2 := by
  linear_combination (b ^ 2 - a * b) * two_eq_zero_R

/-- Frobenius on power series over `ZMod 2`. -/
lemma sq_eq_expand (f : R2) : f ^ 2 = expand 2 two_ne_zero f := by
  ext n
  rw [coeff_expand, sq, coeff_mul_eq_coeff_trunc_mul_trunc f f (Nat.lt_succ_self n),
    ← Polynomial.coe_mul, ← sq, Polynomial.coeff_coe, ← ZMod.expand_card,
    Polynomial.coeff_expand two_pos]
  split_ifs with h
  · rw [coeff_trunc, if_pos (by omega)]
  · rfl

/-- The set A027383. -/
def inS (n : ℕ) : Prop := ∃ m : ℕ, n = 3 * 2 ^ m - 2 ∨ n = 4 * 2 ^ m - 2

lemma inS_iff (n : ℕ) : inS n ↔ n = 1 ∨ n = 2 ∨ ∃ s, inS s ∧ n = 2 * s + 2 := by
  constructor
  · rintro ⟨m, hm⟩
    cases m with
    | zero => rcases hm with h | h <;> simp at h <;> omega
    | succ k =>
      right; right
      have ht : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ] at hm
      rcases hm with h | h
      · exact ⟨3 * 2 ^ k - 2, ⟨k, Or.inl rfl⟩, by omega⟩
      · exact ⟨4 * 2 ^ k - 2, ⟨k, Or.inr rfl⟩, by omega⟩
  · rintro (h | h | ⟨s, ⟨m, hm⟩, rfl⟩)
    · exact ⟨0, Or.inl (by simp [h])⟩
    · exact ⟨0, Or.inr (by simp [h])⟩
    · have ht : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      refine ⟨m + 1, ?_⟩
      rw [pow_succ]
      rcases hm with h | h
      · left; omega
      · right; omega

lemma not_inS_zero : ¬ inS 0 := by
  rintro ⟨m, h | h⟩ <;> have := @Nat.one_le_two_pow m <;> omega

/-- The claimed reduction mod 2 of the generating function. -/
noncomputable def B : R2 := mk fun n => if inS n then 1 else 0

lemma coeff_B (n : ℕ) : coeff n B = if inS n then 1 else 0 := by
  simp [B]

lemma B_eq : B = X + X ^ 2 + X ^ 2 * B ^ 2 := by
  ext n
  rw [sq_eq_expand B, map_add, map_add, coeff_X, coeff_X_pow, coeff_X_pow_mul', coeff_B]
  rcases Nat.lt_or_ge n 3 with hn | hn
  · interval_cases n
    · simp [not_inS_zero]
    · have : inS 1 := (inS_iff 1).2 (Or.inl rfl)
      simp [this]
    · have : inS 2 := (inS_iff 2).2 (Or.inr (Or.inl rfl))
      simp [this, coeff_expand, coeff_B, not_inS_zero]
  · have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : 2 ≤ n := by omega
    simp only [h1, h2, h3, if_false, if_true, zero_add, coeff_expand]
    by_cases he : 2 ∣ n - 2
    · rw [if_pos he, coeff_B]
      have key : inS n ↔ inS ((n - 2) / 2) := by
        rw [inS_iff]
        constructor
        · rintro (h | h | ⟨s, hs, rfl⟩)
          · omega
          · omega
          · have : (2 * s + 2 - 2) / 2 = s := by omega
            rwa [this]
        · intro h
          exact Or.inr (Or.inr ⟨_, h, by omega⟩)
      by_cases h : inS n
      · rw [if_pos h, if_pos (key.1 h)]
      · rw [if_neg h, if_neg (fun h' => h (key.2 h'))]
    · rw [if_neg he]
      have : ¬ inS n := by
        rw [inS_iff]
        rintro (h | h | ⟨s, -, rfl⟩) <;> omega
      rw [if_neg this]


lemma B_constantCoeff : constantCoeff B = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_B, if_neg not_inS_zero]

/-- `G y = X - y^2/(1-y)^2`. -/
noncomputable def G (y : R2) : R2 := X - y ^ 2 * Ring.inverse ((1 - y) ^ 2)

lemma isUnit_one_sub {y : R2} (hy : constantCoeff y = 0) : IsUnit (1 - y) := by
  rw [isUnit_iff_constantCoeff]; simp [hy]

lemma G_eq {y : R2} : G y = X - (y * Ring.inverse (1 - y)) ^ 2 := by
  rw [G, mul_pow, Ring.inverse_pow]

lemma constantCoeff_G {y : R2} (hy : constantCoeff y = 0) : constantCoeff (G y) = 0 := by
  simp [G, hy]

lemma hasSubst_G {y : R2} (hy : constantCoeff y = 0) : HasSubst (G y) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_G hy)

lemma G_B_eq : X = G B + G B ^ 2 + G B ^ 2 * X ^ 2 := by
  have hB0 := B_constantCoeff
  have hrel : Ring.inverse (1 - B) * (1 - B) = 1 := Ring.inverse_mul_cancel _ (isUnit_one_sub hB0)
  rw [G_eq]
  set v := Ring.inverse (1 - B)
  set u := B * v with hu_def
  have hu : u * (1 - B) = B := by rw [hu_def, mul_assoc, hrel, mul_one]
  have hQ : (u - (1 + X) * (X - u ^ 2)) * (1 - B) ^ 2 = 0 := by
    linear_combination ((1 - B) + (1 + X) * (u * (1 - B) + B)) * hu + B_eq +
      (X * B + X ^ 2 * B) * two_eq_zero_R
  have hQ' : u = (1 + X) * (X - u ^ 2) := by
    have hne : (1 - B) ^ 2 ≠ 0 := pow_ne_zero _ (isUnit_one_sub hB0).ne_zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hQ).resolve_right hne)
  linear_combination (u + (1 + X) * (X - u ^ 2)) * hQ' + X * (X - u ^ 2) ^ 2 * two_eq_zero_R

lemma exists_X_pow_mul {d : R2} (hd : d ≠ 0) : ∃ n e, d = X ^ n * e ∧ constantCoeff e ≠ 0 :=
  ⟨_, _, X_pow_order_mul_divXPowOrder.symm, by rwa [Ne, constantCoeff_divXPowOrder_eq_zero_iff]⟩

lemma eq_zero_of_eq_sq_mul (d c : R2) (hc : constantCoeff c = 0) (h : d = c ^ 2 * d ^ 2) :
    d = 0 := by
  by_contra hd
  obtain ⟨c', rfl⟩ : X ∣ c := X_dvd_iff.mpr hc
  obtain ⟨n, e, rfl, he⟩ := exists_X_pow_mul hd
  have := congrArg (coeff n) h
  rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
    show (X * c') ^ 2 * (X ^ n * e) ^ 2 = X ^ (2 * n + 2) * (c' ^ 2 * e ^ 2) by ring,
    coeff_X_pow_mul', if_neg (by omega)] at this
  exact he this

lemma subst_eq_alg {c : R2} (hs : HasSubst c) (f : R2) : f.subst c = substAlgHom hs f := by
  rw [coe_substAlgHom]

lemma B_subst : B.subst (G B) = X := by
  have hs := hasSubst_G B_constantCoeff
  have hc0 : constantCoeff (G B) = 0 := constantCoeff_G B_constantCoeff
  have hy : B.subst (G B) = G B + G B ^ 2 + G B ^ 2 * (B.subst (G B)) ^ 2 := by
    have hB := congrArg (substAlgHom hs) B_eq
    simp only [map_add, map_mul, map_pow, substAlgHom_X] at hB
    rw [subst_eq_alg hs]
    conv_lhs => rw [hB]
  have hX := G_B_eq
  have : B.subst (G B) - X = G B ^ 2 * (B.subst (G B) - X) ^ 2 := by
    rw [sub_sq_char2]; linear_combination hy - hX
  exact sub_eq_zero.mp (eq_zero_of_eq_sq_mul _ _ hc0 this)

lemma constantCoeff_subst_of {g : R2} (hg : constantCoeff g = 0) (e : R2) :
    constantCoeff (e.subst g) = constantCoeff e := by
  have hs := HasSubst.of_constantCoeff_zero' hg
  rw [eq_X_pow_mul_shift_add_trunc 1 e, trunc_one_left, subst_eq_alg hs]
  simp only [map_add, map_mul, map_pow, substAlgHom_X, substAlgHom_coe, Polynomial.aeval_C]
  simp [hg]

lemma X_pow_dvd_subst_sub (f g h : R2) (hg : constantCoeff g = 0) (hh : constantCoeff h = 0)
    (N : ℕ) (hgh : X ^ N ∣ g - h) : X ^ N ∣ f.subst g - f.subst h := by
  have hsg := HasSubst.of_constantCoeff_zero' hg
  have hsh := HasSubst.of_constantCoeff_zero' hh
  rw [eq_X_pow_mul_shift_add_trunc N f, subst_eq_alg hsg, subst_eq_alg hsh]
  simp only [map_add, map_mul, map_pow, substAlgHom_X, substAlgHom_coe]
  set s := mk fun i => coeff (i + N) f
  set P := trunc N f
  have hP : g - h ∣ Polynomial.aeval g P - Polynomial.aeval h P := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map]
    exact Polynomial.sub_dvd_eval_sub _ _ _
  rw [show g ^ N * substAlgHom hsg s + Polynomial.aeval g P -
      (h ^ N * substAlgHom hsh s + Polynomial.aeval h P) =
      (g ^ N * substAlgHom hsg s - h ^ N * substAlgHom hsh s) +
        (Polynomial.aeval g P - Polynomial.aeval h P) by ring]
  refine dvd_add (dvd_sub ?_ ?_) (hgh.trans hP)
  · exact (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hg) N).mul_right _
  · exact (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hh) N).mul_right _

lemma uniq {y : R2} (hy0 : constantCoeff y = 0) (hy : y.subst (G y) = X) : y = B := by
  have hB0 := B_constantCoeff
  by_contra hne
  obtain ⟨n, e, hd, he⟩ := exists_X_pow_mul (sub_ne_zero.mpr hne)
  have hn : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    apply he
    have := congrArg constantCoeff hd
    simpa [hy0, hB0] using this.symm
  have hvy : Ring.inverse (1 - y) * (1 - y) = 1 := Ring.inverse_mul_cancel _ (isUnit_one_sub hy0)
  have hvB : Ring.inverse (1 - B) * (1 - B) = 1 := Ring.inverse_mul_cancel _ (isUnit_one_sub hB0)
  set vy := Ring.inverse (1 - y)
  set vB := Ring.inverse (1 - B)
  have hGdiff : G y - G B = (B * vB - y * vy) ^ 2 := by
    rw [G_eq, G_eq, sub_sq_char2]; ring
  have hu : y * vy - B * vB = (y - B) * (vy * vB) := by
    linear_combination (-(y * vy)) * hvB + (B * vB) * hvy
  have h1 : X ^ n ∣ B * vB - y * vy := by
    rw [← neg_sub, hu, hd, mul_assoc]
    exact (dvd_mul_right _ _).neg_right
  have h2 : X ^ (n + 1) ∣ G y - G B := by
    rw [hGdiff]
    exact (pow_dvd_pow X (by omega : n + 1 ≤ n * 2)).trans
      (by rw [pow_mul]; exact pow_dvd_pow_of_dvd h1 2)
  have h3 := X_pow_dvd_subst_sub B (G y) (G B) (constantCoeff_G hy0) (constantCoeff_G hB0) _ h2
  have hsy := hasSubst_G hy0
  have hyB : y = B + X ^ n * e := by rw [← hd]; ring
  have h4 : (X ^ n * e).subst (G y) = B.subst (G B) - B.subst (G y) := by
    have h' : (B + X ^ n * e).subst (G y) = X := by rw [← hyB]; exact hy
    rw [subst_add hsy] at h'
    rw [B_subst]
    linear_combination h'
  have h5 : X ^ (n + 1) ∣ (X ^ n * e).subst (G y) := by
    rw [h4, ← neg_sub]; exact dvd_neg.mpr h3
  obtain ⟨t, ht⟩ : X ∣ y * vy := X_dvd_iff.mpr (by simp [hy0])
  have hGy : G y = X * (1 - X * t ^ 2) := by rw [G_eq, ht]; ring
  have h6 : (X ^ n * e).subst (G y) = (G y) ^ n * e.subst (G y) := by
    rw [subst_eq_alg hsy, subst_eq_alg hsy, map_mul, map_pow, substAlgHom_X]
  rw [h6, X_pow_dvd_iff] at h5
  have h7 := h5 n (Nat.lt_succ_self n)
  nth_rewrite 1 [hGy] at h7
  rw [mul_pow, mul_assoc] at h7
  rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul,
    map_pow, constantCoeff_subst_of (constantCoeff_G hy0)] at h7
  simp at h7
  exact he h7

lemma map_ringInverse {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) {u : S}
    (hu : IsUnit u) : f (Ring.inverse u) = Ring.inverse (f u) := by
  have h1 : f (Ring.inverse u) * f u = 1 := by rw [← map_mul, Ring.inverse_mul_cancel _ hu, map_one]
  have hu' : IsUnit (f u) := hu.map f
  calc f (Ring.inverse u) = f (Ring.inverse u) * (f u * Ring.inverse (f u)) := by
        rw [Ring.mul_inverse_cancel _ hu', mul_one]
    _ = Ring.inverse (f u) := by rw [← mul_assoc, h1, one_mul]

end OMA.A389476Proof

open OMA.A389476Proof PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a389476.main := by
  intro A hA0 hA1 hsub n hn
  set h := Int.castRingHom (ZMod 2)
  set y : R2 := map h A with hy_def
  have hy0 : constantCoeff y = 0 := by
    rw [hy_def, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hA0, map_zero]
  have hGA : constantCoeff (X - A ^ 2 * Ring.inverse ((1 - A) ^ 2)) = 0 := by simp [hA0]
  have hsA := HasSubst.of_constantCoeff_zero' hGA
  have hunit : IsUnit ((1 - A) ^ 2) := by
    rw [isUnit_iff_constantCoeff]; simp [hA0]
  have hmapinv : map h (Ring.inverse ((1 - A) ^ 2)) = Ring.inverse ((1 - y) ^ 2) := by
    rw [map_ringInverse (map h) hunit, map_pow, map_sub, map_one]
  have hy : y.subst (G y) = X := by
    have := congrArg (map h) hsub
    have hm : map h (A.subst (X - A ^ 2 * Ring.inverse ((1 - A) ^ 2))) =
        (map h A).subst (map h (X - A ^ 2 * Ring.inverse ((1 - A) ^ 2))) := map_subst hsA A
    rw [hm] at this
    simpa [G, map_sub, map_mul, map_pow, map_X, hmapinv, hy_def] using this
  have hyB := uniq hy0 hy
  have hc : coeff n y = ((coeff n A : ℤ) : ZMod 2) := by
    rw [hy_def, coeff_map]; rfl
  rw [← ZMod.intCast_eq_one_iff_odd, ← hc, hyB, coeff_B]
  by_cases hS : inS n
  · rw [if_pos hS]; exact ⟨fun _ => hS, fun _ => rfl⟩
  · rw [if_neg hS]
    exact ⟨fun h01 => absurd h01 (by decide), fun h' => absurd h' hS⟩
