import OMAStatements.S_oeis_a156554
import Mathlib

namespace A156554
open Finset

def U (p L : ℕ) : Finset ℕ := (range L).filter (fun i => ¬ p ∣ i)
def P (p a b : ℕ) : ℤ := ∏ i ∈ U p (p * b), ((p * a : ℤ) - (i : ℤ))
def T (n k : ℕ) : ℕ := (Nat.choose (2 * n) (n - k)) ^ 2 * Nat.choose (2 * n + k - 1) k

lemma filter_dvd_range {p : ℕ} (hp : 0 < p) (m : ℕ) :
    (range (p * m)).filter (p ∣ ·) = (range m).image (p * ·) := by
  ext k
  simp only [mem_filter, mem_range, mem_image]
  exact ⟨fun ⟨hk, c, h⟩ => ⟨c, lt_of_mul_lt_mul_left (h ▸ hk) (Nat.zero_le p), h.symm⟩,
    fun ⟨c, hc, h⟩ => ⟨h ▸ Nat.mul_lt_mul_of_pos_left hc hp, h ▸ dvd_mul_right p c⟩⟩

lemma prod_range_mul_split {M : Type*} [CommMonoid M] {p : ℕ} (hp : 0 < p) (m : ℕ) (f : ℕ → M) :
    ∏ k ∈ range (p * m), f k = (∏ k ∈ U p (p * m), f k) * ∏ c ∈ range m, f (p * c) := by
  rw [← prod_filter_mul_prod_filter_not (range (p * m)) (p ∣ ·), mul_comm,
    filter_dvd_range hp, prod_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h)]
  rfl

lemma prod_U_blocks {M : Type*} [CommMonoid M] {p q : ℕ} (hpq : p ∣ q) (f : ℕ → M) (t : ℕ) :
    ∏ i ∈ U p (t * q), f i = ∏ h ∈ range t, ∏ u ∈ U p q, f (h * q + u) := by
  induction t with
  | zero => simp [U]
  | succ t ih =>
    rw [prod_range_succ, ← ih]
    simp only [U, prod_filter, add_one_mul, prod_range_add]
    congr 1
    exact prod_congr rfl fun x _ => by simp only [Nat.dvd_add_right (dvd_mul_of_dvd_right hpq t)]

lemma zmod_inv_eq {n : ℕ} {a b : ZMod n} (h : a * b = 1) : a⁻¹ = b := by
  have h1 := congrArg (a⁻¹ * ·) h
  rw [← mul_assoc, mul_comm a⁻¹, ZMod.mul_inv_of_unit a (isUnit_iff_exists_inv.mpr ⟨b, h⟩),
    one_mul, mul_one] at h1
  exact h1.symm

lemma mul_inv_zmod {p : ℕ} (hp : p.Prime) {m u : ℕ} (hu : ¬ p ∣ u) :
    (u : ZMod (p ^ m)) * (u : ZMod (p ^ m))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime u (p ^ m)).mpr
    ((hp.coprime_iff_not_dvd.mpr hu).symm.pow_right m))

lemma cancel_zmod {p : ℕ} (hp : p.Prime) {m c : ℕ} (hc : ¬ p ∣ c) {x : ZMod (p ^ m)}
    (h : (c : ZMod (p ^ m)) * x = 0) : x = 0 := by
  have h1 := congrArg ((c : ZMod (p ^ m))⁻¹ * ·) h
  rwa [← mul_assoc, mul_comm _ (c : ZMod (p ^ m)), mul_inv_zmod hp hc, one_mul, mul_zero] at h1

lemma cast_inv_zmod {p : ℕ} (hp : p.Prime) {k m u : ℕ} (hkm : k ≤ m) (hu : ¬ p ∣ u) :
    ZMod.castHom (pow_dvd_pow p hkm) (ZMod (p ^ k)) ((u : ZMod (p ^ m))⁻¹) =
      (u : ZMod (p ^ k))⁻¹ :=
  (zmod_inv_eq (by
    rw [← map_natCast (ZMod.castHom (pow_dvd_pow p hkm) (ZMod (p ^ k))), ← map_mul,
      mul_inv_zmod hp hu, map_one])).symm

lemma pow_mul_zero {p k m : ℕ} (hp : p.Prime) (hkm : k ≤ m) {x : ZMod (p ^ m)}
    (h : ZMod.castHom (pow_dvd_pow p hkm) (ZMod (p ^ k)) x = 0) :
    (p : ZMod (p ^ m)) ^ (m - k) * x = 0 := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x] at h ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨r, hr⟩ := h
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hr]
  exact ⟨r, by rw [← mul_assoc, mul_comm (p ^ (m - k)), ← pow_add, Nat.add_sub_of_le hkm]⟩

lemma sum_inv_sq_zero {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (s : ℕ) :
    ∑ u ∈ U p (p ^ (s + 1)), ((u : ZMod (p ^ (s + 1)))⁻¹) ^ 2 = 0 := by
  let q := p ^ (s + 1)
  have : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hp3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hU : ∑ u ∈ U p q, ((u : ZMod q)⁻¹) ^ 2 = ∑ x : (ZMod q)ˣ, (x : ZMod q) ^ 2 := by
    symm
    refine sum_bij (fun (x : (ZMod q)ˣ) _ => (x⁻¹ : (ZMod q)ˣ).val.val) ?_ ?_ ?_ ?_
    · intro x _
      refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), fun hd => ?_⟩
      have hcop : Nat.Coprime (x⁻¹ : (ZMod q)ˣ).val.val q :=
        (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact (x⁻¹).isUnit)
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_pow_self p (Nat.succ_ne_zero s)))
    · intro x _ y _ h
      exact inv_injective (Units.ext (by rw [← ZMod.natCast_zmod_val (x⁻¹ : (ZMod q)ˣ).val,
        ← ZMod.natCast_zmod_val (y⁻¹ : (ZMod q)ˣ).val, h]))
    · intro u hu
      have hu' : Nat.Coprime u q := (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hu).2).symm.pow_right _
      refine ⟨(ZMod.unitOfCoprime u hu')⁻¹, mem_univ _, ?_⟩
      simp only [inv_inv, ZMod.coe_unitOfCoprime]
      exact ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hu).1)
    · intro x _
      rw [ZMod.natCast_zmod_val, zmod_inv_eq (b := (x : ZMod q)) (Units.inv_mul x)]
  rw [hU]
  let c : (ZMod q)ˣ := ZMod.unitOfCoprime 2 ((hp.coprime_iff_not_dvd.mpr hp2).symm.pow_right _)
  have hmul : (c : ZMod q) ^ 2 * ∑ x : (ZMod q)ˣ, (x : ZMod q) ^ 2 =
      ∑ x : (ZMod q)ˣ, (x : ZMod q) ^ 2 := by
    rw [mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft c) _ _ (fun x => by simp [mul_pow])
  apply cancel_zmod hp hp3
  have h3 : ((3 : ℕ) : ZMod q) = (c : ZMod q) ^ 2 - 1 := by simp [c]; ring
  rw [h3]
  linear_combination hmul

lemma pow_mul_sum_inv_zero {p s k m j : ℕ} (hp : p.Prime) (hkm : k ≤ m)
    (h : ∑ u ∈ U p (p ^ (s + 1)), ((u : ZMod (p ^ k))⁻¹) ^ j = 0) :
    (p : ZMod (p ^ m)) ^ (m - k) * ∑ u ∈ U p (p ^ (s + 1)), ((u : ZMod (p ^ m))⁻¹) ^ j = 0 :=
  pow_mul_zero hp hkm (by
    rw [map_sum]
    exact (sum_congr rfl fun u hu => by
      rw [map_pow, cast_inv_zmod hp hkm (mem_filter.mp hu).2]).trans h)

lemma sum_inv_zero {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (s : ℕ) :
    ∑ u ∈ U p (p ^ (s + 1)), (u : ZMod (p ^ (2 * (s + 1))))⁻¹ = 0 := by
  let q := p ^ (s + 1)
  let R := ZMod (p ^ (2 * (s + 1)))
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hpq : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero s)
  have hq2 : ((p : R) ^ (s + 1)) ^ 2 = 0 := by
    rw [← pow_mul, mul_comm (s + 1) 2, ← Nat.cast_pow]; exact ZMod.natCast_self _
  have hS2 : (p : R) ^ (s + 1) * ∑ u ∈ U p q, ((u : R)⁻¹) ^ 2 = 0 := by
    simpa only [show 2 * (s + 1) - (s + 1) = s + 1 by omega] using
      pow_mul_sum_inv_zero hp (m := 2 * (s + 1)) (by omega) (sum_inv_sq_zero hp h5 s)
  have hmem : ∀ u ∈ U p q, q - u ∈ U p q := fun u hu => by
    obtain ⟨hlt, hnd⟩ := mem_filter.mp hu
    rw [mem_range] at hlt
    have hu0 : u ≠ 0 := by rintro rfl; exact hnd (dvd_zero p)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), fun hd =>
      hnd ((Nat.dvd_add_right hd).mp (by rw [Nat.sub_add_cancel (le_of_lt hlt)]; exact hpq))⟩
  have hrefl : ∑ u ∈ U p q, (u : R)⁻¹ = ∑ u ∈ U p q, ((q - u : ℕ) : R)⁻¹ :=
    (sum_nbij' (q - ·) (q - ·) hmem hmem
      (fun u hu => by have := mem_range.mp (mem_filter.mp hu).1; omega)
      (fun u hu => by have := mem_range.mp (mem_filter.mp hu).1; omega)
      (fun _ _ => rfl)).symm
  have hneg : ∑ u ∈ U p q, ((q - u : ℕ) : R)⁻¹ =
      -∑ u ∈ U p q, (u : R)⁻¹ - (p : R) ^ (s + 1) * ∑ u ∈ U p q, ((u : R)⁻¹) ^ 2 := by
    rw [mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun u hu => zmod_inv_eq ?_
    have hlt := mem_range.mp (mem_filter.mp hu).1
    have hu1 := mul_inv_zmod hp (m := 2 * (s + 1)) (mem_filter.mp hu).2
    rw [Nat.cast_sub (le_of_lt hlt), Nat.cast_pow]
    linear_combination (1 + (p : R) ^ (s + 1) * (u : R)⁻¹) * hu1 - ((u : R)⁻¹) ^ 2 * hq2
  apply cancel_zmod hp hp2
  push_cast; linear_combination hrefl + hneg - hS2

lemma prod_expand_cube {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → R) {x : R} (hx : x ^ 3 = 0) :
    2 * ∏ i ∈ s, (1 - x * a i) =
      2 - 2 * x * (∑ i ∈ s, a i) + x ^ 2 * ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [prod_insert hb, sum_insert hb, sum_insert hb, mul_left_comm, ih]
    linear_combination -(a b * ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2)) * hx

lemma P_sub_dvd {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (g A t : ℕ) :
    ((p : ℤ) ^ (3 * (g + 1))) ∣ P p (A * p ^ g) (t * p ^ g) - P p (t * p ^ g) (t * p ^ g) := by
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  let q := p ^ (g + 1)
  let R := ZMod (p ^ (3 * (g + 1)))
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hpq : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero g)
  have hshift : ∀ B : R, ∏ u ∈ U p q, ((u : R) + B * (p : R) ^ (g + 1)) = ∏ u ∈ U p q, (u : R) := by
    intro B
    let x : R := -B * (p : R) ^ (g + 1)
    have hx3 : x ^ 3 = 0 := by
      simp only [x, mul_pow, ← pow_mul, mul_comm (g + 1) 3, ← Nat.cast_pow]
      rw [ZMod.natCast_self, mul_zero]
    let S1 : R := ∑ u ∈ U p q, (u : R)⁻¹
    let S2 : R := ∑ u ∈ U p q, ((u : R)⁻¹) ^ 2
    have hS1 : (p : R) ^ (g + 1) * S1 = 0 := by
      simpa only [S1, pow_one, show 3 * (g + 1) - 2 * (g + 1) = g + 1 by omega] using
        pow_mul_sum_inv_zero hp (k := 2 * (g + 1)) (m := 3 * (g + 1)) (j := 1) (by omega)
          (by simpa using sum_inv_zero hp h5 g)
    have hS2 : (p : R) ^ (2 * (g + 1)) * S2 = 0 := by
      simpa only [S2, show 3 * (g + 1) - (g + 1) = 2 * (g + 1) by omega] using
        pow_mul_sum_inv_zero hp (k := g + 1) (m := 3 * (g + 1)) (by omega) (sum_inv_sq_zero hp h5 g)
    have hxS1 : x * S1 = 0 := by simp only [x]; rw [mul_assoc, hS1, mul_zero]
    have hx2S2 : x ^ 2 * S2 = 0 := by
      have : x ^ 2 = (-B) ^ 2 * (p : R) ^ (2 * (g + 1)) := by
        simp only [x, mul_pow, ← pow_mul, mul_comm (g + 1) 2]
      rw [this, mul_assoc, hS2, mul_zero]
    have h1 : ∏ u ∈ U p q, (1 - x * (u : R)⁻¹) = 1 :=
      sub_eq_zero.mp (cancel_zmod hp hp2 (m := 3 * (g + 1)) (by
        rw [Nat.cast_ofNat]
        linear_combination prod_expand_cube (U p q) (fun u => (u : R)⁻¹) hx3 -
          2 * hxS1 + (x * S1) * hxS1 - hx2S2))
    calc ∏ u ∈ U p q, ((u : R) + B * (p : R) ^ (g + 1))
        = (∏ u ∈ U p q, (u : R)) * ∏ u ∈ U p q, (1 - x * (u : R)⁻¹) := by
          rw [← prod_mul_distrib]
          refine prod_congr rfl fun u hu => ?_
          have hinv := mul_inv_zmod hp (m := 3 * (g + 1)) (mem_filter.mp hu).2
          dsimp only [x]; linear_combination -(B * (p : R) ^ (g + 1)) * hinv
      _ = ∏ u ∈ U p q, (u : R) := by rw [h1, mul_one]
  have hP : ∀ a : ℕ, (P p (a * p ^ g) (t * p ^ g) : R) =
      ((-1 : R) ^ (U p q).card * ∏ u ∈ U p q, (u : R)) ^ t := fun a => by
    unfold P
    rw [show p * (t * p ^ g) = t * q by dsimp only [q]; ring, Int.cast_prod, prod_U_blocks hpq]
    trans ∏ _h ∈ range t, ((-1 : R) ^ (U p q).card * ∏ u ∈ U p q, (u : R))
    · refine prod_congr rfl fun h _ => ?_
      rw [← hshift ((h : R) - (a : R)), ← prod_const, ← prod_mul_distrib]
      exact prod_congr rfl fun u _ => by dsimp only [q, R]; push_cast; ring
    · rw [prod_const, card_range]
  rw [hP A, hP t]

lemma factorial_mul_choose_eq_prod (a k : ℕ) :
    (k.factorial : ℤ) * (a.choose k : ℤ) = ∏ i ∈ range k, ((a : ℤ) - (i : ℤ)) := by
  rcases le_or_gt k a with h | h
  · have h1 := congrArg (Nat.cast (R := ℤ))
      ((Nat.descFactorial_eq_factorial_mul_choose a k).symm.trans (Nat.descFactorial_eq_prod_range a k))
    rw [Nat.cast_mul, Nat.cast_prod] at h1
    exact h1.trans (prod_congr rfl fun i hi =>
      Nat.cast_sub (le_trans (le_of_lt (mem_range.mp hi)) h))
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, mul_zero]
    exact (prod_eq_zero (mem_range.mpr h) (sub_self _)).symm

lemma choose_mul_P {p : ℕ} (hp : 0 < p) (a b : ℕ) :
    ((p * a).choose (p * b) : ℤ) * P p b b = (a.choose b : ℤ) * P p a b := by
  have split : ∀ x : ℕ, ((p * b).factorial : ℤ) * ((p * x).choose (p * b) : ℤ) =
      P p x b * ((p : ℤ) ^ b * ((b.factorial : ℤ) * (x.choose b : ℤ))) := fun x => by
    rw [factorial_mul_choose_eq_prod, prod_range_mul_split hp b]
    refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => by push_cast; ring) ?_
    rw [factorial_mul_choose_eq_prod, show (p : ℤ) ^ b = ∏ _c ∈ range b, (p : ℤ) by simp,
      ← prod_mul_distrib]
    exact prod_congr rfl fun c _ => by push_cast; ring
  have ha := split a
  have hb := split b
  rw [Nat.choose_self, Nat.choose_self, Nat.cast_one, mul_one, mul_one] at hb
  apply mul_left_cancel₀ (show ((p * b).factorial : ℤ) ≠ 0 by positivity)
  linear_combination P p b b * ha - ((a.choose b : ℤ) * P p a b) * hb

lemma choose_pred_mul_P {p : ℕ} (hp : 0 < p) (a b : ℕ) (ha : 1 ≤ a) (hb : b ≤ a) :
    ((p * a - 1).choose (p * b) : ℤ) * P p b b = ((a - 1).choose b : ℤ) * P p a b := by
  have h1 := congrArg (Nat.cast (R := ℤ)) (Nat.choose_mul_succ_eq (p * a - 1) (p * b))
  have h2 := congrArg (Nat.cast (R := ℤ)) (Nat.choose_mul_succ_eq (a - 1) b)
  rw [show p * a - 1 + 1 = p * a by have := Nat.mul_pos hp ha; omega] at h1
  rw [show a - 1 + 1 = a by omega] at h2
  push_cast [Nat.cast_sub (Nat.mul_le_mul_left p hb), Nat.cast_sub hb] at h1 h2
  apply mul_left_cancel₀ (show ((p : ℤ) * (a : ℤ)) ≠ 0 by positivity)
  linear_combination P p b b * h1 + ((p : ℤ) * ((a : ℤ) - b)) * choose_mul_P hp a b -
    ((p : ℤ) * P p a b) * h2

lemma pdvd {p : ℕ} (hp : p.Prime) {s t u y w Z : ℕ} (hu : ¬ p ∣ u) (hZ : p ^ (s + t) ∣ Z)
    (h : p ^ s * u * y = Z * w) : p ^ t ∣ y :=
  ((hp.coprime_iff_not_dvd.mpr hu).pow_left t).dvd_of_dvd_mul_left
    ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos s)).mp
      (by rw [← pow_add, ← mul_assoc, h]; exact Dvd.dvd.mul_right hZ w))

lemma T_dvd {p : ℕ} (hp : p.Prime) (m e s u : ℕ) (hu : ¬ p ∣ u) (hs : s ≤ e)
    (hk : p ^ s * u ≤ m * p ^ e) :
    p ^ (3 * (e - s)) ∣ T (m * p ^ e) (p ^ s * u) := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · simp
  let M := m * p ^ e
  have hpe : p ^ e = p ^ s * p ^ (e - s) := by rw [← pow_add, Nat.add_sub_of_le hs]
  have hps : 0 < p ^ s := pow_pos hp.pos s
  have hule : u ≤ m * p ^ (e - s) :=
    Nat.le_of_mul_le_mul_left (hk.trans_eq (by rw [hpe]; ring)) hps
  have hMk : M - p ^ s * u = p ^ s * (m * p ^ (e - s) - u) := by
    dsimp only [M]; rw [mul_tsub]; congr 1; rw [hpe]; ring
  have hu' : ¬ p ∣ m * p ^ (e - s) - u := fun h => hu <| by
    simpa [Nat.sub_sub_self hule] using Nat.dvd_sub (Dvd.dvd.mul_left (dvd_pow_self p (Nat.sub_ne_zero_of_lt hlt)) m) h
  have hMkpos : 1 ≤ M - p ^ s * u := hMk ▸ Nat.mul_pos hps (Nat.pos_of_ne_zero (fun h => hu' (h ▸ dvd_zero p)))
  have hZ : p ^ (s + (e - s)) ∣ 2 * M := by
    rw [Nat.add_sub_of_le hs]; exact Dvd.dvd.mul_left (dvd_mul_left _ _) 2
  have hC1 : p ^ (e - s) ∣ (2 * M).choose (M - p ^ s * u) := by
    have key := Nat.add_one_mul_choose_eq (2 * M - 1) (M - p ^ s * u - 1)
    rw [show 2 * M - 1 + 1 = 2 * M by omega, show M - p ^ s * u - 1 + 1 = M - p ^ s * u by omega] at key
    exact pdvd hp hu' hZ (by rw [key, hMk]; ring)
  have hC2 : p ^ (e - s) ∣ (2 * M + p ^ s * u - 1).choose (p ^ s * u) := by
    have key := Nat.choose_succ_right_eq (2 * M + p ^ s * u - 1) (p ^ s * u - 1)
    have hku : 1 ≤ p ^ s * u := Nat.mul_pos hps (Nat.pos_of_ne_zero (fun h => hu (h ▸ dvd_zero p)))
    rw [show p ^ s * u - 1 + 1 = p ^ s * u by omega,
      show 2 * M + p ^ s * u - 1 - (p ^ s * u - 1) = 2 * M by omega] at key
    exact pdvd hp hu hZ (by rw [mul_comm (p ^ s * u), key, mul_comm])
  rw [show p ^ (3 * (e - s)) = (p ^ (e - s)) ^ 2 * p ^ (e - s) by ring]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hC1 2) hC2

lemma term_dvd {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (m e l : ℕ) (hm : 1 ≤ m) (hl : l ≤ m * p ^ e) :
    ((p : ℤ) ^ (3 * (e + 1))) ∣ (T (p * (m * p ^ e)) (p * l) : ℤ) - (T (m * p ^ e) l : ℤ) := by
  obtain ⟨g, c, hlc, hg, hgc⟩ : ∃ g c, l = p ^ g * c ∧ g ≤ e ∧ (g = e ∨ ¬ p ∣ c) := by
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · exact ⟨e, 0, by simp, le_rfl, Or.inl rfl⟩
    · obtain ⟨v, c, hc, hlc⟩ := Nat.exists_eq_pow_mul_and_not_dvd hl0.ne' p hp.ne_one
      rcases le_or_gt v e with hv | hv
      · exact ⟨v, c, hlc, hv, Or.inr hc⟩
      · exact ⟨e, p ^ (v - e) * c, by rw [hlc, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hv)],
          le_rfl, Or.inl rfl⟩
  let M := m * p ^ e
  have hMpos : 0 < M := Nat.mul_pos hm (pow_pos hp.pos e)
  let D1 := P p (M - l) (M - l)
  let N1 := P p (2 * M) (M - l)
  let D2 := P p l l
  let N2 := P p (2 * M + l) l
  have hT : (T (p * M) (p * l) : ℤ) * (D1 ^ 2 * D2) = (T M l : ℤ) * (N1 ^ 2 * N2) := by
    calc (T (p * M) (p * l) : ℤ) * (D1 ^ 2 * D2)
        = (((p * (2 * M)).choose (p * (M - l)) : ℤ) * D1) ^ 2 *
            (((p * (2 * M + l) - 1).choose (p * l) : ℤ) * D2) := by
          unfold T
          rw [show 2 * (p * M) + p * l - 1 = p * (2 * M + l) - 1 by congr 1; ring,
            show 2 * (p * M) = p * (2 * M) by ring, (mul_tsub p M l).symm]
          push_cast; ring
      _ = (((2 * M).choose (M - l) : ℤ) * N1) ^ 2 * (((2 * M + l - 1).choose l : ℤ) * N2) := by
          rw [choose_mul_P hp.pos (2 * M) (M - l), choose_pred_mul_P hp.pos (2 * M + l) l (by omega) (by omega)]
      _ = (T M l : ℤ) * (N1 ^ 2 * N2) := by unfold T; push_cast; ring
  have hM' : M = m * p ^ (e - g) * p ^ g := by
    dsimp only [M]; rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hg]
  have hN1 : ((p : ℤ) ^ (3 * (g + 1))) ∣ N1 - D1 := by
    change ((p : ℤ) ^ (3 * (g + 1))) ∣ P p (2 * M) (M - l) - P p (M - l) (M - l)
    rw [show 2 * M = (2 * m * p ^ (e - g)) * p ^ g by rw [hM']; ring,
      show M - l = (m * p ^ (e - g) - c) * p ^ g by rw [tsub_mul, hM', hlc]; congr 1; ring]
    exact P_sub_dvd hp h5 g _ _
  have hN2 : ((p : ℤ) ^ (3 * (g + 1))) ∣ N2 - D2 := by
    change ((p : ℤ) ^ (3 * (g + 1))) ∣ P p (2 * M + l) l - P p l l
    rw [show 2 * M + l = (2 * m * p ^ (e - g) + c) * p ^ g by rw [hM', hlc]; ring,
      show l = c * p ^ g by rw [hlc]; ring]
    exact P_sub_dvd hp h5 g _ _
  have hND : ((p : ℤ) ^ (3 * (g + 1))) ∣ N1 ^ 2 * N2 - D1 ^ 2 * D2 := by
    rw [show N1 ^ 2 * N2 - D1 ^ 2 * D2 = (N1 - D1) * ((N1 + D1) * N2) + D1 ^ 2 * (N2 - D2) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hN1 _) (dvd_mul_of_dvd_right hN2 _)
  have hTv : ((p : ℤ) ^ (3 * (e - g))) ∣ (T M l : ℤ) := by
    rcases hgc with rfl | hc
    · simp
    · exact_mod_cast (hlc ▸ T_dvd hp m e g c hc hg (hlc ▸ hl))
  have hmul : ((p : ℤ) ^ (3 * (e + 1))) ∣ ((T (p * M) (p * l) : ℤ) - (T M l : ℤ)) * (D1 ^ 2 * D2) := by
    rw [show ((T (p * M) (p * l) : ℤ) - (T M l : ℤ)) * (D1 ^ 2 * D2) =
      (T M l : ℤ) * (N1 ^ 2 * N2 - D1 ^ 2 * D2) by linear_combination hT,
      show 3 * (e + 1) = 3 * (e - g) + 3 * (g + 1) by omega, pow_add]
    exact mul_dvd_mul hTv hND
  have hcop : ∀ b, IsCoprime ((p : ℤ) ^ (3 * (e + 1))) (P p b b) := fun b =>
    IsCoprime.prod_right fun i hi =>
      ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr fun hd =>
        (mem_filter.mp hi).2 (Int.natCast_dvd_natCast.mp
          (by simpa [sub_sub_cancel] using dvd_sub (dvd_mul_right (p : ℤ) (b : ℤ)) hd))).pow_left
  exact ((hcop _).pow_right.mul_right (hcop _)).dvd_of_dvd_mul_right hmul

theorem final : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    ((p : ℤ) ^ (3 * k)) ∣ (OMA.S_oeis_a156554.a (n * p ^ k) -
      OMA.S_oeis_a156554.a (n * p ^ (k - 1))) := by
  intro p hp h5 n k hn hk
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 1 := ⟨k - 1, by omega⟩
  let M := n * p ^ e
  have hM : n * p ^ (e + 1) = p * M := by dsimp only [M]; ring
  rw [Nat.add_sub_cancel, hM]
  have ha : ∀ N, OMA.S_oeis_a156554.a N = ∑ j ∈ range (N + 1), (T N j : ℤ) := fun N => by
    unfold OMA.S_oeis_a156554.a T; push_cast; rfl
  have hsplit : ∑ j ∈ range (p * M + 1), (T (p * M) j : ℤ) =
      ∑ l ∈ range (M + 1), (T (p * M) (p * l) : ℤ) +
      ∑ j ∈ (range (p * M + 1)).filter (fun j => ¬ p ∣ j), (T (p * M) j : ℤ) := by
    rw [← sum_filter_add_sum_filter_not (range (p * M + 1)) (p ∣ ·)]
    congr 1
    rw [range_add_one, filter_insert, if_pos (dvd_mul_right p M), filter_dvd_range hp.pos,
      ← image_insert, ← range_add_one, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
  rw [ha, ha, hsplit, add_sub_right_comm, ← sum_sub_distrib]
  refine dvd_add (dvd_sum fun l hl => term_dvd hp h5 n e l hn (Nat.lt_succ_iff.mp (mem_range.mp hl)))
    (dvd_sum fun j hj => ?_)
  obtain ⟨hjl, hpj⟩ := mem_filter.mp hj
  have h := T_dvd hp n (e + 1) 0 j hpj (Nat.zero_le _)
    (by rw [pow_zero, one_mul, hM]; exact Nat.lt_succ_iff.mp (mem_range.mp hjl))
  rw [pow_zero, one_mul, Nat.sub_zero, hM] at h
  exact_mod_cast h

end A156554

theorem OMA.solution : type_of% @OMA.S_oeis_a156554.main := A156554.final
