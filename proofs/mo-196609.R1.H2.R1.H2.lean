import OMAReductions.R_mo_196609_R1_H2_R1
import Mathlib

namespace OMAResearch.MO196609Finite

private def plusStep (r : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  ((2 * r ^ 2 + 1) * z.1 + 2 * r * z.2,
    2 * r * (r ^ 2 + 1) * z.1 + (2 * r ^ 2 + 1) * z.2)

private def plusBack (r : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  ((2 * r ^ 2 + 1) * z.1 - 2 * r * z.2,
    (2 * r ^ 2 + 1) * z.2 - 2 * r * (r ^ 2 + 1) * z.1)

private def plusNorm (r : ℤ) (z : ℤ × ℤ) : Prop :=
  z.2 ^ 2 = (r ^ 2 + 1) * z.1 ^ 2 + r ^ 2 - 3

private def plusSeed (r : ℤ) (z : ℤ × ℤ) : Prop :=
  |z.1| < r ∧ 0 < z.2 ∧ plusNorm r z ∧ Odd z.1 ∧ z.2 % 4 = 0

private theorem square_parameter {r : ℤ} (hr : 3 ≤ r) : 9 ≤ r ^ 2 := by
  have H := (sq_le_sq₀ (by norm_num : (0 : ℤ) ≤ 3) (by omega : 0 ≤ r)).2 hr
  norm_num at H
  exact H

private theorem plus_back_y_pos {r x y : ℤ} (hr : 3 ≤ r) (hx : 0 ≤ x) (hy : 0 < y)
    (hn : plusNorm r (x, y)) : 0 < (plusBack r (x, y)).2 := by
  have hA := square_parameter hr
  have hr₀ : 0 < r := by omega
  change y ^ 2 = (r ^ 2 + 1) * x ^ 2 + r ^ 2 - 3 at hn
  have hsq : ((2 * r ^ 2 + 1) * y) ^ 2 - (2 * r * (r ^ 2 + 1) * x) ^ 2 =
      y ^ 2 + 4 * r ^ 2 * (r ^ 2 + 1) * (r ^ 2 - 3) := by
    calc
      _ = (2 * r ^ 2 + 1) ^ 2 * y ^ 2 - (2 * r * (r ^ 2 + 1)) ^ 2 * x ^ 2 := by ring
      _ = _ := by rw [hn]; ring
  have hpos : 0 < 4 * r ^ 2 * (r ^ 2 + 1) * (r ^ 2 - 3) := by
    exact mul_pos (by positivity) (by omega)
  have h := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * r * (r ^ 2 + 1) * x)
      (by positivity : 0 ≤ (2 * r ^ 2 + 1) * y)).1 (by linarith only [hsq, hpos, sq_nonneg y])
  exact sub_pos.mpr h

private theorem first_pos {r : ℤ} (hr : 3 ≤ r) {z : ℤ × ℤ} (hz : plusSeed r z) :
    0 < (plusStep r z).1 ∧ 0 < (plusStep r z).2 := by
  obtain ⟨x, y⟩ := z
  obtain ⟨hxsmall, hy, hn, _, _⟩ := hz
  change |x| < r at hxsmall
  change 0 < y at hy
  have hr₀ : 0 < r := by omega
  by_cases hx : 0 ≤ x
  · simp only [plusStep]
    constructor <;> positivity
  have hneg : 0 < -x := by omega
  have hy' : 0 < (plusBack r (-x, y)).2 := plus_back_y_pos hr hneg.le hy (by simpa [plusNorm] using hn)
  have hA := square_parameter hr
  have hxr : -x < r := by simpa [abs_of_neg (by omega : x < 0)] using hxsmall
  change y ^ 2 = (r ^ 2 + 1) * x ^ 2 + r ^ 2 - 3 at hn
  have hCompare : (2 * r ^ 2 + 1) * (-x) < 2 * r * y :=
    (sq_lt_sq₀ (by positivity) (by positivity)).1 (by
      have H : (2 * r * y) ^ 2 - ((2 * r ^ 2 + 1) * (-x)) ^ 2 =
          4 * r ^ 2 * (r ^ 2 - 3) - x ^ 2 := by
        calc
          _ = 4 * r ^ 2 * y ^ 2 - (2 * r ^ 2 + 1) ^ 2 * x ^ 2 := by ring
          _ = _ := by rw [hn]; ring
      have hsmallSq := (sq_lt_sq₀ hneg.le hr₀.le).2 hxr
      nlinarith only [H, hsmallSq, hA, mul_nonneg (sq_nonneg r) (show 0 ≤ r ^ 2 - 9 by omega)])
  simp only [plusBack] at hy'
  simp only [plusStep]
  constructor
  · linarith only [hCompare]
  · linarith only [hy']

private def exceptionalSeeds : List (ℤ × ℤ × ℤ) :=
  [(17, 1, 7), (43, 3, 7), (99, 1, 41), (191, 3, 31), (237, 17, 7),
    (313, 5, 31), (577, 1, 239), (599, 43, 7), (717, 5, 71), (999, 7, 71),
    (1395, 17, 41), (1633, 3, 265), (1787, 7, 127), (2293, 9, 127),
    (3301, 237, 7), (3363, 1, 1393), (3593, 9, 199), (4387, 11, 199)]

private def seedEquation (p q d : ℤ) : Prop :=
  p ^ 2 + q ^ 2 - d ^ 2 - 2 * p * q * d = 3

private theorem upper_from_unit {p q : ℤ} (h : seedEquation p q 1) (hpq : q < p) :
    p = q + 2 := by
  have h1 : (p - q) ^ 2 = 4 := by
    unfold seedEquation at h
    nlinarith only [h]
  have h2 : (p - q - 2) * (p - q + 2) = 0 := by nlinarith only [h1]
  rcases mul_eq_zero.mp h2 with H | H <;> omega

private def mixedR (e q d : ℤ) : ℤ :=
  2 * (d + 2 * e * q) * q + e

private def mixedD (e q d : ℤ) : ℤ :=
  d + 2 * e * q

set_option maxRecDepth 12000 in
private theorem certificate_unit :
    ∀ (i : Fin 14) (j : Fin 12),
      let e : ℤ := i.val
      let q : ℤ := j.val
      0 < e → 0 < q → Odd e → Odd q → (e = q + 2 ∨ q = e + 2) →
      mixedR e q 1 < 6000 → (mixedR e q 1, q, mixedD e q 1) ∈ exceptionalSeeds := by
  decide

set_option maxRecDepth 12000 in
private theorem certificate_closed :
    ∀ i : Fin exceptionalSeeds.length,
      let (p, q, d) := exceptionalSeeds.get i
      ((2 * d * p - q < 6000) → (2 * d * p - q, p, d) ∈ exceptionalSeeds) ∧
      ((mixedR p q d < 6000) → (mixedR p q d, q, mixedD p q d) ∈ exceptionalSeeds) ∧
      ((mixedR q p d < 6000) → (mixedR q p d, p, mixedD q p d) ∈ exceptionalSeeds) := by
  decide

private theorem certificate_unit_of_bound {e q : ℤ} (he : 0 < e) (hq : 0 < q)
    (heo : Odd e) (hqo : Odd q) (hgap : e = q + 2 ∨ q = e + 2) (hr : mixedR e q 1 < 6000) :
    (mixedR e q 1, q, mixedD e q 1) ∈ exceptionalSeeds := by
  have hqSmall : q < 12 := by
    by_contra! H
    have hq13 : 13 ≤ q := by obtain ⟨k, hk⟩ := hqo; omega
    have he11 : 11 ≤ e := by omega
    have hD : 287 ≤ mixedD e q 1 := by
      unfold mixedD
      nlinarith only [he11, hq13, mul_nonneg (show 0 ≤ e - 11 by omega) (show 0 ≤ q - 13 by omega)]
    have hR : 7473 ≤ mixedR e q 1 := by
      change 7473 ≤ 2 * mixedD e q 1 * q + e
      nlinarith only [hD, hq13, he11,
        mul_nonneg (show 0 ≤ mixedD e q 1 - 287 by omega) (show 0 ≤ q - 13 by omega)]
    omega
  have heSmall : e < 14 := by omega
  let i : Fin 14 := ⟨e.toNat, by omega⟩
  let j : Fin 12 := ⟨q.toNat, by omega⟩
  have hi : (i.val : ℤ) = e := by dsimp [i]; omega
  have hj : (j.val : ℤ) = q := by dsimp [j]; omega
  have H := certificate_unit i j
  dsimp only at H
  rw [hi, hj] at H
  exact H he hq heo hqo hgap hr

private theorem exception_operations {p q d : ℤ} (h : (p, q, d) ∈ exceptionalSeeds) :
    ((2 * d * p - q < 6000) → (2 * d * p - q, p, d) ∈ exceptionalSeeds) ∧
    ((mixedR p q d < 6000) → (mixedR p q d, q, mixedD p q d) ∈ exceptionalSeeds) ∧
    ((mixedR q p d < 6000) → (mixedR q p d, p, mixedD q p d) ∈ exceptionalSeeds) := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
  have H := certificate_closed i
  rw [hi] at H
  exact H

private theorem seed_flip_smaller {p q d : ℤ} (hq : 0 < q) (hpq : q < p) (hd : 0 < d)
    (heq : seedEquation p q d) : 2 * d * q - p < q := by
  unfold seedEquation at heq
  have hprod : (2 * d * q - p - q) * (p - q) = -2 * (d - 1) * q ^ 2 - d ^ 2 - 3 := by
    nlinarith only [heq]
  by_contra! H
  have hd1 : 0 ≤ d - 1 := by omega
  have hs : 0 ≤ 2 * (d - 1) * q ^ 2 := by positivity
  nlinarith only [hprod, hs, sq_nonneg d,
    mul_nonneg (show 0 ≤ 2 * d * q - p - q by omega) (sub_nonneg.mpr hpq.le)]

private theorem signed_seed_descent (n : ℕ) :
    ∀ p q d : ℤ, p.natAbs = n → 0 < q → q < p → p < 6000 → 0 < d →
      Odd p → Odd q → Odd d → seedEquation p q d →
      (d = 1 ∧ p = q + 2) ∨ (p, q, d) ∈ exceptionalSeeds := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p q d hpn hq hpq hp hd hpo hqo hdo heq
    by_cases hunit : d = 1
    · subst d
      exact Or.inl ⟨rfl, upper_from_unit heq hpq⟩
    apply Or.inr
    let e := p - 2 * d * q
    have heo : Odd e := by
      obtain ⟨k, hk⟩ := hpo
      exact ⟨k - d * q, by dsimp [e]; linarith only [hk]⟩
    have he' : -e < q := by
      dsimp [e]
      have H := seed_flip_smaller hq hpq hd heq
      omega
    have heq₀ : e ≠ 0 := by
      obtain ⟨k, hk⟩ := heo
      omega
    by_cases hneg : e < 0
    · have hEq : seedEquation q (-e) d := by
        unfold seedEquation at heq ⊢
        dsimp [e]
        nlinarith only [heq]
      have hlt : q.natAbs < n := by omega
      have H := ih q.natAbs hlt q (-e) d rfl (by omega) he' (by omega) hd hqo heo.neg hdo hEq
      rcases H with ⟨hd₁, _⟩ | H
      · exact (hunit hd₁).elim
      · have ht : 2 * d * q - (-e) < 6000 := by dsimp [e]; omega
        have H' := (exception_operations H).1 ht
        have hpEq : 2 * d * q - (-e) = p := by dsimp [e]; ring
        rw [hpEq] at H'
        exact H'
    have he : 0 < e := by omega
    have heSmall : e < p := by
      dsimp [e]
      have h : 0 < 2 * d * q := by positivity
      omega
    let d₀ := d - 2 * e * q
    have hD₀Eq : d * d₀ = e ^ 2 + q ^ 2 - 3 := by
      unfold seedEquation at heq
      dsimp [d₀, e]
      nlinarith only [heq]
    have heqNotBoth : e ≠ 1 ∨ q ≠ 1 := by
      by_contra! H
      obtain ⟨he1, hq1⟩ := H
      have hMain : d * (d - 2 * e * q) = e ^ 2 + q ^ 2 - 3 := hD₀Eq
      rw [he1, hq1] at hMain
      have hresult : d = 1 := by
        have hs : (d - 1) ^ 2 = 0 := by nlinarith only [hMain]
        have hs' : d - 1 = 0 := by simpa using hs
        omega
      exact hunit hresult
    have heoq : 3 ≤ e ∨ 3 ≤ q := by
      obtain ⟨i, hi⟩ := heo
      obtain ⟨j, hj⟩ := hqo
      omega
    have hSum : 3 < e ^ 2 + q ^ 2 := by
      rcases heoq with he3 | hq3
      · nlinarith only [mul_nonneg (show 0 ≤ e - 3 by omega) (show 0 ≤ e + 3 by omega), sq_nonneg q]
      · nlinarith only [mul_nonneg (show 0 ≤ q - 3 by omega) (show 0 ≤ q + 3 by omega), sq_nonneg e]
    have hd₀ : 0 < d₀ := by
      by_contra! H
      nlinarith only [hD₀Eq, hSum, mul_nonpos_of_nonneg_of_nonpos hd.le H]
    have hd₀o : Odd d₀ := by
      obtain ⟨k, hk⟩ := hdo
      exact ⟨k - e * q, by dsimp [d₀]; linarith only [hk]⟩
    have hEq : seedEquation e q d₀ := by
      unfold seedEquation at heq ⊢
      dsimp [d₀, e]
      nlinarith only [heq]
    have hmR : mixedR e q d₀ = p := by dsimp [mixedR, d₀, e]; ring
    have hmD : mixedD e q d₀ = d := by dsimp [mixedD, d₀]; ring
    have hmBound : mixedR e q d₀ < 6000 := hmR ▸ hp
    have hOut : (mixedR e q d₀, q, mixedD e q d₀) ∈ exceptionalSeeds := by
      have hne : e ≠ q := by
        intro eq
        have hEq' := hEq
        unfold seedEquation at hEq'
        rw [eq] at hEq'
        have hs : 0 ≤ 2 * (d₀ - 1) * q ^ 2 := by
          exact mul_nonneg (by omega) (sq_nonneg q)
        nlinarith only [hEq', hs, sq_nonneg d₀]
      rcases lt_or_gt_of_ne hne with H | H
      · have hlt : q.natAbs < n := by omega
        have hEq' : seedEquation q e d₀ := by unfold seedEquation at hEq ⊢; nlinarith only [hEq]
        have h := ih q.natAbs hlt q e d₀ rfl he H (by omega) hd₀ hqo heo hd₀o hEq'
        rcases h with ⟨hdUnit, hgap⟩ | h
        · rw [hdUnit] at hmBound ⊢
          exact certificate_unit_of_bound he hq heo hqo (Or.inr hgap) hmBound
        · exact (exception_operations h).2.2 hmBound
      · have hlt : e.natAbs < n := by omega
        have h := ih e.natAbs hlt e q d₀ rfl hq H (by omega) hd₀ heo hqo hd₀o hEq
        rcases h with ⟨hdUnit, hgap⟩ | h
        · rw [hdUnit] at hmBound ⊢
          exact certificate_unit_of_bound he hq heo hqo (Or.inl hgap) hmBound
        · exact (exception_operations h).2.1 hmBound
    rwa [hmR, hmD] at hOut

theorem positive_seed_classification {r q y : ℤ} (hq : 0 < q) (hqr : q < r) (hr : r < 6000)
    (hy : 0 < y) (hro : Odd r) (hqo : Odd q) (hym : y % 4 = 0)
    (hn : y ^ 2 = (r ^ 2 + 1) * q ^ 2 + r ^ 2 - 3) :
    (q = r - 2 ∧ y = (r - 1) ^ 2) ∨ (r, q, y - r * q) ∈ exceptionalSeeds := by
  let d := y - r * q
  have hr₀ : 0 < r := by omega
  have hD : 0 < d := by
    by_contra! H
    have hD₂ : y ^ 2 ≤ (r * q) ^ 2 := (sq_le_sq₀ hy.le (mul_nonneg hr₀.le hq.le)).2 (by dsimp [d] at H; omega)
    have hr₂ : 4 ≤ r ^ 2 := (sq_le_sq₀ (by norm_num : (0 : ℤ) ≤ 2) hr₀.le).2 (by omega)
    nlinarith only [hn, hD₂, hr₂, sq_nonneg q]
  have hdOdd : Odd d := by
    obtain ⟨i, hi⟩ := hro
    obtain ⟨j, hj⟩ := hqo
    have hy' : y = 4 * (y / 4) := by omega
    refine ⟨2 * (y / 4) - 2 * i * j - i - j - 1, ?_⟩
    dsimp [d]
    calc
      y - r * q = 4 * (y / 4) - (2 * i + 1) * (2 * j + 1) := by rw [hi, hj]; omega
      _ = _ := by ring
  have hN : seedEquation r q d := by
    unfold seedEquation
    dsimp [d]
    nlinarith only [hn]
  rcases signed_seed_descent r.natAbs r q d rfl hq hqr hr hD hro hqo hdOdd hN with ⟨hd, gap⟩ | H
  · left
    have hqR : q = r - 2 := by omega
    refine ⟨hqR, ?_⟩
    change y - r * q = 1 at hd
    rw [hqR] at hd
    nlinarith only [hd]
  · exact Or.inr H

private theorem seed_coordinate_bound {r : ℤ} (hr : 3 ≤ r) {z : ℤ × ℤ} (hz : plusSeed r z) :
    r * |z.1| + 1 ≤ z.2 := by
  have hr₀ : 0 < r := by omega
  have hn := hz.2.2.1
  change z.2 ^ 2 = (r ^ 2 + 1) * z.1 ^ 2 + r ^ 2 - 3 at hn
  have hy : 0 < z.2 := hz.2.1
  have hA := square_parameter hr
  have hCmp : (r * |z.1|) ^ 2 < z.2 ^ 2 := by
    rw [mul_pow, sq_abs]
    nlinarith only [hn, hA, sq_nonneg z.1]
  have H := (sq_lt_sq₀ (mul_nonneg hr₀.le (abs_nonneg _)) hy.le).mp hCmp
  omega

private theorem strong_plus_growth {r : ℤ} (hr : 3 ≤ r) {z : ℤ × ℤ} (hz : plusSeed r z) (j : ℕ) :
    r * (2 * r ^ 2) ^ j ≤ ((plusStep r)^[j + 1] z).1 ∧ 0 < ((plusStep r)^[j + 1] z).2 := by
  have hr₀ : 0 < r := by omega
  induction j with
  | zero =>
    obtain ⟨_, hy⟩ := first_pos hr hz
    apply And.intro _ hy
    change r * (2 * r ^ 2) ^ 0 ≤ (plusStep r z).1
    rw [pow_zero, mul_one]
    have hBound := seed_coordinate_bound hr hz
    have hB : |z.1| < r := hz.1
    simp only [plusStep]
    have hTerm := mul_le_mul_of_nonneg_left hBound (by positivity : 0 ≤ 2 * r)
    have hMin := neg_abs_le z.1
    have hTerm' := mul_le_mul_of_nonneg_left hMin (by positivity : 0 ≤ 2 * r ^ 2 + 1)
    nlinarith only [hTerm, hTerm', hB]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    set w := (plusStep r)^[j + 1] z
    have hx : 0 < w.1 := lt_of_lt_of_le (by positivity) ih.1
    change r * (2 * r ^ 2) ^ (j + 1) ≤ (plusStep r w).1 ∧ 0 < (plusStep r w).2
    constructor
    · have hstep : (2 * r ^ 2) * w.1 ≤ (plusStep r w).1 := by
        simp only [plusStep]
        nlinarith only [hx, mul_nonneg (show 0 ≤ 2 * r by omega) ih.2.le]
      calc
        _ = (2 * r ^ 2) * (r * (2 * r ^ 2) ^ j) := by rw [pow_succ]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left ih.1 (by positivity)).trans hstep
    · simp only [plusStep]
      have hy : 0 < w.2 := ih.2
      exact add_pos (by positivity) (by positivity)

private theorem exponent_condition_mono {r₀ r : ℤ} (hr₀ : 0 ≤ r₀) (hr : r₀ ≤ r)
    {m : ℕ} (hm : 2 ≤ m) (hc : 44 ^ m * 40 ^ (m - 1) ≤ 17 ^ (m - 1) * r₀ ^ (2 * m - 4)) :
    (44 * r ^ 2) ^ m * 40 ^ (m - 1) ≤ (17 * r ^ 4) ^ (m - 1) := by
  have hr' : 0 ≤ r := hr₀.trans hr
  have hPow := pow_le_pow_left₀ hr₀ hr (2 * m - 4)
  have hExp : 2 * m - 4 + 2 * m = 4 * (m - 1) := by omega
  calc
    _ = (44 ^ m * 40 ^ (m - 1)) * r ^ (2 * m) := by rw [mul_pow, pow_mul]; ring
    _ ≤ (17 ^ (m - 1) * r₀ ^ (2 * m - 4)) * r ^ (2 * m) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (17 ^ (m - 1) * r ^ (2 * m - 4)) * r ^ (2 * m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by positivity)) (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add, hExp, mul_pow, pow_mul]

private theorem regular_index_bound {r r₀ : ℤ} (hr₀ : 11 ≤ r₀) (hr : r₀ ≤ r)
    {m m₀ k : ℕ} {seed : ℤ × ℤ} (hz : plusSeed r seed)
    (hm : 2 ≤ m₀) (hK : 4 * m₀ ≤ 2 * k + 2)
    (hA : 44 ^ m₀ * 40 ^ (m₀ - 1) ≤ (17 : ℤ) ^ (m₀ - 1) * r₀ ^ (2 * m₀ - 4))
    (hB : (174 : ℤ) ^ m₀ ≤ 2 ^ k * r₀ ^ (2 * k + 2 - 4 * m₀))
    (hMin : ∀ i : ℕ, 2 ≤ i → i < m → (17 * r ^ 4) ^ (i - 1) < (44 * r ^ 2) ^ i * 40 ^ (i - 1))
    {j : ℕ} (hj : r * ((plusStep r)^[j] seed).1 < (174 * r ^ 4) ^ m) : j ≤ k := by
  have hr' : 0 < r := by omega
  have hr₀' : 0 ≤ r₀ := by omega
  have hr11 : 11 ≤ r := by omega
  have hm' : m ≤ m₀ := by
    by_contra! h
    exact (not_lt_of_ge (exponent_condition_mono hr₀' hr hm hA)) (hMin _ hm h)
  cases j with
  | zero => omega
  | succ j =>
    by_contra! H
    have hj' : k ≤ j := by omega
    have hBase : 1 ≤ 174 * r ^ 4 := by
      have hPow := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 1) (show 1 ≤ r by omega) 4
      norm_num at hPow
      linarith only [hPow]
    have hGrowthBase : 1 ≤ 2 * r ^ 2 := by
      have hPow : 1 ≤ r ^ 2 := by
        simpa only [one_pow] using
          (sq_le_sq₀ (by norm_num : (0 : ℤ) ≤ 1) hr'.le).2 (show 1 ≤ r by omega)
      linarith only [hPow]
    have hPowK := pow_le_pow_right₀ hGrowthBase hj'
    have hGrowth := (strong_plus_growth (by omega : 3 ≤ r) hz j).1
    have hPowR := pow_le_pow_left₀ hr₀' hr (2 * k + 2 - 4 * m₀)
    have hExp : (2 * k + 2 - 4 * m₀) + 4 * m₀ = 2 * k + 2 := by omega
    have hUpper : (174 * r ^ 4) ^ m₀ ≤ r ^ 2 * (2 * r ^ 2) ^ k := by
      calc
        _ = 174 ^ m₀ * r ^ (4 * m₀) := by rw [mul_pow, pow_mul]
        _ ≤ (2 ^ k * r₀ ^ (2 * k + 2 - 4 * m₀)) * r ^ (4 * m₀) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
        _ ≤ (2 ^ k * r ^ (2 * k + 2 - 4 * m₀)) * r ^ (4 * m₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowR (by positivity)) (by positivity)
        _ = _ := by
          rw [mul_assoc, ← pow_add, hExp, pow_add, pow_mul, mul_pow]
          ring
    have hContra : (174 * r ^ 4) ^ m ≤ r * ((plusStep r)^[j + 1] seed).1 := by
      calc
        _ ≤ (174 * r ^ 4) ^ m₀ := pow_le_pow_right₀ hBase hm'
        _ ≤ r ^ 2 * (2 * r ^ 2) ^ k := hUpper
        _ ≤ r ^ 2 * (2 * r ^ 2) ^ j := mul_le_mul_of_nonneg_left hPowK (by positivity)
        _ = r * (r * (2 * r ^ 2) ^ j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hGrowth hr'.le
    exact not_lt_of_ge hContra hj

private theorem plus_preserves_odd {r : ℤ} {z : ℤ × ℤ} (hz : Odd z.1) :
    Odd (plusStep r z).1 := by
  obtain ⟨k, hk⟩ := hz
  refine ⟨r ^ 2 * z.1 + r * z.2 + k, ?_⟩
  simp only [plusStep]
  nlinarith only [hk]

private theorem plus_iterate_odd {r : ℤ} {z : ℤ × ℤ} (hz : Odd z.1) (j : ℕ) :
    Odd ((plusStep r)^[j] z).1 := by
  induction j with
  | zero => exact hz
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact plus_preserves_odd ih

private theorem no_large_of_seed_bound {r x : ℤ} (hr : 3 ≤ r) (hx : |x| ≤ 4 * r ^ 3) :
    (x ^ 2 + 1) / 2 ≤ 64 * ((r ^ 2 + 1) / 2) ^ 3 := by
  have hSq := (sq_le_sq₀ (abs_nonneg x) (by positivity : (0 : ℤ) ≤ 4 * r ^ 3)).2 hx
  rw [sq_abs] at hSq
  have hA : 0 ≤ r ^ 2 := sq_nonneg _
  let b := (r ^ 2 + 1) / 2
  have hb : r ^ 2 ≤ 2 * b := by dsimp [b]; omega
  have hB := pow_le_pow_left₀ hA hb 3
  have hB' : r ^ 6 ≤ 8 * b ^ 3 := by
    calc
      _ = (r ^ 2) ^ 3 := by ring
      _ ≤ (2 * b) ^ 3 := hB
      _ = _ := by ring
  have hSq' : x ^ 2 ≤ 16 * r ^ 6 := hSq.trans (by ring_nf; exact le_rfl)
  change (x ^ 2 + 1) / 2 ≤ 64 * b ^ 3
  omega

private theorem seed_zero_below_cutoff {r : ℤ} (hr : 3 ≤ r) {z : ℤ × ℤ} (hz : plusSeed r z) :
    (z.1 ^ 2 + 1) / 2 ≤ 64 * ((r ^ 2 + 1) / 2) ^ 3 := by
  have hAbs : |z.1| < r := hz.1
  have hP : r ≤ 4 * r ^ 3 := by
    have hA := square_parameter hr
    nlinarith only [mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ r ^ 2 - 1 by omega), hr]
  exact no_large_of_seed_bound hr (hAbs.le.trans hP)

private theorem regular_seed_first_below_cutoff {r : ℤ} (hr : 11 ≤ r) (s : Bool) :
    let x := (plusStep r ((if s then r - 2 else 2 - r), (r - 1) ^ 2)).1
    (x ^ 2 + 1) / 2 ≤ 64 * ((r ^ 2 + 1) / 2) ^ 3 := by
  apply no_large_of_seed_bound (by omega)
  have hR : 0 ≤ r := by omega
  have hR₂ : 121 ≤ r ^ 2 := (sq_le_sq₀ (by norm_num : (0 : ℤ) ≤ 11) hR).2 hr
  cases s
  · simp only [Bool.false_eq_true, if_false, plusStep]
    have hEq : (2 * r ^ 2 + 1) * (2 - r) + 2 * r * (r - 1) ^ 2 = r + 2 := by ring
    rw [hEq, abs_of_nonneg (by omega)]
    nlinarith only [mul_nonneg hR (show 0 ≤ r ^ 2 - 1 by omega), hr]
  · simp only [if_true, plusStep]
    have hNonneg : 0 ≤ (2 * r ^ 2 + 1) * (r - 2) + 2 * r * (r - 1) ^ 2 :=
      add_nonneg (mul_nonneg (by positivity) (by omega)) (by positivity)
    rw [abs_of_nonneg hNonneg]
    nlinarith only [mul_nonneg hR (show 0 ≤ 8 * r - 3 by omega)]

private def maxIndex (r : ℤ) : ℕ :=
  if 687 ≤ r then 6 else
  if 85 ≤ r then 9 else
  if 43 ≤ r then 12 else
  if 31 ≤ r then 15 else
  if 25 ≤ r then 17 else
  if 21 ≤ r then 20 else
  if 19 ≤ r then 23 else
  if 17 ≤ r then 28 else
  if 15 ≤ r then 34 else
  if 13 ≤ r then 53 else
  153

private theorem index_le_maxIndex {r : ℤ} (hr : 11 ≤ r) {m j : ℕ} {seed : ℤ × ℤ}
    (hz : plusSeed r seed)
    (hMin : ∀ i : ℕ, 2 ≤ i → i < m → (17 * r ^ 4) ^ (i - 1) < (44 * r ^ 2) ^ i * 40 ^ (i - 1))
    (hj : r * ((plusStep r)^[j] seed).1 < (174 * r ^ 4) ^ m) :
    j ≤ maxIndex r := by
  by_cases h687 : 687 ≤ r
  · have H := regular_index_bound (r₀ := 687) (m₀ := 3) (k := 6)
      (by norm_num) h687 hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) hMin hj
    simpa only [maxIndex, h687, if_false, if_true] using H
  by_cases h85 : 85 ≤ r
  · have H := regular_index_bound (r₀ := 85) (m₀ := 4) (k := 9)
      (by norm_num) h85 hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) hMin hj
    simpa only [maxIndex, h687, h85, if_false, if_true] using H
  by_cases h43 : 43 ≤ r
  · have H := regular_index_bound (r₀ := 43) (m₀ := 5) (k := 12)
      (by norm_num) h43 hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) hMin hj
    simpa only [maxIndex, h687, h85, h43, if_false, if_true] using H
  by_cases h31 : 31 ≤ r
  · have H := regular_index_bound (r₀ := 31) (m₀ := 6) (k := 15)
      (by norm_num) h31 hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) hMin hj
    simpa only [maxIndex, h687, h85, h43, h31, if_false, if_true] using H
  by_cases h25 : 25 ≤ r
  · have H := regular_index_bound (r₀ := 25) (m₀ := 7) (k := 17)
      (by norm_num) h25 hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) hMin hj
    simpa only [maxIndex, h687, h85, h43, h31, h25, if_false, if_true] using H
  by_cases h21 : 21 ≤ r
  · have H := regular_index_bound (r₀ := 21) (m₀ := 8) (k := 20)
      (by norm_num) h21 hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) hMin hj
    simpa only [maxIndex, h687, h85, h43, h31, h25, h21, if_false, if_true] using H
  by_cases h19 : 19 ≤ r
  · have H := regular_index_bound (r₀ := 19) (m₀ := 9) (k := 23)
      (by norm_num) h19 hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) hMin hj
    simpa only [maxIndex, h687, h85, h43, h31, h25, h21, h19, if_false, if_true] using H
  by_cases h17 : 17 ≤ r
  · have H := regular_index_bound (r₀ := 17) (m₀ := 11) (k := 28)
      (by norm_num) h17 hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) hMin hj
    simpa only [maxIndex, h687, h85, h43, h31, h25, h21, h19, h17, if_false, if_true] using H
  by_cases h15 : 15 ≤ r
  · have H := regular_index_bound (r₀ := 15) (m₀ := 13) (k := 34)
      (by norm_num) h15 hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) hMin hj
    simpa only [maxIndex, h687, h85, h43, h31, h25, h21, h19, h17, h15, if_false, if_true] using H
  by_cases h13 : 13 ≤ r
  · have H := regular_index_bound (r₀ := 13) (m₀ := 20) (k := 53)
      (by norm_num) h13 hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) hMin hj
    simpa only [maxIndex, h687, h85, h43, h31, h25, h21, h19, h17, h15, h13, if_false, if_true] using H
  have H := regular_index_bound (r₀ := 11) (m₀ := 57) (k := 153)
    (by norm_num) hr hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) hMin hj
  simpa only [maxIndex, h687, h85, h43, h31, h25, h21, h19, h17, h15, h13, if_false] using H

private theorem maxIndex_eq_6 {r : ℤ} (hr : 687 ≤ r) (_hu : r < 6000) : maxIndex r = 6 := by
  simp only [maxIndex, hr, if_true]

private theorem maxIndex_eq_9 {r : ℤ} (hr : 85 ≤ r) (hu : r < 687) : maxIndex r = 9 := by
  have h687 : ¬ 687 ≤ r := by omega
  simp only [maxIndex, h687, hr, if_false, if_true]

private theorem maxIndex_eq_12 {r : ℤ} (hr : 43 ≤ r) (hu : r < 85) : maxIndex r = 12 := by
  have h687 : ¬ 687 ≤ r := by omega
  have h85 : ¬ 85 ≤ r := by omega
  simp only [maxIndex, h687, h85, hr, if_false, if_true]

private theorem maxIndex_eq_15 {r : ℤ} (hr : 31 ≤ r) (hu : r < 43) : maxIndex r = 15 := by
  have h687 : ¬ 687 ≤ r := by omega
  have h85 : ¬ 85 ≤ r := by omega
  have h43 : ¬ 43 ≤ r := by omega
  simp only [maxIndex, h687, h85, h43, hr, if_false, if_true]

private theorem maxIndex_eq_17 {r : ℤ} (hr : 25 ≤ r) (hu : r < 31) : maxIndex r = 17 := by
  have h687 : ¬ 687 ≤ r := by omega
  have h85 : ¬ 85 ≤ r := by omega
  have h43 : ¬ 43 ≤ r := by omega
  have h31 : ¬ 31 ≤ r := by omega
  simp only [maxIndex, h687, h85, h43, h31, hr, if_false, if_true]

private theorem maxIndex_eq_20 {r : ℤ} (hr : 21 ≤ r) (hu : r < 25) : maxIndex r = 20 := by
  have h687 : ¬ 687 ≤ r := by omega
  have h85 : ¬ 85 ≤ r := by omega
  have h43 : ¬ 43 ≤ r := by omega
  have h31 : ¬ 31 ≤ r := by omega
  have h25 : ¬ 25 ≤ r := by omega
  simp only [maxIndex, h687, h85, h43, h31, h25, hr, if_false, if_true]

private theorem maxIndex_eq_23 {r : ℤ} (hr : 19 ≤ r) (hu : r < 21) : maxIndex r = 23 := by
  have h687 : ¬ 687 ≤ r := by omega
  have h85 : ¬ 85 ≤ r := by omega
  have h43 : ¬ 43 ≤ r := by omega
  have h31 : ¬ 31 ≤ r := by omega
  have h25 : ¬ 25 ≤ r := by omega
  have h21 : ¬ 21 ≤ r := by omega
  simp only [maxIndex, h687, h85, h43, h31, h25, h21, hr, if_false, if_true]

private theorem maxIndex_eq_28 {r : ℤ} (hr : 17 ≤ r) (hu : r < 19) : maxIndex r = 28 := by
  have h687 : ¬ 687 ≤ r := by omega
  have h85 : ¬ 85 ≤ r := by omega
  have h43 : ¬ 43 ≤ r := by omega
  have h31 : ¬ 31 ≤ r := by omega
  have h25 : ¬ 25 ≤ r := by omega
  have h21 : ¬ 21 ≤ r := by omega
  have h19 : ¬ 19 ≤ r := by omega
  simp only [maxIndex, h687, h85, h43, h31, h25, h21, h19, hr, if_false, if_true]

private theorem maxIndex_eq_34 {r : ℤ} (hr : 15 ≤ r) (hu : r < 17) : maxIndex r = 34 := by
  have h687 : ¬ 687 ≤ r := by omega
  have h85 : ¬ 85 ≤ r := by omega
  have h43 : ¬ 43 ≤ r := by omega
  have h31 : ¬ 31 ≤ r := by omega
  have h25 : ¬ 25 ≤ r := by omega
  have h21 : ¬ 21 ≤ r := by omega
  have h19 : ¬ 19 ≤ r := by omega
  have h17 : ¬ 17 ≤ r := by omega
  simp only [maxIndex, h687, h85, h43, h31, h25, h21, h19, h17, hr, if_false, if_true]

private theorem maxIndex_eq_53 {r : ℤ} (hr : 13 ≤ r) (hu : r < 15) : maxIndex r = 53 := by
  have h687 : ¬ 687 ≤ r := by omega
  have h85 : ¬ 85 ≤ r := by omega
  have h43 : ¬ 43 ≤ r := by omega
  have h31 : ¬ 31 ≤ r := by omega
  have h25 : ¬ 25 ≤ r := by omega
  have h21 : ¬ 21 ≤ r := by omega
  have h19 : ¬ 19 ≤ r := by omega
  have h17 : ¬ 17 ≤ r := by omega
  have h15 : ¬ 15 ≤ r := by omega
  simp only [maxIndex, h687, h85, h43, h31, h25, h21, h19, h17, h15, hr, if_false, if_true]

private theorem maxIndex_eq_153 {r : ℤ} (hr : 11 ≤ r) (hu : r < 13) : maxIndex r = 153 := by
  have h687 : ¬ 687 ≤ r := by omega
  have h85 : ¬ 85 ≤ r := by omega
  have h43 : ¬ 43 ≤ r := by omega
  have h31 : ¬ 31 ≤ r := by omega
  have h25 : ¬ 25 ≤ r := by omega
  have h21 : ¬ 21 ≤ r := by omega
  have h19 : ¬ 19 ≤ r := by omega
  have h17 : ¬ 17 ≤ r := by omega
  have h15 : ¬ 15 ≤ r := by omega
  have h13 : ¬ 13 ≤ r := by omega
  simp only [maxIndex, h687, h85, h43, h31, h25, h21, h19, h17, h15, h13, if_false]

private def replayStep {R : Type*} [Ring R] (r : R) (z : R × R) : R × R :=
  ((2 * r ^ 2 + 1) * z.1 + 2 * r * z.2,
    2 * r * (r ^ 2 + 1) * z.1 + (2 * r ^ 2 + 1) * z.2)

private theorem replayStep_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (r : R) (z : R × R) :
    Prod.map f f (replayStep r z) = replayStep (f r) (Prod.map f f z) := by
  obtain ⟨x, y⟩ := z
  simp [Prod.map, replayStep, map_ofNat]

private theorem replayIterate_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (r : R)
    (z : R × R) (j : ℕ) :
    Prod.map f f ((replayStep r)^[j] z) = (replayStep (f r))^[j] (Prod.map f f z) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', replayStep_map, ih]

private def scaledA {R : Type*} [Ring R] (r x : R) : R := 2 * (r ^ 2 + x ^ 2 - 2)

private def scaledB {R : Type*} [Ring R] (r x : R) : R := (r ^ 2 - 1) * (x ^ 2 - 1) + 4

private theorem scaled_square {r x : ℤ} (hr : Odd r) (hx : Odd x)
    (ha : IsSquare ((r ^ 2 + 1) / 2 + (x ^ 2 + 1) / 2 - 2))
    (hb : IsSquare (((r ^ 2 + 1) / 2) * ((x ^ 2 + 1) / 2) -
      (r ^ 2 + 1) / 2 - (x ^ 2 + 1) / 2 + 2)) :
    IsSquare (scaledA r x) ∧ IsSquare (scaledB r x) := by
  have rOdd : Odd (r ^ 2) := hr.pow
  have xOdd : Odd (x ^ 2) := hx.pow
  have hr' : 2 * ((r ^ 2 + 1) / 2) = r ^ 2 + 1 := by obtain ⟨v, hv⟩ := rOdd; omega
  have hx' : 2 * ((x ^ 2 + 1) / 2) = x ^ 2 + 1 := by obtain ⟨v, hv⟩ := xOdd; omega
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  constructor
  · refine ⟨2 * a, ?_⟩
    unfold scaledA
    nlinarith only [hr', hx', ha]
  · refine ⟨2 * b, ?_⟩
    unfold scaledB
    have H := congrArg₂ (· * ·) hr' hx'
    nlinarith only [hr', hx', hb, H]

private def squareMaskOK (p bits : ℕ) : Prop :=
  ∀ a : Fin p, bits.testBit ((a.val : ZMod p) ^ 2).val = true

private theorem squareMask_accepts {p bits : ℕ} [NeZero p] (hbits : squareMaskOK p bits)
    (z : ZMod p) (hz : IsSquare z) : bits.testBit z.val = true := by
  obtain ⟨w, rfl⟩ := hz
  let a : Fin p := ⟨w.val, ZMod.val_lt w⟩
  have h := hbits a
  change bits.testBit ((w.val : ZMod p) ^ 2).val = true at h
  simpa only [ZMod.natCast_zmod_val, pow_two] using h

private def passesModulus (p bits : ℕ) (r x y : ℤ) (j : ℕ) : Bool :=
  let R : ZMod p := r
  let z := (replayStep R)^[j] (x, y)
  bits.testBit (scaledA R z.1).val && bits.testBit (scaledB R z.1).val

private theorem passes_of_squares {p bits : ℕ} [NeZero p] (hbits : squareMaskOK p bits)
    {r x y : ℤ} {j : ℕ} (ha : IsSquare (scaledA r ((replayStep r)^[j] (x, y)).1))
    (hb : IsSquare (scaledB r ((replayStep r)^[j] (x, y)).1)) :
    passesModulus p bits r x y j = true := by
  let f : ℤ →+* ZMod p := Int.castRingHom _
  let z := ((replayStep r)^[j] (x, y)).1
  have hz : (z : ZMod p) = ((replayStep (r : ZMod p))^[j] (x, y)).1 :=
    congrArg Prod.fst (replayIterate_map f r (x, y) j)
  have hma : IsSquare (scaledA (r : ZMod p) (z : ZMod p)) := by
    obtain ⟨a, ha⟩ := ha
    refine ⟨(a : ZMod p), ?_⟩
    have H := congrArg f ha
    change ((scaledA r z : ℤ) : ZMod p) = ((a * a : ℤ) : ZMod p) at H
    simpa only [scaledA, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_ofNat] using H
  have hmb : IsSquare (scaledB (r : ZMod p) (z : ZMod p)) := by
    obtain ⟨b, hb⟩ := hb
    refine ⟨(b : ZMod p), ?_⟩
    have H := congrArg f hb
    change ((scaledB r z : ℤ) : ZMod p) = ((b * b : ℤ) : ZMod p) at H
    simpa only [scaledB, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_one]
      using H
  rw [hz] at hma hmb
  unfold passesModulus
  exact Bool.and_eq_true_iff.mpr ⟨squareMask_accepts hbits _ hma, squareMask_accepts hbits _ hmb⟩

set_option maxRecDepth 12000 in
private theorem mask257 : squareMaskOK 257 189673887108532091883640599555809057228439300247316657175789612993071949523735 := by
  unfold squareMaskOK
  decide

set_option maxRecDepth 12000 in
private theorem mask151 : squareMaskOK 151 425021430996567349671854096638566139059703607 := by
  unfold squareMaskOK
  decide

set_option maxRecDepth 12000 in
private theorem mask173 : squareMaskOK 173 6959499201072490563778903106400207980707536372360787 := by
  unfold squareMaskOK
  decide

set_option maxRecDepth 12000 in
private theorem mask191 : squareMaskOK 191 26252236807386378396776436556232156846523662924177192831 := by
  unfold squareMaskOK
  decide

set_option maxRecDepth 12000 in
private theorem mask193 : squareMaskOK 193 12141444129520299540464513365627305638510449038044929807327 := by
  unfold squareMaskOK
  decide

set_option maxRecDepth 12000 in
private theorem mask83 : squareMaskOK 83 2911111237809585785085595 := by
  unfold squareMaskOK
  decide

set_option maxRecDepth 12000 in
private theorem mask19 : squareMaskOK 19 199411 := by
  unfold squareMaskOK
  decide

private def passesAll (r x y : ℤ) (j : ℕ) : Bool :=
  passesModulus 257 189673887108532091883640599555809057228439300247316657175789612993071949523735 r x y j &&
  passesModulus 151 425021430996567349671854096638566139059703607 r x y j &&
  passesModulus 173 6959499201072490563778903106400207980707536372360787 r x y j &&
  passesModulus 191 26252236807386378396776436556232156846523662924177192831 r x y j &&
  passesModulus 193 12141444129520299540464513365627305638510449038044929807327 r x y j &&
  passesModulus 83 2911111237809585785085595 r x y j &&
  passesModulus 19 199411 r x y j

private theorem passesAll_of_squares {r x y : ℤ} {j : ℕ}
    (ha : IsSquare (scaledA r ((replayStep r)^[j] (x, y)).1))
    (hb : IsSquare (scaledB r ((replayStep r)^[j] (x, y)).1)) :
    passesAll r x y j = true := by
  unfold passesAll
  simp only [passes_of_squares mask257 ha hb, passes_of_squares mask151 ha hb, passes_of_squares mask173 ha hb, passes_of_squares mask191 ha hb, passes_of_squares mask193 ha hb, passes_of_squares mask83 ha hb, passes_of_squares mask19 ha hb, Bool.and_self]

private def excludesThrough (r x y : ℤ) (lower upper : ℕ) : Bool :=
  (List.range (upper + 1)).all fun j => j < lower || !passesAll r x y j

private theorem excluded_of_range {r x y : ℤ} {lower upper j : ℕ}
    (hr : excludesThrough r x y lower upper = true) (hl : lower ≤ j) (hu : j ≤ upper) :
    passesAll r x y j = false := by
  have h := List.all_eq_true.mp hr j (List.mem_range.mpr (Nat.lt_succ_of_le hu))
  simp only [decide_eq_false (not_lt.mpr hl), Bool.false_or, Bool.not_eq_true_eq_eq_false] at h
  exact h

private def regularSeedCertificate (r : ℤ) (jUpper : ℕ) : Bool :=
  excludesThrough r (2 - r) ((r - 1) ^ 2) 2 jUpper &&
    excludesThrough r (r - 2) ((r - 1) ^ 2) 2 jUpper

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 12000 in
private theorem sample_block : ∀ i : Fin 8, regularSeedCertificate (687 + 2 * (i.val : ℤ)) 6 = true := by
  decide

private theorem use_regular_block {r base : ℤ} {n cap : ℕ}
    (h : ∀ i : Fin n, regularSeedCertificate (base + 2 * (i.val : ℤ)) cap = true)
    (hr : base ≤ r) (hu : r < base + 2 * (n : ℤ)) (hro : Odd r) (hbo : Odd base) :
    regularSeedCertificate r cap = true := by
  let i : Fin n := ⟨(r - base).toNat / 2, by omega⟩
  have hEq : base + 2 * (i.val : ℤ) = r := by
    obtain ⟨j, hj⟩ := hro
    obtain ⟨k, hk⟩ := hbo
    dsimp [i]
    omega
  rw [← hEq]
  exact h i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_11 :
    ∀ i : Fin 1, regularSeedCertificate (11 + 2 * (i.val : ℤ)) 153 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_13 :
    ∀ i : Fin 1, regularSeedCertificate (13 + 2 * (i.val : ℤ)) 53 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_15 :
    ∀ i : Fin 1, regularSeedCertificate (15 + 2 * (i.val : ℤ)) 34 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_17 :
    ∀ i : Fin 1, regularSeedCertificate (17 + 2 * (i.val : ℤ)) 28 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_19 :
    ∀ i : Fin 1, regularSeedCertificate (19 + 2 * (i.val : ℤ)) 23 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_21 :
    ∀ i : Fin 2, regularSeedCertificate (21 + 2 * (i.val : ℤ)) 20 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_25 :
    ∀ i : Fin 3, regularSeedCertificate (25 + 2 * (i.val : ℤ)) 17 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_31 :
    ∀ i : Fin 6, regularSeedCertificate (31 + 2 * (i.val : ℤ)) 15 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_43 :
    ∀ i : Fin 21, regularSeedCertificate (43 + 2 * (i.val : ℤ)) 12 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_85 :
    ∀ i : Fin 128, regularSeedCertificate (85 + 2 * (i.val : ℤ)) 9 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_341 :
    ∀ i : Fin 128, regularSeedCertificate (341 + 2 * (i.val : ℤ)) 9 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_597 :
    ∀ i : Fin 45, regularSeedCertificate (597 + 2 * (i.val : ℤ)) 9 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_687 :
    ∀ i : Fin 128, regularSeedCertificate (687 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_943 :
    ∀ i : Fin 128, regularSeedCertificate (943 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_1199 :
    ∀ i : Fin 128, regularSeedCertificate (1199 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_1455 :
    ∀ i : Fin 128, regularSeedCertificate (1455 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_1711 :
    ∀ i : Fin 128, regularSeedCertificate (1711 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_1967 :
    ∀ i : Fin 128, regularSeedCertificate (1967 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_2223 :
    ∀ i : Fin 128, regularSeedCertificate (2223 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_2479 :
    ∀ i : Fin 128, regularSeedCertificate (2479 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_2735 :
    ∀ i : Fin 128, regularSeedCertificate (2735 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_2991 :
    ∀ i : Fin 128, regularSeedCertificate (2991 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_3247 :
    ∀ i : Fin 128, regularSeedCertificate (3247 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_3503 :
    ∀ i : Fin 128, regularSeedCertificate (3503 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_3759 :
    ∀ i : Fin 128, regularSeedCertificate (3759 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_4015 :
    ∀ i : Fin 128, regularSeedCertificate (4015 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_4271 :
    ∀ i : Fin 128, regularSeedCertificate (4271 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_4527 :
    ∀ i : Fin 128, regularSeedCertificate (4527 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_4783 :
    ∀ i : Fin 128, regularSeedCertificate (4783 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_5039 :
    ∀ i : Fin 128, regularSeedCertificate (5039 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_5295 :
    ∀ i : Fin 128, regularSeedCertificate (5295 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_5551 :
    ∀ i : Fin 128, regularSeedCertificate (5551 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem regular_certificate_at_5807 :
    ∀ i : Fin 97, regularSeedCertificate (5807 + 2 * (i.val : ℤ)) 6 = true := by
  decide +kernel

private theorem regular_seed_certificate_all {r : ℤ} (hr : 11 ≤ r) (hu : r < 6000) (hro : Odd r) :
    regularSeedCertificate r (maxIndex r) = true := by
  by_cases hTier13 : r < 13
  · rw [maxIndex_eq_153 (by omega) hTier13]
    exact use_regular_block regular_certificate_at_11 (by omega) (by omega) hro (by decide)
  by_cases hTier15 : r < 15
  · rw [maxIndex_eq_53 (by omega) hTier15]
    exact use_regular_block regular_certificate_at_13 (by omega) (by omega) hro (by decide)
  by_cases hTier17 : r < 17
  · rw [maxIndex_eq_34 (by omega) hTier17]
    exact use_regular_block regular_certificate_at_15 (by omega) (by omega) hro (by decide)
  by_cases hTier19 : r < 19
  · rw [maxIndex_eq_28 (by omega) hTier19]
    exact use_regular_block regular_certificate_at_17 (by omega) (by omega) hro (by decide)
  by_cases hTier21 : r < 21
  · rw [maxIndex_eq_23 (by omega) hTier21]
    exact use_regular_block regular_certificate_at_19 (by omega) (by omega) hro (by decide)
  by_cases hTier25 : r < 25
  · rw [maxIndex_eq_20 (by omega) hTier25]
    exact use_regular_block regular_certificate_at_21 (by omega) (by omega) hro (by decide)
  by_cases hTier31 : r < 31
  · rw [maxIndex_eq_17 (by omega) hTier31]
    exact use_regular_block regular_certificate_at_25 (by omega) (by omega) hro (by decide)
  by_cases hTier43 : r < 43
  · rw [maxIndex_eq_15 (by omega) hTier43]
    exact use_regular_block regular_certificate_at_31 (by omega) (by omega) hro (by decide)
  by_cases hTier85 : r < 85
  · rw [maxIndex_eq_12 (by omega) hTier85]
    exact use_regular_block regular_certificate_at_43 (by omega) (by omega) hro (by decide)
  by_cases hTier687 : r < 687
  · rw [maxIndex_eq_9 (by omega) hTier687]
    by_cases hBlock341 : r < 341
    · exact use_regular_block regular_certificate_at_85 (by omega) (by omega) hro (by decide)
    by_cases hBlock597 : r < 597
    · exact use_regular_block regular_certificate_at_341 (by omega) (by omega) hro (by decide)
    exact use_regular_block regular_certificate_at_597 (by omega) (by omega) hro (by decide)
  rw [maxIndex_eq_6 (by omega) hu]
  by_cases hBlock943 : r < 943
  · exact use_regular_block regular_certificate_at_687 (by omega) (by omega) hro (by decide)
  by_cases hBlock1199 : r < 1199
  · exact use_regular_block regular_certificate_at_943 (by omega) (by omega) hro (by decide)
  by_cases hBlock1455 : r < 1455
  · exact use_regular_block regular_certificate_at_1199 (by omega) (by omega) hro (by decide)
  by_cases hBlock1711 : r < 1711
  · exact use_regular_block regular_certificate_at_1455 (by omega) (by omega) hro (by decide)
  by_cases hBlock1967 : r < 1967
  · exact use_regular_block regular_certificate_at_1711 (by omega) (by omega) hro (by decide)
  by_cases hBlock2223 : r < 2223
  · exact use_regular_block regular_certificate_at_1967 (by omega) (by omega) hro (by decide)
  by_cases hBlock2479 : r < 2479
  · exact use_regular_block regular_certificate_at_2223 (by omega) (by omega) hro (by decide)
  by_cases hBlock2735 : r < 2735
  · exact use_regular_block regular_certificate_at_2479 (by omega) (by omega) hro (by decide)
  by_cases hBlock2991 : r < 2991
  · exact use_regular_block regular_certificate_at_2735 (by omega) (by omega) hro (by decide)
  by_cases hBlock3247 : r < 3247
  · exact use_regular_block regular_certificate_at_2991 (by omega) (by omega) hro (by decide)
  by_cases hBlock3503 : r < 3503
  · exact use_regular_block regular_certificate_at_3247 (by omega) (by omega) hro (by decide)
  by_cases hBlock3759 : r < 3759
  · exact use_regular_block regular_certificate_at_3503 (by omega) (by omega) hro (by decide)
  by_cases hBlock4015 : r < 4015
  · exact use_regular_block regular_certificate_at_3759 (by omega) (by omega) hro (by decide)
  by_cases hBlock4271 : r < 4271
  · exact use_regular_block regular_certificate_at_4015 (by omega) (by omega) hro (by decide)
  by_cases hBlock4527 : r < 4527
  · exact use_regular_block regular_certificate_at_4271 (by omega) (by omega) hro (by decide)
  by_cases hBlock4783 : r < 4783
  · exact use_regular_block regular_certificate_at_4527 (by omega) (by omega) hro (by decide)
  by_cases hBlock5039 : r < 5039
  · exact use_regular_block regular_certificate_at_4783 (by omega) (by omega) hro (by decide)
  by_cases hBlock5295 : r < 5295
  · exact use_regular_block regular_certificate_at_5039 (by omega) (by omega) hro (by decide)
  by_cases hBlock5551 : r < 5551
  · exact use_regular_block regular_certificate_at_5295 (by omega) (by omega) hro (by decide)
  by_cases hBlock5807 : r < 5807
  · exact use_regular_block regular_certificate_at_5551 (by omega) (by omega) hro (by decide)
  exact use_regular_block regular_certificate_at_5807 (by omega) (by omega) hro (by decide)

private def exceptionalSeedCertificate (r q d : ℤ) : Bool :=
  excludesThrough r (-q) (r * q + d) 1 (maxIndex r) &&
    excludesThrough r q (r * q + d) 1 (maxIndex r)

private theorem use_exception_row {r q d : ℤ} (h : (r, q, d) ∈ exceptionalSeeds)
    (hCheck : ∀ i : Fin exceptionalSeeds.length,
      let (r, q, d) := exceptionalSeeds.get i
      exceptionalSeedCertificate r q d = true) :
    exceptionalSeedCertificate r q d = true := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
  have H := hCheck i
  rw [hi] at H
  exact H

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem exceptional_seed_certificate :
    ∀ i : Fin exceptionalSeeds.length,
      let (r, q, d) := exceptionalSeeds.get i
      exceptionalSeedCertificate r q d = true := by
  decide +kernel

private theorem exceptional_seed_certificate_all {r q d : ℤ} (h : (r, q, d) ∈ exceptionalSeeds) :
    exceptionalSeedCertificate r q d = true :=
  use_exception_row h exceptional_seed_certificate

private theorem odd_abs_of_odd {x : ℤ} (hx : Odd x) : Odd |x| := by
  by_cases h : 0 ≤ x
  · rwa [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h)]
    exact hx.neg

private theorem replay_exclusion {r x y : ℤ} {j lower upper : ℕ}
    (hCert : excludesThrough r x y lower upper = true) (hl : lower ≤ j) (hu : j ≤ upper)
    (hro : Odd r) (hxo : Odd x)
    (ha : IsSquare ((r ^ 2 + 1) / 2 + (((plusStep r)^[j] (x, y)).1 ^ 2 + 1) / 2 - 2))
    (hb : IsSquare ((((r ^ 2 + 1) / 2) * ((((plusStep r)^[j] (x, y)).1 ^ 2 + 1) / 2)) -
      (r ^ 2 + 1) / 2 - (((plusStep r)^[j] (x, y)).1 ^ 2 + 1) / 2 + 2)) : False := by
  have hOdd := plus_iterate_odd (r := r) (z := (x, y)) hxo j
  have hSq := scaled_square hro hOdd ha hb
  have hA : IsSquare (scaledA r ((replayStep r)^[j] (x, y)).1) := hSq.1
  have hB : IsSquare (scaledB r ((replayStep r)^[j] (x, y)).1) := hSq.2
  have hPass := passesAll_of_squares (r := r) (x := x) (y := y) (j := j) hA hB
  have hFalse := excluded_of_range hCert hl hu
  rw [hFalse] at hPass
  contradiction

/-- Replay for the exact bounded Pell leaf. The square exclusions on b are unnecessary. -/
theorem finite_leaf : OMA.R_mo_196609_R1_H2_R1.H2 := by
  intro r m j seed hr hrUpper hro _ _ _ _ hMin hSeed
  change plusSeed r seed at hSeed
  change let b := (r ^ 2 + 1) / 2
    let c := (((plusStep r)^[j] seed).1 ^ 2 + 1) / 2
    (¬ IsSquare b ∧ ¬ IsSquare (b - 1)) → r * ((plusStep r)^[j] seed).1 < (174 * r ^ 4) ^ m →
    64 * b ^ 3 < c → IsSquare (b + c - 2) → IsSquare (b * c - b - c + 2) → False
  dsimp only
  intro _ hB hLarge ha hb
  have hJUpper := index_le_maxIndex hr hSeed hMin hB
  have hJLower : 1 ≤ j := by
    by_contra! H
    have hZero : j = 0 := by omega
    subst j
    exact not_lt_of_ge (seed_zero_below_cutoff (by omega) hSeed) hLarge
  obtain ⟨x, y⟩ := seed
  obtain ⟨hxr, hy, hE, hxo, hym⟩ := hSeed
  change |x| < r at hxr
  change 0 < y at hy
  let q := |x|
  have hqo := odd_abs_of_odd hxo
  have hq₀ : 0 < q := by
    change 0 < |x|
    have hxN : x ≠ 0 := by
      obtain ⟨k, hk⟩ := hxo
      omega
    exact abs_pos.mpr hxN
  have hqR : q < r := hxr
  have hNorm : y ^ 2 = (r ^ 2 + 1) * q ^ 2 + r ^ 2 - 3 := by
    dsimp [q]
    rw [sq_abs]
    exact hE
  have hSign : x = -q ∨ x = q := by
    by_cases h : 0 ≤ x
    · right
      rw [show q = x from abs_of_nonneg h]
    · left
      rw [show q = -x from abs_of_neg (lt_of_not_ge h), neg_neg]
  have hClass := positive_seed_classification hq₀ hqR hrUpper hy hro hqo hym hNorm
  rcases hClass with ⟨hQ, hY⟩ | hException
  · have hCert := regular_seed_certificate_all hr hrUpper hro
    have hJ : 2 ≤ j := by
      by_contra! H
      have hOne : j = 1 := by omega
      subst j
      rcases hSign with hx | hx
      · rw [hx, hQ, hY, neg_sub] at hLarge
        exact not_lt_of_ge (regular_seed_first_below_cutoff hr false) hLarge
      · rw [hx, hQ, hY] at hLarge
        exact not_lt_of_ge (regular_seed_first_below_cutoff hr true) hLarge
    obtain ⟨hNeg, hPos⟩ := Bool.and_eq_true_iff.mp hCert
    rcases hSign with hx | hx
    · have hX : x = 2 - r := by omega
      rw [hX, hY] at ha hb
      exact replay_exclusion hNeg hJ hJUpper hro (hX ▸ hxo) ha hb
    · have hX : x = r - 2 := by omega
      rw [hX, hY] at ha hb
      exact replay_exclusion hPos hJ hJUpper hro (hX ▸ hxo) ha hb
  · let d := y - r * q
    have hY : y = r * q + d := by dsimp [d]; ring
    have hCert := exceptional_seed_certificate_all (d := d) hException
    obtain ⟨hNeg, hPos⟩ := Bool.and_eq_true_iff.mp hCert
    rcases hSign with hx | hx
    · have hX : x = -q := hx
      rw [hX, hY] at ha hb
      exact replay_exclusion hNeg hJLower hJUpper hro (hX ▸ hxo) ha hb
    · have hX : x = q := hx
      rw [hX, hY] at ha hb
      exact replay_exclusion hPos hJLower hJUpper hro (hX ▸ hxo) ha hb

end OMAResearch.MO196609Finite

theorem OMA.solution : OMA.R_mo_196609_R1_H2_R1.H2 := OMAResearch.MO196609Finite.finite_leaf
