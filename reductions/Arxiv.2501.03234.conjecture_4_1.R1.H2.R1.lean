import OMAReductions.R_Arxiv_2501_03234_conjecture_4_1_R1
import Mathlib

-- Reduction Arxiv.2501.03234.conjecture_4_1.R1.H2.R1 of Conjecture 4.1 (R1.H2)
-- Each H becomes its own step once this file is accepted. Proving all of them closes R1.H2 and Conjecture 4.1.

/-!
# Odd-inverse involution cancellation and $\sqrt{p}$-shell decomposition of `S(p)`

This reduction attacks the open large-prime step `Arxiv.2501.03234.conjecture_4_1.R1.H2`
(`p.Prime → 100000 ≤ p → 2 S(p) < M(p) → p < S(p)`).

For every odd prime `p`, we prove unconditionally:

1. **Floor-sign and autocorrelation identity**:
   `S(p) = ∑_{a ∈ [1, p), Odd a} U_p(a)`, where `U_p(a) = ∑_{j ∈ [1, p)} (-1)^(a * j / p)`.
   For every odd `a ∈ [1, p)`, `a * j = p * (a * j / p) + (a * j % p)` yields the parity
   autocorrelation identity
   `U_p(a) = ∑_{j ∈ [1, p)} (-1)^(j + 1) * (-1)^((a * j % p) + 1)`.
2. **Inverse symmetry and exact involution cancellation**:
   For odd `a ∈ [1, p)` with `b = (a : ZMod p)⁻¹.val`:
   * if `b` is odd, then `U_p(a) = U_p(b)`;
   * if `b` is even, then `c = p - b` is odd with even inverse `p - a` and `U_p(a) = -U_p(c)`.
   Hence the involution `a ↦ p - (a : ZMod p)⁻¹.val` cancels all odd rows with even inverse,
   annihilating every first-order negative pole (such as `a = (2p - 1)/3` of size `-p/3`).
3. **Fixed-point-free pairing and $\sqrt{p}$-shell split**:
   The identity `a = 1` contributes `U_p(1) = p - 1`. On the remaining double-odd survivor set
   `O_p \ {1} = {a ∈ [3, p) : Odd a ∧ Odd ((a : ZMod p)⁻¹.val)}`, inversion has no fixed point
   (since `p - 1` is even), so `O_p \ {1}` folds in half via `a < (a : ZMod p)⁻¹.val`.
   Every `a ∈ O_p \ {1}` with `a * a < p` automatically satisfies `a < (a : ZMod p)⁻¹.val`,
   giving the exact folded identity:
   `S(p) = (p - 1) + 2 * ∑_{a ∈ O_p, 3 ≤ a, a^2 < p} U_p(a) + 2 * ∑_{a ∈ O_p, p < a^2, a < a⁻¹} U_p(a)`.
4. **Row lower bound on the small shell**:
   For every odd `a ∈ [1, p)`, alternating floor-gap pairing proves `p / a - a ≤ U_p(a)` in `ℚ`.

What remains is split into two independent, substantive hypotheses:

* `H1` (pure modular-inverse distribution, with no floor signs or `S`): for primes `p ≥ 100000`,
  `p ≤ 8 * ∑_{a ∈ [3, p), Odd a, Odd (a⁻¹.val), a^2 < p} (p / a - a)`
  (i.e. the small-shell explicit lower bound contributes at least `p / 4`; observed minimum over
  `100000 ≤ p ≤ 300000` is `0.747 p`, asymptotic `(1 / 4) p log p`).
* `H2` (folded large-shell floor-sign lower bound, after cancelling all first-order negative poles):
  for primes `p ≥ 100000`,
  `-p ≤ 16 * ∑_{a ∈ [3, p), Odd a, Odd (a⁻¹.val), p < a^2, a < a⁻¹.val} U_p(a)`
  (i.e. the large shell contributes at least `-p / 8`; observed values for `p ≥ 100000` exceed
  `+2 p`, asymptotic `(1 / 4) p log p`).
-/

open Finset

namespace OMA.R_Arxiv_2501_03234_conjecture_4_1_R1_H2_R1

/-- Small-shell modular-inverse harmonic lower bound (purely about odd residues below `√p`
whose modular inverse is odd; no floor signs or `S`). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p →
    (p : ℚ) ≤ 8 * ∑ a ∈ (Ico 3 p).filter (fun a : ℕ =>
      Odd a ∧ Odd ((a : ZMod p)⁻¹.val) ∧ a * a < p),
      ((p : ℚ) / (a : ℚ) - (a : ℚ))

/-- Folded large-shell lower bound on double-odd survivors with `p < a * a` and `a < a⁻¹`,
after cancelling all odd rows with even inverse. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p →
    -(p : ℤ) ≤ 16 * ∑ a ∈ (Ico 3 p).filter (fun a : ℕ =>
      Odd a ∧ Odd ((a : ZMod p)⁻¹.val) ∧ p < a * a ∧ a < ((a : ZMod p)⁻¹.val)),
      ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)

/- ### Part 1: Reflection to odd floor-sign rows -/

lemma floor_eq (h j k : ℕ) : ⌊((h * j : ℚ)) / k⌋₊ = h * j / k := by
  rw [← Nat.cast_mul, Nat.floor_div_eq_div]

lemma refl_aux (p h j : ℕ) (hp : p.Prime) (h0 : 0 < h) (hh : h < p) (j0 : 0 < j) (hj : j < p) :
    (p - h) * j / p + h * j / p + 1 = j := by
  have hnd : ¬ p ∣ h * j := by
    intro hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact absurd (Nat.le_of_dvd h0 hd) (by omega)
    · exact absurd (Nat.le_of_dvd j0 hd) (by omega)
  have hr : 0 < h * j % p := Nat.pos_of_ne_zero (fun h' => hnd (Nat.dvd_of_mod_eq_zero h'))
  have e1 := Nat.div_add_mod (h * j) p
  have e2 := Nat.div_add_mod ((p - h) * j) p
  have hr1 := Nat.mod_lt (h * j) hp.pos
  have hr2 := Nat.mod_lt ((p - h) * j) hp.pos
  have hsum : (p - h) * j + h * j = p * j := by rw [← add_mul, Nat.sub_add_cancel hh.le]
  set q1 := h * j / p
  set q2 := (p - h) * j / p
  set r1 := h * j % p
  set r2 := (p - h) * j % p
  have key : p * (q1 + q2) + (r1 + r2) = p * j := by rw [← hsum, ← e1, ← e2]; ring
  have hlt : q1 + q2 < j := by
    by_contra hc
    rw [not_lt] at hc
    have : p * j ≤ p * (q1 + q2) := Nat.mul_le_mul_left p hc
    omega
  have hgt : j < q1 + q2 + 2 := by
    by_contra hc
    rw [not_lt] at hc
    have : p * (q1 + q2 + 2) ≤ p * j := Nat.mul_le_mul_left p hc
    nlinarith
  omega

lemma S_eq_rows (p : ℕ) (hp : p.Prime) :
    Arxiv.«2501.03234».S p = ∑ a ∈ Ico 1 p, ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) := by
  unfold Arxiv.«2501.03234».S Arxiv.«2501.03234».S'
  have hr : ∀ g : ℕ → ℤ, ∑ h ∈ Ico 1 p, g h = ∑ h ∈ Ico 1 p, g (p - h) := by
    intro g
    rw [Finset.sum_Ico_reflect g 1 (by omega)]
    congr 1
    ext x
    simp only [mem_Ico]
    omega
  rw [hr]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro j hj
  simp only [mem_Ico] at hh hj
  rw [floor_eq]
  have hq := refl_aux p h j hp (by omega) (by omega) (by omega) (by omega)
  have he : j + 1 + (p - h) * j / p = h * j / p + 2 * ((p - h) * j / p + 1) := by omega
  rw [he, pow_add, pow_mul]
  simp

lemma row_even_zero (p a : ℕ) (hp : p.Prime) (ha : a ∈ Ico 1 p) (he : Even a) :
    (∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) = 0 := by
  simp only [mem_Ico] at ha
  have aux : ∀ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * (p - j) / p) = -((-1 : ℤ) ^ (a * j / p)) := by
    intro j hj
    simp only [mem_Ico] at hj
    have hq := refl_aux p j a hp (by omega) (by omega) (by omega) (by omega)
    rw [mul_comm (p - j) a, mul_comm j a] at hq
    obtain ⟨b, hb⟩ := he
    have hmod : (a * (p - j) / p + a * j / p) % 2 = 1 := by omega
    rw [neg_one_pow_eq_pow_mod_two (n := a * (p - j) / p),
        neg_one_pow_eq_pow_mod_two (n := a * j / p)]
    have hc : (a * (p - j) / p) % 2 = 0 ∧ (a * j / p) % 2 = 1 ∨
        (a * (p - j) / p) % 2 = 1 ∧ (a * j / p) % 2 = 0 := by omega
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have href : (∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) =
      ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * (p - j) / p) := by
    rw [Finset.sum_Ico_reflect (fun j => (-1 : ℤ) ^ (a * j / p)) 1 (by omega)]
    congr 1
    ext j
    simp only [mem_Ico]
    omega
  have hneg := Finset.sum_congr rfl aux
  rw [Finset.sum_neg_distrib] at hneg
  linarith

lemma S_eq_odd_rows (p : ℕ) (hp : p.Prime) :
    Arxiv.«2501.03234».S p =
      ∑ a ∈ (Ico 1 p).filter Odd, ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) := by
  rw [S_eq_rows p hp]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Ico 1 p) Odd
    (fun a : ℕ => ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p))
  have hzero : (∑ a ∈ (Ico 1 p).filter (fun a : ℕ => ¬ Odd a),
      ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    simp only [mem_filter] at ha
    exact row_even_zero p a hp ha.1 (Nat.not_odd_iff_even.mp ha.2)
  linarith

/- ### Part 2: Parity autocorrelation and modular-inverse symmetries -/

lemma neg_one_pow_parity (m n : ℕ) (h : m % 2 = n % 2) :
    (-1 : ℤ) ^ m = (-1 : ℤ) ^ n := by
  rw [neg_one_pow_eq_pow_mod_two (n := m), neg_one_pow_eq_pow_mod_two (n := n), h]

lemma row_eq_corr (p a : ℕ) (hodd : Odd p) (hoa : Odd a) :
    (∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) =
      ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (j + 1) * (-1 : ℤ) ^ (a * j % p + 1) := by
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_add]
  apply neg_one_pow_parity
  have hdm := Nat.div_add_mod (a * j) p
  obtain ⟨kp, hkp⟩ := hodd
  obtain ⟨ka, hka⟩ := hoa
  have hprod : a * j = 2 * (ka * j) + j := by rw [hka]; ring
  have hmod : p * (a * j / p) + a * j % p =
      2 * (kp * (a * j / p)) + (a * j / p + a * j % p) := by rw [hkp]; ring
  omega

lemma zmod_cast_ne_zero (p a : ℕ) (_hp : p.Prime) (ha : a ∈ Ico 1 p) :
    (a : ZMod p) ≠ 0 := by
  simp only [mem_Ico] at ha
  intro h0
  have hd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
  exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)

lemma zmod_inv_val_mem (p a : ℕ) (hp : p.Prime) (ha : a ∈ Ico 1 p) :
    (a : ZMod p)⁻¹.val ∈ Ico 1 p := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : (a : ZMod p)⁻¹ ≠ 0 := inv_ne_zero (zmod_cast_ne_zero p a hp ha)
  have hpos : 0 < (a : ZMod p)⁻¹.val := by
    by_contra h0
    have hz : (a : ZMod p)⁻¹.val = 0 := by omega
    have : (a : ZMod p)⁻¹ = 0 := by
      rw [← ZMod.natCast_zmod_val (a : ZMod p)⁻¹, hz, Nat.cast_zero]
    exact hne this
  exact mem_Ico.mpr ⟨hpos, ZMod.val_lt _⟩

lemma zmod_inv_inv_val (p a : ℕ) (hp : p.Prime) (ha : a ∈ Ico 1 p) :
    (((a : ZMod p)⁻¹.val : ℕ) : ZMod p)⁻¹.val = a := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [mem_Ico] at ha
  rw [ZMod.natCast_zmod_val, inv_inv, ZMod.val_natCast_of_lt ha.2]

lemma zmod_sub_cast_eq_neg (p b : ℕ) (_hp : p.Prime) (hb : b < p) :
    ((p - b : ℕ) : ZMod p) = -(b : ZMod p) := by
  rw [Nat.cast_sub hb.le, ZMod.natCast_self, zero_sub]

lemma zmod_neg_inv_val (p a : ℕ) (hp : p.Prime) (ha : a ∈ Ico 1 p) :
    (((p - (a : ZMod p)⁻¹.val : ℕ) : ZMod p)⁻¹).val = p - a := by
  have : Fact p.Prime := ⟨hp⟩
  have hb := mem_Ico.mp (zmod_inv_val_mem p a hp ha)
  have ha' := mem_Ico.mp ha
  have hcast : ((p - (a : ZMod p)⁻¹.val : ℕ) : ZMod p) = -(a : ZMod p)⁻¹ := by
    rw [zmod_sub_cast_eq_neg p _ hp hb.2, ZMod.natCast_zmod_val]
  rw [hcast, inv_neg, inv_inv, ← zmod_sub_cast_eq_neg p a hp ha'.2,
      ZMod.val_natCast_of_lt (by omega)]

lemma mul_mod_mem_Ico (p c y : ℕ) (hp : p.Prime) (hc : c ∈ Ico 1 p) (hy : y ∈ Ico 1 p) :
    c * y % p ∈ Ico 1 p := by
  simp only [mem_Ico] at hc hy ⊢
  have hnd : ¬ p ∣ c * y := by
    intro hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have hpos : 0 < c * y % p := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  exact ⟨hpos, Nat.mod_lt _ hp.pos⟩

lemma mul_mod_cancel_left (p a b y : ℕ) (hp : p.Prime) (hy : y < p)
    (hab : (a : ZMod p) * (b : ZMod p) = 1) :
    a * (b * y % p) % p = y := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ((a * (b * y % p) % p : ℕ) : ZMod p) = (y : ZMod p) := by
    rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc, hab, one_mul]
  have h2 := congrArg ZMod.val h1
  rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos), ZMod.val_natCast_of_lt hy] at h2

lemma mul_mod_neg_left (p a c y : ℕ) (hp : p.Prime) (hy : y ∈ Ico 1 p)
    (hac : (a : ZMod p) * (c : ZMod p) = -1) :
    a * (c * y % p) % p = p - y := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [mem_Ico] at hy
  have h1 : ((a * (c * y % p) % p : ℕ) : ZMod p) = ((p - y : ℕ) : ZMod p) := by
    rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc, hac,
        neg_one_mul, zmod_sub_cast_eq_neg p y hp hy.2]
  have h2 := congrArg ZMod.val h1
  rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos), ZMod.val_natCast_of_lt (by omega)] at h2

lemma sum_mul_mod_reindex (p c : ℕ) (hp : p.Prime) (hc : c ∈ Ico 1 p) (f : ℕ → ℤ) :
    (∑ j ∈ Ico 1 p, f j) = ∑ y ∈ Ico 1 p, f (c * y % p) := by
  have : Fact p.Prime := ⟨hp⟩
  let d := (c : ZMod p)⁻¹.val
  have hd : d ∈ Ico 1 p := zmod_inv_val_mem p c hp hc
  have hcd : (c : ZMod p) * (d : ZMod p) = 1 := by
    dsimp [d]
    rw [ZMod.natCast_zmod_val]
    exact mul_inv_cancel₀ (zmod_cast_ne_zero p c hp hc)
  have hdc : (d : ZMod p) * (c : ZMod p) = 1 := by rw [mul_comm]; exact hcd
  symm
  apply Finset.sum_bij (fun y _ => c * y % p)
  · intro y hy
    exact mul_mod_mem_Ico p c y hp hc hy
  · intro y1 hy1 y2 hy2 heq
    have h1 := mul_mod_cancel_left p d c y1 hp (mem_Ico.mp hy1).2 hdc
    have h2 := mul_mod_cancel_left p d c y2 hp (mem_Ico.mp hy2).2 hdc
    rw [← h1, ← h2, heq]
  · intro j hj
    refine ⟨d * j % p, mul_mod_mem_Ico p d j hp hd hj, ?_⟩
    exact mul_mod_cancel_left p c d j hp (mem_Ico.mp hj).2 hcd
  · intro y _
    rfl

/-- Inverse symmetry: for odd `a` whose modular inverse `b` is odd, row `a` equals row `b`. -/
lemma row_inv_eq (p a : ℕ) (hp : p.Prime) (hodd : Odd p) (ha : a ∈ Ico 1 p)
    (hoa : Odd a) (hob : Odd ((a : ZMod p)⁻¹.val)) :
    (∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) =
      ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((a : ZMod p)⁻¹.val * j / p) := by
  have : Fact p.Prime := ⟨hp⟩
  let b := (a : ZMod p)⁻¹.val
  have hb : b ∈ Ico 1 p := zmod_inv_val_mem p a hp ha
  have hab : (a : ZMod p) * (b : ZMod p) = 1 := by
    dsimp [b]
    rw [ZMod.natCast_zmod_val]
    exact mul_inv_cancel₀ (zmod_cast_ne_zero p a hp ha)
  rw [row_eq_corr p a hodd hoa, row_eq_corr p b hodd hob, sum_mul_mod_reindex p b hp hb]
  apply Finset.sum_congr rfl
  intro y hy
  rw [mul_mod_cancel_left p a b y hp (mem_Ico.mp hy).2 hab, mul_comm]

/-- Sign flip for odd `a` with even modular inverse `b`: `U_p(a) = -U_p(p - b)`. -/
lemma row_neg_inv_eq (p a : ℕ) (hp : p.Prime) (hodd : Odd p) (ha : a ∈ Ico 1 p)
    (hoa : Odd a) (heb : Even ((a : ZMod p)⁻¹.val)) :
    (∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) =
      -(∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((p - (a : ZMod p)⁻¹.val) * j / p)) := by
  have : Fact p.Prime := ⟨hp⟩
  let b := (a : ZMod p)⁻¹.val
  have hb : b ∈ Ico 1 p := zmod_inv_val_mem p a hp ha
  have hb' := mem_Ico.mp hb
  let c := p - b
  have hc : c ∈ Ico 1 p := mem_Ico.mpr ⟨by omega, by omega⟩
  have hoc : Odd c := by
    obtain ⟨kp, hkp⟩ := hodd
    obtain ⟨kb, hkb⟩ := heb
    exact ⟨kp - kb, by omega⟩
  have hac : (a : ZMod p) * (c : ZMod p) = -1 := by
    dsimp [c, b]
    rw [zmod_sub_cast_eq_neg p _ hp hb'.2, ZMod.natCast_zmod_val, mul_neg,
        mul_inv_cancel₀ (zmod_cast_ne_zero p a hp ha)]
  rw [row_eq_corr p a hodd hoa, row_eq_corr p c hodd hoc, sum_mul_mod_reindex p c hp hc,
      ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  rw [mul_mod_neg_left p a c y hp hy hac]
  have hy' := mem_Ico.mp hy
  have hflip : (-1 : ℤ) ^ (p - y + 1) = -((-1 : ℤ) ^ (y + 1)) := by
    obtain ⟨kp, hkp⟩ := hodd
    have hmod : (p - y + 1) % 2 ≠ (y + 1) % 2 := by omega
    rw [neg_one_pow_eq_pow_mod_two (n := p - y + 1), neg_one_pow_eq_pow_mod_two (n := y + 1)]
    have hc2 : (p - y + 1) % 2 = 0 ∧ (y + 1) % 2 = 1 ∨
        (p - y + 1) % 2 = 1 ∧ (y + 1) % 2 = 0 := by omega
    rcases hc2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  rw [hflip]
  ring

/-- Involution cancellation: the sum of odd rows with even modular inverse vanishes identically. -/
lemma sum_odd_even_inv_zero (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (∑ a ∈ (Ico 1 p).filter (fun a : ℕ => Odd a ∧ ¬ Odd ((a : ZMod p)⁻¹.val)),
      ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) = 0 := by
  apply Finset.sum_involution (fun (a : ℕ) _ => p - (a : ZMod p)⁻¹.val)
  · intro a ha
    simp only [mem_filter] at ha
    have hflip := row_neg_inv_eq p a hp hodd ha.1 ha.2.1 (Nat.not_odd_iff_even.mp ha.2.2)
    omega
  · intro a ha hne heq
    simp only [mem_filter] at ha
    have hflip := row_neg_inv_eq p a hp hodd ha.1 ha.2.1 (Nat.not_odd_iff_even.mp ha.2.2)
    rw [heq] at hflip
    omega
  · intro a ha
    simp only [mem_filter] at ha ⊢
    have hb := mem_Ico.mp (zmod_inv_val_mem p a hp ha.1)
    have ha' := mem_Ico.mp ha.1
    have heb := Nat.not_odd_iff_even.mp ha.2.2
    refine ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · obtain ⟨kp, hkp⟩ := hodd
      obtain ⟨kb, hkb⟩ := heb
      exact ⟨kp - kb, by omega⟩
    · rw [zmod_neg_inv_val p a hp ha.1]
      rw [Nat.not_odd_iff_even]
      obtain ⟨kp, hkp⟩ := hodd
      obtain ⟨ka, hka⟩ := ha.2.1
      exact ⟨kp - ka, by omega⟩
  · intro a ha
    simp only [mem_filter] at ha
    have ha' := mem_Ico.mp ha.1
    rw [zmod_neg_inv_val p a hp ha.1]
    omega

/- ### Part 3: Identity row, fixed-point-free pairing, and √p-shell decomposition -/

lemma row_one (p : ℕ) (hp : 0 < p) :
    (∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (1 * j / p)) = (p : ℤ) - 1 := by
  have h1 : ∀ j ∈ Ico 1 p, (-1 : ℤ) ^ (1 * j / p) = (1 : ℤ) := by
    intro j hj
    simp only [mem_Ico] at hj
    rw [one_mul, Nat.div_eq_of_lt hj.2, pow_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega)]
  simp

lemma odd_inv_ne_self (p a : ℕ) (hp : p.Prime) (hodd : Odd p)
    (ha : a ∈ Ico 3 p) (hoa : Odd a) :
    a ≠ (a : ZMod p)⁻¹.val := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [mem_Ico] at ha
  intro heq
  have hcast : (a : ZMod p) = (a : ZMod p)⁻¹ := by
    conv_lhs => rw [heq]
    exact ZMod.natCast_zmod_val _
  have hsq : ((a : ZMod p) - 1) * ((a : ZMod p) + 1) = 0 := by
    have hmul : (a : ZMod p) * (a : ZMod p) = 1 := by
      conv_rhs => rw [← mul_inv_cancel₀ (zmod_cast_ne_zero p a hp (mem_Ico.mpr ⟨by omega, ha.2⟩))]
      rw [← hcast]
    linear_combination hmul
  rcases mul_eq_zero.mp hsq with h1 | h2
  · have ha1 : (a : ZMod p) = (1 : ℕ) := by push_cast; exact sub_eq_zero.mp h1
    have hv := congrArg ZMod.val ha1
    rw [ZMod.val_natCast_of_lt ha.2, ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  · have ha2 : (a : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
      rw [zmod_sub_cast_eq_neg p 1 hp (by omega)]
      push_cast
      exact eq_neg_of_add_eq_zero_left h2
    have hv := congrArg ZMod.val ha2
    rw [ZMod.val_natCast_of_lt ha.2, ZMod.val_natCast_of_lt (by omega)] at hv
    obtain ⟨kp, hkp⟩ := hodd
    obtain ⟨ka, hka⟩ := hoa
    omega

lemma small_lt_inv (p a : ℕ) (hp : p.Prime) (ha : a ∈ Ico 3 p) (hsq : a * a < p) :
    a < (a : ZMod p)⁻¹.val := by
  have : Fact p.Prime := ⟨hp⟩
  have ha' := mem_Ico.mp ha
  let b := (a : ZMod p)⁻¹.val
  have hb := mem_Ico.mp (zmod_inv_val_mem p a hp (mem_Ico.mpr ⟨by omega, ha'.2⟩))
  have hmul : ((a * b : ℕ) : ZMod p) = (1 : ZMod p) := by
    dsimp [b]
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact mul_inv_cancel₀ (zmod_cast_ne_zero p a hp (mem_Ico.mpr ⟨by omega, ha'.2⟩))
  have hmod : a * b % p = 1 := by
    have hv := congrArg ZMod.val hmul
    rw [ZMod.val_natCast] at hv
    have h1 : (1 : ZMod p).val = 1 := by
      simpa using ZMod.val_natCast_of_lt (n := p) (a := 1) hp.one_lt
    rwa [h1] at hv
  have hge : p + 1 ≤ a * b := by
    have hdm := Nat.div_add_mod (a * b) p
    have hq : 1 ≤ a * b / p := by
      by_contra h0
      have hz : a * b / p = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
      rw [hz, mul_zero, zero_add, hmod] at hdm
      nlinarith
    nlinarith
  nlinarith

lemma sq_ne_prime (p a : ℕ) (hp : p.Prime) : a * a ≠ p := by
  intro h
  have hd : a ∣ p := ⟨a, h.symm⟩
  rcases hp.eq_one_or_self_of_dvd a hd with rfl | rfl
  · exact hp.ne_one (by omega)
  · have h2 := hp.two_le
    nlinarith

/-- Exact folded `O_p` decomposition of `S(p)` into the identity row `p - 1`,
twice the small `√p`-shell, and twice the folded large shell. -/
lemma S_eq_folded_odd_inv (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    Arxiv.«2501.03234».S p =
      ((p : ℤ) - 1)
      + 2 * ∑ a ∈ (Ico 3 p).filter (fun a : ℕ =>
          Odd a ∧ Odd ((a : ZMod p)⁻¹.val) ∧ a * a < p),
          ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)
      + 2 * ∑ a ∈ (Ico 3 p).filter (fun a : ℕ =>
          Odd a ∧ Odd ((a : ZMod p)⁻¹.val) ∧ p < a * a ∧ a < ((a : ZMod p)⁻¹.val)),
          ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by
    obtain ⟨kp, hkp⟩ := hodd
    have := hp.two_le
    omega
  -- Step 1: Drop odd rows with even inverse via involution cancellation
  have h1 : Arxiv.«2501.03234».S p =
      ∑ a ∈ (Ico 1 p).filter (fun a : ℕ => Odd a ∧ Odd ((a : ZMod p)⁻¹.val)),
        ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) := by
    rw [S_eq_odd_rows p hp]
    have hsp := Finset.sum_filter_add_sum_filter_not ((Ico 1 p).filter Odd)
      (fun a : ℕ => Odd ((a : ZMod p)⁻¹.val)) (fun a : ℕ => ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p))
    rw [Finset.filter_filter, Finset.filter_filter] at hsp
    have hz := sum_odd_even_inv_zero p hp hodd
    linarith
  -- Step 2: Peel off a = 1 (which contributes p - 1), leaving Ico 3 p
  have hmem1 : 1 ∈ (Ico 1 p).filter (fun a : ℕ => Odd a ∧ Odd ((a : ZMod p)⁻¹.val)) := by
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨le_rfl, by omega⟩, odd_one, ?_⟩
    have h1v : ((1 : ℕ) : ZMod p)⁻¹.val = 1 := by
      simp only [Nat.cast_one, inv_one]
      simpa using ZMod.val_natCast_of_lt (n := p) (a := 1) hp.one_lt
    rw [h1v]
    exact odd_one
  have herase : ((Ico 1 p).filter (fun a : ℕ => Odd a ∧ Odd ((a : ZMod p)⁻¹.val))).erase 1 =
      (Ico 3 p).filter (fun a : ℕ => Odd a ∧ Odd ((a : ZMod p)⁻¹.val)) := by
    ext a
    simp only [mem_erase, mem_filter, mem_Ico]
    constructor
    · rintro ⟨hne, ⟨h1a, hap⟩, hoa, hob⟩
      have hne2 : a ≠ 2 := by
        intro h2
        rw [h2] at hoa
        exact (Nat.not_odd_iff_even.mpr even_two) hoa
      exact ⟨⟨by omega, hap⟩, hoa, hob⟩
    · rintro ⟨⟨h3a, hap⟩, hoa, hob⟩
      exact ⟨by omega, ⟨by omega, hap⟩, hoa, hob⟩
  have hpeel : ∑ a ∈ (Ico 1 p).filter (fun a : ℕ => Odd a ∧ Odd ((a : ZMod p)⁻¹.val)),
        ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      ((p : ℤ) - 1) +
        ∑ a ∈ (Ico 3 p).filter (fun a : ℕ => Odd a ∧ Odd ((a : ZMod p)⁻¹.val)),
          ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) := by
    rw [← Finset.add_sum_erase _ _ hmem1, herase, row_one p hp.pos]
  -- Step 3: Fold O_p \ {1} by a < a⁻¹ vs a⁻¹ < a
  let O3 := (Ico 3 p).filter (fun a : ℕ => Odd a ∧ Odd ((a : ZMod p)⁻¹.val))
  have hlt_gt : ∑ a ∈ O3, ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      (∑ a ∈ O3.filter (fun a : ℕ => a < (a : ZMod p)⁻¹.val),
        ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) +
      (∑ a ∈ O3.filter (fun a : ℕ => (a : ZMod p)⁻¹.val < a),
        ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) := by
    have hsp := Finset.sum_filter_add_sum_filter_not O3 (fun a : ℕ => a < (a : ZMod p)⁻¹.val)
      (fun a : ℕ => ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p))
    rw [← hsp]
    congr 1
    apply Finset.sum_congr
    · ext a
      simp only [mem_filter, O3]
      constructor
      · rintro ⟨⟨ha, hoa, hob⟩, hnot⟩
        have hne := odd_inv_ne_self p a hp hodd ha hoa
        exact ⟨⟨ha, hoa, hob⟩, by omega⟩
      · rintro ⟨⟨ha, hoa, hob⟩, hgt⟩
        exact ⟨⟨ha, hoa, hob⟩, by omega⟩
    · intro _ _; rfl
  have hpair : ∑ a ∈ O3.filter (fun a : ℕ => (a : ZMod p)⁻¹.val < a),
        ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      ∑ a ∈ O3.filter (fun a : ℕ => a < (a : ZMod p)⁻¹.val),
        ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) := by
    symm
    apply Finset.sum_bij (fun (a : ℕ) _ => (a : ZMod p)⁻¹.val)
    · intro a ha
      simp only [mem_filter, O3] at ha ⊢
      obtain ⟨⟨haI, hoa, hob⟩, hlt⟩ := ha
      have ha1 : a ∈ Ico 1 p := mem_Ico.mpr ⟨by have := (mem_Ico.mp haI).1; omega, (mem_Ico.mp haI).2⟩
      have hb1 := mem_Ico.mp (zmod_inv_val_mem p a hp ha1)
      have h3b : 3 ≤ (a : ZMod p)⁻¹.val := by
        have := (mem_Ico.mp haI).1
        omega
      refine ⟨⟨mem_Ico.mpr ⟨h3b, hb1.2⟩, hob, ?_⟩, ?_⟩
      · rw [zmod_inv_inv_val p a hp ha1]; exact hoa
      · rw [zmod_inv_inv_val p a hp ha1]; exact hlt
    · intro a1 ha1 a2 ha2 heq
      simp only [mem_filter, O3] at ha1 ha2
      have h1I := mem_Ico.mp ha1.1.1
      have h2I := mem_Ico.mp ha2.1.1
      have h1 := zmod_inv_inv_val p a1 hp (mem_Ico.mpr ⟨by omega, h1I.2⟩)
      have h2 := zmod_inv_inv_val p a2 hp (mem_Ico.mpr ⟨by omega, h2I.2⟩)
      rw [← h1, ← h2, heq]
    · intro b hb
      simp only [mem_filter, O3] at hb
      obtain ⟨⟨hbI, hob, hoa⟩, hgt⟩ := hb
      have hbI' := mem_Ico.mp hbI
      have hb1 : b ∈ Ico 1 p := mem_Ico.mpr ⟨by omega, hbI'.2⟩
      let a := (b : ZMod p)⁻¹.val
      have ha1 := mem_Ico.mp (zmod_inv_val_mem p b hp hb1)
      have ha_ne1 : a ≠ 1 := by
        intro h1a
        have hcast : (b : ZMod p)⁻¹ = 1 := by
          rw [← ZMod.natCast_zmod_val (b : ZMod p)⁻¹, show (b : ZMod p)⁻¹.val = 1 from h1a,
              Nat.cast_one]
        have hb1eq : (b : ZMod p) = 1 := by rw [← inv_inv (b : ZMod p), hcast, inv_one]
        have hv := congrArg ZMod.val hb1eq
        rw [ZMod.val_natCast_of_lt hbI'.2] at hv
        have h1v : (1 : ZMod p).val = 1 := by
          simpa using ZMod.val_natCast_of_lt (n := p) (a := 1) hp.one_lt
        omega
      have ha_ne2 : a ≠ 2 := by
        intro h2a
        dsimp [a] at h2a
        rw [h2a] at hoa
        exact (Nat.not_odd_iff_even.mpr even_two) hoa
      refine ⟨a, ?_, zmod_inv_inv_val p b hp hb1⟩
      simp only [mem_filter, O3]
      refine ⟨⟨mem_Ico.mpr ⟨by omega, ha1.2⟩, hoa, ?_⟩, ?_⟩
      · rw [zmod_inv_inv_val p b hp hb1]; exact hob
      · rw [zmod_inv_inv_val p b hp hb1]; exact hgt
    · intro a ha
      simp only [mem_filter, O3] at ha
      have haI := mem_Ico.mp ha.1.1
      exact row_inv_eq p a hp hodd (mem_Ico.mpr ⟨by omega, haI.2⟩) ha.1.2.1 ha.1.2.2
  -- Step 4: Split O3.filter (a < a⁻¹) into a * a < p and p < a * a
  have hsplit_sq : ∑ a ∈ O3.filter (fun a : ℕ => a < (a : ZMod p)⁻¹.val),
        ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      (∑ a ∈ (Ico 3 p).filter (fun a : ℕ => Odd a ∧ Odd ((a : ZMod p)⁻¹.val) ∧ a * a < p),
        ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) +
      (∑ a ∈ (Ico 3 p).filter (fun a : ℕ =>
          Odd a ∧ Odd ((a : ZMod p)⁻¹.val) ∧ p < a * a ∧ a < ((a : ZMod p)⁻¹.val)),
        ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) := by
    have hsp := Finset.sum_filter_add_sum_filter_not
      (O3.filter (fun a : ℕ => a < (a : ZMod p)⁻¹.val)) (fun a : ℕ => a * a < p)
      (fun a : ℕ => ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p))
    rw [← hsp]
    congr 1
    · apply Finset.sum_congr
      · ext a
        simp only [mem_filter, O3]
        constructor
        · rintro ⟨⟨⟨ha, hoa, hob⟩, _⟩, hsq⟩
          exact ⟨ha, hoa, hob, hsq⟩
        · rintro ⟨ha, hoa, hob, hsq⟩
          exact ⟨⟨⟨ha, hoa, hob⟩, small_lt_inv p a hp ha hsq⟩, hsq⟩
      · intro _ _; rfl
    · apply Finset.sum_congr
      · ext a
        simp only [mem_filter, O3]
        constructor
        · rintro ⟨⟨⟨ha, hoa, hob⟩, hlt⟩, hnsq⟩
          have hne := sq_ne_prime p a hp
          exact ⟨ha, hoa, hob, by omega, hlt⟩
        · rintro ⟨ha, hoa, hob, hgt, hlt⟩
          exact ⟨⟨⟨ha, hoa, hob⟩, hlt⟩, by omega⟩
      · intro _ _; rfl
  rw [h1, hpeel]
  change ((p : ℤ) - 1) + ∑ a ∈ O3, _ = _
  rw [hlt_gt, hpair, hsplit_sq]
  ring

/- ### Part 4: Alternating floor-gap lower bound on odd rows -/

lemma neg_one_pow_eq (n : ℕ) :
    (-1 : ℤ) ^ n = 1 + 2 * ∑ m ∈ Ico 1 (n + 1), (-1 : ℤ) ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega), pow_succ]
    linear_combination ih

lemma card_filter_eq (p a m : ℕ) (hp : 0 < p) (ha : 0 < a) (hm1 : 1 ≤ m) (hma : m < a) :
    (((Ico 1 p).filter (fun j => m * p ≤ a * j)).card : ℤ) =
      ((p : ℤ) - 1) - ((m * p - 1) / a : ℕ) := by
  have hmp : 1 ≤ m * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlt : (m * p - 1) / a < p := by
    rw [Nat.div_lt_iff_lt_mul ha]
    have hle : m * p ≤ (a - 1) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (a - 1) * p + p = p * a := by
      cases a with
      | zero => omega
      | succ a => simp only [Nat.add_sub_cancel]; ring
    omega
  have hf : (Ico 1 p).filter (fun j => m * p ≤ a * j) = Ico ((m * p - 1) / a + 1) p := by
    ext j
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      refine ⟨?_, h2⟩
      have : (m * p - 1) / a < j := by
        rw [Nat.div_lt_iff_lt_mul ha, mul_comm j a]
        omega
      omega
    · rintro ⟨h1, h2⟩
      have : (m * p - 1) / a < j := by omega
      rw [Nat.div_lt_iff_lt_mul ha, mul_comm j a] at this
      exact ⟨⟨le_trans (Nat.le_add_left 1 _) h1, h2⟩, by omega⟩
  rw [hf, Nat.card_Ico]
  push_cast [Nat.cast_sub (show (m * p - 1) / a + 1 ≤ p by omega)]
  ring

lemma inner_eq (p a : ℕ) (hp : 0 < p) (ha : 0 < a) :
    (∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) =
      ((p : ℤ) - 1) * (-1 : ℤ) ^ (a - 1) -
        2 * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) := by
  have step : ∀ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      1 + 2 * ∑ m ∈ Ico 1 a, (if m * p ≤ a * j then (-1 : ℤ) ^ m else 0) := by
    intro j hj
    simp only [mem_Ico] at hj
    have hlt : a * j / p < a := by
      rw [Nat.div_lt_iff_lt_mul hp]
      exact Nat.mul_lt_mul_of_pos_left hj.2 ha
    have hs : (Ico 1 a).filter (fun m => m * p ≤ a * j) = Ico 1 (a * j / p + 1) := by
      ext m
      simp only [mem_filter, mem_Ico]
      have hle : m ≤ a * j / p ↔ m * p ≤ a * j := Nat.le_div_iff_mul_le hp
      omega
    rw [neg_one_pow_eq, ← Finset.sum_filter, hs]
  rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have step2 : ∀ m ∈ Ico 1 a,
      (∑ j ∈ Ico 1 p, (if m * p ≤ a * j then (-1 : ℤ) ^ m else 0)) =
        (-1 : ℤ) ^ m * (((p : ℤ) - 1) - ((m * p - 1) / a : ℕ)) := by
    intro m hm
    simp only [mem_Ico] at hm
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_filter_eq p a m hp ha hm.1 hm.2]
    ring
  rw [Finset.sum_congr rfl step2]
  have h1 := neg_one_pow_eq (a - 1)
  rw [Nat.sub_add_cancel ha] at h1
  rw [h1]
  have e3 : ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * (((p : ℤ) - 1) - ((m * p - 1) / a : ℕ)) =
      ((p : ℤ) - 1) * (∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m) -
        ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [e3, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ p by omega)]
  push_cast
  ring

lemma floor_gap (p a t : ℕ) (hp : 0 < p) (ha : 0 < a) :
    (((((t + 2) * p - 1) / a : ℕ) : ℚ) - ((((t + 1) * p - 1) / a : ℕ) : ℚ)) ≤
      (p : ℚ) / (a : ℚ) + 1 := by
  let x := (t + 1) * p - 1
  have hnext : (t + 2) * p - 1 = x + p := by
    dsimp [x]
    have h : (t + 2) * p = (t + 1) * p + p := by ring
    have hh : 0 < (t + 1) * p := by positivity
    omega
  rw [hnext]
  have hfirst : a * ((x + p) / a) ≤ x + p := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self (x + p) a
  have hlast : x < a * (x / a) + a := by
    have h := Nat.div_add_mod x a
    have h' := Nat.mod_lt x ha
    omega
  have hF : (a : ℚ) * (((x + p) / a : ℕ) : ℚ) ≤ (x : ℚ) + (p : ℚ) := by exact_mod_cast hfirst
  have hL : (x : ℚ) < (a : ℚ) * ((x / a : ℕ) : ℚ) + (a : ℚ) := by exact_mod_cast hlast
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  rw [div_add_one (by positivity : (a : ℚ) ≠ 0), le_div_iff₀ ha']
  nlinarith

lemma pair_bound (p a k : ℕ) (hp : 0 < p) (ha : 0 < a) :
    ((∑ m ∈ Ico 1 (2 * k + 1), (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) : ℤ) : ℚ) ≤
      (k : ℚ) * ((p : ℚ) / (a : ℚ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring,
        Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        show (-1 : ℤ) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num,
        show (-1 : ℤ) ^ (2 * (k + 1)) = 1 by rw [pow_mul]; norm_num]
    simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, neg_one_mul, one_mul, Nat.cast_succ]
    have h := floor_gap p a (2 * k) hp ha
    rw [show 2 * k + 2 = 2 * (k + 1) by omega] at h
    linarith only [ih, h]

/-- Pointwise row lower bound: for odd `a` with `0 < a`, `p / a - a ≤ U_p(a)`. -/
lemma row_lower_odd (p a : ℕ) (hp : 0 < p) (hoa : Odd a) :
    (p : ℚ) / (a : ℚ) - (a : ℚ) ≤
      ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) : ℤ) : ℚ) := by
  obtain ⟨k, rfl⟩ := hoa
  have h := inner_eq p (2 * k + 1) hp (by omega)
  rw [show 2 * k + 1 - 1 = 2 * k by omega, pow_mul] at h
  norm_num at h
  rw [h]
  push_cast
  have hb := pair_bound p (2 * k + 1) k hp (by omega)
  push_cast at hb
  have hdiv : ((p : ℚ) / (2 * (k : ℚ) + 1)) * (2 * (k : ℚ) + 1) = (p : ℚ) :=
    div_mul_cancel₀ _ (by positivity)
  nlinarith

/- ### Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_4_1_R1.H2 := by
  intro h1 h2 p hp hbig _
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hS := S_eq_folded_odd_inv p hp hodd
  have hS_q : ((Arxiv.«2501.03234».S p : ℤ) : ℚ) =
      ((p : ℚ) - 1)
      + 2 * ((∑ a ∈ (Ico 3 p).filter (fun a : ℕ =>
          Odd a ∧ Odd ((a : ZMod p)⁻¹.val) ∧ a * a < p),
          ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) : ℤ) : ℚ)
      + 2 * ((∑ a ∈ (Ico 3 p).filter (fun a : ℕ =>
          Odd a ∧ Odd ((a : ZMod p)⁻¹.val) ∧ p < a * a ∧ a < ((a : ZMod p)⁻¹.val)),
          ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) : ℤ) : ℚ) := by
    exact_mod_cast hS
  have hsm_row : ∑ a ∈ (Ico 3 p).filter (fun a : ℕ =>
        Odd a ∧ Odd ((a : ZMod p)⁻¹.val) ∧ a * a < p),
        ((p : ℚ) / (a : ℚ) - (a : ℚ)) ≤
      ((∑ a ∈ (Ico 3 p).filter (fun a : ℕ =>
          Odd a ∧ Odd ((a : ZMod p)⁻¹.val) ∧ a * a < p),
          ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) : ℤ) : ℚ) := by
    rw [Int.cast_sum]
    apply Finset.sum_le_sum
    intro a ha
    exact row_lower_odd p a hp.pos (mem_filter.mp ha).2.1
  have hsm_bound := h1 p hp hbig
  have hbg_bound : -(p : ℚ) ≤ 16 * ((∑ a ∈ (Ico 3 p).filter (fun a : ℕ =>
        Odd a ∧ Odd ((a : ZMod p)⁻¹.val) ∧ p < a * a ∧ a < ((a : ZMod p)⁻¹.val)),
        ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) : ℤ) : ℚ) := by
    exact_mod_cast h2 p hp hbig
  have hpQ : (100000 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hbig
  have hfinal : (p : ℚ) < ((Arxiv.«2501.03234».S p : ℤ) : ℚ) := by
    linarith
  exact_mod_cast hfinal

end OMA.R_Arxiv_2501_03234_conjecture_4_1_R1_H2_R1
