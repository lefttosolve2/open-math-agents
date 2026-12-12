import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9
import Mathlib

/-!
# The 216-cell case with red 104, 123 and nine fixed blue cells

The search branches on a cell, putting it in the red mask on the left
and the blue mask on the right. In each packed block every lane gets
its own branch decisions. Red pairs force blue cells, and fourteen blue
members of a progression force the remaining member red. The final
splits are reconstructed during checking, using progressions with two
unknown cells. Every surviving lane must reach a conflict.

The packed checker and soundness proofs below are adapted from the sibling
certificate, with a new tree, palettes and initial coloring.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean (via LTS Wiki)

namespace OMA.Green216Fixed

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change Bit (a ^^^ b) i ↔ _
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

def force3Fast (d r : Nat) : Nat :=
  let r1 := Nat.shiftRight r d
  let r2 := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land r1 r2) (Nat.shiftLeft (Nat.land r r2) d))
    (Nat.shiftLeft (Nat.land r r1) (Nat.mul 2 d))

lemma force3Fast_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 108)
    (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Fast d r) := by
  intro x hx hh
  change Bit (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r (2 * d)))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r (2 * d))) d))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (2 * d))) (512 * j + x) at hh
  have no3 (a : Nat) (hb : a + 2 * d < N) (h0 : c a = true) (h1 : c (a + d) = true) (h2 : c (a + 2 * d) = true) : False := by
    apply hn
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨h1, h2⟩ := bit_and.mp h
      obtain ⟨hx1, br1⟩ := rawR_at hN hj hx (by omega) hm h1
      obtain ⟨hx2, br2⟩ := rawR_at hN hj hx (by omega) hm h2
      have c1 := fr _ hx1 br1
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x hx2 hc c1 c2)
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b0, b2⟩ := bit_and.mp h'
      obtain ⟨hx2, br2⟩ := rawR_at hN hj (by omega) (by omega) hm b2
      have c0 := fr _ (by omega) b0
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true =>
        have hc' : c (x - d + d) = true := by rwa [show x - d + d = x by omega]
        exact False.elim (no3 (x - d) hx2 c0 hc' c2)
  · obtain ⟨hdx2, h2⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
    obtain ⟨b0, b1⟩ := bit_and.mp h2
    obtain ⟨hx1, br1⟩ := rawR_at hN hj (by omega) (by omega) hm b1
    have c0 := fr _ (by omega) b0
    have c1 := fr _ hx1 br1
    cases hc : c x with
    | false => rfl
    | true =>
      have hc' : c (x - 2 * d + 2 * d) = true := by rwa [show x - 2 * d + 2 * d = x by omega]
      exact False.elim (no3 (x - 2 * d) (by omega) c0 c1 hc')

def Need (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∃ t < n, c (a + t * d) = true

def Run (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∀ t < n, c (a + t * d) = false

lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro a ha h
  refine ⟨by simp; omega, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa using fb a ha h

lemma run_join {N : Nat} (hN : N ≤ 218) {c j g d p q m1 m2}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hm2 : Masked N g m2)
    (h1 : Run N c j d p m1) (h2 : Run N c j d q m2) :
    Run N c j d (p + q) (Nat.land m1 (Nat.shiftRight m2 (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨ha2, bm2⟩ := rawR_at hN hj ha hpd hm2 b2
  obtain ⟨hb1, hf1⟩ := h1 a ha b1
  obtain ⟨hb2, hf2⟩ := h2 (a + p * d) ha2 bm2
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum]; omega, ?_⟩
  intro t ht
  by_cases htp : t < p
  · exact hf1 t htp
  · have hq' := hf2 (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq] at hq'

lemma st15_need {N : Nat} (hN : N ≤ 218) {c j g d} (hj : j < 2 ^ g) (hn : ¬ Goal N c)
    (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (14 * d) (tiles g (low N))) := by
  intro a ha h
  obtain ⟨hbound, _⟩ := shR1_at hN hj ha (by omega) (masked_M N g hN) h
  refine ⟨hbound, ?_⟩
  by_contra! hall
  apply hn
  refine ⟨false, a, d, hd, hbound, ?_⟩
  intro t _
  have hne := hall t.val t.isLt
  cases hc : c (a + t.val * d) with
  | false => rfl
  | true => exact False.elim (hne hc)

lemma need_or {N c j d n m1 m2} (h1 : Need N c j d n m1) (h2 : Need N c j d n m2) :
    Need N c j d n (Nat.lor m1 m2) :=
  fun a ha h => (bit_or.mp h).elim (h1 a ha) (h2 a ha)

lemma need_left1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨hb, t, ht, hct⟩ := hs a ha b1
  obtain ⟨ha2, br⟩ := rawR_at hN hj ha hpd hmr b2
  obtain ⟨_, hfr⟩ := hr (a + p * d) ha2 br
  have hle : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
  refine ⟨by omega, ?_⟩
  by_cases htp : t < p
  · exact ⟨t, htp, hct⟩
  · have hf := hfr (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rw [heq, hct] at hf
    exact Bool.noConfusion hf

lemma need_right1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro a ha h
  obtain ⟨hpa, hsr⟩ := shL1_at hN hj ha hpd (masked_and_left hmst) h
  obtain ⟨bst, br⟩ := bit_and.mp hsr
  obtain ⟨hb, t, ht, hct⟩ := hs (a - p * d) (by omega) bst
  obtain ⟨_, hfr⟩ := hr (a - p * d) (by omega) br
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum] at hb; omega, ?_⟩
  by_cases htp : t < p
  · have hf := hfr t htp
    rw [hct] at hf
    exact Bool.noConfusion hf
  · refine ⟨t - p, by omega, ?_⟩
    have heq : a + (t - p) * d = a - p * d + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq]

lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (Nat.shiftRight b d)) (Nat.shiftRight b (2 * d)))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (Nat.shiftRight b (2 * d)))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (Nat.shiftRight b d)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := rawR_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := rawR_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · have hc' : c (x - 2 * d + 2 * d) = true := by simpa using hct
      rwa [show x - 2 * d + 2 * d = x by omega] at hc'

def force15 (M d b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let d14 := Nat.mul 14 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st15 := shR1 M d14 M
  let st8 := Nat.land st15 (Nat.shiftRight b7 d8)
  let st7 := shL1 M d8 (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 d4))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (Nat.shiftRight b d)) (Nat.shiftRight b d2))
              (shL1 M d (Nat.land (Nat.land st3 b) (Nat.shiftRight b d2))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (Nat.shiftRight b d)))
  Nat.lor f2 f3

lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b (2 * d))
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b7 := Nat.land b4 (Nat.shiftRight b3 (4 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st15 := shR1 M (14 * d) M
  let st8 := Nat.land st15 (Nat.shiftRight b7 (8 * d))
  let st7 := shL1 M (8 * d) (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 (4 * d)))
  let st3 := shL1 M (4 * d) (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hmb7 : Masked N g b7 := masked_and_left hmb4
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have hm15 : Masked N g st15 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 :=
    need_left1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hmb7 h15 hr7
  have hm8 : Masked N g st8 := masked_and_left hm15
  have h7 : Need N c j d 7 st7 :=
    need_right1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hm15 h15 hr8
  have hm7 : Masked N g st7 := masked_shL1 hN
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4))
    (need_left1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left hm8) (masked_shL1 hN)) (masked_and_left hm7)
  have h3 : Need N c j d 3 st3 :=
    need_right1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hm7 h7 hr4
  have hm3 : Masked N g st3 := masked_shL1 hN
  have h2 : Need N c j d 2 st2 := need_or
    (need_left1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) hm3 hmb h3 fb)

def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

lemma gatherAcc_ok {N c b j n acc f} (hacc : Fact N c b j acc)
    (h : ∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) :
    Fact N c b j (gatherAcc f n acc) := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ n ih =>
    exact ih (fact_or hacc (h (n + 1) (by omega) (by omega))) (fun d hd hb => h d hd (by omega))

abbrev State := Nat × Nat
def Valid (N : Nat) (c : Nat → Bool) (j : Nat) (s : State) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2

def ValidM (N : Nat) (c : Nat → Bool) (g j : Nat) (s : State) : Prop :=
  Valid N c j s ∧ Masked N g s.1 ∧ Masked N g s.2

def step (M : Nat) (s : State) : State :=
  let b1 := gatherAcc (fun d => force3Fast d s.1) 108 s.2
  let b := Nat.land b1 M
  let r1 := gatherAcc (fun d => force15 M d b) 15 s.1
  (Nat.land r1 M, b)

lemma step_sound {N : Nat} (hN : N ≤ 218) {c j g s}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hs : ValidM N c g j s) :
    ValidM N c g j (step (tiles g (low N)) s) := by
  unfold step
  dsimp only
  have fb1 : Fact N c false j (gatherAcc (fun d => force3Fast d s.1) 108 s.2) :=
    gatherAcc_ok hs.1.2 (fun d hd hb => force3Fast_sound hN hj hn hd hb hs.2.1 hs.1.1)
  have fb : Fact N c false j (Nat.land _ (tiles g (low N))) := fact_and_left fb1
  have fr : Fact N c true j
      (Nat.land (gatherAcc (fun d => force15 (tiles g (low N)) d _) 15 s.1) (tiles g (low N))) :=
    fact_and_left (gatherAcc_ok hs.1.1 (fun d hd hb => force15_sound hN hj hn hd hb (masked_and_M hN) fb))
  exact ⟨⟨fr, fb⟩, masked_and_M hN, masked_and_M hN⟩

def advance (M : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s =>
    let s' := step M s
    match Nat.beq s'.1 s.1 with
    | true => s'
    | false => advance M n s'

lemma advance_sound {N : Nat} (hN : N ≤ 218) {c j g}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (n : Nat) (s : State)
    (hs : ValidM N c g j s) : ValidM N c g j (advance (tiles g (low N)) n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    unfold advance
    dsimp only
    have hs' := step_sound hN hj hn hs
    cases Nat.beq (step (tiles g (low N)) s).1 s.1
    · exact ih _ hs'
    · exact hs'

def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

lemma diffuse_shift_eq (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n
  rw [Nat.shiftLeft_eq, one_mul]


private def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))


private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h


private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega

private lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz


private lemma pickMask_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickMask g (tiles g (low 216)) s
    Masked 216 g pm ∧
    ((∃ p < 216, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  obtain ⟨hm, _, huniq⟩ := pickMask_props (N := 216) (g := g) (by decide) s
  refine ⟨hm, ?_⟩
  by_cases hex : ∃ p < 216, AtBit j (pickMask g (tiles g (low 216)) s) p
  · left
    obtain ⟨p, hp, hbp⟩ := hex
    refine ⟨p, hp, fun x hx => ⟨fun hbx => ?_, fun h => h ▸ hbp⟩⟩
    have hx218 : x < 216 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact huniq j x p hj hx218 hp hbx hbp
  · right
    intro x hx hbx
    have hx218 : x < 216 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact hex ⟨x, hx218, hbx⟩

private lemma one_lt_512 : (1 : Nat) < 2 ^ 512 := Nat.one_lt_two_pow (by decide)

def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 512 size))
  Nat.beq (Nat.land (diffuse 9 clashes) roots) roots

lemma closed_false {N : Nat} (hN : N ≤ 218) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 512 n))) (512 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 512 * j < 512 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_512 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := (diffuse_bit 9 _ _).mp (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))


lemma join_left512 {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 512 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 512 * j + x < 512 * n; omega : 512 * j + x < Nat.mul 512 n)).mp hb)

lemma join_right512 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 512 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 512 * n ≤ 512 * (n + j) + x; omega : Nat.mul 512 n ≤ 512 * (n + j) + x)).mp hb
  change Bit d (512 * (n + j) + x - 512 * n) at he
  exact h x hx (by simpa [AtBit, show 512 * (n + j) + x - 512 * n = 512 * j + x by omega] using he)

lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 512 sz) a (Nat.land b (low (Nat.mul 512 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 512 * j + x < 512 * sz; omega)).mp h)
  · have he := (join_hi (by change 512 * sz ≤ 512 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 512 sz))) (512 * j + x - 512 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 512 * j + x - 512 * sz < 512 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 512 * j + x - 512 * sz = 512 * (j - sz) + x by omega] at hb1
    exact hb (j - sz) x (lt_of_lt_of_le hj1 hsz) hlo hhi hb1

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

def ceilLog2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, sz =>
    match Nat.ble sz 1 with
    | true => 0
    | false => Nat.add 1 (ceilLog2 k (Nat.shiftRight (Nat.add sz 1) 1))

def compact : Nat → Nat → State → Block
  | _, 0, _ => ⟨0, 0, 0, 0⟩
  | 0, _ + 1, s =>
    let rj := Nat.land s.1 (low 216)
    let bj := Nat.land s.2 (low 216)
    match Nat.beq (Nat.land rj bj) 0 with
    | false => ⟨0, 0, 0, 0⟩
    | true => ⟨1, rj, bj, 0⟩
  | g + 1, sz + 1, s =>
    let n := sz + 1
    let half := Nat.shiftLeft 1 g
    match Nat.ble n half with
    | true => compact g n s
    | false =>
      let cut := Nat.shiftLeft 512 g
      let l := compact g half (Nat.land s.1 (low cut), Nat.land s.2 (low cut))
      let r := compact g (Nat.sub n half) (Nat.shiftRight s.1 cut, Nat.shiftRight s.2 cut)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, 0⟩

lemma compact_cover {c : Nat → Bool} :
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 216 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 216 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 216 ≤ 218 := by decide
  intro g
  induction g with
  | zero =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      have hj0 : j = 0 := by omega
      subst hj0
      unfold compact
      dsimp only
      let rj := Nat.land s.1 (low 216)
      let bj := Nat.land s.2 (low 216)
      have hvr : Fact 216 c true 0 rj := fact_and_left hs.1
      have hvb : Fact 216 c false 0 bj := fact_and_left hs.2
      cases hcl : Nat.beq (Nat.land (Nat.land s.1 (low 216)) (Nat.land s.2 (low 216))) 0
      · exfalso
        have hne : Nat.land rj bj ≠ 0 := fun hz => by
          change Nat.beq (Nat.land rj bj) 0 = false at hcl
          rw [hz] at hcl
          exact Bool.noConfusion hcl
        have hex : ∃ x, Bit (Nat.land rj bj) x := by
          by_contra! hall
          apply hne
          apply Nat.eq_of_testBit_eq
          intro k
          simp only [Nat.zero_testBit]
          cases hk : (Nat.land rj bj).testBit k
          · rfl
          · exact False.elim (hall k hk)
        obtain ⟨x, hxb⟩ := hex
        obtain ⟨hrx, hbx⟩ := bit_and.mp hxb
        have hx218 : x < 216 := bit_low.mp (bit_and.mp hrx).2
        have hrx0 : AtBit 0 rj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        have hbx0 : AtBit 0 bj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        exact Bool.noConfusion ((hvr x hx218 hrx0).symm.trans (hvb x hx218 hbx0))
      · dsimp only
        exact ⟨0, Nat.zero_lt_succ 0, hvr, hvb⟩
  | succ g ih =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      unfold compact
      dsimp only
      cases hle : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g)
      · dsimp only
        have hgt : 2 ^ g < sz' + 1 := by
          by_contra! hh
          have hb : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g) = true :=
            Nat.ble_eq_true_of_le (by rwa [diffuse_shift_eq])
          rw [hb] at hle
          exact Bool.noConfusion hle
        by_cases hjh : j < 2 ^ g
        · obtain ⟨j', hj', hv'⟩ := ih (Nat.shiftLeft 1 g) j
            (Nat.land s.1 (low (Nat.shiftLeft 512 g)), Nat.land s.2 (low (Nat.shiftLeft 512 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', lt_of_lt_of_le hj' (Nat.le_add_right ..),
            join_left512 hN hj' hv'.1, join_left512 hN hj' hv'.2⟩
        · let j2 := j - 2 ^ g
          have hj2 : j2 < Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) := by
            rw [diffuse_shift_eq]
            change j - 2 ^ g < sz' + 1 - 2 ^ g
            omega
          have hsub_le : Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) ≤ 2 ^ g := by
            rw [diffuse_shift_eq]
            change sz' + 1 - 2 ^ g ≤ 2 ^ g
            rw [Nat.pow_succ] at hsz
            omega
          have hv2 : Valid 216 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 512 g), Nat.shiftRight s.2 (Nat.shiftLeft 512 g)) := by
            constructor
            · intro x hx hb
              have hb' : Bit s.1 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.1 x hx hb'
            · intro x hx hb
              have hb' : Bit s.2 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.2 x hx hb'
          obtain ⟨j', hj', hv'⟩ := ih (Nat.sub (sz' + 1) (Nat.shiftLeft 1 g)) j2 _ hj2 hsub_le hv2
          exact ⟨_ + j', Nat.add_lt_add_left hj' _,
            join_right512 hv'.1, join_right512 hv'.2⟩
      · dsimp only
        have hn : sz' + 1 ≤ 2 ^ g := by
          have := Nat.le_of_ble_eq_true hle
          rwa [diffuse_shift_eq] at this
        exact ih (sz' + 1) j s hjsz hn hs

def probeClose (r2 : Nat) : Nat → Nat → Nat → Nat → State → Bool
  | 0, g, sz, rStep, s =>
    let M := tiles g (low 216)
    closed g sz M (advance M rStep s)
  | d + 1, g, sz, rStep, s =>
    let M := tiles g (low 216)
    let s1 := advance M rStep s
    let f := compact g sz s1
    match Nat.beq f.size 0 with
    | true => true
    | false =>
      let gf := ceilLog2 12 f.size
      let Mf := tiles gf (low 216)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 216 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 216 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 216 ≤ 218 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 216 ≤ 218 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 216)) rStep s
    have hs1 : ValidM 216 c g j s1 := advance_sound hN hjg hn rStep s hs
    obtain ⟨jf, hjf, hvf⟩ := compact_cover g sz j s1 hjsz hsz hs1.1
    let f := compact g sz s1
    change jf < f.size at hjf
    unfold probeClose at h
    dsimp only at h
    cases hz : Nat.beq f.size 0
    · rw [hz] at h
      let gf := ceilLog2 12 f.size
      cases hle_b : Nat.ble f.size (Nat.shiftLeft 1 gf)
      · rw [hle_b] at h; exact Bool.noConfusion h
      · rw [hle_b] at h
        have hfsz : f.size ≤ 2 ^ gf := by
          have := Nat.le_of_ble_eq_true hle_b
          rwa [diffuse_shift_eq] at this
        let Mf := tiles gf (low 216)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 216 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickMask_spec (g := gf) (j := jf) (lt_of_lt_of_le hjf hfsz) sf
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        have hmL : Masked 216 (gf + 1) (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut))) :=
          masked_join_sz hfsz (masked_or hsf.2.1 hmpm) hsf.2.1
        have hmR : Masked 216 (gf + 1) (joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
          masked_join_sz hfsz hsf.2.2 (masked_or hsf.2.2 hmpm)
        have hsz' : Nat.mul 2 f.size ≤ 2 ^ (gf + 1) := by
          change 2 * f.size ≤ 2 ^ (gf + 1)
          rw [Nat.pow_succ]; omega
        rcases hcases with ⟨p, hp, hpiff⟩ | hemp
        · cases hcp : c p with
          | true =>
            have hfpm : Fact 216 c true jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                       joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 216 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 216 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right512 (fact_and_left hsf.1.1), join_right512 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 216 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                     joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
            ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
          exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
    · have hf0 : f.size = 0 := Nat.eq_of_beq_eq_true hz
      change jf < f.size at hjf
      omega

def leaf (s : State) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

def decChPt (palCh c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 3))) 255, 4)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 4 (Nat.land (Nat.shiftRight c 2) 15)))) 255, 6)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 20 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
      | false =>
        match Nat.beq (Nat.land (Nat.shiftRight c 2) 1) 0 with
        | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 52 (Nat.land (Nat.shiftRight c 3) 63)))) 255, 9)
        | false => (Nat.land (Nat.shiftRight c 3) 255, 11)

def decNcPt (palNc c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 15))) 255, 6)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 16 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 48 (Nat.land (Nat.shiftRight c 2) 63)))) 255, 8)
      | false => (Nat.land (Nat.shiftRight c 2) 255, 10)

def collect4 (palCh palNc : Nat) : Nat → Nat → State → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true =>
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      let bit := Nat.shiftLeft 1 ps.1
      let r := collect4 palCh palNc h (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 bit)
      ⟨Nat.add 1 r.size, joinBits 512 (Nat.lor s.1 bit) r.red, joinBits 512 s.2 r.blue, r.tailCode⟩
    | false =>
      match Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0 with
      | true =>
        let ps := decChPt palCh (Nat.shiftRight code 2)
        let bit := Nat.shiftLeft 1 ps.1
        ⟨2, joinBits 512 (Nat.lor s.1 bit) s.1, joinBits 512 s.2 (Nat.lor s.2 bit),
         Nat.shiftRight code (Nat.add 2 ps.2)⟩
      | false =>
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let bit := Nat.shiftLeft 1 ps.1
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        match Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0 with
        | true =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let r := collect4 palCh palNc h l.tailCode (s.1, Nat.lor s.2 bit)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩
        | false =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size 1, joinBits off l.red s.1, joinBits off l.blue (Nat.lor s.2 bit), l.tailCode⟩

lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (512 * 0 + x) = true at h2
      simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 216 c 0 s) :
    let z := collect4 palCh palNc h code s
    ∃ j < z.size, Valid 216 c j (z.red, z.blue) := by
  have hN : 216 ≤ 218 := by decide
  induction h generalizing code s with
  | zero => exact ⟨0, Nat.zero_lt_succ _, hs⟩
  | succ h ih =>
    unfold collect4
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · cases hb1 : Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0
      · dsimp only
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        cases hb2 : Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0
        · -- RIGHT_LEAF
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right512 hs.1, join_right512 (set_color hs.2 hp)⟩
        · -- BOTH_INT
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right512 hv.1, join_right512 hv.2⟩
      · -- CHERRY
        dsimp only
        let ps := decChPt palCh (Nat.shiftRight code 2)
        cases hp : c ps.1 with
        | true =>
          have h0 : 0 < 1 := Nat.zero_lt_succ 0
          exact ⟨0, by decide,
            join_left512 (n := 1) hN h0 (set_color hs.1 hp),
            join_left512 (n := 1) hN h0 hs.2⟩
        | false =>
          exact ⟨1 + 0, by decide,
            join_right512 (n := 1) hs.1,
            join_right512 (n := 1) (set_color hs.2 hp)⟩
    · -- LEFT_LEAF
      dsimp only
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      cases hp : c ps.1 with
      | true =>
        have h0 : 0 < 1 := Nat.zero_lt_succ 0
        exact ⟨0, by change 0 < 1 + _; omega,
          join_left512 (n := 1) hN h0 (set_color hs.1 hp),
          join_left512 (n := 1) hN h0 hs.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨1 + j, Nat.add_lt_add_left hj 1,
          join_right512 (n := 1) hv.1,
          join_right512 (n := 1) hv.2⟩

def Impossible (s : State) : Prop :=
  ∀ c, ¬ Goal 216 c → Valid 216 c 0 s → False

def reject0 (d r1 r2 : Nat) (s : State) : Bool :=
  let M := tiles 0 (low 216)
  probeClose r2 d 0 1 r1 (Nat.land s.1 M, Nat.land s.2 M)

lemma of_leaf0 {d r1 r2 : Nat} {s : State} (h : reject0 d r1 r2 s = true) : Impossible s := by
  intro c hn hs
  have hN : 216 ≤ 218 := by decide
  have hvm : ValidM 216 c 0 0 (Nat.land s.1 (tiles 0 (low 216)), Nat.land s.2 (tiles 0 (low 216))) :=
    ⟨⟨fact_and_left hs.1, fact_and_left hs.2⟩, masked_and_M hN, masked_and_M hN⟩
  exact probeClose_false hn r2 d 0 1 r1 0 _ (by decide) (by decide) hvm h

def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 216)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
    (h : reject4 palCh palNc d g r1 r2 height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 216 ≤ 218 := by decide
  obtain ⟨j, hj, hv⟩ := collect4_cover (palCh := palCh) (palNc := palNc) height code s hs
  unfold reject4 at h
  dsimp only at h
  cases hsz : Nat.ble (collect4 palCh palNc height code s).size (Nat.shiftLeft 1 g)
  · rw [hsz] at h; exact Bool.noConfusion h
  · rw [hsz] at h
    have hle : (collect4 palCh palNc height code s).size ≤ 2 ^ g := by
      have := Nat.le_of_ble_eq_true hsz
      rwa [diffuse_shift_eq] at this
    have hvm : ValidM 216 c g j
        (Nat.land (collect4 palCh palNc height code s).red (tiles g (low 216)),
         Nat.land (collect4 palCh palNc height code s).blue (tiles g (low 216))) :=
      ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M hN, masked_and_M hN⟩
    exact probeClose_false hn r2 d g _ r1 j _ hj hle hvm h

lemma splitAt (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩



def initR : Nat := 0x8000100000000000000000000000000
def initB : Nat := 0x22a262200000000000000000000000

def palCh0 : Nat := 0x2527adb3a832abaf799ea953a430336b31a5995f3ba79fa6a0a33c2b2da277a12f4d3736454a35675197633834839b445b438f81856c8b9d39893a4973934b90746287408058413d607f64953e573f5c9a7c847a8d985647509c914c5e944f787e72704e8c4854966a6e5a764692828688428a52
def palNc0 : Nat := 0x29a6794aa4afb32730a23b536ba9ada02533773699449fa5a32b5f906280639751316c3a384d345b3e7ca78f37679a85358345438140a17458938b7e732f492d9b606489874b787a845639725e963f989d9c6e4c7f415c50948d76548c574e868a823d489547705a6a919246884f4252

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 6 4 st = true) : Impossible st :=
  of_leaf0 h

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 6 4 height code st = true) : Impossible st :=
  of_check4 h

private lemma not_goal216 {c : Nat → Bool}
    (noRed : ∀ a d : Nat, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true)
    (noBlue : ∀ a d : Nat, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) :
    ¬ Goal 216 c := by
  rintro ⟨b, a, d, hd, hlt, hall⟩
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd hlt (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd hlt (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))

private lemma closed_to_case (hclosed : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9.H1 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h97 h109 h101 noRed noBlue
  apply hclosed c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hrx
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 123 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl
    · exact h104
    · exact h123
  · intro x hx hbx
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 93 ∨ i.val = 97 ∨ i.val = 101 ∨ i.val = 102 ∨ i.val = 105 ∨
        i.val = 109 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 117 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h93
    · exact h97
    · exact h101
    · exact h102
    · exact h105
    · exact h109
    · exact h111
    · exact h113
    · exact h117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b1 : Impossible (0xa008000900020000000000000000000000, 0x22a262200000000000000000000000) :=
  k 6 9 16 0x3165476ff02b62f5b937d4b6de5d6661b6e16c5c13c5ccdbfd4e17e1608a507458217f8de6854ad0bca9a8d4189347ef1ca9fc0578aa74395049caa9c9ba51e5a9f598ff344a732c47692a056b779acddc8544115caa1eabb2f32a712e8b6fb9e7f15694fadd07b37146ba50a51a9745da441b725aac2fc2d8b4a6091f55c12ac1caa0d7354ebca881e6e09ac49d6d5cd5f158e4cf13f075b7af1e217695c953e4c56a403e4912e406b99ada988cf317f96ab612a6d5d530dca69535a13ae5688bd670997ee8a5e8dc5bd4d06890afc7f755b16f4edfab5f44941ac788fef5a354513b170cf27e2bbc5af35e6c570c4512c7245c2b95ac785fc4ebb62a6a57bed13fab29a143cd8b95a65829593594dc655eacf93753a5311924afacb1f3585b9665ea51bf514da201ca4ab858f13c92a73af958f13feb32d82ede2f55ea00c99aca84b2a6c351656906ec937a5256b17c4c72c425ea4015456159295e24ecd4e170ce89d289f00d50fada870ad29d2957350ae6b5c8563077278e50ebe003e564b978bc4d06e2d86ee4c2846c59b38632178f39a94b1687fad152a57b2e69d334491e6159e6e147ffeb15d14310755e8d54ce808fb4952aacb4c8eda2c8956a1d48ab62ed279f41e7b256f2a40e6b24c526656b170ce7689d0e458f39560b7a55a52933ade19933352231413ccdd355ba301993 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b2 : Impossible (0x2008000900820000000000000000000000, 0x800022a262200000000000000000000000) :=
  k 6 9 15 0x85a90a17eb736a8e4d38304e55b16e3593a7c1b26bbc64199a81f734abc2d188c064924e16bdf120c31ac79b32481e54c1cd7eac7828f3a1bc08312115719fbcab864cb09b6147d710173588dd9ae44fa743f1319d395310b96a6c933f4f839ac94898537e278bd972adf683701a24d195e2362e320dceb99028892f145e966b997a3018975b47f3d18fccaf763f0bb503d698f2ac922014ab15aa79b18f8c88f0b41dedc5b34e4699f3340ff67acef6cd22bc5b14d4c0645f964d6ae6b4a33579e9d0b4a6db6974687e38ab7c29ae65812d3539ae32a48b73cccd5d39aef422f0bd76a02c9ea5fb3ddb55ed227c9d8afc17dbd138ce666974ccbd180f12e45bee68160bacc397754bbda2321d90e072b7ef9253f930d1181f99362370cad386106633705d2339ac4980d9bdd30316c2c45401cd6a309a75cc94f34cf2898451c3f5817a9f1913b5a77917f5008c11e2d09b4492366c5a5714bcd51c0d53ff3f5ba64a2462e6b8c88d11b10f3c2c4692b9e0c939ac06b9345bb94f4460dc80938cb7706e40e9fad77cce64a969b4034a772e49993af4973c403720a392d8b2adb28b46ba2f24f534ab332e6f6cc08c833ef02cb99ab14393b0af59d99b84d46f963c498e6eb54977c188c00b4d16dee25a2655c97ecc2b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b3 : Impossible (0x2008000900020000020000000000000000, 0x800022a262a00000000000000000000000) :=
  k 6 9 15 0x18b69b266358842df8345a513e175584daafc9c2fc68b0cf2c8c49e34a01dba8e53a711e32ae54ef5ad4856c342ff1da7542ba2ed38b74ea848ab61acd200cd333c935588d94e8c2b92d0b455ef4a034511a28ad02e0bad31eb964ad62322fab11b74b44a08d8bc799170beb3a45a97cb971eeecc12ef1911833d985605eed6293e332788f76c5e0cc9442160361c1e290e3cf1356705c1ba0884f16236e9edc4688d59c56495ac8b0446ab38bc46af04f0c16437662b62f23828503313eae1f542bd18965586653a305cb88e960b9062f17436dc0c5c8c10bc10bc89e814e2926e486df031694e8b1acf275cd9ea0dc045e2362f45a34aa022188dd9a224d3ae4482312fcb871984f175a32789c5d389715ec856b01e27e6e9e09c8d8af12216beac16ebfb7b488c0f8e9c4216537472449e2df6615a538cfb7c7cb95babbcc569876713054e3bd72715b73d5defc4d1e3edc0f15ab588c8703 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b4 : Impossible (0x2002008000900020000000000000000000000, 0x800022a262a00000020000000000000000) :=
  k 6 8 12 0x172274395eab5a849abfeb3bcc05562f2abd993e26499a952be88d385a0faaabace9ccf11a17853550a5532fac24d735aef215a732f89c3040cc4c8fa8558f32f8a6493689e8f89dad5ae19c13e5ab79adf02b5c9502ae9caf2a9c2b43d568b56ae95464d7354d4d29e24cf43dd86be5da606143913a289d0b76e5349bcdfe5b26bb8575590d328e9c0f650b97c2e1a8fb918f11b65957d5924855e8a67b5345bc786c8c595f4b23d1a1699d6fc9b3c41f3acc8d1c0c4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b5 : Impossible (0x800002008000900060000000000000000000000, 0x200800022a262a00000020000000000000000) :=
  k 6 8 13 0x6a997c5d18fe1282f4ad49bfa804d731a0fb731b23567a379ba24f35d43271583c5ccb8265f574715ad63bde1aa7420dd88f4c9c3c4d1a53f9a2794b53ba3cd9bfa801a807a69479b678821c578bc5e6f30c363244c47cb559179739cd538b9e612f478b66f61a07b61b5dc47833bb3a6f4d8aee935b930528677674de9b15dd26b5199305d9ace4cb10fc4643d23b53ba3cd9ae3bd21c94f93888e1a7e3a688ffb90e21c24722840684f4e2b878bb0d21dc2f4ed294267a3d55ba3b27704c7f2ad8a61a43b2e7b38cdd33261fb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b6 : Impossible (0x800002008000900020000000000000000000000, 0x200800022a262a40000020000000000000000) :=
  k 6 9 18 0x6426b16ede6fb2d4d16f9f29be10605eab60b9cc5eace123c89816691385e49870b6459578ac7e1693a528b870febf3609c331cf97c3419a8094c510ca6c30871939c905ae9a65f16906e2b06673612bddb90eabd4bd7aa29bfdef23f9e9ca7c952272bdd9d564355b54534cbf578fefd9c92a04a8a8ace2fba664e942967f910e860331ddfcd5e192f2f5cc6f974d1190ed8698d5aff9c56734e6de486243fb29b34fe788ad66f560b239975586ec4690e21ef94d38bcc90f1733de9de6f3fce526591eabe1a23f9af17dd36a6536694fc393678934719037d17c07224c571361db29a4a17cd653786ab4771b0cbe8a2e3264c506727250be6b12651bc5f391761b65c1ff178fe9a48d1fd74f16e2d5185ed86ff714de2cd156bb0c9e806053b2c4690ea22e66b12755b94854a42b7988d0bfc78b05c4a899115633b71be5a7066267994d326b9f2d134c19af79327f91205feb64ecfc819f2e8fa9c5f4ba7baf4a0c21dca6cc29e2789c137ce241815eaa9fc516b582f412f9217bb2cf352a06fc4717ae78817e8d2991ed0b14d97b2f3be6cfa5118934405948f13874cf8fd7079cc84655ae4af4c95f3c34d661bd3305f538ae1bae2449e27a78270ce320703e33edc49a2888cab22fab (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b7 : Impossible (0x200000002008000900020000000000000000000000, 0x80200800022a262a00000020000000000000000) :=
  k 6 9 14 0x11a4bc107793be188584d2af37c0c52341fee9ccb567534cf9be0eb96242e14e8cbab4cf5e0cc4b94932e9a7ac8330532fc5eb3a712c776fb44b4e65e264f4ba7eac9265cd7ab47c4eb20c12e19c13acc0e3d540eaa3bb51be50403bc77f940ac16eec495aaf01543c001a0d41a054486cfab07a8950b51a9350f51996ed42b46665a53248ef6f847acd8e4a9866080cd86d970c89e6b0639c391eab862281252f2ace2b1cf9fc341aad8bc1b9cdaac32640656774959dee64a77f570cdbef8b253bcc9598d61933e19c31ddae55837936e1a949499e433228da9a1649c39f7fcc564759a148a0672982037866c3566c3719a0583322fab0fde8d6a1cd62c19190625219e58a95e8b55b47f970d06ab60fd2e534cf8628c176fa73a8624d82e94d3857258a4c972acc29ddd86c3314495b9d729e485695ccb518e428ef32d278a95f8b1ad0b8cc64c9c674e649ae33a73200d725dd1fd158a4c9fcd0bf4694e0647b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b8 : Impossible (0x2008000900020000000000000000000000, 0x20080200800022a262a00000020000000000000000) :=
  k 6 9 14 0x1a924b9361a23d1be7cd7642932e39cd061b759bc7825cc1736e35f730a6b982f25696db04c6bd2685b0d458cc9d29458d779e1a0e33193268f06e2cd5ad2735c2940a8881af8397b4d46db980d46888a51a64d29c0e1d6e3ffe2417058ffc806e6236cb8483711896a3405a749c0fab59ae792c9057e4b3633234a517ab358a55eac328b59ab4179d433c6b371254998bc19856c93ae4b42e152f254a9e704d481e2352b1a62942ef283e1b262fae4304ed6d5e8c926abf59ae178d9933248ae36e99100ce09897d5c64113e8cc8c346baad8277bb15fbcd1a30d11d7314811110b76cd28e2f2e65ddb2d0648bc97c085acd9c0d9277acd73e1bda51866858d7291afc3dda074a557406481da469e156a30392d86b9e87449b98f65a5476982693b4f16858d6a9948d3e19b334c9396d21790b1ce1207c146c992f768949f3cd546997319df53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b9 : Impossible (0x2200008000900020080000000000000000000, 0x200022a262200000000000000000000000) :=
  k 6 8 16 0x46103af3860b5489855a2cd649aa1ce1fd5fb366c32592444d7c31a70c1e101c307fa7cabce1262ed10bccab4588432dd2e6ba5f21034a20963d51f582d80b5a2a9ea0e9c0d85227e3467cb85598afc054bb73db840f0c0e4b24bf179ee44ec5358d37a68937e5aec0c96153435e29be5c951b8e5474f965335e345a0b579930ab1ad8685f6455637b9879af36cd71c72b5a331555abfad64cd46dcf26a9690e528e40aaaed6c015d8e70f5439c2c3eed81e962b8461f99f325a3d93d5956ed1c88d6be5c28a63913fb0c699f27e68d11aacd2cdee744f8604d0639e39278f4583f204fb71cef75ae064a8795e25b53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b10 : Impossible (0x20000a000900020080000000000000000000, 0x200200022a262200000000000000000000000) :=
  k 6 8 13 0x13b46bc1eebf0bc3b98284de1e5613796e32eb67909b03e1dcf0f72b4122387cb35e3bf315a05d0e0911c0debe284d81e28584de1a2e174665715aad0d85e08cf2bd1fd75b487eabc9d107ee6f91a65604d54178106c54abf737cfde79e38d3cae2ba26092a0802f07f502e15fae9d96a9707dbf3967ea2735c481c46fcfc8a6a2c961594d46f0a63def95ea83a6ad45623b9a05c69c0d4bc592f031449a6d8ae17d5559b8a936d19824ab5264dd46f358af9f031834319f3e4907c57d4c6b494aa25ca9f73e4c1c294bc52af0a55e5604f4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b11 : Impossible (0x200008000900020080000000000000000000, 0x200200222a262200000000000000000000000) :=
  k 6 9 15 0x43f7d650bef5543e8baaa17d6ab2ce468cec68d0f303eb31aed7af57fb5b87ba22acb33ae938d5eee7e3351bdafe89ddee33194524f852962bb05a67123e76a75d76f8d76c2dbed3d76cb3919d70b6fb4f2ad76fd6adfff4b31daecd6074d1ff89c776d4c71fe2433b878e39410c0d76c303c7d98cd7f28dc6877e232af4bbc88e3c2edcab52de9a6601e4abe129e3aa98feb551daddda9c3312cf15f857a97a39e76a399271639d3c16c9744127cbc7b25fbc53939d759ca8be521fb857ef6a15e2448204b52fd46ae709f35eb9434a4c66c97a595759860fd7e3ef55fbd54b355e649fb350a4f84aa9f3b9c35e3ee76a93d2cc6135fbd514df28bf368976fd0fdd1384af8532de8d22968b35631fbd366909498f115c98eee1692a3706a4caf9a3e7a5f0f29d777b92719fdafc55cba13d3d5556a627ca7581fbc4813a2679e2efc3c813d3aed43de67220af12d0b44440de9fd6ab6a15bf24f0bf028ab52f16eebb7cf0a25d1bdd95759438e449c6dfbe4663b5dc28972bc732798fd6d8e1e53351e4d19d46da88c77e6b25956f4f4b82609bc957c0b346f118246776bbdc89e0fe4f4f17bbde5ebdceeb987bc481783c6daa0ae59fae9eb223842b52e66faccdcdb04c6bb5d8ad2cfc65998ed66373f98a890298271f45e1452e3bbc668f9e53ada87f2c7fba1db98e4fbb163911bd3d2d6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b12 : Impossible (0x200008000980020000000000000000000000, 0x200022a262200080000000000000000000) :=
  k 6 9 18 0x3ce045820f18e55c09d8d4db9589fb354d33eb07aa7d913c4654cb3b4c598d9a0a8b7c4f2358e5cc29a0cf9e2f658b1e1647f09c7fa04c2ba0f170b8a518ccdbf865312eabbdbecc3aed9a720ad9a26dc523df97e7d78b2cca986eed76bb6abc6d8daccc46f4c7287c6d45badb970afd9e13ddb5410cdd96cb315bc90045b8599ed6793cb3341a1433ba2794f928785e3cc54bb977cc691f658aa1e5c3e3f31dbd97a7636d395f6b3e78a04c46838ac9279ca70495a843cc4eabb554f4aa7197a22b1c28594563ed645d568359b8795ac5c32345265f8ae1466df5591701067ce469570bf9285c203d50bc79d2c1d0a09c2635bb8886df096e192c2b4cc0d0604f59c0d90a76e7b067e2b58a11ccb3fa9a5aec56ab7248cfe899e6bbff5fb3c262ae5c55998ab379662b4f3c01b6f9d72ab5b33daf29fafb73cdd751bacc67f44df6facd3fad36857f5bacf2bed704eb6cb7845659fd06ed46eb72cfd6da2633badb2de32a342fca226b3daf298cf66805e3685269f5fb3419b395a3b66b8ed61fb219601f2bc53cd926b6cd385e9a1784f76c5ebb4290bc5d6e79b1e68b50f8262acdd09fb854d72ced3770bf59a0da9929a5b9c2d5ecd7021f8bb3357e7098c62f9085c0e59824096499e38cd122ae2f40ab2342f958b1576e24d4c94af99bc7a2e1d47ca24418d7eb0344afcac2ba27cb6896fd26e17982546e4deaf6b5aed0a423cf1e8cf36ad679857e7c3e515a8dd2789199d794df329fe793a938cca704f6b9dbdde4b8e8b2119f2bf780635db00cf3cd330a61fba140e17884815fb3850be14c3f3c5080bcd3c5812712e09fd7a3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b13 : Impossible (0x20000a000900020000000000000000000000, 0x200022a2e2200080000000000000000000) :=
  k 6 9 14 0x35a0a9f3de2b1ce9f84066999c640bb05552c92a5cc4d696835af33a4f563e6b4b5bf33a5c4d76e9053826793cb934ca9f193e072b635b6c56fcfab41caaf79555b635f9f0e5449a0db6d96db5482b62e55015f19b2c142b1e7636eb9b2c6eb3c9be7a1eaad4c268902b8ae6b9a7ea273cacd02fa5b938c85f797afc98ae9505c09e9735d8d0552ee6e646bcc91763611bd1844a5e536675b6540f93d094b826034585e1aed1ac4e459972e078de158f359afb659bf7b4857c5e2f2cd4b65bea17911f389eb399afdfc877ff7d64c01fc048a5de54f0278a05d49e6db9c05d5428bb296b5c56e374905e76ddff1bad66d92c6f04c09e96831fdaaa9ec16f15c5a278dafc0a75b71447c4d4bf513f70d42f92e17c82b89ee50e24138fefeb6db1b47f70be4ec0ae2744e098ff7ef5270b92ae57d79a62e511e9e6adfeb9da7577fa27159a81e07f23503c0efcf26c65008f280f03967a3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b14 : Impossible (0x200008000900020000000000000000000000, 0x200222a2e2200080000000000000000000) :=
  k 6 9 15 0x928b711b8d757599ac92392a61e0050ffeef7037288e13eb9a6637c1a49be53ea69ee4e8e7ddef3f7b360f15f96c978fb9192f5237aca376a5dec728aa098dcd56b1f35d4831fded6bb7021f971ff4bcdfea6980cd60727357ef87f57299ae599e50230355a6be1f98f7e1ea66ad6d4cb654e389d8b14c30f1386ec9dbc2b62d070a378f1768531789b16a59578d29176e68dd76aa9131af194bf0ab127d5fadf3aed0af6a17f13044b52c1410dc28d287dafeeb8fecf217bf0299e47fee7c2d76c4bfac924986e15c5f1600feee99e42fcdb030a62a25d1391c138dbadcd9035b8a5acd04b576ee04ee7fa96a4b3b5db2d8a961254bca7ab6368f38db04d4956c800f2950e84c5b5361aaff1b80b708cc1382d2a7ea83eae179ba4f3452c3bbe9644fcb9ae55c6b254bcce172ad57e9cd66599a01180f328b342b4459741a24d07a5a6dc22be6b4f3e659d6ed4d8b7a6aa158ac963a9156c58ab1e6ba5e07d5d8d14a1d56cb2289be0cd945a267fc88e070b105603858f64b1e74874263b276b0ac79e8d6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b15 : Impossible (0xa0000008000900020000000000000000000000, 0x20200022a262200000000000000000000000) :=
  k 6 9 17 0x6ed36f597e19176df339a6cdb9d65769b0526dc298d7dcd56ad0dfe349c0d0c83049e13af81bea230cf8f87295a1b25219065bfc2b3a5a0a6ab56ad214fb9de4d97921bf12bb4e931ac098e794ab5a3e645d6ab528af1262945d268582f84c87e12c148bead3293526da7fc7a3209414cd5de7453817b381a255ed555d88cc0b94fb0c80c866abe4c51b4d8ddd0133901912695f0e89caa3142ad6e254ad17a8ca33a729d541352b0351e15d74b46f55a6b77aad94a563588ebb64b0dd2956e93a27c3d1aaa1588debe19a578d86f9b4952d2dbb65feac49ba5c6d5fc19cd30d81ca7ab02df2c356f335ea89342df3d5e8d9bfa833212944c8a0775de5b6bb312f576f77bcd1249311ba7e837d0d1bc0ba27c395ebc72bb647a7bafab7926daf3f52a0664485f8feb79a1bdcae15ee86cdb6ad78a05ff86c0af595ee15c4b24bd06f1222907dfba0c5ff8b40814c4b49e8e55015e8b57bf5a2952ad0bb4a29b7c66db56f0a7a95bd47ea45a4f0b9a327b58aad3929455daa97ea95020f3d4cd1937a2d67981aa4cf20b0364bf0d49b162a043ce36bd79afd9f4db23a6e9bd213596e62a3c9c85e55fd604eb377f805127b7444855ad06b29a5346b85025e24f8614eb2258a8a89088034948b2ac6b5ac19f4d9c8ae5da830a72b5e9f4db4daedcb9a9537485f655912654d9e1ddd48836e604f151bead4bf8e24f1652dcf17b9e283751925f8bdd2b1acf990f4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b16 : Impossible (0x22000008000900020020000000000000000000, 0x8020200022a262200000000000000000000000) :=
  k 6 7 13 0x22da5284186f9e69bb397c39765f90243205c99d37e3fb304b0d7e7e42ab7b0dcafd9e33b4cd1502d15f6689137268b25e09ba979e2d3b4a536b05a55c3355b0d0bec370c0ca532b15d0b5e3361ab4c376b04d465a6d30d7e6e5f92282787ecedb6dcd76f9dcf31abb6bb6092e3f299f1fd9fd7bb4c6fb7064b3121521a66c6f8c13c34a60b606813c4d560b741735ad56f032eb4bb529ed6a3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b17 : Impossible (0x22000008000900020000000000000000000000, 0x8020200022a262200020000000000000000000) :=
  k 6 9 15 0xc5b2b857435a6f6bf86664e5243a5b4b52fc5dfd40d5af4b39a7348b41a784ef769d0cbd13c5bbb6e9a5aadae3a1932e70a0d235ac9e4d334a774f52429be8ddad2827a5b85f295253e719e91499937e6bb4e8a5e187090735b5f649bad66951397a68afddd8dcf14af7ee8321d57a92ae95eaa73edf524cd6fd2e4682d4af481452e0b4169335af968574a6e96ef22cf12c198ed874a039395a206b7ae8bfc45cbeaf62becc1bf2d1cd66c16e2e560cc1cbe4b4660b78f4dc76a93555ac99b7345f6e39c2bae17dbbf38b851a7e66d267c31da74a388169deab51fcadb9a51d34190c09b654e54492be8b61bc7a83afecc550c36ebdaabda2f035becd28fcc16ad58e9c9d151f9bd34576e57139534ccd11eab448eb46cfb30ae53cb548430cd5fd29e56b4dcd19d2d0cd3761bd4e5d97e44439a8a434ca53abda2f0f1a55d4e94df9f6d72abd3ca27b31af144986bf391d66c6fb345f0a095d8fdceb4a4a6b4459f3472f5db57ed6bb6063348a4d56598e44b555ac9217ce6480b80e53d5c2f5f35031db6bf9662ae5eb35d36749a9704f1e99ed2d1336e74364b8e8ae7a8dac55fbc30ceaa59d8f5cff62d639a285dbcaba8daad32f2c1cf66eb87736e769e1cb4cbed6a35dba4c99a0e72e972f2f6377dda4cddb64aade935270378fd54cd15fb9575db55dafe59ba44b35a0342b2bd6b1ad56854055bddc76b16649a62f13c580b5d33c5818cd22935dae786e96693556cb12e47a3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b18 : Impossible (0x20000088000900020000000000000000000000, 0x8220200022a262200000000000000000000000) :=
  k 6 8 14 0xa5a37ded1bedf713496b3637890a361912ebcf4f251bfd46f5e7f5fe6cb8de395a093d3cf851d127945fea277a69604c7f62a35ddf4919872886db446ab78ac861ec09ded3e11c96792355983396647d2ef17b5711a47049af966372a071581331a6a1598d22cd9fd6aa2435b4b6f765c41ea4c6a0cc98e4733def76439e9d2a8e0872ee7cda8f9b7ffaa93b5e80dc67f5aaa06a092998135566ff34c80c419b3d2fd9e2eac0f370317869bc833e5ee7ab07a22e7f5fad8fec7beabcc9dfad8ffb9a1785b5de6f379de71b4460cfd44fe479a2fb9faf1fb8d9e5ee6dcd49cb3d18acb7f5f54af4805fd7d6ab6392e21438a23b997076c09adb9a8e59faea66947a58d619d20aad057d5b9ddee59f2fae93e54af4b526a9a66ada669142173b54f85aaf90ed36653464d7b5933 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b19 : Impossible (0x2000000a000900020000000000000000000000, 0x8220208022a262200000000000000000000000) :=
  k 6 9 16 0xa15fb94dd7681e7ddbbf7129daa5791aa409b344a715aa81e091a70c86a366bab78be4682e6de1dbec8787b0278b74e092a688ad57862fd4e0436695d56ef32027bb824e947a414dd7a350e05c56acd26a9e669b38bf502e99c643fe7dcd613dcdf395dbfc0990e89d67298412e13689c3b4ead2ebac9777481faa4b350673405ab704e88bcd4db857ac81e1378783fb5d15cd30481e0a7582e13e064e99ead46f37ca95fc5c2be64fcac2f8522e160605b6d062b09a87c0cd50f921aefcf8694d76b5176a10254e4f738188d46f2407e579b5f395aed1a7c302643fae146f0215a8bc3bb953b7d8e473032dfe7cc8e3fd11a0799321a9413c324cd32053e4f1cf843b7dfa997f521fd74cf53b5ccbfade39f0867343f6734327cdf69b3ca6a4f4bf5b2ec50dc468970af28541baade380caa49827d42ba1a494ae4119d5fed7b3ce46b121c494cc0bf5e6f4c11a041bdc930a62b25f1982454abe53735586f9524fd556f0fd6055fe7814c6bee6e9721144d9532fd96ea362b7e8b44673b5d28cc49f2d9246e39127ea236f9c2e8ea98a6f96c92371c830498531cc539047af06e71902fa029daf40be80ae05faf08da14d798d62961ba7b09e527924feb05a0df96daf7eb45b84ceae6fde8cc09c3e5030ffa3e2d568503bdc47a8560cc1526b7702e7c6cb530ae6b0488d867dcd2695e0c49b6bbc2e2bf4d26f6d02e79c9623416b7711a022b02765d0a3a1bea31f311b35da997351cb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b20 : Impossible (0x20000008000900020000000000000000000000, 0x8220208222a262200000000000000000000000) :=
  k 6 8 14 0xb1a743b741f1fbcb7f5b7fa91fb9d0d69f3d2cab45ba712f9b528e9f0d33cb2dd1982d56e0b44b49aa7bc84d51817e259ad3bcc0d51c651bc83a7c345abb4f9a594d7e4b303f172bc7636470bf796f6a7cd2cabb1afdd4e4c3a70c873cf1659f50a75f126cb7fa8e5ba3db54e74e89fd7642f0522cd3b7bf30595519d3c264a07f846899a42fca53e0fd26e53dafe919956f9dbc4efde6bb207d966946fc43457daa300b99a45ecbc6093cfd71949b37f86e72cd4615ad30551a8c2a773ec884acebdcdb2076808a6fd6fcd47c3e5fbcd50f2e14d9e7d7b4a319a0b2bb5a8d8b4466eacf1f2dde0e456bb51cb37ce57dace9f651ee6f903fc7d78a87e2c8992d17d5bb5bcd34813b5fa245dcb47f5d9675a53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b21 : Impossible (0x2000008000900020020000000000000000000, 0x2020200022a262200000000000000000000000) :=
  k 6 9 18 0x18f8ecb0df1933b4daffc9f8e7ccdf672b00ef8618e08c3532b59331ad76e2b0d5e649b44c393c55e4d2536bc2c54abad650256bb385933152a61bb5f28556bb2f198ad1382c5267952be6a07b3527799546d767798d142a19948a0b786b58ab17951382c128ad68be02a19950378fe16bbdda2b9fe504a26a4c7699f296b1abc5529896d30dcae183b50f62f2f62d705eed0a0cd57aa8a64e199272b81b67f97b16b5278cc9b7136ea176b61a179578d76da5f96bbbcd13159a24d8a95546e5277ad39344a969a277a2e577bd5aed35c04ad546d68095abdddcec72603249ba5bf5ed2e5c12a37293bd69c9e3045a78bbb6d8d7036f7512d307d2727b4d9f02be1698ad77e4a6aa36ab72a36e92d77bb0ceab970462f2a27dcc16d5056d7d586619cadb22bf49aa8da2b4d6bc66a4db9b0d823f7f2047282062fceb31da606cd92a8fe5fc3f6714db21983e93f3db8e7cb6cca74a1955b4e486305b04f87e056d2fc72fc98698e8b05ab37860b7c72ba4632afeb61b2c7ee7912f4be6a1e3996624e921a52ab5da7912f4a529445a221d57f5ca4d779b92a917e01695394a287a021a52abbcde488490bd2d581e2ec16ca5288a87a021d5744ceb11a57b67d99aed784a615aa8aa0e4fd9439570ccd6c6d8390ca6d9e475a619f1b4559e454c8fdd0694f2b95d59a81851cdfef2b04eb99cd2e66badf26a1d08c98a83335b5ccb90ccc69ad82f5cf4bc581a5e4abecc09aad0bd4c35fe735c806746190bc4dc33a3c6755ad6a3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b22 : Impossible (0x8000900020020000000000000000000, 0x2220200022a262200000000000000000000000) :=
  k 6 8 15 0x927366b05a3cc9bdf7b1bfcbdd57f45a8b71764cc19e85bed3ddf149ba8c46e28f79a60921813d2158523c0c0bbe7b6d3396715cd2b7f7314e542cb75674b35c86953351daed76ea4160e43026abc5d6f45cac2a598a8f7d2f19a97b4937c601755c6e07f53f9beb56bd2e098262b8270f2ad379af15c5387bb5d81315cbfa9e90d3b4da6d25cc99be62f1aff3609d8ecf317e901705a87c21b33a6cb642b9bcc28c121b92baacd38bed48634e46aa90e46c51b37e06540073d6b7ccd7214ddcac771b48e34d49daecc6c2c64b9816627682d2e7794661009adf049260923bf054b9acd24e5233b1d82a2e1305466bb78663699ae5fc782e46dae02eb5a93c67f5fb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b23 : Impossible (0x8000900020000200000000000000000, 0x2020200022a262200020000000000000000000) :=
  k 6 8 13 0x548ffa54405962d0558946e93a61340b82e3331a538dba705b5c39ba567a93b5dad7cb2de888b6f7f95c184985cb972c6a9341f6748c9cd2c6833267d906068b7682bd1ad7c584d8c8d38b09b04b9dda44f954de3234fabf1e04df6fcd0a5f3c5422efa1ca6f1762e69a96b3756857822939566e33548835adf683319a14caea5d68c9e978b1784da6e55d9af3b56b09a14fa991eed24de9923549fa85f85fab8d3026734e6e5352e6b4c8b5e9719350ae05d298d791a148a7ce524fe2df6cd71a6a4e143e136bd5e3ab2ea8e76b9ea4d6bfaed765378f32e536f897850df2a0793e680b8262350fa38fc5c5b9d94d0afac6f1cc1c0b82614f8681749a0955a67c5e8c66d37327158e42f1c8d70bc88e8a31c85e35c92979d6642b826fb609f58d694e89fb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b24 : Impossible (0x200000000008000900020000002000000000000000, 0x2020200022a262200020200000000000000000) :=
  k 6 8 12 0x23257d8d8bc1bc64ab9e6790bc946f0bd699afd55e54d5babf95035a164b24830acabe5e5450f0ac89e2c8ea419b49903b2ceb4a62a4b1b78bb3cef4a65cc539400138315ac59254f5a0576348f70b0722e39b25a693540d02499f0d3397e1d66ed2658b2b0acab6e69983ad2f30ce1d2c17e3c3759a51a498f0acab41a67930335a79bafc482615fe4954b9d3866b3794298b55b2c4b91b0f36fd2a81388cb42bf83fa19c131be96dac370acdbc9bac0a0704c7fb0df16df432999d351e8d0ce1e0c8660787beb027091f0f05fc4f150f960265f0a871729ca9c0d172b8af8bc5ba62e151fd4c9643361fb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b25 : Impossible (0x8000900020000002000000000000000, 0x20002020200022a262200020200000000000000000) :=
  k 6 9 15 0x2d24de5363d7e5511ee79f5714a57555ac9bf2d5efc3bed38445cad473ce598ed93955bf46f064f345f3b91a4ebc6cf92d29a289ce8d225d49ad7f5e34dc0895e06d3704ea49bd3351a916beae5cd933503afac8f26b87cb57d763afc3c24dcacab1db2de022e574b57cb78099e21256b12cac99b735da2b55f2d5fb4f96f302bb6ab4dfc675aad1157d614b54b67b13f0afcac6b55b48502bb4e902804d170f55a2e50fe1559a5585345966fcf9712af36b1f518afe1c3341a66afe563d26d9701c3335f0ab4b9c0e1588e89350b49b030acd6a82b17ce7972c2904cd32cdf9eadd5b9fbe5abb54e63ebc7d8ffcd35789977b454e4c55ae5ad3a99a6098972361e325c17a9cb636c97f582c9fd40593feb51c135da09b1ff9ef9cbdf9fd78b690a418570521dbfedfab587baeec1e32432bfac09faf95a44f9503966a4c1369acadea4c12b7d33eae04d1ea92ca52c12aab5cb32526eb7ed7c59282a4e2fba253534de48a45af166ba974a1ad5afab813e1aa743d3752f86a1e4297350a060e04e2b550a93ea54883040bc56b5fd65ce53c97ef55c762db2e58678f7595de61489f8f178bf894b1f95d28e42bb490c098a953f3acd9e15290a9aeab1cf50ed96fd42b03aedfe7c78bd4c50a03cad19b7374ed7c593fa9f2736f1e19d46ed3b5cb51bea556ab408542a018a8b6ca33b49ad86751baeda2da2f26ced056d9866e5c4deaeb45ccf375c056a9d48ac5a93aced795a0d66bf731bbc022de5481fcd82f27971490ccf3044ca930ac97ce0706ab98eca5699cb8c58972361e33 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b26 : Impossible (0x200000000008000900020000000000000000000000, 0x2020200022a262200020202000000000000000) :=
  k 6 9 15 0x3a428a5d3225c2618ddc282504d3239b21a68b79e1a0c72b5c966816b933ae55826cfb0eed328e9f0db9b1c86f9bbc75d16a372bec6893b1699add2cf3ac1bdaec536797394850aa8dae2b518d5f215a8f2b21b77d5048d61791311a192a66b55ed7e5a75d96c34a6fb405f759a3b9d885a9bae140ac7f7acc589bd5d41d785eaf87b8b1fdc56b37efd2f16a5016cb3d51ced97ca6ee830bfc829a4d250487efabf0dc3df160904857d41a7158330feaae50d7350ffb0eeb09b0414827ebe3ee09f58d7c9f28cd97d4e15d2a9dbb8ffd542fca8ad4877674e17ab9d3d7cb14fd45f03458bf2b04a9401bdf170aaa37b3a2ac1302c87ecf569d08eab75d176855ce9a5361a5cdf6a9725b5d57b556be514874c4b49ba52ceb375f1429ca89704e76a0b2a522226aaaa836995724b31148fc27b941e5674e529504d29aa914acad97e45358f61a459d3aae13a59931dbfc29ed5e09e278762ecbc81287b3ca6e5e75d26f0d8b2adaaa9ecff22212a9096ff7fcdd25437a66ef46757bc58276a5785ec34ab865674db990d873b4e6a1ce6e137cdafc8674d4eaa95e142b4887258380c7fe648aedfb379d2aa8cbbb0792e33a4c87c5aadee62c530cad0338bb4af56e93d1b6580f3a56637aadeee7414ab31bca6832582cd70351c138504d9e0b4c96a4381a8cd42f23824e9957091bd5507c361bed0646529fac67cfd2e1ecd504b359285f25c0c8634fd99f3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b27 : Impossible (0x8000900020000000000000000000000, 0x20002020200022a262200020202000000000000000) :=
  k 6 8 12 0x8afdf2bf66afeb5f6529d8dabc13529973b5a258adcc591b0dea22eab04de506470277415a8ce9e08cc686bd95054f6bf65cf7c9128f2b4a6fce15154673552a12991769b4dd7e119d5ef574f20944bc28937cd6e40095935ac5cd696b5c1361ced53c8d2005c1205fa98dee1a2753f4a79f16a905b3789702d56174b51c13358bcbb8240f17cd012098190c09e2e2bf38ac5b1d8bf346e4396663576a1e69e9f6d463e72f1cd90e7681eb464f4b5266974ed3048178392a9731bb4df9d46f16466b6a3efc2e29c8b89a0b408b5c2a1f8f95a3361fb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b28 : Impossible (0x8010100821000000000000000000000, 0x22aa62200000000000000000000000) :=
  k 6 9 17 0x293edf76a0d40fcc66eb762d09b2a025d6f8cc93ac3055b318ecb4951a13f668c96c57f620d1e30d36d8d140ea7b538dc61501d4684cd4b6b5729b3ea62909a96db7d98beeec453ca60a81e551a8c70db6394a9d09c33a1a2a819b5dbe18d5f88978cd8fec3cf082d3b1fd8d4d86fb0396379b1529d1e662895977689382c9787a332dca7ce34312951d0d09fd67b5b35dff30cc56b1ea712cf2792ad9955b258844358af44a3b5de8c9496eb25f19ed5266cc1a3b13539cb1736e49d6eccaeff2d776a4169b71bd57b92adcb059b3d1f178c334ed4f668a826ec79295f5dd14d9b9fa3252a6650d098a8af7751e9d0f044ba5d39b1af8a293b1ad7caf37d9b2a13e5ced92a172da5b506fcf183cf9a3a4b13e5f67159edc3cd4cf45b334db64cc9f7b268db6b177266b70be8018cd53f28b3d9a731a0cab3af32d463b1f4214c2064cf7dcbb16bb687570b5df03a0c3dcb4264955a219b25eb3423094d54d4c5164aadc7f7ecea6981ffb2a0d66252961a843e6b3e542e950616fb697886c162130b15a858cdd6787b1ed8ed2da14a519b54839a74bc5cd814aa1fde162b4d4236859270437366e429eede2f59b281c4bc66796a1e5282caac4bf99aa1e5b44b8ac9387f06be04e68b667a315b349c8f3a58c88ef4787ce406831a16e5af666c4ccb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b29 : Impossible (0x8010100860000000000000000000000, 0x22aa62201000000000000000000000) :=
  k 6 9 17 0x5b5a879fd3837416b4ce740504333ae9245f1f66b5fe6cbc57ab938cb73a4a11a840f3743c48baa58e84d183714996e52e5e2a72e494cf73cd833a1d2d2e9c1be24020e19d281f4e946da47f948538ad3833c5a334cb64332c32a7f6e54c7b744f725b7e855e4f1ac66ad11da940b6bf351a250f2453c28d644d532485c498e74e077e62448199d3948df4740072db69d1b53c4ca6860ce142bdaf165b5a9ad10ccb2eea24a9d251254f6e837e6fb7dbe9ed3a72542743410bedf4e5b5c8a286806f3ad12a7f6eb4c062b4bbe337dbaf3c66bc74e041bd680315a6732c4c3351b8f17d1ad62b43b29e281ca1a0da9a8d43af146b5779abdc93665ce409a76e2d6b933a1d7943253054c875db44a24a9e035d38ad3551d0f726796d51d1fd8759ad1d4eb4c07ea65890da83e55cc53067436a739cc996c96d9cc908d5e865421d13de63923ae5684986614eb0c996b95ac898666833632aefccd5fb8adfdaf4de60325def992aee412c1988d020ad7ddf25c9fdd09e2d32c87431a769e48d7f53a60e140e89066a5d56e3377dbf49b8d6fc3074224f379af37418c4809137e30e669d7e2c9681f4e94fc83361a53dccd0c19cf3d5a37ad229cada3a8da0fb74604df387a054ba6892a3f321996e9949577e76b95c32fcccb4483720b5c499d036c290d73a725a1833226ca4b35ce68e0dc96cd715fe6afe842534359d763f1ae50eb7831f36f94995c6ba8dcafc5ad19e43448cd2a67c6a5a66ba1ed24306197ecf4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b30 : Impossible (0x8010100828000000000000000000000, 0x22aa62241000000000000000000000) :=
  k 6 8 14 0xac9e6a396d7e7b9d1f9fa6dd62b5412f8c1bd9f1314e6faa7ea542dae79adf1d97a215ac733dabd1830943b9f72aefdcb68917334d6f2daa70e743adb411166237a90999eb95074f3953d1cd78315a85d271314eabd025ba733ec2128ff9de12b730662b646966c97437019c93b26897de92a13a3d93bad26d1773726e9ec76a84f26f8d39964b77bc29f716e67f8f4ec953e3725f38d684df988d3a65b4bb3251285fc73db227830196d2dae589711a3ddd1f9cbb4f7d96c961364bae7927dd09ae58e8425b63d1f8ec980d1c3a9d172e24c9496893f1634513e7a745cb92d4709e27cf94ec9ba4f360cccb6ad8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b31 : Impossible (0x8010100820000000000000000000000, 0x22aa62249000000000000000000000) :=
  k 6 9 15 0x9c924ab625d123341bc57e703ef3d488da2fc5dc98b6da5d90e859e405d65b4c8e80742fdae4dcb9006236ce55b17e3b26f3772e527c77dcc9e246ae26c5a11e6e163b8ad8e3962b54f398e7e363d1d396da1e268197ec64e250674c078379a937119ae5c5fecc0684fb6cb8ad1ee81a9da74e859b3b4d977208d6ef65c7bd5395b65d7815e56d975199fbb4cfba685b8d6ee83d2de6fd7b0b79d03245d9115f184cf357e8ec9c6469799964a09032e866bf5ce9ae689a4741bfd988d33f4f19b84aa6ed33d6aa9dcd0b12783a2cf28762b2f0ddc6b8d3cc83a1cad2a649a501d2a17b07dd06c9f4e149e79bddb610f4596d93daa68b6e178332cb69f7c3f0e54c7b6c98ee872db424f3572e3be0e46b9e80cf2ca11cfc3db255b2a735a247260d68397758cd1a926d3921c1ee8d4965b4cf1efe16e5e0c07bcf92d5c52fbb91acc2a0e507b319a4332f4be5a3971a030e6d5db68a5a9f174ac7a0dc00304ebcca803b528639fbce95b8e543a40ee5f1654d0992d4492dd3c678f42654e6b1ca176365aadda98a531cb6de2d9559e576273b6df0395d5b853e23c92d9ada9e8c6690ccbf1829b70ec4c7243650da7df598701d6da53e7153595364a0d42e1ce92f4c72cdec3ee2da6590e8634f7355cf23fb970053c67a7f4e1c18a60d16d4ebba77fa6eb8522beb4719d2d11dec37ebc6353e2cd38cb1c2dcf3a761ed764d11d6fbb25a7b6a8823bb3365b874047602934a8da7e059cd7cac0d459a1763a59bd8fe966ec7c263fda50263bb29a6d3094e170e07066ac370a079a4660fa6c360cd233b5d90df6ef7c3d5128395e1508639c3a6dc3c733cd5361c666fa5018b3d199755bf3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b32 : Impossible (0x200088000100820000000000000000000000, 0x23aa62200000000000000000000000) :=
  k 6 9 17 0xc5c552e8690e5bbfb7f2ddbc5cfbd281351a05c568ad667eabcfdb9f3d2e570051a996d52d8bacd2b933205c2b01fabcd0ac79d0e699ad2b6d4023ee6db4b9c06db472ee2b70b9d08c2b4a66ba7f9e9b4dbd5fcfbfad905519b5e16cb549916c4ed493f4fa9e68240675ea48f15ac788fb9cab13669d2138bef08f8003f51e785ea536e062e1c9b8722e000d498ae1d89120312f462a2bb4803589292dc62350162202cdc53250be07b38da14a0d5f1602f3666280dc9ea54685e0352cb6b1e6a231bc0e5b66b04a1226b736a09169e0c19ced2ee0df140989109485f85f146619ee0961746189edc7335350a018f30bc5eef87865bbc1d19eed6ae190185fbb4840d47359e528c91e7d4196af241a464d624c89ca98ca26dca033c7472b2a27abd97109072ba38e6376b373be3823598751cd2d0876ede6b4dbe8c1916836262b74e6de80a5066b70f85d9829f620f4b15a25f4e810beaf155466d46220daa22e86c978a707cfb7e0639552c18ed32e1d6a9eae6781a75a6d34ed34679bb41b2714c60c1da7b409d0cf6817aad1e5354d8521ad8a784c060b6af00d443daddaa39b1c6fb28696d582d05ae4c16d572ad4c49e64080791b55a266b831a98563cdf2c3080ced727f4e76a3752fb37f22782eaf60b7bba97ca7eccd6930d68d39cb539cb1355c3d8e4dd5469a0cebf5d3fbba97e190e8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b33 : Impossible (0x2088000100820000000000000000000000, 0x20000023aa62200000000000000000000000) :=
  k 6 9 15 0x46a276b24eb287570c2cdd121cdaa07390ac87ea0df135b7c98fbe7b5f506dd3c1c2887887293b483f281790ef83d384eef774992e53da1830be01730dba7f4b55c6d9803732a32ac16bc486056fd73a03cd11381b2d522ee4a5593711a43f9d2b57a18575cc56837a5a1b1f7b44e433daa7fe70f4a27f550c5933d679924e0e864588dd629137fe0ad03e2dca5518731ce015aa40353b57438190eca7a4bfc2631face949b833a4d26f774aa7b15cf470cc9341c8a46744e162706a4a311a0a964de9546f562354ba1f66937bbf513f5e02b9e8c8992dc7ebbe9e66a9e86e5d130354ec7e8f6b068ea5956258adc045d970ea734e16c5ca48bfe45764cd958f814a15ff35594b51509330cb84c5e8f938ae4e969546aa631fde2f50f3158bbe6ca94d8691ec5a3a1f67d6e9af2a5e781899b3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b34 : Impossible (0x20000088000100820000000000000000000000, 0x20200023aa62200000000000000000000000) :=
  k 6 9 18 0xf56c917848b8d7a96212605f4ba51bc89146f226391266cea6b5254ab948736cb64368172a57e46d4b05aa7aa90c46b7794a960b6dfaa5813bda27620da5caa74bc421a4dcda985ee520df4836892968b346cc7f6a345459ab7ca7daeebb99131ca9db3b4ee70f5e3c6ae8a10cb770c89c2f6d4e57bbb77525e6558930db1b4931519b9a88aade6d5e17b21f964ccd70e1dc8b6681daf12d555419ca81e1cf97b992cf7e540b0389644c468aaf08f43b1073f4e045defc4fd35590fcbcdba96ae8a54192a0c9511f735215624f46f96c8d47331a478d11973826a30cb605a2d13736cb71194455297ae809245816a58a877e5dae3b48e0c6e655f97290231a078182d41251b039ac9217838026897358de135059792fc379b64dae178e6c9b5cb90302c39bcd43f9fa92001a815911561b5abb0438f28b5188d51b35d10e619a6eed4d7855893a18a87779bc5cd408239ce9708cd9239742eab2ac168adabd060b4fb8318b6ae1a02a87a0a555e91a92b337cf05e66ccaf1da7dc380b549b5645b6dacc0798d36e94e5700003e56e7ea4fe9f6772a4cebcda2995ee64ce948ffa7c3a2d89aad560351f9e685355374fa4a4f141bc3106af1a9a5e241be904eef76a366b85352ccc193b06e7c21db2dc506068b779d76c06dd1060618c452ec823d2e5e6f6f9cbe545f3e194423ee79344ef91a22f030a9ac3227b5cad168b4b0c89d16e979524dc90b3da0df6690fb6e1f4b6bd4981351aaaa35799edc183311a14e55a87ba005accc9281898352cf6da937622978b433da35a581324cd726e6a0cf48f9924fbd2a2dbbcccfebf2e1344aa91ec1baacd356604d16e96d4cb9fb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b35 : Impossible (0x88000100820000200000000000000000, 0x2020200023aa62200000000000000000000000) :=
  k 6 7 12 0xe5fabee39beec489acdcb47faefb913fcd118f96b9a9a3d49b13c67b371becda1925284cd887b54e4cae67b549daec36a531479caf77c6fb7bcdb5cf375245e37dadab462b87362c93d78f0568b54ce7af521aeb2a4cab12669124d401beea56aff8dc952bb14d133dac898ad6ae3dfe6a1f1bf4d43e0c5469af5e6d96bc06e16ccc8b626c3a51bd018120ffc9257897d4d1e63d1a291ec4f8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b36 : Impossible (0x88000100820000000000000000000000, 0x2020200023aa62200000200000000000000000) :=
  k 6 9 16 0x192212d21cb109395abf90d22263b45711fcb35b47e9ec4c16917f2ace9293165cf94d680220a6acc6a97d96a1bcf6b120526491c9779ae83c1a2b1735ad7b174a839a667a58e502f34f0a2ca930643f668a37933e95555998065a8de8ac7f835270c3c98fbd520e562cd5549813e5ba3f23e0030764a10708b09d927cf8163ba5a22a539108f815ccd6a21cd8f010ccf28a030dbd92ad8b12c107798f2f2559a448835e9f53e94354bf0e8b64913aad87ca87c8d45f2d8b54f658ff2e0127004eef764946f5da78adec76a923e057345a521f9fbb48f03026794391f82abec95ec7897c58643303f5c1d0d7231150221060a2f899a91fcb83aad94a98f12d54d2a5d1436d76f87d763b35a47c0ae74b4a03a5538918b12c11562e19b8d0da83fc80f950b202b83aad876bbd19eda17df1b9ed1cdf7c6ee5e0cf6df735a0ce8b11a0b4325788c4bb1790ae266c36d75ee45ae779bce33aac4b46c4e2c16a50f6f0e8f21cb76b652a656572f071415a2c8064f6f7795c2e6849abbcb128bcda87864473444f19d567b4f6b97c6ee58ad1c5589d165cfd547ab65478cef375f592b128becf6546242ac955239eef74a3c6644eb9b0c66a90b2275269c286b42777bb550a0ae7c63b2d5265cf525df4b54e37e4f16695392e33da91a4019a5c5933c5d205bddf5202d774a4000f319d16a4c1c20f08065568614d2b5dfd604fd9b53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b37 : Impossible (0x1008000100820000000000000000000000, 0x8023aa62200000000000000000000000) :=
  k 6 9 19 0xc546e55c5283c3cb6f9c076a5c89ac345ac7c668b509cd629f5b3df8b1ce9cd4d983342f87383ba35361a2d9e1579bd056dfbc0787522084c5329361ac1d06d979ada9b0f154f200a6d9af0684e86a37c8819aa369c31450759f26f153bc09063350bed008062a45b13555592e565406899ef035e7135fbc338404196dc3d4f7de8284c861598d54285507e5966887dd16d975253a132db0719a85df99168c1579dad10fbcad17d1daaa8528d09e0c10bcc688878f448b30ac098cd8519c255d4737f019a05bf36a7ecf141bd285e743054d2b8ac776263b57bb338e5b6a82f662d32da17953218ed12e27852bb1c590a1312e158f349a2af9b38b37ca1389a17867eb618932cd5725aba17dac8450578a7bad70e624369530a61e2b8da1a13c1a8d168ed2198e6b7660a54351dbbb5a98563cc942f4aec77c92fd342761d02167b34468571c7ca9df3f5817ecc0749cbe9365ffa1a54615fd2172585b0daed2387369fd30fb349218b32585f992857491381051502bb8d0bd46d4fd9cd70b34c7d485e814b042f1ced3fa6390f176bfd62ed76a7eccc644e9277c4d3aebd688774d252980d96cd6c3a4ad73a4ae1cb5d3cde6a3494ed486c31ce1c3383ef3a01a1374a51abb1dc6cdf871cd2d56f680684e86a3f20cad72da5b48033071358e841620fab1260b772434876bf3a4957e3f9623acd5f09d605e483861419dfc08b14d9d085b505022c06c4dab (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b38 : Impossible (0x8000008080100820000000000000000000000, 0x108023aa62200000000000000000000000) :=
  k 6 9 15 0xc90017e29161e5b406d4042f62cc78b885ec7c2c56c0220182b972da179062f078ae5d8b14dbe377dd85bef482900f16fbbd1a9e4ec89f27170619c23eec5f96fbd24e0c92d4cb696d94b16637def977fb94ca58b3392e1f0a0113248972707e5daeff9dcd31ac1a9ca43fe0a44fcac64ccb68916d20fe178a0587a4f9cb6816031ddf5c28adc3cf70be000f1b7306ce0e0426a5b27cb64812175a2a97108d5cd998c566afb91f140b83712c167be115459aaf0d18d4caba05e967b5f712dc6dd20603b3aab57cc896aa034db3780bee53d21e0d09a8e860a75c30eca49b1829301204e5c4d51cd6d5c93c7a244d54d7837674a7965ac5e17e58eda38adc39b322d89e3e31f1b4e528415b1f737df16f16c9f1878a30da9daf78892d7e15afdcf221a8561e63619b30cb1707ef22755dc3c66867eb02cc6f99a00079255ba9fc94a0571785b9669e234e330bf338ca19a7eb51a13048e45c15cb7ddbf3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b39 : Impossible (0x8000008000100820000000000000000000000, 0x10802baa62200000000000000000000000) :=
  k 6 9 14 0x1a964806aeac122f477299b639bde6b53248b916f35d98f394b575684c5696d6a6bc7492a1333f06c953c7982e5e6f15a1782e0c0eb4d93ea2386c80313fab226b963f5f458335cc7715b55f93418b8ef8ad316bf109cd6d4c563bae70bae7862378eb951ad3c5b1484e6bc1f242bea54b259e7c95e4ed11b1ee5a17c2f1957e5e599a1315ad4c150f83a522019132da6c11fa9255f8c73553c8f7e213c2c562bb91a98a91e036adb6ae4eb07a95cb9714a0f0603862936fea8732d726b40e856996c36a600c745b130572a199c9e5933cb9c02cd25688451964bb9961582e94260e6f74f266909c965b70b1542302e6fcdd3672db858a8edc44f422b7270911658b8a6d4c540bc2e5fd58b5cb1e8972633bc2629256a70e6f6662aa26ff551c788d32c2b5a7c925b1faf270b72d09e0dd9e2b1cb689c8972e7a3630adcbb5344085b708c05644031481198817217ad329b8b85a13c191349b679da3c060394ccb5c98c1cae679d67b50ecc350bf0b36e79a00c0065e2a2dc2e3c32e835361d1694d8688d61c7055084cb241f5e18e6b13e2275a40ed44ba8058a2832c166f4265b5884ba5325052af856b4c4699f97d03db55cdef9603b6f85405726c4e39f0f07a94a725cf21edd713b13250bc79a13c2d36cde2ddf7f5932f15dbbf15599a137c9d257357efd5c285f0169e0cb6989bc4fe42b569036a64b87104a5b70b5c98c2b0572e2715ab4e06032267933d73d5b1c6682c5d55299966349afbf79a59ca60ccbe1d167b689eb79abc476d4d8ec3679ab7862cb1de6f224c1b7c17aa80c005fd28d09b5643 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b40 : Impossible (0x20008080100820000000000000000000000, 0x800108023aa62200000000000000000000000) :=
  k 6 9 17 0x5b8fed012358e70157a541f2e8e6bdd1a9d6d9bcd9e2dd0393678cc92c941807dd82f8c24260d8c579b0cc1c272ec393522189c4da6d28ab4090beb34183049b015a9e31142787053662476cd36a649ba73b5198cc1509b97440b870085c86fcd4799649568f923b67b9502fc190d46e9c19aedbee3b7468ab45e683f2ca6befeaf366650bb5099e2912f2570b80da974c469b711a41a9d5ec33e5866a8fbf15e937cc8afee9a13362adbaed4d8bacb9217e56a66a6cdf98280a69af9700a9cae1f2b45c03ad16e6cf7a2feb8daf364989e0d5713bf3761ad17206b45e8b79b14e072357b94d92923332a22c0bd198c76926e99b014d8bcf07270ff2c76b9703e94eba4a974b879b322c73bdcabed7a56488cb680f2ba576e4903d5302d92fbf421d6fcd8980d03f290bc6d2253e36833b1a0d7e02917a311afcbee07a17022ed959a41607aacd031cf2b0542efdca9e8f067b41b820c027675592f4466e07a13555a65eaaadee9810f285df9e8d79824783030a84abe540bc09e27924bbddaa8b4734f1207ba6fcda9fb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b41 : Impossible (0x20008400100820000000000000000000000, 0x80010802baa62200000000000000000000000) :=
  k 6 8 16 0x3529ac5d0bd2202344ec4edcb6f9619aafeb61b0e9d899095b3bee9a6398bef28c31be7f8d89a032d9d72bf4c4cd08ff672b4463dda87e9222198b06796059241840eb925fb91697b3cad17ee5b419e595351a55dd35b509b17bb47996d3af456b67427b3066fbdf9b0bf3426430aca680d0cf96600b29a49f2ca9dcdd3cf723ceb2daa5b4402bc2f94a84beccaf96d778beeed4090cd76b25972c609426190cfb37dd0b0aa3b18df8d881b441be4ff6684c2bb530c9d604ef330e8cab609d3e10a68a48639e64580e540fd962c92a5a71678952ea4260c12c92edcce0ac4f1295e8bbc92d0bc498ad02bc9d757b13b18ed4a30dac769504e4305a453348f41ba7914d302c18bcab2ed82f4b2b0c89e2a17e7a454f5284221aa4d60c0afd9b53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b42 : Impossible (0x20008000100820000000000000000000000, 0x80010806baa62200000000000000000000000) :=
  k 6 9 15 0x16576e1d8bd57980198b3f579ae4d2682a8f0684d9285c79aa57b82b1e84c568ad9e2f331c777cb1e74e7e165b456af305ca42f839ad89c21781f0893c563d6825f064b0c9050174abb42bc44624da9ea415768568cde6b1ee79d785a53a4d25fb91313a4a8f56c9e659ed4a30de6a52948250d2c351926966b2e25720fce94184032c312653589ad3f5abce906e4099fad5eb18649bb53bce8de6b131670b978c8338ce9c4efce1615196335a6585719d3916a341bc6599a8d2188d7cc8dd3c8f6398ac09d8f320cb5c2febf4c92a5d1981332dd20724fcd0cf8c89ca9c648b2bd1e0c168378cd5ff96d13026aac406f0a3788d1268c02665ca8e77bbf3d1af39562d39055abf8335cc65f9e94d6f9550aaede281e0bd232d4e9e54e4b6a7ecf76b11d8abede94e94735d0d044efdc29c3f79140a8dea44982458c4c3239c18051c9629ea9e61684dabc4906dba733c33e8e9878a64d48418d5e56550b5e7a333f0d761724a574e6379b60d746fcceb4a62345249f33e540bcad1f5f0837be68419e74e67c491fa5d5905e69b480dfa911a8351a37a021996f993ec78910142fd7958a3af2bd180f1267410c03390d5247d900f0a850c9d79580e3217e90f36a7ece8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b43 : Impossible (0x100000008000100828000000000000000000000, 0x802108023aa62200000000000000000000000) :=
  k 6 7 11 0xb922430e8dcba172532c3485df6a179e6c592a174485e02ab21752c1a2c19957393395350318eb906e2cdc6924ab427d5fa5c867c60e8a85fcb0665b49691395319a50ba8c078903a2e9c29a879ac2c356c5873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b44 : Impossible (0x100000008004100820020000000000000000000, 0x802108023aa62208000000000000000000000) :=
  k 6 8 13 0x2a940e0b0b97962ebb58bfd34701eddad5486a33daedc320cc49a130ca9d168932e3a76b55a2ccc6f0d865b5dbc925715ab4ccb9da74b91255fc19ca873864b24b909334ef20ccb9fb30da2c2e5e51c0411dad470893427d9e0e5e5793bd89ba5db89361ba5f285c56bb761831299960b331419ca87304995e4eb0a11c6d2ae6b34ef20ccb9fb314d96492c4c3257f964972e2018c71273b44bb1e958eb4cf6ede84ccbe481e4f950e71b4abe29579a60c2e72a0991d126f28a81423f6641b2c92576b0d08c4fc8f68310bced462575a70618933dab5cb6be44bb0d299978b2a0792e5439e4d24f8508f140f8ab4dc85cfd9af3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b45 : Impossible (0x100000008000100820020000000000000000000, 0x802108023ea62208000000000000000000000) :=
  k 6 9 15 0x1a99e8fc7c62415a55e347f812629578cdd260a9d260a8237a95a1518d4ad0a8c0a6f19c73154531b1c52557bf32f6659a562f7bb2f32f671cd49ccd42ec01285f161996333da85d8190250b9a4c30ccb198a6f0b2daab587ec3234b1fd8645b436b0fd86459b9ed8a58e09427bb4cb2273350b995cecf6a5266d77162ad0a61956292c98d881cdf76e9a2bc890ab0e48d4513e566b57f9e15e15fb3b1f2e2ecd8e54ddbbb479aedf62530ac96b1e578721992d2e22b9e84c56cfecf2bc46a8f4aeb463a1214c69ac773522663a2fd99978cf1a3e0093808d0bcab5cfb0488596dc76bb0cb295e17d99965b71daec32ca5785f6665846e398250be2c33225a5c049d213c6269d6c33214de17dcc29a294d338730da5465edd49c7761aedcb6893c8ab2c99c3986638358dc3265872143f16b93f22afd98eed14381b432232e7b34573d76cf342eb9f6605853fac534dc58648a2debbbd9b0ddadfacc7c0325799f85eef176f0ced62aa9d70ca2cc744ca689711aec5a665b0f5267aa851d64910c5c568f37665341606e46a14c1900e64929a158ae5b932055a133dac5c943d061b6cbe5e037efa5ca45f2a0d2ac2bf66a3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b46 : Impossible (0x100000008000100820000000000000000000000, 0x802108023aa62208020000000000000000000) :=
  k 6 9 18 0x6dafc455da1cd768772abe6acc52adc29a1735a2ebccb7cb105b9731458add099ed2a16d2bc2b61867af621967b4d9f9ca1530a638658b2f450ad09d64cb52f19b0da1b45d598dc5868b63b5cbf722566ccc368b186871f22cccb65c7c9f36be37a230ccaab1492d2e7734d8c35cd8ed13a2e192b33db45ccaab52cd48bd47d18c416e5c14824e959a13c42fc7699d30cd68baf6219614fb99edabf4513d4d9b1e158bfd7d48934272a2dfaf32dab3db5785637a231cc8f6e1e6685334ab3426a3152e59fdb98c43998d7dc8413bf72dbedcb698c2b2ad10bd0ba3541799ccbc5f3953eec8998d1bfdbe298d56e9c39e4d13bf7c46f5da84c2b2ac12ab6464a0ccb2da60411e36c5615913c66bb4af0e08d0da04ece6563b2cca99622e0a8dfd9cab13b1e2a2bf3427bb68f32c29b8d31accdfbd1036d8ef986db3995561b4f697331a84cc6d13450be8864b9b9d9edf651e5563c5f6f67bbd8532cd1e1ca21958ec568f62f6732aaedb65b48b96d2bfd985e5b48bc285fecf2bddb479978bedc08843225a5dcb685e630e113dda05eef7bb42f5ccf6f6f45eedcbc39ab35cb1ec7637ba58054958182c99592dcaf6e5df0a3698c2bbe7e90a4a638b0e8f62755e3352f163d11f347fb7c68f619968a45f17ce45ca959a13fad550fbb4cf11b6456e84c2b2dae7a0d13fb335bedd868423f3349a559a170acaba9b4455562130e6a30498db3d4d13a137e76b678542615e67458e8ce9d59917edf9227b3c284c3681f67648842645b1331a59be58eea8fb98da26036158684d4708d45037620a7db8b2b387a13566e9c249f8459161730a6e963d5665b5603 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b47 : Impossible (0x200c000100820000000000000000000000, 0x10802108023aa62200000000000000000000000) :=
  k 6 8 13 0x2e6c91a73343c5c82b6198da8fd114f95eadc8eb55b3dd470abb42f619a4eb55b3dd4614c127469c6ab7336e7605824c8ea7b70a1dcb264692a26dcf6f19fac9ebb648c05ec37c8f1db996193afb99664a16951999674d5e2c33f265cf755a7b4cbdaed6cf336c30c8e8998e736dbee18658cdcb51b53c4d57f86cf6ee716519d99ecc7c978cfb337d2ae42bb17d5f73c43b81f1628af066a58ad63c92493a72c39f666b51897736b98b9196b9449b991852e33d5e65cb3acf685195adb0ffe4cb9e60a3115154ba1d87cc8e9cb51ab3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b48 : Impossible (0xc000100820000000000000000000000, 0x10802308023aa62200000000000000000000000) :=
  k 6 9 15 0x29315dfb6d30c310efa5b63a888ce4859a2d569effab124b89b948cc5b9ed52e1993d56ed329198b326de3324cf793cc6de2b95e4bd73f523a2b127b7d9f521c97d9b1d3cc689a337cd2a0a8dd64c6c43ac59f7335e0746b781ad3ad89bcd06efbd6a3131665ccd4d5af627a921bcdeaf4350fd5dcbd5bf5d0e75b170c913318e4a68f70672aec626f37a9d843166659edebf0e7b67be3951a170bb71e6fbd66f8e87ddd5bf7419e697466cabd8ba4df0aa638e6698083c4282b87da21dcda8d3e731d5fb24cd46d4ff6bf73614d62e7b4f6e33d1bf7f2aac4b29953f49109f4b558ed0da25d137dc8a1c13cd9864af0e45141a7b3c09baf36ad1306926ed58e4c151a46b6a3da6d4e866a49a266b442ac36d126b444861f93d82bcaa33b9beef10ee6cc46ea7ce6129929a76b98c39b530aee6dcd362edc546763bbee145dafbd46f63baad06fbd0af54c4f3207ea2bf4f7367b99c398ed62645ccdc5ca7b6d4898df0c4cd68f31f73c54914c5454b88be3bddee54bd1351b533ac32d460d58bb5fc37dba336e81490eaf14d8ee8b95abc4976b1306357d5996c3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b49 : Impossible (0x8000100820000000000000000000000, 0x10802108423aa62200000000000000000000000) :=
  k 6 7 11 0x3cd03fc0d2d765caeb5ccba5acb578d1693639d963c49f658f6a655ba5bbfaf0f55a6d5d13cd2ac19b0c127df0feb676ee0ced7694f37fa99fd5b57035485cf5bb7831f76558b36da236068b36a68b1c73eb8fbb05249d233c63974c771a2200ed58b51dab179763e51bfcadfbf78b0938de89e351c0d53f28d66361873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b50 : Impossible (0x88000028080100020000000000000000000000, 0x22aa62a00000000000000000000000) :=
  k 6 7 12 0x55f2e3e10b71592639fa0e64b1ce17c2eb01a39bac46eb731ae5cd9433c8976fb0aee68b7da67b78e2cd9b758d1d6c91c89751ff21592f0a35b176bdaaff1e4be6dbaf946b62695b6d121cb9711a6ce2ba9597caadee7e53689d0d73e4985ded41b17e93ac380d41b8322df8c4c0b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b51 : Impossible (0x80000028080100020000000000000000000000, 0x800000022aa62a00000000000000000000000) :=
  k 6 9 18 0x7b7168999a1c415366459edd2e47cb0254b32a813c46808d980e558ba95ae23404f1e27430562fa5a5705d2d708fa25291f5ca2713365e589a5c53aaeba521cfc360ffc46f13c64f75c2f4a7c993e97f3589dab1314ce352334f7734d7752cce2c02c2effb2a230b54d9b10e86a7982c0eae26b9775a27ca7354b5a0cf8bce74fa1b134aef9ca8d310546954c72301b5914b9663b9a2ce558f625b7f1805e1788d750a5a809cbbac56bd7e2fca3785e04c56d2b133db74cf68130672b1b4ab6a5ea46f63d93c08852078d516c4f4b4ac29ab35da87155da05917ca658ef1523c56c0c56a3efce865491aed16e6931e640bc2d947ff401479bf7657eee5828fffb6d0e29f24085408540b4761dbdcd77b208ecbbafe6e909d8ad493fca37d46df9a5664c16966e9a5f1b6469b34a7b9c2fa1b38ed30bd927591362620536589bc3c6940b85c3f0d578f235502fa4fcda695aadae0dcad7ac48a62a0b14daacbbad542bd281e9580da2306ae0ba524966e97b992d6ae36bf12bc2e86d4f1caec016eb6cc973499752d20a62a65c9d0c59aad90518e478964927ea350ca6e2f530a62dcd38798cb324bac06e1f64c962c0b22f12af8857134ce05c7311bbc24b93fee04c9a05c2f7a4235c86c11a04c8f60b6cf31ba514c92e5829118ac734cd387b1e14da9e2b53151b8a5a9c8f56857c6254160bc2eb1ac4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b52 : Impossible (0x10028080100020080000000000000000000, 0x8000000022aa62a00000000000000000000000) :=
  k 6 7 10 0x2e6b086affae1fe63358572d6c93ebd189f0c72c90797e9e3cb6e17748370a460f1e5b70bba91a329b57b264053a18560b4086b5e6817fae1f17fbfe70b8b93bf4996f1489bcdf1dd385fbfd22754d1302c28b6c82a7a339ad40a23c47274381eac25ebc8c5fbf89092327649bd5bdbc5892355f3305e3d89bf3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b53 : Impossible (0x10028080100020000000000000000000000, 0x8000000022aa62a00080000000000000000000) :=
  k 6 9 18 0x5ad62e5340e490af5639aad32e0b47f6c9c2fe0182762ba7a2d6b13726e58ad7762ec9d58e6e5d569562e84d4b25b87c708f7c9140fab1db090fcc9e97e7a8a6976cc8ced8bf4f5e4462326c932d8be306774fd2c7aa5cf72714fe72359334366a5b913aa409288bf4bb38064eaf6c9bcc0d50ae1804bcc0d50ad930ccd993bd6649dc80e1bd66286ccc9e8d938b23054a7608d4281993d2e274cf1789234d9b6d9aed4eb31452b23263b548769b31fd9e772d4c4ec962de6d97fccb6b1e497669981b64cb81124eb4a22cb2336fff3dd4b2cec27d3c588dcbb20aee9eadd11e7981b65922c9e717335c98cdbaebdd4bf9b22e97bb52cb0af4694e26e33152bf10962e5592406d7fa8e7137187b52bc3cd4698855c4d8e6e4d18a6bb52f8e78eaf16298bb5cafe2d178f55ba7f064c7f7abc4ecb5279b42bca06ad5f65db6b5781cf3638b25529172b26a707d0d03f9d328df8775c8fad161b997c5aad32d4d935cd32d5f18f9a262cf542f80e5de69b3b5ae73cdf377be60b91f5a5334c914fc3c570b8ba575dc5227f3a651bf0eef2da95c8fad173fab552afb6f990e4c59ab364b25c9f5452c949d0f13c7e1f8b2a0302cb685744a5655c31cf14a6c9f2401be7282cd1681fd357fbfda5186c36d6ab7a383325b4745fafd3b4e102c06e5a978a0c2dae4cd9134ea4b568b3e5ac352d76fa428e85353689817a3e2e2695fe18ed9a2ee5e0ebcc8dfc408d5daa5f33249b392febb2d15e01166bb6881e0416a92203e57eff1d97d5bcdd3d1703e1639c2c8e178ff4fd75cda714c4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b54 : Impossible (0x28180100020000000000000000000000, 0x8001000022aa62a00000000000000000000000) :=
  k 6 8 12 0x4d09aa5d6626f73fa92603576b136b9d7c79a46f89a89fa01c9382cab459a422ad16725c520b66fda6359676b84dfaeeb4662995410dea3e746aa7d57e498b39dae7e2b0fa6d7723af8b09a8df36d1c298775e17c9c6ee7f1fab4e9542b90d4b96a9f63c3f164fa7c1493166391ca33bae66d89be521354be28e635c976b25642c94809efca6cbeae1736d8f8b688b458c900d49e7059578a9999b83eaf1479a665215b1729801367b85603fa64b44f13c4d8e702534a95c4a19d025a27953b2d320346729c21384d13fe97689fc5d969972f0361bc7b5799b47e4bf31a6159d7e3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b55 : Impossible (0x28080100020000000000000000000000, 0x8001000032aa62a00000000000000000000000) :=
  k 6 9 16 0x220a432dbbddc943520235f72d4e8e6cc068d760294a527a5bcdaeef8ae2b7a1a2796bbefb447e066d136a6a4e1982bd7e3ef68d38578f5f26dd34bc269d6a4df9ccd41a5da79c354aa54b42e55ccdbbd93e0698d4d68a255e2db513e87c30668909b47c9709bc315f1a131a64c7362d76f10ade3a562378f75a0ed5b275e9e135cba04bc862378e97f29d6a4d93814be9e0b6efeac52e14c552fc2c034e86c4e574ec78304f5492d566d942e34258e512aeaba1d5efcb6c9cdbaf896af05bcd3cd82eb7636466816458a5197785694db265da91371bf17b91fc2ce26a33453ad498add1270bc868b4cb84d3bd85aefe649724d752e9b5df3262b40855cc9c952c7f64b4cb833f9d5ec155bf1eab5a8c3a9a2cdb2a902d09c4d15b75c83af462584d03fc02f81dd82e43abbc528c6afe36af5756c76d9326591bc7f6a9d625d28d5d0d352c5377c4d46f134eb1a714e8608d715ad4e8e6b4d6d9335a6b6c9ed309b0952724f4b14d66b3d7056c70a82bb575275369441e67ca2946de875bcef6d536a7438662984832d6e9794e188857b3d715b80db0f811d0d3a1ee6c3f47456095a29d6a4c8b627cbe30993e7c272a25e72adb23364bd16547b4a977f8cebf2e1237ee593c5e1389a8cc669d6c984ab33cd5e9447b250664cf6f163fb9cf70020351fd55d281e6b858d345a4b559c8d6a5aa30e8581bb421add51668456f7db24dbe4e8588b6ff66aa4ea3664e868374153af64d57b52ac298bd5b5051a62cc9d927d46d5290dfccce6a17906cc06259cd7a232402f8e2ba42f211e2ba42e53d2ac078d39193b24ddaeadad5763bd512e36b25e9f17ccdb23dc4fab65a0a8d9adbdbc59ad1a6c4c86fcdcb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b56 : Impossible (0x2000000c080101020000000000000000000000, 0x2022aa62a00000000000000000000000) :=
  k 6 7 14 0x1ab529134c17872771b47e98cd62e4489a62130678a2295cbb89571f727034c9a3f4d522cc865780d822daa7f105f4cb696d82e4984d8b04a241b901671358ba93e4ecd8a689caea59edc2f244ac99c270bc14248f92704c06d67d47c319b4b40577854c66d5eb5a394d899a49bf0f084c33b97a1336262a128634e6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b57 : Impossible (0x20000008080101020000000000000000000000, 0x2422aa62a00000000000000000000000) :=
  k 6 9 14 0xc9570a4784df4315a3a130c95028f9be4a85b831888be18baf345a8b95b2d2a70c3278b628e946e8b75b25f0c5a2c73bfd8ed0a7d6271f664c8649baef90be29e24c9a28cabcbcf6be2d1a0545a5adaa120b448d3e1ba606f0c5603a7859654c86135569d0ded5b168a371572236bfabc4cca6358edd08df8bdcb97aa5f7a38d39ac4b89b6a0dd96af7aef8de77b1745c4d6bf0bd7768a2875ad147d916711df034586942eaccb691f8b51956a9801360f3db3da54d2fc93e6498da9b78989033119244688d1ae1627058d1c9b564954b932ae06c17246991d1589a59ed63c89c9cac1fd96669e7cc0954c3340168102983341f0d2b89a77fa4cbf1346b6337ebe5389a839262b618c7d9609ac789dc8724cf698ded584da8fb1ff5e4b96d72ec45b5ca084c4180d62675d166b4a96bfd734b776bcd287a2ceb04825cf1af170ee793016ede3404cf914e6b467336dbfb474db6da1937c9d33314a5629d205513e60e199ac89f6dedbc59a5099ac932acf68d2d3acd9266aefae79cd2044d099a9a8a58b6aecbb3b4c1358d64cc06b915e85cf6f171349383a5b2c6b066393535b2e105a7df07358d714d46f9da0d0c6d67f0e94c5c686ba08b9262b63965e90620c6b7c9ed65a34e499ac9711b4cc469f0698d6a3b589b4b769a5c53b5067d93592729d191704cd68f3b4c9e5f5360fc26964413768a4e9694f9da7c5369fa675d826ed31ac99f0d6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b58 : Impossible (0x200000080801000a1000000000000000000000, 0x2022aa63a00000000000000000000000) :=
  k 6 8 13 0xc5a15df6f175ac67abded2dccf36aa3bcc2bc33a1fe42bd01bca58cd73cefc3cd52b45ae59249f5e72035c99d743786b5e97f9dbc55947f6add49a7ad68a0105a47fe1356ad24cf8722d7613568b99128755d2d51c6d86c0b7c25594ab5d4d5a15d853ba297690676915fc3026d4dc2d9254b5d57434262ba340b15c3a33ccebc3f8b72cbe33be474a478286a6bbcf5419d5132e4c06daff87c4cd506d76ff305f0aad6bd18ff7547f1d62b271daa7c530b051a74315052ae18304afc2224136b1559b87e53926b59b3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b59 : Impossible (0x200000080801000a0000000000000000000000, 0x2022aa63a01000000000000000000000) :=
  k 6 9 17 0x296502c00a726d560b393af6be2cd68315d4be50a99ad6ae197ca93c1817b92af378adb2d3223157db7b6f9d50126b24d97838da2a2301d0c69f257bf1c16f1c569578305cc87e9edc311a560ad5c69a34182a799a9a56235124a216bd19252f155ad13a352a0f1181f44d66ad17354f8d32d4524cef7a18d3026134ea56b574aee996d022db65d59d1c576b0509bc352629e3c101eb584d7daaccd4aa1245b0af4ce26f1d4982f0d1b59b151114d6bfa629ecad01256b5362e428eabc18edda1ff8af81da07d2416f3772c5e17b99ae34e874b6788d62eb3f13508040b149372f72bc14b1566e098a6bbfab65a6db20f728d1406316a35acd98a5f68162bb5e8e042b4702c18d30524f9cebc2c9365c542bb30269f762d79a6d6211a57e9439658b9cb1e82d366bdb70bb167407f0b2759e0746b4401314b5303f062b78e4de76b1e74a3dac53c1c946e7e9c935af4ba2d120c0552fb4d4c469270bc275b5303e1aae1ab37dad48ab7a62902bb534507b3046a605d4d35bf4e1827c34ae0b35a5cf49e7f04975003609f0cf2d5dc6ab3f1c8df6e9f72a2860742a515b2e234518274314f04be28a4d1e1b5b53c2d3281ab96707311d6d7c5a28815022e6498ae0a4cc92a32563eafaed8ae652f2562e298ac16b36cbacdaed9d623a2eb3b14aec2370e5cf66ee78904c46b1ea311c9379ac5579b00f6db4c42747a2c240fb8d83f4cf275aa4afa262c474340fb2c1b96b5c33 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b60 : Impossible (0x2000000a080100020000000000000000000000, 0x2022aa63a80000000000000000000000) :=
  k 6 9 15 0xad1cc86b68192a320c168ea5f17c6e5149853320d6aa158a23a3866e9acd25a0a4de09d0d49a5b532db478de5b5462963ebba05e8e158229a8c834235207db50f0cc122c0b89a5b45245d33a270d59a24db98d81d2d5643344977a9ae58df240ac8a472a09a5a1d1f4b4d71981f6bc30af0cdb6d1d4f6a22c06081f44ab406917c34acc6811126cd32834b6a70582596b33da1b7e4e540d54fbe2f1305a2ca1b3d260b6a079a1b3b5039b2d40e7ccc9c3339b079ccd7ba057890bf89a2d76f01e6c9345b25be5a8f9aeded311aada9af9e51ac09856e588d6a6822ea6d134a609e6f8c04a994fd394992a6d3fac0bc1d96dabd013874a0fdfd0130ac87c5dcdc5dc80cdbe530af6a6df2bdadcec468171542e6ced77f5c2732edc8b872a2340b85637f16a9e3a134aeacd54cbf1c1239e1c93a670984e97ab74f8a6a4f95b6a53921ad8a71b636a9d598b35553c9109aa80dc198d426d4d4831546969a8026aaadf000367c3a18a8176ae4b78017c1e95cd74daff6bfdfc78b3801381dc76887ded7efe3c5804c2b218d3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b61 : Impossible (0x20020008180100020000000000000000000000, 0x2222aa63a80000000000000000000000) :=
  k 6 8 11 0xd56b4f56e94874873246cd168b0c98963b6f710e54cbed6ad421b77a264c982f340f2dbe3b2c1989619d5a37a104b1fdd5ec46e4ed3c1247a6d819939506e64c9c94c1c2e3444735a9ed71b42f5516643ba7694c82fd6b7ceddac8bd5bae1791253a58ee8446478b496d13f48138190c728de4f060245d665407c9b3d19fa7af0fdda6e16cbaf79b35ef31ca374512a7f59d4ad9e0596d1a0ad29897a3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b62 : Impossible (0x20000008180100020000000000000000000000, 0x2002222aa63a80000000000000000000000) :=
  k 6 9 19 0x146e07fa76bf12b3da4be282d26f0339ae5c8b02d6b01a08302f9ed25e39180d0cdd755463e769d0c0b89b47f18d331b2525fd247c975bcab7cc4d266f939a0322d6f89a8c1a605e2c9c69e33559a45c28b325b1dc6845e3c594d9394e0d09c28f7359223cab8542613daf0b7ccad9f0342b5ae06c4dcae5b679d0c6996d2605e0348b2ad1235fc72a2709a840ae55082c41e1791b52cb6ad25608af1ad93b7c96f993e528dd08491e3908bc2d56b3e08f1888b5ae570a05ff6e9caad096029b35c4d0ac7281c903c57200e8634c0b7cc1ef91a61364496f983f1646341668ac7801e117e304824d9a175a4ae1fb7c97089e811bca56909b6d5a22f168d302fb6d8eda3e60bc5918d3c64dbb5acff664b05c58007d66c103c8b5aeffb75e3681eef205a44d1ac96c960966f1d0c69c2f891b73b593e546f5bcab7c8023d6fa50a25a179100e8e34c0b9593a2469f8e96dd794cac33d1aadf3c13c2d4bc668b0a2cd56487484e1654afc24979db25e17b5bcd4522f0f14952320b7cdd774a328634fc7dcdf237ecd9283ccd3aaec0dc8a482bf3c8ed5f30784788c22c0b5ae5265c841cb6dffc8f74ed686833d909aaad31c9126606ec46605aaa37f1d0c69fd7e9e4cd703406ab8bdb50f03acda250bc1c198241caaceede35b4c2bedb5dabba84f6a064cd6b14ed0b102cd9db3b799b5316133460e42f80693ad09e168d57d9b65c07342792d859ede381c8ed3070cfd6081ff4234c94c2dbf790eff774ed6b3b07fbd09f8041bfd707005e0c0eb36aa8cc0bb9a078b3a1ca56807ad1331a6a3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b63 : Impossible (0xa0000008080100024000000000000000000000, 0x2232aa63a80000000000000000000000) :=
  k 6 7 11 0xa9a2be119a205c1a982f88e629aefedf2b6ba5857a6629da7eb4dbe57b1c07a37b5eab1abaad2bcd9d8e1adcb5ad56ba7829e2a45b28d6258a91e6dd6b15eee8ed1146699d6b48caa300b5ac67dc0a62a3429f1b56d4e0bb536f4792d81da8564523 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b64 : Impossible (0x24000008080100024000000000000000000000, 0x8000002232aa63a80000000000000000000000) :=
  k 6 8 12 0x1c8e6882cf73e1ab88dabc4c1aceb0c96dabf897335e6d5ec4f14a336b0a61911a2790abdbcd13cefd1f3361a3fd0529a312dd30732e2344b0fd82d4baf0cd59f17b932fa56a69acd9a7697fbfe61994957dcfacd83296dee3657229e8f36826d37b7d72d769dad2a1372e873344f0549a84226b9097ccfe696d6a097a54339a7340717d3c334da7df4b5664cd6ba5ab41912fac9227ca4877fb04997a6253141c5dfd10ee9ca496ab32662a39e0e9fa74ab5e7994d46605f805b7de8b82e9525664dc098b315427431a76ae7d13a60723 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b65 : Impossible (0x20000008080100024000000000000000000000, 0x8400002232aa63a80000000000000000000000) :=
  k 6 9 17 0x7c8244a0b948d390f986eab68b5acb6b5096a1015198d361b7dd5bf178b23954216d320315ba537ced7dac871e191a78b15e477fbba68c4d0ae430090d391cb15d6bb48dfe04f2169d2ed78a44ad1457025acc98fedd28c4a100c8b7460381698d3c591dd3b5d96dda216bc4d482f16465b4e9a864b5066e982ed6476b205bee40919ea9d7b4c96ea8d23329aad36ec305f121098feed4728cdd305c8fe625d5eed496c7314f54d3e4e9dbd4d426d49a65b4ebeb13c53e95ae1582851534a68b42887c5f2e5f4340b05821219c172ae90ae476b440427dabe40b866b5e8df207be6556b1acd40fda5a7e2556f2be8bc5b6d16886f5a78ee7691be956f02fc5a46fb4817e0537f5f2d6569b412df207ad069dad13e6b32100b5ae42961993be469f2be40b5ae29d0f73b437ee51b817d9ecb531ae1ca4320049ab7c81f0b9445c313d4b82cd237f0a213c560644f96bd46e862a2c6f0ae462b890bf6bbe5cb1ace6a93b2a426df730ce91f755ba5c41fcadcc9dac3712d1b7389ae7a9734817e35c9b5c6b15d3ed714cd22bb4c6f55ae7ed00b24f0dad4b5af3207aac57a552c0f5a71368f15d4995498d70e26a514a8e895662cc69933 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b66 : Impossible (0x24000008080100020000800000000000000000, 0x2232aa63a84000000000000000000000) :=
  k 6 9 20 0x24f240f9aed6d4c980c96ed5f755beeab51b418d4cd8201e2c2ced634d4e53290a152cda9679a022854d0d6ab5d39551a0683066b5335a9bfd8d6cb9b40c0e1aad5546418a8d604ecba4ce3ea4c95182929b254617dcedc6c745c14d560ec769d37314d46feb02c16ad38137167b463780d6d4ed694da2aad56d3f8c2e68ae5a13566958281f7381cf924d627bcd81ae4e38c78f3f6ede83a2e66b50120334a56e98e0d6d3052af817b21a688323c02c4b759b04d292408ab75db49cb05da64cfd6b8d02c933435c53948101985639e16994681c73c2b3754c069338e95dad821736875ad206b5e2aaf0edbb5a0df369fb9b8dacb30f6f550aa2e6a1595e90b3349d229d546fc6d4d1851184ceaa69d431cb42785b8d36e08364d19ac4b041b268219dcdf10391824bbe040713c73a5cad7480c155b81f89a8d03897a503a50007da46bf11368bd50b30ad541bda80f8fb90bc6f5bc113c06c0f8759b81a178df84d190ad7f0089037a260e330482ab32662cc09d2c0e113602d7fa653602d79e6aa8ceb3a4dd36cf3e3c9374ced5a4d745c06bf00b42f802cda9eae2ea4bb73cca8b4aa03f9ae340f34c3772b5e686ee6b82e2967f0959d6756b19ddaef147bd2c00a9ad11a0be000ef99b315acedaefaca7a0be04f763339e653796b9b37152e6acd1e18cd098d3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b67 : Impossible (0x24000008080100020000000000000000000000, 0x2232aa63a84000800000000000000000) :=
  k 6 8 15 0x136921fd51f7327034ef1dab5c11090356fb4c13027a4f57552bed412a6ad664cd984d7678b78fc2b5a3d2bf4ced02fb44ce8f5af4b2da470109f71bd0895e1626aa06e97d36afd390d6b61a8b4864c1a615f65abab3b3c58cda3c06f8d15674c4609c8d669b79af534c996d26ef36098331db8bb54a321d598538b99346b5c3395b4535518468d390cadded27dc8f78b242c427cb23848d11938d111adabb5a2ed2d5e6bfe76bb1c8e6a3709a2e3c6b25b23aceb02a72f1f230857684eaf60ab584ca17a52886b95ad4d1014523d1daa323827ca419656b7395b230676ac31cc24db2a3d3e4b29362a01fc1b98ac8ed586f4027c900cab58a5686be591e8e166fca3597109cade651624a6b931da7c11b571b66b6a64cc4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b68 : Impossible (0x20000008080100020000000000000000000000, 0x400002232aa63a84000000000000000000000) :=
  k 6 7 11 0x1938b25e476a452b59910bc8b177230a7236e847c3354cbf75f48f9ea9b33271b4c6e0f54d998d362921d276ba5856736a6f13d39b2199cdf9b0cf56c97d5bb59b322d6b01bb40780ddae18aadf84c9acd829b322d19248cd3e39787886709118d625c325fc7a40f7670f86bd1c2c4b859279b1583f08a3645b53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b69 : Impossible (0x22008080100020080000000000000000000, 0x2000002022aa62a00000000000000000000000) :=
  k 6 9 14 0x72881ffb6688cfa32c9d264ef4a51f978b716b0f137928dca71b9e6e898560884531a2b164b3dcaf0ae1243f6c85f3de1345d57e5c930712234550c5b66cbb52a4531a285713ecb0acf68801b57f5bf1347f53aadf6dad1ff5896734e6fd774fcbae66a79ae69f7f668b45f4e45c4bc5a6a44fd8158edc5a54be78b4f98e50b1c9e6c76df0f883f2f060b45e7bf27efa2fa7106365a3ff21fe255ee9d96cb68bdd3169f0877ece19e5ee21fbe4596ffa278cf76990d4a83fff61f3bfefd7134774f2e070d47f16e66dffbcf1223cc9a80de6147caac99b0460fcce4ea8cc4926a27982937b7ff52068ed2ade4ed886bbdc7f3d256bd2a9177b8ed4532d8ded4bbe7337460bbdea9800d1da97a8e7982e371a67ceff62fbddb97f804f844f9a976fdc9a3fb84ebd1ce47fe17a552af32b7a6d926f5c6bc950e7de6b85f1d5a33cf154f45d57ccf9473fca39f2ac2fbe9a39f2ac43b51b97ce42bd1c34a97ef3bda15e2e8e9779547cd47ace17c029377c8ed13db33268d725dd2a37cb391fde227323d3d50beab16a8f4e7239fde5527237f90563fbd1c3449913dce473fbcc9a202b1ae11efbc6677cc937f5bf3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b70 : Impossible (0x22008080100028000000000000000000000, 0x2000002022aa62a00080000000000000000000) :=
  k 6 8 13 0x14b4a7dd8f32733558a7ea9cb9363eabe528fd664b63cd99cd99b4783385eaeb36ae7b6d92e8b8513d1ea362c538aa59133c9e6a9a6cc1935f92a414ecb4ca67ab65a65e72e5eab868f28fc91b362c7f757bb8e81ee5e782368b11bd5d282f5644c57b47cd796c972f44640652f568da2cf9f2b5362d96d964cfd681e671c9e7f06a40340f63c186772ea53cd140a15568b81663eae66fd0ead29b4eba1b5dfa9cf3e8c73914833f2e8bc5c03ffa50a745c56ef052ade698a700533670b45f7ad729d75cecbd192596cd60119bc04f3054b85a8d0a8cd90b0a8cd851b4263f32e780e8bfc929d660abf4d9afa795a7ce6b91a03b2c7fa27aa7c93792d1e4fd148bf2809efd93264b72ea370d921723452e598367d5bf3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b71 : Impossible (0x22008080100020000000000000000000000, 0x2000002022aa62a08080000000000000000000) :=
  k 6 9 14 0x73e7827011795d736596db4cbf94099533830ebabdd174af9f3f05137cd1ecdcd9fb3bdec92f7aecd16c98b07a0d207bb7348576bbc546eedee6e0fd9eb3e5abffb349826ab00a7cb09a07a64eb22d89a2dbcde649c32cbbf4accbcc1b97b36bbbd5d475cd323ff349a6cb84d8c7de7958b72e95cfb2c7f664eaf72be557b05e6af867f9f2c9fd46df277de6d35777a9a8eb9933e5362adee45ae66933d91b3d6779bcb976464f46c964d5ed9245f939ec4d6b1db47e063e9487f65fadd6e64052cd1799aec7ca3cc6c5ca8539e44e9554577ade1965933c522ec50e0b2e546fb3cc9e2a9774c18609c122c29968b06a4aa8799ca8cdc68c9b53d982ce5d815d4d03e971bdad3bc6b0aee9fe714c755e8f934a55c7be9956e34cd32455fc67ccd68faafd6f2d4d72c99d711e51afebd1f24923585f4b548365ae7f801a969b6abd2957623e76b5173c2f02567a3ba75351699e8f66689deadd134d17f58d664df9a53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b72 : Impossible (0x808002008080100020000000000000000000000, 0x2002002022aa62a00000000000000000000000) :=
  k 6 8 14 0x395f2a9c1bf3d98a68f8705f9d575cbbb731a09b3a3c0df86302c3375eef9bd1b8660e1429c3cabf3b2fc6aaf9accfcc4f55949b74cd46df980d54ef4ca33c181644d86d2dad8190ca6992d7366cf2241c2bc88774ed6c1df377d66c5d9dadfaf77aad66ee3765d28526702644bc60e4b9bb3b5bfcc61720755b0572f1a2e8663705118d0ac3303f67eb54ff639038b472edd99df3325974b6bf661a719a5339b35ecf12eb3b59d66e03b5e81729466437e6a3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b73 : Impossible (0x800002088080100020000000000000000000000, 0x2802002022aa62a00000000000000000000000) :=
  k 6 7 11 0x69220af4d9305c18de75cb581d729df6b44b2676b5ca1b047407f9f06e5d966903cef046b318a5af99a35f977994933bcb6d0ac19d67733647963e8b12ebbb5ddabce5857cb65e5d933485f5ddf2e1371f3145d73e52ee0ae598d72acdca74e0cf07ca736af619bbeafe0b51b11d760c866c819f8e06a3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b74 : Impossible (0x800002008080100020000000000000000000000, 0x280200a022aa62a00000000000000000000000) :=
  k 6 9 16 0x31a5bc7f2f95cb051a3acd20c1ea3e3b449d8fc72c0b459e0f28b51aad0a73e8ff037aadacf7a2e56a2fce56c33815db51e32437f8daeca3acdf2b9e69f18df736f7e2983d76d46ace46db4cbd9fe7a1b8b0bb3c0fc4660fd79efa9faf678e6a6e57a600df9b97e5e35db436a37edf863586454ebcb6ac7364993260dd7066902bf24c9abf76ae649a60b573259339aa598d03aadb2ccbb6d11a643cd64da9dbed3207060ad66eb3bf476efcaeda3159d0d76eedb26d5d330dc10af32fcebb63b6eb292334a6bb604cd4a55f5cf15f8a590e06837b3c114c8b2ebb639c5b8fd56aec236a375ddde733689d968cc4b51dd6ab4b95c251fd4ba3acdbee8f594a64be976709f2c860b9e0b9f6fba382fdc879fbaac16afb9fe5132cdfca89dcd7e5cd9171baeea244eab64bdc0272edf6535cff6236791745cbf6053a67e973c1f669b5fbd9694cd52bcfe4dcd31dc7c96ab7034726c1c0126c1460128df990cc9de4cbe84a52c2528a7767eccd275e30fe4693aaee81d46ecd14ca8e07431da07348de64fb681c0fe0379a7c68b9637ae28e86fcd59a2bb1f90053e7b3f029fd8d5b65af29a8d9781474340f72edf6693aa551bb744d719bf331a6206ace96d2ab7a1bb7860534cbb7ddb83c4d9efcd29e30721b53d5b67b9e8a6324c9e6702d148982a7e0fdaa583c596a3a5b3c890b6405dad4572e7999c165a8c99b640e2b77967c33fc9b725a2783152aae6196cd9788169922703d1e4d26c9b52b9051ded23f540ed40abbacdcb8a301bf312e0b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b75 : Impossible (0x800000002008080100020000000000000000000000, 0x82002002022aa62a00000000000000000000000) :=
  k 6 9 18 0xaab7c9744699d0a453a4c99a6d34d77c151bcba39a5f9d0dc3d1d898d75530c41c89efcf1a3d999d785d2d44b9733ecd66ec4d2b92f2973e882cb4aafb74ad999d74a64b5d4a6ddc97bdb6fda6a205322f69d73d1863a19cdc6ee79a44b6534da6cdbd0df9bcdc38576db54cde86c4c6981779ace9722fe54cf5529cbd1b37e5fa366fca6cb579375ad19f6deda45a5e759a7292112c5c9bb9184aeb98d68a2f9e8e14d54efb3fce8c2abaddcd57af9efa02ad27b36cbce55335dbc002cc76b6aba35eb9659ed1a57279fd384bf703d2e33491cc0f94bf2398d56cab4caed2afc68a7b686bf31a785b960340f3495ebb58b81695be78152ed73c0bd27d962e534efb2dab267db46f6bc1b2a3e1df805fb382db3ab4594d4622b97679a6782c9ac4bd4d9e8a03f5ae7cd6fcc925564d973e6bf2c73e7e1f3366fbaeb99a476d1c99d2806cb9e8c4a634d76a50d257d0f0b05f8bb5cfc2c73758978f2e17ae3e5cbc2c72e575d86c2b79a39b0de0f2807b6b6eed327b5d2f95ada21adf77a03029c8d7a03069856234040e87c4e95158fc3d17a99a417dde85dd30543fba385649a3f9755e65e8178f799ae5ec019a7dbcd639b5b55f2d5f85c9bdbed15cbdadf9f2d93b3079ed9508d620afb3c93cdd1e6b12d2bf5a07acfa31cf068efde0125c8d2c565897058e4c567419453c9262368a7925e8984e09168f5785e240893f372d2b02c72e789e4deb89976e9994dbee0709d0d69a8ba2f5dbc3331a94d9ee5779eda2f44e495f9675e24d26dee750ef379806342fe27a928c17f9557ca6ce86c4ae75dd553272e0a1973bc90ecf6b1127495ddbabbeb97430af97cbaac99ad6a3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b76 : Impossible (0x20000002008080100020000000000000000000000, 0x80082002002022aa62a00000000000000000000000) :=
  k 6 9 17 0x336bf32ba531fb2c5e4b5da27864772270e44c5d2b6afe74b58bd1ecccebbbef7723ed044b53bbce5dcdb7c62f3cbe5cad5c798bbabedf744ee6e495f2f64c9ca25e13c59e1ad1783b9be6dfee5c33b9b47b91d6a3a5a7467225bf68fcbc346a66fb7258962992566c6be5de5bfdc9fbbcda3dc8d2d4aaa1aedbffd012e199a4eb51c8ce6c374cd5fceb853a5185b2f0c2c5abd3264f14c879acbd0dc5ddcda9a8edf7ab4e912a70bfc9a9c9a3f9e64edf6431dbbb4c9de61264da843a67f955aa36499c554566c128ccc98ed213dd2f7cc33ca6a7b5fe7d6f96178b7ff21ee1ec81d1dd0edff6fd3ad4625dd6097ee94257ef6fba3c37509bade5bb113d5f6db7fd1e79b2c374adad86a2d47e889405c837f6fba1ddeeabdda4a4b77dc6d15cbb7fd0d324b84e5a5365c24af3db2a7b8f92b96fccb260a971f8190cd54f87b543715caeb3a038e95ed664ee6d53f27698ca154af6b20bb4e9330cd4eab4e9ab4a366e3ed7d9ebb54f3cd15cbb7dc2695abdae86d4d76a9e444c8170a556494746934cf3b202d47eb6f28a44fb9a565ecc6a654f6fbdaa1fa5cfeaf0bb5e9312e0b65d1a4781e55796ae0b6521c39eefa46aaad198deca53de566785f2d37a8d4b71fe52e6e581675f6dbc90ef96a3fcb51f21dbe6b988ed6f6d9e7e7dad24f9546e8baadb2a565db51357ba2cb9ca4769244ba2db215a6d33d67c8903e5b59e7e5d76ed3b3d80e0b82d6d16c5f2de5b27b40b83a198d23d993cd43b2c4fa563eefb4344d7712c53adf49a962db365f050eab0ace6d0abfed72dea4f2b9e6d4660fcbe1a73694af2e649aaeff79b4afa50165eb3866e5a8d6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b77 : Impossible (0x2008080100020000000000000000000000, 0x82082002002022aa62a00000000000000000000000) :=
  k 6 9 14 0x14a47bf18e292274b58e7463c6afa6f5c467962933967cb1480d3a9180dbacb274b59139edbe7ebcf7ae2ad15f24afebd3399b5cc699c8ef2629bcf16b1ac7691d7688daebbd12176f85dbc29e2d57d993da9d1c76a5e439e76b4822bb6ab9ef44a1c8d1377a8a8bf6dacfc95cda2eb9aad1f82176b6536ed5edf747c521cf3c2f36deff09b37b6e139e6b5a8c533df41dcc3de6f8cab328957735db0349a518edfb27d466386689966893cfe9b2ddfda9ecedfbdb5873dfb3ddc76cf3ae70b0dce913d98668981b53a26a382e533de99747b70be5ab7f2d34dd74cc6f648b34670a8c3db44d5bb7bf372f1528ce449edf2da5b3caf36ee5aeda1b67aed73e6b46775f29b77e39f231ad870984c86da5c5af09d7756fdbe7b7db6bb23355a490bd56d16b5d97556e16eafeb7973d5dab0fdbe7e6e5aadc5c2744e4ab6478a9575d1306ff0579147bbfaad21b577d1da98af74057aeec9e8625a2737f59b27ee7ad73cd4673448e6893f3aaefd7b7f9a56fbffb13c6ca6df649dae866cfb6a9d92e5dbfd930951ed6fcd864b4712b7fa35db16afccf6ba27d9bbfe297813532512e4fecd1daba244ba2689056a60b7ff257e7e9ebc14074312f27ba7ecd0d6b72e7992db49134591e7451adcb29b2407a518e99c1779baec494bf329a15c337fbb4ed12868dc8bf0da6225d90289c9e5351998ca6a251365b13075b48e246b437e6e5816690544c0d12fcc89cf6c326cc9edd3c557ce44e8689f2c3a25d9b13edac4cbdac2382dffc4b84b550df9c16bb48e258b58814cd36ff7eeb5acf164fb4dca6de88390bcb3639befe5e0e940a140ae9a50d3c5edf624ece66c1e07ead67d6b81e39b6cb9e395a605aadbf3a1a8c69e33 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b78 : Impossible (0x20000000000a080100020000000000000000000000, 0x2000202022aa62a00000000000000000000000) :=
  k 6 9 14 0x16e9156a9e0896e33d516fa792de678bb0a6ab52905edfa0577ed7aa97c31b205e333274ba5e2699353ede4a15c59e2ddea78481704d59be50f86e65c186badd5becd4014a714817a4f6b85d3bcc19973506694f54ab9e683de7075b6e9bed24a1f0fa4f89f0d1669643e2e1243a98474a4e42fc009eae15e0694e2ce6ab31a65905bad66e37fa919660b25a4c6cc1733bbdbed59b09c075b58b2866b77eb35666badf49f2878e4962878e33147c94be0f5b42f2af831bdc4d46f4b25f5716643e2db347a612d1e09bed66f7fdda647e2e9638f4d6f8dd50d59aa91d54941bb908f0766775fa5f3b5c2b8063fac698133522c5c3ab0c9f3410ae2e8cdb9a27c82b1409a0c148bbadf315d412dd7b9506391ca8672b0ceb02badbc9c5918b08604f16422d23c7322ba7c5e8cb3b521f69cdfafb3aaa7826aceeb89a0733fde34d56f29de0a8cc12a366e4b1dd880a8cf69ed7c59b3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b79 : Impossible (0x200002800008080100020000000000000000000000, 0x2000202222aa62a00000000000000000000000) :=
  k 6 8 13 0x491f878248fbae560aca46994177e1137907ce56efb3d3327319b3256dac7c8d324574f5626c73d1e6ddac4d17e929b579f762f942fdafa3318671283220ce9e39f974a64cbc2b4f6593305be36afd18ed366c4f8be58e26647a34cf7579f1b13e504e16a9d9b0597b8e6d9a8dacd55b00c74791e8ec76c955bae0b731dca9d989e3e8b823168d151d56f2d0fb9cab16a954d86c93ddf69c7331a382ebe6dca04d46d4f75c112d1e4765a30dfd2ecc5267a2d89b53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b80 : Impossible (0x200002000008080100020000000000000000000000, 0x2080202222aa62a00000000000000000000000) :=
  k 6 9 14 0x5bf52834c4f6a5049b297c13ee785c4d4a33b26eb82df377aad62826137cb6485e94638a77fd82226ef7098619359b8ac372bbfdaad82facf1b6fa3238204dd7436a6b361327465fefb3a4fd28c5533f855da5d723a1896a3bc88d04db6dabe2cd5923314d37626a345571f09e94a619e29a260e67bbfa6601df75a8e4779b5cdb5a957b949d68f46f77b6ed76eee699ed98fc936b676919c851d0de6dd1298edf634cd89e162953902593c1e864b4793e3ede6d1d29be595abdbed9486f912d2975fe5f2296af6fb51ed705f3384bcdabfa9e26e174309a77d7754fb4c4b5509bcc6a694eb314a2826135570ba6729c5a9d3059e224a789a9799ce6a242f81a4d4c92d5c4b51e1709b7cc9d064d970f12c92b5dafb7ef3146d4e0bdad97b3430b89bb79285ed5e8764c96c37e68412ffbb5ed3ee69925dac968795b2416ee999bda9c851897759337ce8dd1e8dabd9cd3eed4fc8dee127cd1a4c99bcdd06cbffe9189926f2ddeaf1fddd026e1c005093b57f90e3fb026d424a3155a9de72fa50ae39e8d884309a7c1fd6bf556a1334a7e9abffa6ffec41915de5d926409f29863ec9a99331dad5c13e92a6490aecbece97f2e269d5ffcc7a312f8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b81 : Impossible (0x200000000208080100020000000000000000000000, 0x2200202222aa62a00000000000000000000000) :=
  k 6 8 12 0x206b11324de0b81b0781eaa836844e502ceb54a2df489fd591345b8db6bc5392cc6a954c1e99b6608e9b6b6d82e39f9d3c8c46aa85311a25b53827f5f8f159ad4f18e78e3b4d2b79a2505eab59ef368b7282c159b42a320d66d0126a66962775a8f66f88ae9906ed5cd31cc4fdaea3167caa7c20b053679f714b928d50bcc7a34a7e96a137553bd46217e08e644290fd89d0536a7a312f8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b82 : Impossible (0x2000000000080801000a0000000000000000000000, 0x2200222222aa62a00000000000000000000000) :=
  k 6 6 10 0x12ba54ba7aac530ce56d7b85c14c674e5bcd3668b2e86857363edd1e0d4990548e7bba8f0b92a3347011789ae58e515abbd3d0a33af6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b83 : Impossible (0x200000000008080100020000000000000000000000, 0x2200222222aa62a80000000000000000000000) :=
  k 6 9 17 0x235ab89fb49906e7ce2eab75bfa489650dcf9a534c8ced1af4c97abe6e6ee0cc76b534c91e6afcb64dcc1b81312f69869011b45ed4edd209250802d12aa02065a9b166361bb4290bcfb90c89ca446ed0942652ddceb219f3f2c2f64cc9265f483b4861922f65a347690ed768cdbb92696cb0c85f0c2274a475255ef2d069991ea8ce7cd5ebe5574a45c470d43c8abdbd323fe5eb8cefc957ca37735b95d076bbd2c09ead5e3663fbf485e234099b1a82368fea95e21a709a934a106db4782d0c9f33605644c598c169519711b836ee492a32f1ce452e9f4addc1981304ce0cc549ed1b335a4352a4217cc320cda9d97aa7559c9ddf7062515275b5bcd03e0faa7c0ac8644d14a80c6efab58f8e7e9c391c1804fcbba60b55e9dae2cceb6bd33ce8a5207e6d92d1bbe459caaf745c1991284056b50884b3adf20a2dd185344f771b7ce3314828b7dc9d68cf69b97291489e54cd60f4377bd10960592dfa44d3af2bf4b0d6a615a8ecb95fad6e4b46fe54e4b2d65d02f224a629dac13aa1590fb247ea89a8dfb2a374fd751a796a675ef3bfdaa4146e2ced370ad5e9639c2d5233daef9fad46b50eb4a62591334f54afa57bb52cfa20ad299a85e45f4534880f95aacc9e9149828c8e4879bc98e7c91ed82c7711f10090321e28ade551c4d0bc002fd40d19b73c50599542a0660605e8d83feb8e699aa0a4c9e6f94935910b80d4d5207a29d64589663d1a154b578510d148e778ed238928d548e0c3be97eb0c8568cdb9f24c9831fbd8b8e6e37698f22d0797a3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b84 : Impossible (0x20000000020008080100020020000000000000000000, 0x20002000202022aa62a00000000000000000000000) :=
  k 6 8 15 0xc376a4f453db4b0169dd357059a5fba57c489642528de5215f6619e52d0beeff6ab52be244b9afa50921f330cad6b3b492d42d1b8dd17b36b08c36effb585dcbece17167281e941231c960b4ac5e19c8d0bf432d05d1829937e694c7225ad2335678b0cdaeb5d905c2f691adcb7db57b94bf7949b3da6a3ddb34d601e94c3619e256b82e79aed32690ee8603edf5b9903f6ab429c8d0be18fc4a7098390e36e25f8e58e712c5bf146604b7c810f69b35ad86735fba5712556210c699cd621edc260cd2ed4ad7681e6b2b5da15ced33e46d5669fba5eaa6afcc0b3269924bf386639f6f8b4cb8e669bf3d2e13cd75f49898bef120b7d99a61bb130a6db429a4c5d6bddb0721a93 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b85 : Impossible (0x20008080100020020000000000000000000, 0x2020002000202022aa62a00000000000000000000000) :=
  k 6 9 17 0x1ed89b85df385fdae14d2843d98670bd8ec6bb0d1211a15f6ae9c4d3bc53246304f57b8c27a8ecfdad1be4ea1b8575ab3ed2a7dad89aa8119be369b69ed62881a6505384151bcd77e694fd9ab33da7b6d36d34c95660738119a6df6f84d56d77d5688ce6d7754facd8995e930df20b40bb0f6b95f66d6248f1a4d355bacd29f2ab73bd198e0ed32c312c812edf519330df9559ed35ac998656a76a9e86c97d9e59eff28d7b40a7cbf5f0709675ab33dab790e5b3df8a74cb11031896c3abdd6d1220b5cb62b864a9966affa1f96598febfda0cbafa2161bb13c5bae6cf6789d6e996219da31375d89e25db9edc1c304f771b55b6782df660b589b334c957896239fec56e091a7bb7eb0a6a4f9703f755a3b7067cc14d6cf5678fd647d567d557a386106617d2e8c298af61bd522df67a359cadbef0c09a059e7eb7ee64d299266b99097954fb4ed5cb267a206e93135adf6ce669b1e0c1c83373453915dee688568aec8f6c5933c68fb2ec7cd77e6e36cf7222d2a38d62d0b1dbb5f2be829e8c4b8dbecc4870efd2b2aeb8261ba604e102f8dd3da7031dba712c876bb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b86 : Impossible (0x20000002000008080100020020000000000000000000, 0x20002002202022aa62a00000000000000000000000) :=
  k 6 9 17 0x12857259bf162c4b3da7dd12c40a67b7cf34f4bdccf368935df538967b7cfa5e1ecf6c37121bda387c10e6eb462b99735aa66a15e3e1f2d951d178ee63cc12a728f81db239f2220e69d0cd4f853d43a9eefa18e68ff5779832694eb6a9016eb30b64ea6694775d6de58664b95b2a57a9a1c17b5b2d9a31e25bf335a2cda04c5759a35b57e70bbae52fdcb3f84e7f6489a2d827e3d9be7d9a159add2125da254334857b4e5283eb34ed254ab4acc763b05ab5842b44f59a34e26e1c93358ad5b96b58d713468b5c59c397bf2c9323591026c1e4b350cf2d726f94a722cbc51e577fb82535a8c173c17239f658e5039ea36ae521922785dd7136bbfcbf7b97cb6df220d331e2cf7f691356a6abb76953b2c17699edda709d7776988fd21792619beda025b96a951959ed7dacc9bff9ea459e97b5acd222254e89bee03c51e60913f92f4d8b2059b09a37c10c1247375ed2428ebb639cbe5215ad61713492b5ed7e3026f9a8cb7e1124c8c444df35bc6b59b228e736cf62622d6896212fc6392cc0cd51c49f9aad1dcb992cb1cb9f6444eeb61a17aad9f1409bf5927bbd9f45b4e866344b1112a7ada33b624d6c5cb56f3275b5668534a7b59b389b75edd52a334c5750cb05dfeff2734d9a567d128d6b44e853bed9a31625973 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b87 : Impossible (0x2000008080100020020000000000000000000, 0x2020002002202022aa62a00000000000000000000000) :=
  k 6 9 16 0x1b262b682d1c80aefe56957fbfc81e0fb7ded6898af64991ae43302c4482dcad6633f25b7cf6bb4ddec723962644259becbaaea26298d619daedf604d86894a4861944e5fa7bfdbe54e44b7ded755c2b24ea4aeb6ca270bf1fe4737de8f54fc51ed6cb77ad10c2225a98f569642d10627a1f8a3a67ccdb6bf12843dbb66868df91bc704f96286389a6157d96ff460e4b9d47db6d9efca67696a99a2535d76eeb1c833536df553bea3775ad2adabe52fce47e351fd7f905b9404d689613b4c2cc70b8b4484f9537a33224a57689576e5223a1b6595a8d76d1c80e44bc2eeb94da759b65fbe1ea18d67b6125463c3fb357fb4f9d32fdc7225dd6ccca8b8a344951bdd6b435f33451bbecf1adf377c5382f1346f31a3275ab4aedc5aefd93caa1900ce2bf79ac4bbad47f5cac4df199db2ccaaef9f69a8db3134c7f5eac24cf87d66453c2d68738439c1d65a4bbac99e1f533f5c4db1dc135277bbe51ae135682ce1235cc63b6dfe40966f12eeba5aa765c3d5f8a04c6b5ad86ad1a55487691ac12b4a3abde376a32adb3c87f36629f5418a7f1c24c7691ae99f33649a56bb7ea9f5703f25dd6ab42909c2f36e11ed92ca7acc51dd74cd939b6ebcda6dc9204d6b826a4c96c96f1bf560bca76bf2646a3f1a653235eaed759b47127e6d5ca5fbc13c7ab5ddb3ed37d3acd65df395ea8666b12d4775a664f743431fd76bb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b88 : Impossible (0x8080100020020000000000000000000, 0x20002202202022aa62a00000000000000000000000) :=
  k 6 9 15 0x4d823e45bb28df6a14c69c12e9aa459ccf16866eb8d3fad5241566fc14359b806fa3e964ced60bacd56f21f234d49daddf0484a930c8d3d552f0c136c98a3aa90c69813d5c68e34f4b2677bb05b891c09a6d539acf36ba9cc634acee3a17817449b37e29ccebb576b3353dd76fd5651ea685e14c80d7f582a87eeade8e4059d2da5a21bdcb95d291d2a9f2f1ce52574bf5c29f5a2d559bd4496130ca0c3cd2338a66069a93b5d8e4a8000f9eebb67bddea39db244c84d09e7058207e2813b26a49da8cace86fcdf30407e9635a26ef7ef5df5db65eef11aed9105a5a8e09aa5f3a5a274f026f9510b7504df98b359ae48b6869851ed35531a7c8c57442d1f84c169171f0705a93c67693aa2a3a24c7f7d3226d56dcfd704efbacd25a64c669ab7a1fb3dda7b699eeda1b3d869fd50d122582e28102bbed06e25fd704ec76cb15e6b052e97b355b6f94f57819a24080c5ad3305c8fe7de966983712c99d97640a54f77e1ec9678b5e244b654a03ed369d1833b6ddf71bf628d5982e1fe0bad08d12d95cba8bee0aaaa3066b36fbf2d1c19e2813d98534483712d598d309ba166a9f94c6acc971656410ec0904c299cdb3e0f8008b5e335f4e2360b85312febbdd9edbefa3768d133ec1674ac5c6bad7fb4e6a9fd9e854aa5dbe964be00b06c4e99853c7955bb6d5ad471b46f50adfd9e8ddb07a856e2ce97ebe37f872b5cf3c4598d3a1aed1ae4b5477df448d1669d8b12f19973 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b89 : Impossible (0x20000000000008080100020000200000000000000000, 0x20002000202022aa62a00020000000000000000000) :=
  k 6 9 16 0x4aed0e6eb451b0dc1791b266bb214eef6f9bbdb320a9eaa375c33327b96c8d7b91bdf9b646f8268993dde8993f8e26dd0d6a3d5d503b150e57eb3189729825942913bbff36b474485704fc78bb9a1fd18c699add53546714e26a2e0e570f433535c1d5ec6b95f3a2a4c73296e645e71aed426c57a52af917e362e098327351bdb323b2f54d315c6b62d46692be686f2266925e2fa4dac68162a3e19d9c045f8d89ad67b54e679499f286bc4c8d99014cf6a9d6ba67891eade8e89bae968e178deb59a46f51e931897f5aeda04bb5c57627da912d546c45ad87fb68ec45bf85a489f4ba61d4d4ae247b56bd51e3102a536250cc634cb9da89eb5aa8c5270b3c94b0eaf7d9ba78a6429a259672f7a351a27bf304c8351de954bad20e44a58f57bba6a89193476956fab7fb9e4a457f57bba6a9904b46c59cdda127e6a334e1356dd7d08cdf35c1a09659b5b5787f60ae7e8d6b39a47b1f6b227a903ccbe2669e5373b5c190159a40b5272a078976a736af66993e8d0ad1b0341aa917a35acc74a09f30705d335bc4dad56912d6c4f8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b90 : Impossible (0x200000000000000008080100020000200000000000000000, 0x2020002000202022aa62a00020000000000000000000) :=
  k 6 8 14 0xecddfdb229318967b736910d6894757b5ad86cac13ac92c17b2cc98e54e379109777a66abbf401dd181a76a444518ae35c135afeb6c99745ab5a367ddfcb51fb7d9b588c594d6b826999399731a9335a67a9b75a25b2a704ed06bb5d824e6c4d0180c50f29a931a7eced51bd9f7fd1488dbfdc1e19d591389b7ffeae5b4598e26947f8829caf0b7c1dc65e1988c53958d3d9d4dbfc590a5160b87c3caa77ab7d9b51f92550a794d99d7770bf6982be57da7eccf6e8139edc2fa5eedd1bb740f6fd3edf46d30a7b9bafece266352659c2f5c3db57947e90aecdf2ba9714cf7e5709ead466acfd9ed68b619ab5dd56d5ec7f7d90a2222e993218f47f348f626b5c2c771a7a48acbdae51be38345184db3dbbc70a694dd19166312f8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b91 : Impossible (0x8080100020000200000000000000000, 0x20002020002000202022aa62a00020000000000000000000) :=
  k 6 9 13 0xf489fb5ccf3cb4d33b593c9e8a8028260b6df6a9dae4b34c59744a31a6acf1cae4a678678e16ab42ba52ffb43b57ee61409775f2dfcaadb2d894cd6b44c61e0932f759edaee9962624135ad49da98a1be7acefd14637fe6dfaa34677592b1e44a5da59637ad755df39173034feb619adbac530a704a9da86b04857a9b43527c933daa248f7c3d5a37c4d92fc3c19cd4ae2a37d0eebfac69fb3c4f5e45d57af3192c4d5398c7fbb5d19d964a69ca92c69ece96d6eeda8de3d4d064a6931fb239e217c3246ab59689ec13edd999531355a27ae3ea2cf4ca66e9a2dea68cc60bb372b83b37f6614d328b4cf74e159bfdfecf89a9355a9933912a3567628c792d97239cb9f822964178d63fbc543dad91e3a4f96bbf6464f4603544f7f96e51cb25ae6c4d6b7db67b1fd23b583731fdf2a8b3d169139531e8d168de347e639c64f56ff5a239a2d22c697fb09a135f9e26d70b60c5188da3ca916e9dc9ca81c19f4e558b31cf312f8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b92 : Impossible (0x2000000000020008080100020000002000000000000000, 0x20002000202022aa62a00020200000000000000000) :=
  k 6 9 16 0xd913c029e7be4b25c0d2cc8dcb74b0d26eacc9c8435a829b81cf5165f9233c4abc806de67b397244ccb29992d76b13966b6b9c8e66c977611761bc44fbc831198e70e19018d70c73410b7238bb4c8c455f24c31cd895db21d7779bce499a537cbe5f23fbc4db2a3730ecdcf5670c7188814ebb47383408ce79d563b532ddc4b7cfa58b348b321dab26c9cf22184678c96691db3cd4694ca9ed34ca9e4ad6390a45896ab80b3f334471dd88434cd77ccb93725167e973f09a93cac9518f9b3e4b7c9975e26559cf12992cf721d29a4c6ab74b1f812cb957e6c47cc959ee4ace36f6d46e7b5cb7e78cd49817abb41a7cddec3586d392b513c0bbf18ee5d963b694e6bf34522d29eaf12aa03f0873b657cf249246625913e5c58ee80466b67947b96aafc9e11663a59252a376ee0c6212e56388c5273b5198b57a376e70993047321f97f5c8d63e947f649aedd2d96aa6a159a666c93ae1168348fc54188f59a2d35aab1dd191fd763bd50beb990ed6f9313249039a458572707559250124abeb32aeb1f8b23218130ce001bf7f172388e3b9270086a1ad9456f1363c8b12d6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b93 : Impossible (0x2000000000000008080100020000002000000000000000, 0x20002002202022aa62a00020200000000000000000) :=
  k 6 8 14 0x62444c99d46692632fe4ab78c265731af1aee4a4de09c73a5b8cb55667360bacd03997a18ad32c07eae04425933baed6c10890352be38c260975df6b8d7233dae50368b81aa7ae755db3e894fe903d42b3826b5a2d264775392d24d47fa260d68b42ba2d86e65c2904ec7b05f8b98d32f05e19d550eefb6a63c58ed4992f331faf126625c8d56caa81a13cc98cd12d5578668193851a06428c4b266aa14990065e1992e56a4ef315c894340f34378245d0db2e2523f1a64cb9cdb3d332312d4779b1f8ed44ef3326999391096d5fd7759a4d3cde399140da1fadda70354be5785a640f6a4395a5ead89fe7af2ab52bee3664cf6e2891f3550619da89765fd35564913aee91ec4c9494684bb2e47db54ea5e964ebdcd6d33cac88bf18ed35bc4d97cb22d9a258d6c5ad6c3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b94 : Impossible (0x20008080100020000002000000000000000, 0x200020002000202022aa62a00020200000000000000000) :=
  k 6 9 16 0x8c0f2550cf9785865fbc0019aaed4a6418983f4a2e48cc4b34a5269b88ddf2c1cff123ace95663c0116491ce0e112c95c9b8031bed419a72fc233e489e274519a92398283da64b606e914b9a46f8e10cd343499896c3bca8d2528177e0dea3d2c3255a2932192ab129dad939ea04b4676fb0ac96c9e7b546a9f63928d20e589ed68a0101169188a4f170eab823982fdd8990ed5cff4c170364bb563d4625e56bb48f5ee95c49868928cf6f5794f5731c970b6ff724a5ff74825a334cf53919e4f95518fb176b9725a3356619adafcc48d588fdd473cf1edb84e5543130bc96bb70bfd1cba54606eceda23c393f329a45a3352605dad0a5e559aaf929335af9bdde2d7321ca8559fe46a17911a9140cc7accd3cdef731eb94a83cb626690499de759aa7cf72ff4a562f1646430264ba5c979bcf39563d875c12d6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b95 : Impossible (0x8080100020000002000000000000000, 0x200020002002202022aa62a00020200000000000000000) :=
  k 6 9 14 0x55afc8e2ed418ade3f640b22c967baed32ebb54b03cd701bd7681ccba8e09aa512879a4660a8de4b16775a24885b9a48949c8cf6ede7b70f21e22ddf3758670b55b4791be6dfa05e8e4ceefc2bbddf39533ed5aaad41915d6b36ef48d66d8fc2fc2c29aed9593cadd74325be24e990175c333278c7753a2606b1cbf750391ac9495198235b7322baf11be0bf4916176afc517792bf7f1c4dfa31c8c4b0c85e99f3c0c976bd5a3d777cbb245993458b09de2992422c5d0d821edb2ee5d96f972558275dbb1de2a9f6aeab9dab6626e57c96d3635deeeb8259adaeed90428aa3835d8ee19d29ed727a350f047b6bb7f4cf6c8f14f3ea7da34954706bf4907579f8d8b026b5b0cd638454c39b0de86599bfa81e1a240e4c6e64b6a353128736868361b408bbad155a178d74cc529967156ff5d0e4669c2e37a86cb664663d5fbf5639b4ccf5ce06ee6b98b389a67c540aed8625c6d06d3e99da74370625fde37f0da3ccf0358fa50220feb3532ec4025335192f847eba64a3ea31ad86b5973 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b96 : Impossible (0x208080100020000000000000000000000, 0x20002000202022aa62a00020202000000000000000) :=
  k 6 6 13 0x1a4595b748c89412267cab7d333499d5b8b29925da6b9aedd662d32634c169af17324a4998feff95b4c974ed4583413df9df325a67b339b7fd09afcc4b251fd7faaf2d6c3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b97 : Impossible (0x8080100020000000000000000000000, 0x20002000222022aa62a00020202000000000000000) :=
  k 6 9 17 0x15367843a1d2e04ed209ea75ccd5894be9faa6b14ecff2d552ec5eb394bd7d26ab0c34e9712f48c9b0d12c5d212c51231b161905a42ff64b25d5f6f21a4c8982d35a2535da4498bb5a145421f9617bd1aa5d29a344bc512351398d8bc5239935965864e690bfd9a7499131fd93339a45d8857f69215cce68afed7757b39a41889234c16b1197b5a436e74b94028605732fc98dabc0ac2b90e39dd309b95dbbcd7a59be11bc68c5bd3bda6a3fb5277b7abded62f6b1bef8d560d26984d6ef74d299adcbd0f335497fd526b06980ec26ccd7c8d3bfd8bfe26e5577e663fd43a93be70aa41a765cf9e290681bb09a2cf29ce4135cc5ff3925c1eb37a6437e7a37cf865647fe8f571ffed689ad03e56437e6bb57b81fd94aed6ad7a5b1335afdc16c17c5f853a5afb459b0d7ef7de09d6d3da97bf3526acc1544f7f4e13dbd76a53e4d46b7fc9e4bcdf5805c9990df2c4d3f558843bc9fc8dd3e969600e6c8604c32bdc02379c80626fcd49f17090fc560f5043f4acd22219e4fcc9fb3b4c114b1486736e9f646f05ee61298abdc104bb4ca7b295ad413b4b133db87bd2ce6e9f29cbc16ad617babdd9f0b7e9f04ee813bd1bb494bce1c168de97e0167b3ba10c338b8a8aa7b74b4af46fa4861585361bf9bffb108634c33a439f2c26b7790c58966bfdc8f37865069e44e97fb91d8b35ba7b135ac09ca56ad357b94856ae9e65c492b7cddeb5e234e09da74f6275cc96e8dd2527b4f9852f00bc045f6c4cf6ed66b5bb82506c4048b3219a76894f8b6cb9e55deba3784e539f0574359a42f4a91ded46f22ff6392af271ffe9312e537ffd60d37e6c3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b98 : Impossible (0x28010180020000000000000000000000, 0x2aaa62a00000000000000000000000) :=
  k 6 9 15 0x14681d88f3022b65ecbbac5249b22a64903b51e6cb32f064972fc96a0ad62eafb2c49e2242ae95eb893199709a2fc4d12679d11327d1731e345d728cc8e24f799e74e234cfb2ce6c1714d97432e703648b20b99c6b6bda9892f1bac66a4d1ae66926cb31ccdb1db5ccbcc89f7c6e1d719aa7e1e44d46b92cbaedf13f506e25eb07e16c922e2414f32cb92e528dcebb2489b664fb2e66e1e63aedae68f64d912033851bee84b14e17892af3c15b65a644f93c484331d13de79913c06917316b496d56c49a254b5ce0c299b006984c896e4eab5c80d2a3a6b3678a798ed456c17baceacb2e6f340f8b9349aa7a332bf19498aad92dda6e5e56d5e8cc49f26cfaa53d047349a843c98e3229d1f1785b9615be4af4c9edd3d9e8cccbf8ae4c49ae4c49e7368fadd72605880198938188d85b3e4ba24c7f5fa984af36d1e15139b649e26cbb62444c17d063dcd9665f0c8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b99 : Impossible (0x2000008010180020000000000000000000000, 0x202aaa62a00000000000000000000000) :=
  k 6 9 17 0x7b792fcce69d76ce3336799a005d26a1e65c48d9d8eb6da8969350b32e5275e52fc94d133e68ca5cb16ea7d0949577ee7cec7294232c8b6a93aebb5884449b44cf9a4d94bf0f9d8ed597e9910f300e99b3948d3738cc26891d332d99f2e2f12bb78ae59126489cad5eaf60cc968f1555aa322c290ba4cad97cbadd8fa065da951d32e69342f79bb5cc6b91d6fcf0b79ad95dadb48b51d5fd0b6c9976cc51a98a5fbf172592476b93f3c2d2699173cddaeda22ed0af69a1b9e05ec6234550b32ce6b73d6e889ee468e69d362cd9e53419ed23ed769a52a8562833a02475e127ce899a4d314cb83784d09a4cfc66a7349599a0a2674cd9929d7a2f0a24e580d42921222d14eb973b1838315c9fad1053f106bb78f24f8d0b6a76a691228eb6b1f428f1221da976c0e29e6d5bc46b5213533c8d36563db681df98964cf36a8aab1ffa8d3451209674d958f7e09fdcfaccbc27294a94e3281f2899eda1c7304b7584dada25933f5324244b3a66cd76d01afb912e36eb724897f599689a236d42ec72ed4284c30f86c2e664f1715f99cdb2db6b1625d8d932424d7e2a0c561b990ad0ad0b6a704f148a93473a7ee9350e15e1688177ee15b9b1c5858a45acd064b638725da9d0cfdc99fcc3a1b39536197b197344cf7ef994489d9056858f301b47f285f02bb64a4b65c322f95cb2563ecb8f257eec4ab54d97e765b3392e1265e0bd9cb9aed3675e9932f0331d2c024a1c2b6db59b0fd0cd42b31acc3adf9e174be70bce6d968c3762f92d5ee93986e1414d56aa953326fcd0bc53aeaa65db6c0c552c06fcf66b978501a1316f370191b2a5d9625a13 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b100 : Impossible (0x800000008010180020000000000000000000000, 0x20000202aaa62a00000000000000000000000) :=
  k 6 9 14 0xd274aa2462b2e51bd0e996ada9f254ecce4b06ef73e89333df4cc9637f56084d53ecbe184df075c17e28e0625f2d17723a349d069aed63c89e39509b67c0e893255df9a8d0b54d975fca85c28dea206630ca662b3ce50e9a287aed92d76f5e84998198d09aaaad13455dbe342df347a1feb03ee6993cd9feb94a268cfd509c96bb48a018f46f993dafc50b6a7c5fe454e9e26af41d46b3509451cf3a65b2a7a2b3d4b1ac46a9f92a77e68b64abd9ea33a70395b3f867354f2414b962c131ad8826ddfe1f9b5625e6457eb35a9a4d83da85604ecf62e49a5c6a8da9811f992d17e572fa6a9c8be4f8f4685aaad7e0bb6cb21eab0c7ee25a1353be489c97637cb5f2b037caaf538216deaf049e3334cd2b5ed4f8b59c974b17a0daad33a3ebd162ab6d6747836ac56a64a985e99d18381896aa995af4ab5eb37c374dcfeaf77309d6532b4c8233cdbc7cdb63face13467d4f36dc756bc973cc19a0d13df845d7a24190331ccd316b90917caeb374833b3e56893166b17bf35542f04a2fcae5a67bbc916d51917cbd4fdd8aafef992fc6aa45e1c8c7a342ccb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b101 : Impossible (0x8010180020000020000000000000000, 0x8020000202aaa62a00000000000000000000000) :=
  k 6 8 16 0x188d75da7cefbda8b3478dcd3d5f6b9d69c6faee49bef53746620988d3e2a8968c59d135dabb4ab9a6d485a8537e7c40af46294a83c33e6a29a46bba7a70ae89f176971a05d0f866337c7015cddd711166634f30cceb65a99e2d18387df32a7fb686fcc52a77efab681d2d0b2490409b6942e4947658a8a9d5733a7036cf873d89b365b5ff92e7e50b1ad3279227258576b040bf14e9e291331a291be1569a06fc192dd654c96c9ee91ac2b5ab2c4b848d75ac1ffe50f121bea69e4698978f29acd65f3e161364b5da25df3367632498da3e0fd6d36598da1c0c16ef4ba38512429d6b5658976b4d234cd325c2e1f87b31bd4d594a1f28cd92f946b39a34a03364f2a7036a3adf9e275e8bdd41f134988e727b67c788a689d1635a3adc4bb5615a13 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b102 : Impossible (0x200000000008010180020000000000000000000000, 0x8020000202aaa62a00000020000000000000000) :=
  k 6 9 15 0x1ca2344965d7247fc18ad3cdb1e4a8997f138992f8b1566fa0cb0662a6797322d93a774837a065ae41b89315a5dd728ddb2e4c19d9615d299e8d9f14f30373612e8ccb62c4b6acb6d97f3d1d6696d8200cab079c48c58cd33b1e09b32dbc463466c9665e0e8bc49cdc00795b80cf6afcf44c5d9096b3787a996ca80264eba515accd00cfa69b332f94cf66f4324e0e9a334cbfa3067403f645f5649c3a258a4f062ad49a6555e0cd945b2f02ef895cd0c19917ea9341b9706b0ad06993609228a8abd9169913c88cb667cad2a68b5e4a654591046b579c66a8a2d8b866236ebc9f4a347431a36cf28d72565856858cd19a0dcd865be4cf6e1d35c893baeb71f683732f99749e2d3837a56e45615d978933c1be11cd5c8532e74339addf16a0c5accf1699ee4e941855c2a2be4993b2c4688d15dd84ca13a1a6d423cd66cbbe8c3c95349b67e24dbddccb066fb6819096cb8a18f4647b0c864ebb7349bc79570ca009ab4dc8bc32c1b8cd2ee8332afc95a7246b1cc15c5765a4db3e2179538b948501b9851a27976f13cd997a34c9d01b9871aa7c292b1a4d03ba6cb2e74302703 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b103 : Impossible (0x8010180020000000000000000000000, 0x2008020000202aaa62a00000020000000000000000) :=
  k 6 9 18 0x397821c950b248942893bbe0fab3509b67c5664a10342f19e4cab37a1d2928cfe199a90ece9159a937aad369d22f0663bb5db77887e2aa711a35c33948d336e533a729caefdd56eb35566e278332667ccd6554e85b5332e5265d13fc8ad56f5e73446d0e077cc87ab913c199ad9e448ae469ac02a6fce332933c19c333e689e640d4ec6295da035a25148d745da85e634ebb2c946f43dcb42ecba70be07170b878ef5b4b9ca0ce554f27f0d068e33b9c48d128c97879b46f4547cbc5c96859aa9c8f11a8dc2bb3cd32a810947c58394c536ac66864fbda74783c49b355a5dd070a4acdc284597033e3d3833819976a4dd5874853bd59cb5cf8b656a60951fb9d3150900dfc28b355da34cb95565ca5f9a176d5324c07e20c76c31ab07d592eb7259242fa9cb426f341947cf1c955b9bcdee6950a0c6ad960b854023606e9f3a245a16a309a5dc555baad86d19dcce9ca6af1581acd0bee75be5395b8b5c9a660333400cf169e606b3dc973d193355eee63d3a7048b81894194a2e2925f166591efa992d34a17b97ee1557b96e486571a725864c6b3616df77b72955b90d2e77895593e2be53ea68faf8b9db5f07a3d7a345e2e58d6ab6479a2f950f72d46acc26837b5bc712c554e859d334f571bccf45c2e679d3c71265e332e6bb576d6d19dc655bd7019be64fca665b52d5cf348b7ca7598399eacf470a67853e64f3067f5f8be742df9fad852cc8d86e151999703ea7c5b671459f2890de4b5768536ae4b79c2f0caee4a02bced53c1c96ef3a19d069e2c5f6bf33cd23597365abfcf616ee9b7f8b04f1a65379acb15c4b827e3b1813 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b104 : Impossible (0x20008040180020000000000000000000000, 0x2baa62a00000000000000000000000) :=
  k 6 9 15 0xa4269df25e24cfab4eb1ae269df3dc53d589d4975dd3bc6b426291bda988d6a627577b470a833ca373aca665bcd42190a554cb92c521943cce6350f00eb32c6b19d8ad42eee679e4ce679d4979b4cf5ca333533da8758d604fa9e3278d5a85eb5a385251aec6296beb262d69d725a2778d684d4ba5fa097a5ada0c43c330a46e3592e9d0f413c0bc6f2afd7c49ea1f235da85684d542fdaef36eff278f0e6a1386789926ae87c032cc649c499d40570b6798daae16199118d0ad060b949f67997b1ab85f6183593cb98732fabc529b258931fb39cb310597033ae89aa57324ee6e571aecbb25c0a79fd0d207f83c8365bb11b8d684c06d9e25dc5ad73d7ca88f6e743242cabfceedea81dccd2d7c076789f6e4424bb305af8165c9675aa4cbaf5db6485c840e150bd6d7c966da9cf208c90b31fd79b4d46f0cb1e817800cb6a23301aa34e87a00bcc9e69921e8279956a9d3eed46fa99e6336a762b68f732d6b3522fa935a2f63b9a8ebbbac43f7795caf2599675ed619415477e658f42406a0cf9bd3219e2d9490c78802b0c9244b0c865055675d6d1a2376a95125af199f339a6a0ccd516daedf9d8f16a2d3a703618936fbeb72015d137c85e75d96f570ac7a9dabc51ffa0eab81a8b97cca62263eb01a607bf88d6159ab3068eb7e684c76856b7438aff5217817f67a96bd0903f36a6c3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b105 : Impossible (0x8000008040180020000000000000000000000, 0x200002baa62a00000000000000000000000) :=
  k 6 9 14 0x6da5ded70f05f28adf56e3332c56ce234f9870079c2e81a99973b67b37704c97735084d66e30db977b4d1f1bb28a9d60da8acccb9da679d38f6302773b49b8c02ef37d9eed14ab782674ddaadce847b4274a41a804850e7902e6cc9419aa8d631b6b5603c70ba11a9ab33a197d4d1267f61b794a2412c4f0b51cc6da154ac4c567bf73fa1e338555b9fd0c28d2adcf35cf2b3a684eb3a85cb6c975350be13ddac4b2e192d9642fab7864a85f09dceec6a58a8de02c0a55bcf68553fb9979d35084e36b17a3a4d218a83344f1ecedcc63536d8a603b53a30846a665d13c46fc7176d5db6d138c91e6aedb62f2228f6719c5998ac0767433cb1337acc566b1559667831dadb44a2bc708ccc0674d09fe4a6d0db681e293253406088b212f8674c964835ecec65351bea508c6f93cf5685f06193649e5b50b3c98c0665fd6f360849c380870e430c8176a665acd79a65e5ef7327ea4cf2e66286db62b8a6e99a448aa63a18aa11a98754fd772306cd89dafb3e6773476b5311a25cde559be2cdee77433662368e65933b50bf36ed354e5729cbcf9e6d4277368124bbac535cc883cac1820acd9ee6162b80ccb3a789d724a1e60d9eed26186a6193c80d95db98426a665fd6c3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b106 : Impossible (0x88040180020000000000000000000000, 0x80200002baa62a00000000000000000000000) :=
  k 6 9 15 0x7adf1aa7c6f4cc998c97b5e811a99b3ebf5b5c2e63b78170769164bb7897a95393725abdb136fe04a4c62fe7e16bbf583c9bf0f17bb3672a3de0f3ce1751e376da4cc97c7b9e1b5361a67aba6d22f97c06a52c9b9de6981a6dd89c0d226c3aee9865b2ceffae954f6bebba6dc7bd67d18494184f6be1bb7d73e5b85dc9f3cb709f3335654263d92833664cd86ca24610beb51a13c48bc1f59d229511a1fbb972769ed222ad1885a8cd3ddcc4532525c2fadedf7f9cbf86b7dc8ed2efdc5191efa992c155e42309b70ba1fbbbe50b53eb3daf7229420ed1e7adfa9f776da0c35c3b514f3b629eb3a157b61933048a7bbf576be0b9da04cdbd4d0f97c051ab332cf6f51f76a12a133225a619013ac9ed6af8492769ed04b332e1d7245084d4b95c2f24823a3cb17cda256593381a85dc1ef2a2475c0deee8cc9387f7309a8f568576db6fb9db94eee85997b5d8f54e6348fe7b7d814edf74364bb917399cab1711bcce8533619a4d25b54685829175025fd763 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b107 : Impossible (0x8040180020000000000000000000000, 0x80200802baa62a00000000000000000000000) :=
  k 6 9 16 0x22d33bcd12637dac0ca6ef45ce9dad17249b3b5a2fe9aef0452f465cd3299b562d8663488a06fda3aec6496bfcf6755bb50197c705e86d32096d9e6f7726fb5c970b8403e86f8d4fb1aaa0ea2ad13b9b05dab44b532d578f704b24dcffaf80d5638cb173049b9fb540826acd4b3acd684edeca333015dcd63e01d6a3426ca93506c79b7c5a9a3593609c76b50fbbf341aed2259d068f7d9957b509980db6a11b6c57aa20c9509e1a9b1795b6d3ae49f19577c2136dbe0d23f909e53d4a9e75cc6d3a196d00830bbed538f3a4a10e88ccc2261a98564a85cd5a9d2d42e24d42666942e7b6c778ec675b0f0ba4dcdeefa9519735217ed66187336085cfcedf97b0fb36a5ccf6f373db559edb1db0ec7a6449b55b1cf9d1339bb7d17c7185cff2631a25578fde64d866cd1a230da2ced02ed136f198a81356290541a28cf76b9591106b620576dac5ef99914bb198d3c98c14c136f1bbe581d356f9f6ec376b03163b9da37ab3aafaccb01a6d139b76da62ca89b6dd05cd3209d76a74b522b2f876312fd6fdf3b499e5e29b543cce75d4ee7bd456f8e17fafd99968f0a26d58cb3b54f5c551e133a3ce5e0335abc2879ede2b42f43cc72b2a35c0db1f0d86d4e0b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b108 : Impossible (0x20008400180020000000000000000000000, 0x2faa62a00000000000000000000000) :=
  k 6 9 14 0x5cdab7732fd9ed5c4dfa32fd559e014b7c99e5c3da65b42e95e6813b3df73ef40ea5f4d723cd3200de78932f952899710b8acf681d88953355b536bf138932665f39b17e254ed4ca9a16230c83229f7e7c24fa88c3344cf2d4c99d2d9ec405ce9be72bc2d5b2d1389706fd5c65a88599708318a1c167b56b9c38adc38d6b9c3c7301b25f789c49f57d9138d52d9ee4e488e2bc7efda6a685fac714bd18970fb0c69f7c1b5376ae7ab852e61ccf40f350bea604c1417470a356352e669500b1bd801beb35eadabdf6e37ea576461d08e4b32f6b86bb783bece6b5474d4d86fcc320c12fa1f265bcdc4d1043b7c4b10892fd988db3d2e8c6f01a8cd33897e6d4d46f94cd5621db97276d924b32dabb529b8b579a4d5055f12c6fa27a729a37d8fd74efbb52f76bf27267a668ba4df1ce4468ce2b15b0b45d3345fc7835e0d6bb5d25411a6532fbbc7d9f5fcdd6fb5e8da9a166358f81aa3cda5c926245cd8876b25a2f0b5301ece4b418564b899e667e24cfdaf154f4a142732ec6b992b2e23d9eed464ed92e742385acfb37b2d0b6309a8ca37399a5569df8292ef39d399f25e0c19d580d0272e2b70bd2927e7215e8c462b70b99e2b599a8d73875caf3f1a170906f394aee78a94f932e4b14c9248b9a0c8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b109 : Impossible (0x88400180020000000000000000000000, 0x200002faa62a00000000000000000000000) :=
  k 6 8 11 0xc6f2deca1c99b5761b289cb38743a9cb9996592ef87cce6ddae06b0c47634cb1e133b54659bffdab5e097a29d0bd678cccb12d72636c7d953ae6bb6e341446e5946c1406972c7d5964b259539969b7b988d720cc8fadb6c30cb9a0cc6b6d61be546512c93b18aa33c36d43c384d32ccd4665a1645b6d1bde6ed65c15b8c959a62346f64ed6833ce17348dfb4836a6c32c8b73492c931ad93a7266d763c48df497ca8c09dae249989e5c6ac94193b54ed4c0b9a0e9215d522499c1a8d0b32c2b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b110 : Impossible (0x8400180020000000000000000000000, 0x200802faa62a00000000000000000000000) :=
  k 6 9 15 0x18c97df5cf51678e3bcebbf8d1314f55cddac477354f6a72e09bef7124cc970f1ccb9a65ab9a44310937dfbcd51fa9d3619271819fac15122e05f5f570fdef9f3e2447f7c0d51c568b6e6f851b5342d33835693345a8cc92230ed4dab32e1547835cbcd7062462f19272606a749a11781da8ecfd44b31addda8d7c29710615dcd1be0b97319ef5de66b94976b58860eb79ae785e244504df762370e8a2e5dcbf65ac175a60dabdda49c1e57d50a8332cf6c9f196a3b3dda2358b1bc2b3da8722ec6acd2bedb45e39ebea6ced689b0cf28b529596b351992566e852f1835a656685ea58937dd8662beff4996c3e576b87470e23ebeae1258ad168d685d2bf046d9717a67ce35b5665b299f62e6b2996cb63a8dc2b5e09766cafcd899a72f8e64934e5685735f7e536c6a59e41214a5e336a3c99ff58d69b44f0bf911bf3842b4180f76e5e6b8762ed4dbe65f7b62871581dd9897a8de6ac7f13248de6a24c4b64a5db0ad2b7499e42c7b314a6b3711fb0a6b932ae85390460d66d283732d862d9ec47e58fd804e1b3c0685ee4ca36d5d282bef580b311c2bf3c4eb72ce88c2b41d28876117443f3dda274443930ad0b6a705c2d401b5de151860599270fc911c1312de6bb37c856bb6e6c571c25b877ee14832e74b4136a1c470a1da9c2c4a7a1231f681df6a17159e5a9bb325be00b8ac97167852e105172c1c3379a69a8da30a9ed6fcfb36d9ab82bcd73f6b46615d8d76a4d0ae383b51bb6d11b6dabc2b41aed5da17a1681a9b0f0b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b111 : Impossible (0x8100180020000400000000000000000, 0x6faa62a00000000000000000000000) :=
  k 6 8 14 0xcd13c23358725b576cc9ed902ecb79a24e1460b76af99cc8b77ddf10cd3bf0e5dbccbee14f162342f0b864ff52ccd685bb587ae0e4b1a60a27059270893a5161d0a58725f160b6716f59dfbd09c22c9bd40901325b0eeb7c89c6927f6426a9795d9c669d7d94279b46bc2f1741f307a825b27b344725958cd3ad8785bf305722909c56cdf75c285751b85f59c2334cfd6659bdbfd2591e5df04a3f66a963ed097ec816e4da9e0010bc4a97ddad525f712ed684c9406a89afb39493c79d25f9b484e2e48f3b344eab01a0319bb4e46a784d8653d2db15c909789cb19b259d7858576913997857dc8df0625c102c8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b112 : Impossible (0x8100180020000020000000000000000, 0x6faa62a00000400000000000000000) :=
  k 6 8 11 0x3658ecdcc6a58b0b7ee5dd23e012f52347ae0a84f5315ea58a4f8e6bb47bd2b1624c46534a6f826fcf6db285c4ff396d3a124dbc9426fcf0bb26e35c6d9d08dcc12232aee364cb6e5e237e60580e971bad69f225dd9eed61a026a2dbad09d87e7e9d3d111f509be3ead1dae951b81781ad09be4008ecad239fa6182cf1d8e9496f2509f8c48fbb12ecbf51a6a458492a5d3426137ce4be026f9ceb62d69837de830b6e8d92fbd4278cb698ca9daa170c8df635a625a4d639b2d3a9c2f6ff495713c6b427a9c5a54dc8fbbaad66e1fe10b84db39b053e00909e5789d78c639beec46f9cb68163580c2b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b113 : Impossible (0x8100180020000000000000000000000, 0x6faa62a00000420000000000000000) :=
  k 6 9 14 0x3d6ef55a8deefa546e25e2ab15696d0ac29e178ccb6d5600be5710aeebc52485e43c025f737cc14299e5209168ceebfaf176b1536833b2f1227648374cc82b2196d005b519ae42fc23af07c5b242f63d93f4250af768160351a272389ec963fb254c43f36485735b26d22364bf79bd1c23bc2b2a789b389e20298bddacdfb383d994c96ce4a05b5e1309aa70bc08860302795a661310b831af4932f8013208f8b25bb7d9f369cdf51185361d296596c9623e2f0b7e789c4957f2bb255046890a9da70f1cec8525d808e69b3cf64d19efe0c06b96e00d9bd198cd8e497b364b0b0466b372a597e3b4fd3ee45a35f6865ae568588b509f1624c4625f572946325fbad2a9913249bf27b16bb4170b64f5ea92aec16b6b126c7e24588e26e16d327af066c9aaea34464313c1387f644f2add9c2ca9f678f2dbb7dd6237e735e24c9192196da279d8b13ed2bb7ab34e57e3d696998daf1bbfef2c98e2df7765b2592c5ca7cf846364da44fb4b2509d57358cda52a71356b5a65b70f31ed6c964b179585679bb4edee93adbf8b844f95d3caa13327f5a2d1af74f979a45c97e6c3a55a70a27e03af8bf1b65b264e6b25f18f9dc9f244b456be0c2b048644607b8d42e334998b3c62780c7214ab4568573db7dfd246885de685ec3c662993c4f4b8b930af8b2c8572da15ebb5939213cd0ad6ae3442056a3c2d0b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b114 : Impossible (0xc001180020000000000000000000000, 0x7faa62a00000000000000000000000) :=
  k 6 8 13 0x1d93cfa90cdcca1363bf30bd669d0b6e509d4687c34026d9cabbf381f0c950bd245bd2546df0a97c2e56a5a1304e04db979b361b132eed9d4e2c09aa109d0c8fa4b4099a50ba966942e5b5a99592d9dc90bb502b61bf301bef6ce7962fb5aed9203af0470fb30a9ec62ce92fdf173224c46c31e65b432a551f13b96668e5b447159a44e34ce9865e6a9d8f63727e60a159f042bdd0f28eb921786c60352d899d74962e24e4e509cfb9b18bfadc2e697dfed334befcd8158936a30e92c5da875e66158e092e29763850243dcb59a17ed684d8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b115 : Impossible (0x20008001180020000000000000000000000, 0x47faa62a00000000000000000000000) :=
  k 6 9 18 0xb6be715699d197895a037dda15d6d63c46a56234111b14338cca746158cee89c0d5da65e2ac2ed6a7ecdd265fd6f95ae69a4a8cebdac56e175dad5d8979925fb8515324e17660332da2361d28806ec449abf4629f6f0b1345136a77351be1c415742659538255fd9d8e946f46f4a0dc2f5a78ab43accb23dd2c5ebb7ef3274b0993b2cb367ed528deb4f667cd7688d5a7b3b1ca42fa2feac7ed7a37c891689906eb43accb32daa56b8adc3a3374c5e24ba7ae8e72c77e6e5c66e94ba3858efcd474a8ddf23475997c91bc2fe4e9d1b84dca12519ad3c1ee5e6e1763c4988e2bd9813c4e046e5912ee5991249374c9367e8c4b99196df768b46f026511eed1e52956c511ad3c5f77b4c76ed702d399cc873bb42bdac46c674ee5da9f4db3c4bfb0c9ae56bba789ae469d560dab46679ba512e65f724e446c7b5e0a0dfd70ec5d966915a37fb315a8cc57b88c49f640ba4d2a138ced7a93035a8c2b2da8dcea29edcb6bf7b21bd460352e26ae5cba33ba39b8053758a6efc572e2302d3b2d470be5c98512b11de69fa5a76581685e29cd7e737eed3203a334c96d53dd60475be533734c9a8d69a65f7264cbd00dcb6993f38cfb7b20acc703 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b116 : Impossible (0x8000008001180020000000000000000000000, 0x200047faa62a00000000000000000000000) :=
  k 6 9 14 0xd5bcde0833eb65831ad8fb931190383c30635aaaac96198201f8674c1249c39539520959f33db8c0cc9e74e06824e99f361d13b5e81765653cda12edc5dfd6098afeabb701e642e18d6c36a6f956feb55b15a0c5fecfeb45a42ab090571fbe07259d3ccd57dc80b84aaf3755aedb3706bbf15fd73b7ef23c0bf30f8452daf0542f11cc9703aadb928d098aa1f002be3c356e1ec13010944e87ab6efb44d813305caeaa0df299b46f51ecf568de47bb9d825415c1b5054198de5b4f2d5d69a8fa9ba54e3544d598a82a742c4689e020674c3285cb3dcc55548f64258ae0d699e5a8b3ecb55a33faccbb585c22d35da2780538b35cced519d3865b54e07838254e07e191ec945bced427295a7337990a07a1a9ce9c304ba61407033da2dcf6a136ae52bb5abd49f286a1301f0f5f6a5be62bdd36569ae412249983c53518b379a0c202342bab3d99d04699ec4c940ba9e078143e1d136ca4d027cdd6b4df2340c9305a8ab431cced01bf3518274edfa89ccd91ad7665f0c57e96ba4faee815af64b3a6e5196bc1b281a128d09fd763 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b117 : Impossible (0x8001180020000000000000000000000, 0x80200047faa62a00000000000000000000000) :=
  k 6 9 16 0x6305df7ee58891f7e4bea670adc909a962987878345b45f8e241be57bbd762e0de5b54bcac48f59a6435a1206a3f664a07cbde6aae654743b9becd89c344b100bb1e3c2926551a2ba4f1c0ec4f18391d55aa8f993245eca6cd8980e56b90cf47f605635c3c7026bcf335315cc8f31278933d77f51677345bdcd7231c134cbefda9958fc6cba264900d7b9665a2de48052dfbb2b518bb53ab2ec62a61f2d4fdec86b7cbefda847abdc849b0c4bda72b66fa5b2cf6b5e031c997d966f7265b5af01a2dc5b2826fbf45a84de6891b1e6856c3d4a640763e275dba5a1678e56874d5e20ddb8abb5db8c42a6943900042542efba2b8cc0e86caf340b9650833b518563db39a74dc4a15b2972edccb689e4ad4f4615f13a268b51b99f32a74cbf132a5a9feb426a3588cb99aedbf35da65f0596c3aad16dcd45b8cf6b538ed6a6df5deaba51f050a029566feb53a137cc1e12c5d16a1751b5709a0c5e0ba252947c3b18a516cde8dc48637ddd278e796a547f36d8426a349bb5d4093a4a2d51a336188df7ac459a59b1a1325fa0d65ceebecfb7ecb1314a30cb5c9dec58ad46fb7b575a7434b3639da5cf6a86ed1183cfb28ddc98d62982f7598d5a0285eeb14a17bbf150b99f6f52df2b5c142e75dde85d96a304cf9533c96b94c99d09a8e07a915ad5d8b24925c98ad13a57758b976a615a2d46ea0f6a32eb253ccd4ecbc60605be583974a1ee3b57204dcb89316fba11ef55f2cb5e8ccf364a350a50f761a9624e0b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b118 : Impossible (0x8000180020200000000000000000000, 0x7fba62a00000000000000000000000) :=
  k 6 9 16 0xf903c6966ede75f02e52d2f5fa3620065bcd63fcfc0480d97f08406b61c28250ba9e4a47f01a619732ca3c10bc592befd912124e80ba4ad3e1ecf92038eb4b2d163e860c46d4ee7ab376bb38a4cb7c897a4f0d8625c162a5b799f404458765a28c97499dac311c535505426560b2596d53d817301a36b24e3acdf1cd6b9cce3e42623450b6db601284e36f5181965cf074ac400cf79bb963ccb6189634e56a3e77d6401dee59a7c1ed11914132e0a54f59250189d094b064fee22a26b42fad09929707235acdacf082c72358e5478cc728736e3942427f5c4df0398501b978b293af87266b51d8d8775c2e7815d12f8d1c7ff5774ae4ebdac06fb714b9665f592a176a55ec39adf2e799282579b65b3ade6b0c4bb5fbce6e57208cf3384c94429f5942ba1afad099a776b5381a84f8699675eade1a85ec09eee3f3b629758cdb3b4d872592f572e7c584d12f0450a7c2be64f127047c85ea3dac96ef9270c7693753f33c596db9d633ac327b729ccc9717199cd267c484f52c425d88fb5066cc123d85314f92c5836a6b3606a3369be54656f953be5cb0ae26a9dc8ebb1b0f0b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b119 : Impossible (0x8000180020040000000000000000000, 0x7fba62a00200000000000000000000) :=
  k 6 8 13 0x3a5e6896b51e6c30ca1304eb92e45a76904bbb96e5f050ccb85c8a3e425221c983256e1e3ccb347c3d720cc420c7688dc2ba6dc1054c49da9d15714f9c69ab8f311af9b3993935cb92df75558ed72ed972e0c2a08da9e05a76583078a56b74e6559bcd82c0f5cad7495be26d9c0b351bd69c5d96c198cd5ae3357b81685c255dabd6da03780e4b11ab5e36e175a20d2f35c19a40f8da81083580cb9fb3f5424f2d7d60b4469b0ed4480cfd41b98d5e7c5ae50827ec99e0cf5f023ee63b54fe0b9ad6a3546b9490d61364b2bf5d6f54dc4065b31ab4123932da47f6e08d467e3c192acd6e2100b2da5dc183580fd40bae759d5764cf12fd35c8dcf4625ced2db05b9097548cd4228e0883c2d8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b120 : Impossible (0x8000180028000000000000000000000, 0x7fba62a00240000000000000000000) :=
  k 6 8 15 0xe96aeccc38aedeb7e8cf22ab4c1b93acad3124ce2f74e1da991033956da49bcaaa01a3f447abd8e8e5342d61344e8c5a68d9312b4119d6234e6fdf7facffceaf0a6e697391a77ad58f46a31490a2e596a71359b8deb78a8d783aec62a75a32665906cf0cc17dc75c13b4c5fac01695afa3c3e246f5a06665d965923a658e0cd6688d18932f064b6d7a4c8230e941b997c3a5d388d32d6989359b625683732e06f9c56e8e2b59dbe361a8c144fe209ee44f0ad7c1d289f2ba5c2f04f1996d4f72e972c972b15a05ccb61c8bba026c13b26b34f37e36e62972f392d3a03d2e5e8cdf387f199688d209f64680bc2a4eb51916b36d3a7e2fb33b459be5cbad332c56c506876bee36653216b57f6da4cf09dac13dce1732d8624d8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b121 : Impossible (0x8000180020000000000000000000000, 0x7fba62a08240000000000000000000) :=
  k 6 9 15 0x6b430e2368ee911b93048264b04d0cd3b9262105681757b348cd3ae4b15ae474a3349779232c4603477be50cdf392dd764c54f36cb4cbc6d8ad49d2d5d15af88cb11a168b4172cb6a8d0f064bb54217339a858256a1ee911c935385bbc0705ae57383dcb1dd383b988dd3872e669ba2dbe342d6b14f9c969732da07a546689d725f1765d24c85b8a6cba6d26c23b5162d307b4cb227450b85cf1216df1f732db8753f82e6b5fada96d6a78f0679b32c5da8094189172b4d412033f57262382de6837352e73b44b8b0e91b3ec21392f8b62c26fb7e489f8f45b9485c69fb72dbc4b5c4990ed70f49a4dd7c465c46b30a9835a6136ef85699973aecb2dbb9a399709049d6db6849172d25dfa00cc6bf660381aa7d4b3edccb86b9f1ae7abed36d04f0c66c351ad699baf76a1c5207f882cb289eac05d6b9dbcd4db929f361ad699d0c4d5e0fac8d3dca6debfc6b9122e6a37e386b5a375f7311d2e278f62db38422fb6509b660980f7681e0fbad496dd029f6664c5f17ace97ce3c25e3d8b14b13734314c518b79bc434f660366725eed43d2776f73e1a3ddf8fbb40fe0034cb5382c182e818f7596556b1fb9d9cb3ddccb5acf6c648b785f76a8666ab6c3ee41f4dd182b932cc5c97c583387ced941b657234c94c96be1a17b943ecd8a057dceb301d299f43b4da787658a825801e0b23eb05acb234fd9ecd33c6f020382378128fc3165cc8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b122 : Impossible (0x2000008010108020000000000000000000000, 0x2aaae2a00000000000000000000000) :=
  k 6 9 14 0x8dac4d5c96b13d2a726197d660cfcb3392ce6c1c8baafb33a173959551cafb32232b9e2a45ae75bf12267f33abd833e5bca6a24f0365b7b8e59ed22f958ff1a17bb67bee437fe7aff639417bb5c8893df01bf5dcaaf417cccf6d8cb9ad7f9f67e59bd9f8a4b55d392a0cb6997faf76a1f8b319edd499342ff20ceee5b4d3ddec685ad7894212b135725ee60cc94986acdec725dae9d0907e553a0cc743a6789302a5ddb28a9e4b421e4d99e7ce6dc99eb315a8567e57e17109fd664e57d315c99259835b3973dcfdf6389b53955cfb32622859716b8260852d742037321cdc50678a24c541b9d36e7934db9977e6b36d7c60749a235cbd8e8b3cdca85a2e5cdbade4a79f2512393066646ad8be515b24f69201f5fe90a52e942ab267bf006236cb852360cb7ebe1c9b16d5a25b7c6f3ac996242525267f4631fe8373a703d1896334481baac57f5eadc8132f75e2b13d5439316b5ecdcff98d722a6d9c0c5c3511a0322f8763b2583c549769f2c1625aa45448496ad450d960baaa8c4bb1dd13948af83551b178bb947ab62c49b1319e8cf6f2e0625a3f03f8ceab39a279ede2e89e315e0e847b4c757e319a6a54c66c16494403568f5685738d4a9daee06c126bfa4c9e863d898cdcb367eb07f542c568fc0836a62be0f2452a0c42b26b344bdccac16c589394830e99e492e5c18d5b13b1a93 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b123 : Impossible (0x8010108020000020000000000000000, 0x20000002aaae2a00000000000000000000000) :=
  k 6 8 12 0x96e9e330425ba3f67bb5886ce2f1bca7ce2ac431c17d3e2b346b4551422859fb33da2cf5f6f15f1744c9395c66c9ebb5b887621afd9acd24ab70ae242cc92b5bd33cf2af77221f158ad6bd1a2d0f0a74189eeda015eb6e1c2a56d4b99862d6b12d1cab3715feede2d36e2ab71bdd0c92d7a3006b2556fc35ac96cf04b0666598dc48b3e543d899e58bc567b446cf3c4fa599e11cd15bfd8a8ad135660cc59d0ce6e9c5b8967b4c6df331bc4327f34cb89704c946f31becc541bb73956be890f6262a5dd8bb2e8ae162a2a658d17312d1ad763 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b124 : Impossible (0x800000008010108020000000000000000000000, 0x20000002aaae2a00000020000000000000000) :=
  k 6 7 11 0x12933c56b3e33145c56f5e279ab5332ea6b501dcd47d06b93eac4bb1daf0d3aab2c932e6856732704e53299e74ad5e098eda4c176a7c3693519c904faf12f47eb17f12a8960cd541b9aa129d8b35427e71906e2567127ca6332684e6697730a3868575125e29578d172ab943d10cf4588d127d598d8ac55be8e320ce54c9c0fd6ebc5e85fb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b125 : Impossible (0x8010108020000000000000000000000, 0x8020000002aaae2a00000020000000000000000) :=
  k 6 9 16 0x16926ef349bc1342f1916f19f66adc4ab25cf037ad7297aec48266592df6310f6c1311bbb62b3db55ad763b5b04f65aff76d372563d6f248304b26674426db5b6d1392132556fece6bb6d62669a5c3cb8aced4c6b13ab26704c40e23f6a457bb4b8adc29e8f72d7f0470e35a8dd0add6f6a456240cccb652efbb776cf3b4890ded44cce884f2688d72e8fe5e1a1f97bbcaa1d4685eeddce9c880ce55070359b15f72c5dcb6accb19df5325b0425bc5927af8a626b2acf28e5d67cecae5e5756ec4c5989ebf12a4e099976bd24ab7ca03732d954f63fca0375e68cc6dbe65f3933655e7a7826aa0724b93d3b2a873fc033166496bc46a16c4ec6b36c72c0c26b3566f13b7cdb5421d09cb2e0d66355bf1497ecf95a846f8d66b1765166e5972b2496ad098ba2449cff02dd6819d8e9304b7c37bed07ab7da85b96aa5cfd9dcefd6acdebcd6e336a17381ab37afde7b993cb99274e0cebfc7ca3487a2b1efb68f41f56e5997d4c09a2657afe542cd699e6b78b6ad898ab1f59f18a98c92d4c632c909fd7ab332c92636862395b9ab5365650a02625d8cf2d5d89aaa17aa9335a8ab30fde25ccc9c13fcd4d31d6589c0d2511bd5b92b332c92c452e7b62be2c46a20dc098958f44ba93fda25d882a252902f1583325e3e8d598ae1e24c4fda7919d993827631675926eb344fd39d359a24ce6c1759a75c4b62f9507291e81b54a7aba1a1344c9e55450a8733d1e3341b98127d5a6d56e8923e9999dd2ade4f2e63364f506743feda3c503323de233419e2a701813819cda60578a42fd9d13 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b126 : Impossible (0x88400108020000000000000000000000, 0x2baae2a00000000000000000000000) :=
  k 6 9 15 0x11a67b5e5b5326b7863465a0eb25c33d5b928d217649a443160ec9af6dbd59964cde6832cf94b9b035a1d7363abb9d91eeb25c6da002819ecef39b6498d7562b57a35a8cb940cee77630266ba7362cd24a1eb328d0992493c4f49a779ac4c9264ec6db7dbeb3956a317b3ecd13c9732f0b5c897b5e27d8db743160c074ea7f631e04ce6d9fcf06f892619679ae4dcf9535ae5b902acbda81a6b609d8d8b6aff387adadb609daaa799d847bb933f5527a342317d596d1a26e45bb6ce2dd369163b4c84cc96eb14ef9720ae69366b31ac996ba7e6757b119a58fe5bacf48a779aa9abda3e6669e6fa78258cb9f2d322da644cfe6e92c60cc52e42b6b04e4c5e33367adbe69da9dab9f635268361b6d1263aa496d7361a72e62a7b52b53c0d06e259edecf011e1665e25887b70b6595e1e52cd61973a59ae64f5c4917c4e2819d8d4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b127 : Impossible (0xc400108020000000000000000000000, 0x802baae2a00000000000000000000000) :=
  k 6 8 13 0xbb5cf42e074db87a501b13ec990594953a13ec9b7b39a7a8a99239106c4607226274a5b62ff3d8963066d5c215e734722df7b27f013850b7320f395c0678ad23ec7c7066a5c34901a233045f1c5215fa867d2a939513910c0b334a137ddca857aa16fa73212dd3a24419301c270e4ae4fb9097df1b0843275445b13dad0789d245e818869427872dafb5f6c97818b92d419a509bf30608ec3bb7c9f49f19ad24ca099d6b99ef293241315a84dcb22fab (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b128 : Impossible (0x8400108020000000000000000000000, 0x842baae2a00000000000000000000000) :=
  k 6 9 15 0x152ef67b5a29b5b15d4f28a4d131b68ea414da865a394822971592ec6c4d13bfd4cbb124b7de97394c2b1332d36a6d76313b18b3e9be3809f05c945999f9932f05c5963066237b28753c10f9d177da6588d252e763f666afbf14a979234befcceb364b59b9452665acd52fd9a2497638cd0522e6c4d36972cf8a90d459beee950ee358f126d46199339a4b618989314bbe298d07ecfd54b99735b3b51e6a93e2741e6c560cde689007503d504eb2a0cf7ae2cfd5f7feac3327591619fead46183312f6992d8509d968d1bc49ea64e082c4ce5f092df3b93ead09b1659a2f0b175e65a101996d63cb6cd732fb1f4564f323c7ee0cf5e388db3997c46a97e362d7988dd20ad67c685d8b7265b478896d6ac198578b476db546b45860cb6fbd727659728451c2e1f86c5a0d2b4c99d0bd2b137de92d3231213b04afbd627833da14fa516596da3d242b9922bf669916ec445aadd9be8f6604f2b25b5197235ccdb089d3990b965a137ded248f74902627626d5c2fb785f6f4762036d66e1cb22c527659ed14a92cb2c8324bd9a8d734798f9649697b6f6ab344b2db2713be64b5e8c4b5f6614cb687fe8b9f732659b4cfd69376853666234180e922dc9696d72ec5d2925c983315ac4d66c2e59ed7267b58acb28dba45bd26098136ac56befc5bbef456dbed0bc2e5c59d0e46b1fa74483363d2459a932ca66c50c922378787e2704d06d4e0b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b129 : Impossible (0xa000108020000000000000000000000, 0x6baae2a00000000000000000000000) :=
  k 6 7 10 0x1a953c4b9e6cf1e5d649528c99742c4e4932e49c0a3b2e39c58a92c1fc404d969978ae08580c156f63f0edb78f24c738064c89f671bd26086bb5e933cc171be8b997d7a9762e68e0ce92a09202934706635ab3044808d705a56737ea899932533856da07666737af008339a3cf6b062be2c1d033466b0cb36bb3662349446e465ae78e2a2bdcc19c6d04f052d8217635ae8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b130 : Impossible (0x8000108030000000000000000000000, 0x26baae2a00000000000000000000000) :=
  k 6 7 11 0x9964ed679f6cf670b42d0bb64002ed6b4e66c973acc89d79e1e038633593c46386484897f0c52fbb151b592f773a0a64b8baab3ce6d508332719e2d099cd10879cd256489ccbb1a3dac4689711a65f0c66b1f8b578466aa4cf6b6d12e64d0b35066c35ae8bc6c164d988d1398c2cd4cbbefeebf5d21e6cf2acc32f6b5c98db18d67932e25e8986b5913 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b131 : Impossible (0x80001080a0000000000000000000000, 0x26baae2a10000000000000000000000) :=
  k 6 9 16 0x1e405d1ad600a24daf8b649e659ac9326d685a13cc98cf34952f0f06ebe1cedf39ad9cc88bc3cd6eb35bc5a67cee4bbcd6f16c39da67acd52e0cb188d439adb3c13da6f3558a482f6701a0c61c172aa779a87f82282767bac1a21e7cb36db69262311a6422e0bd9e550410cbc2f86f360f35b75a644e94996a7079964965a85ede0d9e4b5cbda60a4f8b5a69929b07d9f6fba3aa466b0e99a26099cd43ce6b52ffe53687058ed156a664049bd0f0bdad09bcd8daa47ce281ccb16e4c562936d9fbc72353477214daba9317dcd72a7ed35172e780f0b6da077231d49a6619a1a429b9315a64e36c562a24105d80bd9e57c2f766196a5a17995cb1e4514c961b9d9ad8a0ff788e4d86736294bb18335adaba4e17822cde3ed35ca8439a9d6630b35b60f20c61f1cd6806398e0b25dbf33b9066c7f0d523ac93d5f0d52fc3a9b536bb7b59962a236a893d5c2bb647ae762aa59270b3285ed763356aec44953d5ece68ad9d439342c958fe6e0cc469b73ca06a6a4d86b5d16bb4b3c58cdc231ad1e6f108d12f6544d5cd8c311ad9c2a2b242ec6b5913 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b132 : Impossible (0x8000108020000000000000000000000, 0x26baae2a90000000000000000000000) :=
  k 6 9 14 0x42dde735b215bf772c52c4f952624c74228de6b674ed96a6c34cdde84e0992dc389fb5e174f64491660c96b9705f1196a9e26a12d33e2becf648f707f1213349d132a3cafb220b696d51997b2d0b7675dd15c391751f2cedae0f699ad5ae6b629d0d1adcba4ad109a2d5cf0bc8ba6e0ccbc485ef374010478209b176b6a2373cb237fd781ba0ebcacb375d962942408a1e5b50a09b1629b2fb263a2d6b45088adfa3a4adec0c98377a05a1add25dfa3748b744696bb2dcb3532e73419c5d881ba2ceb588d11a258ad32e0ce2c46b92ebd1a6dce6933458d6b61c2c2dd7c4b484c49ba7468304f8261ca44f17c0d13e86e913c198b34236db3d88d44ec4a7bd39543b15af0f0c583d1ad665c294c7df7068e3bd3e08d88cf12c1b98da5baf0afbb24b96168bb6ef8261897a32c926f7683e58cc98ae1c494932e87b2f1399726c5ad704e26c11941711b888d12625ae4d7e9b91882f135a0cf8b61ae614a37d5d739b4c6e4ce8925963e6983299c5a13c4e246698c0f9933e9225cc9a1623c4e24b355af29351b12f88120c1509b93c4897400a84ea9b16b5d164b60f5513c5bf17ea278cd032031062df0bc50fa350f85d240b15af4a499343e162c49ad644fab (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b133 : Impossible (0x8000100020008000000000000000000, 0x2aaaeaa00000000000000000000000) :=
  k 6 9 14 0x113778282b4de8a8e34fb21419a64202a649a0a6a4d2f7da0351bb29539763f350af1404d49ad60a3348fb495d133e6d93225e15c54894574954339a345266b456f762a345cd6b35b054b5490414ee854568b2a61d94568b4ac69daa91af35abde7355b35ad581e2b456e134187e1d16b581309bc4fb69984d52697ce6c3e2b45ad67cec6a965b8ba47eb47e09da452352e34d1239caf634daf5c29a9850147f66d1ebced7604e1395856d7f61b7da43b3e6a4d6becbe7472937cf8d1a68ed4b9f3e2ccbeca93b22b6752705dd433497d1d36d1f23966ba5f4352634db3b7f28fe90a4cc9f667335df395ed76643f949f17aa6489b8deeec50e1365e8f26ee372fca7cb35f2943526b59b325a040a04cb809153bf2a69f138da6361e201326e47b8da5c0a6b5dad9d95c6f0c69ce50fbdc78e4a2f26d532ba1c6d83e8e89c6e05c99f16d61378a6f916bf5fb907a3352e5aed44a5596e160bc2709e641f632ad1209a105a26470356b852ba2d49b53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b134 : Impossible (0x8000100021000000000000000000000, 0x2aaaeaa00008000000000000000000) :=
  k 6 8 12 0x5a54f19b09b1dbf36b6009a81f2b19a05c5f44f33735f87cec75342697087f4309b97ab78bce6fcd8a5664a741a743a26a954e6d7e28d2f567b5a1365916aadd4f11bc4c960f56ef9abd6292a159a964aadf6b8ad6b35a202a5d0520efe327cc69d4da2e0ab752e2f9da74a7d5a8cf6be2ccb049926d8a56f4319b97c5e136874cc66c5e6356bea6893533d6b23dea9d7b09b469a6d03f169b536d856f7cd368d3a18a977c4cb5ad4b4db4715a3f0f2435a24d6b61a6d40a7353af1a2f42f8640566e812b82ee96a16140f57b52717b59b3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b135 : Impossible (0x8000100020200000000000000000000, 0x2aaaeaa01008000000000000000000) :=
  k 6 8 13 0x9a6b0af1001332cd695ab8cee72800999fd4f5fa85e13afac7099009018267245f00cc13d81332d4b65a4f0d8164eb451ecca232e0174cd3689d035754b6d4bd598fee568576aef34d2acd73058d009f5365654bcfbe3779b6382db6b5fc5b0d4984d02eb961c3c7b2f0b38d352c87aa6c85afba3c99f23a4927c4e5c03ccb42b3756f9580d4b8ade69ad1fcacd72946b43f35382ee816a6379db97c64d70b78c118e452236accbe2f6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b136 : Impossible (0x8000100020000000000000000000000, 0x2aaaeaa01208000000000000000000) :=
  k 6 9 16 0x2da046bd094812a112d5c165b4cbf17759965ba4c18958e58ea9daf2fecb3774ef728d99e9b588f37c4d73b4b94a3cda10a8d782cac09b534499266fbb50f36f36eba176b47da32ba29623536b53138e4a9f64b899cacf36f350b15da4da14d4b027836cb2d327990dc85cf235c09e0c7fa67b2d2514f1657f042c66b56fb4c83f744cb6ae78f3e7b584dcbe8217049f304ab71a54da2fc5996a5d24537414d9496e5760c86981301c56892ca9335bb5c6b8f6a24d599cdcbd723594846af46804af96eded7b5382d1309dad4aebd1b80f3517e1ad58254b8bcb2a4c1395f170297e5513c5ebe689c2a3329997b5f166cf46d0039e4cf6af058a60fdbc536a79f521a7c34ae2b26d1ec7eacb5e034d1215d582a5dd6b151a1a605ec76954f73286aa3025669b50f4117ed29335b47062a6c72970a609566234972b252e6b5d24468a90faba931a604ccb8ca9e35d09a6d13824f37abaa04d0b15a3bf0ae05d06d4f06f354bda89cefdbfb2a4d59a6d35b7ccc80735a6bbde12cdc4795b5b5382e41266b8f0111b2b500333a38205d3681d4b8ac6988db3cedb5f8adafc098d3529405e094197d4e92a5ed12d5e26585230d6b3674586594cf067d98ae36b5e2706ea4c79a9e7c8695da78ba904d5be2f42d79e2d3eec7b6568fba1664f32191af690b8a89e2f43d4877e658a990378a5bc09e0d3691fc4e237032d11a0c12b9ea647f71b97b0e1dacf366b58e09daee9e4d46e2df824a439e7d96e99668b5af3652a62aadcd6e4dc664940540fda2b519705dd02824ab5c9f378d5ad623026d4fcb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b137 : Impossible (0x80000a000100080028000000000000000000, 0x22a262220000000000000000000000) :=
  k 6 9 16 0x1d68cfca7a15eef76f81629438487fe848b5dce68f0215ca90fb439cd7eb15c08d787837ae3689ec57970136e7be2b258205ba70e24d1295237c9d961e1568348b58fe76e379273590dfe42d73a5aef65b54e370e60a3cf1f60b0769a5582913c5b83d515027ac5469bad28dc5cd7ccde9f290d01b6b9a6ff1eb9a66584c1254022270976f95358e59bba45f4334d2b6e26d9bc994c8a743e554f0caa13e5f098cdf211321bf40769e4a6f24e6b4e66ce268d2b9aa2ab5933dce5e94b585ec70d7d5d59a60aa16b05c2fcceb98a9d02adf2309933bddced2502aefa972f528be4f09ad68bc05709c17231999173852faaa0d348bc3359f369b47b9304b05be13dcc6e57c17c4835a0e6472b9354c854b97a2f19e139db25478f31668a2a2a2a14f19b7228ecc8682f0c6745adf6ab561b8f6ab465e4ed7b98ac9072298d315f52aaadd90a936fd4aaabf65ebc09b7dcfd4e8c8568f7a5afc9c173b66f00a35398107c776e537071c68ab45c2e1c60350cb1324cf8745a5763 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b138 : Impossible (0xa000100080028000000000000000000, 0x80000022a262220000000000000000000000) :=
  k 6 9 17 0x19b6c70b7d5c4085c83ef77a916f8bbae6a92e30d5265e25c5380d2bc52d7a32b999016f5f2e2f45bcf305b5fd33052ae6533b2f4debb9d92d3ef422bae67bc92e679ccef68b0b97b4585caadeaf33a1ae64e858270305bc89a8f522de4e35964137bfdadebd3312a6a1676bc0a8b9c178cc55873731bcdcc6d334e61378e2a4409b4598d29b64c302e0ed1672cff21b68f2a66bc2c9aa0fcaed6c6a8d2bdac96dad33d2dbac136f80b9b789b4cf6be5ca1664b6fff4c2e6a3ec9b71c8b325a5df1760916f8cc6b09a6dcb94c16453a1ded2e5ef4b86b84167f5db68b38804ed5af32647beca9deb97395aad6f531672cf954f88b22998d1ae86b5be69b90d367b7c2b5f5ce96973c4598164cdb2d93adb2959965f486f3302c36cd25ec38f093a225d61b5a93bf370daca01ebba01a1de15ab82c298174ccc6ea4efe54ac0f7aed4c9940b16417752cc26f1e7295c06d3392bae86897e08bc12b3a1aed6c3190d751b4dc6a488975c0dc692da612d965312b82ed44bc278634e8ba18a95f0b3740d592cde291a6ae070ced03f80ac9342c14b9d1639a6fc792e636df329331add9ad76325a4dec52699f8db0ca942b5af02f2a9987ffe69b2994b5fbd8e6982857a6f7bf5accae77637aba281fd5f89d8367aebfc1214c1403c03cd72b6ae453304c97c2e94ace81ed7e5533e66f58738b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b139 : Impossible (0xa000100080220000000000000000000, 0x22a262220008000000000000000000) :=
  k 6 9 18 0x18d2efd5e7c7a725eb8becc6df73ccbc4da23c9a54c8ba33f2af0917c38b47a7e9c388f4d5366645d19dbdd075592d4db57b2d1153b19f323dfe6433765351164e1aa68b754b60b2e755b289cd6af84d5152d588ec67cc92d7b2ef72a629021382917cb9c25c17dc259baa6f4e6996d84ef3bda39b1d57940b49a65d78fdabf8a40a99c165cee9def44ef5e13bdc7355aa6aff5477aa52b5c816bec15096fb11d8e1354e942397942ccd40ef7dd524af167e69255d5ee0b2e70dcf659ccdeba6d6ee3340be996d03deb0272bb0b3e848347805a97635ce1740a4b9038296d4195c1604e14cfcab9d8b35662ad4ca95b2dce2db73959b2f0b19d62b07b2d2270ed76ac0ba6614cb6dbff9337a1396035150f57be60ae4ec7d90db7dd56e92aef4cd77bf2d0aec1cbca167ca54f78b057791c2aabdc1e5ccb2636e764b71992d36717d4db6aa66b9916db7d96dc23963465c2e3922c0441a12abb184d2da030499f058b35661b77b9a808e5562b07ef76da7cd2b2daadd97858ceb02a669ce96c1f4b6f6d73153bcb6e5634d960f4ee6dccb566d96c9573acc952296be0fba1181763a5b0b5e54e186a8ab3ae9265e66ce276bc0be2d29d2d25b8cc86ddfd529df1b8b391a9ca66ace66bd02bdf4cc86cd270d9f17b5bad0ee0a44c56c68b2dd166b1be17cae968734596f3b72ba5a1cd59a2cb76dacccac540a9b8737ad2b354ef2c31b8bb2cd8cc6f0121534533890b865e235c0a8eb151215256e98efc0d78e55e5705f266b997a696d76eab0dae58e5eb9b036bb3ec956232c805a3d72ca70d99a95e2cf2be2c1255d40ae05f9294b92efd4d39d2d4ee1cc69a93 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b140 : Impossible (0xa000101080020000200000000000000, 0x22a262220208000000000000000000) :=
  k 6 8 12 0x14c6640e07913a481e605200d52b8252655fac121cc51f0903f8ace55e137cc7712211131a2d876946f1dc49e922629438d731aa440ab80cca0e0ba2c6b05548b7521d1574360f03e8bcaed24ddd6ab38a6674999bfdab0d582d7630c98d84a1c86c384b04e6a4c533b6c690d49c2452a4e492dc32a5d8cab75a5df0ea565e132dd0b925d8f36a4235cc10de49da191d58c9205a0e8be18e78f8da335d9a1d19957ed453e5d90f45aa41ba0d1dfa176409b35f0c92cc83ed4560b14dd8d84d700982d9392176ca6d0d5481626c06dd14b0990da7c588dab (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b141 : Impossible (0xa000101080020000000000000000000, 0x22a262220208000200000000000000) :=
  k 6 9 15 0xcd1a08dcae92f47346760cb2ed352f5a3cdb2a5e043356b92fb4232c85006a7319a0c17eb332c88cc9deec576ca2a276bd2b1c96419da9ad97da82c4795ce48f30e5e6131ef66663b255daf119d763b152ae8abcd96cb7c2e8411b5e236cb857b1b604e7cd0633db1b6081f374c2ccde99e6ca68294d82ec9e04e6659aadf6760e355287a3ca829965d3637a72ce96aa659a732e7c9dca932bb5a592670d8c1221498a45373b26451940f05a6fc3b1a28ad8f02937ae103cef5232f029a35d8d59a568abdcc6af755ca6a11aa89e4b9855056ac4e75dded99b4d452eebcc469f0c9b4d3cfe5351531481eec248ded59ad23c5588f09e28bbcc4e4325a358ed190d0b15992d81af573b15fae2461a93f4ef2d4465cb9f9cd61d8d06b5dafab0ece0a44eeb65456ade68a87423968a05c0b9e4d35a64c1662052d94a9e56d3613bcf172d140b8173f4f9046a0f2b3cd8295702ef83b533f281275c240b416b1c766092ae56a1e46b17d94265f24026662fd2054dab11c1604c66b5e334ab35bbd966b89cb905817b92cfaf0c6b2f1ca846cac7af3c2735c52c7daecb5596cf30cd32bcc613667d9ae1ad3004ea82a498f3643f4c57e38a78f4582913c9a0ddab15e812c69731dd98d9a6835ae92a4438921e3d166a1350fc3da2acd4d78e236ad2ba5b638b2a40266b6b9aa6b82ded6973bbca952f5c2ee83218bbb55bf8a123b30c6a910705e3309b5340bd736a0b42795dd3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b142 : Impossible (0xa0001000c0020000000000000000000, 0x22a263220208000000000000000000) :=
  k 6 9 15 0x18af78db39aedef3c4465cec9ab0d4f142e5d76a9dc28addb687752634c3237812bb1ad3608cb927e2040bba55ba73200a931a66b6e98b77b9811971d2a5c69cd332db22d9a84efb4935d17302cb22bf0ca30cb9cb5e9b50190075db29a4c6034d9432838ed4ecc467340e0ad5b2e3086d9f8986736a96ad5d27898793b15df65840d1a6534475cf96cbc72cec72e7c4c97812d81512293b5e5e1631552764cf365e1352e6a4c29b0ce6af07ba6d7267377980c14268288c6b6ac099ad1af6bc776f6a04d588d06d2d5230cb99b35ac94cecb14f53fcea6d8321ad468f6d33b5d7235ae6bb727655ef645ae56e05e2d7a4ad00da869ef374b8ddaee91ae46d963ee56987305c9a35b5623c9b346cd975230cd6c0d91dd2d371bbdc065cdc6ed7ecc8e569ad935aebbf495a006ab9fb01a76a05e46ab562306ce05d46d14b32591456761973e26a361689aa6aa68731a6837887c7aee4daeca3588e96f2b0c98595265ccd9d0cd6ad02dd769b55beeac98aa1d49b0da8d6dd2d34daa7991cb864f9b289cc8837980ca6b000094db269cd0e6b65db8e943b333264bc4cb59bb5623050553e260b3784864b55b930b2a4d065b4c93b86d0a6add4834e06877bacf2d7cedc6ea3b1f9971774c26964696b257bd6f0da34d59a6d28d545bc0293f48102a935a21a65f166cf2b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b143 : Impossible (0xa001100080020000000000000000000, 0x22a263260208000000000000000000) :=
  k 6 9 16 0x2cb0d8a1676806f5f650f75f6469a8976fcae0b15638d2d6b9dafd9defd9aad7395b3354cf10bd7153cdfb8658d6acc54c6f1d12adc6b609596d5cfaa5635c17ea34894ae0f13aa2e70eebcc91f78805cb8c35aec66b15dd6b8d3cd82834ac143b1d6bd1a94870e22e5705a9375b35d9402d769e27f34d6a1139d56e34021fb36ab5b56e58e5c89951a0d8e66b25cc88401e57c5f660f65b9e872865b52990da538ac97b4b0e2984d6be8fb413426b5f95b8e2d6359339dab5ccf8a36d65cae26db699b5a8cb6b5f696bcb6c166cc6b5673b5096961b4cbdcb474e1ec09ae415ad294be1b28a68e0170ca9635d2d5c90ea69b3d355d0c39b64ef61a959a69879c2125067991a8307de56e96ed10fc7bddc716b61d8df6d50f3f6945c2685aa55251b63a2c720fb26e378e03418aa5f4b469c10730dbeb05ad3527d905a8cf5aed38f9ebd8aac76af72db579911ed172f6566eb4dacf363b507c4d725943a9335dbf89e6595bb99106b59b3e2c46d9222159ec7bc58a8ce43917db86b57dd3f55bc09a936cd14ed126877ce5e2b440d655c17ebc16fda155bf89498e54fd91262950a4e1d33f543b1024ab82ec984d1bf859ea854f3e2b67878b41f13b52da4cec1b34a66b70bf1f68afaa6099a3c99e24cd6a1dd6cd775c35a783 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b144 : Impossible (0xa000100080020000000000000000000, 0x22b263260208000000000000000000) :=
  k 6 8 14 0x35ca3be47009a2b55dacb331b63155bd2949b0f923b43bf0ed59b9ad1ac2655da952120e0b2daa402e08b4348b613b1a43050e72b488831541f5ed6f1e49dd335e27c9400dc54abfe5f27435a0f79daf1c36d568be5ceb40e4c09c17ea378ad5e5cb18ae5f74355a120678755a9361853b515b18d711b4911f132daa71aaad29e64d6e57b4b7cada19ad0db93b4e7d95ab00983d296949b0dd6b8d2a791071b48e9c52c061364f15b181775bddd1279b0592cbd59d86679903c9bd811a535c96d51aa46b14f64efabc230e49017d9050592d9996db5a05ed08c99c295d6ac6d59b3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b145 : Impossible (0xa000100080800200000000000000000, 0x22a262220020000000000000000000) :=
  k 6 8 13 0x1d2021209e2c67753043990d84e5716c351b45c392b489865346f2961b414a61bd6393af6bf6ccd18a26cb45014b6034fd7a6953280f03e2c8633466deec1395f8feaf884d1ddab3a27d37280ea590d04cfeae0bd293e2c39c5603436bd6034694596d7be06071553c38edeeb86c8a7bb7e489e8b4af1e2e5c10ca7422d26d1723a1a8d4216d0e292f9a4d565565b60f0583c99b2a538d01a9314c9d29bb9d37aee7acaf59648a12ecc99a92e6dcfdeb8b90d56f159d332773415eb83df37b8c96990d3a787d84f53aa61f17b5f6501abb35582aa66a3795e6bc3eca1e8be9acc9219066f5136a97f4e06032eed9c6f02a2e53536813d6a5ed356134b8197a66b6e9dad52ed79166a0fd7320ded5e66cea41e5cd1bdc6d8ce6f7752683e1891d9b0d6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b146 : Impossible (0xa000100080000a00000000000000000, 0x22a262220820000000000000000000) :=
  k 6 9 16 0x2daa36997ddb345eb9dc772837bb74bee909ab36cb1c16b770205a35ed7d9a268b07dd2131ffe2f4b9d56536029da8b8c369eb6ca9e286371a26358d331b64078d276fd74dadcf4fda51f646be57a9a61ad6536092f9ce9e44baff2952016bb7baf56eaffe0b7aadf78bbaafd783b74be4265dbdd61c5660a1b78720552b61ac3ab8695d6f58a9770e02091371b9901c8e060b45407458d3d4d1e5354be3f502a7ea4bbb0e0639e51a653699e96b5d8cb6dd484db0575cb232da75ca85c6b4ad59f660aeb53ab40b5531a119529ed3d6534ea49329dc7774a39ae94b5677cd14b8caccc411e49660093cc1728ba58456cd723818d3072fd229ad58adb217056d91d9fa403533301d94d2e589270a5f740b68f91b73256bd2fa2e84eab3a773d0e32c1fa90e00d6afc94343bc537ac06d35a9269932dced3987353a58d705addd406dd205b7cfc9d16abebe4e28a1a88b91ea416b0b1e0a3e76e5f73f21bb5d275355e96ecc32cc22d2b15c2fa97ad946b29b2c85e4d766328f3266abb93e5737a89a4cd86b5a93 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b147 : Impossible (0xa000100080000220000000000000000, 0x22a262220820800000000000000000) :=
  k 6 9 14 0xa57371a450281e47372dbc00eedf9bd563421b65979bbd6344a60b7593f05baa660b74047a76456d9a20d129ab3552ef89def89bc7926e41e1c032e96955b8eec6b7676fdbfc2f88fe59157668348b81cccb9ad71903d37076b29acb2301813beae08ad59c26e818aa6e0a53840909626e725b5bd7aa65b96461329b835677ce15e909ca07c054e972b75abc4ac6986468196e6c3484aa53f23ff21b737aca691ec65348eeb4800f0213aace98397defcc9574f6e72b2af5f2d1182ecc5f6ca019ba6d10fcd26b3781c264bb71d994d951061d9ccd94e9d330da8adcd76d5fd36b0c5f7f9bdf9d3daca6b5e7c2620d011cc16a02d59a7355bd37c844bcd26e0d55720445997c06a11db8732b01c56ab2155ab55655e6005fe09d392fd46f05b278198c12076ae6e1cd563927012357988c86abcdd58a912eaaf7b565423300b736681e49bb35af8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b148 : Impossible (0xa000100080000200000000000000000, 0x22a262220820820000000000000000) :=
  k 6 9 18 0x35214b54d9466a0c8eca04458cd83a2f00222f4b5e74b97c33c9cab5f2a94cd59863958bdacd4a6b5744434ac16f508eab7a9158a5181ca2fb582d9bc8eb50349200528c41be569bb7a27b590dcbc080f2a95caa722b04bd4d10fab9656b050eb4e5ab5c472a0199ed797b17dcaa5e0156b4dcbda77a666a478091a80a6ad311b4d03873dae566bb2a5ebc23e101a0d6b23d9652f35018ed2da97c3139d334555559ac18d582416af701030e6439504119dd13f57cbb361ad7ccfb3d9a6f54d6809ecd52065b43980d599666ff23f72cd508b5c90d2cb3d372ba734bfca1deb326d346b99fa782da2e920b4cb22e464969b45dad12116c79ce96b59cd5a29a44aa4441bb27172b2229da5e9af0db5dfe982412ccc3924ea9ee789dbda68bb2e5472b595f9301da626e13c5a0c2ac1e3f6834a9cbcab7e60b37ec89791f6693a595645f64ef1a2bcd7682049a2e1751da7080e920f86eccb3a535c1682d01b3309b69d3ccbb4964cb6f590e8b4ad49aac9e29b3dd995725ab0522f5575f26180b6ab91b2a07bd06d965e396bca98d3356626db124eab1c91d56b3741f4e16c493e2e36d910980dd6a174007a2800a459ad4e69664ce99f3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b149 : Impossible (0x200a000100080002000000000000000000, 0x22a262220020200000000000000000) :=
  k 6 6 10 0x664ebe90369d2c24da67993ae43a4966b3d26c330da45d0e145b3ce441f37e72cd2bfcd9e8fa4965d799a6f993e10d76af7c12cf8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b150 : Impossible (0x20000a000100080002000000000000000000, 0x200022a262220020200000000000000000) :=
  k 6 8 13 0x89355ad4b55688ea95bc59ea68f5591aaad7ccdd32716eace59ccd0af2dd2904c3469e6658acd2f74c5eadc82ad0d555bcb391be7e825f851754f94aa1c78d5f338db3b686976dafee2972c566b5d8c3691f170efed32dec61b6ced3487e7910674b0ce9eb5ba489548fa5c8cf9a93b1a0b416f33e254db185755ab7a960aacb3cb3be619058bd5bcb14b61ab4acb3900a63bb55abdf492ba91150f952ad5a9692d6aa1df48867cf8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b151 : Impossible (0x2000000a000100080002000000000000000000, 0x20200022a262220020200000000000000000) :=
  k 6 9 16 0x1c993ad6af5492c9f918d11d670615d968b91fed3420ec33277b66969767e5aab534667814f0e4b22b39b47867a358f09524f0bd02895cb37e68944f773a11eed3a5f96986a45d0d87a3439eac295bf7e5b21e64bb9311e5cb3aad76b0da3aa8534bdd78611ee89c25556fe2c2be96c3613094a62a54cacce68fb479ad7a58a9138aa6b2b335ad56ad60dd2ade4715a9649f3ed245b56d22bb2e49381ea8ed93dd1d604d366b9e7dd2bcd2b7e72cec6a92540f56697f1073be61b55b82d1a69799213095afa7d509ba7636df25efb5f6f172c5af4bb4911086744d56d2d965d6ab78e1de586b669a5a56b55ced36924ade2a43618cd0e6195beea59f970c15a23bcd52be501a835ad8e45c242bcb066ad7a5d560b52b90bab1b2384829735ac3e55ee0b4148b6136608e59a56fccf9e6432937885c71bb4e87b92e1d0eb83aa9d73bdf9a4d86723d4f1f029e2abca1ea489a4db251df90c91dd613583f7d235ad7f28d7e1f2b0c2b9d3bca515815c82970b1f456a8a75b295613348e6c2eacd964b8aa939c816f5bf3967412b71a4913bb3c0ca0b3466210f28bd2cf3644a350a8f34b81a9ec360f434db08f3d3da691fcbfce9e6b67235b5703966b5813 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b152 : Impossible (0xa000100080002000000000000000000, 0x2020200022a262220020200000000000000000) :=
  k 6 8 13 0xcb150c748df2781f8d5a565776c867cfd25ac59cb30c866b9a80cc130cb2198628e460983815d6d9cbe9bd2a510c699d395865a559a4d55b2b5a5cb389b0c1c815d674df6d3784f17e6f4c86253457cb56ab749998ed23f4a18835ad17cf2212408610f8b3e7a36aa1847f49ba5c661875e96aac33e2d4b9c8f78a838cd92f07d2c169bf1efce59a26c6e91674baab37939d3b4d5717c4f99c279ba9f56e89559d733a2edd290a4c16fac055666536071741d13e1ba4c1f9f174cc66a9433bccb7861af2b51172caac66eacb37e7693a6aa931daab23e2f4b219f365a503ee9585c658381ecb0751b0d05b73b926b5cb344a5f235709cd714c324ebb54e0495b3384a0d9688092f6591bedc190ce9de70bc8c14ded341e9b2b37bcbeda2d2b900b2df064352604deb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b153 : Impossible (0x200a000100080000020000000000000000, 0x22a262220022200000000000000000) :=
  k 6 8 17 0x186e52cea9cbecf1df9d301aac7ef825be900fb1bcdcbbdbf486a39565cacef3a649aa852e64525e15cb03e55af3aec7493a08b52bf06ca39fc164cbc4064e98a6c6fcc14ab8797193ab3b5e45c172b94b3ead853ae334c44d371ddc28e7d0887959d31a603a9a740510c44009fae97051a0a8920b21d57e7e8dc18388dfd5bcb315a6e27881d3c9aeb486930cd8d125348674eab22c9718f782d3058acfb3a4c2691ce9fad109cb829829cf0c69d9d8df9a57a3658291a922258eeb09a47d5e4a8c76e2cc76bf2c64b6c79efc0a60b9515aed15deaedc77761298ef576d8c592cd56590bf7804585e88bb64b02e16bd2b29b07a2c933c95eec92f2ba671903d5eca02af22e006d0da7cdf990f8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b154 : Impossible (0x20000a000100080000020000000000000000, 0x200022a262220022200000000000000000) :=
  k 6 9 15 0x7298d4be0b0cc8f579594c680e0b0cc8f99d560a27fd521dcdb6fa501e5cd521f337ae56552be9a03c0a9938eef14bf192918b3567b90477f95f968b32023305c5afb357a50254d437a85ad94073783de96a59aedfaf4427354ef41d9a26f2b4be635f069b5af54d535aed5dbe3035555cacaeccc78aaaa2cd07f4db803567a4c8bb2df1fb07a57eb2dedf55f23f1b6faef76fd1a6e9e3bb71574c9635c06e96beafe89e3bb34add35790a76fd228b492e46acd9453249efaa5ab0982da3dabb9a166b4bf4e0557150192508f361b6add9a2ddfe8bd66152ab7c2b6fa89e1335fa65cd6bb1e8d966d2aaa7b82330ec5ac16cb82cf6d59d4dda95d25acf9ca917c28adf69540ec5a4b58aec165b9e409598eed55594a3bfdad681d2f2bf5d59ea55be3ee94f3e4d5bdeee2bd27a7afdabfc2d650b2592766acd95dbad763b491f559b5c335da9c0a690fb90f8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b155 : Impossible (0x2000000a000100080000020000200000000000, 0x20200022a262220022200000000000000000) :=
  k 6 8 15 0x1fb696d8d2a62996e5ceab05ba077b5766c34b9dab0d2ee05c1695c2a268bdbfe99c3bad5692c1edfe14e47a93bf8f4b0bc1f9f94002c5596b9282edc12cc82500b4ae47abe64be1a922722eb7adb20b6ef4a6e361bc0a19935593a25dba5779bc92446bb5cb7ac36a5605ba64e2cdf2b493f848bad59c65f6bb70390ca6fd71bc58c3729953b5e187b515b0c14c060e9e4b78586f29458adac9607d58501d86fd586ddf25e5381d0ed41b0ff0f4fc0edc32fcd2b1a60ac0d78687801516696e34c6b1640568f42e19f2787e74b43dc6a1fa46a032e7035516e0d2dd2f8f24db3a9f4ff087c315126c30412ed831cf00d6ecd6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b156 : Impossible (0x2000000a000100080000020000002000000000, 0x20200022a262220022200000200000000000) :=
  k 6 8 13 0x1a219a0582d22a1cac3384e9e0b85e49f982d82c2f2b25cb741ba5d5fab5755bd6ab6bc0abb5a2d86a5eb4d582c324b05a2b0cdb2addb34cd28fcd06b52ede3936eab7ac47ea97ad35f6981c2476ad725f86d9d3c051dd6d0a22b3070e94e9619a42b816d56b58d6ecc14a4ae3b74a8709ba03e9980db592417a9503547a57752cc76bed8aed59ba291f0309a2d861e7a5ad65cc06cf08fabe5b83870727e9ce855eacc103e99873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b157 : Impossible (0x2000000a000100080000020000000000000000, 0x20200022a262220022200000202000000000) :=
  k 6 9 14 0x6aa1eaddd691ec86f101f5356b0642738ae1039cd56e8582ab75a22c26e93ba61b55bf9e0aade584586d56e94210cc1955e0170c8aef76c34c8b5578f207f1eaaf5c69b2a1e47bb1ebad715aadb4aad0522c7d916e555b99342f1fb4b559c58d1684774e89da6948b4badf74e9683ab61b1a7cba5c694c5ae2b2e61355bc54b2a691eea6d4d2adb0dc1c2412b9a6fcfd201fb829170c952be8a5bcad17560be4d5bd60c9e197ef23062f7eed58aeac960a4df7ae8b11dac72ca45e649c7bccb32ad76d97f2b501d165cf955bad506523df883619f5769d2e0d0e49a162a45f061845f6e4560340fa5ce843046fe143e5f5b7db1d06f0d46b56b5bb3e54be42262857cb0522c061ceabd52a4acac563374b21b75c4bcc0b29a1b586bb3d2d2bd543e324590866ab6d2ab15a274bd586685aa84d5a23fca2b09ab5a5eac3311c25140e37f05be2bb4a5696ece89b669bc240ae959a24c9d4d1a60b50f762d75cc36dac9284521e4219d8d062b3c90fcb2aea1e683356f439042f94ebe9795a4d49b6d5c280d99916034552bbc80bfd7591db2ade2b1592e957543f52edc4d96182d43bf1ac32c79270d6b767558ff538e913a535610ba9c91ce87695376f0acc40b403c4603555592d5688d0a47ca270cbb34adf99f3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b158 : Impossible (0x200000000a000100080000020000000000000000, 0x2020200022a262220022200000000000000000) :=
  k 6 9 16 0x330cabe32134776f41db0340f1590f4980d66eac4a03c321991a518eeb9787e6eb618ed03b3722f0364b817b58674f5ae598ef5e8cdff39441c64b25348b6dcaac8775ab494870c919d361b2b57c975ac129a4555c9eacde9693a30dabe4f5663bbcaf7352bbd399d4dcaebb46fecce68bb75f464e9ab07774cf571fe3b649f51910fb9be4f563bbf386779abdf81b5fba7395d2643e2d8697781b25c131ad40d3bff24dd1799c930da0701b05bf7e5d2e1324c660b499a8cb9cb305dbc268eed12f4f49b6556b773222f031b281675ea8f7405340f4b61895c8fa60aed8673384816dccc699351824bba576cd331a674c13a6dfc36892cd52b59a6495994d54e538487e255aff355b335db34e99a4da9a07aafd335e2b69f98397a6df2aae122f81efce998eed36e5f45fb2b545f4b7a70acdd26c8dd81c867c5df3656581c32d25cd2f570b83801ca173862b2842ed74a6340694d564f7b40715b3344a5fd99182c5e996e6d63bd4a7839a7192ee073ca578a2ef8341b28125f19600a39b32c4401c8219d349a8a636cbf781800be5800733865fbed725aa9178a5281e96b9ad0640eb573b0433b593302e4982d0c9d704b9bf30cadff91ee0381a8e59813 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b159 : Impossible (0xa000100080000020000000000000000, 0x202020200022a262220022200000000000000000) :=
  k 6 9 14 0x12b2a65bfc99d80b076ed72ccb3e7e9355a5370905928ed82c96ab396619aeec1768b3d2695aadabf6f8499d80676b164b30cedf5dd84a8b3d260b60e236bc30e9c8c87ba56aecf1b5a6722e59c243d63917a4d6ba5a1b51bc330c8efdf30cc877c9852a421c02c067992f5364b03d798652b7e72aac044691153349aac87c88a998eec1685705b67806a8ac599e619964ce0a1643aaf8b55b4d172a072aec6aa90e47aa3405285ba1d26d5e4322ce695fe58feef28a8a4db22c16c9e060b757a6d5e019170c92d99da48fd2863291f0a0781f1f8fb22fda7888feaf168edf2f16c0f4a1864d0b8492da3c324785dd3274a32d92dd260a43fe2d2862d6236cc14ed1ac3297da885aea896917c0f15e9304e501305dd1d3854395f6903a335a1e58ad31792daac07a4091690beef372b550cd232649d26e7c5bb325aadd54c9865594c1a60ab5dadda25aaced6c1d6b9665929b19c380e0bba900b7753c92b361b942e3654f4ccc9ba798d9ea6531ded3384e9f0b2206431a674c09d13 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b160 : Impossible (0xa000100080000000020000000000000, 0x22a262220022220000000000000000) :=
  k 6 9 16 0x2ac9e058a1e3bc9e59126ecc3267e9e0b4e86ba5a436b2ae163ce89249c26e35f2c5ad340659e4725b58b11816134a9b57c97ae41af5502c39fa65874438a5db88c721de587442429d0b28dc89d8d79dd61b62bd2de490d464ad4078a509d8c36dd69b442e72b1996db389dab5ca8e0b04997570af0af76bf2939d2d2127af7d2d94a87594c3876ba9bcc86024861cf8b05ac05395e196703499bd8da6fd3619a0c148bcd10deb21bc76cd8da8d84d2a6050c92d858d0874e96a33f30e50a9fe72b82d960fabf82df20d26b32c33b90266e426b2cd377a128110c89bd62a2aca05bd634b1a9301c3a43a766afe2d1bb4ca9c3213ae1919b85ea934ceb49bc595c8153863d7095153541dd8b0724355a0b57bcad531cdf661843098666be2ccba5b15c9a6e9cdb335c4e77993a4a9cb3e4cb721d8e47cacdfd74f62d7b86daa7ca54cb3b42c2cbd60b5360b1df8b0cb4202cd74248b526f9d5176311ba459d5d96998e74f600a1cc869b67688f6be2e93642eeb3029ed2704fa4cd28342b90ee968b2c37db54f4c0525a8d891cbe2c96ab3bda27155e6546bed57b956e9d209382c7fa14450154fc82fd0a7574e04d0e7a4f4c1695f44bdc26f939a21996d36681aa06df26d370bd331dde3a340bcae8b85e6ac6e539a76359982f3039bd369aca2432dcd10deb157bc6813409a0d112ce1b5ef1ec36b4d2e26bd30ec6a4d2b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b161 : Impossible (0xa000100080000000000000000000000, 0x22a262220022220020000000000000) :=
  k 6 9 15 0x9ca04efab6abd338f4dbc798d1fdd571ddd568372f03c88ae122ffc6e3fdc3d5e3bb026d96ee37fe2bafab15f2638a344f15f270bad214af66682a9d573943e04566e5caa6d9aaebc02cc69d74bbdd36d534aef9f277bd5f236e954acc329522e9eb027636583d06a575345917866ab1dfd4db1c8c1255e9242abc5b600f15c644f58be7c599629b3bdf750ef74ac96d338b6cd2dbefc5dd3a4a0d03f8b03c5684e36c24768efe4665a10c6a0d03deb5cc8eea9446f731b54d2bb1c254f8dd3b8661618871da4390958cc77013654bc554ba5fa5cb13b8ed96ec07773976e4df55a2a95ef30276384c2659a133a74b6580b2dc52c30cd5f2796e658eed73e5d79d44eeb9f2fd3579e96b9ca9677cf8b0a63b4e6a5f09caf55c5bd38cd5f95c776ca0b8cd5be1fd3bc26aa59f26eba6d13d572dd80eeec65ddbe2704e3b614e61347778332c36cb36909e93 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b162 : Impossible (0xa000100800028000002000000000000, 0x22a2622a0000000000000000000000) :=
  k 6 8 13 0x34d11eae5d0b25b75e4fde14af150b2a679750bd0f2a71b73905c487b934a6d92a5ad1a956981b3305ba92e4ad17384a9326dc244694558488e4683e5b2e8910058a5ef84b9b562b45688c93aa5d96d46a8d52f14a9b2d24e85623718adc9b9785153525a6cb59ba8d26dfcdc9a47baef6411a0dc6c97ecf0d16293b1db2d22d92748ffc49231caa377995a9326de4d7208c6689f49b685e8c06436eb06b66ebe0d6e65ce1355dc3739746a4c9b62b40fa1ea636c9d16835cf03666837d6c945f242b42c56dd7c7069102f7146e604c79a24f8834b351dc989f4068db2358c557de08dd74eea54cb3a7df78237e70bedbbc89f258f77b8c2b15a0e8db3c454ed3698a6d946623cae6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b163 : Impossible (0xa000100800028000000000000000000, 0x22a2622a0000000002000000000000) :=
  k 6 9 14 0x1d5f8bdf16e91c9b8d664659b811c654c93b401249f2a0268777be4c5fe574a0b4f932792d5264b4b9b8c06fb42ffe0ad15bdce862b4f3f74c79aed3ef49ba78b49b6bb78889166ccd76da5c600fb94f429dd0b9a0f1fe07e61c51b6bbf104ef17b7bf523e6a59b95009f130de957a671136bf79bef9a91abf0736f8cb3e64348bf343c66f391035646e22536bf3be654e172604ec694dd50fb4c0d162f10fcd1361125cd6f424a39375f2ed99ac72958e7149b051c68595335b8df16c6d526e7c4c76a95d715b435566e046e76329efe4cf1b549b7351ae4a18b301b51ad769df6ee2dee368f0a82ee8b98f34db0d50e5f9d8d76cdf24aafc31ae7f8397e773b29ed53f1498b3b4da66b1da3ccb9a0e69da6bbe3705ec933078b7add752b5cd1498e6d6ea4cb7ae193c1293e666b427e6b719dadc648d527c4f5d331db77968e066a9ea30f3d4a5319b6f986deed96b9df98355bd7a95bf52b7936d49da60ee75daeb25a90062391bdc5125fe96fba26ff12160b9dc1375a2f1735d8f536388193c4769c6e6407451e66301a4db890b5dbb9c6f62ebe29ad13072282b5bd4f525da7eb51b45aef236f7724f19ad609c6fc5a93167a3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b164 : Impossible (0xa000100801020000000000000000000, 0x22a2622a0008000000000000000000) :=
  k 6 9 15 0x6d10b575190ee5df19a1c66663a4bd71e55c2f5e9315b934523fdd0f8e4c5b1597753917badb3936cbbe2d7af19d188d09e268272165b43e27936c7ae4ee9c28d10d10a455b55de15ba3aaf16e50efd949364b68777d42537b094c76a113982953568e2b666eb48fa5ddb044c9ba34e75598dd5bed98daaf51b31ae4ee9aa54b8cd19b04078aec141205c5d56f9e3ccbb18ed83d3b9730583cc859c561cc06836726328ed06ee2991a8cd86e779a5737a623bda2761ad4bcd99d2b9186b52f315a3d6f152ad7225ca8c6234da200755a2c830cabdd998ad5e2160ef7aa0aaf7027261cf557237b6bc083449fad5fab5cfd4cb3188ee990d73396ef57ead1f55d725cd16ab98ee9936c06b8d54d57bdaa5926c15c9dd305dee519c6b72786269f28205976c15c9c561cc1a3c8d53d7942e9a26ab0646d5ff5c298e1cbcb59b318b928807058160a07a3da8ebe5551cfcf321a5db303b7880332e2b6663cf112fc0c6880439839cc0b9db204baa5ab54b5e5475c295fca15e0aff8b6582c0b9a7eb20cecc61b25c46099ee9ad62a0c9e5c0446d58cd35af4e6172cbe847acabcad97f698f4dd371b8901c56ccc18bc39d0d8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b165 : Impossible (0x20a000100800220000000000000000000, 0x22a2622a1008000000000000000000) :=
  k 6 7 11 0x4b51816a3e843ee95a0d53b0bad16854d72a12fd31eeb41a4b0761c107341d295774b2d4ee44b38d425451b0eeb9af320b54d94fbbd047197a164d7871c029a79cc567bed782a52172ae3905b16e95ef75c36e65433383d16d8bac3692f537ae2b2542e82d6ef6b916614d0689ebaf092daa614de9a6dabce99add284b182c64294644d96d9dce4a44eeba5b57996c64a44e0b4e603 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b166 : Impossible (0x8000a000100800220000000000000000000, 0x20022a2622a1008000000000000000000) :=
  k 6 8 12 0x7932855af7454cf32038836ce9e6bc5ea277ae2900c9335c9304497a614dd6a9aa6e9cea902dd60f32f46cb60a2fd380c46595a12400774acb237ee6e76ebf5e1699ab3badd4abe7963953abfcf38b0da3901430db35ed771684d15c55fd8e0b0589c9285ba796b0e6bb1ba436a57495641665b96794615229e4405707f11539a052af779ad2afc5ba443ed66727a92a687382c07234abf1e0b9913cd72ae0b62f2b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b167 : Impossible (0x2000000a000100800220000000000000000000, 0x8020022a2622a1008000000000000000000) :=
  k 6 9 15 0x8b248a87a5335a035ca54d66b40faba178549aedf6d9422d00ec5ea49026a4f570eeac71263342f19a24f158f758aef93a76ca0f1569c2fd213de735f295761a8cd815750f3577ce5cfc9a2f8b15def10b72c86a10abd743d36a14d73ca732a679d1b8c55e847f4e11f6e8f44e33792d48038ccf723ecf77a65dd2a652a734c5466856cb8345e3e4093e4911c5d69ce6baaf9295dd696d2bc082980e72e72da55b16e903aa58b61ad358bbbe85701b3392c11562d49a2f295345e3c6695371b12160a844aba74a1309e9fa7c5cd795b8d15ba6a9acabaa4a3164aac9b520d1467e5b62b4560cccb365ea88a85dab3e6c596de6166df6335cf94cb5cf73e503eeef659d26c5ddb7c018aa997740e0b35c57b973950f9cf323fc2ab77bed6d5ec1377b0a68a55daae5df2a1538d73c57535f24b325d0855b1734f476fd04b3945413ddded940f2cdbfceb9e60ee67991fe865b6e711e04f81577b0a6a9603914f920f6a60c5956496cf732db23d3925ab2a734de98244fe85f36a338f9cc92d781fc20b1495f14e4cd78afbe76a324b02f8b0546f9c2ccde548501b8eeb4a623 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b168 : Impossible (0xa000100800220000000000000000000, 0x2008020022a2622a1008000000000000000000) :=
  k 6 9 16 0x4bc1168e5cbaa117580dbbd1698eb98263ba9cd53885f17b42af90e7a4a00a7352679fa3c8861b67efae6335499ad615cba506663975a55e86f31cd57c352847f11a0ed7639a039abc8fe3b539d041b8dfcd533e26d2af57e93a0e3f4d5e232b8fc5c75752647fd1bd64b3c34d1ce959dbf5ef9e7178954e5fa4feb4268b67689c1cae4bbd7b5cb756090b99a0453c926b61b6bf45b8ccc64b7461940b7aeb98e7691698ed6af61cc73839b9ca7baed764a39f2f7c53dd6f5b0fd60fb5cf4a4f9982a1ca8392af34e81e4ef4632c9ef59e7d31450631a6182a4edf739aef9509357f82cf34364b3a566a9c4d04e00d49daab7e62a549d73cad13348491fc3699eea864933e1775d1cd361aa4a8143c9579a7c5c258f054312c7829a6a4c477bb7ae1b5a6957d094c36e8018efdf6df7e4a174e7a3f6802a30d01a31dddbeff2a5cf29df68729dd49bd66b4d691fdebd38eeeab059bc06b9d0be3f96a3e8c5270bb5db4488c5278cc3680052a627ad763377884dcbe4cd791b55cbbe54739776ab91fc2803d1b0dc587131ee3594f99539a633508cb62b19a0414c5204c006b9c0b8b7bd0934f4627b11d33 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b169 : Impossible (0xa000100810060000000000000000000, 0x22a2622a1208000000000000000000) :=
  k 6 8 14 0x152f5dd60fbabee9492d1656d1663e526df262a6b749e7db3fc6c976ec98337daa902e8b445dfb1b28b38ad95ebdd325a3455c2bae41a22edd9f116715b4d9ab3df7ba62bb749851be46cb8e4b02f197da54e6be5405dfb2ebc753cd833e26e5a25c6976c1bcd724bbedc9a0527343026ca1b66af9d8f41ae6f4ee9ef34497762a85374a65ddc40ac85dfa67c926f852e9ea15cbb763f5fe370a335729e42b976ff8e58b39a659de2f15ca14c96ba62b0a3736520d4306679b2e24e24e67bb64a9b73a00dd37a755a8d2ced972ef833e4c12a44f6f4d46ba5bb8132eed97aae69cad9c813aaa19275af5a59006df354bd3ba7cbca6269ba6ef91a05e0bbe715973 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b170 : Impossible (0xa000100800060000000000000000000, 0x22a2622b1208000000000000000000) :=
  k 6 9 14 0x430c315a170c315195aee342ca9e8df57aea97af74d0b4a6207a5f09ba61cd06635d3832b0e3a512b5dd2d7d561ce56dad125565b40995695bacd28052f3c7b9eab4571f7b65d60b51f1456858336ca54652929bada5fe0536c957d2694e34aba0bbe0713350a5ed43d93ba6c3f573ed30251a8ed0ef3cdf2a03b9f32a5d754c95cfc7a254e1deeb25ce6b4e6b01a4a75242e70b55f2fe2d06c5325b67505c04b7706622eb2eea777a137c197b446eb49bf7b447cb255dec80ceabecbd71174d060aa71a313340f8a0ad5063da689aa8a03cd6c537af16c778cb9e2cf8b21ac0bb82a370ae2ceeb0e6eb5b3247a136cbbf266bbda2375a59d7bc932f3067c97ae49d5ee0cd06b7715a230a76a4b419b775e50db397d913981319acb05d3711b942059a8d0628d4e65ce2b8da5cc4385c4e6634441ef4ee9a132cec9e05e33358319594576e586dbaeca04f79da810729dc18f4850270b64f69a8d8af6aab858581aaa9dd5ef92e2b85856a6e77b639432cdd3da65cf26c12ac51d0b1461b519dff62f92f2b5a603 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b171 : Impossible (0xa000101800020000000000000000000, 0x22a2622a1248000000000000000000) :=
  k 6 9 18 0x233c42765a8384d6c916be25cc92eb8809c503395b9569ba792d279bde6ea65c0464369a2b57e1cf34ad81f90199ad2e34dba6a4c58ed35a07b9ec9f2f932a64dd3cf88d72c4680de0d59517335acc459ae5cee9a6da54db24cb224c198a8376afd4ab702aeab41aa5af95a036099b813a5aac0b4da07f17bda7cd06a903ee8f854f720341b9500b4a60340fe38a40f31b54063d386d5b16234ad154bb32d39575d96b855cbb0ae0eab11f25998911b8da6f24aac980d0ddfc66ea40b60a8f988e12bc553854b220d83eebc9fcd2ce8571ed91e11b8eab0669b6cbd29f706e2384b974e298bd27c95e597c9a04f26d242995c57f3573244e71555829de44c4c972aebbeeae5e559704c1d7b81375de3922926b38b32b8ac12e725bc415cab25b6bad6bba2d93b1d96c66d1150240be0f5d560ce7375f26e5456291aa3caaab8cb8d8aaac8b3331dabc8a22c04f1365c0847daac66926a4bd7b3569c560cd49c66d6d779a6d3ae8b1da5598f66e51add788cd1ae8bb5b5ce7c31db9348e04c3205eb9c56d46d06f935e9ee62fd1deef928b6c77d932eaae9c98ae799ad16d657160582453c32ac46a953cd56965eabe2ecb54b3204ea829b2db2e14ba5f3e48319965f2688f922009fa78b9a853aadd374de992754f5e037cc927c9b604b2e6b74cd6cbc92ab4e65cc07ea69f55bcca49d8c69b2a41af5f55a524138cc680db1c1e558eefb980d03ec5264bdd01409ad7746bea04e325b24b3957058530c9e7d7820d552238ee6aa962d537443aa7bcba6a945cbec715fa955121d1446470155fd60355227fac0f1200d73da80ed5d6e9a0e8b548178a13e55248497aacabe2d0b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b172 : Impossible (0xa000100840020000000000000000000, 0x22a2632a1248000000000000000000) :=
  k 6 9 17 0x20e73d4c262806639c9ad93751e1e6e2999da67342c9c54d68993e9d12d5ad256b322b19b437f324d6bb260cc46ea4f3ebc6ad68cb57ba94500c0983a703d36e9c468e41813bbdda8d4dba3ae6b5a56a9774f36bcb250c3686dbee51d9a72356b463cf12439a24eaf701dd30668b906ee901d0e2b11ad5092efd05a7196e38da180c09a6d425ccd767e1b3379963b7a6b9e3cb2b590c726b419e0da4a377a5ac46a578340f41b37b28335ad2af762bb8482bd6cded54217e2067f99aec77c4e73433341139c926ab9d8a6c3265829dc81f30276fbde6cab7a538e1aa9792d719f3057af37da7068160384b8cb3c384c281d838cf9e4eff32338ca77ad60a575dbd9ae7fafb99efb9d86234531f1ab15dba89e84dce9e702ed8cd914ddc6cf673b0e12d583384bd79efc3127cc0763b757552f4e39638084d5e03cf7e15cde98a9910ee9e2e31203d570eb64a6601a819c574b41bd5715a97b2d2edad357f9aeffe4568df1484dc329162cd14e3429b2f136660cc93a61cbef0862af4c0604c4603516d46461975cb3d32eb92d8ad94bbabc5a643a4977766957cc939f16b535ce5cf55dd5ab6c977d69b2dc4cd74b786335ceb4f89c503341acb5798e41964c54f8239c977e72dcd06af2877b486f7118130da2178e5cf86b43954fe68e43813b7a6f3ba66b477f40669ad026236b9d335ce9db89dc3942c62c8ac0795ce6c8238e7c71bc73e551079357bded11dedc1bc3dcdde7cea9cd799b2f7b4f363cd1339a164d968a9f1e988c06d974ad5d38dd38ddeb554e6bc6abad2ef5a1e6835eb830f9fb686ea1c13df029ce506e5f64a1a730181375a3c065deeb5cf400715973 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b173 : Impossible (0xa000100800020000000000000000000, 0x22a2632e1248000000000000000000) :=
  k 6 5 7 0xbba54f2f39b55ae1c8c4b8dd174d068588d0490d2b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b174 : Impossible (0xa000900800200002000000000000000, 0x22a2622a0020000000000000000000) :=
  k 6 9 16 0x129a70bc9537e2d56bac3359b0fd3d5e19a6089e2b41b0b955457a5d5c7f4d1e9d3146c705449eb3556e0cd5efac8e64352669caa5b34c1249b208e19a9fd3c0e8c3050541d47e72820382a25fa02d19a2d05da3962ec55cf958ce39a9334c2c572a8cb13901623ac908ef959289f0be53ae55b7e96d86f4a4bfad1dc317826a847f45b15cd1e9eb30f7c5bd68a74e1e902dd74f69b55dab4d8e795dbf71f10dbbd81392c151b8d34d1273dc150f2266893a66f9046babd8338545a24e36fd28e484b3dc56af6abf58d685faa2dbbd468b72b8b49b3b50092394cc0b1a11f2da671df2f9e1e33f229369b27817f488c8f390667f7d6a93218fee86e51e866a907f60af4843360fb5fa623f50673cc8f60b1210223064f78afd7cb837edaa24ff1b6f9eb11b640695ee2ab754024c1a160af7a939a787b86abd7d6698d70c56152ba8eeb86a917924f8a302d59d8c8682d31aa4478827c8ccc544885fa7e9b9520188c776a912f437862b57b7c897e15790b7cfd15287e1fedf653a9b6fb09c97eb66ba93b1aa55bcd713c3341a25e13e4718bd541b97c7301eb3d586140f95c731202ddf2fd511fa4698733f5f5b63a39a9307d90ccb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b175 : Impossible (0xa000900800000002000000000000000, 0x22a2622a0220000000000000000000) :=
  k 6 8 13 0x2178e4ddbb8d38d022a8aed69257c56859aa2c9369b75e3242da6792c8ed362f400cc46e34b3a559992782ef7ca0678365a0dc46038666b15e391906f65c16927ccf8cd90a9cf6d72379d20f8719d3cd5080cc46a96059af1c06b9db3e5eaf21e909342fcb6c89f1351180f10382632a701a1743c9a2715f8ff68be1d4b7be54e407f04f27011fd88c877c9b9b958344953935df3a6a479b2ca6daed8ffd36bd7e195047c4c73c90aecce4d13e27c951ab92a513c1ef3c9b27c4cf2a4737a08cd681f9581321e24a74f898622404f7322293253a1cb0c3275d849744e32f9e398ee6cdf56dffcc49a0563ba21d6f5c29ad718f2164e8b44990ccb253a85bac14ef85bad46e50d645b51a7de29b24dc68798aefd6eb2b537c6049b3cd0d46f1ee8a9f73b1e9703 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b176 : Impossible (0x8a000100800000002000000000000000, 0x22aa622a0020000000000000000000) :=
  k 6 9 15 0xd2af89f1689d9988d31497afcbd570fa91fd419f55ad9c4f24e0be59a55edde480dc0688d863cf10483351a0dec9da91cd41988c063b54680c06a1e0c11b0dd762d99c2079500f49faa1f0a1333840f0190fcbf4d0527bc13228fa0a4d95bbc8e541833fc826e9e923d5745a1783c44be225d99e6d83d47aa9d49c8cabb55a4c43a2b65d4b982ad80f5694432812685e2e5c4b8866ed344309742cd4abe03f2c135a6b5788cc0edcc106c15635e57a5e24701b65f0549d9c19e65726753c86b993a0d03a0c19a6d23bed00bc9c89305060cebb7bcebbb6bbcfd432d78d757b7a06f8b50b048b98e8982cacdc86a5c188595b2fac806eca436662a475e782f6b2c8cd68efcb3ea4830188c969ad8fd50bd53bcd645d6f59ac83bd7244fd7ef46580c99635a939ca022ff943c8cc7a5c0c105039133591aad05af795f64d94aa8915a8ab68a03918cdd3c82f3c9a5588e190c996a4f26b5e05a7bd783d676b54e8b78a8995e4b45b522e0c9b64e8f578aa86bc081416c9957a5bd649f5c043a1b6b4c9c9a2d01a05037aea310f5bb9963e3d32996a3d2d96e9fa9aae86a4fb225f4ff5a1aac8cc6ccd36d51257bd6706834c5d701a966b487f55d36a974f2bfcdaefb580d699e24e8b05122f0c74b4b74f5990c474a4769a57e05e6968bd7fa9510eab42c8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b177 : Impossible (0x2000a000100800001002000000000000000, 0x8022aa622a0020000000000000000000) :=
  k 6 8 12 0xbcb2a0ca85a2fb364a0b1ac0a8b03fab9f557357e5033a2f574b42f33198cef38ce5685f247bf9b639c9a27bcc47a72b21daef75ee55f2b4b81bad16b052e7a25e6dcf5f2eeb675e7ca85a53d5abdd50bc811e5553359be42a6ce55de488f59b57392ac24913941b8f798282a11cfde7b9baaad72840514acdd6235cc8f55008a2dc6af28b2b8e6fce92756b1424fa7ab2024ccb65cac3363f02c8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b178 : Impossible (0x2000a000100800000002000000000000000, 0x8022aa622a0021000000000000000000) :=
  k 6 9 16 0x6a052b50552b2238e6fddce291ee4b6cbb8d66685cad10b9d2dd649891cbcbc2c5f2f2957d2dd656d9106a0e8baad72eb5588d0b85e592b1c2ddee3e532e39bf305a19522138e1d232c8facdc1ba910a3854e060b5968962ab3cd134f823acd5ab1126a44232c8b91f2b9e834468a34d36a915e568a85d069520c1355e2b02c1355dd3d5d068c5270acdd4faa65f1cd46d5735a04838c83741c4aed864abbacf7f7885815138c81e54119ad2da05e57036cfd79ec6b56bdd20dcf034ef1a414588d439e6b6a0deb5251016037926363ce8abf2c1259a16898edca7ae16cba004bded5e23795705f4dd9bc9ca92e8b14c81a2ad0be543e2fada8302c141324f69d5f5728868b942af958ccc949e96ca197beab3a35a1b639e564364f41a96ac32a4e3865fa54faa22eb302c8b01c39447f02e6a3fb898371fea908e488e27c9ba64315a0751a800e3b50b067e5ea716f118baa1276ebc8d11e4d9259039a9645ba9ad564dd11a28e7c8b24eb8d24c3dbbc91fecf558edb5161d659f23f88e15af7055336ce35e560cd547fe191cb9f5493627b0a61b5090f74cb3a27d67bcef224bcd56d9a212396ea54ea84c9224cf323119a64b2bbc9511754d730fdf77b8dd72b8e6fcc46cd56d2067893e9a234a9c1dc6ef7abca80304c8ac89342eb287eb08ba2ecbb379276a3fb525825c98dd49eaa0227adab24926b3eabd6fdc123780c132048859e75845957a5af3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b179 : Impossible (0x100a000100800000002000000000000000, 0x2008022aa622a0020000000000000000000) :=
  k 6 9 15 0x95538a67b184a0281fcbc62a8e45d130528092da230489c2da6a648df9d8f4692d83baf374260cfbbf651b8b7a2f95077e4d6590e70364fc489dcd24f8b7601ce543baf3a4807e110145b873c1ddee5468ea166b6b8522c6f193efa422a262cdd2040788ab25ea7b983304bf79aec6acef982eb8b628096325b195f272a89c0dd4080fe5fa578870055d3556727a5c6f27b9f79b96cb58f15d085906fab57b2cf73049b6ab955392ec6e711d24122795bf30a6bb54e5b7e9aabf24b5db178160b6c83ffd646758bb44614d06bb50bc918073a4c5fe46b9483446fcc8889aae93e409f987254092b0cd56857ee7a5c29639711cfadf99135e6a349639f4406a0580c8431dd03f35daa7020e7b34940b03913c1fe687d27b0a4fb91e234a4bdce9e4bb47e735c2b9f0de3983bdebbee40b50f03dcf8d73f49460c2b970a23b1bf371c8deb86bbec77ef1df12ce57d3f79ac89aed024d6e5fb88dc60aeba4d0bcff522e898ef4b26b35917f4b053b8f19bf7f20522cb275e06a8dcf8c73d1a05c337acb35df8eefdc8a18eef9def1c7ef3591311bfb47988dd270dc46c3a4fcb69b54d57ad9bfa83369b35fac72a9a411bf371d8eab (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b180 : Impossible (0xa010100800000002000000000000000, 0x2108022aa622a0020000000000000000000) :=
  k 6 9 16 0x864f1efa465c399e2b8b69f72db6fbc3ef32512428b1096325fafead5996237e6f93a9ef989ce0a1bcc1c194dc81df9826311c0d1699ec4668e7484d94cb22d16c129d3453a6d72acc955380cc70c1c09e3a5e1ba277b888191456299222d20a79a6c6a3f1b14e155bfd18f69161ba9d94eb3a6fcd269ad8a6392a31e978d17f20883b2d13bf3c60fa5b2951170e9744d1781e94289dc193f3654495645956df324b5c16bf0c6bcc16ad7958a78307dbd61b7006d8cc6779f1019c0c46ae6df6b99bc38e5bf391af981aa30641c59e97caa40e117a9f535dc9f7dcef3c1891cb7e71906f8a9e07e260e0a0ca77d17a6217449960cf79c0d15484b50865acc386b44ba2d2acc645ab3a506f2b479e921bc6446980268d8af79f64c01f89c0e730701b93107c649a0e953bfa669dbecd6494423639e99a6f3c1b96fcf46bf3726207a5ee514c645bd77ce5691e56d264faefeb258bf3e08eff823d2783186e234cb7c9e27c9018236a9e5421ce40bc5033de71b4f27cc3265cad0c98c468d654c47033542a3cf279b858af1dcf3347cf06793cf8aecd44b9ac0d368326bd334e5e0f79b4d06e7941c2e345f65ef854265592449c33dcb8d962905b9c675b487d761d64f6aa1b0424d5992a2d8a6f5996237e614c468f7c40739dbe2849eb64d0b5c8d21f8325a0df1a3f00801b4d7a667aa7019c289214490595047a4e19a4d1dc64835994a249af468354c473935111ccc68b5ebd305885e335c9e54f243a7cb6ef0b3b1bf33cc5e87044ed59e688a73ca9ce990d319564b4c6344ec0ad83d0e3c206589322eab (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b181 : Impossible (0xa000100800000002000000000000000, 0x2108023aa622a0020000000000000000000) :=
  k 6 9 15 0x44c1f26b9f9345e970cbc82438550ce1aa11fdf9a1369aa5d36d514797bf78e75b4fbd6daa7bc8664da24495660568ffcabe47b59e96459ad23f930f8eb4776eb54ba4d8a1f3a66cb5e9c0d53929d38672a1cb4d3d9f91b7eb2dbe4e29638add6b720e237cf2aeb7046a0e07c4c170f4956033d2433e51efb2d56f9586dc1bdd39bf3adba4d2d0681e745209ff2bd3016957a08903c7334db2795d8c5275c068158e19c56ab4141412a32ada999ee40839a2619a5acc8bbe61986e6b0335e2fe902783fcf9510ae11b1c24ffa409e560a31f2ac9b4b31f345426ab41859f4188fd308efd07bcdf996dfa3a0eff469d73e78c04bf79ee1cb1c5614d26f2a931dfe3346a770e01f63a56566517e40b44638dec5160be5bd3053a2adc5d9adc660b638ad199ad3a62e84c63349b5dd3af51bb1a0e9414c7971cf46c5e0798cad3c14c7978ed433266936384c2bda695ed4ccc45264bc500839917558244465af1396dcadf996d5cfd7e5c65af22c96e3752e2b55f9207381aa4b1f9b3e38cc5980d8af3f1867a4eef61b5fbe0d1be5d26abe1dc8b5677ce135a3f076b6703c16cb61c31e5e2e796dbbfb378c833cad94e8a8b6d53350666bbce2846fcc298a4e9792231ed766f344632664b4cb0cd8fd4bf1ed48b6be531e33e4c64128cc123585395e3d77ca6ac46c37d2763aacd44e0a8a2372c563205c934513a289dcb152be49c3345aa326ddeda653ad0bd262b5ca9239bf3d2cad56a0d7ef0cf21520fd6f93eb4915d168b54bf1cc527d2a58ae93fa02fcb05220a98028ca73fbe8b4dbc7dee3c6ac8b7ae0b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b182 : Impossible (0x200a000100800202000000000000000000, 0x22a2622a0020002000000000000000) :=
  k 6 8 13 0x2a6df1534b48977df3bbffab949fd44fdb4b9aa5cb4add6eb5671923f81dd6a56890a34db7ce5279a7ab15df301bcdc964f6fba1b25eabaa3bbd8137aec73b7009e0f0ae4b42bcf3a600d0481c0b01b74a37adb3cdc12a911cf331a076cb108c2bddee96b2c84ab7dc2ddedebb19a54f273a6aaeb75c302abbaf9695d25ef6e02a56aae43dfadb835180d599f334b2d76c12e01215e2af9cf37502fac2a6ab53beb2f98bbada3df5efc902685d6d03d77eb6ced92ebce72098aef9cf3755ef0b4cca98173902e8b6988b69823aed90dfa059e795d8f5cb82f8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b183 : Impossible (0x200a000100800002000000000000000000, 0x22a2622a0220002000000000000000) :=
  k 6 9 15 0x116923c71c514761354c47eaa91270bad0b4964dd27c43f860c66e5e4378996a9f85d764cd4bbedcbe18d26da42efb70f9e0c92e457bdecb51681ee7c92c78339f108c070e1f4bba8cd5e7810b04dd027335db8bef6a9f998ad96a0ec9b2d43e39dc6bca11817091bc06e73e18cd83e485580fcb3cf1ee91ef790a5e579a179ce36de5d409c5687e0c16ab397f23289046935a94695b8d53c7bbacf32cbc4a4e4ccd93be67c7a68a44fcc1775c525f022d9341d6d43e7754c9e336eb71d25ef2ae19a24cb74d727f95ee8932dc1ef4db32489ce1291309d5db6ce70f999373027c354ffa500348bb8ebba55a2b87552d17eb7551b54175b5cf105cce7746934d76c0f9e22fd417c5c56030ac53244642a3053be491951b8d36ecdbe0136ac173baab34acd4bb81d4ee7840ea722775e2f7d2d3bd59b4d522efd0be6d973834353c942dab567592da9e5465db1edd1381b7dd4f63f251ef6a035664b27910c3d7bcc9415678bd623919e7caa3f4c9285a5a55c99c67788581513b54202b59e60714b9d79d76f9205d780a501623d9a0595f1703 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b184 : Impossible (0x20000a000100800002000000000000000000, 0x200022a2622a0020002000000000000000) :=
  k 6 9 14 0x2c51ce8c8bf73b9ea6ca0340f227f5a93f36403f173c89d4ee760ad5d5c97abdceff3d5d59a90f9fe51817f93ed8ad4b41baad00f651ad16a9584671798db5163d62a3302f32046341c166b60f56728539473c3b1df2ab36e60b05081e3785ed5828280e038d0749a4d566b6bbf63b35bf4e760620b74d12a5c6acc49a5749238d528de17e2d468aee37555519132505a4700a5ec233a2d06a91ef9b686c260b526e3551e35624d6b74af774c12172b731ad76dcdc2796945a1e67b51782d52407945ea75bd86ac49d6d748f2c7795a433c01b5d28cdd38b4505a10d6038ac33db6afff5058205a138d0381e8494d76b8dc005fab9d76d168585355a4340f03a1253d215dc6789cae7c33bceb38cf12ce14f4af9a0f8bdc9e4499e6d40782d40eddc3223d2e8b0cad218aed5ee5c78d16d36df4e507918556598211e90937e7b93c976e928b56b90dd367b7da26734079a240744f79a2d6388f3205cf82cd2e0723 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b185 : Impossible (0x2000000a000100800002000020000000000000, 0x20200022a2622a0020002000000000000000) :=
  k 6 8 15 0x1505bc74ac556b0429cf75ee6140b49a2cbc917e4805c160a07f3e02560b9cd56ee4821796b5aadd7fb496ab6582f1619a48a17d5607f04aef20a9c2b225d60c373cf960f96901f7415ad64cd06aba50ab00f0e737e62b0a0582c177579bcfd36c856b5dbf40f7efdcc551e734192c5380aad60953f0ce774dcd19b0d52d2353a4288176df1b882ef60b448a8382c1a3ca959a57742a47154bd400f39b2f9f0c459a43856b58d6bb443d70aee9b56e682abedb05dacf058acc068ed61dd63b4800d42dd49be15ad76b3de9815dd2a37ef9cc498279a5116401c3395b9dd59ca2c1a1edf2b8d01d56e903b8de6034ebbadd6237e60bd0500bc324e0723 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b186 : Impossible (0x2000000a000100800002000000002000000000, 0x20200022a2622a0020002020000000000000) :=
  k 6 8 15 0x350ee941cadcc6b748930da14aa6ee81c680d23fd57e58248ff57c33350ae2addf2aaf23de0cd74b55a8955a35ddee72dc0bd69e2977e820ef320178b0e71580d46b662b51be451a8905b981351b24c18ad4635ce44985ee3418ae16ef918235ce64fb2e24e198f341bc4048f757f9f79d2c1487a14f55b955e0f49ce7ef024e59b8939c8d0d7506248af2f3287e2e59f23c445e4e62b2ede4d938ad8a01d0e078351739c580d73dd6082dcd956bd1405e7159a8ab738a8254ba579f162be7c642bce60b7c6ab1e9b9eeb466a35161345c045bbdb3319b9cc27e34899ca8d24b4dc6dd22af7e2c5739a0c6b9c8ed66385a25739d3eeb7cb9e4b559ae979cc4990d91b65b4383c4e3453af6fb1fe8b256cadb2576e09d254e69b97191fc2c69b34eab91bf3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b187 : Impossible (0x2000000a000100800002000000200000000000, 0x20200022a2622a0020002020002000000000) :=
  k 6 8 13 0x156e936ad6ca434d6ad6a9e2dc64317caafe25a603072f11a5e59cc552690de1a562b9cc153f05af154fc2eb6cbf7656521ad1b35db74a97e1ba5c69603466dce12894beeaab54a1716190be12240d6bbce73e4925c983e4c1a1e0d69a87ad7ca87d1754d5ef8b5e647b65238f1948e3caedc25afa22a779babce735ae1da781551696dcc6b7daf574e983e04e479a11e46b5481d0919f16e9038f339c56d92a3cd170de723d9a6b8de6d34038a2aad9594a9c108df9a268b8cd1aaedaed2a70391aaaedd57eed5aed5a73b7ef2a5a7963fb85fbe77a1ab5f0e0916f1f0bf77c8579cf528545cf23c26751a181fd2d7a5893 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b188 : Impossible (0x2000000a000100800002000000000000000000, 0x20200022a2622a0020002020202000000000) :=
  k 6 9 15 0x794545c0d9b27ca555580e19a4dabc1429c1710ed73dd68b9cdf98ed73f2953775201bf11681e85f970cf7aec07c09503c1a0af782de538831e072bb6e97ef453cc66b5416038acf3c79e56bc3e2aa906ce89dd48079ce5f203a105117599ca65b23fc3442c07c14df9d56ab6b72aaf03de6af6cf970023ce6fcde9de6af04d5433038af15d42e29579cdf9b73457ef9dd97941489a0d681c01c568cc068555fe7815ef30c0a5668940dc0a43794185751aa4e82b3c50aebb559de50705a5639baef3cb51aaff05f16ab56b358a03c640efccf287e3f9723429178579cc6bbc851e61bf9552d6a9ba3cad7835db9b6ab1ffda7ebf0c06d06502e79d0da8fc16958ed725aefdd52158ed23f979cc49c2a5143fda3eabd92ab1efa44275b2ed9549d354d93aae28070ded4f343eb44c9381a8d51af4c289b62b01a75c6adf6d35e9236bbedcef6953062b72f06a9db2f5a8d709414d17cbc066f6a31f8a256f4f931588da6a1410d4cdd7d4cbaf94e98b2ab7e723 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b189 : Impossible (0x200000000a000100800002000000000000000000, 0x2020200022a2622a0020002000000000000000) :=
  k 6 9 16 0x3a42faa2f37bee5ce2303c2fdf3982935d629b0e13c973dd617a8eb315da8ab72b573b927b981b90272e1217f56d384c93527536c7025dc8ba433aec3b4c938481fa37870901a038a6a4ea378a75c8979abd0f5ac9408956959d64895dd49a26f215bf21837fbcc51a9455674c074b592208dfbe734666b410a865a74b2e60a9c9bed58a95d564cd07b93124061bbf1463b48ea4c1ee1d79203c752751ba523d2e934bc4d6a83a607ba7e693619a33c5200a9cbbe96936199336e6ab44a73ae0d1e199240cc60360f75c8f06f281cebad133c5d203a96935ceb405a43e2c72b425bbd8b77a9c66c9371c2b50ffd38b4c06ab74879c2dde9366b6ae00d1643c1bc7bf7b4929d365527cbc591f15af5a66b789c603466dcf1c00b4d6ddff4816e3ede99ad923972a39e808218cd5253381d2d20a73aeeb8ff54b9e9990e2df9a2a9cebf29e4bbe2207c5c3391e379e1dd4875a6eeb0cf8bd581ba7574b1e66b785cec1a4ccc685752dd23cbcc320bd2e2c07158135db006681f388340f9c1fdaaad6e35a5e4069770beabc555b83d236598b47e68cdb9a8d03d9784c930bdc6fe64981fcb2eea9fc5d46f4d6e1d3aac0f8371a935b9d461efa4253ee75f88070cdc68ffc0fc5c964805a58cda2d3681f8b91381e0dfcf57c5ce7747ce46d3791b0cf8b7e68306a370d03933051681e75a83a6a404ad1c2055a3ce03f38b8ac66e9294ebf2f160386ed9e53a7cb0dd534cf8b7e6cb6829eeb88c0cd9270391df3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b190 : Impossible (0xa000100800002000000000000000000, 0x202020200022a2622a0020002000000000000000) :=
  k 6 8 14 0x7cd77053bd195deebd5461d353dad562d18e159bad0802b5c787405a471e2d7f5866af567a85e47ce75cc6ba9b63d839df73be4e95d773d65ae6a8532a7a4b58b3d4c647bf9c91c2f4d23ca375b1417f9673028ca175db55a4df39eae10b65510b0de4773b3c8f2f702b41e433d5bc931b990ebb63fb0cda8f3c542ca9d2d51aa37f990eefb4caa5a167a5de74b897bf9da8ca678a0b5e9c821dad1e04e347b89386705f16d91bd550e74a670350e0bab2598f579b9d028a95669348f9cd474a0786f019b9e428a9f25660e73418a6eff8bd0a60e73218d75cf1643ed0beeb5a51a24f3ed3756b52b849049a14db98902baadf6a8daaf38b5a5b0c97abaad10dfccf96048ec7b07baf14bb72e0eefe6a17f33edb22e76b5a2aab33925177fdcd33555a6acc599f3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b191 : Impossible (0x200a000100800000020000000000000000, 0x22a2622a0022002000000000000000) :=
  k 6 9 19 0x84c1701220c12d2e615dad167d177f2cc6bf74ac540e636b815bf2eb8646bb4c17315da1cd17cf8a2e60325220a873bac54c2297315bae969774a251e472eb0adb321f9853bbdcade4ab3179650222c39d2c07e177300b51f720e77983c9207d8d41a5c64afdcab2ee6055768161cc6f61b49204c2f05f98534af140e5dd4e1cbadb22772804a45c8d5980d04b565417914024f535e5417c0026d344277ebd94a8098b20fce86eb24a4b82e0cbbc25586db2f8013c047e5828e60db64c8b26e977c46fe238192c931bded01b7df59d0e489ebe0532e654c36fb05087977b6810818130480d720e66b25f2a66bd169b8c935b6f9a70ab45b9b9405f97492bc8b052522745e0715864fba71972f9ec47d9a9cc6f78b65cbba77fcd88aef982692ca5cd29d6d0bef87c4e64029bf301835b7486340f838089c3eb1f9b8f14bbea42f0270a1df9d8cd603f1cff48b40f8353913baedfa4b257423a48654f1ce9255b9644cb080e07237ac3681ea6888ce569443698bce96e9081605e45744e103d2f0dbc5e281759df7c5bac7a6400604c2b21b4ca9b4c21dbadb4c0b15893051322c15ef1382e2449662074b5afadac7824a9b8c130b56540304bdf250ad5890b370957c881317ca996ec00cd70605c2024473048804a925d9c368b320bcdf9f168a0422488b08170952d007258a5cad6c930381e5cc544ea9e380dc53ac0b2e60a6303f964bc92ee15e20a230533f9773441d321dcd01a62d64b118292fd5704f7422854ef92509ccb980e075984a9e010d02ce9f9066a982c5e0a1f8c65ca592c0645e73 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b192 : Impossible (0x20000a000100800080020000000000000000, 0x200022a2622a0022002000000000000000) :=
  k 6 8 12 0xb7d52b860f23f49162e305a5722ab958ef1340f467cde5639f581f73237af736b05ca89fb9fe4c64b6ff07f2c382e66f5ad72b078ab0cd65759f739503dbefa92e56aff2b55e5639fd663f9aa95ac1489964160bc5d57b7cf9fbdc56a9c73eb95d3febfa519e5dbedebce7abaa04e6ef5fa40bf162af78cd50f7dbeed7eb81df3e5b0f582eaf79cef76ab27d53e7099155aa40f5114b9c6b1c22fac0f21eb75b57f100fe9027c5f53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b193 : Impossible (0x20000a000100800000020000000000000000, 0x200022a2622a00a2002000000000000000) :=
  k 6 9 16 0x855af147ef27d5a53e2737ef8ab7ba5a93be0f498cd6bdc845f561b52f21bbdc96d56ca7dc463bd2e673c1a3fb10e5f3e2df98cd4be97af5af49a0d6a19a2786c9f560bc787322d076a2475a7df12e5f37e709f0b3a65b0e096677cf49fae77f3d36f1486ac8b62f1716f97d5d2e0eca37a1ed224c2b4db2338458fef06da60ec415a404e69b4d9cd0f2f03f5b231f55abaa116cabc5bfd52bce057eb5b647a5df31e70b2238ab8d82e2a5e88bd57d346ff64e2615a0d4691f03f2444a358563cef26a5dcc056b4fd35b6cbba50796446b2307c4c66a2d56673c4b8b5dd3b4d1c89e9d6f8b2598c9dba7e987558eeed7d245d4c8bf8a5de3bc871da73924f4fb44ecced7865fc86f532e64b788634190d43c70bb985a67cc56c2ad11bb735591de615ceb40ae39813bc9141f2386c1f231775792fd709502deb9ce3490ae39f17792283e455e8b5eb8cf1358178eee2c6761ce323b8151b82b9ea372b8e6a368b07a4e98ef1941f96a348bd66098bc891245f1ddd81670d16013750bc8b59c9719cbe8ae1fdfe5efea62c2e7ca1455a222de291349f9ca683e51e6b431a2d9e62feaf25e12a05c64880fb9ddbf4bbfd6f5fcd8a8ef81d31dfcb7e56d22f8b0e77cc6687719a17ad3b50bd76916db9aac8d948be0bc787322fe6e0daae20eefe6df355aa6aba4e978b9f341c21b6c75360fa9b9cc77f94ea6c8167ab5af56ef52a87ce65ce2b4e603 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b194 : Impossible (0x2000000a000100800000020000000000000000, 0x20200022a2622a0022002000000000000000) :=
  k 6 9 16 0x12b2b15c64f9a5c65b32743ef3d204af9045a8d8a9ae3bb05b74952256ea44567cdf9b291d5691ef2d992e45df3267a90115d560c778a0cef306f243aae33a581304b9e28774abf179ea48bdd619cbe327cd2e01112688f9a7fa72f7e701148b22dc64169f30a6035dbbdf53559148f52bdee9548f2355260cd467ca3590dbbc2f8e75dd83c8c0604e4b5da8ba47e48fd29ddc847f563b596464319ab554943ccd53b81eadf8b9447f19aafb68171725864a3b15d5efc7ac072ae41da47c9e556b41eaad31719bbd54aca9b75224bbdba4e7aa75b14fcdeb019f30ce28cdeaca96879ea8fff5487ca8de43def4c0604c46599534d46418166b518168ffc8b9272a3de55af7a3a41b0959263b6af2b06b82c06f6d419154dc2f4435a57a98eebb42907a9d4bd644eeb558ee346ac445aa913d3a50abe21eb37c22c0f5506cbf51b06d78d64cd6b2e62a831666ed70bc0be14435911a546ed31bed7cb229582fd3cb832203c06f0deb01c805c51fd15558edc119f2c0f79d26457cebbb1dc2ff4f9607027c5873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b195 : Impossible (0x200000000a000100800000020000000000000000, 0x2020200022a2622a0022002000000000000000) :=
  k 6 9 15 0x156aad8bf4a8982d9a61156a0df9d2d865572bc5d0e0b488798fedd62f958a7e74b17d3344cad569364e8700fcc76cabf3a663bb4491f45c12c7d0a2f15bd3a5dee877efa462bc9170cd99aedbdfcabf219aedbbd861ce57ef5aa662f92cbc33c5228a19ba5e2e5115978677bba543916a6f245c33d24571b515d1305a158a54e55078bf96e65dbc80755eb354e917740fc181c1819378be95540645f06826392e739c6c91361828244e4980de2f65e2bcb00317c0c99b640a48fdea36830772c3048bad038351c73055abaea44f920e337992e39b05a65b2522719c180c162c8b2e6aa45748b440354c8f140fb5dcda8c4c4398d03c575922e548bedc04eb88f6be546ff92ee4cd5646633ae06aed66e1c238a91e5ce0b75bbd548b8714e1e2fcdc52cdc87c3488b99d361b6412e79cb9c63499b6454b9c174b7390e49eafcdc8b35c381cbb93302d55ce4573da8da3229c935da94b4e97c1b21f9b2fd792116834db4a270e717e66eb44f3370e5338cbf006c0e1ea3308b8c9152bf38e7198045a44ccb980c3698dc1a4d282fb9a5c22e54b8fcd8bd5a20fe0e00d7eeccc86a33e68bca63c1b006680e4b0c81f7924f068f700a324866075b5ceb40e1676d39cc884301da5ce83486b40bc0ef4d19aed03c288e19e3c1388560392f5384ceeb582d244adacc5a107e60351c73c5cee3dd36d2d83dc63343989feb6a8dd6e39be21114689fc3983be6e90bc66b8c4f3d301c560d1e0b13290df9c2f1f24310391813 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b196 : Impossible (0xa000100800000020000000000000000, 0x202020200022a2622a0022002000000000000000) :=
  k 6 9 15 0x634c6c4d16e5dc0705ba930bbdd6a903a517763aa40e5dc59aa6aff5cc12eec754977166ea0dd77b436a0d2b0db23ae777b0a64b64fe53192d1ff97304bbd10df8a54872ee620b4ac325911e992eefee3bac121278674888c723aac104c6a7d5af4038d75df68941a3cab565406a382c59ab3054e0f575397331a63518a38531d730cc4da8c085473222e6c3ce649d23ad16e07abd83b792d7323c28c64b1dc6b06901e9403152a0f49aa716dad666a3039aa9d8b22cb9ad64919a37e9ee0abc0d52b4ab51f93f8b25a4a5cfb6a892dc7195522d851999298c58125ad301e347b4f93838ff62894bbc90d78f1eb5078930ad546f0df926f9ea8907f6f4d2c79da757946b01d5fc4fabab55aac9f8b7c81e8f5acc7aa0f160c1f39c96439562bdbd4c474c0926b694e6f4018b3abdca8ffd5690db3e5000e14f952ae9542bc8eef6aa0716eacf956b3196432191ad83a4695b8b391d4da610bacb39ce4bb5abcb5d03ad8ae06dd71ffa1e8b07a58358fe581e06e0d1ac0f034da816fd26a975b51b06a8d074b51f7228d51b3335eaed2c59165ccf9d13 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b197 : Impossible (0x200a000100800000000000000000000000, 0x22a2622a0022022000000000000000) :=
  k 6 9 15 0xc6ab7fbf156f75f156e9ce2972d7a81bd98d0a78ccd2adcc68536a3e7534bbd8c529dc57f19be6037f325dcaef7a516913aeda8f19d4d3a057c600dc641e746ac52e9b4dc1dd27492ff38de49a29d158e5a8cf9c29dd162b9cf249b6cc4ee4a4a55c577cc329c0262a8b6db855198d10d59f3b1bd6634fbd8e31a14c94960b148d1a40ea33e66366ac6acc06817d1d31803718eb25d58059a5467cc103e980c9334d0719a54157637ad2b45a8b40f3590d05efc66a3a5bdccda7dc29ddfd58f549f4e1e95effa0197385c6f600ee5a8dc6eb81f38dfe886fdea301913bae560fadaaced5afface8a954e051ab75492d51ab7be6037cbdbe8dae5880a70aa9926898ee54e5a9debc670c235b644e44f7a8e368578575927e982aae80dcb53bd78ced7d60f25a0351ab321aa73a67ce1628f8278db77bb54234cd6acc532b27c2b96a37aec72321a04754a754a0023858ef0ddc4a997c068387288379732c048454d46a106dbe7c90278375758e61b50b2f0c88c2b5e69cc1384c0bdc87f2b9462721cef9ce516c9e8595813ba6ea1bd42dd5002e54d6bcc133de182cd2bdea80580e2b9cb5e0013cf9311bde288768379305f260f4ac72bcc729c018aeebbb4b4c03ca9a2d06bbf4ce0b027acf8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b198 : Impossible (0x20000a000100800000000000000000000000, 0x200022a2622a0022022000000000000000) :=
  k 6 9 15 0x466fba0d2247722d6ffb62b1dd9a81ed514c55ae448cadb8773c7320a33e74931a6319beda1b5b7a9c501e3bbfad06d1fe4cd48bc7702519a85e07827a9685cdab82eb3d40cb7323d5786daefb958ed960b5612480930c91695a266bc8d567e913feb78a7ac3214d134943d53a4c731ff90aac3202af0cd0aad2aa63b47fe9c03ba70f00a990d21ef3027ebbde1b8b233543bb74b379ab1df355b60856d21607219c671993ec79fbaacf2698af35d8ef73b9e66f59acad53c44905ab33e723fda940790d4ae7dd06c55f36675b644538e1d203c162f4663520a998d84c6b9c8f734da6e1791ae0c6e1326db2d69a79b04d538a6677cd8b1da634676c348ff578fedc6dd0c6c5734c5543d177c5f6f565dd56d6428c0b991ee69b0deee4df21a5de29aa917d70a51ccd0a63fb3e78b041a4dbbcb00a33321acde7992d51f2783fbbe683c71026089c11381304829167ceaf7eb55c01f75262a0a93d6e0835dbcad6feba5813bdd90f398254bae3903c5627ac7a48fe65aa895c10a762af1ceb31fdd6d2af34edfa452adc2a75385d6a32502a9639f53aac166bd42b8566b40aa9eb321d247681f54a98fef54abd6dc3b1734ea683eb3f277bc33042b59a73d5e1a24e38430274a07bae398ac280c5e27b759daccdd2bde6bb1cacaa738677cf8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b199 : Impossible (0x2000000a000100800000000000200000000000, 0x20200022a2622a0022022000000000000000) :=
  k 6 8 12 0x96e729579c59adabe8e3b6a9c2f1ebcc066b506c700b828544700fce643486bd373dd75370bba6dfb51bbafadb325f168cfd3e5cd6d15dee5b77a0b24cd2b34aeea160f42e2eefab403c243ce6358e4d6a37ceef92ae2c86ca9dc4fa5c7b1624f923db9337834725bc454e4bde64b6cbc9e072aecde85e4f055246e1e88a9d57c91ffb2957629a64921bd7b3349a8564ebd8b09b84e6a9def1caa10c4723 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b200 : Impossible (0x2000000a000100800000000000000000000000, 0x20200022a2622a0022022000200000000000) :=
  k 6 9 16 0x2b2f473e04db17e2d8a9a663515c60b17f56f4f16e2bedeaeab1fde732eea4d2beaf9e679c7fd5e2ce18ca1734f16a2d57aac7f723d57bd9bbd2e9158bd45d98350ffeab9ad36c5e890ad5aa6894566f54e39d5e3fb41a39abe863944b338ae32237a603c9b9df8aebd522e778ae115cf5c0ed943e335445b752aee79cd19c26ab89128a85e731af96af41accd693dc583b47f68acb1589e69c8ca9fab37cee8a75c067713bd3ba10d69acce966bc1adddd23589217a615e2a1f0088e75590ed52fe4d579af9cd140ebce3c16912eb44af7aa2262b1fef5e838ce5ec5e731da452355459242e501603e5e3d1681c0bba41baddee0b51f03d571ceaba078281f698cd92c16b9eeb466d943dbe6ca1eab91f2ce4abe0c36c805dd116f5a8df53a79324a564b406a4d99aa6a99cba44a05a01e2b8c81d8b06dd20c8b24e7721a9ddd31580e39b4debc16af78a89b77ba1a74835a00e12c58d65cdf2954a07fa62979f166b87c55af64d2aad16c775e73922775bab64aba0edf4e52a83a95372db3e5d96c883f4e0eab91cd77cc0681470162951b253afc1940b46708de636db70b5705dacde0cd23385848d20c7abd795911c7385ebe6886b1c468ccb227126e3bacb2553789786f6ddeeaa8aea182d5835a57eb51f7aacfa58b7563ca8fb52bdaa579a68326d9374280aac51a1c7f65ccd7d64bb66a3e2af5f7326dc640e8029aac7048dcfd52b24807563c0496f97ad46ccc1204cddc3ab1654250a20debbe4a84a14418fedf6f5e0a94ca8e36d44814d298b9a623ce68a779e669472405ea4f92f134e9c30eeb853489e4690aaeef6ac1670b15ee86b919f3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b201 : Impossible (0x200000000a000100800000000000000000000000, 0x2020200022a2622a0022022000000000000000) :=
  k 6 9 16 0xd6d4d03cb274c06c11d31985335adccc68843b56eac77cc9389b7dfa8ca4e29d29103245fe70473051fe90526c0e88cd466a41f21cf46815e6af23763c53a5a58e619608cd46e3bad2bd38a6bccc0b53c90940f91a872127e10c75cd569d18d9aec7fa4bba5320a33a68a75fd26314d47e394b519f0d862a04470522c16a37b92382913759ae3fb068cd49e7355aa9ca6424f601953baa861dd7b419a5a4369c314fa348f2bda8eb3a72375b4b62b01a078bcbbc331764aa49117f24bba4d2e432abc1a0340f9c2e715e2ec777e9a5a74f576bdccd39f988b5b351b45b478e6445cd13bcaef9719b9d7866c331a0ede5c6afacc6c17149268b5cf77c7789bc3d207fcc7106898ef35dd6c3d5d5a1a6dce674d47191ca5671e9d3149e33b6e9d3648a950eadf98078e6a3f1b24dd706973158a5332533baeacd6a7baf99b0e730781337dac52e7e921db2872e64df358175b95003e58123667aaa79ace9f0d038e5287faeb8fbce6f4c19a465335267cdd3156fdd2dd71f7e93a11fe729cc36ce66b8af4bd2741cc563bb062f13de5335054e70cdd6c53378ca90084f4d74cf8bbe60ed7e68f5475c181d460922e2a058303a93a50390abd39c5ded3ae6b719865bb9f349a7cc65d6e92a129d7a552643ce63b48f0e71796db9ccd7e9c1f168cf189b5da769072d4e74c06b941fb580df2f5df01be5ea982ab250c8feca99360b11aa432e239b97c92019aa734d2f8b91813 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b202 : Impossible (0xa000100800000000000000000000000, 0x202020200022a2622a0022022000000000000000) :=
  k 6 8 13 0xede3ed7ed04917aac54c0eee95ab518a89cc62d1e379730a70b1e44597db5cfb6ed29356065158b82c6b4aed52f33b091a4b63bdcd8f727623d2dc9162cc924159557c34ccd92c6bfce930905ed76b581d391babed2503bad56ab50e14c7f63955a839a642b9c4d220714f24a67b35f33781c6b7cc531664b626bac16635cee5d8ebe70c57fc8569414df315d439eab61dd64a5c0ca4d4628c94c75cfc6fa4ce4374ed78ee5cd871354e875554a1f8751b155a62a8d1989149e73 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b203 : Impossible (0xa000108100000200000000000000000, 0x22a262aa0000000000000000000000) :=
  k 6 8 13 0x3978f49b47e8d127dcc1b8cda3d0bc82525e2c49bd661d6a0ac8023f8ad6e60a0f59a298da6897f56e6c56a8316a1f59a97ea3368bd6fd58aedcbd4bb74576e8a79bdaf9789eb5b829dc19f573976ea341990da22134cd17127c3de61976f611446d17d5a8d3cf9d72bc06d6536c52509e67efb024f87837b349127c1d9a0eab3535666f7da40ea383b374da4ab1bdd6a13400cf2b351ee25cd47b96750e03e1ba78310250eaaa329a8109c301e7355da12f23d4c1f6bc55982ec9ea58aa9daf5f9403248dfc0e9d1623 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b204 : Impossible (0xa000108040000200000000000000000, 0x22a262ba0000000000000000000000) :=
  k 6 7 12 0x59d2e4a4a633a7275ad1ba34a3f640ca00a72375b5c0d864936bcdd715180c940836ed3c1f162942ce7395219b5401827df8f0e69b5d2bccc873466af32a63357b8100d0bb4e9706795a4d7499711a475e7c5e8dce2d7a374eb4be3edd2e832c9d0c7233541b9dde99aa9d96b2dd2725c8c0623 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b205 : Impossible (0xa000108000000200000000000000000, 0x22a262be0000000000000000000000) :=
  k 6 9 17 0x3ce81fe857c39642b967472341a2d5ae7460879642ba0c8789a0c19beb24f2eebb7c498f7be520c66dd71da5dbce38fbfb24109a1603353aee34449e05d593726e8c420f49a4d2ce93b19afdfd926607e97ecb9e873a61b40f44c7387637aed7b2f4acd265b6c7d943a11d391fe401328e0a07d26593cd0dd6f9214bb186d73d27861b40bb7dd25cf491ffcf2461b4066472ff24ca382a134990d3a61953ec755dd70bb7157aeb3d94380fd4d6c6c3d26b592ad73c9d33c9d238032c99743faa99c28d6201cf93e99c57e90512510572ce9342f92bdd4b219679408899cdd6ec729b0589702c27091f49ed7eb45c6ae6bd12d3301b5f2d53c950bd5b2e73429a0c4bb0d6be2c79da8678f5e67912f9cc55ef0e02841c92f06937124ca3d83a24db7de716b932350f41b65824d42c87c5af3c09350fe3c6fa3e33c7a124da3ca906ecc3686db7ddd603de679438d490eb81066b283d649e846b83ac905e664bae72eb439acc1ce4a9ba4c9b9faa958b74af70ee4a645e21643e2c669371a5ad16c0d5196de2ed3806fb551bb3e9b876219a55c0992b13b392e963bc552648f9eb38f0e78349be0db1fdfd34bb6f306a0d460354e056b59f3a92f8b42c0795ea4162caf52a5d2857ba3af9c7da07e2d066b99b4a0c8e009b759e3c7f663449d116c77123ed1eddcd421f1486b7da43f9f168b48f24d4e79cd0b2cadfc7a1c7ff6963ed2839a65901b7993d67559af24c0131da9cdd6f5759a6e6a45ccbed6095af9dd7843e2f323dc4ba0b260dd1f28f741c7b0d6bd1b9c5ac9ba43e156f46d2748f5e738b46d2748f5e708f684f26e93269663e6830188ecb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b206 : Impossible (0xa000108040002000000000000000000, 0x22a262aa0000200000000000000000) :=
  k 6 8 14 0x50d9566782c9544a4a912eb4ab55bd848c1488f7a53a647f582825c6d8c13f5c52d72979cadb211e64eebdc8d16da9a65fd789005b4cbd93b1c8c946808fbbd02043484cb6c8faf56c695d0cd40fa27bc0e0a56eb40e5b569b091d0d33d5b9664beafd3b1ad7a4d12a793a111327be773559cae1e32a7a201a53668e8753c8deb3a7198c952c619427ab09915db0c953959109915dbb9b3ccf254ec719befaa47d2ef953026f5da48196a5da749ba615e8e9d31b2871a0391253bcdd2c7010c8867cf8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b207 : Impossible (0xa000108000002000000000000000000, 0x22a262ae0000200000000000000000) :=
  k 6 9 16 0x19cefc409022da5b7c9f0c5468ebba87705caf8b3e66bc7023a1e57283e2f5980ed56fe3c2ddc6849835ef4260b9dd6b2b4e6a4e34093ba17b4d5e24d0bd2769d39d24b90d039d742065ef93e96d97aa32d01a8f8bcae86b9136d77d8e1459fa7a358ea9facd54b92deb45b634e337e949ef85b1e56a3bac5307d97d0841c39a15a2516d1f39f5eeb4fbe56b9baa3873018168949b472502cad07490469068002cc1f34267321b4ca3f548c9728d5486b5acab19a4a35b0de3defd5ce393eac960aa8c24e835c68589349a8b47b1bdea954b00521fe032297635acb340e6a9767baf8645928de57ba8d0160350bce6192d07c349b4ca387172a04ba16352339aa357cb8938c927d26bd61c71a2dcee85de9d5798350763e1dd6d926582db21e88693321b6320df28a91fd820d08e982d1c162b8dba28e4b15a0d0b39dad2646739e250874f59c3a4c07737ea9bfad121f1b54b21f17ea3344ba0d14950e2461e8d0242018d659d2ee35786452ecfc35ac79a4d314ab9da056a3eaca61a14a749be4cb6e2a0c0635d66143e575b692c5430e75b40e1dc2b35038b086a1d47d434558168949a04c13e7206682f579484e93c40759a843a635d1689b3ba4cf255a20c6bc5a27488fab1268b4f8640d8c13a3de657951671ad069b7cbe65c995e4b67bcd02bdeb41916434cbefb024c86e92ce6a47f3c067314bde74d09f0d2b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b208 : Impossible (0xa000108000200000000000000000000, 0x22a262aa0002200000000000000000) :=
  k 6 9 17 0x6ad92502586dde44fd37380bbe7caf559bee95fa64665fed1583d2836dd67991a9f546bc6684c36997914a050a87227e4634798674e45caa5721ebd50af7dd2f32d4b75c108f7624af1507cf5bf7a13954efb5a391e932559ac3474b648a7e39668e40c609ea82e05bd68b4b2028705c548665e73e4f70b927ce6a9f30ce7701b52783b7f0048a5519816758259bc2447b7a52178637d552c098aa96a80daf3243d1b0db23c3503c73464875a8721aba322d46f592bde947991a133a733614a980dbe54a80129b4d105495419a997c12458301a73200953c2bd66cff4d9722eb214f489cfd2adccbed6a8de21e70120b7049595a197e163b913abc83b2f26a1c4865c79853a5aeb87fb9d07897daf5981385cbc0e9de1699c25495d220dd68e632d2b8301ed66a2793fc88929fa59be5e1c0daf4c867cdeb3cfde8b69986d3ee434261b612036b74ede41280a52bb6230539a9011df6b4a22d21b97ebe9c2e8c02c06decb48645997c5b67d5b2e3449d1eab7c8970222fab6cc9006dbec33559170cb6816d2e9280691795867534720f5e50347209465b4720947ac8b0413e7978650680a1823783d5b963cc09c96336eb53837d203418d709000bdf6fbc1b7f88f559170c552f75a944b6580f2b766995e191268d7548f5275c1783df43049513b911f301acdc3c2a3cc0bd2dfad86731556057e4992864965a034e69588dd6eab1cc9dfe21b7494c14ef87f75bf5ab339a0aa159a27a81e1bd72209973f54e53745a87525e01e94ee8547b817ce689638f741a25c8b91a1763 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b209 : Impossible (0xa000108000000020000000000000000, 0x22a262aa0202200000000000000000) :=
  k 6 9 16 0xcd0e0278b83d61b42ff7fb1daf7f148faf578aa8e9a4dd54ae2c146fe1bde142bc0ed52bce63b6ef7db016b54c091828774aec6a36afbbd6a4673d245eafbbecb050a1a9d3cef2207ea59ff5ce60495bd604e36872151bd9e85f1f83788e9caeac0d564b39b67a17aa74f3944df6d9efb68ba7355ce78af2442c2af3bbecb7c8ed6618c8b3a6f5827842a378ae2d6b56077922c55db8712bb19f3957bc1244f7fde64f1103cc4c845c8e55dbad60b24cdc4426383e73d194d425be12f7fd78a37e38b0e3344f161a74dbe588e078a576be79179ce1355e183a57970c1d7894b4f8b32dd265ce9a90da45e8e54085dcf23dc89bb2c6c34b2cddcf1ce28490326973177bb9017f49735e6c340bdf2ab1e789220708b7ace68172ef090d08b205c3699f60e97cd14bbe8c79fedb2229f73a69b74645c8e1239cd02e8596429aa2ab5c09bd6646be5c0b9e631a15e8c799a9d728fd908bce6736cba50ca5409d39cce8e9ce1966a15ce8943521c15ce894cbdd8ef98ed43b0dbe6f4c7d5ebc543d8cc9f243863569224deb218130cbd2560f32ef4b26b44a1f34ae863b4a6d575bd39da5eb903556f044ee43398656f75b65f1823d7979cc776659a8cd7a323a79273c73be3c59d0768ed7acc96990cf994dbcd1329a97de739ba70665da649d973fb19ad51a88c2a1850eb7b0ec9c2641d3a5abdc892235a7e4f5df395112b624bcad10c362ea889c6e37bb2191bdbd75b442d72b02d2236672aeb4477ce4653598206fffb44e41dba68348769ce8673d1e93 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b210 : Impossible (0xa000108000000000000000000000000, 0x22a262aa0202220000000000000000) :=
  k 6 9 15 0x32688b3d3bc644f67e560b253911e4d106381cad873bd9f95ea85786131e73819d3c9a2b77955b4db278fde1c8aca6f50f31de81e1dc57c9a822cb69804ed0254605e3c32a26a9e498dc1287316ff26605fd61995439562aecce996d0495659a5a84927c33582077b7efd605d8debac9e629a1caedbcff2ecaace6937e02b4cb9e7d065cd16b02efac2216d39a4cc39e565b4982b57b991d42b45a840e00cb9c0d57160113760f339a3b539b031b80c9aceb29c61b4cccb23c31ac2260a5b5ebeb0e645dd77347fe67c6bbe17c5013258a24d2000c7bcd26802e78b55ac2e21e00f349b07ecb9e33030da60537f5f64af12793f58a68376fd6ea322e479363279b8db17f566372684ee36c565362b7955a0e94f347729b54838db15e578a87f4b0ea4cc71070cf363cfd3155df2cf971ef1b6ff55068065ce36ef704b998e079ce86536cfa3d5256f579355115975d630c13d505f9355aa72b7298b24927869de544e3c51b1c9efb1d8b3cdbad66fe5ea9d5d56b5c6568bbbb2f2d3639dd2d16db2e6356f7a8afd284aac470d39f572c0f2699f14b9e2ab7261d0b363766534abef0b308d060331ab346b4251795a83606828b91ed1305c87d70b871a2006536aaf3642e6e3446c5828fe2e59f2b4dbd5a6dfaf0b3721b831a9b441f32ec0381d2568bb8240e558bb84ed069cfd69321be18db4dfa67b7934b82107ccd6ff5af5d4cd5db88826c3ce7a9ea26e9133214b98881bed8e49e55e91ffb2ddef93639936cc64a57957c8fd6608fe2ac3bfec9d73e65982f6ab5d8c468391e93 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b211 : Impossible (0xa000900040420000000000000000000, 0x22a26aaa0000000000000000000000) :=
  k 6 8 13 0x2d68de034d6d5229b8d726136976faea414fd0cbcae96970326598619662860b2b991ad70431b69eae13b2ac093e6645dbc6cbd1f1ff3cc6b51c2792e64b6b438a65374f4731c974982e4136e2d1e6a362b51abdc06dd3de66b75ca6e8ed4937a59afcdd1973dcacd1ac46b5a6dfa20d461d2f314a0f2bb535cad66a9ca69714e759e60b8d764e87c38dbbcd22e291de9b48acb8a4bbcd16d31cf3fae54d6a9acd52e8dd99e56db7efa4d7366d872e6c8277bb1cea5f9f5c2a5cf31ae1aae034c11634636986354ba9b5cceb92c0b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b212 : Impossible (0xa000900040020000000000000000000, 0x22a26aaa0400000000000000000000) :=
  k 6 9 15 0x16698a4e2e0b56b05b234085cc450d06b334ff5b67526a3599a7d50b9a73b4fdea46364bc20598d3bd49f962ab7a714bd5375a6356b92f1993c0bd9ab7a7149e9664c8fb69d2c9539d2dbbfa8c375b2b54f15a0d2e6929326dbade218d8ad99c678f97a16595ae202d8ac47a38c9776cb1d9be9719bee236c89cc6d32c998d26f88d1a6d4ee635cbef16bb5def430ad2d066371fbe554ec3b266358fa335ae70ad2cc9c8f26af71175d36bdebc4e62a04cde2b45b19be74dec9a6d44b91997ced341e9ae71fa635f141b9719734e754e3247ffbf86a9febc5e5dd39e8d12e48c926666836cbb916f15b437a689bee8931e8db6dd7b541a05b6d32e0be824dee7a8d953d930ac9bacdc16e89b452a9b8cb3a63719c57a1a73d2cd685717252eee75252609a73c5b6b44f75d0689f4b7a66a5dd39ad7892cee9ee4f12ddcf9ded2e457aa74361cd68b4a7bf7cd38bf3369facc99cd09b27ddfc286136ebe2ad193b26c315bf7c5e5df334cf1b1ff17b4d0e2e5cd87a32ca92868d3e398dbee626bc5fb9a1c9799c7e9d30880baa6d935b5df63c5744dd66342a6902d661463940b7d0e1e268f3dd12c33125a271337972799a92977a66b5a24c605e963cf726a21c915c69ee6e90f95a6d1a08e39add79368e63e26eb63f63a7148d4f33331acc6b14c146adf7bcc177b88e14da83cac0997777be2231a4d72eee5709e671c57e5826c7ec7854b04a778af4643 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b213 : Impossible (0xa000900000020000000000000000000, 0x22a26aae0000000000000000000000) :=
  k 6 9 13 0x95aec400e6c8d22d67a3a0df99cd2a3672b0af12c5998bc06fc04da4a6f174e6830af4998d538de04073cc4a040705e22d01c6b52dd4cb9476a84342c8ba4c9f7798d3ecf53b8d73d240634059ae9e1371f12b1c694ce146bd8df9f0c5408d4c98c5659b3d0eeb048b8e63cc1c06c155bd8e273620db68dfa924dc65d6a93354ef67fd7a95aeab86d74654c11bf53a9fac6f042f6a3b58a743d2db2a7d2726ef53e91866353be81e00749778552f248a70b8928fa8e93a4eeb61f2456e8538f31af4b01b74a4f58ee8c1afef20ee099ab36b360b5198d02d92e66947d8775a8d0b0ae6bc51b86638e0499e6ef6ca378e64351b8667be659add2e2b8e74fbadc6c3dc99ebb4697584dbbe39828b40ff4f088b5ef466f932c3363f06547d16bd68dc0ea4c0bcac323bffbd4832a7e93dcad21caca6927f1e66b452f154f42c16a14d68ccd749f3e9a8fad106a340fa5fd60dad03e97a4e558f211df12e00d4b02dd287338e7099254f8e624c6b69b57ba6af41ecd52626aa9315fd68588d73c4d5afeac79e6f4bc98841a5441a54d2e6bd27892a19189d62b3543d29bf33c8d77488f66ddf196e6906b9aeb3bf7897da44d3cd15959e4f3450d38c88d11b958131190ecb74a1cc6a960b4c6a9649b03e338b7799710b16a0f1249fd2d6b24ba6cbd9f5b568cc419d79582ad72dab431a85d684dfb269cdc6a0dd6d9752dd394a5a595301f0fcb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b214 : Impossible (0x2000000a000900040200000000000000000000, 0x22a26aaa0020000000000000000000) :=
  k 6 8 14 0x7aa9196d338aa5a37ad4ab9f34a6736d4cb853d4990144854c1780d00e8608a890a990e469928e089c6843c3d81304c6e9febf907e8ad5bdae5f6bf5c474209e240807f221cad47e76d47e48237be480f851aef911dd76a34e1a5305c2e0a7584de1d33fae1a39cd6c815734a7c9a64577de737dde807207cd12d9151a62b748ce73392a635a53e490c09f246f4afc921f262bd1e964b978d18ddaf4c53f2d4674b64bbacf34789b6baaf23345bb41af86c3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b215 : Impossible (0xa000900040200000000000000000000, 0x2000000022a26aaa0020000000000000000000) :=
  k 6 9 16 0x35a6b42b97761b0d51bab324ba6d51a92f6c13449776180cc6a9d4f31ac32a70a75f1ae7049ce9ea4cd6e5fa4ea608b6190c16a9cb919faf33a54df8b0505a6f0a4351c1389a5c0c813eae835eb86409fd7c98bea3f3923a3312696a4c12099a78f8b8a5c830f47eb4dccba57a5a14cb23b9eb82d4a29e5ce860f577a20d19ffd69177500052cb98cd02ccc9e44c940b8b09d338aef6970b3232cf5208597a66b4d6b1ec9d507f7d582a5341b4b586a5a54b4169737a45659a180cc6c5e8952d12c32a63fde3c102d9b84d31e3a5ee42698f830c867cce6a24e688c683bba6ef43539a6a94c29b0d8e24d9af23a1973f532f911868092e16fbfc94d8a6658473b733f5e960adde380b310795a4d2c98f0b9106990c09d2da5a07c13255260081f04ef6d314985331a94cc698d23dfd3a8032f8cd2a7a5c5659e49860a5dbe752a69659f4a962349a048df2b21e8debcce909ff2bb0dc7c7dd1204e32b3687ccfad66b0e36e893cc2931b9ade2cd6c6599e24467cf4b7a789b543b1f4053d24ae0b549e674a2b2ce17908705ac07720d6004c79e647bda9110603a19739cbd705eb87ed4b32c369ba5c960028609f3c06902d1a6a5813cce2c305925274d31e967cdf6a9f6f8b2a423d22c9519b80caf464332d0681d0681fa9857e480b9d1591fdf6d2de2d86900c81df6dcfd299960bbface69049a0086e1efa4a63bb151ed94473e67342bfa487c58138ca6d4014e6923646817ae66af5a53159546f659eb3afc96600c86a59b3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b216 : Impossible (0xa000901000200000000000000000000, 0x22a26aae0020000000000000000000) :=
  k 6 8 12 0x1d692640b74ec58935cdd04de2f669ad4671ccd63b9ad0bd1998db39ad73d69e2a974660302f2b74be6299add7b34f3778650f14d19c736198d43e31dd0e433cc7762f103c06679ad05a0706607892c635be50e47d252e1961c4d0cf5702663487d60d47d0b4b52e1961e8cb389d6e59a66a4f1215c26c56c59ad09b04c4a930a61362b01e6408eac0f99a81732fe6747bce26b1f2b2c8d321bd60b4a882325414a0dc71962f33ac35ba5e674a2b019a8de613202a3ea4cd40948f590ccbd1b7dcd4f986448358780984d1a3cfdaad77a4184d4ae85fd7137e86f4630c149b65ba426bd683d2ec7c3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b217 : Impossible (0xa000900000200000000000000000000, 0x22a26bae0020000000000000000000) :=
  k 6 9 16 0x378a16cf7580d4aea4e3cab6c9cd9a1910dea7eb5868d7b1fd6b93e08db1e9715b65b9f0db28ca4dde35be48b02f86d27eba6f0ad35cd8a1a589304825ebd3b2d36025efd1ae60f39bdcc12dcee7647b7dba76db7382bd041dad55272b3270f005bbe5643026195ae09018cd7ac12065c265c82d7862f4a673628076331b94040c8dec2be37e261a024f8bc8ff63d1fd63b476cd3a4916a1a1f4024c98ed76e210e4361b6dba6b22a33400f01a26ce6c32759b39b0cbd6db2edc93e33f7b724f0c81665b01e5684435669963ff0399011a21a9645e2f5c12cdc45f3a49936259af7fde15d96bd2f9d7d93626da64e0b31a3f94bd269247b8afef52d1e26870b3c17c4d8526c3d271ccc6e9e8a895223c0beac26c738759053cdc9f1dc09eaee408b35992c46b37e985d71cd8682d644727c737af46ea08d01608d38608de07c3750bf781069f0fab050ca26e7604e16ef42a1b278d7c3eb0cc2f5eaaf88b6ef0274361c73b1da81e137868a050bc3eaf125deb6d1c09aa54bdcb0f73d7ee58759acdceeb3f5dac1ea586586e588c11bd4f22e399963cdb25435cd2a5ecbb9cd2a5ccb7d36c557d726cfac4624db2a0324799cabd3d861953d174f0501997ea6b596e9209e97631ae92072203c668245a9e92071acabcadb36bfcc9b016a973e6f5864cba5bf79ad65a43d2ec6099e19b3c058c6bc9a27525ae3b73234c455365aa5def0c9962379243eef0b1763d2c49f0d2b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b218 : Impossible (0xa000900000080200000000000000000, 0x22a26aaa0220000000000000000000) :=
  k 6 9 15 0x33209b2c2b3397a4d2bd3698d0b22e36d2dfad26a73b4f1d07a41535a4d6ee17917abb752c7217997c06963b5e83949a836e7c311a75f88468d65788d02c468d7e1e56959e4930ada1b7332ddc4f7493ef77da8a4cb8a76a8b6ce34d091b7e8cb04a2d32ce919f0cbb679dcff7119e54b2a613636a6d52c4663c6bbfc5ef6f263988e1cac67a048da8ccbbe543094e36f1fd4faa67a329b97bd72ee9f3a833b8ca1ecb68604c134704d1fe9a733cd1c12cdcbb62b5982352c06135e8728544d1373fa5a3bfa03da89f24c0ac9586e15c6436e71d634c146880aba24068ccaf18ee43f1181321a4c65a34c26bd63ee1daf09b2f8d35266af9eef14ca69504d399e5988dcf254cf3474da5db100330a59d351aa5f8b9e612dcc09a8d33a8d766534cb057fcd4685e14e17a1538ba962a0476277316794d4bd3bae57b927cc6dccf9e9703 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b219 : Impossible (0xa000900000080002000000000000000, 0x22a26aaa0220200000000000000000) :=
  k 6 9 16 0x35a9df3223b2048571dd12894e6d374b2aeeb70ae6bcdb67a90dfe95a797abfa6ad22f11c66cfeafeb57e9762cf36d34028db2f4b52e1c66cbd357b89edaa46953bdcc7d624d0b24ea64099777780711b65c5795f967951b47f214d9edf252981329a53d02653539c5689f4817faf14e78b0d125402e6752e32599add9698b327cd5abb39edf2529d13e27398a47763a7357e8c88452fd2c74e297138ae4e29970143d50aecc52c09ce4a8cde7285a9f99e27c9a1aa15d98a5813b7d9cd614a9cc157925ea8596d766a5da46f423b79ae27c9d56e470564f023a743d593cc8cc52c09f262ba27bcf18efe94e7aa5dd2eeaf38e6a59774cf93c4965d37c9fa85700a581375abdfc808ee719356b52f89f4d29e9964e71588e72cdf02640982ce40929ce414a982bd39eda333c9d001af92847966273a5fee04e2bcad46d123243b66fd34c9e4d938ff5b9af3e9a59d6e5978a49f6ee65bc988ed36a6d42c7255f29a61b9af3fe69b69599e4ed64091799f351b0b2329a5992e89e31b499b7790247af11ff996a5e9703 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b220 : Impossible (0xa000900000080000000000000000000, 0x22a26aaa0220202000000000000000) :=
  k 6 9 15 0x256bd7f3c88553bcab0e68120350b2c827ebe1f97558af9e2a87f9ff58af97f3d39c56890a2ee8cd2bd864addf2b0bf492b1e1e46f04faa17c5828938f0a76a2a9378edcd87fcfcbb543a2786145dd1bf282f51a4182be96958f013c01365b7704f0f262a2442d068922813c1b9ff3b5e02adcc4814fcbb182d0a4bc791920f80f2f096e7c7f531c10b4c8922a13c76e7fce9408c71d0e0378edcc29f96f581304a5e178ae5796eac705caf862cd62b46fe02ac34382781e6fcbbc817bca1c898763aae722adcdc4d365cf95eb606b51b1b50e244cb737aec70fcbd2cf98e7c90a56a08ca1cebb9a05d26af35abd19c57d7e7f0d0994dd24bc14482a0403f2d268dec0b3dcc26b043f1f93779d02f04bb6a37677912e85b0d46ec054080725c0fd2046a05c3c54ac780a1e496963a8c169aef31218c54c1ac928ce98254eebabc43aebbfa525c2a57d2127c5c65b879928887405c0deb954af2156382d02f2582d33a95dcc7032c8deede5639fa46f05a0cfcb9c8de35f8e085ea32c9760005d9925c0e89e29116633c3f2e563992f0253a6edcbbb97c5eccc26a82219cd54f8c9674d26817c404e06f59f3f485e458b3d80a3b8de0f0fcb153546793487710a9c2343182c2c2f781643b3a7c91bf8f8817e594d22e624826c508e18a89c0b01c0d0994d1a0391e534b245e2b31ef31a5a570a8702e2b44e6b95c28d302e09fa1a429b4bb744e2b0196744ee5db91966679f531c642a4b0278b773e7a5c0dd714383f42efe284831af878c520fc0f26a631ac49da81df30213c37aca3a4437ee6066302fcb32d4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b221 : Impossible (0xa000900000800200000000000000000, 0x22a26aaa02a0000000000000000000) :=
  k 6 7 11 0x1c80065ed7201d6864fd2734040f4699424095344439e4df37dba304bd7d0038191ec72ecb4f52065363bc163983c15531cfdeec5a63919a94846b52906ecd13045aa2e1372ba9c0c0633b74a2512ecc06e94480ef9a96e350f6943807a70dd70a0334bc06a264bc4b33ebb8d018d769d015cd69b78bd0e4a05ad46f240417e26a3429f266f82f437a6a37c8b7d0d1c0f4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b222 : Impossible (0xa000900000800000000000000000000, 0x22a26aaa02a0200000000000000000) :=
  k 6 9 14 0x2d35dcbbda4c69f3d3debbca1335c097c248b2db57e51e61da8442fcb81b6fbeaf215e098ff428a4ee6faf9734b79f3d2ec769bdba5ded8ac160fc7e609f89f0d92ea2bb98d8e2dec3822cd13fe57b4b02e744ed23b815e915e9657f9bcced25cdeb3e7791dfd056e0c772eeb5823b877b94e098ef6f305dd97bfe277cef34208635c18d01c1d6b7a78a6356a2f03c0c92e3cb4e665d66a80a50570f178a8cdf2a9c0ed7a9048af2d09a96eb58876a77e3cd6eb5047047e9b58e173072bf4c83cdfa8041a79a1b0f79badaa7d7600046eb61cab4fde9c2e7f4f86826c11ed069774e6038ae150eb952793e9826597bd3a1b45e86fd60961d8ee9c0dd6a9156c65952ee356f8e65cee6d9ed24356a3bfd65cfd2498bb15635a55cd6d8ef9a738afd7af7087c7774a772ca1735d5615ded9a82e3ff95ab59574931cdb8244e65b7d25cde969fbd81263b89139d8ee9da42bfae57ad9386c78ae559dc69ceab3ce2a77019ad9ade80bc13b81c129dd8bb1c57e5de4185321ae440cb3e40b04c06c1d498ffe82aa978aeb31901b320f19f2deb1ce2a401da62999c1e33e5996f4d57ef5bc9615bba0e19379064a4cb9dabd277f573f9ee3606b595742f9bc1449e5fa8d0163fdea0704fd7cff5764dfebe590d2af8081a7381b15a93b1e97a3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b223 : Impossible (0xa000900000000000000000000000000, 0x22a26aaa0aa0000000000000000000) :=
  k 6 8 13 0x7a828f78afe69720f6a3cdd78b9720f191e6f581305f3cc6d13d5cbbd7033e63364f12f359b46f69adc32fd570fcbb3e93c735051ac2b1e68b49609c2f16336898cdc52a71fc4cb8f5b2dcac3bd732c1498d9ee02e568cd46f1c0a4acbf279375f73ca1aec703d19ae5e08de45828566bd352f421ac2f9ac72a35c9b6616686b39ae419dc131cc959eef04fb9972a05b8d96a9727f99377fba95d3bda23b5e389009b9b33f56e7f7d19cd51b6926daf3fef0a5eeb578e33e683819b3057cddf14178280e6b35b3dd7f3d46b2d41e97ea634c6bd72b4630de4a378eeec641d366830ad2b45b4a37a0d2ad448040b62f49a83b3f0fcbf5ebc2bb2c16ce8a8016da831acd40fcad2b051279645833 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b224 : Impossible (0xa000100100020000000000000000000, 0x22aa6aaa0000000000000000000000) :=
  k 6 9 13 0x2b47bda4bc42b14f59a278f6311baef329d447e5aa515a87b6a91ef8d3040f0efbcd73040781c154795b2eb7657a60cd5edb7d896d120cc4615b2ae4b3582670c128ae0f3799abfbb38e23f2c55bb8aa1c46edf06834e691ec1f238d6e9cc06f0739e6c8b25351bc176b2ac4681e8713b5615f134483b92a7adc47eb14e06bc71af2bcb85af85af44e3ede986da66d347b80400cd66158a8374481e1cca3e19721e6c36926a05dde27330db4cd39917558ad9cfb83978172da9ce87b9e39e7d4b72831192b9196862b5af118562b4f3ea35399166cd730a8e294b4a886957338a166c54c3545173c99bcd98e6d7e6df998d74345b5226adc416ebade68c0161b580aa9f6b1553870c61378e1cbde9b1ab1aeb6ed07702c999a95eca0581fc80badeb681edcd46ca23e2e154f1e57acd03a0e1bb365bc71385654d6890575b7bb15d82d1c09ccd32c39d8f4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b225 : Impossible (0xa000100010020000000000000000000, 0x22aa6aba0000000000000000000000) :=
  k 6 9 15 0x3ce2345abeca334c1e4356b02d72b7ae60bc469ab38c9e666e6bacc26a164cd5207f0b1d256f9cd1f79faadee5cada3a260f5a2668956755cad2ae2a79852d5ad7495bca9c4f33696adcbe491c556f32b18d3ccb2fde43aae2b7676b89faec41ee366ba2db115f176ac2ce2bb252259dcaef5c8df25e901f582d8e72d7e2acd96c6e5c1649d359a60953e2f79a271f3d70db34a14ceabf5a67abd37565c214d9a0526b7a6d942533fae46d338b65448d73976fc3b18d37e73902fd91a52cf312d120c103c9489dab5744fb4e6813e3df6f1008b5a249489dd76fbde788116769946b5ae150f6aede56c96d5bae345a1705daab7b175aed6394f5f9bce468f7c0bbf14be2dcbada3479816488ba0d12e9a6e05e4b44eb36ac16e81414bb7adf8b0e755e4d43d4ecb2435b64c29d9595e98d6acdb68de4cce6f16034978f1aeeac634c2bc5ada336ab0181f194dad3759d6d11dc176b430598e3759816e36321ce9317b3321aace2d6647b6ad13141dc15aa8a15c6ccf9466b8f599e6c8bb5316b04f69126dc576aab61c1e4a67448d634db6e296469b9eb35ad72f790d92e0f5c8d35aec8e4a3f2575a9db68d2ea086b766b9858a5d604e38533cf3246751c299f07b6d5ac0ba2feb51aede66c971a70b05f1d16c91e6696bf1ad7c1605c2c2913853a71dd76305fb81319eac7bdde32789efef4cff2a78592f4586dfa07092581763bdaddf46b3e2f4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b226 : Impossible (0xa000100000020000000000000000000, 0x22aa6abb0000000000000000000000) :=
  k 6 9 16 0x16a59e3fea9bc28d711637e6e90dba37c985a1530ac66f678a4f19a05c560b37adbc345b4dde9140b079b30e69cdd64f1049d663362f0e679b75aeb7468a51f19a57a28118d99a2b872715a6d457064cd9a1645a2a2d8c085214b454139ae97c7ed6334c15226c97dcdd23319b4475a0d86134ef43d1e359e6c0d72ae184dfae571c5a1e79d231bd72cf1f4cdb2c055d9f28cd7184de1a17637e60a9b46905c319bb5ba837cbc46f0d3982f1e65e7257b819acce2b42dd75be9f4b22eb6bdfc790d73dd7b97bcc6960aa7fe5ef03d07b59ad1e35b6409b2040cf729b4af4619016f5e570350f14b4d8ddbf0ed72f75119275c22aa40bcae2b4dba5a1603f2c1628d485497ee1407c532b058a337d2ef28b6c69779b5b5b3ddef4b01dac674bcb051a5015a16b5be46f4382d46f240250e37ca8822ede6f65d4ec30e6db7e90bf04253dadabf286b566196389d0eeb95966c9cfb9a8dbab1d19929106bd2ec7758ad5742b1aafc7398fcdb28a15a16a39ca07ee6dd13e4438a75ddc2fb4fa7373c9b7218bb0c9963596d4e5adeeed799bf77ae4b14bdc61094cd72eb5076a159b3567e3481b06f3c98c99a26c9b3c0461b50964422b3cf961b5b3f5b65468785609bbee7f55de3ae50ae7b59fe1b8ed6d506d5fd6fce1b276550c916c52f3c31ae1488e2ebd2ec634ed354ca2701bac5e87f975b5d6eb2290b0af92f922e0455d789cdeb9240f6adb245db2059570a0edde3d72ae9661ec34de58d39a0df3392a45397c98a1a685bf3b480b50085e5def41699ae40ac6fcc950f0af4be2e6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b227 : Impossible (0x2000a000100000002000000000000000000, 0x22aa6aaa0020000000000000000000) :=
  k 6 8 13 0x12a0b40e07ae648d971873f570041dbadd0ef5b651b9158d87c351b99f9940758906bf2e92bdf13c5cd5e9ccdc69d2c78921af78cef172041a68585374f317bdabac56859ae8c320a05e2b40f59adaa16e98bd0328d6bcc0ac6a5ca9a9a9d654e55e9cde7243351a1158dc74902c16d4deef8371a03b39032cf9c0c32eb879cd56974b54433e77b673c5cd78bbd7a2f76cb7410cd6d60e43b055eefccf345e2bb18537543c76a1c03b3042bd6735ce5e8268d58d4f959c86d02ccbd66ea1c1a353501bb374a80243892068a87808a35a2bded59167cd2b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b228 : Impossible (0x2000a000100000000000000000000000000, 0x22aa6aaa0022000000000000000000) :=
  k 6 9 14 0x1c85fe4cb75845e4d2ec60a815dd6e68732ec6294a99f381c2610386ee33a903a50138dbfcc2b8487f081c099e4cb817fe70352c36d9fe7cd4e4cbf0315a3dc72bcf9383d66e91e1f345175546eabac126f5aac289079de5e9c25ebeb3f5326b1eb84c07a1f3d194c86f0dd1deeeb6d8d4c1ebc12f15393258c09ce40be8ff9a97a5fa416c726b0da35ea9174bf3dd6f972ae7932e929dc838e6bc182d843bc674b9afab171e7f266bf27548e00dd50f0e06d8ae93a582086493665d240e800b2a04d10e3818676f33dc473750da278ac26b0aa2182e9735af304576a50f80734e6af08b649b85aac099cd09acccd327bdfa79ac26a163bb5cdce65a84d03fb7a76b37ba8171af038db15336bb390d733469dceef265ce6d76c19bdcbd4c0119e5af3cb8c69fd6aa8dc6987631ccad5ef37b570f94d20e18190c29de602a8978e0137bce6ba8100d541489e02a684d55efe1b8c857ad09d3334e9e992362aa6d337ac7765b752bcd96bde43d4260321d66181a2e171ab5b209b03758e725bac7793f5f7cb07428e017d6acec6a5bf3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b229 : Impossible (0x80a000100000000000000000000000000, 0x2000022aa6aaa0020000000000000000000) :=
  k 6 9 14 0x768a40f7ad96c5e34fcfc4eb1b2c347434e07797581dd64a606b85e0b0302eca84d2b3cc1f166bb583cd0d77da77c1e69eb018e617640eeb7dadc1db4376e1366b4531a566ccf31c9a39a547640f468be78a85167687c93e7359654bc967cce6509ead7cdbfee77d7631a71b48f8dcb3f9eda05fd76325048d2e763b469f58ed618eec26dcfc0bb6d4e7f9056afeb4561d0c17cf2da341e78c5206a58edbe2aa9fb515d009b9466e8409a6c14f517341a73cced05e219f37ac06f9851ee058242b81167e919809ac26c1d4eeceeb7e6799bec8f347c0dd66f35a3e067cd49969036517b16a05c56c7e7c166ac7f3e6b72a7653bc0b31037ac072a05e79e7cf7e2f7c135a0d0384d5e619364568922dd903bad52378d14f250223a1c0bbd6aa05c6b9158c142f43aa99739b0459978c3027f3c543eb336695833 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b230 : Impossible (0xa000100000000000000000000000000, 0x2080022aa6aaa0020000000000000000000) :=
  k 6 9 15 0xc48fa465d6a36997c49b06f5ad36d1257e479aa9b31a6d91bebbe832eaa074a849b31a643b54bed5c40f4033a267340fe26a40be8d67eadc839b309bd91a0eef2bea4d9bf3065e7d6383ce0028f016078b1ccd8030536256437aef23c8179abd54c9de6af32416aaa77ad554e34c061b52b0c9970491debfc91cd9758247538d37e684cb696d7a018650975ea5688065ebc51ef03147bc001a511d09a96aa19710752de8c819e2450019a4aa0c5af46398013717bc7690c7760a45e0296030522e3dfa6e80182063b5f83bffe4d775e656b957a6234ffba910d21a566cd96dae8c26e2f584d7a01828d2d66cf11ae0bd66dc86aa07bde0cc99d0f523784d7a64407b55bde8689586d0a8035d540f7ac87a955c3af085d7a35ca1006f0c6a6fdca2f0e08128455b2f9405bd6034c9cd02177dc88e073913c1f487982d2caf39acd42baf79bc168f32276ba78f203b3badf99a8177ee026f8c852f74c81743b9e54c9dd62a04341378e05754346bfad06ddee70e28dd717e3902cac36b8b2714c070305151a63405de907251bc0b8572b4f975c8b4ac198a8ac72cb816bc7425a817e794d050ac79aaaac5779acc0c99de519c700f34c9e0780df2caef3000f55cac8684deb55a3f1c962b94da14353343da7437ebe18d62a5378e4342634c070a374241c790ac1fb8f7227a9b0e8d793c26c9ebce06eceeb8c8d0f76cc0d46016350305af4daf4c559bc569b6cfd004418335ac36ad06f0bf15b9aa8520c14140b8565b5ef0418ca04c69c0cd8436da078add0d3652a1ae2addddbad635e9695a9763 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b231 : Impossible (0x8002008000100800280000000000000000000, 0x222a262220000000000000000000000) :=
  k 6 8 15 0x4ba668eb2a87f972b3fd67b472d58285157c5b4d103940d45465b3565b35aa7f394c08ab0ac36cd31014ab4545c273555b1c9d7e49174a6e5af361be46a208b95196da6a57f2a1b4d4afe454d99e16337ca6bc7002548128da6d6d9bc95698569366fa1b4d2a6ecfd215ea5425c20ad0644dd225d96957ea5a4d1d345a04a36af060afb8f6f16a90251ae51ca7bf1b853aae9d7b13d9b990db1f5c21c318a05c4616a5ae7e94644e1473e291cfbd675d16e3751b57490a2a65702ca2ac07881f0fe004a9025192b1269d9cad5e02158b85f92732aeebac992d93e594d3a6e912653dfa066a86a36ad2b9ccd32d2a0fe7e99a666ca55d2888ef2b419fa88bade7e4e860d2579cad0673947cba73de7544adb2446ca25ca4bb1b2e0f1c6f8f935eed455e32a723 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b232 : Impossible (0x2008000100800280000000000000000000, 0x800000222a262220000000000000000000000) :=
  k 6 9 17 0x628be5c042f0d2bc500e58916ca7788f2aeb5ce30ce552b91e643b827c771d8b9720e695827c03734e372607304b9ebde6bbad1ee1a66b4439c8fc68b09686d95466e465a2c43ad72ca75a8c9992d9c9d74cdb29cfce3ff6b50c3c2c9595483994d056a801cd2b5cf8cc8b783ce89b92dae751b2cc6d32d126e75b13b5a2b7d996f8c4d284cd4785dad9be069d62926fd4c52c36b994d9ab18b334bb116ac894ceeb14aa6843049a2d27cf51b5a396c94bce87363ae28c7205ccb918dee939b5d895ba7bbbb012947535dd7f93be9bb2d06ec3cccd129575cf0b0a763b359a33d1723ad44395792a6292af0a54408cd29bb39caa9f3f247c9c942530e739261df63d51b5629867d424d904d33334a2d226bcd948ffcfde75e3fce5783baf16a81de66b17149d351e76ad2b05500b978134707eb506b3311928afc2f41a5594fbe7eb4988a8aadf57ad5174e5813cca881b7ccf9873256ac06294ef0725bad56dbed72755189649e3d4752592fd1d5d623853ac779e1fc106b5eab536d0d06a322c5387c9e3951b96e9eae3953f33653a6ca55d952b258678af79aaa473ebc66cb3571b95b60e8bde69abc9f8e46f5b25291c93967eb0f0e60359351ff2c06c928c48390bc1d3cd0732a55b23aed8e593f7c264b918e439b97bcd93343bf1201f761ed45454d06c9e49127270e4336da57af70ae940351501623d586ec93ad152ba495e05916e9f5ebe69ab1caf700e7a80e62352f2a128e4eb922664364a0b858e7239c85f0abc7dc2360b4ac940b2afc6c900a99eec4e14aa3b88d9bca9799d3f4af79bc140e1cdcbcaf8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b233 : Impossible (0x200000a008000100800200000000000000000000, 0x222a262220080000000000000000000) :=
  k 6 7 11 0x6244fc5f003b3e12361873e772d06e833beee06b9f27f8c2e460a549e0c93ea049bc9f85c24722006e7d8cabacb100385ce17081e4b9562933926f2032cda2fadd26298fad8ba52a78a15c538cfa8aca8062314b53f191305936fbca6cc9f2411b644fe18927dc76c71ed5667b5a96fbb193354ab7fa32dab (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b234 : Impossible (0xa008000100800200000000000000000000, 0x200000000222a262220080000000000000000000) :=
  k 6 9 16 0xf9cbeef5c93746e4b49bd320b85a4dd47858e403911654162e5dccaec7a661777b45ab9c63eec4b57d669b1cd34a3aa289d8b40026ba52b366993cc69cd2a771a2a0eb4abbdd2d63d04d74a4f31c74f0cceaef694889e4ed523529778c60382eb2e3550f30207fe8334fe4c60399b8c73e66a2dc6659fc02334e5735dd68ba7accd1172a9a6942cbef6b9aadd3d33bbde1614c1377ae45be160eb706b6c8f0b467c9a7aacb70b54e9f07b5c7ddeb37a6ca9409bad524b4999ed52c0baa45b8fef0b84e578da3f89998ef9e39b72b953466f2ae2ce4ef916f85a337e1eeba734e64737cf078ca9c8d1ba449647c09459e170cde6301cd314dde4b70b62623b5660962e9484d395cd777b2e531785af4a705c280015008ab45be8d720431ebe089164fe0d58ffcc81311b1708a4c84f8fb41c2295398f1957329ae69a255d29c8f122de17a0b188d28325a55cd4d304a53a5ac4f0b6a64b8dc5bd87392c9ec935957d551a2cff692b4d82f19bee16f622b4519d8dd17c9542ce88c576091ef8270604f59a8d2ae8b54c8fa15db8233e6037dea394d4ec45eeb27048af4462ccf9a0d0222e337dd0a5e7cf59b1779548b7c6688b70bfc8f9a2224ac7d48934d90a9e12d096eb098735bab013827ebcf85c365d78e704b9c2b82d8b04d6d2af1415f9095b9e4a1c65166bd77e484b242cf19d851a1bb91a59f3e62301bd387c65111ceeb758a8b2162fa91aafcd688885c70c2af0b04172c96dde03fac172369377b6188c186f0364f2a81b3595381b05f58de29c7e391e8c4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b235 : Impossible (0x2008010100800201000000000000000000, 0x800222a262220080000000000000000000) :=
  k 6 9 15 0x4378ecb344dde946e93a32748d28e4b4489314ad79a859ef893d9b27a8d9bf4fe7929875e170b0dc6fc28e639438e5c4f6c72a3d9b4c518592dd4df1ca5a07c2e4b126f372c95cfada7caa1a804a7393c871060139ce56bd52c80019b8c1a1e6dfbeef74ae67b6740ef392ca98d3a1b878e5479b7af24af2cbfd0039759e1fa46b92fd267d01beb351f26d54e1c9325fa3a15f4c96e3baeb6dbe71404988e1004bc7149f74ee870185c3364fac2b96170a4b50e027b754519964a873ee75cd385af014322c5264ea7973dcec3861bf57a3f4cd218cb436e3761b8d8badb1dc94f9b2d93dc69349869c2ccba0ab47343f26b90ef34b992c6b018e44f1f733cf23df71aad71ae371ae755a23cedff365a0786e358339ce15e7469ab87ab853ee3364f1ac07896a2f09692d5cd795b8dc946bd19f371bfdd9689610358339ad268e5a9efc21c8d6c99d05e7932a7e3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b236 : Impossible (0x2008080100800201000000000000000000, 0x800223a262220080000000000000000000) :=
  k 6 9 14 0x11a0accaae0cd0e365f232542570aca982f845efa6129734a76a04a7f9140b346c8d405c301b2b24c6ab3be6d465a072eeb922deb056e350d3418299e74a3c3decae732454634e6b05148a44f75e57801a05b8d103c89a27de0fd0c90226789fadef4408dbfde34ccbeac130782519b9e12aeb93af46fd782f0bb56ac53047b46bfd77ddae46be180dd0f792d83c9999e05b2c1f8a44fe8a9d0f7e30cbf1d8ec12d408160f578ef3e18993746e7056aead00fedefc503db6f1eca7cdb6f1e15f8d8b6c84d02f2866fd0c9b233759a8fc735a3f4fb826816b91ac26a8f873ce7282efca24d9719b71fd1d500b19aa2ef02e4ddfc5e30adf27455f12831ff9af2699f2715066cd29caff35be2ff0d9b17858cd504b6eff1e10100cf377a9d169b70746b314d33c2c102f13adf8b9adcb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b237 : Impossible (0x2008004100800201000000000000000000, 0x80022ba262220080000000000000000000) :=
  k 6 8 15 0x6c85e55c46af71cda065a81b255c2f71abcb38e6d0033d009f00dc5b6f5a29dd06801be07379033e1c30b95c25c19a0cfc6c5924c6b1f5b4b8f5ad301b253be844cbe207337019b264f120cd1a6178d8b847374dd21334747a37c69f3c53e05385b814067a0cb8709e73a6f5f564346995e026a1c946b95376759acdd31bf9069b6dcafc6166a54a63ade4d56ed9a2a11ba71d8c460346bd9cc81aafa8cb9a537509b7454c28d35ce6435ee9d044b2496eb3e71b4f9ace698cdbacbc178fba1192f15d78f464b34250a7ac00f7e122a2eb9c817160ce6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b238 : Impossible (0x2008000100800201000000000000000000, 0x80022be262220080000000000000000000) :=
  k 6 9 15 0xa516f9058cb4eb4a7399ef9242b82c5327e642b01e674e47d8e49e031ca37cdb259d78bae86db6a1bdce5214d20e7dc6f900f1ceb3ad4e4b82c10afe479a15fc9a42e7713998d1cddcfad20331a763a492d7ad5363bae2a7c9beed19ee895324c9f3963e7b70b8dd99f4e0be2e13c71581a6ae59d785c3e0d2b4e73a775ad4f2b83e172fe2c5209b1d929d39785b8dd2c9b07592c9f842cdd3c3018cd45ae575a3942926e293a755b854e687c85ec58a42906f993ca9b9785a5381a77d57fcf3b4ca72c5ea36250b3ade6a1ea372f0f456ba32595f178b540a469d395ba7eb72eeb9aed9f244e3340f19a07996ca88334a370bcabf25cf41e2a1c499ad56bae48d3e1a5374a53de0a8c0551f1774f950c4adb71f2e0331a735bb30543fa9a50e77e1694fd3058be70235eee24c69c3c93bdcf41e17d5a3a701be13b85e27c16c34b26475b9f85bad2ae85e9dd8b0636d16251cf21b24d062342f020573e4883506bf58a6cd569543dbf5fbbbd593d2634cd41817dd6e325f0f79711254b2f3db7550235b25cfc78415b65ce5dc96e168365b878254f51db7eb7ac0b01913 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b239 : Impossible (0x2008000110800200020000000000000000, 0x800222a262220081000000000000000000) :=
  k 6 7 11 0x8a65f452208d8ff21576547f62107eac36b9a1d99b2d13c22c6678b234fb88d8b95b642a6d3436856ca7dc469cd2b71b079d3f2b4c2f4efa04b71ae34fbe1fe34d2f58161cdd6c3058d3ce178240f8cf8defc2b2644e5572236ac06ca2764ab7164275cd34612cdbad139f34ada6c29dec6d35038d018b3a1b4d2a723 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b240 : Impossible (0x20002008000100800200020000000000000000, 0x800222a272220081000000000000000000) :=
  k 6 8 13 0xa9777382b1729a94c12f4e3e2c54a85360be231aaaecceb62e2af427921576694c924966727e242bcd0462a5cdc6d4f92d798d5e7972af92e38513b831a55b16958900d73e5eca2a5588dc6b9f2f759ae94cbc09b0d6bdd681562392f16d578ab7cca94ff685e0a75f515dbf59820f9a73256bc06a9dc9ef822ac5307a2d8eeb47ac89cd32e624037543b136468450905c6237af920d0d54ab8066020a73076eb58b11b8e4b71ba0009723 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b241 : Impossible (0x1000002008000100800200020000000000000000, 0x2000800222a272220081000000000000000000) :=
  k 6 8 12 0x9cf9773ce7cba5176da6af309a6a539cf9771e8d173a5e53d9a327cebcff29dc96a7712ff2bcdc615e2b9ca81387a5770bcd86d0fc995375b6fe90dae3e3fd2550b8e0b6a65dd2cd1c6da05ba95053e9ac5edb9ed0ae942e6bcf0b055e15e95c24a90ae391b1709176cc730da6c161700b0dbc7badd6bce16e9f36a535eeea54f90bd29853c2fd27454706cb60b24683443b91036f5017f3e37aca3674887709a44d29bac8d93fc65427918a70fe49462af16a72c8544ae1cd938b8a54ec81cc2774cc8681e1dc94a3311572349b9463a2265cc3681e6346b45452e64340f501cc9742704b2661b78b16655d8e27704d57d1e295744156adc280bc5cd3d6603 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b242 : Impossible (0x2008000100800200020000000000000000, 0x102000800222a272220081000000000000000000) :=
  k 6 9 16 0x69af360fe471ea8579215b322bb70b4885cde6e2c1f242cf2b7195325b079c9df07f936af2b85c26dc58e903f0999fa8ae565db45af761534ad89bae289cb8ea5deeb1a3536cbb23bb0d0a0569b45265b0e11785aa8b1b31dcd82771d02a48d06297ab5ae72421b2586d22c539799f29b0d24e48468b5d324f5f8cf69edb261305f19ed22634d53e721a51b4529f009a13ba67196661eeb4fbc50508c4ad9828775c9304bc5c2d7325fe70f0e1164a1dc4bc7f95034c942bb11d416a9e8d46911f70a4e7f9fc967dc734c462cc1355f4e55d0bd39957444a88566149a7acdb317c66e833b7532d179475d54050599d05655d107cd39e2daaf0c56c4d72cb6abb71468be77bca36748a45d40b325e1cd3c416d8d4a34a65cc07f994b512bc68218efc7c2d4c4b46e745ce05744b40f6a6d34427736e53459a56c4dd6db8b11440fe2c68d4d10db95a56c586d49bc4f7f013fd3386e8926312b678b5384378f9a70b170d1eb319b97c9090b301c3e773a270883ada1cadb34c060877f395391cf3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b243 : Impossible (0x2008000110800200000000000000000000, 0x800222a262220081020000000000000000) :=
  k 6 9 17 0x7aae7ce79b22ca63cf2cb5af2aca62c46fbdf26599284f37f77dd05aad2cb8cf99920db235cb88704f936ca2f93119133365ad36f99aab716329b724d996a90a39e8741b65fcfe4d96bdfc4834f814da6d519988e199abad361e7fc9b644edde1f26cce870b74d35524469b51f8232c728be4dcb2adf8ca9c8db2e7b65cf619d1091c3fd51b26e362c1354d174ee35935473cab0ae8bc5c1679c6e097dd61160fc2ee6ab72b574e65e330a663499ea35858cf56c7f5b73d78bf1b27d66a46fb788ab61ccd7ae8a87a733a6238cbad13bad75a34e2bada54d1fda34e2faa5b6cab693468234a9c5d66dd6857f3917fc9d18f0674d2a277d27c455c17c97afc48873bac2b12dc69f736e8a2e3b2f15ba9e7dd6c9f9e15cf759532499665f3b8ea9925d6b9e55f9c2b6c850d72e24d2bf2b49a49b2ee5b8d91f8fc9d24c1d1eba4d1a0668e149765daad6745b51f8cb97e31272764d5039b2d3610db18a6ef920cd7af1b8c06b2d06e2a9cfc66590d26f40e98af9fbbb2db3c9624dab11a578b8924d8f8a4b45a6463ced3608d5b90a959f325a65e16835724cfaf880b0e689866bf3b2614bd468d79287e372e17c18e167b10df3c33d9be716665c8e1859209ce9e261866135ea08b9996d590d3532dd501214fbfc5c5f39670b119f3444e67e53ad13f9c2bc6614dc6f9dc6e56dcc172fada0de808b2f5b44e15f8feb22603 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b244 : Impossible (0x2008000100800200000000000000000000, 0x800222a272220081020000000000000000) :=
  k 6 9 18 0x1b6a06230d2a1ffa1df7be4f46eac414ced4a6830dba214aff1b172b7cf359aa576234d71fe6d935dd67b492830f0e68b1f158839b274f95b8f8b5e6d3508f23df2e07106d34ef6261b5ce1b5ce34da6c7036b8e0b450e625c785b165985be39cb177a0d3bdabdc13a3bae6b6a7c9e4f978e0f77c38d8b7da3ffd3ba89742d56897d1a45e161c41cadd1e5e46d041a3779539ae47aa61a6e17aaddf8839f270fc59ad468730da13ba663359334d5f8b1f6f4c1263570b2524f161ce19a0d0afc5a719af4f59bcd0a2b3f375d0d56f058258b8d32e603652eee765fa06f426b29a0ac4c86b8f2689c18098ae6be2fd2c4fcf1236dc8975cd6a9b6c8dc2bfd713df8b77e2c17259732f71b5334bb7fcbd634fcdd6298599ba6b378b75e25ef5e70b05e5e8d566cfd644dc6258af8125577c39653446f1d96b666b6c9536211b56c4dd2cb40879978634d998d62cc6837249f311b56e34adb28c2c1c78ded8135b2e9f1bd7f59138498034bbb8ce8d580dd46bdac1c06f3158489311aac5e35e3d9a6a9dc1824d0b449224c4b4526b568c90e9c37adb22445ad5e863734ccdfae2b1af1cd761daefdde27a5b61fbbc69f884684424f66b9eabb3780f1dac378e6e5c9723157398df239c12e5cd68a7b64b75a09d1b1e85f160904c10d2cb2a7298f92cb8e354f101e8dd711d6c4e46b12ef9ada98aa52ab8cd2a797925cf97b33c52aff9cabae6b14b57561ed6aeac82ff3c95185069973019a91f65bd47bf2accdd47be4485c97934abf2747c969be379bbce69cd723ba763 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b245 : Impossible (0x22008000180000200020000000000000000, 0x222a262a20000000000000000000000) :=
  k 6 8 15 0x1edace1ed579a2ed64acb8da0f97f9b2febaac36b579f095922605a347a36596559f4e5b8ed6dfff574c91a6d34039f84cd234f3d89838512c2fcd1217790e7e32a7895ef80f68aeaad16ab04770b59ea6f59e6ff31ff34a8451a8b2aff5ced22016aa446a7189ee99aab101686b8eb9258289e6984c6a76a9e4f03edfb27b8f5f68f3734d46b7dc8d73d33edbcca627361dbf5cf90ecb7ea36781146ed579913a9ae7a1f01c7f5d8d93248a2c3f3ed512a63cceb648f7c031d183c96e3446f1ee8c0c2bb67ea0522010d5384d81f54973b47bf2e17961cc76b90d62ce158073f3d786d0dbccde82994e16852df61594f57bf29d02afbc563df97cb85afa2819d69b46993fcd564739a2e72f445dcbce1cfebfcea439b501643 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b246 : Impossible (0x22008000180000200000000000000000000, 0x222a262a20000020000000000000000) :=
  k 6 9 14 0x7290eae4b275e7773ce53c7f9cd2004d86aa7350ba3faa7243fac76e1e4ef0b83a98e5046d4e1910b61dad910eaea94429c40e36a0d87fced9dae0ea050e379cd93ecf6ac7fba3ab0cf5fd4c09ead9fab68ba4d9f4435a1f4b64d5e281106843fc90a87f2597d5a73e502e991ef34d5a65d6813e5aefbadb2ecfa342f12d34a3e3fb8593d97f982fabfad3287354e664be0e506f57399a1dae0cb5968339af9b3d39a1604d8614e53d7fe7af55218e407521eb23fb1225b34f0f604e96c932806b6ae581caa1d964f11a661c1e4ceb02a5122a7d5a7365f3f37ac926d892942ef21981c0df3d7634e57552676fb1a0fed55448d42f1f624758e448f2e5e1e8acac38d87c9f3d334ae7cd759818b394f5ef4cd37fd1dbccceb5502c876fd34f97644ddea198733e68b4e68e5c09ed865941bad75a35fd3ad3230c946f39bf99a6eb71f6c341b2d2ca9d0b6ae145b873b2d943686dd3d56210659c4fd62088b339467e342e8b1c8171c8d67b74057c4cd34e216396acd66bcd073c1b53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b247 : Impossible (0x2008000180000220000000000000000000, 0x2000222a262a20000000000000000000000) :=
  k 6 9 15 0x4a48ffa993d39871b6b0c966f0eedb5864b58ba73c182656a046e00c433dac96a9679228e129d051927712a03ce46990efb5ca9dd4b68d980d2272cce57b42cdeb25aca1c04ad1cbc1965af86f6a2cecb55a0947c9a82261c3dad5ed705b289480dad91e0771676592b532dd481af060a35234d98a8240b1a166a5ab3bce1ef9c192e32b9b5f6799f2ed47192e5b5359b3479684eecfa2da8e7670f9acd2edfcba672994e0c86d702b9936b29b47426bd95eb39a1df1354d5c1765c33faf53879ed02f4112cef189a73c1bad9ca1d0bebbbecb75aafb95d1670b15bbcf385f978e179c79a976ce550f1bda9d68bcfcad17382a23cdabe12982b670f3f2b7509a07a23cdab09a079d70c146b649974e79f95e6ed4b1ce5f79a2d966ff2c1b247bc711e025c8c7224f99bfcb06535aacbbaf55d6af009ab75caeafeb35d6a160ad5dbedeb2576ed434e53e793f6d72519b5cbc785acd1aedaa3bac95dbb50d3c1d9a4894f2aa7153aeeb349d28c2d96d773069d73faf56b8cb20ab9d7caa913b66cb226ae19fe77b8e446a9d4c8fc615de7944b659af2bdae17147b8963973e73f5b81cb9fe0eb466fcaf0b4ccd0248949d6cbabf8244aaff04fb9826aff0472d96ff3ad12eafff5b2d5ef39ed1191533bad56ed326c7705d92c9c676fba1bcccd38fb64dbfc4b82d8763 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b248 : Impossible (0x2008800180000200000000000000000000, 0x2000222a262a20020000000000000000000) :=
  k 6 8 14 0x3db8729a9b60e5cd4baafd0d2eea798d61d8cb3e2cf394085c7c19a50fb2cb3ddf8e69f085a278e69054bf19972e63cf1be524f9c9be296acf3399f38570d9f33e32a70e64b9d0cc9c0e470a298526f87b4e64a75d4ef303eb46c7f544a74fac619361824ea06dbfe9865d86fb55ba3948d1664febb1bad60c5c52596bd0bc735e0e36997fbc76c932c0f1b0c862939b54c79a41924b2c4cb215e94c9cd685b967350f7cd57e19a5cf4b58e75c28b759ac3cad89f25103fd5f331b95e0c9c0f16bbe6a142339b672e7390aeee85393bdabf18f352f0b39b835690e169be1e4e629b3ed5cbe4d9ee55ced4cbff7c0e54cfa9ead153ac16480f2ce6c0f2b52c96abf89abfd8dc833559caab4ce3193256334e5752cc99a6b3e695e608f26829d9cd355f28c695e6a5ab3faeeb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b249 : Impossible (0x2808000180000200000000000000000000, 0x20002a2a262a20020000000000000000000) :=
  k 6 9 15 0x22db38a64b0f2773e6aa8d268beaeb275e32b52d1c68b810a7559c24e4ef227e3cac15ab01b4d8003154ff3d67ce032270590d14cded5c2a8a4f0dd9d24b27ce7691c1516f0ec6a5a0d454b450ba49f14b2b22625d67ce4bab70bd9f86eccb27de6f6af0634c26a8d4a1e17e530e76c9fe45e5675287d66e48a6f05e7f58e649876339b8b9af5eec2ce837c8d5d592e1e55fae132f54c3a2c769b076e3ed8e0421ff369b6785ca11ffb84d325bfec6ca4cfeb1cb5e47265861d0f56817852642d17297a852658fabc09cc76c9064699a64b1f757a9506e5f45896c33e6a9ea5d0d2bcd52c33db55f76f5ca8ce475ea7ebc739bbd397ac68640617ab12c158983c3cb85957bdf71a7e079d8c26d64e8c3d6a20e4b57ce469b2957f18f3f221a255d020d01ead62689138d3c0f3366a5e16436b3f5c37211b5381925867f5ca5878cd9556fd78ac3b19e53b9e58644790bcf28af32a703fe6ca35c9ea66611823aaa9d57c763fac56978fdcc950bc230c3a1aab511f0fe4370ff94c0bd26561bbdf93b6dacaf5891334e6ab8ffe4896c33e6885feb65c349f18a46bdd3c77b8814f8d79c0d936419aadb6d0c79a9723 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b250 : Impossible (0x2008000180000200800000000000000000, 0x20802a2a262a20020000000000000000000) :=
  k 6 9 13 0x5354f2e565af501cd954f34f501e1cdeb256a6523970122cce6827cb31a3cf376a59292d7392720e673587859298d6acf25c1aed795c87ba8c399cd61c25c4dbbc16172cb2c9d61ea215cbc0d63cd4b91de718dcd48d4051dac9ca680f0bc99cd1ee6364ee781c9e0bd5ea5cf44ece1f26e9b2ccc3cb803f3f2b156ce1e07cbfcbe4c9db209bed99375a5dc43b0070339b024f29a54e1ea8d63cf570babcdda97aa3922f77c82525c7d7cc2985d8ed9245f32178f7b22581c8cc9b0ec7499bfc956ab036e539e64c36929b14b04f076f631a68c06aca23fe7ab29a5372bb1bd60381aca4381b25d5a2f434f4b378210d4be57658d66f2af329a47b105cc9c0e724c23d89ac7359899c9a2cf2e58e6b32f1c58fcbc2eb2d557c6d0a64735abc28396ac8fd5fcc94961965e0aaf86d72fab19de5d8449cc0366a5d2a91e47bbe66b226135d9d8eebacd26f9a6db226d21c77b2e151af5a234c8e889e153dc6794c88d47638184db3ef967553cc00861952c79c8feb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b251 : Impossible (0x2008000180000200000000000000000000, 0x20802a2a262a20020800000000000000000) :=
  k 6 9 16 0x3da09d3ddff574277b7debec8fecb9574eb0791bad9a5d48d7df336cb5e1405949de28172a69b264024abcd734dbef077236b9e6ed5994decb55e72b7add72aebbfe826c7eeb9577b04bdeeb97b4ef6fb23dde72f7005236df132b99bb567859a53bdbfe183a71c6ea272e41d92178f33ae477cc140e0b85b172c9642b93ba89dd803c5c57023c5f1e163cc125dc0eebb7f0c2fcb0a6c9556bf0f5591ef34db27a1029d617e371bc97ac861f79c3e0795aa8f0abe1f47823c6add60f232e664d97f36fb02ca25040bcacdd8d3d560536a69533ae15ead489f25d9816c9823248fe4cf535dac91722a745bb111ef3b7ab1a226159a4abf25eb76038bd5913cac86ecd90e5b65eaaf3670baed91f60f4525d0d6ce3e2a759a8b86db587398047f39b1cf2b71896c90a5aab3e4a6407e77ae16f35dbabef2e5e51e6f385f8cc982af08b82b9634d92c9566ab8799329b19f4d97e444c69aafe6eb32e3409dd3329a4be585ce6ebd4c8c29fb428d905a8dc67c9461cc4bfc8bebcd5e0321e937f3e062f66ab1e785ce48bdd7c9defe2aa4664e14e8368f7f2c3e06c1e44fc7cb0751bd73902500b006b360c70b365946d7844c6990ca6ea6473971749991ab3d4baf978799385b7fe566db7ff8e73e7824cbb8f29bd669c6e6921be3b7dde6a6b966956e9c71e53f4df186eae7d7312cf35c53b948ac9131a763758579390bdc053c2e328bd63401bad03b6412037ac6903e4b37020ffc10bfdf22b75beecdfd20703d85385266a5c60957f4b8c0f6ebd41cd398966cfeb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b252 : Impossible (0x22008000108000200000000000000000000, 0x222a2e2a20000000000000000000000) :=
  k 6 8 14 0x223dccbea647d67b7947bb10c9b0e950f85faeac86b9fd796517dd8f3a2d93443dd88eceb6f5e47bad96c46ad39f2b5fca77e564dc95af9e70b0bccec6ac9e879ed70d5d3304cf3cdda7785739ed761ed92dab11a63971065bee78e5daad3d263a678c862496833db5b5783ce564685b0ce6a3643ce16eb0ec4df776cd16a2d61478f3624cd74c161ed3b9a7ebc0d62fa55ee78c3d1a9dc1864fadcf95bee25a070707647dcf6b13530e69907c1f70e6936b6b0f150feee74740db8df158f1adcbf1d17d5896d36ab8776a65fbce9ea636d576ae405395c3c18d7bee4ca9efba547aedffaa0a2793317fdfec86e2e47b9e5573998733e643 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b253 : Impossible (0x2008010108000200000000000000000000, 0x2000222a2e2a20000000000000000000000) :=
  k 6 9 16 0xd55361b82fb7929e7d00b02bedfa3354a6be0f1a95eeec751dac17eacd54f834e6734139a2fb22c9225a244cb0b6f839d2d4bdaa4f82daf0b06afebcd3e0863c07c09635cad2b0c16a18f996d74a2787351d0dd3d9d1b50df4aeb653a3dad47a4c999650f4652c343e8b3511a85b1c469f08f4e783349307be247891e7d968ffc8f41e8e66ccdc5d9291f63fbe669a6f3c84933aad39ccd318a87a072ed6a8ca7b74c04ccc9ed76cf538cd154ca847973f19c2b55160d67d93cfb57f33268364fdbd084becce510ac86836af7aeacd717eeb45dccd6398f33523f57af8c03c065f322e06fed39a85873ab19897436526f59c66cb8bb4ef57bad43fab1b9304be5da7af49ca5eb19e9400099edf05cd679ca439ca7472a64da9fd72a240c659ca1053326fb57bb2d22d2939e6d1efe93cc8108c9b8d12066c74401112c77ee0f33593cd70b2c912162464fd243daf5243d2a0489dc85560f72c91c3262a073cf8deb12fae8709e7ce69e7d088bc4896d4e5305d8ff5b529066d350373d6edfdccf3b415d8b8e3edc5d18969cf49d8eb227c10840d7ab573c98f504d66b9ed348b1a94e13ebd114bde45b579bb4e6fb695527921a7cc8bead39bed3e01087d4c328460324b613be243c5dd578bd7faa7742c4b59a19eae4cf1961ebfae9247f1c547bd17ddcc22e2893ebc4b619d3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b254 : Impossible (0x3008000108000200000000000000000000, 0x2000223a2e2a20000000000000000000000) :=
  k 6 8 14 0x997390deadaf650025c9b501993bff873043b89021df6b6a64354e4c59a88d133eadafd26093732f7fff5a258771da5c7669932ee721bd5b56b35efebdafd269935c1b9da9fd673652d4cd64b4988d59bd5e976add9634490d322644b99a737e84ba1a0d1da7ce810c39a38723e16cb73c2512793e645f5673483136ad323dd323deab766fbbececde39d5d2ce2a2afbbc18a9d6d6c4d9245b7dd715d079f3993b2c79db3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b255 : Impossible (0x2000002008000108000200000000000000000000, 0x2100223a2e2a20000000000000000000000) :=
  k 6 9 14 0x75bb41b76814ef0ca8c3b8385b5d0d113d1a2faf6adad264cd974bb2a7782fa5f0f68a6903c24c995f4365ebc79a9c3f47a4f6bb1b2d1265cabbfc1384d1fd78a5aba66eb7198ff13d974bd8f4987ccd204e09e1eeb34793725c66ca97e9304f9827df1814fd69f087d4ce9f0d59a3de8fd6759da2599a43bb7fc136899b2f9c36a8f19d8a1acdf3fa91ee30bf5a95843ddc517a4e52e70e353fac534a3cea4a92759c3eb203d3d2993e51eed342beb007590ae9580d3a3029c2d96a5763b4e74cd9691ff5355f4bc8fe9cfd52febce6b4d0191ee384d10f30a6ebf59a4c01f59ed68b4a57d8ee94c9ea7af84f8143c4adc680d3be2a5e001c1bd3b7d82d48a07f21e3d345327b5d0f52835d8d403acb4db8d9912b068f0a2345d5870f9a4d00d41ca190c13eedb6a815f583ce104f9b2d0ad96b2d21d53eac17664b5a6c93851efed764fb404258bc180deacab448ff43e839896fbb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b256 : Impossible (0x2008000108000200000000000000000000, 0x200002100223a2e2a20000000000000000000000) :=
  k 6 9 16 0x81a740cf9726f5c7dd95e8b97ea5f76ecda69f1a6d0c39baedeeb83b664b43ba9ce68248b6ad94cbf00dad465c9982b2993e18cfebb14724f9750ec3a76b698edca6e330ae537eba513caf767933dad5beedf7a65f159ef63939a094befd17830ec70a659019f6bb66034614f36993af632b1db279d7f2fe3ab34f9c9bd7013e304968d918df7657c23df29d9a64815ec459bd5b560b4a046146081fc3eb0587e998727dd8734afd279f4187010b680938e958f297dded31346cf03a0a3ed0736a67b54ed787117dde8dfbe0699ea2c77a36fb852ef679d2097c9518773b5354a4d72eaf24d13da867ea68351464ceb2e1124cc4f6a7d7d91e413b8dbef5e6bee0e7f4de9ae516ede41473b769458f864b05b786d79bb5d1c99e6dbbf90d23536fb1f6df2f07aa699d0da8fbcdbffd47c99d5eb1beec59b2a77b3891e538fb9899aa10f334d7794b519596df743266f37eb0e693748a9a1d2d0af77b85afa2ca0572ec7708012fab3af53f78a7ea96d8f07635cc29f657bea40bd53f5a695ee85630a76cf53b7f65f77acd9753fce96edffcb661935a6f7f896df657a23cf6b2668b412e7352af6bb1ea752cce94ab7ddd0df7a1cb1447b76b6a664f0b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b257 : Impossible (0x2008000100080200000000000000000000, 0x222a2eaa20000000000000000000000) :=
  k 6 9 19 0x18e6e4ee234b3607dd8ad5fdc14f9c4bd1b57cd6636b04a9e4b606e5ee279d8da92c533c21b46314a9eedcc63ee92a79735555e047c0c37dc3b5c6af07fe478f9ed6e916e6783437865dfcac54eb559efb0864b2eee57c1c6a58974b4be3a51194d72ecb162c32d13aea6d77c1b50ae5e56d4e86c9e038ee11c0fbf2ac4691dab4ae0b550cb562904ead26497458ad8fea8864b72f85e1e0d72d7c0d8263fc428b3caf3769cdd4e90f93ce6c2c0d93c8b3adabe15358fd5aac1664b6c7f04d13a26795a964a618f9a81a7599e499ef930f277e12df704f1c0db7f89e09c2f035af420671c63cea8b14d56ec496ea2a95c0da3ceba66493a821daa9cad8f324d40da6e75a0e76b1e7409bae3b70735a16e5b0e152f2592a9b058b3849a4d3558ed22ccb46a84de0fcad8be4d2d57a26b9572739672b4a327b5e176b250b97e0e172fcddead9e532e8293ccd7831ccf721b0e731c8490d147275e3c1beed185348fedf7a64c58e3044f1fc8cf73270a2cd92c5e576ac2cefbd92c272ceb52f8b65d1b37ed6ca697dded065afe039daeab3adf7a47155a00cdc9dc72fbbc192d5af0a2dc070a4dc59c305a9f71d6a5be50e3475b5e562a9de95f76c99adad2bbadb6826bbf3769a0104266b81a75a2c5dfec860b34040f56e259b705351fdce58b09a75dffc86a5d4d09a0589f15e342690de6654d069f3c6a9605bad8daa584db7f9f34ac86fbb21bc4ac2e54d36e3b4b9cc65a6c5674cd39b6ddada9c2476b649997139d3784d8656e13fa6e6cdaf49873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b258 : Impossible (0x2008000100000200000000000000000000, 0x222a2eaaa0000000000000000000000) :=
  k 6 9 14 0xf9cafdb5cbabc1667b6d51b7b0c1543d64a634c6a9fe9ecdb282eb9de54fa1b63f83f198b354aa6c762dd1822e6d4d59a0df21c8dfe7bd325f3c172f2572fab92b9eace0b166cb496cfaad1ab72e6a9163532cf903e579cbef2e5ab31664360adfe5ce864cc73448f578dd06e37ae5f72e6e35b8f5d7c666b3668e0468b25a3deba70b9b8d2cfd507ffd79b3c6ed9d3977267a4ff6a71d6e33256182f5fa321bd7a67cb2190d3a366a596604d17736353fac46a3e7cd60dc6c1e85d5822ce46d57ebcd984d53bd64f426932a36295185ebfd90c4688d3cf9fe28b47cfc1bd354e5fcbe7b962cdd47ffa7fbcd9e9375b6b42fb7fb21bf590ef3a4166697bed4eb366a5b6d16353e2e06a948d6a779acb73f24d734d65b9f926bd8ec7faa5d0effb0b79a8dbd7d6136a35bf5eb17f9f321dff426f13cd9a6acc0a33e4526a7d6391ffb4d9a743366fbb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b259 : Impossible (0x28080100080200000000000000000000, 0x200222a262220000000000000000000000) :=
  k 6 9 15 0x41ad368b0f667b95e6834d6ab34af01ad4e75e394bd7914f0716b3518a4b3b5b4aa5ff9e3ec69f2c539506c53966d3579934a9a736a6f5dd6a347d9701bc23ed5352c4f948bfc86a97159a70bf5386c5ef5ee446e0c69ee77bdedaa6d4e599739ce270739c155ee9b2da5aa7392ae64a4c7f7992c91fc86f9ca9b2e08a557f24d33ac268208fed89cf7ac0bcc9648f665897935a6e1e59b2c507bf2779b53e4ef208ac52c15e88d1ea4c33e69cc86bae13375e4b30549c566ccb25928fbd706634d2a647f52f410d3e6cb48691ef327c5669cde6dd7acbde7cc868fed49c3375af41dee8c183bd1af75e72f4ea9f25780dd46ce7c854f798cdd3d7bce79895c56db6f68bedb2bdf0293aa7fcf86c5278e5a40cf7f1ae6b8c04bb1a336e97baad018e52b526f5966f309aa7d34a95401cb3c9ee32b993db7fbd6a4c699f3e9a0419dc5934f90367877b10bed877ffd52c897c56fd7af99a9643 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b260 : Impossible (0x28000108080200000000000000000000, 0x20022aa262220000000000000000000000) :=
  k 6 9 16 0x1137ce27d576be13e51e2cc66b514bbcd52f77f5379aa5deb548270b85227162cd9516af059e4f820993cb5fb039af5f166b649aaeb25a64b9162b74e643486caa4f0b3adc62914a9325b258a707f6b8322ce93e7929c9d695ed344cbf514bd8461adb3f50eb01b0c970be3167859ad32ae324e6b5149bd3c4d7279bed2155c33991e61bba50ae41e9d2a91394a2590d18b382fb6e4fece07ea4e993bc6a9649f782c9dd2dcec59ea408e9991ee2cc5324ea69cd26b3775a7c6a00d1466cd39aace49dcf612226725e17b5d7770b9a40b3bcd2adc08b924e16bbe7c82f1c255ba9e3c16625b2d6a0a7c51709eaf02937acab3cbde7dc17bd3843549e244b3ee2321a84797bfc78913c86a9311c30953c86d9d59a73dca9312de6d5c292d56f5c9da95ed314a97b185d27c172668b04705b244f0ab74e7a953f0750962913f560526f59566374f6b9495cf5cc8f383d876cf87d904cbb538a798cd53d868c7795b2e830b227096a325cfba67344ad68b27833b54d8fc993cd1c2539b50896f5a97292195663 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b261 : Impossible (0x28800100080200000000000000000000, 0x20022aa26a220000000000000000000000) :=
  k 6 9 15 0x1678e8360bc2b930cc70ac2732463b1e99096a0d327e301e3e1a9c16a9722c902cb9663549a7ebb0fc7c5e38f882de6e0fa636bd9efe3327c5a2b37440f35a3a9a637c13382c4f31b3dcaf3498f8b32d9d629729da297221996cafa1b5373225d1493559a8a61934c13318e60001acd363d9edecd9231b8e478f289d0680c48ab0ce02bc48cb799f1f4d9b2523c44786a6e382d1b1db429b5df1665c225cce8370bb2d21f0e1c55999294f9543a45c68acd126a798da9a0d3ae38970592d34a9fea4331f1689d1a60b8e4eb31dd6aabdd954b1cb57931cbadd189cf98cd32033aa48ca9c2d2fd2669933acd69df05bcde2ecf14d62cf2b478f0a193d628e2ebb331cf1e241421c4de3a97151ac7722b5732e09ca4f32cd2a7c96c88c5227a2dd59914e56f1e437a649bbf9e6dc88c2bf244291a9f26088e25f248fc5b0cf98265f96cb9e6d94a9b65f691fc6bcf94cbfeb140a6231e63fd665d719fe2e77593f866992e1b9318936a61fa89cc6b9d9974d13390d1706f4ea99640b964b245b23c7cc4f45f238f04775c1f16ca59fc03bf326a34cb9274b3bbcf02f389baa8f1e40f6e8bc60bb8f566659bc0230a60cd2b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b262 : Impossible (0x28000100080200000000000000000000, 0x2002aaa26a220000000000000000000000) :=
  k 6 9 13 0x42cc6a4280f120caa60c528370f64feba0d41b87004392c598a5298e8ab73bc53e714c500deb25a89d705b8df6af75caf791ae0467cdd62b4bf8745d2f77bbf36bdfe33a7383379d52e370afdc718b3cdae73a31913ec84d09bc581f2bd7ca8d7219d7859a8134db0e3cabaf44d4e9375d369d4151683440d799ba7e2c8603c5b17d65069b714d8eef6cce5690df39d6d0a6e9af3148cfde975ea9b8e320c8c9b136d53ba719aa75784df6f973cfbed06ebcd96dae1aea5ea990d2b2ae92d362baa22e179a7ae8b6375a4311d27668b315218ae1399a479a665b8d3cd4911f29b749b63e53af65b667ca79f22dcd1f8549abdc311e1369a79faa0ad12f321a560b66f79b64e970fa205b65b666c925be4e290a74f58af29def4c58d4f8b47cb84bdc8654d72bdfc9542cf30b363b7dc2ee6abc2d57e2fe98a6e9b32580e86c57a225b8361f29082c478c664b0392d82c96ed764f9361b96b960f34d324f58b3d2c33805bee70b8b1cd8fe97e9dd634dc723 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b263 : Impossible (0x28080108000200000000000000000000, 0x200222a2622a0000000000000000000000) :=
  k 6 9 15 0x16593a70ce1ef4c66b0f99926c8736cbf26a4c823a8dc2337c6736cfea1e0072e1aae3dde9a33b5ba7605982ef2c12b15bacb36342f34cf2af30fc7c5ae69614af888f78957e0f34dd7c593b24f8cd28c3342f62f998cd23f9b3018d7b9d1648dd796fcb35c4b62f732dc06d4de6b9d8ff5c32c5c5e10addf84c9d4dd607ba8d82cb7e3c56ebc242ce6e81e0cd9666cd060bad0390ef1387ebe946700d9229e177e1557c483cc8a83058385d5799e2c87994380adaa4e3327bcd935b4063cf52801c114a3993bda53d327c443aa645b64d324d3205e247987d2cb7baec681f7953da6f14b3a0acc9980d34f0527d4d06334172c669ab9734f1335f06a4a024d4eb22be2b351b5270377bd50794301a74adc9bef71e27341a597ae9ca1a910c8b0595bae57c6e76c91f337c644db205e376be7ff8ff1b968cdeb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b264 : Impossible (0x28000108000200000000000000000000, 0x20022aa2622a0000000000000000000000) :=
  k 6 9 16 0x11b399677822bca6e24008f86a92bc8863c1a3cde11e0d9ee7c97753ac495906cb2e608f773d955b9a699d8dd4eb02d33b79376eed475a9952c8bc1aa56424fc655a6511eea5f5231dc4959ecd052c8b44aacb7198d3257a28f71266b5c7c319b2dd5365e48365a459cd22ee731839ca21ee6b4c38f86437ae720754d176c94ca59ba03272941b3413c2d12f39e8e16895ad52e8888ce72ce12fb5076c83e570f64f5a7384c1e37b9e9931993019a4c4a74729cce6686a41232688974bd39bd69952cc89fa384d92927382c79da8a441d7ee62462532be0c76dbc6c8d6b9e25d2b12da7899425e98defb71b2ce68335b674bc49c16432ac115123337bdb2d984853b1dca8577afd78b5266195bbc354141552c49897634afceecaddd1449897a3c71faf1ea68bea95d9115334ca28f3225278a69acd459509712cc9f562a5de4b5263c1a6782edbaa4768ffeeb526f360fce5d4b3a50afa9aaeef85d4b1675c5a7306ca57cfc004af162369a000bddfe9623a7ae2d49fe4c64371b0e944f4a81af790d26e35a37dbb575ed53bd9765b34db7def4180d17212e246b059ad5e23c1a98a6e734999178590df387a54248f7421345d93e64a08868a5e834d48b4785a96c953f32ecd7345f0c79a0d13aa7c1970900435bb896e598d21a25c4bc22ac86f134d4185913eac130b84c67e404a1c8936cb7d39902bd06a705de6148b9593c89aa48f93f2bc2c32fb6f285bd375b2a15c86c3b1a64f552e437af8b718b3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b265 : Impossible (0x28080100800200000000000000000000, 0x200222a26a2a0000000000000000000000) :=
  k 6 9 15 0xd52ae8b9c298bc49b74180848178478fd1dad5f856ae4258a49bc5e3469f08cf8b69b5788918339541bc7b962dcb259a668378f73c59e4ec93f1345bdac8f998cd4447190ac66d5373deb0180d7bc0e836afd3c8f08c69a459a1ef589367c5a0e8b6ce8c3d9bb4d2cd2be71196798f5f466a6547cd48dc6b4dd1dd7558e632158978b8a21cfb278815534ac145bc645bdf6c93f194bd72dcfc9ccc26b9eef923af8c09eb01f57db453236c85f57bcdd3d50008db2d5fc68cd105ef0ac92f7daec69927c6bd00d07970bb475367170b2331925005ef379295b8c96c8e6f43518f9a2fc04d02deb01b9714c7322af639e5e8673ad06634cd404d723e90daa009a67cd96957a1c6d0becbb2d01f92731db3423e9f709d83321e8fe41bc79920daac8f6a37c8d3446e4d35abf8e69e8c59c6d4ef23680e78273de64347f1f30623c05507e5d5255b849f65af580cb98acd127f36d913b8d156c4680d1549182916434192c86b105734dcf5988d35dee3ff1cb82c91fc2b4e60cb2754e4b8d19b3c1bad63a0d7a7aa49fa8d4dd4864c9bad051bbbb0d922b75f9e590188dd1d73aae15d7c7c00a95b3c00aa9d46e96ab9b31a68364f89c9d9aef3cfaa546e720cd3ce6a99b3e2ef3a3126ac902f0e580cd7cbde7f96ee800e6be58566bc7f3f41a6bbd5ed96ee95141a603f07ce186eba2e00f8c0aa9bd643 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b266 : Impossible (0x80028000100800200000000000000000000, 0x20022aa26a2a0000000000000000000000) :=
  k 6 9 14 0x4370b6f052ace59b84b4d0ae241f65f2f580e8b73c2b9ca8ea59f62e76aa6c7b5f960f3ad0723752af8a45f0be2a371a38c06a93ac234d1e0341f568fac8e12e335329381f162a13c454f1506e3a2e126a6a59b9ae540f238a60c9c66cd7de06f40815bed639f371e0dd6d7e697acd42f750bec9c17e086a1ef6b8c07d5a730611248e8facddfd99d2b2632dc12517d59a454cb5c89391e13a59bd5364c3f9407d5daf49957e2e4759948d060cfd40bb724f0b6efe07e4991d48de69aef39afd64f84e3dafb31419b84e31cb8127ad8e55d449c5391966c524ddc80e6a5473ce9e69972369afb5f2f580c52e52341a74e5c5b8e8bb1ee9f85c89c8cf349d72754bad22c43409c8c1215fc985824144f9554c52e5bcf8b71e0f47c36c5cf69988db0dd5d2f83ef3ddc9b966e7f9b6d774cf0be1b07f0d26ea9b9dd3391fad46263aa5f0582d26f624777baacd6c16246f137b5ee8a674b708ebdce082bb0f0bc4d5f23b1dfa5039e130ae4e391bd78b27b9e69d695ee016cd695ae5c31f15cf05a2e97e585fe5ca14936eb978e4cbe660311be987bb833d2fc680fd7d64baa72375cbff23bbfcb8a66f58d3d5cad572c77ac71fee8f277ab9386beab9f3cf134cc299a6a37aaf5f1643 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b267 : Impossible (0x2000028000100800200000000000000000000, 0x820022aa26a2a0000000000000000000000) :=
  k 6 9 16 0x299ae152340f74e962935ee58a19ae0762c270b6af649f268759920e478af361259bb18af93889244c56d9e0c53c785f458cd1c866b1db678be98545371ced4be53b4cd5ebe291b85deb8a70bb73419ccaf69aab4524e970b64d172e739383da6134cb41faf2d1be8f12373c1ab9a2e498a78b0bc2723842b835782233e76b47c25bb9570cd791ee78849e134512333451218daec934957447584d32d07d5ea851e91e2e8ff5c1d2d93f1f14f550673e519b47e0b67ca24c8b6d9f2f9df0bdc8cdb6f83ce0568dd62a33dc98ba41893ab71833c1a57a2e942dde6e5234522757cb6d7cbdbee4f337ab073857e323a678c9ed9d57cad3708e7e73c66b64d132779d5294ebb915319ae7e1f440b60734e468917a286af122afab3ae16ca67be24c7daded86cc4df2dc2735d4659a62bc9f26ed08b7d11019a5ebebd2913bacd38585345ef86abf1cc48da6912ebacd37c2eab6c857f2452cf6c6a7aa8cd6e8eaeb3e668d8fd3c7f10dd6a98fc77314dd4263f274364f14e99e73e5aaef7bcd43e69eaeb3d5cdee2eadb93b0a6399085a2e0d91bd74cf94d99a6d9f16e3d1ce52fb63640117b618f182151a7c42be11e2e8b06142a3be2ff741dd644e2698c50af77e73c2dc6d943a2f781d1c2cd6b9e6b449f1745faa1fd44615f0f41a231b85785b980c89f56db4d488ef70f93ae1585305b57b6d062770a693526a4d0669cc69a576b394bc935572b87dac1614dd6881a60395b0fbabd7b562f808f141b9d74679cc738a351cbede299d06bd3eb9d6258b71853a8d09367c595643 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b268 : Impossible (0x28000100800200000000000000000000, 0x20820022aa26a2a0000000000000000000000) :=
  k 6 8 13 0x2b3c7bbeb7726e34462014c938a126f15a3066a0e8b9db17a2dcd07565582f82ae08dd71557dce960bc5e0c00d19ee40fdca93ac98f890723466f8c5a2d53e3abea715b8dd4c6324e96bae73e2e474b58a2fb6564c6ebd5c315bbc871533c86f16e35cba8d3b9cb9ae66a435c7c580ef957224fab35e389066d16dce473cc66db719ae7eeeea6535ae64bb593ceb91a4d3bc6a4e8e73044e0439f18d3c4eb79ae2cab81b0346fae7ab7dfabd1ce763d532c46ae6a36234d98d3e1aa6afdbd739dc99baddfe6a4ed3473f3527aad151419ccef69b3ce75cd17126cf8b31da760866f8db3e069fe5060917eafcb8cc7cbc3148387c9fb5c90732401aa9ae72598e15c8ef41b27b8f8b91bd643 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b269 : Impossible (0x28000900000280000000000000000000, 0x200222a26aaa0000000000000000000000) :=
  k 6 9 15 0x441924abdde48ea47a91382d767245594d84bd7d04de4b81a89d34bfc819f0d73739178bae42a515f2399a297bd7066836663a1a67c26a30f71af531c4a02c52036eb8584fd78212665fa6136635c8d734b41b932c7a9f232d9677123cedf7c929a49bd3bd019a5ae7130311de5b329c1d8cef52f4f53592660cc69f0e16f387ee779c3e480b85bce1665b8e1275f4bca111d9a479a90ae6cc2ca8cb77973f53ed1e784c16d7fc9267a331c13c9aaa14ea37a64bb245b8452b990bdd86c5573e31e62ac467c2e571ccab4457b80dfd2259572a57a009a779afd793b45af5d8a542b9d7ccf0beae73e7e03dee95447399cf737afe7e00cdb2c475e9e1c9629e185e27c2251b45be7b6fc3953acc6e361cadaffa9979d79cc22885323ccf87f56884dc2c17abf4fa64bb229bbcc47801aec1a63cf8709d067c7174f074a127c5c8deb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b270 : Impossible (0x28000900000200000000000000000000, 0x200222a26aaa0080000000000000000000) :=
  k 6 9 13 0x1b3e386fd7d501d4c87b82da5bacfcbb670a67808607272ac7eee4b9d8eac4be48a4070793f2b033d140b91a54c591c0c7983adc172b5b8fee11e0532ce3a3b04eb7adb34c286cd93c1858c4beae09e2e775b2e14cff5d902c79dac504f49fbe54eb91c2811871c0f52cddd8ebc046d9aaf7b47998d2b95d6e93437783f06544533b5dc395a3eae136de862e4da1c1e16147bf0d2b91e2c50b48765358a9690eec370a3cd2f2ae12e79e656ce14e09b275905e12bf0a99d0fab61e317d0c609db760b81fa94acaba5b27d89533c1319a8c132b81c67112f1455a56e38cd9fe74598079169911acd21fa2447070523fc0f3c2d3257b00582795f56f599335f2f4745af7c56335828db1ac0af04db3e30b1e68965accb2d84104b05ae719ea4d0a6eb179b3e1dade63ac5e6ccc6ea25c8a46a8960b67a675e89e6e868acdd1709ea8a997f483763cc16f871c56f5a647bf1e54ce8d964709d86c169e633e3e31e655c215f4adbd071b0c86853aad4c5b77dadcde83dcab0595bdcb6e6371c134ae9339d2f598c170a72b5050cb3af7c57e5833 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b271 : Impossible (0x28000100000200000000000000000000, 0x200222aa6aaa0000000000000000000000) :=
  k 6 8 15 0x24e8a78546fb6a968c06bd7b921a05f005e00bc2a362a6903816f5b731a659bbd3337c092e8b848e76990d2d7e2addfcf0676b417af52f468b0c6be5aa08d6af9607e36bba260ebeb1a41017c3d7d5c5659a54e7b99bf46d4cbbc8d4a80c990c77acddc3551563ffe669b1cc76a60f8ebd4bd5bdd61f450aa993f4662346f7094e6eb746abd79bb39adde4297899aed4d59835493d65ef8af525419da8d9adcf9ea83cca6b94577bc0734f332721b35db99938c833a18b339a23c3652f73dab24c5fe5c66a9c207b275a55f8a0adb2e7b5f544ac16ee4362bf2d4beda2ffc4e26b9c0d17f8d30f99be6439fcddeb3e6438c9f1184eb8c996ca80554e10501a96591bf92dce2bcf65eab1c67af5d0d72d40cc51b8d41196629a9e314ee609864cb1a70345ac782faa8b0f4197359b3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b272 : Impossible (0x2200008000900000280000000000000000000, 0x202222a262220000000000000000000000) :=
  k 6 8 13 0x12428f527e1f6b47a84a72a4bfcbfc24f4f12c5d65299564367b50d8ef024be5a536b36f4a36492639a01a38e16170beae29c2a88a32deef73bea58f5929d62995963d787f576bf5e069d65590d66e437fbd67bb9334cff70262365a5425a53f1c2b0db2caa86e3f6d87582d2bd8be668a0b7ef4a77db09b8ff951a63fc89d5b2d23c6894deb31aaa9d157835ea602aff7a8dbd0d355451ad16a33d0d32ada2d1aecb46b4cff7a8dbd22a8db9b4d5e22d32da0d1bfe8f065f4a34fc47364a9ff87def220cb78107c3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b273 : Impossible (0x80200008000900000280000000000000000000, 0x200202222a262220000000000000000000000) :=
  k 6 8 12 0x2556dbdf6d32094ac104f8e066cca7af58af7013398e20e1c5304c1635592a3622f5de46f9ed059bb1a6ab6cd4bccbd1926dd936c52dc75964db612546c57a9eb91d66d7666fb6f4434098abed719b3b9d8abd6a82f5f8604c77a15c5f6abd3d1d8efeb854bcaf91c1368d7eafd257a299ed98ce24f515700a77db15dcd724bf5e185ee78293a8da3598a7871a2d31fa54bf0d96f090f4c17170d37af4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b274 : Impossible (0x200008000900000280000000000000000000, 0x8200202222a262220000000000000000000000) :=
  k 6 9 15 0x62e7c64a468be0a680cd809b06768a88df2394933877cd178137d1a970a24535112f87e34d863faed4eb92aa3c11f0f5516595ce4b4519c1431e97893384de3e29f4eabe260bc40727c9c76a4d11e51ada8f9b069f0c12c7c24eb2be530cb7aafb901aa99c4fa392d26a289f468a27018d72307ca06e8c5274c69c352d2689f8f091215f5902b1c392c537d8af558e5f7ea370d49a28dff955d1c9633b54aadfeaaa4c675f6ee7a7c1dd0b6ce73a9f9db6fb52614cc7a5e53ace579cb7740ecc471ca69d77dd365afcc62a746026e1ec26e0e96604e1653d5cb2739789eab59ff5408cdd9c2bb0a7a338996384b9e7c3c4f54b257aa588902754b029df6cd93c31fd62acdc08338559b812a36a24f69abcfbc6718f4b4a6891783cb2123c692dd36e9c09f7e9694d14cf9c99a234e57c7df85f5609311485f1b9cd7948b09a04f49299d68f562606a8c7de319b6fbab52d324ae34ad2f1abdc7c50171e39676fddcf883c32cc07b37ceaa24fabc278fa98d2e562b98fa70b15ff3a0c694edfa67124172903d77e5519c1e522786577d19d5e264f5e4b3f1fd723251e757f7c5c136e768d5e13edcefebc7fa33dfb9f82dbce96160cb349464cca7b73b1234f4e964cfcb36f8febb7decdcbc16ff71e7437c38d49f0deb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b275 : Impossible (0x200008000980000200000000000000000000, 0x202222a262220080000000000000000000) :=
  k 6 9 20 0x18d51b85d989b4f994d21d94d466d48ad54c6cb3c4b9a5af3ac98d96719024e4f9c0ea9d24b92dd1204448f2ce56ecb61f38188eb3b97db87b59bf5ed40cd9acdb3c869f7f5665467a6ee89b673b66be1ec09c2d02f05e2a469b3fae13ca371acaf6b4ccd73cdd359b4361ce59bdf7a4c1785a47f5eeccdc013d2e07198db43ec9e6de689e5ccacc6e97e582f0b0c205363365a811e54689cf99b38794cf3278c88da98a3371cb32a60b4b2e72e76cac98df3f4b29a5911d82e4b33e6d47596e6cd8b6db04553aca681f870a2aecc86e9e4ac32e7072c977b5b2e3982db05c153bf476634f99b259966cb2598190d3e58364b376e2a6c2a2f10b46749a3c1cb365074cc732cf02e589667ccd8233cf9edb659b534198d7a9a0ed86c767d26b3bc7ee6f597c0df395ec65fe5ed6ab2785f212cdb63fb19b386aa14425573f163ecd96c31fd6634c0dfd46361698fcb69a559ebd814e510d93ab32e703d2ca68aa1759eefab4d67b78ee685c93e7cbe5e21d9f1c57c55e1576675d8d36df057d698c47b94c29827c21eec46e62e99b3967a305a3f518d92d668d79b6cfc331b73dbdc434b9db28614c3da271214d66d46d1205d0b09b73b8f8fb59b9b68826bb3e1d8f1367a1e67b67f5be7ef14f0b18ed7daf5c47a7ca7b582c51191c1731bb992cebcdbc33c910b96c31e96793a45016f0e142f1aa4e91484f28351e3eca6e53b521b14d4173c68f8e9679f38d34609db3618f3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b276 : Impossible (0x200008000900000200000000000000000000, 0x202222a2e2220080000000000000000000) :=
  k 6 7 13 0x56dc7f89fe68ab35c29eac1c7f60b79bfd79e3cb668b99011de048e17a42e11dcf2a52345b6ce668df604d36a6e3d5dce0d26e44f1dc68b99f3522675625b2d13c6bcdfea69c8d43f8d439f38e38fc689fc4f95e19d5b2d1ffa2d45b34dc7d56bb9668e9667536a3dd8b4b611ccabb512c50ffad143d87a51dcd6df72447491efe3d281c8e9363816e5361d5c13 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b277 : Impossible (0x200008000108001200000000000000000000, 0x202222aa62220000000000000000000000) :=
  k 6 8 14 0x21699d29128b68f2ce1d8d3afb36716785e36de58ca27eeea54391c27b367b661777b654a14f062f49167859e4831181d72cdb3c49049ac4f53f7cb13bdf7c746c3c5dc8c29b2c2f51df99e1b17aca77dad2f42582cf0bcc8a85362e95b2d61a2cd1b2dd0793aec4f122cc29f64c6d47d3bc1716296236cf43c4cb3be723567a9623906d35ae3c19ed1e6d61b486cb733a3c3853abfdb47960a8af566b4e9b5b5e7cc0608774afb3fb432191e77dc33b5a352feb3553c771ae8f1354d1207ce5988d215b4d57815d4bd1d676bb295c80533e674e46f5badaca53212c64ed76376919c2dda061064b8ed6f89df69299d76ac5c8250c75b5d6ede414fbe61cf8b659a257654aec376839b17d963a51afec87301b53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b278 : Impossible (0x240008000108000200000000000000000000, 0x202222aa62221000000000000000000000) :=
  k 6 9 19 0x30db61adebcab79ac7b9c9255a2d9ef6b83eadab24e371bc5659406f24b53fac398ab176bd2b11ac4e3b5f6c24f0ea2ac96e3d5f165ea794d89a56accf399b19e4e9d8dd09449ac4f17615cb36df3363d5a74cf6e873c46cb7fa85a7459a3fbeb2639783213365b93229acdd39053c96c12e76b37eb9658edb73346fb38ab545307aba48ac5307aba8dea54feaac81d97c9ef3451186dea420adcb0db2dfa8567b759420aca846b135783da6259e58f4a61b60f36cd89cb1a9c2b17e02352988d592d060f7622167b54fa1d5e24182de59ab391d644997ababb13653bde6f53fa4a6797590c46af57ab827a37af9cc9e598b394e28cfbda987382eb2c5cefd5ebe09a2749d7eacb31668b44f6a073c2d9436b26b3232186d9143fad952b0b49b0d908599b9c2795f09eaff523ead120dc870ce9b2f570cfd61c526cab446470f24a035489ef66924d2236af6986dace8c879391cb30da7b49294dab24b110b34b1e034f2cda9bd619963de7b6c690c32c4719e595eab287ab3b9da533aec69127b8de436c6c8feb5a6f352929e6ea44321bf53c9661962ed45261cf8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b279 : Impossible (0x200208000108000200000000000000000000, 0x4202222aa62221000000000000000000000) :=
  k 6 7 16 0x42d84b1edb829449b276278bb0a76343b8a924b2035a6d58df1c625b0b2d7db188c3639c164b70b85a593a61b418b3747f5acdb1c8c4b15a8f8320beaa53b1a2cd59a2d1df9f2c687099b0d9075c36cb099b973c65b2cd2756eb68e87b2fd293646c452deb99ac499a9dd29ca6581cf8b3505cf96f4039eadb763873474982290b36cd89b53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b280 : Impossible (0x1000200008000108000200040000000000000000, 0x4222222aa62221000000000000000000000) :=
  k 6 8 13 0x85a0a1cdd568d5c2d8e156935b8c48e3d68ac5e398b1ed9c167b772e72a2a6e90e153160ac5d89ebb52bc0f3da078b1699a87259a7d218e0b6a7cae0c564f6b56b4d327ded588bcda899c1873e2ed5afb1b88d6c4ecb0db2e58d4e0ba503daf655ae992ad46f5e2b4051ac01cf8b01e20e002c3ba578d64ab7cdc7f1fa6335eb3a0e785e6438851c0db858654ba8ab24e1ec3cdd188d3a649fae0229b56c35ab96669b0588d5e6cbd400f9cad8e6e93bcfbc710b6275b6822e263b8d6a5f668e830e72a163ce7692db1a56ca7c21aa93a716611314c19964847396723 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b281 : Impossible (0x1000200008000108000200000000000000000000, 0x4222222aa62221000040000000000000000) :=
  k 6 9 16 0x6d2bd86b8d398dd2d7dab5039c2d2ad46a8d2a106c36957a569af3026ca551c76759715922fc700f2ae16ad3c1e2a5d422a9e7245f0da65b467a971c700b7add5abbadb3d4c7382c4b65fcb8cf6c73d2d4bcd32d5835a661d4142ff2a2467d35afb27025be5afb271833562623530e7c5fa436e0dd8935688b4c705b2a87add27b5a81cf8b01e2041dc369d0cb0654600ab4af13db87ebcab7cf50d5ebfd335b55f8f7ace839e1759423cce419c7259ce41ba56791e7479ad1f3da286a55ba8f364c9352824b8e679bdc9561157f4b73dcb9e38b370b3cdce47992db3a5615b242f3a8e150b1a6806be2992bdfb92a8e30ce986d0390dc3c19c7259a29e639b13c1c8f5207c737261c7e9b6156e90530e30da55c16ea4dd95b9b12c6c737ad956b871956b8717982877655a783e2f9295fd2c4da9dae05222ad1d982ad1eb6bcd588d483c95eb05c3f161cc064b54e193a60457a562973b2957d4f9ea7d04fb77b8f7ace839e166a6a8a43f26190c9e6c6838598aed5f5326ce958f02b0da935efc2c36d6da0076ac3681caa3835f5097596278391ef3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b282 : Impossible (0x40000000200008000108000200040000000000000000, 0x100004222222aa62221000000000000000000000) :=
  k 6 9 17 0x10b4aa16870a82b61b8b8c3855bceb2d7d8d0e6caa5ed855c93f49ed8e1ed8e1e6d14eb81546e4b61ad524c93d4d78937ac36faa33c40848e3ac95705967e8c5ff294c2b787962e8ac5c933da94dbdeb24877f52ae82cf4a7d9f4d16c4e0b6a78c5373d5bcdd5e6b16851cc58e1e6f7351b92c56ce43aa49865e6b168424d66e2676ede4cd66acddaec6d4e76e81fc9cdbed9fabde8474d89fa7ab4f590661c49af790e5986df490d66d8d4fb61678664498ac53a18f39190d96f2723faedf2774b56c4d334487ca4ef6ad29bcd0bc4f1e6df446b65873e2fb2f7b2d9f6f827273dbb798d94abcc8f7aae1cdf6b1743c79d5f0c2ec691cb3756f719a7786d1af6fb1a43b2d5eaf533b4b3762c690ec99274e1d5d46e4bc46ab2cbc4758a65bc1fc435926e8bb1a834792c44bd2f9bcd62f2c2cded68364f2dc8764cbd5c93018a8f7155a24d5af4523ab066cab430937ab35a74e1b134482d1613151bccb61cd2b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b283 : Impossible (0x200008000108000200040000000000000000, 0x4000100004222222aa62221000000000000000000000) :=
  k 6 9 15 0x116ad77563db3ccf0ea2aeb2c5c72a11ac4625a6d5d8d0e6e949aa7f0ea2aec6873748976adeb455ae050b4682b057cad36ba8d82b9caa4b052a926cab5cc382a1270586d4ae794ae54cf2c4d15ab6fb11462d86b2b1365dbd8b7add595d287b2d29d8db20e749b5a2d959669ed6c4e0b6a62a37b5f6cb579aa70e6d52c65eae0ba5e0ec49b45fdf59e3ad1ab29ab42164a37ac07a9e392da3fab3db6c5a67b46892d4c39a57886d82f5931bd3d4f506dfa68c36f5553b1bd403166535a8e86aedc07c3c2ed40ec4591be59b5e555933c502bdaf6b6a8ccd54745c2dc27a2bd010dee35749d4af3d4d0f868b4c7a9aca3315619d39270b6c22a8d970b1a5a527876a63c7d304d845392d869d1a997a8ebb5046b1f2cf47a926e8350b53b2cb3a908e9e133c8f25844d66e9feb9d1aac624e46caa761a8cd8698ed76ab20cc8765e6fd694d69be4c55789ab4d281cf8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b284 : Impossible (0x200008000108000200000000000000000000, 0x100004222222aa62221000040000000000000000) :=
  k 6 7 14 0x31c5c654d37870499ea7af89d47985b4d62ed4c552b0cb107bfe5f3259879a57548c185a27e100718244eaeb237bcd22627a5314c2d31edfd49358655d8d4ae21bc16a61cc52350b4c7b7c53a929923ce460a57c44fc200e3b56a07379b6c13caba4c2479b5f548e4985643708f2c5da9a2a5619a4b13f2f494acd479c8c499ab5ec5d285914b56e3152acd691d92634cf161cfcb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b285 : Impossible (0x200008000180000220000000000000000000, 0x202222aa6a220000000000000000000000) :=
  k 6 9 16 0xb47bb1112378e46f567f41b68b8bc182d8ef27d489ed7bb069f1453dcfa64634ecc174b73d8a6accf6873950b45b35d39b5f178fbd9b5ce5b058d11a253f2c537ae554fb91a7caa20bc67ab2ddbbf900bb363f3cc56941f7fb0da9de0bd647b46beb23a2e5986db3f568ba1a8f562993315a1a15ca04f2b21b47eac53967cb55b872dfe92d5395e96acc59e2f9c7bb120f09bc7b1a1366b6278f07634568bebdadd6b5eca037be06f77c2fc0ea9569b5e34d13e95672963fd1b84ce4714cd99e4f2c4c79e7b5ba76079f2ea6f9d8996479c17c58935d2cf29ccf3e5a307f13133ca7774a77a1f14d78365bef9b7ce3dd8635f8acb9cd0d4cd1f016af3359be8634e29db387c35e2b2dec6d5ec547bef7f0891333b1a2392fb2c5c4e45637c685a3c7fa59be972c46d625c8e1796598c6a02df27504f18a41459c136b82e66d942e178a7337c639b2d3cab1cc969e099be4a598b385acfdad9157296ae52ecf8634fb2137e8b4c26ba76b29b23eb467534eb85d3eef68b679f1763 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b286 : Impossible (0x220008800180000200000000000000000000, 0x202222aa6a220020000000000000000000) :=
  k 6 7 10 0xb9e9002feb796ca4f2669943cef30acd39c0d8526f8c1a78ab3d2c539b4d26356e359a71b1f8d3c276bb0cc2c9d199ed93cf6a10d6759a6c9946b06b4f29de50f5ee011b92f90f0ebc18c1c68532de051f2590ed68df8c9765f53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b287 : Impossible (0x220008000180000200000000000000000000, 0x2022a2aa6a220020000000000000000000) :=
  k 6 9 18 0x7983fedd4dd331b37d266809a7320bcc33b4f405c4b75aeb74b1af29ebf2bca7af2e7d4f11a63fc8686d73f869330db25deb9e65ce86ddfc16cf3b1ca652d7a33a9f5e7b7abf5e27b94f5e395af8394ad2c761fa9e571a3d394f57ebcb9ba5d3871a795ec797b23da287f6d420ee8cdf21dc6969e57a4aaa12a873f4ad773c4bca7b5c2f5fb4e93a14b57b4c36f6d5a0beecf74ff10bab14d86dad199e569d7ed0a4b990267d4e722ff23ead7a23769b9446e358bfc4b0efab43b8a4af34ad32e7a5cf3bfd90dea32f516ba106419bd013e59242127cf290debdafd6f6729cf2cf293ccd6f4d16cf459add3032e69cce9c6da4c9e8a07aa55a5c9fab6c1de606b34970cfca75a67d337e0e112cabead599f3e58390da294957d5f2ad30e8ad5d790da2cb988df593f8221f3d189b1d837ce8a2f29f5355a23cb56b4ac832c102af2bbd10d3eeaa0cc4ff59b3cd4d41baf301032e787b4cf5f004ff59b3f96065cd3282010fa981355a53e42dceb1972cb758af6545075e75999bcb07d5a2eacb9e8c0885a73c706af57d47cfd119e6b5ec7ab00ce0421fd79b51bddefc8a64b5566011148f66e3bb7af128df52bcfd38342d16fffd412f29fad11105325896ac2c9fa9bd643dac29d2d57ecf2706bcf96a907a285f2c720b061b4063bbe50db4403e53bdd553b4d435eb4f065ccf30477eaad3b1c2c77c48698d1af39cbde753931d17aa59b4e6a59a0b0274e9d7987321cb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b288 : Impossible (0x200008000180008200000000000000000000, 0x2202222aa6a220020000000000000000000) :=
  k 6 7 14 0x293c3eb98db07598db184f96e17c1ddff6c1002f94deae7e1993cf1ebeb21a3bfcae4342f1b3dadb6ea4dbe3361bad3afa11b55fab11b839eb57eb6114db6b1fb5965b685ec87fce9395c3214f56d26021755dfc5b77b44647b4dbc95a75915b1e537a69ab5deb9b33769cc86b2be5cf91bd653dadb6971f695ecdf2990619f3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b289 : Impossible (0x200008000180000600000000000000000000, 0x2202222aa6a228020000000000000000000) :=
  k 6 9 14 0x4be03bc91811b241c652e68b4c705b2c9e0a0a43160732cb5e5cd9589ee45b92d2e70a3086a31a6eb4b8ca5dc81332516e5c027b92ccd4caacc76fd63bbdcecd8aea05990454351330551ab14d599f37ac162951f29a1cc3e8d716e5cc828d940facbb1aa29bd6391e277366ca1951928b7212325bb9219720691d4634c95aa28f5cb3f5a9dcc6f9311b245c91da95f0ba795f21466c1a76309b8d8f646f40a34c8763d2f786d1a66cfeba1d8d3658d066592e68a09539d6634c6e7feabb1cc382c972f6a29bc34618d6e267a93bcb3c9c51a8ebb56bcbbb111214366c31a61965d1ee531da43360efc29b2fed0217320ca6ce86296bec6ed45052d589ef5581732cee768099b3d5219f37ace9c2aad4dd2cb9aa98d15dbc978c5a3cb3832e60b4818e0b4593ed4b9d0dfa9af1ecd928a7e91623146aa6cc69db3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b290 : Impossible (0x200008000180000200000000000000000000, 0x2202222aa6a228420000000000000000000) :=
  k 6 9 16 0xdcba449f076e2a79e3f851873c571e774893226e974f56e962db6b89cad32af9531574f02e6836add69abb362fe5eb436cf94e1fa913356ae599e4f2797ac09cd7206ab4b8cc10939cde59154e7e58e488d52ccf99d3651596e1b7cb21a653255e5953b5c6e0b6ce9b4dba773a7e4c16a8d16c0dfa51873dcbd0aad30db2c51bb30dab4fa749d37aed5cd74345ce2cacedae5a689d68d8f449a3324c733cf976362b8d238ba8f59d266b4ed7b2dc5ba31468837bdabcd96a7342e6bb6679851a6aa9b1b429a16c4df6a1e3ced6e7ff443ceb36af59103192cf663e3f5c945381fa74e591ef00d9857acb53171e32df22f207dcc26af77dabdeaf7070673b60ed587d3eeccdad97b303366a34287c8390debe581f5d5769aaf8cb9d24d935f53b5f528cfc05615ff89966eaba35566e54d56ca699f342ce98afaf0ee62a2724c8b9eaf60cc57c216193188da52afddcf9ce74f0e5f3b1d929b73c89c8bbbfa72bc976385f39d6892f0eb324caf258b3dcb9cc6acd26c50fba2adce83bbdcdbff6b7395fceacc99434a874cd992ab0982ccd578437ae163e123c73a4af723c0e16d8ffeb0f1495abc21a327d8dc70b6783ce5890836df7f27e369b832a634fd3cb07f93dc98b666a47ce60bc98b335f546fe4c410eab9668b48f0f1ec71ca4bd2d70e524ab6bc2af3931b14b149fad6987019bad06457eac2e2a35c0b84d2e1f139fd58d068880e128deb1fbd06d1a7f590e069b486953066e459ba4ab9b3fdb63ff4c9e34ec6a357bb4d1124604990e59a6d0dabdc3215d90e6cf3f41ce50e1b3a48132ed98dee5b7b18a6cd39a6d1511f2e922d5f02e61cbe63ce8723 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b291 : Impossible (0x200008080100800280000000000000000000, 0x202222aaea220000000000000000000000) :=
  k 6 8 13 0xf6c884c81ddcae9f120cf8f87e67cf23be703592c3d526fa3aae76c1eb49526ff5c365b73bebc6692226f55a360f5b25479c86ad7f005828abe569bd58ed528350e4405dcefeb7481f7f899ba77b9f2a9c7b6e910c68364eeb55fcb0739ea65666a9851f007e3c670973a335ce7cb0b4729369f14b0190ed16e1fe7618d374e9e97101f92d0b3704a374e437c68ad26b526e9360335a35e72a059aa3d4cd4eb74c162579c8c1992ad1bba052ebcc6e15ce4cf39a2e73e3356601754f8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b292 : Impossible (0x200008080100800200000000000000000000, 0x202222aaea220080000000000000000000) :=
  k 6 9 16 0x3346689ec7fba359eaf1e596a66cf868e612e30034cb98a81353098be21587a0d105f1f4c1245a00f74f8deb44c69f3aa70d1c3c268178ae9f1a8c5980f15ce8b5faae36db85b17ab848319a0b85c8827bcaf2a07eb321a5cf16c7e078b354e3760637ebe2b9ef13d7e301b961378b2be2759ca48681fc59b39e6a59ed03c175468e5f16eac5c55068366b8330505d3be60a1fc1ad56def3e7ab35c0e5474b1006ef213992f9e4e7cc7287ad086eae3edcb9e71fa3d66134268176b37f8c92cacbccf43d7aa596a67b5868e6ea47afc7eb5d36bb74a31520434f299a81f05a148f5f16e5fadc51afebce04ebe1142f1579f402f8b9e66ced44f3da05cdfe983d62378ea71a021a7048d0d63d03563341469b8c8680d95680086f178e6b72cb9b25e6a015f034c72e5a8c92d5c881d08302c59e0d937ce6ff4c7d059d6e5cc5d88d1be4fe7e02cb1d98d83f820d36f23050392a0c59b5331babe362faa8341bb342b09cae0c0ff0038cd570381e6b6c7fe3d183e761bd6834dbea9b7466a936e75b6d438041b19439b3d1bd7c5d179913de90691ed2410108dea7c5fad1a68c9e6b8df668a5eaf9e2b41a35ee9df30756e778cf990dea028d354f9c1f38d3c66a4c5a27d067c58eed068e42aa80cf18d764d10e5ebc68360b450bc5aa017c5e1c66c8dd596d0f3cd6cb58f9af388c4b366e982420265021a78be7103782b50d312e268ded7812571945b989f04e9e2c691960f580cb9a2434693dff3e160c5e135060916a7a50162cfab (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b293 : Impossible (0x200008000100800280000000000000000000, 0x20222aaaea220000000000000000000000) :=
  k 6 9 14 0x6b41bb177642987396458b4dd6d5f35db3c61699f29e2c385b2798fcf5032c762cf1ca3a53bb0e72c5c88a6d8ec59a5705fe5c0e4c7590aecb587a059f0c6d70acd30f17757d64e952f92270e96538c16f89ac59ecd63bb7e1d8ef0bbc9a98e69a6c31dd0113ead52c5c88e329ac5c892b8dbc7712bd5d1e8ad71c99d15a7f5ba54644c06f5fa8b3d50f85a20403257bc0eb4f14437703cd7e95e61cc24d9ac728c51c0b225fc9ad376608b74416063a5f3b274b65b1cca018b39aed98e4fbf778e32d62d8f0a17e1c078da8cc24b0b1666b84cb483f6c8e00c899ad62f85399201e56e31a66a6169c5fa6d579cd55fc539abf8aaf6a9b1dc55ce76897929a65a0cc698cd3af48324969daed13381fd3e9f1fac1614df20c8639e8ed66f126d2275f0b1db26dfbd426705e993eaf750c78dbf499c1434a22ab41a2771c73467c5a28ee64b3ae9327a33b52658e18d3ca7eaa341bcd7395af27d7029d2888ee3946f8c73065f31c967c19a4667ceabc4469b35eef933c73e2c72334c6398ee7cd66e9eee0cc69cf365a15f408d43891d3e26bb1dba67b4d7ad53ba7c58d9305c9634c59fe557e9fe58bc68360f13a2a7e201fa7d354f1bf5a3fa7e09b725a8dd3a924d4e1f311afb4d9c24f9ff311ba3c9b27824da2d99af3a5d1de93af046c11b2d4e683dcfd7855a64a74c967b617927ced3991cfafc735bd723 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b294 : Impossible (0x200008000100800202000000000000000000, 0x20222aaaea220080000000000000000000) :=
  k 6 9 14 0x2a97fafaad7b5dc8e1235c15af76716b5fd58897f0e144bc93c48e79c2400ac178918b384d57edb8b7c70f6260ad32ce1e032826b1ed9b8c96d9ff83901e765b5f1c932f8922cd88d94d70b818309be324b3703bcd9f3655500809688cb374391c5349be17b917f09162e74c12f2c80dc6ea8096c1e0e8df2c33ca2629d50e9d56936a8eb6a21bf2659daa00c46e3598e073f390085a3dce13d2ed50bc879872bf93d19e5c76a07f221613f1c8e8be52ee6b629f862e69225104d8a7e09224d862cc4b7740d7b89cb9c6984c4f866ac485bb5d2a168d3056551f8e2e6b19addd035f6c01ad325b35c9beb2d648069d3c4f8d68e989a35e32667cd11a5e739dcf83ee2362dd3c3f3e3adae915c3d9f31edd24f82be09991369b2d603580dd274752efaf2c9e342e47831c8528df5418d7c1967ef018e500918fea8059e1645d121bc319b3dde96982f79ab104985c130dab21a2766610162848e321a0314b1fd500b3c2f8a8b156becbd2d9006a9020e62bb51f311c355e4da6b3321ac396cb8023e850fb88c76f93ca7a365a27c89c499e609a69378213d8b0d9e3c27ca61b6b0f569b1eb548b341c8fab (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b295 : Impossible (0x200008000100880200000000000000000000, 0x20222aaaea220082000000000000000000) :=
  k 6 9 17 0x286e1f8fa2a1ad514d978f658a7858cdc21710a6a4bc6a91a0a45315dabc2ed44edb70b14e1f45f56c3751a04dc2367ca872e7c3460f03b6d43bde7585c25d9b2453b587c2b1e95ab3e2e564b97d4c7387d5ed461db331aa686c96160b04a97a739719895caa1ccf85d174bc9ca4aa0cc6e106851398c966d9256784e73e695d4d6a3cd4199e0bb6709c27662ce15a8129792d6a7058337b5f49a1bc79ac1bb31a639e1b6cdaa66e05e3b3e2d698a592d79df6bb608350695336ef5aa7810d618b34611ae146af99660bce3449faa2eda27dd93493efe324db171983c090ad5e73e654d96d51f274df237c17e93e58e1a30d99c2f9cef8c8504e6356ea98531f17b993f69a9eb44590a6365af5f115319b740a0826fef228f225daa3954eabd1fa70ecddf6f109f47e90270bed13e8e3696447e33e6337d6f9e0f1bddadaa1704acc776334f28e9e6b3aec734f29fa6095227d2f4c5734f17a385c1c2f8c4f795fb28dfb2758ed6a30ed9b2629a7c2c2e06c698cf36a0daaf86e96e4346192f8e160b1672b707ae0de78923fa70474a34c6689f7227fa643409f8cd9be76f92850b8763718ad77f727de0849aa7ebb555eea6f9cd82c663d70b3136933acf9e0b92e94f3fe78ef358cd1be946ad98b05608e96342f099289373e3c00af73e331e69317935c970a8dda8692cdd9c76ed7810b5a723 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b296 : Impossible (0x200008000100800200000000000000000000, 0x20222aaaea2a0082000000000000000000) :=
  k 6 9 16 0x15ddd2c5cbf573cd6db7abc3c52c56dc7fb35f509729d6f6c01bcd1294e373e4a5e8d9b2d13eab1f63fb4513e71c73dd6abd1729cafd5f53a53ee27ca58b5bd739a723c52ee44b63cd2ae6c43d2ba6d981d01f391ba5d27de16d56e845344b8ddcfbc2daa4ade614b5f0735ecd8afd4fab1ea0c49879244bc16db616d8fcf9c8d169b1925cda9e8d14b961f0b6c767cfd42bc38ad57e298d371a7346d8c9b6f158b7dd8147da9c28d7c22242e141656c5c2932c70d0fbdb76a7ed8a514560379b07e120dc709f00011af55fb6f14c10569bccb235d6b8576ddd9839ac7335c0e8e6628c711b8e7335e7725a7081d6883070e395a60ad107bccd40e8f05a715c8e76c25c66a45e4417f9c2ee1000c122eb4fab4441293703bd70a61ebd225c8d13a9e09c19e68b6a705fe6ab4a86e5785b9e96dbc0d00f58262809c1e1735ced03fa9375163a8a28c3f53cd1755eab79aaca2a9b14f97d629e06f4bd9b25846286a9064592ecd63c53d9a07a2ec78f66967c4d7e96ef25b9723d18b3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b297 : Impossible (0x200008810100080200000000000000000000, 0x202222aaeaa20000000000000000000000) :=
  k 6 8 15 0x4e4f80c4493639f4d170cd72e132779b2419af364e1d66d53171cdcba9b048a72ab44778a7b8ca90334a3e972ec2347e96c09acd73f0b42e4bdcaf7dcc9f8bb65b47d978da0c5e73555aa506af36a6f37090a27b5229c0e168f1cd8fc971985b9685b0e168f2a3499caf84fbcd7a5a219f3ef3062f711a7c2a703e5060f10b1ad153f2bc10b3037a9f9eebb250aa993c59264ff1a96e5b56f364f55aeda0d73a0d73ad0d9e8755a2a56927e13d07ccf3673ce133ee43dbeec1d2e352c7f64276e83ee9cc474b4bbcfd30ae3459a3cdb250b14b562372d93a785339d38e14a9eadd5a778b159df314c9f73babf16798225b5cc72c36a7a5c27dc93ea9c3cc6363bbe7c445be7097b82dea4ae1f499b250bca739c230cf9dad46e6333a594e954f1ffe930e39b264fc39162649d53aaf6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b298 : Impossible (0x200008800100080200000000000000000000, 0x202223aaeaa20000000000000000000000) :=
  k 6 9 15 0xe1b6a51fb53aed7e8ca75e53162978ad1d394165568a61695dbc656d50abd5ab4dcbdae1459e0c281a26757618e452679a65b88536a30c69c6ba7176cb5a9c97a5a2d2569b56cbd93ae76af793f4fda2ae174fdbf2859c0ddbf4f31ab34ac32c7dacdae5b9fa6699acc6c526a09e6d9efb1e485996686b08a675b8d153d0fd23beabf61ca4fd9a8cdacabbca377279ba7a150d41b9fea44871c952073db6198f0b85fafb59b44ef374b7ae6952fd5fc704ce892a7b5f2947a9a304c6b2ae924304a4e9fac7118752961ed6b4cd24de122594e4f04af722144358a5c811221bcda2d875dd9226fc35ab8930f6b31caad3c654a72bbcdae725ca5a90ab4d87b348fc3f66c918d69b58b382cd397ed2a6c70de47b5caf638505af4fabcd70dd3d19df74ebdacaba4a77d214ed76b82c7ea93a466d7d4df360526b588e919ed7d972f29ad33498f8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b299 : Impossible (0x200008000100080200000000000000000000, 0x2022a2aaeaa20000000000000000000000) :=
  k 6 8 13 0x7add027f5e09f08b8dd679827c5c6fab82673e317f90ec7d90e726dc8ffb59240fdbc32840b7c9f292486bceab0bec9b746ab90dcbfc990c07d91fef1f13409eba27a7cabdc66e50d3c9cad93e56956bc32dcad9ac8695a936dbb7b6d12c8ff8913d17383335799560d5e21be3d00590f99a97d9c4e1c4fdae2d06e1fb38139bd7ece37366a4da99adecbcd83f19d2bd752695bcdecf6703d336293c2e954bb2d366d7c5e93 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b300 : Impossible (0x200008000100000200000000000000000000, 0x202222aaeaaa0000000000000000000000) :=
  k 6 8 12 0x5a1ac5d99ac6b59b4ad4d1985be740f096a306babac8dec5c17d97afa97a3d682e659dbc59f6446adaed92d72cb80af582be76b05ca60bb78b32e417a4cc698db7d96728f5c1cbc15381733167b5d0c9998db53671936f65b6dc1b6dc0cb7ddebbe41469a2359b3eae860bd7df7d5f2d197721a6cf148bf9c092bc886a5bad2ee6c9becfc49b0b97b4bba57836a7f5c65395923fc22fb7a6891d1bf378ca32ffea90ccde8cf99e53ec90eabffccdaca33e66f4f19aa97229e82ffbffc6518a1fc43ac86579bd3e67a3c4977c4ed607a75972da367a4e338c7a51ba352c86ce5af9bf0ef4d5746d4f8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b301 : Impossible (0x2000020008000900000200000000000000000000, 0x20202222a262220000000000000000000000) :=
  k 6 9 13 0x757a232b3acea75b756c7b5ea7cf8fb58a4dd6f7e47b588b5d44ee58fbd658b5dcb374ed70bcd28de3963646e3a660b50f590a6a5fd7af12c13e515c65039fa912aeec81b15c2a3385065580d2a05b8961d16e9d07971f8e472cc19c660ef995527895236ddae2b3aca6c66c8954bc262b01e56b4cb3ebb59a7c293749a56ba93cafab44e8e016a97f522daecb01bb7811adb2cae39faede0b62b4acab3271b50f07961df5b72f23ff3c372b41b0e54d31cd8e6ac7227d59a893af35b1aa705a8dc304e7fae39e56b4c53e7451c7da9fa5074659e1307c7529e0f846e77052cf4a4bf592497af8dd3a40b659e3b03bb860fa50ae7967a3e4f9e0fa404feb9190c160f0cf9ceb5593ca8f702f332783a257a323966e381ba991c0dea653d5b7fcae975321a30753f4b999d725a2778a64e4755ace8f29f535553f4b99aa9295f2259d33c270dbe13fdbf5cb0f68dd7286975b5ddbeec72ba92270a24f164ee5d33dae92292210ec3a17b8a66c384cbfe21709e24644b1baba5e8d564f6374af7604c8e8e9e4ee77cf9fd444ec7f5a53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b302 : Impossible (0x2000020008000108000200000000000000000000, 0x20202222aa62220000000000000000000000) :=
  k 6 9 16 0x2c6ca9adfbd4b68c9d8d2621c88861953f33b5b133ae368654b9665e2ccd6ed317b1a0cdb6af7967ed5ee24a590d86e765a811b8648bccb138554b9ff54598c14486992c32a7e06cce0611f6d72e8b35aaf958b33da99d629097c044cd717ce8ce12236ab84b9624e8b89b77a1f32436ad87d5ce6b264efbce58f4ca0e7364874e66a64c099ed22fd7b55f70cc73f3d789339ac739a3cce6917b2d0604d4b753a309993e8bab69aa7b17226ad1a2226d67cca6b3041178dafb45708f0a5a65d8fb68b61fd217b4eb67f1846cbaf8d86d5b534a7091cc91dda81912ef9f165b1c32a48212e0559f1ed644c1367bb37cb50332cfd52b3583eaf30dc1d96d5ad36553d8ba6d41d7b52732cb2a3cbeb7ab92daae774b44c34e74cd9382890f65a45d5b27a89227450b6ac78a5a53ccfd24d4ee14854b6ac86db4d2044ee2ceb3fb7068b1e8b066cb07af293f7835492e3990e599e48bd4d447cbe128d9a97acd24e6aa153ba96f34d44ecc3e645a534da47febd387984f5942da88e15dfd593485c3da8489cd4b626fb6542bfd297399296643dae474aecabe950ea139a8ddef5423813d53675990e782b568f910ef2a991a53a9bb582cb30ca370ca0d1691e4604ec6a1e4765899b352d33597ae8cfb323d5367acd33d794752935c812a7301a648e880de88cea6a7751abdc866b4d690fcb41c8f1aacfca72107c62fbbbf820b9fe3567b58bf7aa1209c2fe32762fbd6f3321a936267cd06a1c051f35c92c412ec6d1592934ca6799cd746cf32694cf6f9cd4061fe07b6c9f1b4dcf64913dada9873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b303 : Impossible (0x2000020008000180000220000000000000000000, 0x20202222aa6a220000000000000000000000) :=
  k 6 7 14 0x1e3755cf2232e121fe35465922734ceb9db3b4ebece116981659b6fa314ee9b6fb2a3390e5857996bdf6cf0d6d773361dbf54809a04f537c72cdc763597e9e32273fd76754cb70ae543f9659c9e63b1ad7ad3fccb2ab56ce15b861d3395c572cd32cf4a4f1c8579542e58e7fca1f970366b47b9615b0f9628ea44c26e5ce052ce966b72c398b3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b304 : Impossible (0x2000020008000180000200000020000000000000, 0x20202222aa6a220020000000000000000000) :=
  k 6 8 13 0x3b367653dbd5c172981eb35f6536a962c62725a2211b8e6684107089fd78930da078ad9589a28674987b4f9a27da2746157d5de43992a1e6f6235755ed3455b912b3b474c36ab772cf6f658bd57d962f34c4f795d162e444b0793f6589953eccd4d3b1aad1f224fe591cddcf0e65ceb302b2d50099ce66f808334d11d22b90ca4590ceb148e603b3ac91393c72e7954a569b563bdb0402bed669467378bcd2bdd0737c00e605e66049fab6c4053dab99b236d7733b39ed9501ae5a170059b290d86d9803b66be6e47438e48f4561cc1c3c27f3db6fac6c921ed6e3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b305 : Impossible (0x2000020008000180000200020000000000000000, 0x20202222aa6a220020000020000000000000) :=
  k 6 9 16 0x1f99e1d7fca3791f5d8d1667b5cf153443e76816acc52d5aa1cdd7cf17c7053e971c8e4bd556faa3dfcb99b9fabd5e132eee9abc8814e902d544bb8e99ea5680c568dea6ed3ab5677b13458e7634a9f91ee159edf4ab371c8ec66980e761ab84c140ee7cb70e62cd957b81110168a16ac884ceb265f6a2209384cbe671611239fe43915d8dabc36ef373a6d83cb0ebb1b57c6779f2599d8d4da59a07fcfeb9190ef9c8dfc90c32192e196cceeaa72ad3215d79138e739b2800b479aa967f16399108723bcc055a66736983bb05d3c59ead648990c499a6a85b9704f6a6698edbcf50b99932c82f57e50086830269922e4b6ce6364b5e6cab5fd4ab69ac5c8fb0391e53555eecb03084899a0656267b61473fbc81c8e728731ac4ccb7ab2cf23ce1ec4e699d6caaa4ce1f024d5506fb79479957486214e0723858e6158ff5587b429d8de1a14f0bb7e977450e2b30c853326aaddcf23c62793506bcc0b3db00d35df8ef0c1727966ab84c328dc7bc01220623574b486d61c71c8d566d79f4b56c63fd21fd7a3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b306 : Impossible (0x2000020008000180000200000000000000000000, 0x20202222aa6a220020020020000000000000) :=
  k 6 8 15 0x8b432c7dad4af76be06d30ceac0fa8eb5523fd77cd557ba127732100275922e234883f7f79ed5ef2a64d872b15b58e48525d48fa2e3217c8e068340fd50afab31a65c0f82759a1e31179b577ceb25df96cb970903e5b1d582ea9736ad3988deac3df95a266476321f5d64ef2a457591fe539d8f5786d7321ed7a3c4957c191aa0cf0193f265955c68bb781683b2cd3d7b509e3b479f2c0ea98e7690fcb03e5838f1ab5e789512d7610eae5a64b9a0f5217c8d0b02614e33aabdc1bd291fe3844c489a042cdd48ff04054cd468ff5269e7dcfd53cfd162fb5e643aafd2659b987e534d8d79a73e5dad5b1c577ce92bddd50b9381349b5364ee59e5ce054b35c2774cf956854bdd169574dbe471c8ec7cb3973813961ddd5d6c6e5258b3f486d22d95368ffc28bce4643d1cb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b307 : Impossible (0x2000020008000100800200000000000000000000, 0x20202222aaea220000000000000000000000) :=
  k 6 9 17 0xd6d76f15406d37882caca6aa64ba5b7b87f613b38a4eb931b6b8c52bdceb932f9c0d52f6b14a295f565598ac9e70f72e4fd39b1b6af1182d2ba4c0d4282d1b30eb8501a03703755f664bc908e16bc5314c274bf492dcba58c88d0bc6e391f295fd48b35d555f295e8bd5d26181a5ca9cd24675eafd75b4d955f33d455a0da2eefbd4d26b0dbfa6690ac74b6af41a23f27b9deecce46e3655ae294a91952739da77c9d938bf36f5ddf25336da6b6a9b56e3626c335a29cce5898ed5e20daf35a2f73b9418edebd89f0d34c9741d16c3719af5f4798cd2dc46f59c0836bd69c651880d4ebcad4bd89f5655a381d64a8b34f8adb83e1b27d164cd1a264f8c1f27ab42f951eae0b918337593eaa2d86d2fe572da7cbcba7e5d3e06c46e4e361babaf56eb63d572e4b3daa7f515fc96aef3666c73d1da75e6933e9d660b626e3cac59a3f507ead576db15e8c17c90698d3ad468384a354fc8063946f61f7cfd3028a6834d9a34887c4e254ba16f36dba2a9b13eac94d7411ff588c56e77c81f056ff519b39e789048aa34293356e5cdf320b2b49acd40680e8bb9efd702c59eadbf62b18a9bbddf3ca7aaeb488170aa378aa474e1217436480b46722df60b0594cd9b961ccf6a2c4407b501adead866ab4dabf4b9e2c04c6e28b74967c13e26f8a52cde81cb5266b05826cd0e7af39502e72f446f993620c2b1fe81d79a7025530e75b77bd500ba0dd19a832594f7580cdd6a9966dd5d4a88cdd4d9e84da6cd00cdd59954d79a3cb39f183335aa705c299e174ed9f0bcdc71ce4643 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b308 : Impossible (0x2000020008000100000200000000000000000000, 0x20202222aaeaa20000000000000000000000) :=
  k 6 8 13 0x2a9f9436eadd1807587dbbd259f71da835e99f349a2a49c56fa4367b5d4d8a7550d72058a697ee579e91a8f4e72e5b7e91a86cd499adde09aa7201295f5027c73304dde09aa6071ca568a314dc979d5293fcf544d03fc73352c86cac26f6553a5ec5a0d6075d5bad2003dc92d01f5100cc3d5ee69579cd6f4d19be48fb5799aea237e6647a2bbda6c8ae837abac8fffa9cdc86c4f53cbd58006c81f2d19f0dace53a9cccd395d599b7d0c4c326c8ad4b25a2d39a49915b6d6db15a314a2c59a72c5f6d3d3467a4c95c0f70488c0c5bad1ef0301be11463971b5f3e139b9f8304e9c08096eff49cecbda9ae976aa6c53626d4c4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b309 : Impossible (0x200a0008000100000200000000000000000000, 0x200020202222a262220000000000000000000000) :=
  k 6 8 15 0x89a393ad286f54a77d5aa5e9497eb25e9caee59a7698ed43f4b464d6a783f5b1ca5c2e6639b4eff713679b0c97a8d299119150d81ea9573efd5b240fd5ae379a15bac0faae76eb073da2781a3a1ae594d4b79a45c0fd2e4ba1bcbb4de6ed14fa7911d64a35c9689cb0ac6bfca9cefa8fcab9c944e15c970e96d3d4d1e55db2158e509c6e5b0d29caa57e590359a469522754b9725917eac332bd5e564a15e7895d870ccd255456b216824c12e3e5ca1a5c70cacad1cf0ca8f2b8e64b97816136172b73eac77d5a2c122785b63b2825b8dcb82c732012e31dad4026ac394e3d1e0de695f20b2e7b8e8b3da0cabe112ee009f5685cb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b310 : Impossible (0x22020008000180000200000000000000000000, 0x200028202222a262220000000000000000000000) :=
  k 6 9 15 0x3c9d76ca37b3e6889de50e3c4543d76d925423223afa9dafcb85a58e4467b479e32276fd9ef3b799a8d26c4da8cc93ae44ca76fb649d10f227d65370ba992d4627cce699d669a8fd77709f374679f6496dbfe46fc676fbc1aa7b52274cdb235f9f1cf3da6936dffd9fcee51b9d3b7de67998131cb27e95df72de7296208e16b9e7b489f8cf9e53c1b6a44de6f3334d46cd285fd654f52cc93dd80c06cbce5aac804707b69953ef325a3f736588e736c52f1813ccbb799a15fe8cba160c1dda6dc2206a70ced48f396ef206879e67093441991e7995e0de39c2c7b6eb47845f6bd30d7c992a3aedfa7f2a3bce16e5ef30ccd128f311e6669e921ce6e888a079f8c09d2d1bf0b5279fb219715d8e4323cc2df6833de7f99a7e4731cc86391e7e31dd83841cf920f97c113f2a31e6d4c2b85fced3dc953664985d76c7315e56cdec4f2c2ecbacb70b3cc77fae99136cbf2579c2edf62bba5b77c50f6f9617bcdcb5555027f99bfc6cf1899f31c89311a988c72853dc950a99e6d43ed88ce41e63988d99a7cd89e6d9e21ed4fc72b41b9ed3eed411916e3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b311 : Impossible (0x22020008000100000200000000000000000000, 0x200028202222a2e2220000000000000000000000) :=
  k 6 8 14 0x11ba0cbd2d9aca8749489d2548cd3843a9ad592f3cc46fd79aa66e394c2d1fdca890308316234f6b504b3da859d68f724bd394f4e37bbdf330bc9e4b45dcf6b4db279ed22d22174ce467932fb7fe48673794d9897d5c3339aabab4d3d4556bb2543c97a8aa4bc3d92b92d3a8aaaf664f6b1fee97061ac05a1522e933274ceb3e973f568c4b85b97b14a4eb73ca5698a52f06f0992cab21e730594eb6515da479f1b178ae7a86a764d7cbca7b7177059c423ae144bb5316691234d6ae6b71f50e4976b953e5a27f4f549713b16e31ce3fed48aaf675fa74e6c13cd10e15e4710939fa804249b44bcf380ccab2570eac5fd305a37ca814957dcfd2e7f4b134e496231fee9da6a7373c779ad173c289fc116fabe90be575b8bbb5ee7385abfc168f5ff48583391cb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b312 : Impossible (0x20020008000180000200000000000000000000, 0x200228202222a262220000000000000000000000) :=
  k 6 9 15 0x42b9f4eeb6bf64e2b96c971e53dae1615c72cd1ba3a26489fd6a91afce57c293c69198e7c82f250af231a45817d996797648b71e132afb3f48eab9623effa66931ba55972f99d875c0d329a0ae5fd784cd385edf3e5cfc2ee3bbd84d7629e16928fec46a0f6998d73da6d14976b8570971c60584de6dcfd4fb5c2f1aff351bb688f4ab28445fc7f5cf349ae36bb91a6d3613415cbc27db6dfe27d2fcf8df2d7c872f6ba1a3582db5e8111bf6dfa634d32a445fc7b37c397f5e535a6a996e248469d2c2c15cf7676fdedae7ed0fba935399c2ddafa953d46e79dceeefae7917540d5aa59ed13f3773c8a57ab31a4503b9dcaa9e57ab81a5cacf7055672cf09ead8ffbbcedb2ff6de6e25fe70951a6bee5aef55cf9edaa44b2df71f373affe25be5cf2a224d794f6b652af2e5d3eb36785597fc644c16d7756f8a4456f6b4c6ed3e676bb3cd47fb9a90a7673cd4635e6db3f36d76d932772df39c2266923fd334a1eb4fc894d6d66929a8ce40d013ac9177247b9e11a53965fee6d7a3ca7db6f8d4b9ff2f73764f3faceb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b313 : Impossible (0x20020008000100000200000000000000000000, 0x200228202222a2e2220000000000000000000000) :=
  k 6 8 14 0x3b28ded96aa91272df339c46599d723851cfae8d269df346cd798e5191cc0926c2e979ccabb1b6dc16ba9dff4629ccd72cd69a2aa4b7c9a6e11984df0b4e5bc8f57ef86126d74ebced6af657b6d91b2fa9b07ff397a7f4ed7b875ad7f55e7ac17230668a8a8ad771af34502e6b966439e743529c014b7b1bf45a639dbdcf9b649cf2ce188ccd6f3e447592e85edfd98678bd42a9a05cb33ae16baa2d474867b59e7ce8b8e59daba814b375912dd19957636d3f8485a44daed6dba9fb48cb391f6526dad5ee5995675be44696cdbbdb36af7e33cba896798e6926b72f6f457b812ac1e040cf574e85bb259ad3ca65374f96e0340f8296e55d8d23f48eb3cc83bd6969b55a134a6cd156ea758a6472cf09e67cf6dc53232a1ae79b13 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b314 : Impossible (0x20008000180000220000000000000000000, 0x202020202222a262220000000000000000000000) :=
  k 6 9 13 0x32a9cb2859666ba710fc1c50535dfeb6bb5a5781e39ee4f7459bfcab99d7abf58a580a6bbc4d267f5b5a2d453ae79e0f999675259b2f01538da379cd618576cdf3636fbe4cc698d1fb5c16d9f44758d60b416c80e39767d2d175c92e524dd862cc369572cb133cc6d418532c871f3679f70eeacdd3b7d739a6793bf6f3cfdec3448839993867d9b60e70eb4ff3f41bcc76a2cc968e70f656cd867946e8b87e674c3cd9f6cd321de94aba216654c0689dcb94d32ce4b852a1cad36ac268b70e73b7d2e5f37877234c8859badb66c371965d6e0ec6b1f6b3ccdf87e676a735876ce99ca221699135876fb4c8d316615dad9e737a6428b302fb2cb51bab79ae640e63b4f6a9735cc86a4ae10b0a6c38678ccb36ca607fcd4381b459cd3bcd33eb8632aad0e70a13439fd5aed944839a375b6efb459a265e19b0ecb0dba796fc9d2c148b81a1b519fe498c3f1d16eb0c55ae179aad0ef7b5568b186259338e58d0e0b00b8a77bb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b315 : Impossible (0x20008000100000220000000000000000000, 0x202020202222a2e2220000000000000000000000) :=
  k 6 9 14 0x758a6af2b8f1f74cb63ae3fdebe2ad71cc71c6ebf59b3b6273861a80d58a7b963f2daeeaf0482719dae9561cd34e7cb7b8ef02a5e54211b938f92e79acaf47c9a3e5bb9e4164c9c3316679dcbd72e78ae7a771dc6cc1255cd60b9af47c5059e240f33c572c9e459a38506028bbdd8347e02af9a62980a99a82e09bff6fd69ccd9daec162e5ae9c1a0e6b9cdb3e9659a9339b3b719ed70cc924b40764b539aad63c78f9dac135dee7a7b9b20f1b6c335f96f76f4d38c5fad7af35b0f73076231bb9b216735e8c4b0e6db54f2496fb96ad568d7b5d4ec8e549ce4d6e0e532c5245355b3cdade99a7a88c52fcc2e68c39aa5465f3cc3eac531661b5d5d5498e5c60cd3236bb670b769490cd870b618c735b0c0e729bbea931640d52f4c61c53bdd966dbba644b30e2adb5616cc530b58ee71670ad3b1b230e3961b679e0cb26b43982496a9325a05cb38a6eb6e909453ac7776de1623a5af2b50a470cf6bb5db13 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b316 : Impossible (0x20008000100000200200000000000000000, 0x202020202222a262220020000000000000000000) :=
  k 6 9 15 0x55b896a2575cbc69ad39678d64cf8e3353f399afa506d77e09c74be0a99d48d1a64257834c48742ad92dc1caf3d39d3d327c9ea998e59f661ba2a298aa6396afd2bc319b4972b066b4e59ce66f848de6396f8ce7990fd27354889e384884304d6d6ac074a19f3897726ac323dc4689745f570b7d36c12d8a16c2dbdd9d6e399b4c471ba556d4a327b5c8dd6c7745cf45a37f917395347d5d679768e31cc12912f5e156431cfa7cf873c85471cb8a38eb322b3b4cf3ab54fb3a4f731cdc7a364b9e72979573443c67c348fe1445bd4bfd8e5cf2afe9b7ffd5deea38f47e993f2b8d39f0d2cc8aa4d166979a2c7321daee59b0f19195e96e3a0183bb45ca4bf048ca7aac3eaf190c229e33df43a52fd1a9c93b8d878984b0c7765356b98eca974bd7855a2bdc06c7701b84bcdc7392a723ca78cd06950ea4fd99ccf32ac949909526a357937c64198d35a7abd993b8d876bb2ce2d74b0b5db9629d5aefe1e7546fd4f5719b0f6b7c824f92c3acd2c7c673cfb33c7c9ad6bcebdbed77c36d7f434c92319b0c7776cf326b56be339e3adfcf83bdd36cf6bb5deae37dbedbd6718a5b0e19b132ccdfb9faec00f5973f931fe91ee8bcd899ed910cf58737684fd260b85e7337c84660b5df45029e7f4cd34aa35a66b6af1adfad872cef6f5eeb35a37e6f7b559a96651b8d69307c8abe723dd179d4da9bf5e45f30cca799b0d4bd2313d5af4faf23558eac4eea59add4a73d670cdd64e59fc7afc085e2cdf87526a342a883337b96bce59e3335bd59921e653bbad53c870cf7235fc6b0f487b7eb90fcf69edfa6c352c4b47af43df205b9c168f51ce516b1f4739aa6b431cb3bdd873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b317 : Impossible (0x2000000000020008000100000200002000000000000000, 0x202020202222a262220020200000000000000000) :=
  k 6 9 18 0x4b778a8c8ff4b9e93c9a2580594aa39201b24e41df69c605aa5df4f3adf3b78b32986d2a32ed7373bd79894f375ba46b3943b8c0839ab399b870cf570270a2dd39ca4af9c8111eb9ed7ab596a903ff7a6caebb585fc87f5853649df347932f791e15375a8785635db34a64b4286b4138bb23e90398274f60035015069d395ba53997cf3c182d6043e4ba586ab9ee911d2a1f35e3466e394cd490d6993739cd70559d7b5db36268a77c862fdb58877cd72b9695524e85bac736182a53d53ce3fe4ee363eab1313da2dca22dd52aee7e531fdeaaf31f62956029df57b45526c4f92e229aae28bdcfd22ed7e9abd8948d62293ca64af9ba4872a2ea42f1f6c37a7cb592bd46917d196eb3ca559a64654e11264d91b8d867973c9c8839eb3a54afaa29c1ea9d6d6c4dd68f3ce57266d6c3b67795ee00d439c2af74a720127972dc6f98e01453e5e5abceb9c9538513c2b96e30274fa5c795e0c5988d6e6b0768032deac9f54eb6837e9bbcc113b9ea9966d17e87fa0dd1779d56692a68344f54abbcdc794bce540ebc2bcf683304e0455e754d49a0d23c1355d898168b40876a2d926023719ad5e15f0a2cf2b8e643967abf7a255e0e77e9f2c85e66d78d974c497caf5f192219d7f5a534c8df1440efd3dd75894457a10cef96789d7d73cd5638aaf4df6b77d6779cdb2781ed6aaeb1deb383627a759d6625a2dd52ac7deab82aca68baae3d672ccd3e1ce6973c73b67e9ea85b1c71a67af961564361e73 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b318 : Impossible (0x20008000100000200002000000000000000, 0x200000202020202222a262220020200000000000000000) :=
  k 6 9 15 0x2c966798305a434679945aec36b99a098ee55e9f4e5fb37c6f4cd7e99ac718b71a2a31bba2a910619cbe39f578b07b648d879ce16cf754a9329ead1c95e8a3ff8e69c9e643acf5346cd7799af599ade68a9cfb3a4d16b3d4d158baccd7b4ca9f0d9195ed9bde386b50b7b86639a73ece9371b0c7381fe5cae54f9704ed92c9c2371a2a2c17248aa3cac59cb3559649e79c2eaa7996725b8cf3d79e479c00aec6b9f06cb7d2ca7278d42ab7a675f9cdaecb9eef784fd609461794a9f6b1a9e655d8db5a6795fb2272e394f383e96dacf351ad3ccc096612d54f0aec6b9f094df3b82d9613755965331aa2f940feafa9be46f9e66385cf2dc16dc6b3f33a4eb2ce8b92e16d16d7e52eea7856358b34a64b77337f938c0a78f97cb8c09599cd43f9ea5ba57b95746b75abdc128caa6dcdd7cb170be8ac13d7b7752df3445c1669312e52f5c13545e10c332752f48c4e738ff51bacc80b252bcacdeecf327d667b4862c718670b928b3cae59873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b319 : Impossible (0x20008000100000200000000000000000000, 0x202020202222a262220020202000000000000000) :=
  k 6 9 16 0x6a6af4cabb6f57f5df388d3ea6eb8f56c5b1df6a9e4705398b7867235bb92d4e5ff798438adf2178d1f2344e0bf486dcc2697716270d3cdc8715e5351a4761be5d6f93170af0a9826b85f254fab472bc5ed3629556baf317d90de9be417a5e507f4cd68b3910cc39ccdc7ee6ef11669709339a5c6c3239ad7a757913c54ad3458f7069c3c7ff2361ed79946f270ca7059c33ecf6686f56d2931ddc2538e94213897e3558eb349792579a938a66b652bc9cb861c9795f6b7a6d344f87a9c949fd7476f91c33259ef335d5198d36139ea05eeffe4a4be3729ee09c7ff52b9dff587ccc19db94393cda56393cde780bcd4990c39b133da39ba1ad1428b462756e96add3b59ed00cc13c7b6d98b193299a466d4cb7590d86a9c241db2348264b1cd21cd19f9759162d0d384e170f226c4cd21dc93b874eec39add2a1eb92977c27070db745909a1cd19f9709a70991189b287036e0c36c9ec3ab9af69953e5e581c9e99022935669821a04d32fe1207b9c3a379ac39eadc2f3cdacf32bb7a1796d98401032dcae1381f6628c4e16a770a61e72439ad86e374cf0581c34c90664f4676bb74c2a33ca7d90e737ce41ea24836e0d92d1986d338b0f6c1ea169e66ccb69993faf2264a1deb22de4b9ad964b95e2c7cc1c39e1302fb307a85aff9ebe4fa9a04e5be296358b3bdb5356869108cecb7cf961ce19a53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b320 : Impossible (0x2000000008000900000200000000000000000000, 0x22202222a262220000000000000000000000) :=
  k 6 7 12 0x1b93a7d49fa82782d02f060d5877943c50f3862be16984d400a87a60531245688fdee70231f08afab05b0cc5f3f57230675922ccb9e8709e3d33e895ce95a93be49d5f538acc9c2f9d68c992f2be30592586d1dcb9ce8a207d459bdcc9e3ccebace105247c892cc7b9513b72ba4a871ced7161b95c2e81562bb8c47aaa7d854fad8a6a0098f361a53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b321 : Impossible (0x2000000008000108000200000000000000000000, 0x22202222aa62220000000000000000000000) :=
  k 6 8 13 0x1637412dea2770e06d9667ccd588d4ea6b57d232d4eec0e9bcd0ef2cdcb79b3cc565bddf891f2335d12a64dc6942c9d7627a37552bb25899d3350ef2cdcb7502fbe79a961b748e953b5ef34399337544b5039fd7892cb5e94ce9d96eb653a3cc92d3e68765a45cb375a7cd1a4d869131186c11ed4ef04e47e761ad4c33a7d59a58f2713cb2e7e08c8f541bba993a1cb2df7aa0979b24f8193567a36b204d97a94b94d053f376eb23eb827ab41f6ddff0f1285f3c8f5756f9a7352f568ea4c34a763 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b322 : Impossible (0x2000000008000180000200000000000000000000, 0x22202222aa6a220000000000000000000000) :=
  k 6 9 16 0x11f426bac8c2980d93a2f26477ce46c9cd9f33d57380d73dd6cbb5dc78c0b5f753514e807db6eb1a696ea251dd88fb4dbb9e46c31cc97864be972ad49cd96cb0db94d4a5a315e460a73562bb92b7b7ca5e16096a9be4bf8c1a66f325c3bc536a9184c94ef37e0cf982ca3cf55399b304c2e52960815d65fa5ca956e60ee52361d8e87cb7dffbbac771a1f354a892633454f162b3acd64f82cd13ac99e1e391af1cabcf69a7d2e33e783eaf4a05e7a54f8352c72a7c3b9e89a8d1c9be29f563325a6159babaaf3b1dd6035893b5cf03fd2a352d5869311973e17991af1ca3a8c06e5f05e332cef2a736a2668aa7e38cf738dc69c70098241354f151759d22a7c1c257fa72b539a87702da9938372fa8168b09be901b15ba85069e330daace299f3f4ab773e88f6b9d868b4475d8c072cc26c809b97e2fc477ab8cc12d5430553c2f51d7593bc09e1ed953207d671763bb4ca9f19a8df227009d7ff304a77c38a7ab3e7d4c53a903895468ad0024af627592bda869b2f9e46a592a9e4940a7bb0ebc540d575e08573d4f31493ac072ccf6c70f6c72698e6ea4945b760b453ae1542ae0b2baf69a0c536186bc8e6f57b098a596ca8b698f3619d3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b323 : Impossible (0x2000000008000100000200000000000000000000, 0x22202222aaea220000000000000000000000) :=
  k 6 9 19 0x5054acd9aba309aac3612d040bc612dc9f8fe51b93f8af34c0e7cc99d0d1ebf7335e9e4fa4f96cb850f7628c92d10f3818253bce4d2a74e78359bf7931156714e6b6a6a94e69189ecd34b57db4efb3d11560729bc229826b74c57648022fd5fe5ca8968079a04917ead398b3e5749816757f926e8b63ebd15b98d3752cfdf745b1c56591675f87fe498e92ae163befb965eacf980c148bf5e03416a3e4c225d6e3c1a0c19a2dc53cdf2a03c53a538120d122e048b46ba207b535181f148942ef538a40b41a96496af2b6a89935eef0be488353c11245365d06000b6c8121d121780dbedf853f8dbede00b01a96e59a80a2fb6a2d1a73784d03d8bedb77a0cd204256a7472502cabe134a9a2aca8f8d0f980e2984d03e0681ee582f8c00a03227d587309b0517df73612d9c967d2bba0db83beea917d65cd9ff3054bc03a821ceeb2cefa539e02cea561b48975df36ca51b352fd2a70275c1ba8700f0db8372f1d1a758b28b6a603514707453dbc3e0bd2e48b960e1345a8c06c9556758e714f19a3d5e4f504bc71660c15005841b706e5a2b8f39dec951d16c984c170975f1e901341a6cfab266099d92a7f515674cd4d68be3ced53c0f9da7581ecbb844acab4488884dd2cab71d8d89cb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b324 : Impossible (0x20000008000100000200000000000000000000, 0x200022202222a262220000000000000000000000) :=
  k 6 9 15 0x179a5ba59e5cfc1390ce96e92b17a14db36f9b3641dfe9f4ccc98971edba28d7966eb452e14be3f81ac4f1c494f8673cd8984d09bcdc0b3387c29124f09e661b8126499e660facc4df06e9d56a0fe98282933c27e5e6df3b667ba9e13446e73d2e5924dc76b6ba7e73c255ad971d66e06e1f9cc26a3e1e0dc25d29c1235e667927f1ad385baa8a64c4b4f6b7cd4bc1b6b7cfc6bd3b9d9cdb5e6673d2db36b9ce59a25137902f9cee776b593e6091ae679df4bb5cef2ced7689d532e24a5e0d75e3f8e868d773b69b9df4b9e675a5384f0a1b3de98035284b699a54bbcda6785b8e55cfa7f94a7abf48ffd4bdb07faf35cea269ccdfac4bd1eaad296f5664f39ea83354c99cdfbc573ba2c17f5e79db344a711264d06e91f6a97a33dad4c4b79a0c9ae8a64dd589a93866eb778a7f2b4c0f05e0de52275e35db019c25537555aa5a9b13967436cb41e8a036477475e7bb25b2a5b66874cf57fbaadb2c3cd4c9c09d0f57571f01352eaf664db23c73f533db08a7fe6eaeb61b853a73ced7bc7ba73b65c6a769d8664f3351d331525bbc099bb4db65bc5a04953e6236efb5db8f16e2d320131e757bce7e953dd5d6df6a79b3753e625a5361c4d2aee016a57c779ae761c2dcaea04f55f33e367c5b7027534049714dd6d9bef43d2cf699744c94cba902577d12367e991e9c3eeb4b5677cf96e1f20cb896ae92b3d1a970b6168572b95eadd50ccbe644b61a5379b9932794c0af65c3e26a8cbeeb71b29cd4a2afab4ca5266ef1e665f32adf52a799322f33a756e251cda999e5ad4d89f0f14f369fc4d56dabe189fad15abab13993268bd5d46f33d4c4e4994f548568665c48f6b5361c8e19c13 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b325 : Impossible (0x8000100000220000000000000000000, 0x202022202222a262220000000000000000000000) :=
  k 6 9 15 0x16eb2db92a1f35dceaae7c6625aa993e55a01f73358aca54b35ac9a67f54aa58cdcba209b14dc72cd1645b7c56212d1641938668df745878bfd104f73ca59a1deef72f4f1264c499319c331664b717ebbee3926f7ddd6cd186e95115e887bdf7e55a3d359a992a40dbbe79a779bfebd1baa861deed53e14e3585ef6a5e6354ab7167fb5e834c72e79824cd0e6bb6a334e9361e3312c154e37355480feb164d334e1c969578a7378aaa54533dc8d3dcee6f762cc074b4c1652c17b9c034d077cc26c577a7f9fa09bf7deeed6d52b1cb9f7592d00c50582e1cf1a78cd872cc39b254b8d0268739e6e65b8b3dc8ae1e8b699a70b1582edbf2f295370a94ae59f29a70b82526c309b7dd932ded8c31553a970e0b1932dd496c61e0d53818f6de79928f79631d52a4e8b09b1cc6f2ded84b549c53bdd84d0e412968d0529c1a07385b04ef9f2f2d5695f9a23adc4b754ea60923b66c3c5db13 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b326 : Impossible (0x8000100000200000000000000000000, 0x202022202222a262220020000000000000000000) :=
  k 6 9 17 0x216c2d72dce8ae14b758a6e98ae0a5412b712eadd54f064ffcc17d5c5139d6402778662ccf2a14aca784b9cf8f134cbf7799bb831e66d7b87966b4c6bdaf46b11a73b73bdafd474cf574f522556e349662cdb3579a5c0d3c5e890e5cfda0d33a63b5d62bc4d3aeccbcc9771e0c69db39da69ca6d9718a8aa0f08e2a366964e13dcb8c936ea2740eac58537523e38a3ce6c34a6a3729230092a6997dc6f56f6b49334c31bc4b25c18b96593114c69cb3b5b591bd8627e930e78e66bb9d32cc2dbbd92d5670b4c9c3325a2ac3c3e16e9246c4e46a2f5053d26aa96c72cdb762694d5d533f299eb9f28b361a4c398964b4deb2e7de47951bacba8538e669eafa479d676522b6c771e76ccf2e764f576c451ebd0bd9a55e072312d879ce06c0dda6279664f0cf4bb2428ac8da64cb265e19fad0ae2ac0c9b1312b66aaa726e0465a0b25ea76bdd19ea947a5a57f4d664096499184f1b3dbb666b0238e7916a27f567cd879ced77a3a59bf7235f0f1271daad7c1aa7e1e0dc1a35e9804d129ce53a9be6a5cb0c6391e0d732093ac57838f2d99a9a628e31af2cd8694c154f75ac2d9d2a50d7966c4dd58fc06be1c92671ae391ac4b96e5913f49873d51ae735d58f14e0e73538c079db34aeeb5d528c99644bd2313a5b779670b2c853560a588c30f4a85ae51492ee74aec42502e01cf0634f7235c3b8972cc16d6dd67798b533d7791a34e5804d2be73b5d9b3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b327 : Impossible (0x2208000900000020000000000000000000, 0x222a262220200000000000000000000) :=
  k 6 9 15 0x24f922d63e9dce27d90f2f29cef2a5f0c946b869156f959689f3f49358f107299a4a7460b1384e72ae7010cdc692adf74c0fe5a2793190678b4c9a262b4615cd685bac5e079af791e384e7a9abf9975be469922b7526e9cff99647827bd71cc640734d1aa20d718f725526e0a5c7e4034e6658ad40b960836690017fbd82d6f4e19a40e35b98cfbc0e8009da5030e69ea90fd5b92d1771bf5d4dc6604c97ef5a619932cd507ba8d019b139d0e3265e33e722e59b2e834c297c5e296b0192adf298a0ae768168b40f31ca58e9ca18f323eb09acb24b4582a76044dc7a3818a42f22e07249126b14d17c271de70f950a1ee4cff9aad75c7daadea60ad6f5f17080f34f147b800499a73ba6aa8360f37807a60c51b37ca8522dcf080734c1bae6c4e743c5a3dc12239c19ae699281397a0c43def259226e34e665cb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b328 : Impossible (0x288000900000020000000000000000000, 0x200222a262220200000000000000000000) :=
  k 6 9 16 0x3b4d5e9e2b1d3983256a0d3f1397b08676580dcbd81160b429b262a9a24c982d6c857f36a99ad05a0b5efea6a38af4703a4a25d50a33a4e4f4664d7342cbae74b05ba341c1e46735e80c71aeaa009e26ebf0d39dedd1a592d9e85a24540b8aeba60dca6e9f936e9bd3419ac3344bdec13bce5079f9922de9badba79f14158bb7d2f471cd1243948169aa97c6b9b001aa0c577bddd8ba6a35d31c727dfa59150de990de2e040bdc69169cd120ce59bab04e230b87a64cc568a67ae6775ac056bd36e62915c26e1028e864a4cc2ec13bb6d508770f4ccb2aec64bb7193264b944a9cc27e597a68354be27a38180d120791e0ae5d172ee345bb8ad51d0c2b96e0a5951b641709c91438d738bdec3c576c09bb9646809028e876aa72502c8b82e17922871a2d03cc7a3818f3b5022c99fc3b5ac71ad3d090797fb4192dd16a843db2836192a1c6b0aef6967fba71e957bb550f4ea4af46c459be97fcde99338cde5c27375b2ef4ed6699978bac8dbfd9840dcd92a3a1c0e6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b329 : Impossible (0x208000900000020000000000000000000, 0x208222a262220200000000000000000000) :=
  k 6 9 16 0xab50f7dc67b55a79913fcfe1de64bf890795a6889f64037cbd4c9751f0ef32a85de5f765349bd096663bca240bf18983c5f4216d083e94d663a5bfca9a4cc7317aad33db3d1c2da1f0d6864deb1cea5c7df8a2b9cf2cdd549d5edd5d6cbb14d7a925718e73f625a2da8c3473cb332dd4168f383e2cd78a4439aae59d0fd30c94c31126732fc80e0723353ee1489410decb71b0cdca9734927f821617b952fc37ebcae3989689a6f29a66e549c8c944f4e75381b8c0689e8ae64b22fc0c52d5249fa8e3818f329bd5f4fb6eeb8dfeb4fc5aaca6855b329ee2d5feab5269cf160272870c91968bfc4f712c9ba99f83757dc2a49f5185a735cc9e0625cd7a3bcbad970ae6f4eeeb74e25ba89f57a59c2d43cf2b4964d34e50c198e716ead335255ec73abc4d4b8e6d9e8d566f159e7ab07a6743326c3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b330 : Impossible (0x208000108080020000000000000000000, 0x222aa62220200000000000000000000) :=
  k 6 9 15 0x2ad714072ffab97a17da978b43b8d5964a0a358296d5187372c3686d21aa5d97c5c6d522561857a1ac2d6ff6c93481614e8982c1c6899dcd1a616fb15b22891b688a952f87aa35e260face853040695fc20b9a61cc55430f99d8dc6e1e28f5c8ffe374e4348f6a590dd1f5e66d94161cf153c8b90dbdb3421a14e79873e2c86a9f4358727c4cd7e6fab54faf05e153f5f877fb0e7632ca6dbe69b5ef53caf0a799bfd340a0777daa7957a37dd897ab63aca28b44b64997c6d1292c397fb2c8ee55f27142c9316b0db737877fbb1c131daf4022cda26a9bff92e2629c130e659548d2a7c73dc3ba12ff647d0efa7d561c13b1d295f2b6fbcad83857d1dad0afa087659fe6f4726c96e2539745c1c52a9beee866a843367ba64cef5beef725b6cf05a6566c0fc604d9345eb96bf5f8e5567e29e68bc0549689e2fbbfa68bc115f7705bd6d9f3cf3e31582e09a97137cfaae34ca64c6a21304e56cad4183b458b726b371824f3067c361db33542ea2a72f11a8342826fb4f3ef464fd31304d93639cac859d131da27aabd70a7d4c8f699cbd00b77a03009a29a55357b166fbb7572fe942814342b831d6ab41e0dd566c9d66bb3e1d8e28d348bbb2cb61a93 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b331 : Impossible (0x208000108000420000000000000000000, 0x222aa622a0200000000000000000000) :=
  k 6 7 14 0x1d56895892f0e6a9f3caf71696ac921cc0992d901ca3a5f692bfcb41a1125e8b787259d8d42eb56973a8619252f96073d559ac75aec6b9ed32c62f1365d8a861ccb3763c5af4b1af7877b3aa997433cb8db4871470491b63026c582c1d08143bcb74272cc6e4d555646aab4f138fdf048ac46dd259b66861ce29c6726d5fa328e9f04f8b56f0259365ab3409c5664ecb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b332 : Impossible (0x208010108000020000000000000000000, 0x222aa622a0600000000000000000000) :=
  k 6 8 15 0x525807795a596ac2fd1fe54ffca9e4dff2a7997e4c19d2a100d72e79b62d172ed78aa0cc06d85060dd131d0c544ec5a5649d00cd26cb70ed78aadf673cdc2d52d121a27a065b5f99a499663878be7225042c198a9e7d1c273cb3165c9a17f952cc98a9e7d7367e3a96c591769b396629d264fccf8c06b081b3dd4bc4e0d12c7cccd7f1d8cb314dc6880d8ccf3b11471d243bb0526523dc2dbef998a6f39a7b95aee48ac47b9a1997998a18c19a8d2cae56988e852966c7a341ccdf3910c39759a45d4b32703 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b333 : Impossible (0x208000508000020000000000000000000, 0x223aa622a0600000000000000000000) :=
  k 6 9 16 0xb6b044da50f74de9e2b9765a67ff3060cc36cd7dc9e4cb3cd0de99e6f9b97a6e5d8b74925c9638a3a5819f8321ac11229b4da67e1c8f6d5ae417f9d072ed7ad373e59e6d97c97b5c6bd38991ef2d4b0662b7eb7217a242f6ac39fa4298679ff4e1c294bd1896d92c9e6d0836907d6f59a84fbb0b0db759e5c9b96fb74efbd32679f11bc5757345439b05aee9a0d6079f4272763b4b10310b068adf49125bc55479e2b3cdb30662b456853d609f6c159ae14b3ad7a37db675bcc9a9645a26fbff22f71bace16c2d9e6a592933ead88b6d803b82e334fbf0b67f389ab5c465e0c52e3786897276374f15d45344f166678b9b1ad683b4d9d66ff14b25b77c533272b43b8b1806d6187fca979961637acb2fbf022cd56052cbeee79e0d48b314cb6b0b1dd6b99e44d53c9288a4c2c6b5e8e06b36cbe0f3957655204a10a9e2d41ad788b292a461965f6d6d0ac15c9a96f58a5ea9284cd68b365b027a918775e6438a76cfd70eea7266595260b24faec2c6b5e8e56957304378b04c0d53d80e6e3436856a5ad664ecb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b334 : Impossible (0x208000108000020000000000000000000, 0x223ae622a0600000000000000000000) :=
  k 6 8 12 0x109bae5932cd2a484d8e09ba5021256799a9aad609426e5bd3a542e25995bc8b9a66b8725b1942679bb3c13c14a56cec35acb2fb9cb9e7c4bd18a9e7e2fcc9169464d93e792529afca29ed09666a97dd3bc89e4494a5b972a271563c56df313d28f364913e543c352c552f41e0ce685f418af3a4cb2478b279b155bd4b22ec60ce934982f8a9334ba2d6e9e0e983b93164572c69a47c047c894a98a5a22e008cc68f904f222572f032268b0915b75857036c452074315b3f1631ddaa0b23e9456b562b7c98966913b5fe44ae56b970ae55d0a1e7e2b83da6a85662d950a7635acc965b162ae9e39834adec5aa4afe167a1a56fb7103e860bc2c782078a95d69f16e884c9ad6cb493cf90ec87a64f450ecb41873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b335 : Impossible (0x208000100880020000000000000000000, 0x222aa6a220200000000000000000000) :=
  k 6 9 15 0xf4a28b7057add9a584d0570838e0b1c02e637ac55c30ed695e2cfcb0500a509da408c6b485ae38182b9714a0d7192dd412d381f90a70f9cc77bc99ff441f0c1544d6ecef21b4468d7e271c0dc6b1f87cd16619bd46b91ae35a9386ecec778335a57d2a29d12bdf24dc9b8d68c902f578b695ee2b9a2b89278ad1d71bbd75ad842d3bd09dd3c1e5928ad04b1f0788cab2da6a0798d691ce76a1ca952a0e909e16ecdcb54d5ee391006bac9701aa5bd6842ac150b82d53c16a9ea35adc6ad300a40f7277b4d9873b640dd2e99bd4629b6e9ae93fa6290e639426059ad2d7bd85d74b508f434e76b9783ce676e0d07f5d6be18ad14e1711de78655bb3b1ecd7a165b0b259abd84d51980e60a675a3b38a61b4168f771d254782ad5400f711ae31db0fd36e20cc613517aca896768534800174b85fc6b5d0d456b45c6c305574b31b93e5b67f0f78701b383f5d499adf1ad6eac385fa6371af0b8dc964899bd6637a60a01ef051a64a07c1eab07853f01cc152782ae06c0d1a739410598c134b01cbe13550aec3c07369b0016defc873d30603936663c2c92e9e230b25faedccb2a374b726835aceb2ce6d049b9d6a5d72979d772c6b5ea40eb9024adeb35a940aa43acb2678d634ed49bda98fe905f0d159ba0549d597759eda264b5e2081b8d7390f6a90783fc8d773ce4a9cbb33bdb65c798ed41e962ce8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b336 : Impossible (0x208000100800022000000000000000000, 0x222aa6a2a0200000000000000000000) :=
  k 6 9 16 0x3ac5775a17bac0d4b2cc1dce44a2e32ea25bb252e7b1baca5b9de6f2e302cbbb697282dd8540dab569bffcf6c172c536535b991352dd5d439e0c9536bd62c2bc11398c89697a2a23c371d17690e06d1645f69e2769e2e9cd4b07cfe3ade8ae05bf8f0debfc8b3a2c5764cdd44f764a459e795e1c9486d766e5a970942eb534ca1cf068a2c5a0e5165b5db86df3b118d14222b5aaf177dbd5ef7f4412d86e3b492da3cabf2eff7caa4c467221af9757bfe70e17a3d68cb8742e27224d7cac43cc1e5054f28df28b3e53bc07298dc982d5e38623620e60bcdfe9596ca8d79f155da2e1a2a798fa9d2a2db1da94d345cba27598e3c681cd5652e5a9ec905acf8d3c1a13a4a77a5e26ab35c877c371559b9f6029ad6c9c3b9f44a791a9cb67cb5f774a5990beb61b8ccb1573995b77c8c8536ea27b730da9586d1dfc53b19528283b89643d5bc962a0e43f0e763726134549bf1327ea371563d39cb7386e421dad66b5ebba89ee4d95b9c361a29287365503cc59d165916165cbd4d5184d318738a743 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b337 : Impossible (0x208000100800020000080000000000000, 0x222aa6a2a0202000000000000000000) :=
  k 6 9 14 0x92e2cef5c1b4b77717ce5429e9873bc8e7c82ba571b0f148b83e5b8048a2b86c93d4bb372c938342633553fc7a66aa7ff08bbd63962f2fee2cdd68f95bcbb3c0e59ae3773e8aebbd3bcff77ad6bccaab8d8876ff3c51ee026bc98b15c774d8757bc5b77f22f8e6e7a60a45deb15a826a534981b8fca56c3163955226e00d88d68f03f96f582c5e4e1cf75a2c162f224b80bdd8de9ad68b8122275450bfc989c396a5927f8f58304a7af4dcf458b37575b1ca6039d894b758bff980df3f1f262ee9a132664980e7a58135bab9f443cd6f07c8171ee5ce27913162cc7399ccb7301f9665af1604d0e6e7c518b7ae97f20701be59912dc6e5a13c5a1781e6bc8d2a75bf722972c2ff2c2e95cfa255aafc531a6e31ccae1daf64bb372e28c5b0ccbcded26eb1c707634de992991b77ae9554dbdf32517fe2d1dde4eb3d13d35ac73078af829628f4aac5983e79e6682bd49172bb99a81cac07a66ce96c817e2c700fe591556c3d4bb7bae536ebde64bbb2ebbd3b1e042743 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b338 : Impossible (0x208000100800020000000000000000000, 0x222aa6a2a0202000080000000000000) :=
  k 6 9 14 0x4649b8215f92022be489665dd332434b20208d24c7acbb64bb47a6e665d2ff306e9913dc947d99b933b935563b979aca6e02a6823319819100e864953c57e2b488c41436ecb49bb9f4bfe639f2e4e660e8305a3cdc65348fb6362ccb24911291729ae5d10f3ba603594cb5137cab1f835224e4dcb21e9b7359562e6959d8c568f74145d0d6b29e8374d7374060f22653d356ee59d72643ba1df31dbfcccb5e018b3244c99d06554d66f320332deb1daebfcc113c1e658adba6a36960f72643f95ba7439491316c3050b497be0bafc973ff342c7379a5cbe6489f2b92863cef380788981a0e528a45cad8d8bbe63b4d48aafc18ed26fa932e8bb193db7dfc1dba465a96f5c250954f30039a0f15cfe5226ab47d0c79ca917f2baf8b795c843ba1aa68f01b014b32c072b75d1a8d8d5862d86b58253487643d32e562ffe643d13e8649008ac791774dd449d843f72f4795ba76384ae4a935a05c89e44c5e0d55d62b03b17f31f20a03dd3559572c0e65a9684e69babb0122f4836baad763fcb803c8d70071e0b30e517c3748aa0724f139a7081d896b5555e2735c598714b25ad79377389fa96273d4bd4d16592a55e36e2c8a7fcc739922c45dc64d40bcf2c06ebe7a0d2276396c5ca917620e7a9012401a07f2c9245ea5d9b9e0820d737185e440f976342774ea6a2e3756f63350bc8a12e7b2e27b93952bca8c2c6ab55c7ba0a2d558e595184d31c530e72ac780042f71b37b1096e4e558f8480d2bc8b75c01fe48be59b552a0489e2c071b93b1a24470600f45ad72984ba80d55070945518f3a2c56e9e7c94953c4f8540e6cab4e298b3a1bd3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b339 : Impossible (0x208800100080020000000000000000000, 0x222aa6aa20200000000000000000000) :=
  k 6 8 13 0x428cd05a25232a3ae26d9e4b8325ae6c953d33e1c2d3785a2e6598c0680d91f2c9e55f2e9f0be4fbb85a10a65c0cc74992eeb67d835bbeab6a3e1bd6889fe487a075f3f8f01398a9df8c1dc6a5e22ae066b73fa1d7e7a38d0e06fbb9e60378eec357175db304a5bae0f8fe588dbbe0a41845326311bc3da79489832d17249dc70382743676e1ccb4ce9ea53b478e5a2658970b61a0bf2e17dcc1332e06abe7920244fda7f992ef5ea549084ff2c2dc709b3e26bee4ac1da0db4da6506b8e5355c6b69aa72bfa6837b907f282749aacf7c128f8679e19942a2c4f559efaaa8d2b979769c91130312deb75b2f2413dd6072394cf785fa50db7d9967547c166361e64533df5144d1397a09dae4a742e061709cabad169786ec128105a13 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b340 : Impossible (0x208000100080020000000000000000000, 0x2a2aa6aa20200000000000000000000) :=
  k 6 9 15 0x6926e37f162d07d57d8f16ba4098aad01f78319a6ce949b8edd1873658e8b8da6c23fb6db3cd3818edb387ff4b19bcaf544abee94340fe11b68bc18ad1696a36eb08db2605e076305aad878a2a40fd3ef6ba81381d8e0990f417eb8a547a40ba7bb30502f03b1d330a64afb74b057661340f7103b3e274a013391ae20efb89904d39964d90793aa8574a82ec3b3dc69a8d83d51b068b5aa40f021b153b925a2757809a8d36703827b983a0d84c16b4c1ba772b5e06e9c1813a5aaed20b49a1b65a8c14972a49ad3e914e09e964ccb36f826c1397c557edb72f736e79b58fe229c0df7743b5b5bcd90d6e6134c9ea49ae46886a8f73278e508a3aa78cdd6c8da3bd37acc82e0e2954c95efe6f4347f4db3442962e183a1b04da64b0399ae524e0b4481557faf0435ee6bed81b43fa70504cd3e7a1b43629b94937ad66b0df7759de3c4d89a35c9226c930767580d73e09868c9053058a64b8a8d7f5c89b4e79bafd792fc7420d301a29d3c5234b4f69d0d32848172482d738cfa69eb4dae0a4482e79ee74a8e89b1d8d3c7d9e78597a3dd40f73ed416817b4f060bf95a28e065915faef5c935ac15c972a902e0639daf7ffcbeed782a271360a79f8d545629a5a0de3dfee66853faf04c052e279e392704ec6236cf14e0c98f4434e809696381af414b3e29d4c46f570ae34d17d28525e1267e0c53f5e0a06058a6cf877899b27b4e02e70724f1cf3e2c4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b341 : Impossible (0x208000100000020000000000000000000, 0x222aa6aaa0200000000000000000000) :=
  k 6 9 13 0x52b04ce034c13a5a1f8c06a821b6395d2529ce04e70b8aa39200d02cf37f4dc6c5490b3babc2f9e0fc7b934a9feb61e8c06b09cfd7da492ce5dbc6449cc57a18f32cb2b97a18f701bc76bccf65c0cb15d972b456e0d838d962f9250c19d294662d2b2cef296dbe73cd386181f799b61835176e94b2a2299f7dcc560b25e28631ee774e4cf36b34c8dbc56e5799291315aca6c2cce5cb3adce69b297624eb91b9af1e9d0c79ce6cee74cd51a899965ce098ca8c56a73b2e09baba678336c38dc9eaad0882b42bb8f06e98bc56a73d513b9029d9665ce5998246966cbbf936c9234b367ce962985c08f37a374c865a275e596e95114d06d16fb65690efef64de88348fe43d0a659b7274306703c489d3837813e13915a364d0681fe2151c0c0689f137de79e2539953d3f7b0dcea360f474e151828e2980d28fc0aa7a425ab1251f6cd97926970147432cea389fbd8675a51641679b95d6e3727c9b2f14e374b47898bf9377d934e76594f5ef44b32f9e4d1bc2733e83d32ce8c48adf71a50d469b5e9a0cb8192857a3b972a7254f47e4b8e69c341e9964a85ff245cae679b02a106f47a5b651699fa2f9ae469b2dc4c57bcb2c069f78a62d39e0e6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b342 : Impossible (0x20008080108080020000000000000000000, 0x20222a262220200000000000000000000) :=
  k 6 9 17 0x21aa4508a3f2c595258250875d136da490af55d8e9285eaf6cbe1d3e0d88d571cc76a970a9fc3173cef6d5422fbe6f3dc768dff9bd13c7ddedbffbab539773e29608f763d7a32bfc14fd327c2d5dff6cb649de5946763bf5ac714b5e4ce869d5ffe89be5eb72c5363e677b68bb25ab7b88f0f5e1f0e5cf9ded3e0bed95cbd90ed42e69f33657ce6eca3e5b5cbb8e29e9abc539b8a3f8d66e89dfec29cf312d724ddd3e2bba75d8a48207e139614e8990d8a11feff10dbfd67c5086d11cb0a757b04ed775f1dc7ecf5c9377db4352ae378c46d3fb4deb64e023f85289b96035726c11d0d92fb4aae8681f44e26a1c001e0e16e5d8f99ad7999a5edba7491db34ca6837ba60fb71aa78aff7289df6a8cf27643bbdadde898a4528cec774363bee5c803aac29fa718d971b962dab14ad374d0d466997dc75f8c4b5677b68bea9d5177a23d92e17461d5177c933bfde2dccfa603d317d8a56825ab3dac13eb4c01f84e5ee5c69e673e1396b5be6c7e29dafd2e5e4dfaf65913f482a100dcf2cdfe74b0b5d82e33dae8693256c0c6714f09c2f374cbad9382c16a9ad3066981f5cd28cfa2b369ac4c3e88ca1b0342c667973f69ebf1a93 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b343 : Impossible (0x20008000108080020020000000000000000, 0x2022aa262220200000000000000000000) :=
  k 6 8 13 0x651db65b63d961c2e24d066a3b4090e142262cd19a42c582e120cebb9ad7bee0c826d9bd70c2fbb924a66941a23349133cab71241a2721e562cc86857a6e7911a44d29fe50a9ba28da6e79db361b8da699210a609aa3cb5e239a70910868b5e53519953f576f0b5feaece69b2fa7c5ded999062fd50f0632448eced59357893ca3c94d02c46d5a0e56cad72daf94fd71651106a1dcf7af2b71ad7e91be173befe56e10e7f0885db341b077626779d511331ca6a80c848be6443d5568f384c4b6ad5586c3e08b6899342d8683179db3f5dee237c644c124a45b2cc733cb5eb58046ecd69a0d70404bb25c303cb5679b2e2bb72ed5a83303de6c9ecc73aafb2f790dc2d541990dc3d0bf1b291f68f2d7a235ade41d3b5996ca2cc7c69faf245ad284376b82cf36cc4723 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b344 : Impossible (0x20008000108080020000000000000000000, 0x2022aa262220200020000000000000000) :=
  k 6 9 17 0x1a6049e6b006b74bd211cf8a656abf3656b2b2e500d959988f269530a6e35989b5dbc7395a94c127ccc9d96ab55c5d869110f0029e0e56917d0f904b5cf9588d6ac86293084f5002350635ded15af4b4833ba6d59ad7a7573d6b39a84e869ad3ad69e561fb64baa0ba0d6cd92fa39f2b648375bdd5c9b56e5b241badec3459d8c8f744cd6a6b2679bd291c669220672f718b334d5fe796dd09a6488637ddb2dcdbbc0348f6e4f369b3ca0c29d5ed1b3fd5e8188772c946f21a24ec7ccd6b3cc84cb56ea87a09e66a4be10bbdb5564d5f334a749654a64b676521a5399d8f756c78deef550fa1b97deeee778e4fea9eb0a74cc86d9eeb8cb9af5b978b9f115ae3127f9b1ea16a3f13cc950f00d2bcc883b6f73d0310ba676cff2675a59eeb97fab841a1397f90660f5c9b9c83e48bd974350f3d9cf83b1daac53526c335cbeb0c869df29c246765dc2324084883767535ef439d1135ad96669adb1a9199ad578e30d8b7cb5e94d13acd5dba1290c9ad3848691eeffb3912337de7038566fe993c4679b7cdafe17c4adba1903f769ba53cc20f847f4a685c8f6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b345 : Impossible (0x220008000108000020000000000000000000, 0x20222a2622a0200000000000000000000) :=
  k 6 9 15 0x44049ee6ed1175a76341dae4ef5f2864c76348f235a06659737ea06812243b966e30542fbc809225348772cd69cf306699da80237b2696bd0e236562d2b0c9168a0fce31788c19c0e468c9e0ee9238320f44e554f7bcd2f7df37a66605dfc19b56e3ecbd432ddd2f7ed633b20496bd544ec5b5bd3b5c3ebad918a89ddec1980d6b948290db2e120ae722ea9f25551b9135515a5dd8ad488b71be4eacbf18289e0e8d96b4c870c1d2b3365a0e56c9d3e3b251b65b8f8662b1a91d8d72f444376bb261971c251fb2c6760335a439689619bbdc3e20e248b9722dc689109113066890fe565245fce69b28005dbd10aee5223048b99be3040ff0b4e531daec677e9a201b7ccdf3a245cd321ea204c86f5c25948b7a60cb712066c587321b6b67fd6ebe1291adb85e7b81645d6db2ca364928d4a47f13d2b1695925d2e5f003312f9204b2dab0dad42b5af71ba78bb1e542165a57a91d1bbef5cbb8c8b3cdbe7ef4cb100d6f3cc67e8b436a387beb9e64116d9e4443b7af938b9dcb91601e9d6d0a7239c8f0668590decbde33bb3d97d689b908dd608d2b41a53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b346 : Impossible (0x20008000108000020000008000000000000, 0x20020222a2622a0200000000000000000000) :=
  k 6 9 17 0x2c9641ba90eb4659186ac5d9c373acf43fb299619132576e035a65943d8d24a1ec37deb0962139a60f1716e79d1ae4833480d6b7a6a900a5df7ea5995adf7bf484cc9e2ab4402e8361fa679726c52cd6b8688fb859cae9255c9b0c868b4f39447dcd81d5e5ae3345fe9099ad23db052e423ad55ed860cdc6089c73a010bf5a2e63f58afbd4819a349aedcf3f2601bc1745e669a5ce6a24e0b7af7c69ae73c893c272cd530722623cd9c49b568b1e35d27b88425f6b5ae36d1754a962ccd6df28bd883d6fb4db019fe4d54ba564464d865943c8fb483766e2362b73892076924cf3b4df30669a0d3390e59a1391d8d20e98ee47c27cb45e0f5a005ad06a0d4180cdbe041e69305c6509e570339a15d52e799742c46b930543c15c990c8b71825ce00569822c53ca22a9c2d780a8d81ea74ad8becbd7320adfe05721d2419eaaa54b828532182b970668b1645913b4964c4e5c8e315a275a643c6d7f69426c18bb4d9d0997aaf8cd6ad39c8b32f2ae9cbcf3e8354c7396e3ed152715ba57990c876a565873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b347 : Impossible (0x20008000108000020000000020000000000, 0x20020222a2622a0200000008000000000000) :=
  k 6 9 16 0x4ca64465999a4ce0e44cb69ad425acf2b7953b9b3c7decb059aa89c4955cb8131da0472e85b0c8723792438ca13b1b3cc199adfa024cd7dd993b4952d2c7cd3b9ab7bef4598ed125230c866b4c9aad1e475ab1a84e780cc99cae1eb4a2b5b440662983837a5b1464d09aa6e6f87242daf11ae5cd6b1664cad6b34c4d43f2bb3c3394458b3bfdb8d06ad2104ade85d84254ceb3009a2fe04eb4ecb41a679c8826f075a644e577303a4c1c898337c966320ce3884726834a82cd16a920e6b48b326d94635ef9f1d50a8198a3be0f7348b066ab1922cc9dfee5314546c9135e2b6a990cc84cdc74367b35f445926ee313d10606586e7304582984ad95687371b5f853619e5cbc578ecb62c39aa99084260f96e643ca910e1301b989315abc23e9266ad7178a87c19344410e0719cc99315a4322dc749ec9939c90e0e1b768cbce48645913f595a225be93654ad948b62e46992489f6507b57b4f950e2cfb38737ce0ffefc6b9dad9e6fbb7523e96e3f5a17b2d0b95b224a2dee4f08b4a86cb28f92528e6fdf658130e61b48bf1228c9d915b179903991694235f7a4462c4b3cdce44313ab93752382f873b9322c36bef679d73d68576182ce7c6e731f5d9685daef3335cc85930e5e32c589659b5c0cdd48fe5716583b6563d288b09924148bb22261cc99a53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b348 : Impossible (0x20008000108000020000000000000000000, 0x20020222a2622a0200000008020000000000) :=
  k 6 9 13 0x1c973d1ea42de12278491316a952963071aabab112427745b9006b5f2a1763c4f2224a5e452325a59da5ac0734cb39960b5d8d9e60960e78a390074b35f33c5e79cb7b1a59667991ad6b91833b9ab7dcd7dc2cec6beefa7ae66c52e69b2aa8b2230dce6910f7f660e44d69ccd16212d44e0cc76a97d6d3d72321da48728652f1251b174a87834791ec76d1f34d62d62b5af06e25b2d21b8c3247aa44b2261cdc6d1e81d75ba1e2b4f3356b0f833b06628833f26b847fe238d4b12cd4d7cb6562e950f23788a588d2b15a45dce2b641e6e3381cec4d5d6d0e645a5321b20a681d860cb3e55a0ad525be78e35566e34b7baa94b3918334cbb75a1a6786b459aaa9eb5b8fb2e5d4a4664c56ba5efb2e32a18f7047b11aca95a243f70cab4ecb52dd5cb89eeae5c8b4dbcae345ab4ecb42dc6f17726d25f5b7e6fe75988ecb41a5394c572b9c4f62e56576b128ab2d86b0d8aecfada694af15b8f077d934b118e554f73e28e3c27caa763e55cf7187f628cbd96b5aaa94f755dae46ba614a664ecb2261cd3259cc8b75553d6b327634c4f75a99ac3066e32cda54f25b63adb073cc5f2ce79833b4c1d839752327236da4362b0666d872714aad331973d900e176e15d196456c58cef324790db2e2867aa4b59932ce91e5a6575b3cd312ff2e22b0661ceaf62bb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b349 : Impossible (0x220008000180000020000000000000000000, 0x20222a26a220200000000000000000000) :=
  k 6 9 13 0x45a8b6c772ae7bfdba5dbc5345b7f916d8edd314d16dce7a21dbac5765b1d833c1bed138021d7de57e91be8da6ba5199a8cfc06f5ed6ca037c0731489f21d2ece29e274f1ef45daf6ef752bbfd6d72a3c3cd17cbcedd89c24f6e0c8939b29e679baa1ff90e7838a65f48f7d6d625e3ede9ba74f414b448594d6512d943803a50bd0b9ac36e1e1dafb243439f64397bb2661b5c9d383da82c721dc0b4ac76c653355857b912f948bd972e8f4b753cff2e9f4b22c79eb3c42fc500df13786d13ae1de8c7dd90d56625e88760c42ecb3ccb71e51699622373cb9511d7caf5e0ed992ede356a05e953e2816b4d956b3da15e40343bc947722cabc272a57a217f92d3a9ab5fd374dafee6ddef6fb1ab5d321ded378ca20d3b9b6fb450e228deb442d15150b1bc36ad38e65340bfad19c4daef6bf1ca716a8bdded96896fb05b2c56675b289fa7f2a1e040de59a2fd70913bb7841815fa5288b8bc46897a41ce79d8d176f43cb117962f106342fcf75c381744092f2bcf360a44758639956858968c640b7501a1cf68f3643d0db55cb3c5d66845b4531f5a2b89268591643 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b350 : Impossible (0x20008000180080020000000000000000000, 0x20020222a26a220200000000000000000000) :=
  k 6 8 12 0x76a9e6b83255bc0814ebdae46e95529e799bf0b076ce934afbbbdb636b2aef6853d709cb1a1aa16f3c3dcd965a587c9b670996e79909e988c9415cbdbcf3166cf2cc5321ecad425bde9ed623e49aa56f9f543a108c46a1f0b5af07c4d52672c95302a4ad6735b949c2cebb9fa6dbe6e76a4b467c259ce17fce920957021ddad5ad9a6a5bd7a5d8da57a7332cfe70f8ce66bd6a94ad3275db3aadd98a53285d256f3a1adf75276b15a4b67b2c5385bb3851a14defc5f6d655da5c69dd227bddc538bea62bc25694b34adee4de9badabdcf7deb9ea5da6aacb0512f248a62cdd50fa1b05f66bb817636ac4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b351 : Impossible (0x20008000180000020002000000000000000, 0x20020222a26a2a0200000000000000000000) :=
  k 6 9 14 0xe5e5338d60aedca8b429a75dcd87b9e282dee7ace92f5957b5a2987dd82d25ec88e88af45ae342c8be543c320b64b7dcf597762f0bc39e28b5eb2bd0f01a6703e96a896c56e30e645c735499f19ae75e2ec7a5ac36b1e8b2b7efa2cc605f2e92dfe7c668f31d2c579ee342e5982b843e140f7674a0b5c985735d25cfaab9b54f5bef769ef75a4b5ebaac2becb53decacaf5bb3d61160ae7a876eca2ded824c96c9f47db0c655d65a202fd4a980d72f4565d49326a39b21dad7acf4b1e7ca37a9e8a600f45ab5d2d138d0be4f64ab5ee234b452ced91536aa516f6096beedf7b67b569cfb38315398ad31fe4a9e9735a2bac1497922bd0ba5c552f14cf45950d6192bdf76e340fc5c22afb5c89c2c562ed3c59266395a4a73a552e1c08592db079b718738e78bb7e2d914b1ce13b3ecc921f458ed4eeb4adab589715b2b54b71b563cc4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b352 : Impossible (0x20000020008000180000020000000000000000000, 0x20020222a26a2a0200002000000000000000) :=
  k 6 9 19 0x1c94d4bd4b852f9acceb745a43b1de58338489ddbc244e799490b5bf96ea0c3ceb322c877d921f8e61279bf9a943c52f59b8d43ca6b5e95cb1966b06715c26f69138488c135d6e44e8bcbd2ec7a7dc5b903ce96b37566e4b5ab3e3a8f34b5990efe69f74e033ec977e12ac5da1d6643b23ca353988d51a43e26a5896eb46f037857afefccfdeede29a2df3f6b21aeb6894819f33e2f2a0aecca6d17c631edf62963ec9c49335a3eaf7ac16870d5db871cbf563ed695a650eede6be495fb79e569b8f522f235d9d9fb5236cfa2d07e5c28ee2a90ec43f574bf513bb741d9ee943bb78a7234d58ef4b78cecd6abdacf28735da7592c79d17a3bfca9f6a5794dc8c05fd6ac3563872ff61b6c776960ede29e66dfec71ef4582eabde8b0d2bd49e7d05e50e33b5af6bbddeb31cad2f9fb56b85c660ec7287c5221e77971b0f5bba56983a94dea76ab5d130674ced2c71ef67ba8f74a1ca539373ff23de8b84181cb2c2b21a07b2f2c16eb79dad557b9f519eb0600d0e645fab973cc99562736be56c978a0e6ca25f5324f4be4ad0eee209fc06d104d1269cc18a58962cc576736c7e179158d16f6bf425574b79459e970bf7de5d387b74dbef6b958a699e67ca39abdcbb1ad5579162ccf24790debf4b1065c6ea39b2211e1cec7b2b5cc8714d1dcb5c5c58422b0673b5c3d3e6ea629b4f4ef77ca37bee1da1cf9b8b385af05f54adc2965973dfefa42c8625ff3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b353 : Impossible (0x20008000180000020000000000000000000, 0x2000020020222a26a2a0200002000000000000000) :=
  k 6 9 14 0xf30a05d9e441eff9f52221cc96582d9bc16917b38f369afbd72767a5715faa1d0b14ac46ece3287c643980d73980ee0586d9eeecd203e321ddc63cc1659a2fbf4502ecfc4474903c3bc2beedc6959164b6a9945bc564b6aa79c66c6e5ff2843de8bf5dac174f7dc0b6ce2c42fe6befd2b3c9578e7658573b40889d7b295d91e6dd3a5fa4a68d60b76b91afbbb3d06534d4abb3e324375a2d0bf2c16dedb047bbda3cd3cd2b7b842e9297d25c61cf99fa432f7beef150b0a60b7683686d5e7ccd09948efbbfac4bb4d9e3de46b1ef96788d7225f5567c578a5e23767391ee25c768f771ce5f73b705a85cad2cd07a2fbb4ae396585629d4857ea4a634ad96321cc0695e85b8c8b11bc5fd6badeede98ed85ab023adee7dca5a110c52b4508ed79207771d8c4b4c99f08b3679aa110ec6d1560b4f30d20c406b0dce85d168a734196912e83b2f32b412d09d9f977fb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b354 : Impossible (0x20008080100080020000000000000000000, 0x20222a2ea220200000000000000000000) :=
  k 6 9 16 0x3b3cc01bb95275376b4ee6cdf31dcd6ad7245ff34dad979955be71bfa6f7774c47d9e6696f5c150e64b7aa659fa48fe1ffdaed2c7829d774d5257aa4afba7831481111455e4340f3a0a7b40a445af4bb1a8d2488c032b974211fc1588aa3974e59b282406dc42273366ecc06831783901ad5b8062f1cbcfecf733d4be4c77f25a68bba7469197bcdd3a495e0e9742e5b2e5e89b578fb649664984d4665923fc8d567b5966c7e27a9ba5c0d1a714ef76f5ef6babd73cd80d52f33d4cbd8bfc141371ff4b9725824f3e2313bcd94937b4d06a77c1ae57363b45ab6b8d39724f99c23bf2489cf3196a903da6e5e79bd2042392e56e4d11ed324dc2491155994937533f0614c877369646dc7db965dcd33b963928fa385d9609af3cf9980d15c9dc153b8eec16966c125d0934d59e4dc3b2f65ef52c1e3b4b8abfcf18724df7ac7a22e679e168d5fc691029e684c8f66ce1234655a2b3648d55ed46e16d613773a584d03f0826b8dcbc18e51becd028e7e9b20628dd982fd7f4e130e0a868f709ae3053adab9264347b82b5f4b85b17f9029aff2e392df355f971d28ed4c833de675d0d1ae0784d718ed061d6acc86be4a9811d6d7e3b189699f3ad73019b043d0fdf64cbdc90f44e431c89f6329e9b31dd8168d4dbafa4f5cd9b5e314ea6891b2a6e97635af115a3bfbae9375e944b41a64b46cfc77b6944b360d3dc966daf4966677ee6eb11b8dd38fb6f8a3d715afb5eb88df6e1dcbbed1190ee86dcd3aee990cd477ea366997b7c50d9e5703 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b355 : Impossible (0x20008000100080020000000000000000000, 0x2022aa2ea220200000000000000000000) :=
  k 6 9 14 0x4b4a9c688d7bf09ab3512e29baea916f55d8efd67991c86e3e7ae2921ed7d97a1db57b1390dc2fb485832c655f9688825126dfeb07d8d6bcc852e80b7c1b3b065baae499c20c82c720cb4c3402dab057195c0c53a774e31ce29f2d5bf18a60a279ef3b44ee7ad7b9f3cc78fb7a609053182a13a66c91201324090e3c72e29b93182d54d5f3ccab5cb716982ad39e84cd9be48be25fd2c782cd674b4e1225d4156db509d8dd99a4d6ad399a746af465d5e94f910e7825477358f46ef9ea665ad3349de84d32a9521be582314a539696637677b70eb93cfc2b5f6be4b83ccfbd28fcd711a96eaebc4c72e5b24a846295278f0643b44f2796acf2a461a26931beedc72b6141a567973dcf8595dd321a77a515e8b73fa5526b4cc6960b5d6c6b0b1dd384b225d06431cb863e0dd60fc492418bb20d0b227266baf352eabf2ee6e28356988cd6b1d086b569f8e1ba0e706e9b2f6b2ba1bd45ae60cb81aa5f7165d3959940dd729ebe265865d72bdaaacf377b5e8b69d6b9ca702b5cf7fb1ad8ed2bf79bee4513dedaa5e7eac7727646342d338133d4e96c987095ccd7ea6f58086d96558a58f6798ef68efea859e96c911b3d8c38dd72bc5f7b63f0a78bd6658ad33a1f8912cb0af55a9625db3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b356 : Impossible (0x220008000100800020000000000000000000, 0x20222a2ea2a0200000000000000000000) :=
  k 6 8 12 0x7572b6e795af3cd1848b871803c49e8bbc9dee7848f91ad1eb21e276f24fcd26f04e3754e66cca6ba41ba37a2f6ff82f131cc729cd133467649d00cd0bb1e28df79e2d447ea45e51e7ce24cad53adae8b21ad6837c084729ce2207e9924004a9052aae8236222d169a4ebcf3cd96d7639fbfd6f9e79df3e599b7cc83d7cbe70c8cec4653416d773dc167bbd6c59b37c9d033dc1faed56bb19fa2d05f13cf46a9066230576fe90222d8bb1873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b357 : Impossible (0x20008000100800020002000000000000000, 0x20020222a2ea2a0200000000000000000000) :=
  k 6 8 14 0x84af43c7969459ec27764d322e94f33db12cd69deb4a4da4584b50b8cb33b285bd784a4018308157e5866782c2bfe8b681729be4acd363caf05a2dc799e6041fa5235ac4982d31dbdb216f24ab0e2963b7ca010d93248a23c3b8e5d9b96aa1ddd914c53048507a1b07fac0f7343275fd55e04542ad57e8f307c1c16fd6b5c8f26c1ee68b35521873a2cc66a9b5c99278b837b2f15b9a2abd935794974e2b49f286487679f0cd57eb74f04315a17e5cad13c4704e04729c9d9e294447b71b3c8701df05ce72a8aa9f130db672077c88729c9a6d52efb827024ab7cb6cf05bd3854bba65b69b82459c5703dce004d9dc982413677262b70609c009b3b93bfd8d6c06c0cbfd45bb9f236c6e4d4a2809b660e7b70b5cbb9450c62b7b87972e940f5e1d745896e3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b358 : Impossible (0x20008000100800020000000000000000000, 0x20020222a2ea2a0200002000000000000000) :=
  k 6 9 15 0x47d1611f5cf63a4ad4d3b49a45b92d0ddf2d55aee526caaf4a96c371ee5498b4e68ac794b1dc6eaa48a6435cf45baaf77502d4b0661b6468204f496b05bb5f1298eb335099b30db219595ce15913af9113a896a58e60af254f06e5ea710183e79ab8e0b41ae7c5ebb9fcb2a74590f446d1f55cf31670d57739b785c40c7689246b1645ba9e7deba94ad21dfa95f55f96436da2344fe4eb5c62cc968370e12d3639d8939a97b42bb267ca0dd5487b92023484d05361e90e5dbca851572032b7a930c8f75bd7994d9bc2f1cc84adf7623616e1ca6b9306e5b5e9cd7692188c4986d5a1e215a67b82cdf83da25ab424cc0968b35c0fca22d8b359516e74c4232395fe592d2163f94b97293606d8390e7988d11a3b487e5b6d3516764e8b85aca15cf216df216d8edb6db279e0f145b9b229fcd11be5d17396be72b4e0fc9d2f57f9643b5dca6f9345bd5688db8b039e678bdeeb9b3de99aa5f75b306679f3dd2e5e0643bfdb8ff9e28f76235a84179e606e33c85f02ce7980143dcd9b9d8839bafedbcc30373bd341a289fcf7ae03ece3ffcf227ae536c66c62d6b95d543d078a3cc039fa90bf52db58b02d55c73cef21b6f2f5d0b71de58bb1a1341ae7d512e79aaee33678da64f0f9cab12645ba529684bc3fddcbb8e06797aec4b7b073ad254ea46b170bd7aa70961d4abfc357f521d6c4832afcb21dd3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b359 : Impossible (0x20008000100000020000000000000000000, 0x20222a2eaaa0200000000000000000000) :=
  k 6 9 16 0x133379b7b1e724b5639b0996a0a0b36182d9dafa4c0c19b2c8dea62dd545fe7dc864b45764ced3008f394ee098cd17362d6944374e30306765e66d2e98190e920cdd2fba6b226fbd41a598324cd160b0253984ad8b15a6c5e0828f9e42991e66d8da8f2198e6c399be7606ce63e58e34c66e348fed96bd57c75df25424664345a47f7ae6ccb364e6744e128fa13e58e4309af4c530706763bfdc247b231c86fde2c6ac99b8ff9f248bc2ed093e51d8ae4863c54e210ad3cdd29476ff635b349e692f153db30e3748a408c64b48bad725a6306789de44ba81b4b15f4e960bcac5363f1ad3dbc6093bcc08dc70304c65c65973c0f4b9299faeb4227bcc16cfe4a7136c0dc73db7dd35e8c86b2e3ec938fa79a908d8382d1a4d6eacac5a578314b5eb4138f18b6b7afd945a33fb2dd707379b31cb11477484e51d2cfa90f3b4b8c26d2a56c5bd324be7f28df79cf69af460a88870e5e1357919e675c0c19d8df2eb039a1cd53866929322206b4ef6a9f1992146e6b124fb881e8f138c1f4f0588d3bdf7a77e8e0fe37cbd2c7edc022d3bfdba506a38202d3c9de4d4ef37c0d1fd6eae5d33bc9ecf582697ce2b60b71c0c2990ccb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b360 : Impossible (0x2002008000900000020000000000000000000, 0x2020222a262220200000000000000000000) :=
  k 6 9 15 0x5c8eda185e4976054ad058f70a5baa1645c2c910f739e5cfacc9ba87b9ec6404b8e7f9f9bfdf4985f0b54ee99238c96ea4844d0b9ae552becdc3dc7346ab7dd7d2029ce802b7a5389f333c8edb3c8929cd1ae8d02729c1d7248e3b663901ae343d66fd39feb50fa8de345b04c3d5dbf481c4a69c55ec09a252b9dfcb4d609b8ec77299aaaec679049b73dfb240b49943ad311b57a1e6b21f96e340f6b4c9d9ea4051f32072065916ea77cd19f602b7501e7ae546e1f4322c8760cd7fe6254b048f7a68b6c758ee9d244b967abe739a42af63402f5cb5a15a6429469aa8e868e2a9e863cff28a8c2a6b3ae1bdbd9d676c01e2d09a04c49ebce40843a38f3adbb42488d2878b716d9312d1fe6c7e348db4321cd665d774eb0ff15ddc3d46077cf9f6a65a267a8e6b5ae16d5735b2ee4eebda749eb056d97a1ea44b7af8c2839a63dd02eb340944e26249cfe6fe7c7692208f46e381ba6f6fcdd189e44c7a011b8913c898b312ccabc9b7c2232f2a0ccd4cb39a0c39a0833a19aaa607a331d28896e44c5c8e1690e33f5bd54d73c9e58b3c80d5748837a70a1e04b21a283897a33ca220aa5983371c33 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b361 : Impossible (0x2002008000100808020000000000000000000, 0x2020222aa62220200000000000000000000) :=
  k 6 6 10 0xdb64683292b4d553a559372fb4f4e86eb63bea66bee75c1ed43399bf563ac6c999b5ddc76cf46235d6a91b3eca922d0676cccb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b362 : Impossible (0x2002008000100800020200000000000000000, 0x2020222aa62228200000000000000000000) :=
  k 6 8 14 0x2560137fac3c92ecf33fc29a17cdeab58bba7ab3de86f4d734129ae5d58ae9d04e6ab6d2edda98f225a6d77fcee88b44813618559128643755a1cbad727bdf16b3711bb362799ecff375ba6c96a9591cf7a194f4cb8bd04a68955a3990cedd5d5cb33d4b4e6898489755b0d0c9224dab6489089954168b006990e11a425d9b13b9dfcd23df9bbd16ad64323eadef5d296921dfed53749c0bc330cca6cdec4536f9925e8435aee9eacf772eab637ae944e366bb890a88843a1fae111e0feca5082d665e3ef16f8d33c89aad15a4781d0d72ec6274b07aa8d38e74a67dd28312c9a248f62ed2edd9267856a5873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b363 : Impossible (0x2002008000100800020000000000000000000, 0x2020222aa62228200200000000000000000) :=
  k 6 9 17 0x52e270ea50355223add495c40f570f3a22e86236d7500af12ebcdd3983b490ffbda74ea5867fbd011dbae9d8987b491c99833a267b4f6e0c538966ea4e35a81a2d1c8b61b402bae67b48867f8a0ce468cff6bc506eec52ef259978a7eacd60f0fb66a9b9ca439c388066c995b9dc2a58308990ccbb48aa1d8ba56c99a19ec923b175acf6b3764f041ded23fcd69588e92b9a4ad61b513a2476fb3da3db6fc4e0f132752e92e7651248d69c988e941b80f1cd34dae7a4ad7c4e469dff9dee21cb9d41e65a5421c761116b21c0c1dbde989e26266be176cd1363455bd9b89d86b11e6c87e5e67f8195bf47236dbfe59215c3990ccb0db80f257870874322c877f91aa39df8913c2d13d56f0ea972ffdd4a79c38cb1fd8dc703606d76e095344eb8b5b26dbba436ad7e70b21d90ccb64d8fd57086865864cfae2d6ecc333433c92c91e7434572e8b84e5dad7a647b0b59168b47b5ab59ed308469c2dc7e5b25c87ba7752648d09b38d42c7b8064cd7336d9334f305db31f61ca268a0726ea10f364ad4d75cde985774c18486578ac9e604e84e3ba29ab59aae59bc962b5eba176b54fb798e4669f0c419d398dc58ea24cd32c39aaef7114982e8ee5d73a3068b07ad10c19c33 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b364 : Impossible (0x2002008000108000020000000000000000000, 0x2020222aa62a20200000000000000000000) :=
  k 6 9 15 0x166a521359b6baee8964de524b47d66c9b8d739c488485699ccb832074394a176ccf2e7ca679e244fa2cd289d027d1759bfacd6d606442479949128d8b55c4ca419ddefceb344f22e1b8c920c924211a25893b1a2d9e8d9f55b7226eca6941f291ee655ed3287eefacc33440cc48d327a242cd25787326ea334d9ee03b8962dd1a4ce08696a7609762604cf6bb73da1cc48d9dbf4f6e33f5a8ffacf7e49f33b512533aaec6b5baf9ca6b0db2e241cfefcda31f7666d9e0c7e463b43993351eaf9597deca47b203c826635a2d15a04cd9e7b3c3b8ad66f4771beee53256906e0a16d58a929d6c5d28eccd652e39489391d8eeb5c92894130cc27496595ee943cd255f66470a99baca839a8d86f0d93c87aa1b6dfe8cf6b9e3564cd94aabbb65fadea5beaed5dd59b51fb7db5755bd52a20b4ee57279fa6cf50e5fd6034f2e772cf69ed419ed42e060f1938ab13daed9fad77fef75ea62bdde79beee06dde349a719c2499dbed1586c964dfe853449f3385beb6fb9e70b50f760968d02eca54e2c760ce09d8e0b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b365 : Impossible (0x2002008000100000020000000000000000000, 0x2020222aa6aa20200000000000000000000) :=
  k 6 9 15 0x2ae9fef24e1ff7aabeea19b35c9242f6fb99267aae8feb21ba8ed73e8d1c65a832cbd5c251d0ec6db5960fc169818ed12c8f4b02999336dafbb14c17289e5355d2d366b5d8da6af056c9f9e4944a12f3cbcc897b592bb3449aaf342c1c02525119a492659d6179913b5eeabcc1264c3f8013f2f1138ad32c5706d65703b9b87aaed6eb3cc4b82ed9b13a4a24eb0b44e1eb5fa8d3353acac3c68c4c5387b17c1fada5b9b1526b3edb4c9ac266274ad16c104f4946eb58d26bcc9b7c3fc6c16a9b676936f63626eceb6fe5b6a16641da9cff9c2d32f964bf77e5ae7431ef4b628e6a24c56d559695a27d52b43fe50b9ac2b24e29cd08068d039b67cf241df964839ca633cdae7b267d044bd3367cb55a731e6190e3ab973cda26a939a56459eda242d32e9242d82739abc42d130b4c99e6cf6a9643b7cd9c8ba2d7678a97ff71542a1d2db7b0c4f0b95bfdd8bd9d6b4cbb7fbdd6c6ea956ce0b0274ac903915170b6cb84a9e4a8332a043aafcbcc903ca9ca6e642f785eb36db05ccbeb59ac47dd8e72f7380fe0bb12c625a53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b366 : Impossible (0x2008000900000022000000000000000000, 0x202020222a262220200000000000000000000) :=
  k 6 7 11 0xf525b62d3408b68e89b9fe3edeb8e46f94f0ec70a0e38d2d721f963b7c9e5a440850cdd5d6dbec4f2043d7a0122a19aad1e10fe779ae38d14f90ffeb95a2087f44c503e2f8ec760d7351c67d5c09f67865dedd6ceecf28610edb9d0ed24219448c89420786763bd1cb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b367 : Impossible (0x2008000108000022000000000000000000, 0x202020222aa62220200000000000000000000) :=
  k 6 9 14 0xea0597a2e1e886b352be5323657264ab789517792beab025cb255bd562b12a2c8f7d4d1224b547a2c81be1f1879ab2181345723db859edaafad72991e1c96c8a3aa896aac5cef32025ae8be5438de4b71a0f90d5aab541e04c8744c96884b07fe624b9d7fd2d1733d6456b99ef87c10ada2b7dd0c94419d88aba78ae66a995c2fbbdbea190c39aa568436abbd491f8d4eb903f8c2f46dcd7af1dcef57fb85ec4ef0440df1c573cf13bdd13a0f36b90e41f1264031190c974884e72573c1f4709620eea35a9c6799199783966aa854790da3c09ae70f2ced9ba4cf04d0fc8f38bf3cba81785eade6bad1746d76e94af7005ad20b72c154e34e7aa5ce1cf1828d61fc09ea27553cd1aab1a2465ca51c3f86c172cee8e5acda239ec689197836499c3bae5cbc1157eae93cf8d16e368ae5997232193375c3cf73ca2a9e0fc12cdcb459610eb9fd719826a9e612ef397ad70b6dff0b4f69572971c1304a522e7818910ee536c5abbdbac17fe42dbbcc4f0f604c92889ee3b4b130e653d0dbab07f3b932143ba4a4a91264c80644f604ea9d6b9fd6ea47f8a21abab87b55938977163b15ae7ae7a38483a73e3934553890874396763 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b368 : Impossible (0x2008000100000022000000000000000000, 0x202020222aa6a220200000000000000000000) :=
  k 6 9 16 0x10c112db1da75cd26c768e0bf10321abc80aa4b83bbd69ca60897aa997739535cf0f6a9aeefbb91b5c74b92c804c570a0ae9e5e65077de85712d4b55aa2ac16d4fb88eaa4726f4ced24911bb781536c7f07d4df1897630e6c4d17027de487f79ae7f5a2f9e95de487eab158e656b8c4bd1aa817626b9b0d790fd2f8ab5fe51e129b44ee38acb3a79a869dd58804dc6a9c49478aec70329e9958fcd8cbc4456158e4cf124f05bbabaddfeb843a86fb7476312dc9dbf5d40f02e09ae777bd513c1fcad22590ed566b8b375bab3af729a49bbedb6dca0b20f8174cdd42ff285ae783af3470f29ae5d37267fcc132b5c763fd5715ce0fc5e930712f4643df3e031329b3dda689f0913f33ce07a90e0562cf14f6d77aaddb332d4b6ccde0966fa7c4d03cdb28274623b5a37d1ff8e5f40ad65667f9f20d79f7988f56bbe9cf3643b449e7dc8899e23027034521c873cf84d03ddbad5a64bd70ab11f9643651211072ecdd42bf20491fc13bc9a7aa4a4b34ec7f7372ab9b8f89bae54570725d55658eeb8091676c12f462b4396cc4e57e449c3c1540d4d6ecd89e2c0d0ef2059c8df390fc72ecfc88609622d1aae7aadfc76cccbc1cb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b369 : Impossible (0x200002008000100800020020000000000000000, 0x202020222a262220202000000000000000000) :=
  k 6 8 13 0x17923cd35294f10bc0e0adf77b25c3cc01e69dd3752291b74f122b4bb375c25a21dda7183b8ee9e3ee92e712f46536abb5690a6c525351aedf8b90e5669866d2078f129ff306ef62079a774f122d5ba60cd7c40e3cba623b12d1933e1b6de167be80c01e69aa55407e44332f26824a833347ac466216e511f13bee982669c0e16da59bcd71390e15521aacd30266c09b3424e5774dd9b13 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b370 : Impossible (0x200002008000100800020000000000000000000, 0x202020222a262220202020000000000000000) :=
  k 6 9 17 0x1b689e33e830d72e399572e03042999609224059dce00ecb83b58338dcdd60e24e4e8683506b934262bca1e83756eed56c13e50258a19e245c2df2c0774e698ad653e7479563ca685711f91968b2ac5a0d6a12683403508fcae990dc6c50e68659b6fb4da76b83b0d9ae45b931cc8c1aad75864f31c8a628d34d6ae9de67be9455bcdcc64329a3dc1261c6534ab14bb0a9f70a7eb75b67858e5c5d75356b5c9a4cf22f186723c7dbae1e16e1ee4fcb530b9771c1625e8d16db84df4b141643a5b6cc182ade6cc5397e4d85a2369b95c16195ae074a2cb4cd76609c969e6ed3a321f96c4c96db1b69106edae54dbe7324c3761b35b5b289d0a56473583d1e258f9572e39c1d09572e14c8762b61227ca72ee34523d8b9a8ac9374e698276f83de60868edf06c4e55cbeac1ef50cad331f643b8668e9556bb7131a1102d011a9e5449b56a34432b2a333045a53c5a9484abf2c87fcd56ca90fe1934f492a6c758679cd952827f221b0d84879c0cb5f8a5361ab59b30cb8df215ad5b170cff982f447cd720eaecf223faa96661a47b939a640877881cb33ab93210cc72e3691752e20b72625e8c11ca9c48d5966dbd56b2a50d9e244b726c34ceb52b6911893c9ab6523fc8ab21b0d45a9a3bbfaef2ab4069451b665407e579224a6dcf39d0db327ce6ea0e1535ea61840c72b0cd1cab1e8a3cf525554f52ab58f7193b45708ae2ff78fbd1c16399562dc5a449b570a6713824088bb8c1a6381e245c295e1580e143c8f880caf85a87b9f6943ec6e3f2ee9bd3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b371 : Impossible (0x200002008000900000020000000000000000000, 0x202020222a262a20202000000000000000000) :=
  k 6 8 12 0x186f96a533e43c4a7b5ea7d375c0fe5ea7cbf9de52bd9e3caad06c3404ab1fb58d47775b6e43cb52d7247fbeabc315680f161934b4c96cffdc2fc5228e73494cd5c464cfb4bd7ba6037cdb79ad9224066946fb8723590fcb42e17af62d9378f21b489d066ae339ae71e769303dea9c1769538109c68e3cb955be4b59699a1914b0585ae3c60f762d643becba815f3eccd36eea1d4c7d769dbdd4c7d6f4e870b66b90ecbd3b5d5faed60b6baed89e3374dad5fac8b32c0703 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b372 : Impossible (0x200002008000108000020000000000000000000, 0x202020222aa62a20202000000000000000000) :=
  k 6 8 13 0xb4f2e5e94f946a13a4cae068d6ae53299a769d1825a92991efa9aa8d49d86d1ee585f8dabd96e3767b941744c93271bf1c2d94a9960a46a3dacf347d96ac129c6a532b7f987ee89ea92c1ec4f6bb67e352ba2f931197550b21c7b4f203aad46c912b5fb97b5d8c56d9e79854a1cce55e30b6e9400677b8e16ea0953fcd89beef1bca0239567973e57f9637194d03e36c06cf6ad299a678e394d9102ae0b349034d9fe46129b8bad9502130d21fc9562ccb3c9cd81b8e96a054c0e550b31c8feb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b373 : Impossible (0x200002008000100000020000000000000000000, 0x202020222aa6aa20202000000000000000000) :=
  k 6 9 15 0x5cf64fbd5639854afb287d5f414f45dc8eb158195dd7799a4a668a5c915b825f7f25cebb9c2c927b6ca879114f14b8a26a37ac95d54f45ee623eca9d0b2584956ece1257b812e86e5e650382e13cb73559bee627091265cb8564928fd11b744bd74cd5615910f35c80d502728dcd70b6a8d8c4dabe523eca1e5666608f15b2fcbf4d938e54670d3344d5e2e9ccb6b1e62b4bb42edca9f1e43ef5c6612bbcc2d767fca9b4a05ed9d56c4cf3649627aae4536b099a5f0b616d56c4c470b616d56c5f07495bc68c5fb23ce8becf2893a03dfd52b0adf7a6409bbc767348b78efbb976b11f2c2db2c826487f384bd30262b6decf21b45a2d7dc43aafcb41bae9c4f9533d1f1ce6a92f9ee74951867eb7c80b67e592d54db3627cba72294f2b9e80563cc56912d935f2cd009c800272374e25f96f4d92b5b79775698847872c4daec6190ae7b5ab7dda66882f9ae5f2febfe685c2edf14a6b963cdd5b9e4278abc2e4ef24312f5225e504c26bb3f215cc8158f785dba5613792edd2bf2ff9ea7d7cbfe68b71c4ed78b82b803dfe63beb312f474b234476de16badde9565fcb91b83026ea440af6deabcdb9b68b3676a1face15c4b626a5a53 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b374 : Impossible (0x20000000000002008000100000020020000000000000000, 0x20202020222a262220202000000000000000000) :=
  k 6 9 14 0x663b99fea27bb087bf3493ee76e311b31e763d8bc0fc912fcb8cda71366ecfd5af1a0ac7bc30856958abb78cede35c2cbf2ff9fe53244abded0907bfe7f2e2b3625fe6d9e5c134a6b35869b713ba91ffcf46891032ed3343236d4e774e399cd1e38d48299209c764e16b9ea9ae7ce040ab788f1fbd520525b8c070361af4e6eabf7f073db37490fcbce7ebe447a23a9b79e6190cd765e77923e73fac170b54903cd3ba72340bca90fe280935c5982d1087e4361a1921c94b7dba90e4a7d66cd86f178cd10082ce56d22321b0de490cd9ff375a1cb39b2e99337dbf9be61df1488d33db402ded8079a7f9f243aaf900f181e424e3c1a2cc66144e7e90047ba4040fc88665cb3e5260b7a9a9c367937cf123658e95b6bb305b01415b3d5312c39e2dca1543e0c326c248173658c460a2723c3630c90eee9e5e4d14c305e12f30209a44c17836db075bb36583c0b2b81cb31db234d9891e6172bbae95c192f73499f610bc2ed9b13 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b375 : Impossible (0x2008000100000020020000000000000000, 0x2000000020202020222a262220202000000000000000000) :=
  k 6 9 19 0x525cfa7bcea4a6c1f612ba6709abdea789536c097a364ed0f74a85be5894134a6b36d40f71292065c73b55aee3cb95100733ce6acdd181e45c79ae608e381e7364b9e9b86d1a61b42f041b1cd3ba6aa2729a1c21dd274974c4812a7e72b94b8eff7a394e10705bd4d29a9ced9cab24102703219972ce132dec2a72ad9bad9c875526d9ccd313b2487629ba72ced60904a971f6458c5079976cfcb85b0b70fa2e936c7678354fd721b8504f113c1ee321a6594d9a19e2b60f21b07fd322656e259c0f9529c3a873b390dcbdf69976cc4b6263b48f80f6d9cf6d53d0259ed64ff1929c6266cfb36ffadb44ee6c56a9d6e6cea87ba652b0ac926dea876d9e95e6d36ec4dd98344156481c2ff44e2b1571b95d108776ac5eabf2c13adc8f526dfe4383344c1249f73baa5373106cc2f75b5382b95c4eb690eca690adb878b3a27a36209694cf6955d2d488cb8dd007c4ed156c362b0cc51967b4801355366237ac113811af2a458dad5bd7740c245c8e4b54c814990102916c344e1591331aae9ccb88b98ade8f6813c4911aa0e43853a5eed78a489d3361a17b8d819b3c2c3267c66e81587361a49d115741e609b06cbaec4c3690fe1027694a2a1b321bb3a5d0b922e5df6e681e625cb37513c8a3bda64ee34eebe325462dee007038db3355632039a77980ab6fb690b4e65365bc6d81ad7a94a7c4dd6e9e15bdc00e0facf99ca5d6b9c0f0324a52599b3bcd52a9aad3cb3af13075ae5793a712e59f9d1080e07e46590f39933 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b376 : Impossible (0x20000002008000100000020000200000000000000, 0x20202020222a262220202020000000000000000) :=
  k 6 8 14 0x3ac720fb4d9d9487829225b138485f4cf1bacdaca690d32992221e291edabe5b4916143df92958674096a9a2fb4c4cf367b64be02109621b376f090aff3654443cb41de70f4cf91ed64d33161ed36745b33ec850f74a0e7ca6c12d39a53b4c871a774bee21f67946b4a679f0c9e623c1858b4ac32578083eead5db82235aecb6ac124809a7aa4342f971307dd2d5964923a2bb08f434ad068a8700a962d158f12c56e244b71da977d09d7c879b23d12e5d2b31873e5421bf2912cb2982d688f744ed22437d6bc8740099aa9c47af4d591fd170f16ec4caf5d0f6bf4fa46f6cbccc8e47d12f2690fc37e47a861cd89c331c8f07334e93a345aa71c936fceb4f221ea5d479a321a94a679b3c91e14251dc33e5a73fcf9e477cc71dbc3073e5d963c41e73 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b377 : Impossible (0x20000002008000100000020000000020000000000, 0x20202020222a262220202020200000000000000) :=
  k 6 9 15 0x8dab7ef7ca41b4df06897aec436e39b2eb4a5aecf5245eaa77623a5ebb10d9dd372f56c7e390dac482cf69ed72cefc2e4533c516689621b3c1da6d24523b4c1dd215cd6a9cbd2a9bda72a01b3627b5e24380ab444d150246af269ab5e6cd94d778b4f0621d9e3272af3b5116cab4b489cabf2c872cd16aad0d12899608ec124569b2c39da6cf2a7c9a3ddeb56799371a64abe5621cd962fd234d72256559cd4bc3bad61b6cbb288d2f2291b1708ad13a541f2ce16bd69b24442d5e30386584485c8d332cc9a20cf03aa36543561cc864b48f6de1b79b90e121972357436515b5db76e4ae5c39dd7935afb3c36e0dc9478db00864b5958bdae0b0da734099b056dcecda77e1e5346bbfdf29dfcce89ad6c4e1992c1766df7d983d288be50ac94f31ed6ad321ce0f8665352f1e61f635dbbac31d81cc3364d5c1715aadc3ec699c8f919cd8adbe58b5c2628970fb1bb505f972b52f866736cf72426d7230c0739611763b21d92edf07a65af84892839a14333c82bb790238a219968b65588e4e5d950f40437ddc6592edc872ce547280d446c4958e503b7a2627b59b34a7a9446f5ac0680d36761c70be1565845a67ca899d68a503385f660b32df7ae74cb178996e43867f9021b755b79802780b90e89b0ddac776398bc8250dbf5755a65d391b53843a26395ca710253dae55868569dde92af5e55299b3862ad1c99e8b972a1b37ac0843966a3554ee94e2f894e453ad8a32c872a90fc0990e565bbac0cd9aa9975593ad0870cfebd49e7f52838478c348b966c99bc7955f147b91721ecd7d4d9391f8f1569c797036e72b7533577b440c7217a0f49e73 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b378 : Impossible (0x20000002008000100000020000000000000000000, 0x20202020222a262220202020200020000000000) :=
  k 6 9 14 0xcb320f05a70c9e64284d5efcf0c9e7d088b8491d5363fb4d5ef4665c4dd5b9407bcd2252b36609dbfb2a775fad0b25b87d5dacf3208665d6d26d53758a3fa43d469e6f4625a53c5b3cacd721dc247f3672344b474913d55167ba5ed447b3674372edb6d227d24d1c9ca747695392d724d1b9b6d6ae87b5c373a1363bbc880e10ecd9a14689f8b8119453e9c3674321c245d6fa19408f2d327b9d8708b451e61226eb8da6c5add9866102e5780fcb06eb0a6ffc8f30aee9cb3065b86d23f48b5b0d755a42529dc6c121cc66c9d1b058950255acabc43bc24898bb1a039e6e4f468710f0c9c4f4a68a8932d14c6c92bfcb0186d53adf292291b17b5de5574e5471de5066ac5e0d73d94a28c11ae4e49dbc38a75ae8b0614a2d357444a25ed58b5bc022d3582ea3351acc72395360896e495e083cde8d4a419568ac4ab544a196ab5455d3c170a533187321c33a4befc49ceaa4574b1a404b3adf7aa993e8d5003daed6d5b9f2443d0928e59c33ec9e67581ba9d2244b966ab76fc3c79bb20b8fae072cc9d90eef37981e30c88f46f9f6981d8d13f89c0f0cc2f7690619dd321efdf2935b2f03bcc0018f1465360e243c6e7430272376f4e3ad83b9ec6c330bd83075bc930cee9fad10e606de9c15aec9672b2de04ac020d85ed472a9c80dce866ced2408f2aa7361aaa9cf0f6eb50f559a7236ff77940db6077fa8779aed8cd0259a9b129fd639800a0c72f901ad69c4a6d665e73 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b379 : Impossible (0x2008000100000020000000000000000000, 0x2020202020222a262220202020000000000000000) :=
  k 6 8 12 0x526f34dc96bd34da67a3cda47a62642ff216743bce3fe98f9009c167a19758a9a20b332d59d2da3c25a8cbb6694d1235ef3635c89eeb5cf6535e5f0f120579b18666bc8cb1ad731de6b6bce61b4a3e844784a000f5d32fbf4a7ea8a63ce10e8723485d3549e7c8f54d9624fbfce68fb2eb34fb32087290e7638661b55b92db7d29c3dc25a946d76a429bed4377583fc0961cec76aedc6752495af7ac92d7baf0ece6587b1c99eede1809c1d13026e3716a1e835e027069cd526143a5dbe0c9619a244bdaed9b13 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b380 : Impossible (0x8000100080022000000000000000000, 0x2220222a262220200000000000000000000) :=
  k 6 7 13 0x216e9c568ad42c29c1e13729870b72bc60915b1b5ce6595dcc29f9229cb14ba06513be0963260658604c39a3b913dade276a27f004e868c1e65e55b38192dc689990ac51eba28b321de3c1522cc09c34059092258c0bd2f134a7e5ee799990ae2ce56b5f632cb289c0fc1eb2e0e82665f8b18735ca245b9935f73b14993d5735cc9fd78661876cc4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b381 : Impossible (0x8000100080020020000000000000000, 0x2220222a262220202000000000000000000) :=
  k 6 8 13 0x55bc70daf5e3948d68a4377b8886e63dad183e53b5ca9e53ed02fa4ca55945412d298a8577a7da27884ac56cf85f29509dd5eb2b82e198b30ca28978e3078b3b67290e665ca4698bf70f30c92bd14c64321a434af31897498609e1cc96f908f5e88ff0cff691ea48b13989694c99e2f790d21ed228a987ac4b5cb8b52ad66c93876cdb277baf043c17808cc796791511c307910c70ce12bd9bc25785386e25a53ae7c344833ca8d9655d96c2578c3312c39fa951b6b57e4eb042b75e1ab8676ae7c532b4a70aaa63c7ab813c4cf83c8fd44fc755a637ac8699c4bb66c3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b382 : Impossible (0x8000100080020000000000000000000, 0x2220222a262220202020000000000000000) :=
  k 6 9 17 0x424af71a27a3f8663cf04e3e1cf94dcfc90385e3d9f6859a5b245bfe7cb4a60b573634fa3c0c39c2596ff694a39061a65e3b5c33c512ae034c16d01672b52f25b9589f49f2d29d244fc9a3481e9073454a6d2270f75cbe0b1670cff9f8d94a5736779bc8df3ce09092bdc2977aed9e209bbdcf1d4ab8187ae199ad31d5e1ba51136dcd698eaf0cc3760b719e433949e7d36e9694ef9b0d05a256cc54c41f0cf4619362511394e14bdb37aff9c2416bd6a911948a63cbd29a68a8af5d0dd5d416cd3750a09f4a87c3b67d91ce9f87f2d29a2aa44fc3310cde9d73dca5789bf5f8f2056cbcb309be70e70f887796ce868d7f3873c1fa92d367f371a247a7ebc77bed99ad0e7a5d16436d6cb3b582b6f4b27b6f34ccb51b1495ae4ee057d56e7b4d46b336db04a4a93201cf193e305db37192d21f8e5e9ed71a8a38dd20210b1234d987359b27860bb6743ca81a279e19131c403d78c176ce9529f97eb85c5264e4b26af96dffc8580e713433b5fe9f1ed5c8ca468aaff77acc76cc4bc656b170f10e2574b65e73095ed82be149c2d154ade9bd70bddd4ba6d7398226ebc1ab94a9039dd78e35dbdefcad5bdea8cb44f4c478e2e372f2a0b866c3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b383 : Impossible (0x8000108000020000000000000000000, 0x2220222a2622a0200000000000000000000) :=
  k 6 9 15 0x48d13d944fd38b38cc1e449464e068b7c1a6796fa76180f132ce411375ce2501e631d73470fb25ca56a5aa51c3f1305933c49314b167793cc675240d12e55cb99f39c254bcad31880251c5699c99f0d32e0b6190e16bd34f42bbc2dd3a967932315deaa1d399296cb75e38187ac876374f07824130304a373045c1ea5d2d23f0f15b47a5a436bec690abfc98654b82c998b3b1b07a2715aae88b04e72c6c1703554da225980f46797af3f0319de56aba6489c9c169902f7590d86e3c4d9e67da3a94ff192cb07bd7431668b6c55ec6166f05d245825e8d4ba4c1ea99e6caa427a33ec80d03cabb67f8d4b7afc6f8d02def53d529902feb323ae14afdbef69968589854ac06d97089593b3b7ebdfb5a96638cd46ee18421283e1385a6d6be8ea4f58b3266c9924a4cb03c6bb234ea05991d68b25fe8e0cb878ba74ac4c2bb385227658ad4cb33cc89fa3bda43852f89a2b40bb2dd9a6489b83cda118eb9a67d7808d73259815b57fc2eb9fbc8625d574586194abf94605989b70bd9334514ae86f5ba9e48f57bf9a65afa1dd78fab16e076b9ecb459a613f9ba99c68998ad66e212f652391765434cb9d1690ccb82d8694c9681cd69172a2dc89aa5cf522a6dba95897d66345b57a96b9ff2602710c8f45a4712f4719ba72932d4b5491f52ba9f65aa54fb3c6b54c094a9fa7b2e48d93576493926cc941663fae138e16f5cbca2301a45a64af0061cb82c59b0da38654b24caf976afa82d560f23e16a5a35491e194ade99964cf10ce3e18b12dea1269b3e8b1be15c18e0b15a40079ecf4c865c845b8eeb61873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b384 : Impossible (0x2000008000100800020000000000000000000, 0x2220222a26a2a0200000000000000000000) :=
  k 6 8 14 0x2524430194a7960f9e54e1abe6f76f0154898643355950aff2ceb1c89f8c0ed60e1b647778398fc8ebd5eef071279586fd64e7514e860a770615e53d15a559ca1a53c5a14dc98c39856895e5360221b6e9b9714958043318e59bf28f311b67c0831cd7762218934ae1f08479d3e966cc5a2368b1498f05592771ae6d9b260342f2f16857b634d6e55ed96c893ae7f3a03cf9629a57401857b91a780ef8b4d843c1b4dc87e0b4296df47b9e0d8a763b05b5cf478c51f6c2df045b21d83381b8f15c0ce4ee0c351e38e66a91ca0e51e6e112e2ab4e649f3e1f3dc399b354b9fabdb37573d55ce8873c1fac14f693b884d5073a2e282cdf6aa71f70913f9f74e1b395ba3a947d286cd526cc7dc251f36073fe7c352b9e7cf71cd2a71f7e923c39d574b79aac1990ccb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b385 : Impossible (0x8000100800020000000000000000000, 0x202220222a26a2a0200000000000000000000) :=
  k 6 9 15 0x5cae67bbabd6436c85f7b42f12f3b772265374e4732c39bada3de53bde4877919ddaeef20971e557bdca574e10a1bd60ba8912bbcc537a6c964cd00d0b4f05121168beb35897a31674b4d9b787186df340d086ed643d533c16ea99734f17574e658e44f9a6dce5335e574e65f938ca7720958b3a5a6cdbd73670e72bb7e04ae9b66a8ee12ff2273a50449b9de40faa759445f93d18b38403774a23cf22dcaff2c8755de76bb294c4bd6430e06469221a3c8d21daad1c098248faadd64696dcc12ab34ef32ba3aafc9866affe02d66e2b447434ac59bd326789569eaf4499de9e3477ad7341146f31fcd139bb4486ed12f58ad42d52ef982a22c868c333dc3ffcb669fcef245a315b8b73a1bd34a75cd86a2f96ebe5e4dd517cb4ad868df74c37c767a6108db55797a9a62cdb986dc5f2166a454f94f70c87e4a75cff9c67884380680df2719126e6d36af1664cf1abd8cf34a573d1ba9025b45e2d5e23c19dc9b0d7ac6b8f7d33bcbd3202b7ce15e42cdb992df516f55b0db3c16628d302eb914e870c12a7cb0a81be37076aa4caa21873d5d58af115a2e4713d584f1364f172193364c8ae73cc7235f0a472d5fd590584d0af20dbb4c2f1a520b0778a24ddc36d1fe4f140f91449593316665833 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b386 : Impossible (0x8000900000020000000000000000000, 0x2220222a26aaa0200000000000000000000) :=
  k 6 9 16 0x14ca8f0c7b55b6d865ae629d999b6736196dcf07b7ba986cfae969b3efc64fb5fed755ca8f1e9933c4ca4ce4cf694b4ccd3a990f791a3744991d653d3213c8bc8c75cf1b0644dd48523926fd5cc75cef3a7d619eb9365cf7f9b0dc7cbaac99de6013752c526726f798067a1995739e64346ce6c6da64edfa6721f6483d3e5aeb93adfe47338d36899a96734cfb933d0eb9bd7a97581b0d71e5bac1f4886801a3dc4929ff3948f1d607e4a5937adb2b5b9f92d6d9c2dfe7a952f532be5bd375b28053da03cc183e94d664e5329aa603c8875ce098ae38916e3f3f1726f9605eaad42f42f1f3d07358339505b87b9c6bc0572a27c53b91ee37523d8b94e24876c34a690eabb2e3980d03f9da680b241c345c6916e3f2f1abc33db453b4f8fe2d99e70bf2c76acdd1f26f247b155a7312d173c2d754e69432c2b9af523931e2b9d1c8e46d8feb6d8fe9bd0e569f77201721b8e06c3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b387 : Impossible (0x8000100008020000000000000000000, 0x2220222aa6aaa0200000000000000000000) :=
  k 6 9 15 0x246b1ee421b995b7cf1fbdeb367f91ee422b7cd9fc68b30490ec96997a3a4ed11efa4e619fbcc886e25598b3c7efb5da03219dadebf524dc5f4939e3532acdab1664ceab91a54d6f634f83d46f6721fcf1355d73a4fe459f2daeffcf1fbf07fa933fde8b7a9dde165f34cfa42f655d9b8f053f93190deb26699ec956d5d92ae44f286722fe4c6f5d7209a2ed7e6c62cc64e3c0bc142ac916f13fcc77b221d953ca2678b5b6fb850163bf132a75cf46a5dad59bb932ef7653dd15dd16c133221bad9be46a99fc3b1ae608b34cb076ca67ab72662cc19e6752a51431d94244bb37bce13c5621e63b728f36bb21ff3d57631fb9b2feab10f365218931da471c8afea9d9f965355393996ab21d964cd958f0661e283c20658cf412a5eb7249b38495ed579cac8649b1c1361a260bf8da02cf133d2887cb617243e5b18921933aaff2644b61243266a5b2f1ccfb3ae54f13d95016697ae573e32189461b9c14ccb15b649a052862ce060cdb36b1c72e0967f2df3a2459a3844332f73644c249b364ed2dff7fff4f8fac866361873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b388 : Impossible (0x8000101000020000000000000000000, 0x2220222aa6aaa8200000000000000000000) :=
  k 6 8 15 0x8b25ceaa6c974cd47e0b166a932d526aedd2b3576e8af58aa5f24c2ca6a5f6505ff30cc9776ff790d4bcaf64f972262ceab2677fd21c4b6db0d10e8aa1d9f1162a48835c1369bdc83ccba54ee4b50657e525f9b5d99497f90320aecf2beb82e970b2677b4294bacc96d174649f5aa4cb2bf89bed43e9539c562b7face2b671650ccad6cf2b44f10e09813c1d83304c17a4d955ed163b47815e2aedd106eecc531e115695c8d13aa72b21bf78aee2f21acdde9a5d500c99a9709c2fb465248210d84bb303ceb5cc92d94bcb799a1d2fcc80dd9f0f33add524369b64014f76663ae6eb4814d24dfa95546dd4cfe1d4cff9f180deb4703ad1da4de080352f328443c2e54896bfdcf304dd9dd7ea8759aa58ab824dfaf0a8df2d33dd3d6c9e085c16c3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b389 : Impossible (0x8000100000020000000000000000000, 0x2220222aa6baa8200000000000000000000) :=
  k 6 9 14 0x16b74a782d63937825d1160e22700591da8711e0b2eef766d9ec80c2b9ac17098f9c91dc8ca4ce86993bd32058ed72f43d2c56e1292e6ab8ad12ebdde0b5c8ad82ff9bad0ae62b5cf39a1b0f562bcad21ba81393aac8b29be46e6a9b372f8983f6b29b8523f9b64c59f8b93c5cbe276b7a75cda694d72d9261c9a7dad96ea459755a3a489aafd64eeb05dd396d973d8dcbdadd32c1765b0c96d71d6dbfdc30ff307c851b85a3f36288b976d92dcc2f64cc56bb77044908b8baff385ff364dd16699c13649576498ca6c86cb8c968973185f13d1a96158f33545f2e08ed72715e0b2d146f121ab9007032c17218e87ea0bc0cbcc9e6e0b3781e602cc62376f2b5cbcadabfc3950c720c03fc39745cb88ccb352ade0429f8049e64cb831140ff0e4ecb0adb69803d1d111a1dc93accf872b538e4ecb05989b4cbb90f36235499e2b695c8f4ea899c64cf4ee79819badc3892c8c3053079fae6e322d2b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b390 : Impossible (0x28080100080002000000000000000000, 0x222a262220220000000000000000000) :=
  k 6 9 15 0x2368adb22170d90cf62fcf5cc53accd82391d6a902e92a5ccbb26459ad53ebe2547a7492075f0818ad43d8bcfcc857a0898ad72a7d8926458645280a370d50a8f4e06cceb2d419ee7075cb1fe5bedb22db3cfa8169df14fcaeb470908e4b2ea8a46549ca29e5f16bccb3fb67214f4b4cb6518d5e3c5059ad35a7ccd6af70a7a5ee50a8291870335b1780d32f9d6d354b85732ff6f178aa19172301bc5cd42bdd38a85146bc56c58ab13ed9cc938aa2f4b15850af41b9a12bb9ae1010ab5724d5235f8a2b22d2b248665bee5498d7b5a479606549f17fcc8f297cd5ee2a5404e349319652cd5e9c1c8959166a334ab31b07dedf181685e67e6af3a3d8b15a97a3479af9667f57e2641d52fa58108614f07399ae942b46fe63669eadd2c0ba4b6d9a67cf569065a48171b4a98ded4b64b1e9334c0816b04ad73672cdff6c734c66dadea667dbee267ce36972c25f1b4a9ae6fb8104f714a5f3354f8b39b1069b74727f95ec637bbcc57e23bc6681739d3d2be27a902fab512af631bda96acc54bbebc9c956c9cce02ad969962a190140ea982f12a81e336abf3332dab152ae756789b5432fc78a51d19326df6a926327999de992a77fb6191ed96c1f56d82eebcfc88b84a4bcd3c77b6081720be065bb59cc2f93e1e15a95749ba6ad2b64e9012c9cbe5eb23481cf6d66e1f024b2a7736c54d721a72a2203918b2bead2e704c0b65e3d1bc175e1360aab6a9d5b85b53974be32bf37abd9fb31b620999614d96c81629ae729926b837d1f8579e1c260f02f56ab7f1d8c56ef05ca02d1382f96df68360b937b5c34cb9d0c4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b391 : Impossible (0x28800100080002000000000000000000, 0x22aa262220220000000000000000000) :=
  k 6 9 18 0xb2b9c1ce769396183b5b2724d2ce699ed4e6ed79231953fdb6ff2e5a88dc69e6de0821df12878be47be43b4aef615d5865c0d1264921171378e846bf052c9006af711dcf540baf710c5e56965b4298897327079adaef2b4cb893f5926f580dbae641dd6b4f98ad21c650906ed5095cc29ab322d2b44ceb378e734c7b4ce6d0f2a0e7378947b5a77d2c1341a24f8e612b22eebc5aa7827ab31aeb946ce79c1cd307aa7c6e732feae7149578f07889745f1a5645f17089725bc394544b88fe9e962a2c6ae94af25b25dabc449c160368f6a87ebc972db25ed38639d3d9688c49b0d322495b832c813f1cab2d909e888a49c4d822bf81144d63c151649b24f928f02799d02a84f9479d934ce0c16c4d66356602749734f82daa4b3dd167c7bcc09e04ad14508444572d7bd16837c869d2f03bacbb269932fa64cbfe3c1d66ca4ba674f24da642959aee7cec9e011cd33ae962927cdf4b279d4247c26d3e1aa7e84b6298d5164b756b9e63126591612d60635490e36213f1953f530c71563a2c1e84c99e26933b0deb21a8817b1d72af7aa8956632bdad7ad49ead53d5227bef95c997bb21fb2c1d33e472fc0131674321a43459d5e42f95aa416897f1b4c5b8cdcaeac12e6354f823c4d8519f570a8ed369b820baada2ade091c3ed372cab32c4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b392 : Impossible (0x28000100080002000000000000000000, 0x2aaa262220220000000000000000000) :=
  k 6 9 16 0x264ef32fc584d790d02e334c9967579810b4b470a77997dc32d42d2b9dae614ebf9a858eed99c8e0f49662f3021f09b3b17e5a65ce9973f17813282a6d9f86d78ad6ee6414d9f82c3d7c455a57ea65f33d36c5f43c683374c99dc664d144e89d1a25a69961ddb339272322c56abceda48b209a2ccd2b44885365a319d3f0ec7134ef14ed732e29996e12278525a54dc99624d99a64c93254f47234c8cdc1a2bdc8b61725b6555fea666691a164134ae13d7ce445967de952febc299972ae5648344296059574a0b533e32a644f324454b9786a9f921f229655e5625a2d2f7722e2b4a9a7f2409857c4817f27c44749a473cf73e2c1b4d83ce96a47fa64347924ec71491c0c3257f96134e9f4921b0f3a592d93e16db406af736e434ae36e9ebc84bde346e6134cfae71726e8130a64715c291dc42f0745cb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b393 : Impossible (0x28000100808002000000000000000000, 0x222a2622a0220000000000000000000) :=
  k 6 8 14 0x1122fe517f0c1bd48c8bed86386069e172999e47ca3df8f6a97f1097a3cd23b6df7b5c6825ed9f56db716b2c5d01aed855d29b715b189f729ee59b9b786c697d0126ab0b74759ca663f572f58a665c8d87791e0e7c76e53738daddd468fec99ead67298f0cb8ca5fcadcc86c53a1f2c5346b9b6f15caa33ebeb84c19a6cc6e7d59a74e49d2e76b0cd305c8ef9c4d12f3784d12fd5fac8ec62cca7ad340e65f6d7250c54cf91a2c7b240781dc2347cbbcdf3f992da1a202868e2bc4fb95294cbc3d127dca8c932fc78ee67bfe5f0db9873c1b63c98222111268f5e44e93e5e0d13a20424d12263fb2673902f5c6da4432dde4c2a9d654c0b2b470c9c4bd9c5690fece2ce86437139dfd5bbf5627bf593c29cce780d98e7bb9171591d8ce9a13 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b394 : Impossible (0x28000100840002000000000000000000, 0x222a2622a8220000000000000000000) :=
  k 6 8 14 0x2132002e64f3932b661b64384ac14292f727638db0b4cb1b329ee83a1addeb992624401391e2ec299accdf22519cd69d391db1eb05ab90ef85a53a81006b9d3ce9231a76b74b126cf8b218cd023be73a780e180df3c39e4d0afc5a7cda35e8723a2dd586e948f15ce834c7aaaddd4c716591a66580e29e2cf7722522f85ac3e10b509b9f13e4443243c3fcd11587305b77910b689309a226692d566591a7c5a59962914bde34ee674e4783 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b395 : Impossible (0x28000100800042000000000000000000, 0x222a2622e8220000000000000000000) :=
  k 6 8 13 0x172755658b85b64d24a093a501af78edb6603227836cbe936416973c78809b777bc06e30da548bc42b759ba9537301e0d42fcb3cb97a2ac8f179ee6ebc213c8499cdd50fc1a2a298c96d72fb564a97bb70b68b22b0a6c3443131d086cc49a57fcdc6f976e2f0f2bcbacb357c8daaf2e87c579cf06bdee4bfd199ef14c061b633e772e5594d2a318edbef8934ae877b4f8272ed1962c0e495ee3ce9696e90b9cdd72e163cfb9d2e15281346483b4874587dd0f345453ac2690d1a1332271962d146835a28def9c2c697fb01b738ca1049ca878f30bacdd7e4c26a07bd928776f6a19fe6559d6a34afd23630cc46592ece08af426959d31db6dc36c2d0e557050b45bab34ac7687715b57ab1c785828893ab63d28007ab16709b572e030e634f18c81c1529873e2ccb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b396 : Impossible (0x28000100800002000000000000000000, 0x222a2622e8260000000000000000000) :=
  k 6 9 15 0x4e75782f73aedcc76b8daae74604dff219793526810904695a4d938730b1e68bde05c88c949b23d1a16935bb86d91a785abdd038d0b3519a1ce46aa205cdc16d7e098a0271e4cdeb3adc66ae36af61b82275991c1bb9d301e0e95bbb64dba8d4a0232153a7839ac55a698f3bb8d3a51619a2366c98ca17e00a59e198f39a4d7aedc2188c79b27383b4b6f97126738af0216ece19bd0ba6a0053390118f305bb9d7120275cab044e67c244e0b733a723f55e28d2cc8ecb8f3422c9d136b72c980dc745ce5ef03ae40e94c585595e96a35c9e415150e63b4ab41b8d7aee362b6ca0db3dcdd5eb94d72ce5145787dd79345bda83130799456e3e2d0b454522fc324e2b45a386df268ba0cb8b21bf5d1649a0dd439c006a53dfc455b732661916e196195ee35cbc5f4744cb0e634f66e17b5b57a2559ae469f0d13e30ee35a26cbe0c1b24c1b64f0013a58ad0980fcb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b397 : Impossible (0x28000900000002000000000000000000, 0x222a262aa0220000000000000000000) :=
  k 6 9 16 0xf5f0043b4af69bc457e8e08159ae01167a6d415decfd2ed5a6e173195eeb17e02bfc629751104cc016436090f4dae66312645a4d1215f8441ea0504c2b4acd518e4c0a35008ed4066a75dc0902b9ac56269dfe7caf0bcb19be067e6c8cbd60b54518e9e08be541aa15ead1ee44003d64e159d31db39f1a26ccb3a5c67eff5f3dd01186e645b8cd428a680c575a23b3a715c8d4e3ad11d9d73663b4b3b15baf020ddad82e7cf4bb2d17bcd45685755d0d2b4ce9f193ae15a5e3ce56a8d02c4fa4a377ba8d119b32da25ed6b031d565b5171c215e8e296efe4f48d874c2b9af1e00b1b628071922dc70e90ad560b5b355e1735f9643b52db7378763b5421b32da51bce57a5056eb493935da95ee364bf0db6e578fabb5f05782f8eadcb2da45596e704ecb4780f7956da422b2ad14b324e1c8d2fb5ac7caf090cafa5b201c41a7b8bcf0beae123fa1709bc701b85b7301b239ace9daf82be1e3c9791acd1bc6695ebdc2ad78e23fa64346b91f56c97c2b19d34c9b7c2f1f565b4326c3a7545b74250e823d501bc3d2cb6f8e6b1260b5282b7c11767884be16faaf7c2fab2db25d26c96a34cbe54aedb0d85aa36bb6c3aad269b7856123b608e1691fe4697899397321b0b587e39acc62b95eb8596d75b545b6c647b6e16d3cfb77c2e6bf2c4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b398 : Impossible (0x28000180008002000000000000000000, 0x222aa62aa0220000000000000000000) :=
  k 6 9 17 0xe4db970c6c6d2180edbbea8924baa98e578b5e68ff2d36470922c77a6cd52e7f9e290436e665f2d15a47de6cf14ea6e704da689e4f0922fd6b2d5b7332ef76ca9b4e99244196534896b95d2fe7ab3a6ab878a1175b8c5d5996bcfc9158a9a5d991117ef69be5c295916b9fbea90fdfe481bad220eecc13a572315e6e2bcdc6b4cf5e8cc148f463d62b7580d82fcc466172132736cf0e6996acc6f1759c2e45fee126dc6fedb6b37bb0a664be78b8a14eb9093678a04c86dcc92221ebcc6f145364877b1aa90d7986d7ae29115e13221f93e5a8b59caf05c13d5e9bd34cb0210c56b9ab94ec7f5ead8da9c4be9265b0e7ccecb8aff99a74855ab220adb3c425e458edf58a7eb54d7315fc90315ac4212b91824480962c0bcfd64f658ed46e09aa76619227358a4881cf2c73651b5c9fa872408d2b6e67cd72bddd6d96095ef5463db9d796456b5097c2776581321adddc926997563b573aacdf27649bbfe99e74fa15da5d413a8da2f5d963bbacb373affcbcf5564672e599fe7af8a413126b9820d77bbe26c9f083579d7b96398a6d362fc77265c8c47e40bc03bc86e7196bd729c91c4d8233c39d965cd95810d46566a3fc22b2222dfe64333b5b501dc17fc997ff999073b191ed66877b3c8853489f982e9b40ba3c077794c8f624fd42f05a17953d4c076f4f03f5f511a57234cfd011532ad64181576e3520e9ea8934ac1f2db9a64af0491382f095e44ca82e3fb22e90fcc1323d0a5e1cff9f2db3973e8869dfe71a2bcc68d48f299d38ad4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b399 : Impossible (0x28000180040002000000000000000000, 0x222aa62aa8220000000000000000000) :=
  k 6 9 16 0x31b6f0b4cf8b8e55d6d980e0bc6f6dcea3db209dd784eb6de141dcd43e2158ad22d130744687e40be1c60382fd42f23fe2e10b170038ae10a7501a0f1c6bbfdee322eeb44865009f8e65a278e74e66f0311463ee4cb71be648c05824e476b8db39503cef85a6341a47a0c4d96cc0705e38cf3b0eb04eebc2c6bbecd33daa3332fd459c8eef614e16b542d4231b0b7c615e924d70030db83baf16c67d4f96cdaa09e36ddc61c25a7c8aa037b75b6e35ea158adfbc52624991614d2bf5c2df275c06f1ce83580d01a24c59c34132ccdc22da6fd7a2d8a7a3319ab8dcc9f6329c2c90599d625c18ccb91ab3f56bd3245092a01e2c3115bb325b0bdc4bdd40663b675b74a85df0a24bbd06f912e2ce49998a626d3e642ff1bf5b8ed690cc7237af72274491e273a78dd35481278db70e14d82ecc0e5d60b445d054e9b3791d969923e28efccc52c8c72a77b6439816e3327334d47f68c5702ef9a2774c33658e365893f2b5b8d971471ff7d512f6b71b2e28e3ba77fb0ca6d93f247be0423127e46aa78a4b986d33ca9d75ce950e3fbb9b5cba76582dad9e71471933f540bdeb6a3773877c1fa9577115e47a3dcba977b6424331d669405ac8e79a3332f8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b400 : Impossible (0x28000180000002000000000000000000, 0x222aa62ae8220000000000000000000) :=
  k 6 9 18 0xf532fd044b335c9d15e2b449ae7862a2b2315b6775d560a64ed74e5790dd024eb6d5193d579f161b4cbc2daaeeb0ac569d76ef43164f01180f2695e0a032dfaf937222e0fd44765e200d44767e56968bc049ebe315f16b4933d093c7da66f8db78bf9bad0512527295c56693448f588c2990d8bc3355cadbe743fac5681f4be3b5a6395b67baee4c074e5689c49d28ab374ee237259664c5408d274cc06629c7040bf143d51262a77981591d9724c54d20749a9ddc9956190388754eee4c0b8449e3d362f3bdc6cb6eb8765b7322f542b91f16857aa41ea829960a6311c65148b1ab52123b5b3f90af02f015c17c39332d9385fc18e8645d5c873b5826c5f4d33badf2e3595f6a200b45f1d96434af19a57b27c92321d64aa09a8dc2108312615a566bc46b75e086ef21c2d1a019adde6bc59059b6dc680709fc80d0b2bd2e16d1cd42be178216997c085a8db662db6edcd6603f50c8972af187c093b669585735faa285e14c5695f67a285755facacaddec29866c915c546d1e0e4eab82f11ab3f8e1dd10ab5b6722cab5672be72bdebb59271dd91922405580d0ae871ada60342ba1c5691688d705e672f6ee0a83fc916f580d105b24c0f885e7952aa7a01c5624c2cb20a037864589036f1c6bbacd4af454015a5e0b70be64a3e851582a0c68060a87039168c5e878d4257a0ecbe2fcb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b401 : Impossible (0x28000100000002000000000000000000, 0x222aae2aa0220000000000000000000) :=
  k 6 8 12 0x232d585e314418f154ff3913b5c382e139724a2e51154d8b5c85765e27f944cbb1caa244cc4ac86bccb1674389ac7bbcab12000b2da5b409d5fdc6b77da7d37419508afc765c64168d6d96bc549bf37fef04d2ecb4cc1ec0c60b6d42be1d8b41baae5daba1a0dd289bc76ac4665a5659fefa0ce9932db24415a6315b399743c4b4da1a134c8ad13fd642988d15ca26311913f9e825b51b57a8886029ae4c393a1c5703148a7c699e1a67eb4e4b77bf8b3e8629a3ec26789628647b42749c3c56852bbc912baa24ebed21ff1d4fb274322d94a8880da6a26c9c0d3286a36e49ed8ad71a45b576ae5d2f8da54ecbe1b734ce4e84932964b5cf4426f0ec614f4064bbfc730c44b4ab4bff98aa2bcc56cbb3a673255b5417167438afcb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b402 : Impossible (0x2008000100808002800000000000000000, 0x2222a262220220000000000000000000) :=
  k 6 8 14 0xf5700c2b8d6bdfefd493e53569a245dc3d6889247f5a2e12b91b0cd7d18bb49addcf9b2d9ef0cfd5c78fbd411769be74444d60f92c9b4d1024e476391a5cef3790268a546e79729a519d204d79ef32480f259349be2c48d92430482bb51a947cc46f4f39c337c3640af1792f4d98835269900c2ac9e26cb8af88ac537f5ce50688d2b755ef6a07b268e54d6e9126dcfab45038512d26e636c715ded4bdb87cc95b9a3726abbdda6f8c438df1bc1cdb8d03853738a99a2b4398e7e47130daf4ff32012e7bbddad9e7abf437f5ae3692f97138a0e7638c8772e64b77f267ac9d59fac9ec60a9fcaefea340b90ec6f71b6a6f130e62cd4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b403 : Impossible (0x2008000100808002002000000000000000, 0x2222a262220220800000000000000000) :=
  k 6 8 14 0x3323972d06b12f3c68a6047f915a1ce0e2b413831e60d62dc7f9a4f14d304e1c2980c7368b84bdd36e11531734cb6690df7888769a59301ba8e6181dbc1db365ac78025a5483b92970cdee346f01f57f952f549a39b662e7cf02686b3e783d9a1c92b8ccc73a6dd9a44ce90365ae7b8c3535ead24c375ab8db3049d8d96dcda5de72341f08f299b21aa77751f563ce723d48adf204b17837ce3cdc78377bd900659d226a9663e0507b68f10d7936ce8d9c7f6ebbdc29e739adb98e41eac87a2784e93580ce6e4a546460dc1cd7936c99dc06dce2b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b404 : Impossible (0x202008000100808002000000000000000000, 0x2222a262220220802000000000000000) :=
  k 6 8 12 0xe3629d4d9ba9b749a04c99ea89fc9c6977f2719f3d536e4ded64e7ce798ab931512e63fb81a5c8a1a62dd41b2fe38ce56246e6eb5d688edc6c1e3bb3642d63c2d3a67cc47d5c2d04b9cb370404eb2089c2d04b9cb370404eb2089e2ee10ae3fd75a2313dc215e2b25ae57dfcbd54ef150b429c66f9e2ec4771b5c69b3266fb6168ffc3b6eadcf54736cc468360f0f172cc036660e531f0b271cdb3118d60ab1d66ad99730dbe59f3c1b271489b77bcd57592bcc88dcc0982ab07fa9c9e1d31dde57fc973048bfe7e68aec47e414167aa277dbd5dc76cd4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b405 : Impossible (0x2008000100808002000000000000000000, 0x20002222a262220220802000000000000000) :=
  k 6 9 14 0x3d5548998dceec7aa9135a78358f33a289361f902e7441f0092cdd8e33e7ead8b07f3f97ad43ab93f1b73752a52ce3ad8fcb15be7d9ed847fbbe8b2d367b611edb9de6ab98dcefd4dce69e2b7752ef9dbf6effeb03a6d934e66cef2e741b2712603629cf0d520b95a396e6035b689311f8fd587d5c640f54840f5413dbad8a21db0a4f96a5a2bde2ad5423dce88236497354a7087a9c5664b6ffc9fcf3b1a2c3e33679cc5764b87c022f59aefb6d93dcba238f0689cceaa44c48aa24c1a25d8b4522705d5301ac467a553f06b7304af3a4e724e5564dc64be4ce1295624eb2ab82f9d10d98a27ba58151fcca8cd843b227e3f5f5aa7fb4876d364e8f5156c7b8366ab689b0c7f64cc86aa5cb817fa7ab668b80d9a37186ae6a970bd72bd144923c08aa5b979cca71b6d75772cd7329d575cfee36dd50277b46f6c329dbefb6b1ff3ddd5351bb9ddaeb5ed737a04cd48b3817a4d73ca63fbc7dfab9edb519e5765b44d8edb7568b9f386e8a37e3eca75cd46f5f9c3e42817b6755dd572edfe05f29eaeae0e1ce66cc998a72fa5f3a8aadd574d944265724b7af564beab6d227e3d7e8d361250ae71a5e5cfe7927af2bb1ddedb6d8f6c777fc1b51f72567ebc1b44eabb84154bfb9eafd7aa4cec74972f0926f9cf01b39db5588758a23ad10f9bad9c09e0d73951b3ca76fbcda97dde053bf830ca7ab7cf9524f5a3d5f990e5dcfed7653ebc7da73b5b99b5cebbdd28f95ced982aa64bf0a921de4d4a3e02ef7aedd73b1e0d0af8362b9bfd6468b72d688f86036f9eaea91ec295dcf9e53d5459809f18323e9f1c9a3859cdc66ce799d3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b406 : Impossible (0x2008000100800042000000000000000000, 0x2222a262228220000000000000000000) :=
  k 6 9 16 0x8daa51b48bfe66b21b27c2863c92ec2a126c90ef1954b932afcbf5f3faad34632a772657f979920a7ac8936ae878b907765650e6a5de486cbe3ab32c26d1d12dcdb6cf34572c16d9378adb6302aec64911d59d34aef6b9d2912e079da4937cc66b26f9c56e35ef0a22b4c098cd73c0d9438d34ab4ad4b19a84934af4adc9b4da38875badd7d47b88f8beae128ebd7be51c471384d990d79ba84d5ae8b70bc624fcbf2c4c3caf2041fddaeff288935ae491ef64fc899bad3e5df409b8df28ae87235387c51a57a5f399cd8d0b0270f886f3373f58e2b84a11b33a79cff2e2b36bb1c8ad6bdf6a16e3fe68b1e7971b243bb8f2ccbace6d3a5efc78ad42dc71943d89b691db9cd674f06cae7222051a232cec9713b100df2c084b69bc56a5c6d22e438cb9fab24e1e44ce7834b935f5999e26437af31b9ce2b75ccd9324c93be749c1addc4f7836995dbfcf5ea465a0b02617b21b9caca956d725f315b641dde4d28c873e7c4f06ddfee737723eaf782c339c3e604c949706e4eee76491610deadc95b70b39cf371ac7b93f22ce0b8ae876b99c1c909257d739c8af539c2d7a70b4f9c3385c6d0c56b7385af5f38eb5efeac5762b6c8e35b9df38ae869df84f3d677ab3925fe5cbc1b8346ab9b77aca8d1cdc564b87e702775db45ccbd7acb16e382cf804ce9c2dacdeeed6b998df27bd6a49927cb076986689b2efb5c9b2b9723dbed2ee34dcc09bed0da51b6274b9371b477dac5f57d37f2dcf071599603 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b407 : Impossible (0x2008000101800002000000000000000000, 0x2222a262228260000000000000000000) :=
  k 6 8 11 0x649f1cbb25cb651097fab9702eb5d8f04205fd60f7270a576771ad41df07a4e66adecde32bcdcbe705245c38e30685da77bb3745356679c3cd9ed65022a5ad9be70467b60e23e69f741e0c86e372f24cf724b9787b6546b9a13df8caf3f1d4d1bd44f7548d2c7c30e64b47ea2e459a25c9c3800f5ac9681f19f1ad32264922225cbb71059384f1d12a5c5767c54577921ad9349aa7c56e595603 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b408 : Impossible (0x2008000100840002000000000000000000, 0x2222a263228260000000000000000000) :=
  k 6 9 15 0x7a947d8bc2cde46895a75e2d79a526d2e22d2270b30e980ed2cdd1365d9688dd3bdefbd1c66e8e2b019edd09364695895ee85e248bba489179d301d8dc9a24f3eea345ae2ffb62bc4dd2d3ac8eab789a09c8ab1af375b0c56cce12cba24605ec69349b88d65c2ce8df2721da4d49a3cff259f6610eec98ad7a24d851ae468922e74b18134da27d4d0e2b01a96e91a3cfd1da69e7f472b595ebe2d384d939d713c8d13b1319bab7ce2de6232b4785fe5687b5ab15beb23d1ad6ccff3995bf8b46893cda4d863de34655af578badfc5a311e270ae868b4937431126d8f8b366bcdd279b9204d2bc48179cb375cade3588c0643b48adb1db5ffdc26d8e32e36a2343e69c3a6e78dac4c121c101356b91319a7cd668c8653d41a658cd3a6c449beab4c89ae7ce4af5ad0278bd1a171922f890229e7c13996e9660cd1afa6c5674c0783 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b409 : Impossible (0x2008000100800002000000000000000000, 0x2222a263268260000000000000000000) :=
  k 6 9 13 0x6cb8240e2306cbe8d0177bbe70340e61142939960992f074deb21a0af1b9826c3ccc5e2a9f074c0e23e2c1d5852b7bf88e98cd1272b47ba14203852f21b7784e033a7091e210932cdd8e14bfd7d6c6cced2bc42c668cdcacb3ac7f9ec9ae515ebe25cad62301b9349b434624d9fa8f7b4f12f321ab5c4031190cf3394244e801f9c4915ce5ce3dd08f368a13a512e381b44be1d301d93c74f27a2c9384f8c7be24951a2d2bf0996a8dcb4592773528eb964b863f180c479cdc6ff70085aa07d57bed56b0388ccb3ca8d51a8139e0d6ee20f9bade268f06b778ac0674e169376e69c0ec5e0e72e5c544f831569a97a4d9cd56f0b8cd565a66ebc4a11a96d374ed35cfa21d38bc940b0a0fc4c31862bd0521d82e1708ace988f398f309ab40b87853ce625798f79a139aad0ad6e697c2b7dd4d66cc55404d3a61356849889bf0643f5f2e14cee2b579faa1f0685bb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b410 : Impossible (0x2008000900000002000000000000000000, 0x2222a262a20220000000000000000000) :=
  k 6 9 16 0x94e280a1b108f264d1c2fbcd5737e92568a554f2a632ae198245aa043cd3297f924d76794d643e533c37d2635a0c768ed6185cdfebe1d8b4fcf7575ba6eb55f9fa4dd207468e8a3f5e2c31dce322f17164f71b10f386685e8d763a883ae8b02c8fed1b3b01fd6bb4cf9c99a2c1385abe76ab069d2bb24a89a67c7eb27119d34e66368e635c7eb2711a9625a4d404b6cf08953b0db6d10080358674c4b9ac53e4739e652a5c3f4990f2c169a9def289aad066ba4e18506034ae72c7c6d63f93752cdae1fde875827095ef93441f7f2674d398966ac4a79c9e6d3aa6e8f3593718ed4ee272cd14951321a85e33a63ce19f0e18a3ae88939bc780a05cebb0f165a367a4d61e2cf219168a75c490c1ec3c4290df1e11d3303cc141407b370f33b2449f8d46f17913b9d345619170cff261920577b4513b9292e7c93d7ebf789e6be0b4dd6c806d9ed931e8f146ba34b26e7c592113314355a2723fb8d22e09c16eaddd56d57c52eea588c1f5fbc7954f1712e6a5e8c5309b72aecbccdcd26f0cf96c1076fd763a1f8c56e1e492adce8b5de06d47d66b9392765b65cbd97c3cc6c31db7de17a430f9ddf6cea361990a48ffdf690f0f604d66a65b9e2b8ee7c449c511234ad398cdca10a2669922be170b61baa77a004159ef73539e5351a2086a59d312fab (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b411 : Impossible (0x22008000108000002000000000000000000, 0x2222aa62a20220000000000000000000) :=
  k 6 8 16 0x272b5e89544ff7c8c8fa9ac85f004ad479aa98c47a962d06c1c78e39cd5168c189ea57ba0dac8f17998118ff50f444878bcdc73358ec4c777a930c46562db92b54d958f07f93d4b1179ff3b6627da6034c3db57f12c8f77349bb12efe4299cced91b65247a26ea27a733a67ce334ded2c086965c9d3322eb365c79ea68feaa6e24eb37c23c78c5ea6694b5399d3d6729f5fbdd49b9d139d372cad723b4dcda67458ff40bb2d3ae2762709ce96b0ed9e93 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b412 : Impossible (0x2008800108000002000000000000000000, 0x2002222aa62a20220000000000000000000) :=
  k 6 8 14 0xa48115267b152d3a7d4e73425402252b82d868ac700091fee7f4b7a9e1689baeef70b456113a4cc22dac967d0a83ac16c3c49e5ce3bbc7afa1a7322d9374c4eaba55c81d68a926e04d53d4c77b43ebd1a8b43c5cfc20b61f565962f1b57bc1ee3cac557bc2a2d82eb38588c77a7c6274902ff4c2870312d55caebb9288c529e4c48d8b6543e96813151e52db1034e6ab8d66feba54ee243cc2e16089de97a9d2fd705b8ec7b05ee73062664d7359a1b2b166933eeffccb1c74d26c289dcb2b3f609bbd83d50a75f03795ccedf24d41a47b36eb374981395d1a2a47b5e08d9783162ae49c88eaaeae869cee77abd4d799ecb5923f80dc773d65266c58a8f7d1c29a72b81d70a6334d8e519d3ea6ea61b6997d7baa832c1d8fadeb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b413 : Impossible (0x2008000108000002000000000000000000, 0x20022a2aa62a20220000000000000000000) :=
  k 6 9 17 0x1959406cb9585dd48b9fb281c568b30b54a8251ae4744d9433d49592dc2ed47bc8d95959539a57a91be461b5a94e3575dcd0e6176fb1feead13614ceab69a799e393327599e35e9dedff73f7ae668770db228b452fb56e7d5897aa65e0eb37f8958286dd04cc4bd4a2ea9177caae120912dc9b968be781b078163427c0db7fc11ebead932098c91fce4b5aa7e1c8c5da6d93bd643fadd41305ee7ff4f59cd39a43bbbcb348f769d8212e6ed398ed3207321a8a64febc2ca6dd64bdc95a14c5929160a9e072339a43adfe09bbfc13d5acf77b4db1126099273769cf57eb1da640e6b360f61a568f5e05c38090dae4fabeb2593b0c4bb1d1f540b91d1257a5f6b2375214cbaeab65652182d7c137ad1411afaf05cac4bbc9f13be1daf34b0d4e296bc0bbce1c80d6b5a249959a6277655390f177abd7897298275faa437afeb0c96699966c7b7cee7a9cfa7ae09aa648560be15168b6ff48c4bbbec6dbbfdced979be9eefb73899dcf609a734563c92e3a5a24d86b5d8f49928175ca73a119a089bbddf375ba5ee6867eba1d5629cbe032de18974a07121535f3c068944a26f9d8ecb347aad2b1515bc18bab12cab9495e8984df34490aad0684ece0b65a9de92c54c4ef438c90a17cc334735421e679a627721aca5bd790a19f08baad52aa41387cee6d26068bd78fee8625c8f568f71fca7dfa962b1ee8d7363fd260c0ebcf982c5596e715ea9f087d4f1ebc8516a579e8dc1f2d88db5cc5dd65afa2b8da5759aaef5513901759725a763db180e09d8f7abd12998a82d1e55d5eaf5f43cdb47f5f9505cf9896f59d3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b414 : Impossible (0x2008000100080002000000000000000000, 0x2222aa6aa20220000000000000000000) :=
  k 6 9 14 0x326126c6bd09d9b26074abde0febd1710312d55578f55bad69cad13e1c3e0699be60d3397b26066cce9aad2ae60674f0fbaa4e1e2aaddeb25bbd6989604ee7739bbca6dd08f9c99207859cdc3cd6c87348b478acb21ddd306294582d693b51a0e0ca4b81a340e8c86b54b9f873367bf24d9b2f2b12d4b39a4789597ccb1f27c2d30eb767992cf925798e6c7551910bc1b2d0499381e67031e3b506ede032bb12bccb4dc2dc565c827ca3ef0312e0b2499248c9c180d9ee25be66f85c2dd9ca7ebe5f03e2d864ab7d1e99a9a75b9329ca74f67c1e5cc76ad10e97ca556fba6422aa69dea903f08170b29ad3937db534777c312e540914495e7caadeab8c91f030b41a47a2f9695b24a3eadcef05c27268d1e8d9719c2d8bb1ed715bf0c4ba1d8c334deea9696ab5ad169bf9e2963d37c2d565607d372ec984e0a2ceb45c2f3c0bb16b5d8e9357d1e1379224be99f13e564d8c8b0053567a4c12ac548570cf97016b4512e555489cace6c5ad54869981d447d52da6d905312d32acbcc021bedb3c4b28d9d72b82d68575223ecedb6cb5ae12d7e13248b804323e91f54b051da7cc29896e4c57ab7894a4fbf1336317c5873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b415 : Impossible (0x2008000100000002000000000000000000, 0x2222aa6aaa0220000000000000000000) :=
  k 6 8 13 0x16516e2b7d1b6d63dc93928de58534cf9d80ad0380db3ab7faf2cb227ebc322b9456f63faf2c2f64cd93218e65babad8d15c6f731f5d25cbf57a352c4fa05c14fbab72e77916779b182998380abd8aec96ad7d1968b458e35b87dec749ead96a7207a3d264aab65a66b998db3fe6bd3ab2cb8d7afd5a2e579e59796a5fd6b9a8f90ebcbd314b978381eaaadd465cd32a4a71664cc06b1d1b3d53e089f565931ae32216754ebc6a381bac161fc33215d5743935e64a2c03a2e43ac26f0ecbf2ec743 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b416 : Impossible (0x8000100080002200000000000000000, 0x202222a262220220000000000000000000) :=
  k 6 7 14 0x13963ce74f9ae59d2b1c8d63e93d70344f32715df7f9c59bb4f60f5bae9e3b70f7512d8763f1b29ea761574fe2ccb23daa992af828fe855aa647b02426ab5264d87aa65f6cc82cdeaf0266b36c113b3ff6d55535593d578b5e7a58eeed99cd63fcd0e7a4f7381dbba7861e062b87d2f091e745cb3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b417 : Impossible (0x200008000100080002000000000000000000, 0x202222a262220220200000000000000000) :=
  k 6 8 12 0xc358fc35ebb4d1f0c5276bdeae4b6fb7bd5322af704b6739d3efb82dbef87b05b8787761b6861b749c268fea85a87e9307a9be72cc9982dc0b40b46bad02dbe64ce5bba65b9d37db2272e72a7bc4bb66a5a2618b36d9ba79815d6ff1afb46f625f8da22df6ba874b54b7e930e61b45295d0d76e0b68b5ae59d8cd6e1ed3d57022e1e069647b0542eaeabd7d94e4776976cc5367d2a2dcfa596b5890730a6fb618b7bed0ee25f0da586697530f76cd4bd25260ec97672cf8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b418 : Impossible (0x20000008000100080002000000000000000000, 0x20202222a262220220200000000000000000) :=
  k 6 9 14 0x24da047d8abbeb9e8f12d4ba53523eab5294f1ea91696f0ceb1535a55a560354b91f87b8f4bb66ab4763a262936daf012e522361acdf0647b9a2970ce13a976fe555f4dd272d5e2b15a17839661368f2c4bed7802d13265316b09ab54c9180d1a41c2bd1c8faa58961cd1486a91b29504f876df4f752cfbad1627a2e962b3dc4fb67aaa9b6417eac6886cf209c3866a5da6282bf2c93c5a5069339e01625a9f19d5acd54c9dc30413c29d0c39f4d5e2d2a8f3629677cf32fb74986db2c15690b157db6de5895e12d6968aa9d292073b48d6c9619262a133952f4bd1b83e1bb3cca1e8a0bc10b625be59a2e975bc39f961b616dd62943d2be16eac74a07246d365b82877d260b4292dd4b5ae07996164152bd8b85b6952d0b86604ed274a1a499ba5a74b1252e5302534321b47955ac494b8663b4168accdc2d86f5f10aa9f6fd159e6c312ed992ff39bd1d56ab49a26460aa133f4f9bf1637d0a29f395a82910771b65d0c4b0e7a3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b419 : Impossible (0x8000100080002000000000000000000, 0x2020202222a262220220200000000000000000) :=
  k 6 8 16 0xb4a9ea9bbf8b2fbb26abb5ab5cb7266e9b1f82d5ae5ba9374aa99753d29c30e9e1f62a829eaac504ec53e199d7acc338b1daab526896a580d0a027811fdd4f3f64fe64de0aa98ed2cfd96ea5994b19b245e7a5db315b875e5e703168359bd569e3ce59de60693ae0c16a5eb4eb8352e97c4e7009ff1bbdf974aedf52a7a2f4b96e4cf1d5a107a552d8b3285a53861d345ba154a7593e46633cc16679be9724f46d2ff33c857c3d4b61db3026f5c2d7db85bed91a4d29ee9e89daec3b662582d0e716c95a12d229252a78ad83ef9414f13e199d3c5a53429a6556ff627a367ad7a40e7c5d138dafb54b3ae0b54fe2d1227a9e75e198ed022ada52ec15c4b52eefb6bb8877ffc153c9e6c78a5e9799a3f3385825f6a9625b0ed9bd7a3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b420 : Impossible (0x200008000100800002000000000000000000, 0x202222a2622a0220000000000000000000) :=
  k 6 9 15 0x59ea44b1253ac89e1c1e928b97c9d2925aff025f2a56158730da39d2749ea64d163ce14ef864e496c9f963b42bb4cd73efa580c55b6e1f496b1c9171661c12ef3cba781c4af7765dd21c0bc1d3c10ae8bda7f99da07a2c540e1cf07a976634d952f89ad7897c342b89e34e201b00da074a74a077671e6a76ced72ec356b58d6dcd26f805a3431f2f0dd681c8bad384ba80d29e2075a40d52ea32a2da8d85312f1038a606853eb12e0ba1bca14abdf538b3cead83c16b4d4f298e023018d30e7a953d5835e96894f85292501cd1132662ce2bd4de50f0dbc5e0dd217ea5d98285e1cd2b75fcaaf0e1e3966ec78aa5fe4f3c3c19ade398a2d6bacb8c2d9689f0eeae7f50d2d02bcc8adf3061ce3217f929e4a778b30644f7214a374bb2f011315da85f1475221d783a2c068304c92adb4df281d2982de50182e74a663052bd2d1f85d5ca59698e54ad96a900deb1a1a70f2401aeb70615e16e361db3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b421 : Impossible (0x8000100800002200000000000000000, 0x20202222a2622a0220000000000000000000) :=
  k 6 7 12 0x3594daef3767066d4619a35ed96bbfef8a3faaf78a8a1e17d2606a37e9e1a84b7af06a9e89616b266e374c57ce42dfee8ad13313c29c68a79f760518d8b2ce0d1fd57bacc50f7f3ad295eac3a4576b59333cc2d523a56899df3fe644f739c15a97d9e15bba5f45957cb7df3863bbe8d75a7ca57ca62909a2ec38d86c96243d299d3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b422 : Impossible (0x20000008000100800002000000000000000000, 0x20202222a2622a0220200000000000000000) :=
  k 6 8 13 0x306a2f96442c91775b6e94b5618feeaf6e922794a42f64ed29af0b616df30416895f3949f31fdddedc6ebe47c4a729b5f8235d46df30bd8730daa4bafda8365e177b73048511057cb1ad6b2670b49569c2d0beaf2a74a2b8601f96bb21914959560e17c55a70b4eb4a7a901be7c3007136eff0424956cd8674ff6ba779c32d3e7a163c0db158abb7bca295956f787168998aa57050e77b6f87cf3d2963f65bccd6b1a62a0714f012e36aaba42b51a53fcb0c555546b58d743 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b423 : Impossible (0x8000100800002000000000000000000, 0x2020202222a2622a0220200000000000000000) :=
  k 6 9 15 0x1a036bb7c39739a581f92ecbbfbae963cca6d169307489be0d0be860b40fa43a69368fce7e5d274e8296f4c698245d146680ce98279ce7f35552cebe0d1650c69e0d4528c74eb39cc0b4c93835c7a5e64af220af57ce70b728b019338ac66b9c66957c3729798ed9c2d1209ac4448affbb2c65b8030bc970557c52a28b818ff40ed425a8d0bf06bd78a12d8b444f74f81e63fd4479dd00c8983296e683cb2678bb5dd83de5329266dcd15dbc1125b925badde3c1a6e91ef51b8ad1652a7b0f944f0100c76cd5700ffc888be5b700e3c419d394c5f837f9694a29634e520890252fb0cd4e4dcb94e7326743be6e95275a2c9bba772e33a6eb15dd54607d21d7a525a2e6ba84f1ce9371b55f726053d647f113249d3019336e653dabccae729ef97a340113267b903a150c950f55b80cb62a22980ce9a0e52e7c524bb9c7fbfc31ba8255a9d55d70fc1aa42f018930d561807319d3b667cd26a4d1e6275fa9a0e954e5405aa5d6b25a3c7b8b349a334668b326715ba6f3742cff2b58d604dd2946ca9c39ba48bd7148b5823fffe3a95183a6ab4ebe92f285d46ff22dcd6ad64cd07ca2cebef2850129b281e696b448bb52d31acf9d13 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b424 : Impossible (0x200008000108000002000000000000000000, 0x202222a262aa0220000000000000000000) :=
  k 6 8 13 0x2d70ad68e95e65c94783c8ed708a6a1c692b15b4744a1707cc8f391ab359b43ef59a94b1caa93554a000c13554a76cd26c26d9ddee16d099b47b1a268b9f345ac91e3cc2c96c8d4b5677ce16e1f46f56ab6df4987d1bd5933fda7cd15a45f411274ed83794b7ad560ad7811f01abc4e1e887c5262a47a01e5a80f49ad759b666596a739e73344529169df0ff881c8b5944d29fe60e4970a7b56b5a33df5b90fe132472f835ba530e7c590d3af45c387dc95affa616cd66d648f1aa26b37eb61a4e66d11852439d0c36b506d28cd48ad78aeda6d9769ad5d46e2b157391126f0870bab2ac6687322c15ab80771ae66b8daa6861f59d1967bb2ad76391f0d63db352c4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b425 : Impossible (0x20000008000108000002000000000000000000, 0x20202222a262aa0220000000000000000000) :=
  k 6 8 14 0x4aca54fa25ae3af823e48985b87b04a97ab44e536cfadc729f121b245f970e79a4d93c2d2ae16b9caa5341ce7491c2de1a968b228f6ff44b893f056787bfccf116438a1fe7c8c957b3a7d6f582094acaf49b8701a64c78cb5e8072b75e65954fa21f3cc9f08b12dc6494746fd7446cb9ca94b22f8704ed70fa9cdd6574ea4f39a4a276bc18f35056bc8b71a96b5eaa23de3245caa244c57cb12d4b46d60b13ed52b151af123a1873d4ca54f94d0c88ca5474e47a35869d339b551452ce50d19ef05c28f7ce52a7ca749eaba89743d19162a4444a57518d78361204c94ebb0da1df3b1f92fd5be7af068f306deefa644824f3b66c3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b426 : Impossible (0x8000108000002000000000000000000, 0x2020202222a262aa0220000000000000000000) :=
  k 6 9 13 0x32dd1b55a4d01aa1850f496c12cb39cd564f15e8eb3569132749b2742e06891e6a59656fce64b609035cfce2d7a4f55c947ace932ce730da27c57a3da749e7099fedd58af47d5d2625ad68dce7fcc96ab2f987ad166869339fe6849f560f45bc322c4b52f460e2a56b35ce0b56cbd58704bc1b8344fa40a4ae020eb2941acd69d128d68cd5211319a633a40e47aa2ded28a2dd59e93ce5a529c5d6458b41ff526a913e0b9d322cf9d1395d275e75c547ba1e467359ba5fafce60dc3dc2d66d9d6739f53d1bd7e0472b39fd64ce53a941fe513a627c8c57178b8976ced380553b89645a96591ee3bfd275fabd5a485bd78f381b043a504ad4b8cd003a5e88263c4c5ee315a18f3ce604f573859b6675e842d95b6413d59ef534c99ced9439498f12794db33a6a5c2d3afc5df345ea05afea6e64dd1613afd5a241255a4d13fab52c8bc4e0da18a4e9c8f06d660ba52a31d323d127491d1394a500111418c4e7325c1b2591f59819d3ea67cdeb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b427 : Impossible (0x20000008000180000002000000000000000000, 0x202222a26aaa0220000000000000000000) :=
  k 6 8 14 0xccb03ae64b9020522db2552be3020aecb49a143e0268699255af040add44b52d668ee53d724782857430e70d9e99a07422d26857b5a1a2616813ba66c0ad26896c3c56ef0485aa354b35223e765b814db732f4b4add403b0491a8c891ae89dab0d72c7b8b2b6fa5cd799faf2705baa14ed9093e2901cb2459d311b2d01a44c73a6b342bb1ed980d9c85684934072719b6cd4b71dcd3bccf5c9f3b9ac0f874ed2a3962b29a83e5a034e99307be3491a9709e3b0b6765bab1d4838fb49568e16bde679877fa0122be61b436b8327a659b660990d608d37365fb865964e9c8c09ea91fed6451325138d70e715d0e060a0f0c3999e3a2439e678e890e6dcc69da7389919a1dc172b01d46c168a8731a68305bc006b0d722aeb6e803a187322c1e3bb719a77d1629b3d4fe380731afcb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b428 : Impossible (0x200008000180000002000000000000000000, 0x2000202222a26aaa0220000000000000000000) :=
  k 6 8 12 0xab9bf25b44d3297873acd65b9d648b410912c2709b5a2e25ad384f5e57bb0eb452f14c0e46eb8a95ccdca3812ffbaac825f3e000d1728aae312cf9b0ce99ab1f09b911400613445960e0f8b415558f555f2675321bfde948f807cd8653d5533933553e7a5a576ce73d5c7302e9337a8d78704b99bc367bdaee530c0c8f68aab45ab3d2cf982d4be69326781db34513e946bcf03bf96994293db016cf419e7560f02b2c876d3414382943e0a89d97158940c29a8d23d32158280886bcb23ed2d9e9cd333c0e773436d97159aad2cfd2e07acf8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b429 : Impossible (0x8000180000002000000000000000000, 0x2020202222a26aaa0220000000000000000000) :=
  k 6 9 18 0x60de20bc66917963373887cd78d1e817bda9579571e0dd64f14b8ae723e3e078344bd583ecf4cd0d1215cc8a5c24b365de4292f52f39de6ebaa56b983a7c5da73989373a78b67daf966a15e6b35a54045ace328241105381f17a31daab79ba75942b3c4b5606aa45e8eb379b28193355349de62cb9571c96aa6744abcb82d550fca35c248b51f164a37f55ab9f67caa8e99de496f235d96244ae08b61e73b5f3c881387da0972b220674cf9d13ccd6636967177cccd47f779b23e55ec1343d009ea0489fa32679cc73019600ced1507ca268983e0da003acb5597c37f9a250f20f981394912a9de4cff8a340ecb65ff009eaf12e68967cd39eaa55e406cbd565c66461e12f57cf94c26c9e0f4352c530755c2727224ce77fe2ad1d4b1cc03e683619d3559382d22d9679e70954f6bd148f7583c8e4b267ab84453bfab6a9592ce9f163b408ea634b49ac34bf142a5d185f35929d763a27320a9f2582c37198e076cdeb84e9ef467249652b7365869bd0881db32cb2dcbd0904d6eb426b0cb2f5d11f6e8d96c5711c0ce99b3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b430 : Impossible (0x8000100000002000000000000000000, 0x202222a2eaaa0220000000000000000000) :=
  k 6 8 13 0x5ed903404e94afcaf300cfc4aa8b341964ce87f983c9e8be9cd96aab816f26665e93b5e9b74cf911f15a395a5f2e0057b7efd693c48f1a02d4ac06e0f2d4b32f8b6da67cae8e12343e60a0a77f0b3d1e0659162be7990d7234982d9ee2d76bc8d5be63432e26f1daf5cc6609d960ad7b071a562a37baf022d73c71a7e5a965995b65fcb05d2e98ac69a289972381d0ec779b3de689de4a69179513bcd8d862b35d5e4f582de3c72337ab3676bfd5b55a7c289c27af908ad374eaf8dcf6be5f0ec6937ea48e79aca149873816662fc591f8fab85ba7b9a79f52a1c345e44ba7fd20bca49f8267c37ad12a489b1d65d7cb0f236c9ba5c5feff98e78e79f52a1b27af3a67cf1ebe4e035ce631b2609aed9e8d8625e73 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b431 : Impossible (0x208000100880000200000000000000000, 0x222a262220222000000000000000000) :=
  k 6 7 12 0x1c6a5f478aad30ec9e087a4c5199a0dbaf55e0767093a5a7c745e9364e1d8bb4d9735ab7d1eecd8a9344b78adccd8e8979c0f4b4566e812f350e71eeb45e2c55125f0e5b0db19560a95f4bc516b5ce6d2ccc55690684c2c8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b432 : Impossible (0x208800100080000200000000000000000, 0x222a262a20222000000000000000000) :=
  k 6 9 15 0x10696dcbd4b1523c065f7591f74aabcabae96bce06a17cbdc192978582dfeee36a97b6cbe9647b4af469ab254b01c27086b29d9e640f59919650be7ff0b2db75916d9eafaa53717f85b0f4baaf1ccb1f859258e95e3f5f0908a780cb6e5eecc572f4ee3b4cb6501d4b8480355e3b0d324f0b6180d7dd91649c24aca049bf9564c1b2f95b4eb95966e0e5724dd9a5ba99e489933c2c5332f53b5e8f957582754cbc2c47af4a3e929384eb3de2924dd6a1352c07037ac13e5f1365dbeaa7debef403d7215478ecbaecfe9a33f22d25e63bb1db7782717793755e6e347bd1eecc9a45a5647b551af94d2cd8274fe28b91ec1204d5587a4cc9c2bd4093a2fbf761564ae08f99b0331f174bc7fdba11788c3d62ac37dda2d5763cb28b54f07d5b4d28fd92a809a563b8ff9d2f1c86beee8679b41bb4a3e538e390d3231a12469e7f5235d528ec381a2f07513c969b57beab97b2e498ab87526d27baf05e65565b4c55c2f7ac95724c937235d48ff55d648fef4c5fa49a3e69a65c7fcec9825c71dd4c8c703d2c184cfc917dbcd545f69f64726e371a557dde837f0417278955531fdb3315f08f0fa6e72a597c782f35c9563cd1baa4c164dc17ac1cbe79a1352c4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b433 : Impossible (0x208000100080000200000000000000000, 0x2a2a262a20222000000000000000000) :=
  k 6 9 17 0xea47c9e54ab5563a2b977dda0d62f958fe4ce9f2d94dfec868d3940ec4b5ba90d6145897ccd55efe4acd2ac4b7ddbad83f2a2b377a4500db0c13989609bbfb262b020240939e51f7b9534debb5a3c69ce486a739a55603f202d1ec59d352d92e453629da68bd3f54cb296bb7355bd27309b6b4404a135ac172f7ad4bb5e3d1f99b9b031ae561ad65993c1debb1829511f97e640e8af7b249deb819d3957ddd0c5359916ef24da7056bf5cca798d373b5dc44d823bf9989e0ae27b8d3bfd80dacdb9b5d25f69c13d413557abfdeb5696bb7482d13827ca4990dcf96011793e66b584df1a07a670415068b41a45f375afd68ad71140b04717ff23dcf354d9e77c4de1bd006c9d8f7fbe56165c05516be6625a960bb1123c8f2d6b9044ffa5cdccfca637debdc9d6ef3e1a47b7ac4be2d6681e27a3ab54f89a4ab55fc934e9205d240f13e2be67fb44f5c837dc6ff14435827332d9504fe66a5b4d82f497af182b67c70554f937ff6189e47bcc98cae64d901d242ca93738268fd78af3cb7fbd6d963b779eeabf5edff7fb198d3a1beed72c2b84af5d2c1e8ab3e8348b5bec72b67e2f49873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b434 : Impossible (0x208000100800000200000000000000000, 0x222a2622a0222000000000000000000) :=
  k 6 9 15 0xeb77bae16495cc71c6258ed1ee17ea48b6c8f19285e0dc2ba0adc788f34f9c8f70af06a1709ba22c462b7170b472e15a11132479d0d17a915858c2fce62e16e922c1b1694f06e105f834cf11ba97660602f72e54a1e0dc2c0c592492979a7ab0b34d8eaf389649ce64cdd5892f34f56172b9cff9b273974c8faca34ce253a1bd35522cef5943c8b06492bdc137c1ac7f91c6e0dce658969cd09cacd0f395182ec25361bc3534598f469aa710b7485e6ba5cd72bca14449cc79913c60153068deccc542735a2e2a9dab45b184d4da45d163ce87291e29ec2aa534f1ca7742e76d9c2bd485373550ac5b35d485bd31a74961e04fd4af7450b0615a133ca0dc68aa71e05eea8a17ead96c7804bc1accc045b16b5e2b9ed42f22acaf3bad96ce3785ff91eff941917cb0054cf22d99a2e5c7b85f8b5eba166a45af35acd50f1c95286ab043ffb22d10e44d133d8bc1965d5f70d363f92c7ff2d778f97beee96a7a63dd14db7dd47879ad95cbdedb1e314d8ba1fedb38f719ed1f0f35a20484e7ead97afb0c599625873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b435 : Impossible (0x208000180000000200000000000000000, 0x222a262aa0222000000000000000000) :=
  k 6 9 15 0xbdaf553509937a9a1482773742e68bb16ea5df9a3cb9c47e17b24e8da6c1f28cb4e6eb42fee7fe2979cf720793ecd2a052ae049b22fd3279549f418cb28a6345826c5beee339c59a2188f9b2a1625b9034e749ca62f5c11f76ab1c2265226e72ae3a565ad5a13d3dcd139ff87c1a6c301ad780dcaf15832711b714b3a7837068570b73924f55f7fb993e73b640ed31c15229a4a355bca9fdf5746136419703ce72bab037ddc251dcc1732e076cdc70ca755ef3281e8fa6c9e0e44aaec26e2355cefa37ddea426c10c9bb9cdfe703ac99f0711e8b6663849f7dcc7359befca7a3dd2ad98e7152bce6b36bbc902f85a3cd4b62dc699e629221a09b89cd9269c2d4ccca9836cbb702f62d2f5cb5e081653732fbbb614d7dd3cc5681ec744158f3c553987ae37c726bccd89c91f1cc4ca477cd924df15ef6ce2bd87af720d17b9b676069bacf268a7d1585ad46b97502b4c77b453674e6e351be4d1e7381d0f4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b436 : Impossible (0x208000100000000200000000000000000, 0x222a2e2aa0222000000000000000000) :=
  k 6 9 16 0x18f5e020eb7e9ee6937d1f9ebdeb1ca133268b548cfa159fbc922b91699647b9a6abd5feb460b65a706970f92c0ac8cbebeb20b8e069ce320c7324dffff9d2e949724b73c5ea192601afab32f93fc24d5f947af4bd3ebccb955cdcd7af7fb8e7a30a60c06e66ec045f928b5cb9506774982e64ecb29ee30b24445a63c6f9bb2cec64bb196ff967d8f47a4c06fdf535cf6382e336782b0bd3b18f732e936b1ccaef434e3dd469e36f9d8c110435c6eb6cbfaccb01a65f7d4db1c13ead4bc429a72ce275e254c26d9ec405c134c8f15325da89205c4df1f5603704d62b271a40ccb7ddee5eff3b8db1e821bf7ba54e44b1d274f7ca2603e59242ed37324c937b9a2fbe7205638ac79b66bbb2d19da2c9cad8ae336519be714f72bcdcc9712dcad8aed6ef41b24d0964dc9ccd11fff2c3eea4896cf3f839af52f5df76a5ebd8c06befd16efa992763918ad8e62b487ef4c6ff78a5ce08f089d8d09c0e861cc4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b437 : Impossible (0x20008000100080000200000000000000000, 0x20222a262220222000000000000000000) :=
  k 6 8 14 0x6a5c86b72b991f323b2d524571973bad8a02d12391e32c8b24f9d1697ab8a7d35531b954dbffcd309aa9b2ee3452155b98fc68d07fa3bf01b8329ab372c0b0c83808f60e052ca991f4cb12d1ccb8d9bfab9f2911262ecc84647826773e542b9ccf8bb32819a4cef7fa9861a104bb67aba72382b045f1fa9555322d730793956972ce530b2679866d8f5b07190d61cdf26d579ca97937c1f3e6e43a5002973f2bbd096ace9404522bdf010d5ee00f990d49873d5a27a54155735ac3006329e91d97c55ff19e76cd09c33 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b438 : Impossible (0x8000100080000220000000000000000, 0x2020222a262220222000000000000000000) :=
  k 6 8 15 0x1b626a56c3780a88ee7f931872eb0da4cc2c133d72dbd2a770e6d91559a9491c970b4c784b36b81cef9e36dc398d71281c91ea8a81310603975b0d2661623b5668acd22fb26219c6dd3d298a40f7de0f882dbacb68264bed08cc00ed9e30cc99cab0d6ca13023ae12004f2b4514666ab439c93315cc32eb529db2168ded86f5a26b834d86c129277b3782257be70b597b255b37651e694deb46efea9e4ab33ad0680caedba1321bb79474cb308945cf5660368f83eeb92639572e05c13e4b9eadfceb340bb1f8d65ae7df2dff57a86658734545c9e9959479d8f68eb8cc1342253ca6434afe0436d9ea4a7af57c667a7a5355a54c4576865f3355aacd9796f0e861cd136c4a213ae6eb5a855af8678c132b95723dc97abae67b9f007720ffc8f50c398ac1e19da6f5cc5c91c79d4ed9b0c4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b439 : Impossible (0x8000100080000200000000000000000, 0x2020222a262220222020000000000000000) :=
  k 6 9 17 0xd6dd077d5dcc30067dfb3852cec691e37ba4d27b9877a3c254bd89677cd59f640e579859b77873dc9849a47e172a95cb37af544e47ff21864c8fa936094384fb81c8b5619881ed99f79608eec6a4db9c95e877cd5980d93a5764c5b3863d70923ed90c23c64d15b323952b7ac69b265749bbf2f93ba91ca95c27123e4694c16f66e999c248f31db37ad26a2ede0b47776ce16c33326a97ab6fabb7d824d817df33b274d298968e1e0b5eb1a7fcc99ca5736cc1207866088fe1b6ef59ad3265b4f8ca7cde70dc382591ef95aa869856f57a298770db2b758d307d97bdb234fc8434681de29db0078bde95d2ba1cb036e04ae4e27582d4db4722eeb456a70cdc8fa24adeb249d2d895e1864cd6a24398d391a297ad9629470e72b3402952bda92b4a78f570e396375b29de6386f386625ff365a3dde952b2755b6c01cadf12b56789df2abdf05d7cb256c865f12b156bf73f5e496cc06f5aad3274a1dc69bd3ae7b9f1a1cf57696cc36db08f7b9e566e3ccf94389b8c525b7dcd5fdb3148261ce26cd726f6dd139340bdfec3991ee26937b7fb37b6fb9a38733e643b6547afe0d7c330cf1cc40de39882d1323b676bcc8663e5e29430e7fcc3689e8944873527237cbca83ee8e94e86cf3cbccdda7c706545f09663b67cba791066888979e1e0b68f7522e460972f5423f07634826d23c1f6959a4e860d325e698adbfedbd0c3262dba579425ff3b1b0996f8db3b7dc325400dede9bd74368f7ac65bfd183fd7b5c677fb6cc13a3c27d52f1e6d374a06ab39d532d9d6c932d288b96634d26c4d2af946bfcc5dea478eed2bb666b7fbc33326c3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b440 : Impossible (0x2000008000100800000200000000000000000, 0x20222a2622a0222000000000000000000) :=
  k 6 9 16 0x3691fa836e0e574f2329aa348695c26f89353990ed26a7795c3e9c368e707849352b21ff3e5b2b27c2d1864e9bd30db2b83accd311d1148fd4637095e2bad77c2fde7ebe3d2f5acb1645e177ceef61b749087b8afaf564586d0bff245d2f53a87721ddeeeb75b8df17c9a1fea47f523bb3a21e7a94521ae7ab22e575245dcca6a371211c7b9137375b591e62b74e45f93c5de166a17c217a73459a5cd77c5c22bce9b73a0e08695d5619baf01934b9f077395baf191395c3e4126af504acc78b6df8ee8c2275bad56472a9dc7344434ace9bd7098014c964a17a922dd42b4e759b62e7af7145faa5e5590e968e17d0d81a242f2276b3c32c398d30ca5e57c889ba972e298bd5c2d2a2198cf3478ad23c0f16856e3e2f86a24c19756c54b20aa6b51be5e6916c4518b4e759ac9961cc4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b441 : Impossible (0x8000100800000200000000000000000, 0x200020222a2622a0222000000000000000000) :=
  k 6 9 15 0xf57189cbd85e71736b24cbc74d269172394873d595dace894cd6e24e8f5a4d23bed13e940fd6294722e46fb44e87a248b42e936ce43ce6434eb91c869d795cef4342695bd344ccd3a6fb6efa25e8fb2f79e7d5bb91ec5eadbff9d0c84f79ce946f0509233fce643ba9b9c95a1bd3874331cb82991d0888323f176fea1e755a536cb834c8badc896631da2465873d5a93745ded12290ae74debc5efd52a3ae84f3996d3ae34f0690d86675d26a533bd0de9828a893e1ba7bdb75f57477fb84a57a198f1265a8dc52b7af3dc52e2465ff29bac87ace9d5643ae75371287e2a572adcffb9a91ef4f399aa500d2bd73c39191f55c24cf6ffdbe13b7d56f5cabdf9ceca5ef7e2b712b39a53fef59bac2acbaf976661721d4e895bd7ab2a95ab375c67910f849179cde9a1349b0b49bacdf0b44c8dd52b7ac68835294770ddc16bd3779cb9286c495e73e4af1133b974ae57c1de51b4808dcf3b8d193a3c4276b33a4d919c6ee9594e83d7fcf573909339d2ef60b4c28d4a3a6f5d86b7709b73bbe6391ffb77c3f473cf5755b982deee744af29f6489aa74ca6c270ff6fb6b31bd75590c999e42b16b33ccafaa879168c460a74c59974374e4924e8ea998d06ca81fa3450f810342b71e2dd72643206a73d024d09e2cf72bd150986dba6adba057f1e2daa7a1c78b74aa6add2c56c1f4663e1a8de4eaa47c9cc7aa6279924a379ea8aba30e66590f8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b442 : Impossible (0x2000008000108000000200000000000000000, 0x20222a262aa0222000000000000000000) :=
  k 6 8 13 0x2245446e201ad5f658a9d729ba7b3edb98debaaed1700da47b249d72bf82133499ed9f289dc87ba5049e224248972ac92dc4a6b9301cf69924af12e5347bf570d869d3ccbb7ace9ed998deb12f10c8934af8a1c32e78932acb6f28de57f03a6642a6341ac4737cba121e18f334a53127058aa64af26fa94a15f4331faa573a6f5a566b44acfebda68974cd563ddd9a244ed7cf6787307ce3cc5eaaacb71dd6eb4df9433d5e335d3841c64cce6f5e27d5ef8b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b443 : Impossible (0x8000108000000200000000000000000, 0x200020222a262aa0222000000000000000000) :=
  k 6 9 16 0x668cd1fde3adc295df47f945c667adbb7bd0ab266336ea4fc2949244f4678354967e662f12ceb2ad132e45dcf2985f095956634ce9e1225e87eb64243c7074f06997c364ae5dba5f8455fa9970c76f84bcaf31cf386c8787348bb9cc6893a70deb21ae516a9096934cb86d9dbcc9562aa3729467f91acebcae4349395f4237ccbd625c26d4eb9965712d1027aceb0cbd74bf1225a252f0c89e8a95a96f598c9980d8a1a13d93008699257f98bd95b989675d2728e0cb870a51121237bb331d734a6889730897bcc83cd2690da1a568901d9fa2094eaac98ce825ca4800c7ab75ae3b2e520bd7840d1f1124177584ecd26e15163ceab24d9e499a6415529b23ccc9a260e959c849937a68904f564992e55b4d6a82f173f5673c5c5d6c348e494dbe44ef4301a56eb4860df2f07b16898127569412c194c178499050b40eceb6e15163ceab2668b07b92a46f0c8f305a9299d36c8159cf23cb23adc619abc4f4ad4d9251e6e12832bcc75cd96cf85b678f3e5a09339e79cc5b734c9f67d3371f1684d73411375e3f9bae06d90af57f9cddf43f499c4baad7375658fe6c6a932c4b52f1a3990f71da0334dd789a067f489d48cb12eb9bab291d962bb2f18c96dc9dd9774cb699c4fabd823dec91aa002189197c5873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b444 : Impossible (0x8000100008000200000000000000000, 0x20222a26aaa0222000000000000000000) :=
  k 6 9 16 0x11337f50e4eadf19e7405a2464e3e3a68dce8cf91e66dfe679d38799ccdbeccf49b5cf13f58e78b31a4d33bd78954d0efc5bba568a75eb9d644ea5c13218e68f04520ca5f2747ab44e534f35d560a73d5882f64dfd66fd1f1684c14ef8786ca77caf0ef9fe4efeada6897acc9f3867f0f069d7323ad199e7c845da688d14bd8b2ae12c79275beac2c5912a9cab1373dcf93be68bf7c53540893e659b9e8ca68e4cbe75814295bd66351a49d1899a677b2817ace19ae3f829e30914d0eb4551b9dcc605f655487d40b456f508f69aa99cea0b51b95f399978e223858b4aff9d7345b5b6fbe832d46f91199dce977b45d619f575bed6293a6f5d6dc4890e99cd0996d3adbc06a17ecbd6037eb126f9fa92f0a5e759d365f209d53b4f591a33c1a8f5675b4dcee2913f57c332f29f4d5ca102991d1695e74434c6145ceb3dae5759d596dce75ceabc57bc1f05af8d2c024e164e550993b70e98291c4988da680abeb395a8d2a644d4b89bd457c24c726ce74f7265c8da68971dba94ac732accc7874cc9ab05b236e75912e4457caae5b9b56b91e5670f13a572362d8694c14a889de29e3c0b05f143eadb2c7628268fde29ba148d75ced79357fa1e3b5ae6a5aa7f959aad53e0a9d5fe57ef9cf5e14f47c5913acd57deb35f6e8e8573e5b57ed73af4fd72be2050d87e96382f5f57b8c82f5e14f47c598c3364a91afd2e798c9247fa18920137cf34c5864ce49b4cb14d365813543fe6c37da4751bd5867aab9a2d23a3d5b0eab15a2b48627b2a515b07917137c75c851b2d87d5a970d922442762ebe56396f9cb148a799d9794c9334f903f2f75614d1f1665873 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b445 : Impossible (0x8000180000000200000000000000000, 0x20222a26aaa8222000000000000000000) :=
  k 6 9 16 0x1834d6a942eb1543e65cb9475c9c179a035126dce56fa985eea5d0d2b07d44777faa9f57a8d1208f0b1e6a36abdede9b55d0f56b355d65798ed8cbd6fb57bfad5775fac8df6a8d9024aaf0b52c79e3d35cbc30d92579864b0c86b1cc0936e62b486f8fa6d50514b0b62f3204a1a56159e5eb132fa15d72b6ef1e7d344bb3795a634ac8b65a897ae1225e12e37512624c645bae570b5ef0db6c3278e16b95ef235c8e4c79cc46c9d53af73b32f8e12244f237af151a45a8dc3fc62b598dc11e732661b5ebd4c9babde95fae16c3fe70933f5528c61b4cfca78c128e4cbe70ea89304c38cc9cae385e34499cc84629c7f99f94f173d05c8e4c623ae79cde990dc1b7372bc3de8e735e674f1f3d0d133b8d93236fbbd7e9018520298a9d0c78ce62352e06436bb99f3bba98bad96ddf9c4244bd701cd799aa7021ebd7d5d9e1683629fdf58a599038adaae8775fac97b5da0ae463cfb2a3598896e38f39c2d32e0ae7319cce6c9f1389665f35c9530cb3032cc7af418f39933fe67350689cce2470837f9d07533ff942b9fae53ce6f4f1a3fa99361b6642cda0f7a6d7a1075ae79ccc7abaaf5a6d2af9cc49a970339b55ea65c78260d82e637a7c9ecb8dce663aa7af923933f3bbd35cd5794c76c2f4f3ba2b8b562c7265ea91439dde9bd18ff9e2dfef557df06bd3a1d73b5716a63c5e9142f82624d4b1cb832d499f3f68b7c63437af1689762326c34af4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b446 : Impossible (0x8000100000000200000000000000000, 0x20222a2eaaa8222000000000000000000) :=
  k 6 7 12 0x21622bc157304c5698dc7ab74f57c298d3f17d565c0d7a3d2109321e999ce50390eb82e4a1d93b36cc5e2473b3056d1ec9d998d2bc53212f993a6ddf334344b97118ad7a2e63bf17a364e27c18fab46088a162166d77e28532de8b618dc70305a8a81bb933d5a84aad73c5dede2c28182d05a4cd1227d27a754ece6b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b447 : Impossible (0x8080100080000000000000000000000, 0x222a262220222200000000000000000) :=
  k 6 9 15 0x166acdda62b68e6360b9560a764e9235e8f0409a43927035eb901ae43609c560acdd2dd6c73de020b7b6b3705f4b8af06b35380b5cbd0e93158cda53ad92f5e0917996c98c8d3a1a17c973f2bd9d952fc2cae034b9c134e18d65a43869d0c26a5ef5e09422b62c068204f26ae407cde2b21f96fb609abbdcbbd0e72024b91ff6ef7a180d82e14f4ba9b4aadd39e26a9dd37532e3fabc121235f5690e2eff6b946ef5d5f99a0d33debae4b9b252f84d5382614c525dc6b98d0af04e871591659bfec52287b127159f16fb7aba2adec67914916891e9cc871785926bb82d9d3990d8aea6857a18ab908f21a56494e50bcdf3abc5783866b98da65e5ccb7cba495f2d67f4f02e54ec7af7f10282d02704c8fbfb60957a86658eeda6e50ef56ef4a9267577cb97e157b32d96288f7372eea1600a7d5ed4c63c35675cdf2f557ff1a2b6876fb61c33c4e394ebbdbe81a35c06b28d009b0eff76ae798aee89de0469f19fb69c832c86b0f998cdcae442c9977fa7267e32a57f032eb9f535cdfe1a614c862a944c05f1b5f9982967e9c8e157b154a3a1532d735cf298fb4618045b49bd46c149b82f872ca9ab315a5403e369336104ec60b1955a544e68bc0cf8615029a17ab60bdffd737df99837dc29e96034af849507f6f7f29d72166bd2772ecab74654e1e0d1e0ab7e9a0de3ae7e9e322d8a95493f27b97bf1fb7dc698ad23d7df413705ca704e865cc4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b448 : Impossible (0x8800100080000000000000000000000, 0x22aa262220222200000000000000000) :=
  k 6 9 15 0x10d13ae46f42cb9a7c204a3f9084299e146b42ce6d0921175c8d7a5c0ce6f1dce2b65dab1e0c321dae4e6d51c885bab2d2adb33d2c8b31a77bde89e46b6640d36ccd26cccb2645a32af7b3301a342b05bd173c1f2c81bf116e75c012f5c2c92464588ce6d5723ef3f9aa40e172b22249108fd5bcaa0dcac2988ce697382ee99e4440d5cfd0998fa4bec98c54b9c170a2dc524cdac127524c06c07522cc6f5e960305133a267da78f9654d11fc5dd142e9447e409f71e1174a272e78f20278bde14d2e870b74039d6576b78e6219dd74a8cf7da01ba98dc3a288c07e5c2893c5295fe0cb1d60d2b8fab2b1499645ce58b101e20744ab9cd71a170339ae77543c41f3d5abfa2973aa645dd3a5f0e7d5ea1ef53dd865912eac31c336522459a78970cb2a65697c5e255ed69d6a946170afc2e95f07a30c6658cd85f18d6ac919e8ceb25dccfdae23acaff52afc7c2d57dcb88d3f5f69aa449aac9f2332cc794f7255a986e692ee5598d3a91c93e201a634abc324bd5ba72bceb31bd749befb5e9305a289309b4ca7af564fc5a6ab7b1f4f6b9d68a096af098fd00705e53b2ea2a25465b32c57c153472b8f057c55ee87944cc13c58b3b5a3da886e17126298281af92ae43da7c38582da71c868f7f9384c4998d9686b54299665b4dbbc657263c21b6ff167432aed1f834e54e46c3156cb67c74be73aca9dbf4af4582e06f1e86d5e26fe3bae86d349b4f7cb365c965684c4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b449 : Impossible (0x8000108080000000000000000000000, 0x2aaa262220222200000000000000000) :=
  k 6 9 16 0x2564f3a3ce0cf277993459274dc90fa1bc7f936219ab9c2dc70b079d75526c7e15cc88590870bd021d789619ebd2b84f214e28f294c4887162ccf264e24a3c90ebc4b61926e97247e165923897c36ac66e1e95fb2438f719de4367be8d8d0f2099ebc4b94f162ccd5f6d0326d36cbc0d7af3d962598c89a28790d21e1e8e021a15c8625c287e013d86e3522725b5cd4b0c4be1d16a90c914964922a8fbd62944c619caf258138cb4df004a197385a5ae76b7282c23ae6b89b4efae17392c1ed3d4b4dc6653a9a4cc5bb4d56e2df1ea665d289fabd7382e195ba7b2e14ee5dbb384c9692daad8a64a06c93dad26936a2d9992d9241e3cfc99cdc2ffb599a4db246db417c347837ac4b9da4b7470e110689c79f93c4b30cf6be32bc851e7e314e57857ace9b8d66e228683706696be142874d06459aa0d0a156e288f948504643c2cab (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b450 : Impossible (0x8000100080000000000000000000000, 0x2aaa26a220222200000000000000000) :=
  k 6 8 14 0x10345bdd25737b1e8b703e0566c9b2f8781a2dd99c25797362be6791dcf42e1933c966efd2cc6e1c0211cdd2ca992d26365ef2e663429c2a117702193a19e74e6701b3dfc2ce6e9e0108c6a6409145dcbb664c1c9675ce44ed9f1a1ec93bfc9b25b3857cd36fd0efe2d6689fde960ef327a5b259877e9e29b388c06d58a506f4d3ac06890d3ac0ee3cae06890d3ac0e33406b961ec5d270f54973bee634b3f07d270b0a60b242cfaa483763db39f37ad5389d7c580cab45139585a2a1644fcb4ce9d9479b334f4da57e0ff23de9599a13c9faa255a292d2bd99e96634c905f06958a7869fab5cf95ba325accf4f2ac0b41a95eb7594fd59982dd1c2e1e247c8b3c78ed3852db87f19d644ca9822966e2dc0ed5d2ed00d2eef59a60f92a5faecce97462cfb2354a15c5980d2e704cabcac4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b451 : Impossible (0x8080100008000000000000000000000, 0x222a2622a0222200000000000000000) :=
  k 6 9 18 0x9503ca8699394dda64df082b05442beafd3758417c330cb03ce90f7ea89a49fbee95ea9a443004ceb38a3ceb203abda2b9f141efd4020982d24f85f1df1619e8c47099c8205e2f8faba1be5cf45a8dca6966c878b0cc10aeaf574e8a77d085e046abbe4d10af4879a0d722263c3e55c8abe0692be447341ba0afc2f1d590d10188c16c30072401647f6ca4b4077cf47574332da6950b6e2c8cc9b2b0fa26e64433ca31c91499b2b2b0fe64df16ee2b48bd19910e19d285390d3872a68b9483262b15c16b0e6e35a2b969b76b98f55128ddae966590ca680e39a28299c146bc5d6a312b816e5856ca45cab1c68f90005dd7c9a12ba7a0759825a7465f8fabb2e192f08d7d7d2f5e8b5ef01c2ead46fc58d015eee7a37da635be64a16470856d331c73a5c5c00046450b7549eabed926c338b828153c51140064b63b9168c298647827f2546eb285e174bd78f3d2bdc8bef1a0cee322dce8cf14ea4055ec47fc2da4563474029e2957d369722bebf14643342d56e28f74c8575757bacd0debf1913471e1f9772e8b8715f2654d958e548532cce124dcc8bb6b94e654e1fa7d33db46cb3184d45ba325bc249146972fc4458d0cbaeed71cb68e5ccf0913979270c5e447580dda410d3864ccab21865149bbad26ff5d566926f6b04ed468dcda6d37eb2a64b4abadc3e76a847264b62ba180d2bf1c2e95129c8afc76a35f866580fcb (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b452 : Impossible (0x8000180008000002000000000000000, 0x22aa2622a0222200000000000000000) :=
  k 6 8 14 0x1a57910c0923bb28f3d5ead52a675f93e04994d31c0e728ae4f8bc3795b1b7c7bc32dfaed482a2a765eaaadca8e62355d9a67b283c8c131cd0bfc99ca9469d789501794534ce2483953d2ed63b95f95eb07b2f5b5f044e39953c1f26049e37c9caad64faa84ce9fa4abf51511329a2c25b238768ab12649d89bbdc930d774a93cdc9f078501a699ed9a64b267851cc169523b9132af52acf97be72e4c48dcdd998c2b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b453 : Impossible (0x8000180008000000000000000000000, 0x22aa2622a0222202000000000000000) :=
  k 6 9 19 0x3543349604772ecb4523f96891cafcae8b95eb9e2f10a690d8624c33272ad57cb06acb3a5e0d5426a8f30ac568f146f171daa9c2edc0ac0af990c4624c564fd3701560bb30406f88bcb224fd60be22afc6b560379beb05bed0d48c862a75ebe72ac16881248d1403b314b5e8e02ae9382463fb05a84ca2087fcd99c2e289369b807f6ec42765f2729a68ae2ae01d9d2b3734c971dbe049fed8ac8655f962bdbbc29238f059e22cc4582bbc1df66d6ed18c597ced51889d79b457fadf982cf29c299f1c2e3b443332ac968934506ab3ce2740366640969d0f3f1bd629c3c134a54c2bc7590bc49a132264ce944e25c55d82b7523a593b33f5c592c2f0fe76213b2f9203cb041c260b33442f1e62df07b0ba9f1bd663b5f00e57f4c9b38afc2b42644eaf7037f247faee1923c4cdf3db4a698ca691f864cdb9df3864bf8e3b4d31e3518335c466249033bc1d80d1a2a46e5340f57ea88e4ba2d771afc70fb6e0d4671379bd66a3699238f119c5723b6d706b3af29a2046216a3230ab05af26fa96bd199dedcc4921ebd4946b21a29a470c95fe5ea42f20231278beaedda886dcd860a24f5b2e9429b982b70535cd5b5798785e73c513f01248f16cf8b05d2bd7e71211342674f17849728d274242c9ca8c6191274a430fc5e1232c8270b7ac01429b2c5c7a01b5675f93a788e485727a54bc29ab126dcf933db92f9239520725c27870893c5154adab850bd4682be4c73f54acabb2cb255f281649091e2b12157e580d3a14f9f24242a77342bca14a281e49fafa449acc59aa46bca70bb43ad6fc93aca75cc89c13 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b454 : Impossible (0x8000100008000000000000000000000, 0x22aa2e22a0222200000000000000000) :=
  k 6 8 12 0x49bd78005b9f930c4b235c70ab55080b4cf1cc79e22449ac35ce1fd539d01dfd285090c6b3827d5e8e73d7890a6c772db87c881f2509d5220e74d1ebc49e8f57560659e398c53a6937c093eac47e4436566f47c7478912e60cbb0dc6d1d9bfab5e67fe429a7316789454ee8a8a63326c35c85744993d02cc79e224d3b2bd71c588344bd1ed4c3ead154c93c18e54eb49b89faef265f0d7215c598a89783d26c7369b0cab21c33 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b455 : Impossible (0x8000108000000000000000000000000, 0x222a2622a8222200000000000000000) :=
  k 6 9 17 0x85a241efc74783664a99e0c6e34ce387e9fc0f32ae14aba1ee9dcf254d9b60f3326c3657a68321cdeac8f952bfce8a47e8c79a6debd3685087da64de83cd2b16789171ee5902e3dce6bde05f185af5b3376597899742eebf5c42b35125966b67b13571b633e766f6595695a53c582f1191e41fe5e08b39a436d6b9c130f03cc53c10e640a8a1e11775a66a3fca17b0d3259635c648b4ac39baba9d7c232442215a47e9ecb0e7ea7987bc0c5d4c07322cc98ad76e95ca68f375750e645d56834cfaef9cdaa41a27466dcd15cd53c59989e39d644fe0c09349b57c562903fc15e292bcc7c31e093447794d1389d68ce6933c6b9a363e1afb6f99961cd734b6c767349988e1668b6d6fd68d36f950f1e074deb22c560785baa0d2ac8f2cdabd4aa2f53619d354b1f1fe65fa5148b87472a57d53318f3ce65964f5250476f41c2cf54e6dfe1cf1cae05e3262c9951bd51161ceff7fce55781dccbe2cb257ca8972bfd52ba4deadeb666295c816d749ad42b4294315be5c1655da911d732e1bb31547cf2af0b69a95ddb8ad0241f857b78b9e6e2bd4286be5d57e11c3c8b2acc72ac92af3ec899ca8b71af3e54c74364f139e3348b32c39a5643 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b456 : Impossible (0x8000900000000000000000000000000, 0x222a26a2a8222200000000000000000) :=
  k 6 8 13 0x16a2971b301d0296668982e0b4273e42a7a33180de1893189345b2c37cce4cf233adc703f5761570ab501a56885ec40aedcc63cc92492ac14c2224e29c78c539d17ab23e36c561fd41582c5e61d98f3f50bd988a6315b45c0485b48a86ecd2b59bc993e96c98ac45315af321a0401e91d3d57bf132ff8e9a0321b8b0c29813a1829d7e2e2a63c6c34cf0a9b449c8ccb623c1e8e7e14cb7e21733fc594791014f898a4c62038ad13cc930cc696e315c5f324620865c8dc16d7561a4d12726418debb1ff13c559bd424f18a78c9f1e2d8496335ef60e3027a381f24e8144e6335e3bb74ac160bacd02617d84e9c5603556389deff542f0972048ca013fd7ea47e166371f9643 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem b457 : Impossible (0x8000100000000000000000000000000, 0x222aa6a2a8222200000000000000000) :=
  k 6 9 16 0x7ae1f23b2c922f2049d56eb557780c50b8930bf501230272357893755ebbe7c453d3a55715e2f7df7327a9892aae722b7c06de2664d126792aaeebc4f1765c64abac788ec38fb68f6ff54d0b292c09a570897bbd46d5fea2349b57c5785b26828db2c768931da434ebb738ad2b767886d29a79bc53279b0278a4dbe7c515fa99c2f2cfbadd755a568949b410b88e182e7449af7df3e28acb3af7da877a196d1a3a75580fcb85af21a4dd2f87cb0b7663fdc2427511c8f55cf2475dd496927ec77ab2475debbe66a97e1435c91853d5caf147d10b7cee33278b370a193471604dd4ebc0d864e74ec7a4def9bd70378b8ae067364e3b476e17c41b6c3087ac66bd373fc8cdba6cb5ef65bac7bef9c138e62b50aeb8966bd76cc14b27deebe21ac0fe58a45bc9c9be254757ae038262993e20326eeb59d9398f540704debe4b2d667830af2e216b9e09bad0c069b5ce2b687ea9b4c7a391df3c49502a4e25c33b97668cc7c598d9398d93c134db8b27d198f5449eaeadd6e332703f5b559bb78d233f5c261856cc29ed00beab4daf4c29099628104da6c0fce15d480aff994dbef0b5d6ebc231e8cc9fe53691046d973c215c1321b8a04e4eaa86031e68f0552a61b4068f06198757bf689249be73cc3682e10b7e049bda0daf580c55db98f52499e65551b8ac3327c5733924861e670ae461b515cbf28202956d18c6b852ae64842be4b57a933f07678a558934af4b (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 89 (s 107 (s 133 (s 135 b1 (s 95 b2 (s 65 b3 (s 145 b4 (s 155 (s 90 b5 b6) (s 165 b7 b8)))))) (s 141 (s 79 (s 145 b9 (s 121 b10 b11)) (s 103 b12 (s 121 b13 b14))) (s 149 (s 151 b15 (s 145 (s 77 b16 b17) (s 127 b18 (s 121 b19 b20)))) (s 77 (s 145 b21 b22) (s 69 b23 (s 61 (s 165 b24 b25) (s 165 b26 b27))))))) (s 95 (s 112 (s 84 b28 (s 90 b29 (s 87 b30 b31))) (s 127 (s 141 b32 (s 133 b33 (s 149 b34 (s 69 b35 b36)))) (s 132 b37 (s 147 (s 115 b38 b39) (s 137 (s 115 b40 (s 118 b41 b42)) (s 152 (s 87 b43 (s 77 (s 110 b44 b45) b46)) (s 122 (s 133 b47 b48) b49))))))) (s 115 (s 125 (s 151 (s 147 b50 b51) (s 136 (s 79 b52 b53) (s 116 b54 b55))) (s 149 (s 96 (s 122 b56 b57) (s 91 (s 84 b58 b59) (s 121 b60 (s 116 (s 137 b61 b62) (s 86 (s 151 b63 (s 146 b64 b65)) (s 146 (s 71 b66 b67) b68)))))) (s 133 (s 137 (s 79 b69 (s 87 b70 b71)) (s 155 (s 147 b72 (s 127 b73 b74)) (s 167 b75 (s 161 b76 b77)))) (s 165 (s 121 b78 (s 145 (s 143 b79 b80) (s 129 b81 (s 91 b82 b83)))) (s 77 (s 137 (s 173 b84 b85) (s 145 (s 173 b86 b87) b88)) (s 69 (s 173 b89 (s 189 b90 b91)) (s 61 (s 181 (s 137 b92 b93) (s 137 b94 b95)) (s 129 b96 b97)))))))) (s 103 (s 112 (s 125 b98 (s 145 b99 (s 155 b100 (s 65 b101 (s 165 b102 b103))))) (s 114 (s 137 b104 (s 147 b105 (s 127 b106 b107))) (s 118 (s 137 b108 (s 127 b109 b110)) (s 116 (s 70 b111 (s 65 b112 b113)) (s 108 (s 122 b114 (s 137 b115 (s 147 b116 b117))) (s 81 b118 (s 78 b119 (s 87 b120 b121)))))))) (s 99 (s 112 (s 145 b122 (s 65 b123 (s 155 b124 b125))) (s 118 (s 127 b126 (s 122 b127 b128)) (s 121 b129 (s 88 b130 (s 91 b131 b132))))) (s 75 b133 (s 84 b134 (s 81 b135 b136)))))))) (s 121 (s 91 (s 77 (s 75 (s 143 b137 b138) (s 81 b139 (s 96 (s 57 b140 b141) (s 90 b142 (s 108 b143 b144))))) (s 69 (s 83 b145 (s 71 b146 (s 65 b147 b148))) (s 73 (s 133 b149 (s 141 b150 (s 149 b151 b152))) (s 65 (s 133 b153 (s 141 b154 (s 149 (s 45 b155 (s 37 b156 b157)) (s 157 b158 b159)))) (s 53 b160 b161))))) (s 95 (s 77 (s 75 (s 49 b162 b163) (s 84 b164 (s 81 (s 129 b165 (s 139 b166 (s 149 b167 b168))) (s 78 (s 88 b169 b170) (s 96 b171 (s 90 b172 b173)))))) (s 61 (s 107 (s 81 b174 b175) (s 127 b176 (s 137 (s 72 b177 b178) (s 132 b179 (s 112 b180 b181))))) (s 73 (s 133 (s 81 b182 b183) (s 141 b184 (s 149 (s 53 b185 (s 37 b186 (s 45 b187 b188))) (s 157 b189 b190)))) (s 65 (s 133 b191 (s 141 (s 79 b192 b193) (s 149 b194 (s 157 b195 b196)))) (s 133 b197 (s 141 b198 (s 149 (s 45 b199 b200) (s 157 b201 b202)))))))) (s 99 (s 69 (s 92 b203 (s 90 b204 b205)) (s 73 (s 90 b206 b207) (s 81 b208 (s 65 b209 b210)))) (s 107 (s 77 (s 90 (s 82 b211 b212) b213) (s 81 (s 90 (s 149 b214 b215) (s 96 b216 b217)) (s 79 (s 69 b218 (s 61 b219 b220)) (s 83 (s 69 b221 b222) b223)))) (s 77 (s 92 b224 (s 88 b225 b226)) (s 137 (s 73 b227 b228) (s 131 b229 b230))))))) (s 81 (s 133 (s 95 (s 79 (s 147 b231 b232) (s 135 (s 157 b233 b234) (s 72 (s 112 b235 (s 115 b236 (s 110 b237 b238))) (s 65 (s 100 b239 (s 149 b240 (s 156 b241 b242))) (s 100 b243 b244))))) (s 103 (s 137 (s 65 b245 b246) (s 77 b247 (s 119 b248 (s 131 b249 (s 71 b250 b251))))) (s 99 (s 137 b252 (s 112 b253 (s 132 b254 (s 157 b255 b256)))) (s 91 b257 b258)))) (s 125 (s 91 (s 115 b259 (s 99 b260 (s 119 b261 b262))) (s 99 (s 115 b263 b264) (s 95 (s 115 b265 (s 139 b266 (s 145 b267 b268))) (s 107 (s 79 b269 b270) b271)))) (s 141 (s 107 (s 79 (s 145 b272 (s 151 b273 b274)) (s 103 b275 b276)) (s 99 (s 84 b277 (s 138 b278 (s 129 b279 (s 156 (s 66 b280 b281) (s 66 (s 174 b282 b283) b284))))) (s 103 (s 77 b285 (s 137 (s 119 b286 b287) (s 87 b288 (s 82 b289 b290)))) (s 95 (s 115 (s 79 b291 b292) (s 79 b293 (s 73 b294 (s 91 b295 b296)))) (s 91 (s 119 (s 112 b297 b298) b299) b300))))) (s 137 (s 157 (s 107 b301 (s 99 b302 (s 103 (s 77 b303 (s 53 b304 (s 65 b305 b306))) (s 95 b307 b308)))) (s 149 (s 139 b309 (s 145 (s 103 b310 b311) (s 103 b312 b313))) (s 77 (s 103 b314 b315) (s 69 b316 (s 61 (s 181 b317 b318) b319))))) (s 157 (s 107 b320 (s 99 b321 (s 103 b322 b323))) (s 149 b324 (s 77 b325 b326))))))) (s 77 (s 129 (s 107 (s 133 b327 (s 127 b328 b329)) (s 99 (s 91 b330 (s 82 b331 (s 112 b332 (s 106 b333 b334)))) (s 95 (s 91 b335 (s 73 b336 (s 55 b337 b338))) (s 91 (s 119 b339 b340) b341)))) (s 137 (s 99 (s 91 (s 115 b342 (s 65 b343 b344)) (s 141 b345 (s 51 b346 (s 41 b347 b348)))) (s 103 (s 141 b349 (s 91 b350 (s 61 b351 (s 161 b352 b353)))) (s 91 (s 115 b354 b355) (s 95 (s 141 b356 (s 61 b357 b358)) b359)))) (s 133 (s 145 (s 107 b360 (s 95 (s 87 b361 (s 69 b362 b363)) (s 99 b364 b365))) (s 73 (s 107 b366 (s 99 b367 b368)) (s 153 (s 95 (s 65 b369 b370) (s 107 b371 (s 99 b372 b373))) (s 65 (s 185 b374 b375) (s 161 (s 57 b376 (s 41 b377 b378)) b379))))) (s 91 (s 73 b380 (s 65 b381 b382)) (s 99 b383 (s 95 (s 145 b384 b385) (s 107 b386 (s 87 b387 (s 96 b388 b389))))))))) (s 73 (s 125 (s 91 (s 115 b390 (s 119 b391 b392)) (s 95 (s 87 b393 (s 90 b394 (s 78 b395 b396))) (s 107 b397 (s 103 (s 87 b398 (s 90 b399 b400)) b401)))) (s 133 (s 95 (s 87 (s 71 b402 (s 61 b403 (s 141 b404 b405))) (s 78 b406 (s 96 b407 (s 90 b408 b409)))) (s 107 b410 (s 99 (s 137 b411 (s 119 b412 b413)) (s 91 b414 b415)))) (s 91 (s 69 b416 (s 141 b417 (s 149 b418 b419))) (s 95 (s 141 b420 (s 69 b421 (s 149 b422 b423))) (s 99 (s 141 b424 (s 149 b425 b426)) (s 103 (s 149 b427 (s 141 b428 b429)) b430)))))) (s 69 (s 129 (s 91 (s 95 b431 (s 119 b432 b433)) (s 95 b434 (s 103 b435 b436))) (s 91 (s 137 b437 (s 65 b438 b439)) (s 95 (s 145 b440 b441) (s 99 (s 145 b442 b443) (s 87 b444 (s 103 b445 b446)))))) (s 91 (s 115 b447 (s 119 b448 (s 99 b449 b450))) (s 87 (s 115 b451 (s 103 (s 61 b452 b453) b454)) (s 99 b455 (s 107 b456 b457))))))))))

end OMA.Green216Fixed

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9.H1 :=
  OMA.Green216Fixed.closed_to_case OMA.Green216Fixed.closed_root
