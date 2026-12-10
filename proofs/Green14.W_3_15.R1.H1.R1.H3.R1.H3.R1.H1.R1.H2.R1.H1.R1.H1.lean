import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Green 14: a red endpoint when 99, 110 and 133 are red

A red triple forces blue and an almost-blue fifteen-term progression forces red.
The finite search splits on both colors whenever propagation leaves a choice.
The bit-parallel checker and its soundness proof are adapted from @elisemory
(antigravity), https://github.com/lefttosolve2/open-math-agents/pull/226975.
The endpoint argument follows @by14's neighbouring endpoint proof,
https://github.com/lefttosolve2/open-math-agents/pull/166850.
Kouril computed the numerical value W(3,15) = 218.
-/

namespace OMA.Green14Red133Endpoint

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
    let pm := pickMask g (tiles g (low 218)) s
    Masked 218 g pm ∧
    ((∃ p < 218, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  obtain ⟨hm, _, huniq⟩ := pickMask_props (N := 218) (g := g) le_rfl s
  refine ⟨hm, ?_⟩
  by_cases hex : ∃ p < 218, AtBit j (pickMask g (tiles g (low 218)) s) p
  · left
    obtain ⟨p, hp, hbp⟩ := hex
    refine ⟨p, hp, fun x hx => ⟨fun hbx => ?_, fun h => h ▸ hbp⟩⟩
    have hx218 : x < 218 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact huniq j x p hj hx218 hp hbx hbp
  · right
    intro x hx hbx
    have hx218 : x < 218 := by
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
    let rj := Nat.land s.1 (low 218)
    let bj := Nat.land s.2 (low 218)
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
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 218 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 218 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 218 ≤ 218 := le_rfl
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
      let rj := Nat.land s.1 (low 218)
      let bj := Nat.land s.2 (low 218)
      have hvr : Fact 218 c true 0 rj := fact_and_left hs.1
      have hvb : Fact 218 c false 0 bj := fact_and_left hs.2
      cases hcl : Nat.beq (Nat.land (Nat.land s.1 (low 218)) (Nat.land s.2 (low 218))) 0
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
        have hx218 : x < 218 := bit_low.mp (bit_and.mp hrx).2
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
          have hv2 : Valid 218 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 512 g), Nat.shiftRight s.2 (Nat.shiftLeft 512 g)) := by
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
    let M := tiles g (low 218)
    closed g sz M (advance M rStep s)
  | d + 1, g, sz, rStep, s =>
    let M := tiles g (low 218)
    let s1 := advance M rStep s
    let f := compact g sz s1
    match Nat.beq f.size 0 with
    | true => true
    | false =>
      let gf := ceilLog2 12 f.size
      let Mf := tiles gf (low 218)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 218 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 218 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 218 ≤ 218 := le_rfl
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 218 ≤ 218 := le_rfl
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 218)) rStep s
    have hs1 : ValidM 218 c g j s1 := advance_sound hN hjg hn rStep s hs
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
        let Mf := tiles gf (low 218)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 218 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickMask_spec (g := gf) (j := jf) (lt_of_lt_of_le hjf hfsz) sf
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        have hmL : Masked 218 (gf + 1) (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut))) :=
          masked_join_sz hfsz (masked_or hsf.2.1 hmpm) hsf.2.1
        have hmR : Masked 218 (gf + 1) (joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
          masked_join_sz hfsz hsf.2.2 (masked_or hsf.2.2 hmpm)
        have hsz' : Nat.mul 2 f.size ≤ 2 ^ (gf + 1) := by
          change 2 * f.size ≤ 2 ^ (gf + 1)
          rw [Nat.pow_succ]; omega
        rcases hcases with ⟨p, hp, hpiff⟩ | hemp
        · cases hcp : c p with
          | true =>
            have hfpm : Fact 218 c true jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            have hvL : Valid 218 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                       joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 218 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 218 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right512 (fact_and_left hsf.1.1), join_right512 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 218 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 218 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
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

lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 218 c 0 s) :
    let z := collect4 palCh palNc h code s
    ∃ j < z.size, Valid 218 c j (z.red, z.blue) := by
  have hN : 218 ≤ 218 := le_rfl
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
  ∀ c, ¬ Goal 218 c → Valid 218 c 0 s → False

def reject0 (d r1 r2 : Nat) (s : State) : Bool :=
  let M := tiles 0 (low 218)
  probeClose r2 d 0 1 r1 (Nat.land s.1 M, Nat.land s.2 M)

lemma of_leaf0 {d r1 r2 : Nat} {s : State} (h : reject0 d r1 r2 s = true) : Impossible s := by
  intro c hn hs
  have hN : 218 ≤ 218 := le_rfl
  have hvm : ValidM 218 c 0 0 (Nat.land s.1 (tiles 0 (low 218)), Nat.land s.2 (tiles 0 (low 218))) :=
    ⟨⟨fact_and_left hs.1, fact_and_left hs.2⟩, masked_and_M hN, masked_and_M hN⟩
  exact probeClose_false hn r2 d 0 1 r1 0 _ (by decide) (by decide) hvm h

def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 218)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
    (h : reject4 palCh palNc d g r1 r2 height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 218 ≤ 218 := le_rfl
  obtain ⟨j, hj, hv⟩ := collect4_cover (palCh := palCh) (palNc := palNc) height code s hs
  unfold reject4 at h
  dsimp only at h
  cases hsz : Nat.ble (collect4 palCh palNc height code s).size (Nat.shiftLeft 1 g)
  · rw [hsz] at h; exact Bool.noConfusion h
  · rw [hsz] at h
    have hle : (collect4 palCh palNc height code s).size ≤ 2 ^ g := by
      have := Nat.le_of_ble_eq_true hsz
      rwa [diffuse_shift_eq] at this
    have hvm : ValidM 218 c g j
        (Nat.land (collect4 palCh palNc height code s).red (tiles g (low 218)),
         Nat.land (collect4 palCh palNc height code s).blue (tiles g (low 218))) :=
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




private def cherryPalette : Nat := 0xb02c662732b22f2b67232eab33a36a34ac46aaae8b6829a638362d9a863e915b5e8da23da599a84b37309da0693545739b7c703fa440525c5a933b4f8c9fa14a4e548e763c5d958255834c43503971486b755397473a4278597e81876f92948a8090967f9888728f4489567b777a51497d5f4d84
private def branchPalette : Nat := 0x25b086b3ab9a6a46b291aeaa68694ba333a6382d8d2ea23e9bba5e8bac45379329a536957334992b5b9fa83d3f9d6b708ca03583303b7c8a8182714e878e4a765c5d405a3c544f725947a1945255925098976f7553398077a48f7f787e4348897d3a7a90424c967b44885f5651494d84

private theorem group (d g h code : Nat) {st : State}
    (accept : reject4 cherryPalette branchPalette d g 10 5 h code st = true) : Impossible st :=
  of_check4 accept

private theorem terminal (d : Nat) {st : State}
    (accept : reject0 d 10 5 st = true) : Impossible st := of_leaf0 accept

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checkedBranch : Impossible (0x2000000000000000000002000004008000000000000000000000000, 0x3000000000000000000000000000) :=
  (splitAt 96 (splitAt 97 (splitAt 130 (group 6 8 14 0x2d367b1fcb2b798d99adb2d1885f24368656b99362ed2e9f266ded2c7d968cee643b4b1fb936f05f2fccf1e8e645a7e3bda45defb4917a2f320342ed2c7a4d82f97f8c1b49d7e1e656b42ee776963f320893b4e1d72873a7c342fb9c160b658fea66a1943d6bda64172070272cf328c1bd540ed404c36cd75aeeb40eeccc6a901e8685c0d36ea58505dd6997c1c0dbae030cbd2d71afc665e658b331df8ec95c89349bc37a799078f43ba685e64836640e75dd9aad9e8a16e466604c79d6d7bff2b5cf9ded64cf78730db5ced436dd364e9f159f64fbd9e74c79aa977cceb3a6f9973ce9bb794e3078ccc07a3 (by decide +kernel)) (splitAt 137 (splitAt 122 (group 6 7 10 0xc1a51913c39602d2ff8a9b3c3dcf25e8dc3d65e93c30f7a7ab57eab93b9a25e9c9685b2726f71cfb9dd9744a77f2e653ce06ad7c662cf57c67b569e77eeaad5e3b9f026a04a7238cbf61b7e927eccf35aefdc26c53b2ef2b9a5b8da0c29abadfa895b90d9e53 (by decide +kernel)) (group 6 9 15 0x2b3c7dd52a06ad93ab4ddab1660b48ba375d96d57eaf74c4dd1dd6d17274adb6ad0329ddb6857b6fd0d6a6e391b0caba52accd2f1f748cd09b26e752996d385c662cc6b755ae5ff1573f0b2c5552e7b3e0b366935c9ab71f95d66e423dcadbef2b486ab849cc4f8b43327c2c36d1533367e4dd6b9732619e38670f638670f91b8cbf655ca91761be5ec8298678f21fad1f05f7747e9048f32eb85b0e728259b56fb6e6d37b3e0b21fae555ab8a72bddf8f9c89d0764c5991793466e56540f1c46d938e59d0dcbe7bca917977ae55bed4184b4e478b5912faae35a6c35cbd731a235fb9b2cb41d2dcbd3be73f519a03baf14c1c665f8d1e1b07c53daeaa250b44764e964f1b6cf831c80df32722624e558f7de558b97e9ceabd7f1df311d648bc10ae0da3e172309bb5e4ab327c3de9b0e298ff51233bf06decb7dafdf6bc952d2cb3c3ec9896e31595939162901a8db28291b23656c735a77b689e99d2461913c56cb96644f86434ebd1117c5b693ed55ab22ace1e82c9864af95b2ef4da76391de6cb81ccb068e824a598e40e3962f835522d869cd0b (by decide +kernel))) (splitAt 144 (group 6 9 15 0xccb20be125e2341699eb5b24caeb1cb252b16779b1d9827796acc9b162a9c2c89373a6d62e7579b9dbd10621b699e5b76fce19f94c78b5c2b24efe2e678f3bad921cabf08d95a6d927c6c7dbf912f0bd53ed5a641b9a6134c989850f221002d0eeb59d62cc09dbf5b68ac3044adc6755873b4c9ed7abb442716f7dafde08bf755990eb60b4ed7b178adbfdd6b9de9ad18b84d3aee9990cbf1c2aa76bce5edd5d6784f46de5af91ad3bda67a6449092584e9642d39a619a6e67bd7d5c270a99b6fb0eab14965ebc2f0b55d2c2f72c6b4e69d2e175a52adf55df7bcb578bb626db64e88f3667aa0b63bb0cc9d25abb1d531786799f154d75b45bd30cb02264fb957ae67b64524441b0c76b1c8905a9709bcb6d5ad099adb6dde58e8ca1ab5db36bb42763b64d153364e8177aec799eeed9be74972cc0f33ad0b5546e334cbbe6df795da71bc9d862dc2a3d4fcce1633221d6b4e33195a461ad5bd1934c837198cad68c3af54c9b9719b7d8dc7927a1a0761b57e4d9a641b19b85ea989992e76f432c6b (by decide +kernel)) (splitAt 151 (splitAt 53 (group 6 8 12 0x5942e45cd69f3b488eb490fb96991d176bd33c16e0e424b2163ba1036cb3c5d906cd6af05b45824344f91996ecec9d8f478d92cbb732f57cb8b325048d68cec9dcecb68cfcb6f0ed43317bb32242e550f34bb73a4672a8796d1bd19d9319a8905c3ceba2c8f75bb6cd93670f42eabbda5915d9a75ba8d7a1e6ecfd5d6e1675996f4f4691743cb3c0b32cedba3df0ba13ba3a4ef0674a7445742ce174271cecbf5622214b01e7b58250f62bda45d173ced2198e2df0ad9ba72cbfda0d12b4b9405b6cfe199784d134509426b7b9346653 (by decide +kernel)) (splitAt 67 (group 6 7 10 0x4e5cf649cb9ff364ff28982c863bf167b9d3aa8d68cc57a3b6f84f887195da83e395750ea92cfc16e3f521a9765926f8998286783608876036094be380d1ffb0d21da737490eeb557c93ed723ddf223f7a6b347b88fd12441e10ef69c65183d9136cc87f19759ee3cc4761cef99245bcf74234a33b2623 (by decide +kernel)) (group 6 9 14 0x246ca5b222f9cb304ade84e52c76ca13cdaa52cc6f71b50bd3735b2326d9ad9724d17be6270dbe5d0aeb0dba72beb245d0b5ad699ad5bf1bb654feaf891354fa390d15a4e635c4d13825cfd409b1ad77df540bdd791bcc9272b56fa1a73ce7195ee270cbb75adb38ccf247f23a24721dc650bf9aa89c94efe3ad764d39824b64c9b6c81ca3fcdee9b6593f07ba4874592d916ae909c335ce56cd05a3d97c5fcde3d9e8354a6539dd78a84b5cd68b3559ba3b2cd68005a2e7364a18d6b5a960ce16a1ffbe550d83ffb90c15eb91e99a85f69dd76334792753ce06508ecc3988cd6bb70c91fcebbbc77f690ab3f8ffce198ff744648fe43954676d4c724313c66cf3511ff34e719b3e146fe9b49f6b5cae55feb3d8b052da65f8e42b762cb3eebf9ae55283b5e3aaf1ecbcaee976e371bda6dd75a0f6c36b023e86b971e734ee7a64826b58eed4b11b59cee893e72348f16663618bb753623b6da1dc68796a2dea88b9a64b5dc6b26e11175bb5add5691347b66498eda190c72449cc4764f6b955dadb50faddcad5db65d0baad6b25ed6feaacb75e2f7dc4663 (by decide +kernel)))) (splitAt 81 (group 6 9 14 0x7da4996eb5d5e0e8bc9b72ac7865de4972999354e1706af3241a248985dbf6af2db5584ec7226e987342dd78eeb4305eab364ccb61a15207a12cfc60b6ffbfd6791f3ddd741966b74e64d1d0643cf2699fadcf6e9f2f05a1ced2659d64b6dfce4adc6ea465ad3f19678617fc9172241d2e1613496ab221e07342e39d6436ddfd6babd723c9e65934d50678ee79397fcd995665866af23ec721eb245c8b098a7af2505b1df430dc64a47f0f0b857533ec989f49fe5961b6d5876b1588e06cad12eab0e685d2fdf7347f6ea648973c176ba3e1d2ca8c6dcfaae7b2fd5e2baba8fee0b32e1d166a54e73204b9d87337b3c373c1743ac94d43d172cfc6f4f57419e6dc93a7b3db6e836e658f305a336f3aaf4ccb366ea39fb2e4915dd5eb5f8db2e5345ff65c4731319cf5eaf119568973f1f0baa48f418678065829f4a45b8f0b44d97abd1349b3de9874927cdb479c56230e685ca5ceeb65d6b14925cf45ca5cf232fddcd11fba91f7df1964c472ab5e8f0c93e5211ae722e465b4aff1b2ce09ca8646b000866c76144a826659b3f1f93 (by decide +kernel)) (splitAt 74 (splitAt 165 (group 6 8 12 0x3af9f2facee746b353bd1c4729b3c8e7cf1a3e8ee3e2cd4329dfaf11acdfefd792f7e83ffe1d96e964ef8f2b99ae93ac4b4192d90854a174b6c98dec8d29cfc6bcf73a71e04d0513d3865b164b67f8cc6a177598d63ccf19a0ac3851ac7f66a5933d087f7dcf10e0d08d62f115d8250f31a6c62df9d567b74f5cf12ff9abf37da51fc2e6cc33fdca3f25f086bfdc7f7c394d0e524349bb91bfc13ef152f2bb2d6b (by decide +kernel)) (group 6 9 14 0x49ac713e4945d7928d667b9c118213a4b9e6690e66a73a1e264c2cbd2dbfd5244f47f9d3f5f6341c2d6ff08e9a54efe35a70b8ad71fddaedd284695a0fefb99a45ba131556a92c90ecbbaed7b0bdcf5be675bda6cd245eff64b85aa71b83acc9489f8cd6924290be57b9c2e1485fab3da0953ea99676fc274361e36774c1704d6bf516e378e6c3174ad7d291342d538decbcadc6fc782c3245ec7e3c5ac99868d7992d9f8ce39290dd7cec5958af4dbd909fd79a53b900449a137513e322087eb95cb33513dcfeaa7d9e431c89fe68b34e743e2c978e637af11aed2596fc3b2c978ee996795bed2cf133db19ee63ffb2618968334ad73503d1eb4851afb9ba75b8aeaac96b315d0b62c9a3cecbbada6b1c781346b351e77334eb7248aeeab5dbfdd36e5ea9866a5ba7290c36765ad72bc5fd4ef28d92bde336e3327e47aa007371b0a7c3f5e6f2ac312e542b820dd305865df59c11a8c6ab3b25cdc58e870be742038d02e2d8f0ba2d79f93 (by decide +kernel))) (splitAt 67 (group 6 8 13 0x148afd686df69558aab1c88e96f244f0f795bc796d41b166cccb2533e570867b177596db3e4687332d3a33a5b1c87a5a1b507c30982519aac939f0bfcf2d8a6eb5797fc26cd712efcec986d3a12f9b5c6230e6859edb3e3325f08d5e6569871d3eae932ecbf563eeb5534996aa04b1c10b38264a0bc28b3c91e87859a556c986d3a0258d1ba1e6091417c4d1fcc17eae384a1ee73511c96f9dc9b11841bb249b83759917e0be49af566b4722dc2caa16f4f068f7faf1ce8f7dd98f748b7bcdc7c5c2d8f4ef0e62dc13c35cea591216839c99e846dd86ad1142d39e643b99557e221dd6c3a50eed49b7460b43b8b71af72d7c2d4207316e45c2f7126cf70e1a4cbb2da879a2757416d226c309a45eab44b06af6404c16d5a17f5c73 (by decide +kernel)) (group 6 8 12 0xc4157bd9e992175d0c96cfe3bedd390f1e3b8e0b7dbd7a2d19fc2ff345a33ffe6131fdc3b3d07035d4bfe89baf2c367e31ca33053da1ff7dbe336765e56936e6b8c8690d6a689b9fa061d6dead1a730cf972bd18431188d63c386b728dba4d9ee8465dcc7f66a6358f32cb6b1e85dcd1287927096b9578b6398baadf992e21de2b44a1fe5e78c314daefb849420db4af5d1797950dbd4d6995755df305b2f5cc4fac7f8d0dda9e8943c16a119316fce5284c473f959b3b2d6b (by decide +kernel))))))))) (splitAt 100 (splitAt 113 (group 6 9 16 0x1ea0b67ad0061b717e134c989fa80a1d6dd39d7dcd56886235a0a53e268340fe325c2eab81b0440c98676945c41a8fea3c1343e0a581e534a94f15a967a385ac582593501dd6b484fc98249d3a1319a678702b05a1dc4789175ae648a109445561ce398cd22f6ffc48bad305a1ce6998c122a95a109c548b8174268ad4310ba24db55b0dd10e6b4c9365b6466adf0cee7f3c14a9782e2039ed7a3457bae737f77c33440bedf3cd1da6c5b96fb5b263ce04826a985b44c334dd4b01facd709b2dd89bed3af8680e06b5efb5698702988c1652bcfd3b7d15cee188af7da6c584dbbfb684d22714b581701b77d2ad685a13c1aad43c0814f36ef4c97fc12e58ae945604d09f2de5a5b609e0ecf324c16870bfe2b0dcb6a9382684e12f354b86ef7bb64c55315ae2134a7a3c1ba7dd316a31561ab5c4e61898a8e58f11af3074fe99eec590c0b (by decide +kernel)) (splitAt 85 (group 6 8 14 0x5aa5713b5e35ed303c502e0a23cd0bb4c0cf30de28218b51e28b5f85e6bbde34da69f73bdea064badcfbb08bc54fb92a5763587237492b11f314b1ec314a133ad478f248bab7ec910ebc5a44e4e8e46a33daadc8bb4d3e6f503b51a781b26da29e58b7497ee72c7e2406879529739706c74a1e55034c9051d1374b5e846a34d32c7a128c4745da497c76f926a7753cc5fef2f7499659a2e8b6eb63d47f98aee14e0b978195635a26be16bc4d9bed54d50c6906e126ce0b1a7695bda69b381a9ee9860643e4b1e89b379a34de6b1ea394f7781dd709f398d69c4d12fc2fb9ac1ea21e1d2d152fdb8e2982f4957ee57b33c5ce63366400b (by decide +kernel)) (splitAt 89 (group 6 9 14 0x224ab5d09b8d32f937c7bc2dce866b495b94dc06a725014108634cd1d4bc8d74d16ddecb81973b9a8354981d29141a631ffccd1a7092cf1342604cd9c2a8d01a84f466b789ba64b8d17983a701a84d3345a9301b6794ed037d180da3f32edc69c170cd39b2592f5d09e9e534362e0347bee57231b5c8fec1be8e0a19ee689a7c493632f8f7a1f2d52b3cd6ed7a7066a4d6bb5ea71771a15ce6532703b730664ab785e836af5da676eef5810336525ec11ebd3e336268341bb9741a83eda035468189dae37e2e14096ee0cc83734df2554a0df97e9996f160fc51ffeb7066e4cd6b7706ea3b56a23172c5a0d92c5d6f0bd16967f1bb8db2d068b606b771fd8c6067a33af549bfa70bccf0982cb23ff82d6ee5d422d8493e1e290fed46ef79031b82d18339483794d96837668b0561723ff84936fe865b94e375db14fe693ff14bf6a4dc98ff5c68f18136ec425b9a8e87c3844edc85adb0a84f468cc33bc1189bdd3dc8f60344e84d8b25840b24a84676ba7649f362e0643 (by decide +kernel)) (splitAt 81 (group 6 8 12 0x176c28100d71e31fde30dd4834dc6cb36c8376cb8f86136ca0eb7d2a1d6bf8d52ddeaf5a3208d54fd786f65f8f46bb586f1f4e64d520dc33579177a6d9f27e32ad4be4b72cf64837d3c3783bed52432af2ad6b2501ba0ab65782d45fe6dcd4684db3a735b0c5bc0994c9f9b65b38ce18a0d9957c933e96f1f4f65a2de3824db95693479a8db9b66df2ed3ae046c9d7020f6ed2a591305aa71e70314f1e73f4c1255043260b4ebf1c105a44cdbad253d1f8c2b05aa47daa5c3bf8e53c5ed7c4285e586cfabe4d5ec34c9924a6913f1af349a4dfabc123fb478d4995623 (by decide +kernel)) (group 6 9 13 0x8d49a80469b7f4ed6bcecb9498d6eefdd4b4b7ca821fa965729abe9689742d79a9394d9ebdc46ff0bf42d52d07035ceaa33b03c46ff10efcd5235df6d5ea96183343b8d96e47f5ad4bf1c5309b8702e200d3624d4e24d027a59656beae14efa7ca56ba1b17c71224cd65b9ab371a69ccd5c99b8d7026592c9b77da5cc09bedb09cd323c127a58e744b1fbe274f2c52f726935bb584ec06ee4b9a963cd6b5270a2d96e3dd0be5b813367e9daefcc54b4e609f381efdc792ddc67b54bee4476fb5f9cad259678d4b5af2b01b391a6e9f12cee6a9e04f95d3cafcd999abf763f69beddac0a5b6df3a4db3b166b8c22353f31c90ec0b71a4dc4bf366fb429a058935e6237ca2d49a15b8e5365a4d8bd8f118e4cb9b711a9c11b1eb9ac9280d19c0e0b89a0dd46b1e6439a2e05c166dd959607299eec5d9729b3e7bb1e235e72936e4a8cc1b92a37256a6e905ba35da64d4bb2c06a37d3925a809da6a7ef5d7285d4a79b1623d2d102e8d4fc0bb268b89f463ccb235c97b67833d3a3301a85e13e9b1dff309b69ffae85caba6dc2b4a6c986e4b6592a57cad4b0cd9430bbb9ebb439a3381ad643 (by decide +kernel)))))) (splitAt 106 (splitAt 107 (group 6 8 13 0x5261be9ea7a2d53f75daa5ad6d96cb1714f126fd118d83a8a1b274babe231731b81440c553d6b526eb8346b6c2978f7389079896232501a34c46b6191403475904d9f3cc3819abcbbbf2c988d90ce07a5fa6180dc6f8562e946f06e34d19a4afb4ecd1cb87381ad6435da4df200b5773eb241465582bf73245cb62f9797e9997e9224119f10b0673c712c80225f489b709de071ac53b5e8eeb (by decide +kernel)) (splitAt 128 (group 6 8 13 0x6c81c8e0b53f65eeffcc470a07ca7d91e65b7327cc36ce44fa059ba66cb6b4732d96598531509a473a3e0f6fa9956478ac947782f596bc542b0a7099ec923b563c01aa44a811eb247c20332cab026b951c791c102fdac02f51c9749b3cb2a331d4d52f45c0f6a072aeeb6e77b68a16086781a67cb00b8533a96033ca9e0dc08c156497da030afb2478d0011f8c36dde1ded406c9157a6790e65b4f845956d35a6853e4f531e63356b72e009b288e217bfbcb8d99daad1806e03ca7a3 (by decide +kernel)) (splitAt 135 (group 6 7 11 0x967b89f67fa6cf5270ad6578a7493e5274fd1e2e37a2ea335a8bfcc95aa02534534a8cab5ac867b569c6a8c5285d0ba4d274687bf36ca842addae7c6a9188a72ac954ea5cbf64b678975592f8cc683413e350abd5b6a01a9aed54857225265fbd182c5b806dd3d53e212eeb (by decide +kernel)) (splitAt 142 (splitAt 72 (group 6 6 9 0x329822ef7fedc3b0e4bdf4314f5714f97566c771da6e7283686f7badc7e49871cf96734159f1d156f62de244f17af8bd7b4d9118ed9426e33ae145449753506a8cc70ad5c739c21ad603 (by decide +kernel)) (group 6 9 16 0x2cba56b3ef4cbda7444fd34009c4d03a12f699335aa3acb6419b1e7cd8b7293ef8f7116a76ab6d3607a9eb1e7ce99b29edf171fb4c03449f3ba69340f27c73749118e84c60e2b45d46033adc60aade8f453add3793ca932fda6d5be0816cb6a7393ca9e8744cb37439753667b76b2188c320de086b769b5cba6eb3c907a033b4b1e34f32b7992068b64972d5c860597325857aec5b6509f2cb3c1b6792d86d35191c291f24f15c9a29d7e375252fde20996a5aed75526ebd5b1768744dc688cc77cd36ade61d56f05dbdc416c58aedee2b267426799262cbf78afdc8e41f84ef2cdadf676cc938cf2b4c791cf255d0ed3ab95c8f7c86c595416d4d16173b82dca19362c57cee709ae4c076b43407535ebc03acaba58ee036d3f20ebd1a96034d6e37e6943bc9873de54e628644ef2098dce55b7583a8e2e89f0d95bba3e36ca2d0e66d1c8f0713f16a3e4e9c96ef6e7091cc0288e06ca0b07d6f56b326c5ad36563d961027e046d5e20df106e07a268444c773e68cf204795cbd75ac19b1665ff3 (by decide +kernel))) (splitAt 149 (splitAt 72 (group 6 5 8 0x8aa723e2a97c52188f8f4523ad78a11aa86e6054b41c4773ac406b4e4b (by decide +kernel)) (group 6 9 17 0x3148e6b67d2ac46398ee0a6df15a847c4c16eb297fbadd9a9a88c0f45a8c80679427532f46d9a51195734d95af8a65993cb375a8d8bac5d12c36d1513a52c9f32ae94b27cf47796c9970c9ec5bb1ab5dbbdd684ee689c72bde484ea1698b60a65c2b2479dd68be301e36e14db91c7367d2ac465b75bda9d6f304b982ff34482e53c9a6dc521bd77569bbcca57bc908f89d6eee68949ed953c48865905b9dd97da4940df188e69a28d9f8925a8cd595ab652ae29886cd413034522f43d27580279a88c0ba573dae97a3354db74a342613556996596ac06ca27652195771ba1a7de8833add6bf29f3975b80f09d8d73ceb6ce572dadceeff1a438447fced70b86dba65ceff60b47b4d1278a0108c5b62e8906b7089ee887f33ce290cb9da6c957bee44b8ee19d6f39a4893211cd6980d03ce5abc9ff94271cf09ce58be8b9e4345ab8933ad874363808d381e31ed80d52e6b68ec5f12eeffcc3750898215777c5389a24b5d150fd1a2d1d09d2f710f8ae05c96d903e873cf3a732db30742ea30daa723c1d21e0d6c36f4d7acb9d8d3a61956432cdde482263b8974a697bceb2ae963bb24ebd1c2c02a23adf596ee5575a1394de5f9de4d98e54f93f28292bc86b5928f1cfc4cb2abac07c3 (by decide +kernel))) (group 6 9 12 0x1cb4b699c62922c562fda834cf74a3426f5d0f948812878a60625d2e8eb36ad5f47d35abbdf8339b662f71b162abb4829e862933b8d09c73b504d1304b06a6d93563b8c530b5879cd8bb55bc6f4267993c51e54ee4c3d19d70b95d6fa4d65a9dd6d935addeeb41b2c7e7f4c54dbd24cf658aad6e374ddf27ad6733cb256bd180e960f62e98dd3d5ed255236db17da6d8ee3c4bdf43b51ae2961c73b56cb17dc7b3dcded79b047a6e3619d759b3c422a8d06c131822970b0be3c66638541aa392ef2416b01c6d93b1d970659eae2962918ed3db23b4db1dc71b51713faa33469da6deba182412d4def1daf7ed60ed673b58a5c6c38e66b4cec5f1571fb745f0f79138466b9fdbe8b4d82679f2a0d22773b619d6b9518e30782365739b731b3c11a2a8e4b85bbf885bbc1385bb93ed06f8c663c31c2f85af9c5ac0784c2b (by decide +kernel))))))) (splitAt 91 (splitAt 114 (group 6 8 13 0x46da5698720e15d163beda9a1463ed7d9a582e9789b533afb3d9b491723c4de1e733a7d96a30e875983b9705a2f4706673157a02b978188e8b2ae96597b5a9bed3e7a346ebc736f3ac380dabe8f3914ed7c71dad4e93d9067433ad8679a38b2ffb7b67bd92d32a4211d168f5e8857b3de4cb90f89a658beb921d0cf9b17337958be23ebf96b6c1c4f19a3e8b98fab45a67e18539cf1d1b18d34c917051afc33ae9922ea9919d70a116eb60e0b070a6343e69923faa55377d8cbf7640a6799a25b050531d53a2745d0feb (by decide +kernel)) (splitAt 128 (group 6 8 14 0x16d63c1681e46c5dba7a344f8b25d9c0f75b8ee700b74e0c3327a2e0cf8614e8681e3912ece0373be9ec681e0c62ea6b5097c361d8d7bc6f91534d2c5ff67a5aa9928f9737be8dae553a660ce8b8ca20dc0655198e0377262f55abead134ccd7066b37c59e99ba58b605dd347c8034c6894dac581614e86e9c1e902e6bd9fb387b1a05f160b9e05a3ac804c89c29d666b820f9372de744c3680d18339676b0a07a2e33639bad82e4b239a663cc89c937595ec4e9166e59e40ec4ea21b3845db3ed623c1813254db77b4d6a02da6ad7326c58d3 (by decide +kernel)) (splitAt 79 (group 6 7 11 0x75e39b7238281f4b78ee73397ef46b952e940f36efdd1681e6dd960f6590f12ddc0f3212c577eeea5fb29aa91ffb8cd9f8cc7f5ca5268160af5e1864d8b4c9b0a690fca6bf3acd5f07b2fb452d8b6fb76b90fd1680da3cb1d9bf3719ed01ac728fa2a5395a8a14dd409c937503cb318d9260ffcf9325c86ed0d34cb9e59da6c8623 (by decide +kernel)) (splitAt 135 (group 6 7 12 0xd8ae61fbba81dd7462799d0bc72bd24f80b74643b2d56c115204d18654b95745e16c573db05d290cff294fefc149fd6a9c5aa7b42543e0625dd68b99a9fc57bafcf1345277b1009a178e660e79f18becf2e5c15efaacf2e5dd40157d15ebaac5f77fb9e1e40ef485df3c4db7c885b60f8c226a01f2d5f747b4ef31f9c299e50f0db75dd6af96e143ae07a3cce5e23fb4d839df7fb2ac7b623 (by decide +kernel)) (splitAt 142 (group 6 8 14 0x29b39b3acd0662ae3bcdd27752566cb62cbf74ac7b9c0f2581b53c4c05cc1f4679c4dfeb2d8b3c956a5de6aba2c9ed4c94cee795a0b74e485dc19f56eb2cd140317c1943a264b44c4ef7acab3b19e4c82c62dfd6e9bbe32c7a733ca77308a232fdad774e3246523d6988dab05a3f977af57d9f7c61946868b25f9702cab09ba723f12a780ccbbe6337cf1925a2e67105fb8cd9739cae65d965bd01669cd69e345f111b564ad5042522f120332ff9c653b96d36f65c1f1901a2ae3d197eed3a3330775b8fd101655b53c4c09c99762dd746792ad4bb48151e5781341e5885bf978c98f06660603a268b48fe3495a47819e6c87ba4382ed3693af969d196bb4bf2d331fd7c3 (by decide +kernel)) (group 6 8 14 0x5ed71448cd1cebcb0093996ee3386ac7020b312c0679714b07a907243166c5c644b9ae385b63b9c586395a478a2ed31d0feb3cda906dd58e291493ff59b2c1301bb32264c03af466ad46a278802d16a6dfe763f3ca530209a05e0210966ad4231c8178084a580df680d6184dd3c57735f93a7bb3a573cebd1b2ca44f032ac16ebcb0d44b61ac5f96012329364f42d4b4565948b342c4b01b2d0d025df032acd21b606034574d77da04766c93ac07a3a4897ea4512e04e72241a68b40f8008d3a1fd659b35a21acb734d1604454212e33737071b793d0b52c06694501956335db81c06c0723af46793cf133c8964313b48024d16cad21d0febe1b93 (by decide +kernel))))))) (splitAt 94 (splitAt 84 (group 6 9 15 0x8dae0d6e1c09f281765fef74c2895f25094405daf93edd0bda77dbbd6e5c6d0da39883aade8b0a703de7c96c91f6b8dae5a240b440be0c10eeeb95828332d86dc2fca616b0c91ec443044688c5078302655ba661b6d526b534afb247ab744d171356f4afd409956fa9e29f799a5ccceb783ef30576f45ca473f458a84dc60399b97de7d0b8137cc4d3e6534a689cb99376ca0fbcca6b8c0665b28e9ad1cdab77145edd14f9ae7fb9de1df7384cad0b813b1be5eb144689ec809a13c5bef0b6a91c268cc3907dee031adc56e35cf55df25dcdbb5389d264bb38ccb3f4913a33a26c92cffcdfe053e58bdcad62fb52cce5ef346d9e3689ab30e6eb6c453bb53caf1b9b0346645b89a897713fab8987b11a8c27dfcd419553bb9bd5c912da9956db242a7be046cb7fab207d4efc59375cbe4be258d95f344cd44e8c450156f5b26fb96d83e0e8cca6a0c0769b3c4228de89a131ad91394857b54664791b140412d73b92e6db4dbc1372c1daa27668971bdc8e6e268770a213a4a1fab31ae46be77c5e445362f01bad10556bebcf9c0c36d0d01c8d4ac0bd1e6502e4084bbced373e36629eb4da95e8d54156b62f129a0383ae4099b70ca975acd6a7fb5c46b1e05a7374ae64a0a0643118d3 (by decide +kernel)) (splitAt 132 (group 6 9 17 0xa943b2f78f95a2a78e56f21ad355424db4a43d1d962354f6e7c354f20b7e2b97e2f1493f2753c8929a6683a2c4690051182a3765c204b44160b05cacd9828288cdb936d14506e3597e232b1bda24169a2a7e5085169b54ba243050668f27299012ecb72dd6ebf9c09c7aad5233ea7e05e16b9fc74ced7be76e45783550bcdb8262875da6a6d19df978a53343c12739ce9c860a0dc1408a5e86e9464b7490fab5ac69a0d05b2d390b57315bb3cbcd64fbcdf37c82adee4d141eb32e70b5f365ee7e7b5c953b21ae70bc5ee594c899274689dfbb33cc97713ed35ce53467b866dbf539c990c8b05b17daf45365dd37ce5e84099ef659d31e6f92ee47c523ad78a15c26b9392c26c9f64837cae789f8cad4b81a2279075e09439708ce92e4e0ba5ae7e0e44a92cc6e378a3173593c4096832573bb7a520e73668ba996dd5d9d29b34e74acbf7ee093ae89ba794c870f2b02fd4d5b335cabca7e7935297243f5a2eb59f3d5bd7d170ee94b90582c2bd1b8d36eb9e38965355357c82cddcda3f9274db287f5649b52d066a49bef032eee34d9b8d5ac4663 (by decide +kernel)) (splitAt 140 (group 6 8 12 0x1162e6764c5e67152bf28a6d97441ce927c4f85d9493e27ea7c5c0e978f4acd9ccda389d192e26837b231a66cf65b38e7c47291cf833cac874905c674b842792723f67bb72188d16a0d26bf00f65f92e53950bc8659d3dcd8188f2badb44838ed36e6b44c0b92dc62a0348f30a5bac67ab7575c3f6b52ca6957ca69b728c47ba27a34565fee5c69fb25589247b8190d1982ede5349b60b07a2d32f9eaffb91345450ffd4ed838d0988d8394d803426dde68ba1e2a55d16535d6dbf44eabd86b477ad6988d6b (by decide +kernel)) (splitAt 148 (group 6 8 13 0x57164cacbf218cc92d5e93196a744c194aa5e66896b342b90dc7836a8b3419d0c478b15dbbbe62bbe52846c4dd277d08c91697a29df89a1a3312d93ea0591e88574640f36e27892bc4a3362c8705f64c86b459b252f0e0b71198dd2e7e5f5aa62353f1c38b344c6c5cd5154f65fa33457eee7163174ae788d49ca756d12c989f15cb8b08ff8b69fea156f6bc583a3745b4fa13c5faf336cbd5311b8db6a931f8bf5ea967118e42ba3344c042639b21ad78bc1525785345d25f969ba4cb652ad2b29b4413f6517140ba26e3c2e4b35760e48becb895ea6d725796a63912cabb593c4bb249b45922d627af2af1b5311b660e8b4d549e0fff9e346683 (by decide +kernel)) (splitAt 164 (group 6 8 13 0x157111a438b8cad6b9caee9d0437a60cc06977a22d44d40b9d1bd335a29d1cd331b646bec42a4db555a1bdc6569698289596e59ad81f241849138b731ae44fc41984d1398d868ad70513bd712d17bc280ce54c695d0d735c44bbbf7aae32f34d9c646f0969b4dbad3b272e07272f456f74e56d91bdba549ab72b26ddaedb9ea045a7836a62902f97a2ad7237b3d97a60cf93276aee5a56095a08d5a2e44b7a7636dbe3344fb2d68e5b0d143bbe78f95c2bd763ed7779ca6e66b466b16b4f06e3e4ba7ab6a69d57aff6725558b919164a4a44c4a90bc16877a9fe8cc7e4dd2f4143b56b46e5ca56f63dd3e1ce15caade9b58907a37a6c314f86388d5bc09e0f6b (by decide +kernel)) (group 6 9 14 0x1d98cb93dbba56f1a6d906f0439f0506e84da9a37af123b55b936f8013064a67c4cf940ce46957c83764b36c97a3d6b592936252397325beff0e0b618241274eebb75e9317bd7b1ae58168f72d341b8edeafb5bd3e1bc7b96336564605856c374dafc08530751a67c17026eb7c6f93aface4d33d0db2c1c9267c170274a17f8e69b13c599d2b1e64f071b428c993a5623569d9ec82ad68f6f8ade9f0de3c2f42396c34db97c970de2e576f4660b5abb6689da72f920ad8b4246d9572614f0769b71f660f1c91f3255857fa62a05d9567c931f4e4e2a05894dbe5e2995b298fe9c4d0bc28acfa9a578932df5c160f5a726e903c556b1dac790c540988c1267166f5c6da230453bc9f5680da2615d4d2b11a659d29dd66f1e4315b5f9365ac4649338b37aef362a4df7c97374ade34d1cbc0980d0ae45f642689e6863b4f6446f4e12e5b0ed3743 (by decide +kernel))))))) (splitAt 112 (splitAt 79 (splitAt 81 (group 6 7 11 0x2c9f703f2453030da076e755bad2d8a1b345b658173b79695e7cf93a3c512b2ea9c6607025071b2ed76c1f4e41a6851a6c37b1db2ecc9a4d20e0abae749b8c2210f8983014af62dd642f75a05fbac9d15edcfaf86a3 (by decide +kernel)) (group 6 9 16 0xab4db91c1bc2db38f95d569b721a8d5395fe6f5fb4a45376bf990ecb25e810dbd662f4e759c1b6362de0d0da4dd4af69bdac862345b3a2d9d99b2edc88ff732b4276a4cf688e366cbf49b4b3dd4980ddbc476231e72b44ebb58b52e105a953ff9a0dd8631be561c7739247b8e7c1bba473f63e5e1ed7cbc7ee6c6d4ed3603706d8ff990c06a8a51ee0348bdbd129cf931b7e9ba4abf896a7fcc2763b279b54f14f73b90679b5d5a9d8f810d324ff54f775c8e6f6b5483352f29ad71b6a7712cbb9e1b3a92d795d76a2bf3b3d76c1dd76b5ac869b4a6893c4e9caac6b7a6696c13e217fc94a8ab6e365df246be34758bdfbae409e8f9365ed65687eea76f920fff304e2709adeb9b2fb404c6b7632cd4fc1371f1adff0cb623d2e52c7b8d7e420980fcc0b5295bb90e75794d61b90273cc7988d169b72add7f1e8b70f6dc49a4d14f9576cf86714e27f341307c1cad1ef9561e1114babe190feb06e69b762d967032fd1688ff26c17ecb0df9816e345aa7ee8aa59a479a28162384d802750d7a9ec0d6b7575c0d937dc6b9db984d32f934afaadf9d2d7005a8e4b (by decide +kernel))) (splitAt 85 (group 6 8 13 0x29267a2b5072acf2a38618a7e90da5cd32a7a9db66cec32198d03d8ba5fa88a3a1966d06e1d3275a9ee699769856b63f46c0d6982c1c9b029d702e95b9a9d168e8ac5f3e7595bcc9c4da382d8d470b1ec5d81b8d69966c29bcd43cd4d47f70956293be152bb307f6295395781b26d82d53b73850bdb992d38611ff95607c9b78a05f29df0d0db9e254f45b1d2b30c844d69b9374a9c550fc4eb73a26de06f148b826a98d114aae981609aaee705bac159539a8db98a96d61c2e37b1dce133eb9ad3c26cacb0704b86e6a36532f12c7da606045a614c2b (by decide +kernel)) (splitAt 73 (group 6 9 14 0xb95cb8c592b40f14956a333e28b31546292bcefd1dd70b19fe6c4292ad6b844ec354e6314f2996b5a2292bd4e63c525c6e65f8da3e3147758a4af5af098568dd5a52b90d18fe6db4dadea58943344a244a399a4699670665820429bffa0daae0655b8dbbd8ba4795f8bc30a5ad46e4d1c9addf5679a29de79927e93059b49a67e1dbeecb45d375da53688ed2b8aa2da6d36b5a9719f499362e19da603d79e5a459c329d96b4cb21b58bb4b1e0cdeb8d008cb155dab5f68546f694c8681609d3a3e5eea06158aa26c772b4ce05f0ecfb074527de30a69b721bc32274348bfe6a30a709173cfa6b6a578ad3edf765fa553545ac7ffe94e665b6d33d7683761b439e777a8c6b6ccf75dba7dbeecf510375acc3019e9e8a0951dd60b6eff075acab466998cff313daff706ea7a4d1ecb71b0718fe0dcdf7066e358b893cdfe74b7cdd988f8bc5c0cbf05a7795ea31618cd3a11bd2459be5c7b97bf36a33118a42b831475c66b7765e97c344e8cccc51568a2392ba30a6b17c208f36c320e698a3bd46558c6ed70815cf6b92e9da8d61b6eb86da6755da6d12f78b7c2e20d30129a2a33fe6b5873 (by decide +kernel)) (splitAt 67 (group 6 8 12 0x7e5723cb232e16f2b452cbb7198d727c50cbd3183c9c678358bf43bbd97a63c2615b289f8f4db0b47823d2d52238b275e48007f60f1d9760dc7fa65feda59b4562dd0eeb7268b58ba5b58be3db11d2ed71e09f8b06297204d7394c945b82d02e3cc47a592d5f2b4f9a10bfca1e3ff35bef64c4623de4d4f74f158fecf6812a7a45e2bb262ccc61cc96cf12f95c92548bb4c7823e3c9616e28707988f4b34e81ff865a9b2e4ee5b41059760cf8775a33 (by decide +kernel)) (group 6 9 14 0x3e62b88dce304024580c0719850b6831c9f0d16f24298cf723dc4615a25922e341268ceeb31aa70af7c3ca33d2dd506a9d688354fc309a83547fcc29c25545cbf0889ae7e1a23345b888ae3317bd609f3fe61ce26c4d14dc4d85bb8a6c07c98e1f36b0acc68b57314bae526345ab9ccc53bae537c318fedbb8ab1771bdf37314eeb15c6e0943eef8a7c361a8a274e6b5d86996c35944e9cd4614ca6df04e2b14c399e4523788d36a572be29a33626997becb1617e6b7b2ec26e5762b3c6479be5cf65dadea5ae419c7c5365eb2f628e4e10a6595bd19dd62916ecbd51aa58b617a2e1584d0a6d919a2cc3998e19c66285973e12aefb88d14d23cdcfbdea8eeb72e8b7ffb3f930c6e72618dc82683606a3e4b6d63e3ee1626dc32c2992f6cf11c7a3a5e271265f06656ef72d68d500d2cdc647bb728998c39a289f8f948f1972d7891ef09570937c6b8175a3352743 (by decide +kernel)))))) (splitAt 115 (splitAt 76 (group 6 8 14 0x1795cdd7536efbcdd28c1327c122dbac0f45a65fba51956d4c46e9e1b58bb85a55d6cbdd2baf2e0ddd4c799bbe0655bac00da79eac198d02b80d4ac06a582e4c275a97b2b17eef3185d17eac4090181384158b0502d8bf77e2d5780794e1051c96a9d229a0447b31853a268ae5f1385a532f72fc2f589b77e1745eab52a7a45fe23d6c3021572962eddf85c2eb5e873f75a56c5b2f5d6e36eb45b873b1a0dc089580c4b45a67048285353aed2391fcc744d16a9c5965f64af0da75c3695e14fb9c2602bd561b6d7a829b177af2034c0915b1763b89e60093259f2c857ead46c3bac2b24e159e47148d719ed9f0371a1dd8bb8589775bad97520e7e52a5c8f7db65247b1a15d98feb (by decide +kernel)) (splitAt 70 (group 6 9 17 0x3ae1f8762ebac731c95e94ff280af92e487ccf3f790d8bdebc14916e55f29a870e196e9b80c09e29de792bcef6a6434e805c6d968a40f71b2da5b47f6d4f11581e22b031fdf5608277b534565b0cc3680de679301b4b680f4361b4b680f798fefab0da093bc0651bc27d41504a37e9303fb02694d16fa4860b7b975c9375c3e2c5f073e67904a8c072585387ef3221ae4dc6fdf17bd63936e0417c374c582fd67cec685f85d2bc5ef4ab54fd93e6635074cc0634cb6e72284355b916dd3f4a4cb6d8d13d96d7a13fdaefb277bd6f36260350180382a9febb8dcaeb795d6f7db2daf56bbcc9def5bcd55ef22dbab1e0905b1580ee3625e2c315f391cd269f394c5e6dd54cb60374b2e1e2b95896e392d868a5790de182c9f8b45cc78bc33cfde7962ff9853c53cfd61cd2686da274953c09c727e298f0b3c82dbe15e02a69d625fd20e8b (by decide +kernel)) (splitAt 85 (group 6 9 14 0x4e93deeb8389a25ff2278520d970b3e6aac5dc2c1befba487d485ebc0148de41f10db0d73d170154cabe1d178b4571d3a1de55d2be8b718a60f8007081f94eb2dbd4d97bbd547319aa7d1a05956cb0da7c6b65c65c2c86d4f338a0598d31a43ca81c4d31829f700290035ad36598266147d585394fe40ea70ad8bae076b816dbaf537576ec5b7989709f7b3fcd23a702b1c98d8a6178225b8ea9ba44a8b56a7fac03c072918e92636e55fe5f3ccd36639b848f61582935db8e6d9733559b7a5a779970455b62c25b8f860b7421f75ab0a431daf79e42b77db0745538e66b040b138f075364ecc62c0000b074f69d3bd16b8fa9a8da9b0e133913c2ba9c36dd326cd97b0590dabaa44f62e89f6df4ba4c1739b1aa40e15d5311ac5846fa4cb6085e6cd47098beeb07969b1d989e085683eac6992897153ad54ad46e9c4f61c28518b06e3ec9d7c095a5aaa1e7b555efbed927f13c3854a6cbb25a4a0eeb5513e88a301813 (by decide +kernel)) (group 6 8 16 0x8487ea54a83cf14f068510fe9287d27e6cbb21a6dc28ea25c24868931a74b6c84fa5ae70ae968e7faf706dd76d97c951fd7c33190d7515018a7eb21bd4c86e5e74c09fab8d5da6a25439cceb1501ca4dbe5e098feb0a70962e8ada6dc62aa0eb150196d65cbcdbcd32ca8feb61caf1ec5d8ee7422dfe78ba9927552baa6c5ddee74750bd8bbbcce809b75faea7c3e53c9969781304bdf2b831549ae38b62ec7784fe493c5c7316ddadf6ff38bc5f536a60b2fdc43c5f0d87190ee954b7ef72604ee3625ba486e8de6ba7d40b16d90d73fa4a37d596dfa83dd375f0c299e633a58139273921a2db15f582c4bf583e7251829b5394ff02b9a4a839e299f0beadd71bf1fcbd902fea0bc1b8a75b1674b295614eeb052fc573d172af85331f0e8b25d3c46d4d32c0bebb3d40a6eb1a643 (by decide +kernel))))) (splitAt 118 (splitAt 76 (group 6 9 15 0x16071fef2495e44d5214d334df2f21aadc89c2e5e4354ee4e4799eef07856bea94614c8ba4e102fa4b932da45c398a8afde15c1364b261b8de57ab17e1362d8ba6754fdea30a6c36cb673b8b20996487d75b616a9772c46d94daa363c57eb2cc97118269629f02ca9e045771bcad168bb66e98bc4f140fac57ef2c88f2ba4dde09bbc7b997fe98a8b3c4913398a8d0b3031185784f563875798ee15b672b13ded80890518d3eb7278a675cfd7818a68bae4bf5e689b168b3372bc1aecbe6231da2a4387f5a8c29bd70c9ccf45abcef726d905bc1c9d0d53997c4656f5e660f6a632489e88a3cc9e4cb7e962ff0a2749e3dc6c5d62ed9363b2e2490c4637bb5da23475ae5e068bde6463d533c46cf32db4c726a38565ec3781c4d33c46cf351da8d3cbdaa55344c450d7be07fb6af93824eb72ea31a606c9b78923985bee8582b65c9243ccdded4d46b4ed7b33dd17ae063b4ef0ee25a29b4cb7acbd476580db27926d9e569ba7398cd5bf4916f1e2719ac7e2235ade9ed78b67bbd736bb7d908f8b12f5597eedf17a9f02489d8b6633c9e6ce15cf2d4d8b4da65fb2e3c4bb5eae390e4538bb5b192628c5b11a8dd234d2b (by decide +kernel)) (splitAt 85 (group 6 7 11 0x332a774a9d870a57eba5e25ef35803419aa372603c533a2a373fae974ba581b26dda696d9d46c7da42b91fb2c384c8c79d7d9858b8e6e3f563f4be5844fda186ca9764e17210c06b4cd466c7311ba731824af2cb16a365eb105306e7b9a5982b92a5795a5e73 (by decide +kernel)) (splitAt 79 (group 6 9 16 0xa9b1dc04a61827a3c7ebb51ef6ad588d36a9f9690d62709d665b164ac9d399e0990d21bd4d36b532aed26752e152e43fca2e7b2b5a96c5baca4efd1e0d3bcab6ca8858f69b6b6ca83ad8b8515d180f133ba487f5dd3052fc2a0ab7ed60b8a6371856b903aab1fb5a96892bd4e298191ca6a9e892acc7f5dc6f870b2f572cbb136e5a6d53b2eb5dc2cbb0996daa76a650bfced4c883f0a49b1fda6d53b2ee18cd4bc66cf332aa71ced40ff42b67a84ced0782304cecbbc4da6db3d40865d1cc736e9dae88f3ca35315b3ca69de65fb66965751d2ed1723cc470ae733b2eee9daa9f8ee36f459767324ded4aecbc1d8ad9e9b546536cbed1723cc46cbae36259260fa76609d973f721e97fc4e3cf113a96d90bd97a0362ca6437fba9315a8276af0e62321c93e520fd9d36c170ac950769050ad6fb4da856b792a0e39ed64ba5dafd6a372b99f435eb018d3 (by decide +kernel)) (group 6 8 15 0xea238f8cfdec378ee33184d32ba26d62ec334a7cb24d6b04b9fa72a26ec36bba55a6035da0e331dac5d5af4812b5f3824cb372358b2dfc3fadc990dfee1358b07d77f866660ea0ab5bf15cff463b5b5eac269d3b4fda4eb003950395051b85503fb627134b3fc4e55af55f8874e26967cb6ad75154e26b85af55ce9c2d4c5b62a0fd1d3e18251b86694db3b911a9f04930a7d9c1496ce53d3b0f54ef55a65a2cf3a5726030e7f9748978e6d5c052c7313c2d37b7aa6d3fb7856a971ad6ea637575b8d89fb9700249f17ab6e3eb344f1a353d2d2b (by decide +kernel))))) (group 6 9 14 0x16a1e6a1943eaf0cb9fc769a2f9350f8ae968bc66cd13e1977e4eb20a0eb24df1a65dcd331d285f4a4da89074ba3c1bc7a3f3375ea829a65869910a9a274322d66b0abdfbe4daeea9aaeebcdb578f362d46699a3de7c14ad332f78d6ea6c5a0d7133a62972eb4ac8d7d4cb39359764d96814c5287c2f2ecbd72745c0e558fd969b7f9e9878d1130ed37537c3570afa5a2857ebd17899f320ea7783fd7b369f61b8dabb4d4cbf7b262315f5ea674c6d31f029d13a1fab908f14a1e06d36af93b004c5fac55b14f27135a9ecfb9e17458160bc7950a256e9c1e2cbbebdd197a871adebc42f74a5709e5d2d7ad615c2473e9921f508deba192df7252cc14dd38762ebd79592a57a5c25150846d94ae7b703e4df1e6418be5a2b81bebc0b467cfd70a56547f66360f65d77b118289d8b09745ce738d9e3e26563bcad46c71dbf5f0b617bdd6997d5bb7b1dd4f5efebe29158378771b4184d838de8a85dcdc984d65e9978d8829b29a5efd1a05b1ed4c1609539cc1205856a920f9e5d99ab16c4b62ec0ca4ae6360b11e13018d3 (by decide +kernel)))))))))) (splitAt 97 (splitAt 100 (splitAt 130 (group 6 8 16 0xceb7c2221662f018cdb4997ddc95ef72de682db725addb96e91e50cc93cce6f776bccbb33567eaedcb3438566fe06bf962b7ade6cf325adf86412f5bb374a150dcb467804ccde9d4da3dd2e7b53d60a1fe06a8f64bd705a4d86f8cc5b3cf96c833f40cab0f9f93e5d276374f2a1705f73e51bd725ff81a54dabe5f399332ed60ad407a35a6c9657277323e81e62d7bcb3f4c2fcc81d58244afae4a07e660cff3f5f3235c162355b80d01daacd01f93b5c0da0dd986de6eab05e8648f3667ca59326acf6d730a6e93cb1fbcc8ed93da2dd8f21c1719f0658f2874ccb36962dd3cc4c8b7ae6f342ba6603500562d126c916ec9327e03285aab9e04ec78309be762b3997226f370b6499763e1569e31aceb (by decide +kernel)) (splitAt 85 (group 6 8 13 0x1ce6d26f89e0ac63fd43c2fe6e635076973d8e2685ed59b345a379a6c6b368b8dea99571d8e6b75ae1a993e4a1fccd16b9e09ab0acc69172ee83aa69904cb26e0b7cff1fe46f2afb35464b3e1c0216059a8fffbbba7950f7e78b8b5d646858fefbbb0c1381ce6ac5ec6c7aad1695f82b98adf2ec7c9c886b67c199319aea87b0dd64e87e16d58338555abd3bddec5d2ad732f19e6ced9a1fe7afb114c6af4e6832acc68de276ad9b6597562ed59a4af2a72a05a6609d64e5fb46c9cd9d5f39939b72a2d32acc9928cd2ae94db9a4ef6054d699a6c7e095332fc663 (by decide +kernel)) (splitAt 112 (group 6 6 11 0xd6146ffcd9f54fced6e5fe46f02cd2230663ebb4b9f678a40e87d0cc2d739be6e419659a586f1c6f54ed6e5810281f6819d0eeb (by decide +kernel)) (splitAt 139 (group 6 8 14 0x3a5af324ada7c2ae3b2726f8f571bd2bdade988d46ed78dea348bf17553ae45c59a4d76e678f3d1b6db4e336db3cd8b72eb7a39c6fdcfd41ba778a5a719b0d33f23754c96d575e10d13d5736137f16345a8371e25ff5aee972c16873b4b56a5cad8aae4df15ef8a0c499a7c11355dbc692bcaf064a2df469d719fa337a0b27ab7198ded5ae7c605c293785438d6f345fe5dd0fa716719323176ba732f1b26b8934cb1e6cdb (by decide +kernel)) (splitAt 148 (splitAt 76 (group 6 7 11 0xd6541449906e565514035bd39594ddefd639fa8dfbcc16ef955ac8b729e39a779f56e5ed78bb722f2b54f049a8def7bce54b04dc6dd980c16efa55ac1714e6bcf0b0668c295f859258e65e331a20b58eb7e1e55b14abd753640f05a16cdb (by decide +kernel)) (splitAt 58 (group 6 7 13 0x259384ddef23480324c2ba7b19ae972225026b9a3419aaa81f47cce17c0aa9fa3439299e0b1ad540e87e2d06e8c35c63d1cbd1b33e5d54af12270b58bc0d72346f2268cc9928df8b419c282469ebbf30679cc72ae91adcb3491755e60d026c13d5e0ceb (by decide +kernel)) (splitAt 40 (splitAt 82 (group 6 9 15 0x4acdcd3873acb6dee23f96df66ab14e38e76966f9a817bcc63a996a726b56bb86edb59bd2bd73ad9619b29a5e9b29a4ef7a633b65551a7a61bb6505b15cc3d36544c3d30ddb2c3301d9a5eb9dec3de78e31b6ab7a6aa341bb2da697ae778ced8783b654c98df674ae37a7eb533eca571bd319dce59bf0ced76559ed15401c7a33375c38a9734cb9f6b3adcb85b2f27cce6fe1bf2bd3eef4cdb699edb4abaac26873c62f4c53ddc531cd562b79e66d77cbab83be670cd56c15614f54d7c60eaf3dbe169993ccb10a61bb911c1c1dcff6c7056e0ee4685cae8d99916f46e1cd7bb8162af5cabb9ef730ef34af35ee6f4d89bcd1a7af6fd05b73bc3e8d7a6c4f4f6cb59973d95bdd9d6e5b6d09b54e9d6ef4d89fed661a4eb7af8dbfc16dcef0ecdb16a7a6c4f4f67b5b6f7199c66cbcf272f4ceb72f07629661a4eb053260b6dbeb5695aee4cd2d5dcd899ed32febb79d6e5c73158ee6a05f319555982a75bd32ac26b37c168172acc153ade9b1334b6d6672a75b97bccd64ef5eaa36e383abcc9cae9d99f2fd795c46bbddee796c7233aeef627b (by decide +kernel)) (group 6 8 13 0x540680d3aca9fe6c6ea0df46036cffcf9453f5ae382c95dbc1e99355ef71f04b36bedda48b64bb780de6c30666a69de66a47bf6093219a5b264d98cb57aab37d69825e9b1334b64c992b33b4ad795aad89c73556602d3264acde199ad5e4ab4d89ddee536b4c992b33949909599ddee524acccf69938e6e5ce57b8978bc689506db5c9b6b133582ec777325566e09327a322ddf6c95328132834f6c4c1287d9a8762783b4c9aa0c528219c7355eee992523fa0d89a6501576bb0a69983c536049fe6ce09d1a0e06927ed9f5c36d8f7283067bcfab (by decide +kernel))) (splitAt 31 (group 6 7 12 0x3455d4a9c8cd5039ec6d906eea83d192c5759a45f4c91618def35c80d8a7ecd4bd6b8e0b3552716704b1fd68d6ede0b6cce579a1e0ccd566a1e4346f18def335f6624c87cb57a1ea6c573b41b90d1260bf5ecfe62d64a632503fd7049280d879966f8d705bb36cc14e7b9a1eaba3666ca45c699b42e2c3c1993a573f6f061834d8f3bad42f0675f13 (by decide +kernel)) (splitAt 13 (splitAt 64 (group 6 8 12 0xc50edb594d2f4c676ca697a645bde6ea33f69aaa14f07621b1cc1e241bc57efb1927d6a16634cb41dad910b579a569c7385beda677247f418531534a520e152a421f0766945a2422fa0e39f5310de3a10e1374e6499c7420c29df6c92cdf02554eef4f79e9ed89c2e8323321743b78e70ae9d192df7825a74e755bb8e7c4e16d2aa2db3afa3bedaa991574f61d99d6f372cb6929d7aad89962f75a358b6e15974627b8574e8c4fe4a75eaf6219de0ee15d7468b46771cd3287d1b158532da4a75eab6285d027b2543ca6c64b604f69901a8362614f73178b6efb60360f551ad1e3eb46bb183a7951adca8d71469d3a0f1f5a35d8c676aba7f5b63dca1c93b63066c4f79af3 (by decide +kernel)) (group 6 8 12 0x135869970a858cee68b5ce55f23c9cb26db74eea6584dd3b6d2ae9c32f4f6aaeb6324e1cd7bbbd3e66c36af05acc7a6c3c1d9a504e6c6992cfb8dae671cd56c1ab3309a64c26b37c09e9a7b2566ec3de645b34ee5066376f31bb7e0ed866931bb7e0ef731cf99f5362e4a7dc56f9e0cd3919b2e634cb09ac7a177313dd2907f6f1512166e66f9e2482cb6d6fd3274d977b88ecb9dc6c9526833c53998dabd8856a4d066eb4cf14e783b4ce77828e609bd1a6b14e57d9ce4b3264b99a5d99d3b8d8cee159426bd3d1b2fe53982419a670e046bddde989eefb64a7dff29ce36910199a9df634cb75ba304d9a4cf04b0db6e8c4f783b31bb976033a595af4cd40b13def389a69321d56ec94cb9d265d99d3f65c6c736391be563bd31eba16db5b6d6edd6db6048094b6d1cd89eefb6b375bf13493a5cd6dff36da39bde674f46e5f13 (by decide +kernel))) (group 6 9 16 0x44d83c9799cedda61b2b2d3271376a36ddfe36e0ec13675b964b3b60b25e66cb6b758f4f72e3076c3a5d2f279cd336dac72bd869975599273ddca8ccc8b66934e0ee53b7b8d9aa5b7b8c1db0d86997b5df53626cb6407ce0a16350584dbdfe8ef7ba79ce8bedba58eab6cd1e0ed26d90d305def74739b6ee8f0766983cb6e8efb639b7492defc8f7ec9ce852ff9c6d1be55eba172971a319db96aa35a7fcc176ddd658dc1db2d153aefb6c365b7bfd3b4d618307b4d61df6d574f04d358783b22dceda9ba35582db6b3761ced300941eb6e72378250609b19d95609b6fca957d676ddd3826c12adc94ebbed8a6b7fecb65c6e56ee4d96461d4dadfdb3470427b9ca9fec31aa7fb2fb64b04a7fb307729d3c4d82cc6d925305e8bbdce46fb4b1ec3c1d89edd247856094bf65c6ff9cab9f2a9ce54880cd8eeba3b1b1b749b9eaa9ce36b806783b95d0e7aaa73f5a0cefb64a479c7b1d74f77b34ce74733c1d826f46f37258a7ecb65c6c676bcf89ca8ab36f8b8922ffcc1296d06b9c9a54fd1a0fab8da4b48f7b1c1a5cfc075953c5bec1480fd6a97b06b82fd6dbf5cf5566da97eb5c7a3867eb50fdcb36d1c5f6963ed69d216c3b4ddfdcfc0c7f2a17ccf326483d4ff60d643 (by decide +kernel))))))) (splitAt 76 (splitAt 184 (group 6 6 9 0x2d58f035afdcd8c28e6d9c3de98339504b1ccbc663fcc9cd40644c2055449901ac0b050511b831a27a58a6839c8f3161ad6cdb (by decide +kernel)) (splitAt 193 (group 6 7 12 0xd29798d61e3bdf6f03bab1f0b04b670b7a7ebb781f0a3983315be731dcf67869c66337c605ce62be30d446c5cd4aa2b9a72b41da8f0182ca3ac35aed778993a6c179b36c163c36a1634694af7b86d34a57d4cd21b402162b4f38dea9b1674dd24346b748d63ec86f533da1c3da1cc7d946c12adfd6c8c12f5fadfaea645b31b2ab5d5334b6d42d886762bf7dd62e1eb58fec56ade6ac49cff9b0dcb (by decide +kernel)) (splitAt 202 (group 6 7 11 0xd5fb8f096a7363fae17c779b677bf07671c038e5d58785833470806b1db6997e331827cf4a3ffc20085ee688f96bcebf0c80d605b660f65a7cc5690b6e590532cb9bacdeb5059d3466fc7293ba0cc69d716785ad86cdb (by decide +kernel)) (splitAt 178 (group 6 5 10 0xccb1d2a4ec9721d36bc6f3cbd762d970bad146c9ee761c42fd6b9704bd6db4cf827e3 (by decide +kernel)) (splitAt 160 (group 6 8 13 0x5b4ca14781bb95b95e2346b65eab6219df1759ae206a73056b81a9ddc0ad73d6beaf16cd93caea9fad4c83301acd806b3619ded734a101ecd9898adb1042b7d6d930ddaf33503a57addae35b97c3855481f08a9aa60bb154db6f84ca779cad69971d53caf13788377576ecdb7531abcc67e037dbb81fdf137533c6d66df0f133cab36f33ec02ea980d53dc0e4ce0c81acdbe1e26766c6a05d53eaf106e61d2edd9b62acdb89b67d6b8ea9e576bb05ad9b9dcabd39c8819bc7bad6b69cae334ce38583334b032f398f14202d538b8cd446036a809e1a0c268d2d73b787b7470b9ad9b78fb (by decide +kernel)) (group 6 8 14 0x6530c5d948b62a0584c26ab73a9556e74c4eabb2d5ae0b5e9916d9691ef5da6637d9b65b29ced6a77fe754ed676ab3b574ab319dba7f9dad21aacea99aad7b9ed56f46dbfcc269ad56f421cd645b72e76fb79571917db365fd6c5e097ac8b7c4dd2adcea43ab65b6cd69cc3776b5962b90c4ed696559916fd6fd6e56bcaea9cedf5a9ccc6fb7957183ef7227f5a9cc376637dbcab8e76fad4e633bdc89fd6a730dd946e76fad4e6c4ed718add3e2cbe57eb62f04bd78b165645b31ab5b5dc0cef89caab73a9154f1f784fd6c5e097adb395fad8be4553d5d5c260ffaaeea57c9ff2cdf8ac8b735daed872af5c0ad59b7eb53bfad4efb4fd6b8fab2cb5f1595c658fb566fa17e31f62acb58ecdb02b5f3bd3b5d853 (by decide +kernel))))))) (splitAt 184 (group 6 8 13 0x1eb27257bc0fa9556ae472b27223d39da0941eaf338e60cdb699e4a08d197e30510645576e6432dabc754cf7a76bb5c16c568c8fc995663f5c5d56aed59d31bcd2b5ceb9131491edefa0c8d6460302e16966b99d71cbd631db6e0dd7bfaa37fbfee54308391b36cd35464b5f16a03127c262ad78730be6569c9c78c356f32d899a71b907ec7e4bff935199a8730b9a569b1321a608e5420dc8f3385c79cd365eeed7ad116beaa4fdc42d999a5af42eeea35096923e1b8dccb32783 (by decide +kernel)) (group 6 9 14 0x2b57bd12f93b284d66fd73f5a0555bd76b69c1eabd2aaab8c57d9e0f1f61370fabcddeb1509b833ae1984dc3b6d9184db5fd57377af979b84d1aceb626d349ff6a13706e4f9489af38e639bae926ed84a83e51ac56f28d41789bf5b6dc63a24821ac926344f14de7eb48f6a4d971a0ed36de7235a29c05a47b527083c4db131c8e66849bb62e4cb827055683554bf00d63fbea7aa67d70d7cf6ac668d6cac370664f1ff0b5c1a61a64c5718d5b1309a37b2d9e64c5466dceed38cdab8670ba72a027058f96b7e0c82c56bad8c069120b85d1826d9703142f8d09a6c1e0b40a4664d5e3ec5fa69938f6eb7efc4e7e419b173520eea8f6eb763983df9a73f20cc377d5af33a76b8394eb99a45bd54c913ead96c6d82e75e1cb2ede36e1ceb7aefb65b496af76e74f5ef304bdf6953dc60f57032dd38d695f53cc813b7656666486ed9b4846f56c68eed732717de1076cb69903370dee774b5726dc7f70bfcdf277bb2c982d3219dbd3049489cf31c9e58bc6674dcb (by decide +kernel))))))))) (splitAt 102 (splitAt 76 (group 6 9 14 0x14c6b1e2becd2ae430672a67d972af143523f90dc66b7c0a45724df08705a64abed07366edfb35cba73c5c77ce970b448e4e9d9723dc31192728569034865cb8de03649162ce0bc40e4c15a6422dc66b446c1e3c22c98c91adec06fbc1685d2f8c47c598d2a4aa138033cda2b429e54163967d9b5a93988e4b0585e3953a52ae9ddd32b48fe0742c860cf5726d9743c862344967f66a1fbdc87137d8736fbf8e46734cb71af331a4781f19a9abf713cc688fc764ce6911cd7acc6c5193c654d1421e78ced4ee24ea54ce9bd0ad15a9de4bca15a25933a4de77ba965273ce66588d8ae254967db882c124df13f46936cae9224c56c654bafcaf12ae2339a134a3fe312d9f7197be3355c64cb09be3ca4e6c34192d1486749eeddaf3555966c36a1722a266a6bdcc866b7dcd429a26fbe5689cbd5b88ddae537ddd43980ee766a0a84fb37dece45ccd0600f79c161b4698fcee6963d099a6b84cf17c3250b01996c9b9f9cd9e6a373b8095a1481cb42e52e7b931e7bb44f2aedc1b8e6f56b277b8e6e8b899575506f9b444d78a67e17b5a24b3f9b42992d0ac97a54c5b2785ccd6a3a6c98249b795a738da2b6e98adae7b42495ae97aea8b3e69def15059a439e3be71b6af322bf0bb1b0d6b (by decide +kernel)) (splitAt 124 (group 6 8 13 0x13221cf035cf4abc6a6270344eb4ccd16b5773f9e64c49866f367603c13f574a64ce62364e65f66c9dab4cd17ab35e56d8e49b8e6b15bbb6c7bb44f6761d292db66f3496b9e4763326a99213b5615867852a10f04f8a12d26fd1092d78763ce74aa9b398e468e7d9fe05834db993caf568b7b92a5f3347376db95dcbdfbce4e65b1ca772cf0ce988ed3c2d646f7b1a4d62e67e1769c8c47fb4e57bcd1893eaf94b3e7b4cb9b31593f8e93ddc33ddfab074b8af1ec9f175f75d28d9d3b1b478ad33a4dcae4695f0d3260ccb7198d99a2599f79eaec326feedebe68a9aedea9ab1d0d1a2df29f9a9ce4be1aec12da985683 (by decide +kernel)) (group 6 9 14 0x12d2e2656ebb0c2b4ae7245e24eb8e7f7b9a4ebda6f3f83e1aacdf874af3992b3fe0f63f6606b97aa0933e61a5669427bb4d3f97609ec3ce74a3484cd6aaab35526daaf0c8b69a0366f421ad61bd68943b50534ae39ed7034eb9aa13e5d5d5baebcc29916390ae97c0d22d0969bddb74c3ba429a5e848e6e324edd705a648391aedc6f557268c968ded7d245ba0d2b82d3281337537a283ead324b506e32aef5fc49ae9a59f9aeab192f1731f2dc5c3f86ecd6db7d7a0e0b22c922de0f44ea46bb19a98d09cac5e4b579a243ba266fc2e06a1fe5d8f66b1cbb914e48f1670a8b4a6f962482d0b41e73a2c968d18fa5c2e566f71c0d416936fec9bdc76960159174352f06ed5d8e6b55d00d39da0dcf317d9c49f13b4fe6dbf138a1a8d792c1b4595344947e8f74c931a58e6bce6d90a3672bf263d0ace61099f355e014959ae86f5ec26f5ee4b5c1286587d5a0c8b420a50f33e26b437c735af30ccdfd906e24658f013e761a0f39fac93b729b8b98bb65d9df3b9ab7baaede26037abf2cc7935868b7c5dcded5d248bbadfa3f4e19e2f768662b26ee939afab41c1603 (by decide +kernel)))) (splitAt 130 (splitAt 92 (group 6 8 13 0x39a5b5ef72cc8ab5cff35dc9b8572932f3932e85bed43b17b7c2e284639caf34024da68922f09a64d76ad732fe3649910b5562ec783e512f3909be7b1993ae11355552ef6ff52c46e33821674fa928fea486859ab16e5964aba24ba6a9648f0499d715c29372ce8d8ab980e14bb81cebe7276897c1d668b903c9de7ddd69d79e6c5b967b58fae78596626f289332c831ada1a4dccf7ae87cb97a05ae736999937c8c7e8f019cc1b9554c1a11b699eaaa7d1eb4dc9eb3ac6b (by decide +kernel)) (splitAt 104 (group 6 7 10 0x2a9f735f16381b0575d1ed623ba0f6b3da65e2b86deee74b4d0ff044c549579f305494bbaf39acd62f1498f15e705ded67f8f3c3250b4180eb215c00281d0f72eb985aa56fdbf32f47780e4699e3cb5dbe46b533ad06c95a3de00ef82e178e42d56b1e42bdfc7f184de3b2d7bec76a44c59d0c6b (by decide +kernel)) (group 6 9 15 0x2163bbed3e6e955c2ceb1c9926f11bb5c4f2ce15afc3f020c99829662f30d535e2d104b6cb96639dafc952ccf39aadf6bb2409cb33dac7810983cd060324ab75556e24d54cf7bc6b1cab75533e0b9d3c2f172dae4066b528de144b36cbab352ccf1e20e54ef73c8e2b5ca48659a8f39aed66f25ab5cab9f37a8d5ac872cc060b899e24c72678cd33d06f925a75eb9cb3c2d2ba1c2adee5b5e13bdf1feb78910f73b9e1407f7b967d96744330da746488f3da6b9ccdd64312684c155ba8dbcd8df1c14c3765a431bcebd9b47d3712f69dbe8b13af0695ea43919aee5b6bb9930aff2eb5dba8da658d16bcdb1aa4ab6bb5578624f03631b0c96da3debdad46a372e6358cd3aeb40ce97eef4cccbe0c99fe73bff9067d9a66aaedc127b70b75921a167b58b72ce6bed53c78ace7b9ab37ba799723ae2b8c99eb99eec58a7475ced6d4e9aaff77be9bae50e74dd9ccd7bf8f6a2ce86d580ddbce6e6419973a3da925c94cf3274dd984d09bbddc9b91d63580e0b (by decide +kernel)))) (splitAt 137 (splitAt 122 (group 6 8 12 0x186897a9b8b509d8ea6d4d8acced349b867eb419cdce33761e166b639b7b6deaec7fac6b25b9dc46c179923fe2d72ee364d37c5a828bb7d973f53384d5e78cc2684df182d623310bf2c06ab2def7ae4a3febce32d72e65c6909913c5a23568e395abce6304e73dd73953dd54c6159eb9306cdcb21aabf7f0d54fbb8d69e53a59ee695a72b5cb167ab699cfab75fb32cfebcc9f37543e1ee4a2cab15ecc1f34b4d568f42333c3fc37c5b2795a2de98357b6d91b924b42c8b (by decide +kernel)) (splitAt 94 (group 6 8 14 0x3368ee78cda3b0f0fa54a2ad5245fef01cb9340715fed0bd6b81f9984d03b0fc64364e1b4550bc8c89d2e173368565cfb9dc902df180d0b3dbab50e9ce549fe4346724fb23c66abcde7b58ee4234e779b8cea507b927c4785ad7f97659f31c8835d4ed76aecb49b67badd5e0b9bbc59af7774ea9a6dda7948301da4cf2b426b5499faf9595c8dd0c460b66febe934256d6ab0f64b53bdb6f6bda68355c54af16a0e1d2c9d0f556afcb82e8b47546bf5483610b50ed590a4c536b98d1afa1ec98b331a0b9635f43e664e64e96d9f37bd7a498db21adb5369b57c3fac8ba1acdd8f87866d6bdf45cccc83355bb0c8b857e77731b494e3f343d570be767c6309a64f074aeb799e4dc9be5c122b01933 (by decide +kernel)) (splitAt 136 (splitAt 120 (group 6 8 14 0xa3556cfcc91b249febc474be112dfbc29a7364f96aa9dfc9eb83dc7a21f5590d409dc86f96b4e4f2b271610d409cf57cbba7bcc9b6abbdf08c6f174936f39fa21aa9adfad39896cd686ec3fd6579caf913ec9b6acd468ed9aba77995a1cdf4360bbcdd64ebfed9bd0277f2ba7bce568f37c156506accb98e78a0ff3f16eaca6fc2f7241f9ada7120e8b070fd543f33ac89fc58643364d3b98d92e6bacc576da87df7352a663158212cc69b146b90a9a1e5525e1ef579be2e168755a3e862c9735db6c96f9e4b6ebae6929ce8693418517990da485f85c5e2c9f426b6a6e3 (by decide +kernel)) (group 6 9 15 0x5776bd79e6aab4fcf27d4ea7eb7cd0d0f6ac26dad42e25f5225e39edf234e8db7cf6a8e613588644c85383ed36e3a2fccde39e2db6d8feb42c7682d5a4d083ff940c4c4b5582550ac26e9771c961374bb3ec99e0cf6ea569dad678fba63370bc564ce120b48f68425ba5cb9b504d9a313cb42c064b5c5149e8f635b6c8e15cf23449f975a747b3e84d32c968a8334155e7342c96de7e8fd5e469eda3ee9b330cb379bdcf9c84b2d9ae87234ad1b29ae567ff93ac9ecdec6b98268326785d4dd4fd613426a1331a07264973926e9956e937d824feb12ea6ea7eb9a641bd1ba3709aa8e486d8d59aaaae4eeced424d69c8d83c06e77820193293d5febd0d92d25bf5cd3627ab9dc4bf4de9b9cd0704aa27a137bd9c16917d559f7d4feb766b3632476da74ea273cc90db3f148db6e07fefea64db91a5cf79be655033ec86b97409cf32e42cd598ed31b6ff2efb535dac734acf3648049d0c6b (by decide +kernel))) (splitAt 143 (group 6 7 11 0xe68f47c9d2fc3c524dc524dcc6a1c9b8aee69fae2d4cb9d3395a0c99b13c1aad1e8f09b75f9bc578edfa5dfc9a90b05ba5e06d1ee982d8ac9980ff3d7a1c9bc6507d60b55569aa93735bf5cd320dfe73bfe44f26e84facd681c98aa8cfaf1764b40eaa4ce3397a0faf436c4c86c9de90bb6d43e4d7ad96f53266ecf55584c1c997f29d5d2bd501ae7d4a98b33873506f5d0c6b (by decide +kernel)) (splitAt 150 (group 6 8 15 0x14e2dce613407e704d1f2a7ced24b70fe3d135783fbc3387867b274c89e7385ae79174260b556af226d37cbacb560342eb39dff2d7d1c079921be5b2519a131aed235c7d666bc6fe4a346f8264b70a5692dc2e864b456e37b271e8e35c16d5a5663799d95ee19f2f8fd95efc7d274c54d1c89aa799c168b5ea954e16d7857a1a13eb75a3c83bd3769ce5c747f56a9a1ba94d11d054c0db3fc38ca9c17334190d3ae135af8e6a3426c773a3865bc36a56a9a73c1dee75be56e866bcdef699392ef69d249ded35eef438ce0c2bdb4323625b9595aae9cc86f964dfaca5739dbfafe1d4de56a6e3bbdf2fed73ad3aadd50ee4bdb85eb3ba6c92af85f927ae73b5bacdd5afeca17831573b9eeba5ea9abc2e8b9ac8b (by decide +kernel)) (group 6 9 14 0x339dc5275e890991754fdf8b509e0d0f21b17e042e35fe4eb8df6b56ba3176bd096c9685e0c998e7ef0ae8d1c89aae57c2a2c86d5e15c869b7ecd9779b21a6dc3365e93e1aad4d2617ea262b65aaa6dc2a3e6b366e361aab64c59916c91bc26dee166436d48fba689a2cabb4e1fd9bda70feb4e1ba16b9e3d733591ed59ad12e89a3af7bace6891480ea69ed22ca3689def8b48f79dc14cf308b71d16896be49a2401cd22de72b71954e56b8e55cf23c8f7439ae569a6b387916d59cda3d115773d42f8b648de2348868598670f2ad0bebee64339b05c339dc26a1343c899cd14e1e86f25e10b018a4e885eb295c8d8a266c9821d78a018d60905a14d36d51cde67435ab06eba11cb7ae86d33cbb2759d1645b25a992c9addb248f9e77bb44cf734d9ee584edf76fda6f5bf9e5bf46fb3dcb09c131c8df8a4dc6f7669b78e37d0c338ad4f5916f4ee77ca544b4eb81c58334891484c6b05b0de8fb8ebd705b87ba3c49ad08b864330cd16d92e77240342ed6d1532280e135a6a17832660909b831cbd7d9a8795533563ad6bc06c9ca745a6dbaebdd73c7cafccc29917dce0b (by decide +kernel))))))) (splitAt 144 (splitAt 80 (group 6 9 15 0x46f09be3c5a1363b8061a16298cb5ef5e17b55a60aa893554ad54c38eab2676a0b44ba1fe18e0b629ce4ce39d2e978a01906ce683ddcb387b05af4f6885b33a5f3c0de60ab9e4f61a1614cd3798ee1363bf8ef682da2d8b61badd26edaac5b82da631695c2dd4b161344430554bf1be68f1afebadea3751b63bbaf05f56ea9964fb168a7e2b8fb5dad73d8c491cd329971e5e13646d57e5eedabd2ba664ccc98646fb4aed32eb4fd5fbe3732ee5d2de74bb1d07cc32d8b24ad18f67f55a070c7eae433c38bcfc61348bd0d5efd94180ee7b63b16f93c1d9900b473892e9b259f77b68bc5a991ffd5664c5a6392d86859d77b6ebe17fb3ccc16bd7530c86429c71eb498650f9487372b9fe668f43fb9d33c1a45e3be0d7ae326482719325a71f76943f32d5dcecd42bc718787b8a66b5798cc993c1a7793096d3771926e7ae5d177ce97ef262552af1038e959ff45956ed2e4e5eebe17e86f330cbd03275b25cb9d3d30778b52bd26aa195e209af76cdf63ddbcce99e2dea7b5d8ef334dccbb3ff3265dcbca69967fe4d7221a4cbcdf0d29324de9bb8c72e40b76ff3c2885d17232db4a25f5a658e4ca53adc7d9abcea331df46aa9d74cdc9d16b4c8b (by decide +kernel)) (splitAt 92 (group 6 9 14 0xb9b97cd2b735a9dcd824ee6897fccd320d84d1fc234cfee74ac34cbaad899108d35b8ce171b93eff317f11a91e6bdacc9a271be6769f82ae82d0e78f96147a6c9c2ff92cf855562cd93f913fcb0ce16c946635d0d3bc6f8520ccc2675cd185c66c349f6692cf853c919b5993b1ba8addaee2c715e6fd9b2dc5bba9374679594db3c6d2251a4cf86636d76b8db54e6b939afb78eec38dbc743c7988dabb9a4b4281cfccdf85d164b4c9d6c76921c9324e1097f99512f45a6728298ad51a47d8e6be1af30cf5e192afb66c7c4f167f8adb087f8a2e6b0c9170ee6adeeb95cb331ae75da15adefb6cbb9d3be57888ea98e62bca56b6491ff8846f93223f9cd46fbb4cbb270cd532f1e566cdf6eade26a91278ed7e211fe5abf1e8ed60b457e6dccf46593cac4b41c2aa6cbc9cc8d264dab1e1ad05a33be5a1cf686b48f749aaf49eac16ff3a9c3b26a94255f672077fe6d7872386685da4cfa2e13692c396556eb6af43e86dbfc3999525cfc169c8fc663 (by decide +kernel)) (splitAt 104 (group 6 8 12 0x6b6d86b76fba35bb7ad76374ed0f2b4c7a1213e666b68b882c9b72cd1392d26c316b31aa53395ee414a3744cf8c609770a2cc37319ad86fb913a4d2adb53b1ad6a9b60970ae6f2b654a998e4b7543fd4a3f446385f3dd792656bcc19fae5224879932fbb58763f56aecff23d8bb2cff92a242f99c2a77f3aa62ba16bcfe688d4271c2f9fb285d170943e4beca1ecfb31cd66b83647c91e60b0e12c7b573be94072bb47ca501e9eea9a679215f24cf61b5f263be2d0bf76ade0cda99d70af5eb0a04e399f3858eeb3586034c967cd41bb53a2d4bc4bf0ad122db0cdcbbda8586d43e4b35a2cd7c33ef69fcd4cc7761b5dcd0539a4d53f6be4d8da9e5683 (by decide +kernel)) (splitAt 112 (group 6 6 11 0x6cb9e64e5c6fd53ee4ce1583575bee90b7c99f94ea645aeced9e666259a20e668b1bed988d1bc1bda4935dcb9da6d36c1ab92656e5685b588ec7f9bbff3c1abaa76b43c47ccf8b (by decide +kernel)) (splitAt 72 (group 6 8 13 0x1f699dab76957ebf6fbdae37db4c7dbd5c19817ddb25293a33efb633f0e4d6d4d07cce4b5713b81c9873cd72c04ed12d71f26587cd06459ab9e590ae0abcded5a205f999aea647c913e927598d12626d5e927454ccba4b3e35f2b7ead36a496c38502f7942c79c2cd5300beedf1cb34180ed2eb24dd64b9be95fb8835e679b698f427b1f176919a65b5ee7b4d9f9860472cd76e0d9264ddebda8cfb9622f5fc43376997858261357259b3bccb0c64ddd5a1acfb6a66366f96754df2534cbb57db34c83783659d4fb76faa6c4cf2544222c4b41933 (by decide +kernel)) (group 6 9 13 0x1446d9d6ba567fd5056d867fed3dda97f0cac4737aa4468964b6412d72ec3b4cb38a72ac7a5967c4db28aa463775b4f2ac68311b675be94c6980c8d7f6bda7b9cac461b76beed33ad72cf16f163b6c528aa9fb424dd176b347cdd6e2de4f09aceb54c7375aeb6f364b54b05b4df69d17b5a0d1cbe168b472f9263952da49737a678b91a64c0792344bc77fc80ef335fad2449c770023bee76dd822a639fe4cf019d3476fcbcb224c46d8d6b41933eaf932b55f732a39fb6d8e5c9f72d9cd72c7db69aa36723433d78666bc2d2696d2a604ccbf083b4a668b95b55c15b363dae49f0d33c974b7ca55e7638b75b67b4e5f699adab967f92ad699ae56db7236869d0ab6299ae09da58f237f274f72b5996f9aa14eae2e62664fcc9f34ccbee71cc56af53d8b99efb6af8ac068326769aa1cd1381be34c9974caf336779c6cebce36a1ed5fa993aa6b36d960d429c10c737f64b34cf495459f4c9973674be341916e3 (by decide +kernel))))))) (splitAt 151 (splitAt 74 (group 6 9 13 0xdcbe43945ee50f5520f865a9ee7736fb28c5de6b1aef6b53883257a14d785d0d8fc9caf89f24e4dd3cccd7660179667b50f2aee40cbb76668e0bb5e3c295f859edb3ee98b05a37fb9f82679a174301d0d038171efbb7af43aa59f4d654db3b7ecd52b2d0f3b78f2acfb9ada9832ce76854280f0a6fb4d51b715a47f549d59736665a0e76a0ebf8b71da58f07465b60bb50b382cc6bade2c031f0b58f8cd976ac6b15ab35a983c5cad4ee5dcc6c0d2a7b5cd785d0d2b548972dad5c6f12eb58287e84caa4499df406b5be0b11b6722e6a6701cb3b48de2351ae794dab1824a3459bebceff586f9464ecbf567fa7287c5a13acd9e630f06cf3015f2433a325b47d063e172a67e66b701d2edf6b430035866ce19b2cc6d0c89ad7c992511171ac5165650bc2d7982772c71edca8265e2e1e47fa3d865cd66b5763812c608f341c2d35b27e5e73 (by decide +kernel)) (splitAt 60 (splitAt 120 (group 6 8 13 0x5aad67794d1e568e4fb6a2df2ce9752c7b2e95dbe7153c5fa988c72bcb4d9795aa40becd9668431fd75b48e5df8380cc0d7acd2f78c6cef54b57ea62b48fe234d9f562315b4b6a31bb18d7467fb349fe43a1ad735da5d6cf325bae7dd8513ed1511459b3f276992ec1d4b33a91ee8bd268e9c568f91beda261d574379bc9cf69d30c946be2b579d17aa8792b167cecb54f5f8bd786fe8bd3c658a59bd683ccd1e6fea367d649badea6d3823d7434ea3865e09ebb4e467b64e5b7a9b0e53e5d72a7f0dc5a7cbb9ecf039e2dd175ec7ba4cb6e57cbbd659f773d2a74cdc9e8d7212d3ad2ba2e0b (by decide +kernel)) (group 6 9 13 0xbdb27aabdb27c27234927de46b4c92e5f5479ad3d7a9ab37db57c8d95ea05695deddda7cd067391b95a46b3ee58c7fac36e77d5fad1e2c196684e69e2f5b69f742c971bba526e16f4d1beef952c39d56cce9426f12b3f5a66c3646c79adebe8f1acc99a68fce5ed93e9c3259ffbc6b4265368f83c32379ed8a91fd78dde3c685323426c335b2763da7e46c731db0545a5763495eb85c2e4badeab91b2d63ef25ba130bc566983caa732cc66aa6b70b7999663ce9980dd9ea50ec7a1724cfc5a04b2d0fbb7802a9fe50a3cca3735ca85695bed0748c7a10d30cd347b1e95c16534f84b46f56f459a5eb25a4bc58a407bb6886b61fd63346f19a37f56abccf5409b0ce675a65086bc7da58f84d10910b91864afc2d874a57aad9f74c59ed42c076b235eb39825b4cb24ca43bf9316ef5b0c539dd6f9cf5fc5a131aea6be44356378cdeaf4491b0792d61f931bc5986586f5ebcd3877ae50f75d4d8bcae9dfd5fa6cad15aa5cd7d34abf1745e292d82677c718785a5743 (by decide +kernel))) (splitAt 46 (splitAt 132 (group 6 8 12 0xd6e7026cb3939ed8bc88ace54128704b572cce9e2d5bdf6c5fab55c2f9e3474c83734d86d5ecceb6bad1e767cf7726ad327ba1645c250f85d3afc7e2faf3da87ce50f10636cb22e59d0d0db37ef375a75ccb15a75e6ff5b2eebcb314b0f0ba1e67323c56f15dedc2e136ab9182d10c3539b63975a65933ecfb853cecba66ab2dc6f2d068b267fae1f4de5489cf3b2ce9bb335b17c10d466a33b26e9f3c7845b4c66a370e6eb549d69174366f1e73ce726788348f0a96bf51e12d4bd8bb2f93a2cf4678cceb (by decide +kernel)) (group 6 9 15 0x3d6b692d67dc1e45fa85ecb60bd523e7339cadc24b9bdd9f68461a26b8aa17c8e52870bf0b4ada99d6fb42f224270a6fce769d22f07a1325a6b4eb93bed1cda7d669d735e16959adf3d052da7d734364ec32bdda54ceb9ac8b71c4de38de334899d704e6db3ade995be0b2dbc58d684dd5d6d378795e098bc2f938270b42d66991ad3a72635b0dd6c8e3cd6972f6ba6f9f571db23566359e4ca6fa22b7eae334e9bad25a5dcabf575c85ec3826759a4e98f1cf0b4acd6c9e73ab35f53f59bfabab37da9791247b0e9a6d75b23bcda32dc8be666feaec3f65a6d1e3c56df7c24bfabcafb39acc6a0e3991743e4c9ce869f61a64684e734dfa6f4da671cdd69d33af6f7b67b99236c6d327b4e092322f92c4cb596d8cd40815c8f577b927f32acc6b7dba5d5b957f2909eafec91916c3fad869af1f594bf0b7a644d55634d42315ded96c9e36dd3ea58ef93f7b2dc2e2d047322f5413c7a1365bc7e17d6eb97fde09e2d0116b4d86c264feb85bd305a3cacaab3fadd2e322e6bac91c2fcda47a3d8f399f3 (by decide +kernel))) (splitAt 81 (group 6 8 12 0x4a0b0447e8ca78be5df6aae1635d22caf5ae168ffecbaaca69b0eacf955486fdfb9b2cb22c176e75a7955bc8b67da3aa458f39e7e354fa5a75c9caefddd9d96c367364da9fb9a6b7654f76bb72cbd39e54d003594cd999763dc6e57aae533266b486e1f45d664f87c2bb7a003b279348b86db1da983f848c8ba9a09a2abc8bc2de9ded23e4e030bbad7523fb9ded23de9e173cf55011e090bf499ad22faa45e13a9aea45e17b4d0b (by decide +kernel)) (splitAt 67 (splitAt 76 (group 6 8 17 0x1d6d7eeb6b88b705f91bdd48bfaff29cfce56e0c6a968315b647ca13f311c59259ff759ae72c88f31a241afef44917e3be57e96fe72bcaf9d395ba7ea15d4d073943dd6cbcc8d7c5cab9dd6cf19d916355aeeb65e56d12940b9d8777b967b4fd5ce9c11a2b6c92b72bde72b456d93799e789e56ce9fe7efe211bf7f16f342753656f17d76de21db678235e73799e789826f2b63b72310d8e684e59b4e5666f172bc409b55064fc5aacad73c77e2f2b645b04fdfc4d13f7c2507335ce9ce2f798eda3cd569e0fcd6578a8b44d9777b44cad42e32c5daee59b0c86a1f4a358edbeeab7585a573995fad73c5917d4c7362b54fcca17160df1922d085776d6397308cf2a316fce6688d550f2a2a88ec9f566ae734b1ee74a679cad65b1dc8bec334e15d3da62cd79ce42a06917edd48f27dd8f3511f1643 (by decide +kernel)) (group 6 8 13 0x1ad73c77a9a7cff31df431ff367427f58ed3ee5378f84a0c074a25d0f55d1aa813fcb1c6bfac76d9f9790d46e4351bd9624c57734d551e3d728373a578378f4279c3db6436f97a6db3d786dc49ea49ff6411fd6ece728893ef42e37ce7e987631da4378fcae96a6d3666b0cfef126eb73b8f82ecb444b94d42fc59a60be67c912fc7c2fbcd60b5e6437395349409f5ab39ca9ee9f2cf68f301beddaec7ca50b0ad06758e5330344b703639cf7b2e1285c0d16707cacf79ca9e7b4d9f9316e846a4ae716765a0c923dfcb951cbaa8f79e649b2f63859a108c8b (by decide +kernel))) (group 6 9 14 0x3658e849255f19ce7d211b22bb9a7ea47ca7678b50bb653243a2e19da457f638793916e8c23aaa37cafd45ba304739e6e82c2d764ee76694bf8e43432eced691685a25d557ebd26abf7a51d115164351bbe46f5aec9ae7ef46f39fa76e693aeeb0fdd6ec7227952bd6b349112d19db15972a85d564348689715deac770593d176a3dfeb767f9a9ba5d2a46eb70b3accb7a6195522ff58240609d6640cdd755ca426b30391659e22aab7e1fdf634168bb1be4c2b2c0664748055adb35d2d963cceb2db277a21b4cd55d6aaeb3b1b89ae9d960322c4b6aa756ff038f032add575bd3007a35542b919171ccd6fde45f7680f55ab9de6b489c65956f218ff5e93f52293cd703606e8cc845d548b80e72808ba2c8373cf36cdf04477cfdf04890bf091935d29deebc5f8097e3845cf70cf006b7ef43accb4499341d97f942e379ad0273955faf46b9ea0bfead217badb393fdc9c17536cf0a41916b5e53 (by decide +kernel))))))) (splitAt 81 (splitAt 179 (group 6 9 17 0x1657975cb2c39ee6b3def766a3c8be7bb3385a47b549c0726cb93e6a33ca9fe61b90e15a2b629c2d52c3776967faa4b8d46442ff9d96898a1a67fa12d75bb0cf6646d7c0d53eb38ff955e6cfaf9a2dd4c1642199add387793e13ac9ecbc530f3ad3394db7dcf2792c8b2fda16bb457f295da2bb14b9cf964cab0debad23c5203b2685ad6d35683445f986ea9b3c3719dc57448cfefbaa6ab8ffd4b0dda16499cc336aecbaad130c1e6527b84d95229eecfb2a5af556939826d370f7396be4bf523e0be53327aab4b539bf4c40a5d3a29543b3ecb247b7a73c34c960fae8c33f78f7debd8c2f2999779b1fde70985faa7b40779abc19caf791cf322c29aed6bfefbcb1f39e16859b3e5a1dc928982eb24dc8ac9c9dab0cfb30f19e8530b69a260a16df39c97ec3995757927540614a9332267dcf334ed7326899397fec8f5e54bfe3391231f95f66e2c9cf375b3d8edb656e138ac39d2e1f4b6af5db6d931e5d322f69a1623752ffa24d9c9e7bc105327c2feaea21d6dfe6ce4e4580aaed26de4f63f82655a3c781ae39391e010bfc83b4c18272b45ad33db54aba16b44e9e973997ec523f8bfe197af7dc476eac7abe4f4b15d9311873f593ea873a9b1585fac8dce63588debcdb84d821b7c9a4ff548feca983314d3301997e3 (by decide +kernel)) (splitAt 165 (group 6 8 17 0x44f776be56d72242bed086bf38e6c1fd926c9dbefd6ef6ea479f12bb99561b6efe57ad79b74e89eeed5d97579292c9c9989f6fbb022edfe73569d9eb92488c7982d39a446cd12b59cdd5604588d9f73ccd2a7b3fecf5c952b762b4e6f0d26e54dab349a7570b2a655bf375b53743ab1743b5e4ce47ea4c93e162350eab05fd6edce6359b332ce6a103b86d0ee15aa67b9b352d5c8e66df0330970ee498af53568498a721d992449926e950f6ac7b5aac3997335b1796da0c30ac8994d3e7de0b432b4e431cb6b1f479cf0b2590fb5ef9ae1b76b258a67b78f23e676ad5867473acf361c2d95a2d26dde959e619ee723aac8b42e564e6b2722d13272ffdde9e07113478648bc8d0755866981dc93b27226334af0c92df30e645f338db444c8ac943bd4d32c6b851bc93479ed919176b2c24d160368644d87e3 (by decide +kernel)) (splitAt 172 (group 6 9 15 0x1a56bb3fc946f14e9effeb41ce73ddecf6aeaba526e936cfa322b3d13a72541a25008e724dc89551305e8d6b67da4d103ce79825915bb7a4d1cfd8d0ed7c8e92871e1ed67d80c99a6d1e49c26b3fc7803d1928d66582d1bd3337ea60b22c13a7262a59f11794c66aa60fea647c2de3b3ed583e4b266d5993950009eef57b4d35b23c273993e701224d69eab5eb5c3355e1ee19a4dbdfd6e93e17e5ad7ce489ad309b14070cc1fddc89d57258256b824b24471964499cd05a45f0f09ed3a5b7fe1e3c0c857238ad0dfce579f0c8b9e76b63fa55a73c7ef396ac9b159ed6188e95094b9ce96eba0e9284d1d561cd0b2da3ff8282e73780fe93dd7a282ea99e76fba9afdec92782f9582752c791e1742cb6b66cbdafe79dae1391a15e962baac39fed0a93c2d0dd9a68f264e4076dba593b9c1f2f39ad314e524f5346bb5e84db1d84d82f5bb01997e3 (by decide +kernel)) (group 6 9 14 0x497bef21c8aed6d5af0e48d699adeee6b70f1b3c9b1789c39b332dab5d1363f11dae17b7fe2eeb76d343e469cd93f77da76b4ef39a6cfbb9cda6fd4addc134da6dd9986d5db65f67d99cdd26b4cc9e8dd5b1f9375aeeb91b685b71ff23b1fe1395018bd439d726e7352b4db9ce47dcdf9ead8ff2b8253499c9ec7f259b3f56bc728525da92c8f927cf29dbf769d6eccbe49273b99067689eaf85b3be86dfff2f82fab6ff32eb770b9de4f0bd5df685f0b437ad139c91f3315b9dccf1adf680065b9338af174bc9c1321eb61e13b5cefabcdc99825ef61ad3f1a24bfe555343bf8c939dc141a17ea6b2701d4d43ec99960966f8b15d4d7ac3691766f8a8515f733235b6ad7fe5ef0e64ce12808b91d8db2578215c539df0f4330e2164324c9e2bce4344908535c49685aaa266b67de8f73408f54ed79047fd62954bde879193314b5366ffa232ad46a9e8742c072ceab (by decide +kernel))))) (splitAt 74 (splitAt 172 (group 6 8 14 0xdccacd61962e39a5487885704906d39b2d71f164a19b4dab38f0ca1f23acfe493e14d4c89c16c70556eece2b6e69e3d53f5f6beacd70f6cd1ee14f2220e76a77c509c7c5b0e15afbcb1d07aa2b4cf62d96a1fc7ccc2b05a4d1f65e3a942d8ebcef2e5d0f6ae0b018e4cf2ae87a543e174bcc12639ebf8bc5a0704a999e3ce4f1eab85b0c2bc5bb7c8df2e87dbc6b25b85c2907fab8dfb96afb3b7b0f8ba1b2d63f1e3901c1695da8de0f552ddaca6ad70992c4983cc0499382c46edfb976e7565d00cdb7b5a18d7c5a130dac7f3724e9cf9cdcc8abb7b0e464a19ba6bdd72d5e80c7ed3f59dad8785866cfc579b1d5267b1f037cbdd3c7ccc0699dae64ade8e0046c8d5ad06d635e73 (by decide +kernel)) (splitAt 165 (group 6 8 11 0x1a7cfb9f957d0abb7e244d55ef0a716aa35d2d53c4bb79fa2dae6fc2e86c734e8a5c5a75ba50ed47cc2b49a67f8e63538cf2c7f148d7bd5ba2d2e74bd491a75d16d635bada553cbbb658f45b5cd785d0d2b1db67e9d1a04b65f1ec325e3c6b0ce9fd699897fcade35f33426193e737550da24eb367b1e87dac3685723c501edae769d11a136aff2c936aa5cd8644c3257dd17bc295f5cc96d9fa7622a0cbb7a085b0f0b91b69f91a5ce46ed677da99fe28635e73 (by decide +kernel)) (group 6 9 16 0x1f9349d649a2c33b7b2d0afc5dac53325de6f5674435864a90a6fc2e86c78c8ff57247f96f55a0d547feb962e950e3ffabfc7ccc96f6659b564a35d9bafa9a2d79b54162371421fdd5e6b659a8ffcc6aa8feeab55b2e5609d58e835e65ccd53b9ac2ab7a21ad4ba1a87c2daec7d2a165cf59e304c79936e7f65cd439b574301d0d956ae87e61d6e94394de3dab3e63901f65cbdd734af05b9d70a37d16391a01c17035b225e680fcce52e5e5695711d99e0cde2376b19b459b3d505a03f1a0dc65963c734df8bc5ad40315bd5ccf63d46c17167796ac6b0cd370087a582ea35ab9af0ba1a57b9a01b74597c79903342c96facbdeb9a2f8b1ac1ccdde996ae25d6b1af99a130c9f39baaaad8c368561b50ebcdae47ab478cd0af74d7b92b4d916fb25d67eb04d878588d5bc16d1ec741ae66902d733ecccda2e16dd7a22efacf1827e4bcc063352f91bb59df6a591cdf035a95d0e940635e73 (by decide +kernel)))) (splitAt 67 (splitAt 172 (splitAt 86 (group 6 8 15 0x7a9a6cea3703784c3348e6464cc524de4e7374669eae979314680ccb39b2721ba3a9b97b6d26ecffeaccb15dcd3d522dab54e13ccf46bf77c927c6cfaf9d2d0eecffaae1609abeae1409fa99febd7f33a9a04c16851a44999e39919339a7ea4cf534c826649b4c90d11be449c12b39ced7aa441de8730af176c4ea690deae8ff5e660e77fa04f9d082b6192c8d1bc01962961c0d26e997cd383bb2ed5ab9193376739d56af9cc86c1126fd58f348b3edaa5ba7cba9bdb499d8f6b19a4dfaf94edf9cce6c1603c5a0961a9e87ea40e4cc2b3acf69069563a9354258e44d0b758201e9489f8e539df1618d6e9851be09baa714b6a4ae87ab6df5aea90e7e7b6eb1e7347c8e1a1619b3e81cd1f059edb6f9aaf3618b331b779ed1670b50b62c8b (by decide +kernel)) (group 6 9 14 0x534b3ef9899c25e70947cf4270993df3e5b8f539cc499af3744b564967fd9d8e99227cdbe33fc8be677592776801df4306f37e3916bce0b9cfe42b3bc9bce4ef76213e9a07a1927ce7362bacce48bba6bcd737505cf24484cfb8544c17e335ba5ae7eebc9cd0b2ca9f33954bc5699e844cf3307916d582d1c4e35cedc6e6a65f26e997ca8cfba1a24fb8903691e8765ee4d5a84943c874311a4d24ad3cefcfaf72ecfff50a2196d12705ae44b888295cafdd28641d3da6495bb7a0f4d14bd1c1faf7b22670453483e0287bcdc6c3e2cf2779644eece859e6a0922c12490a22ec64bc53349ffc7c8c26bb7fc927ceb226336411765b0d1ca7c91d397782df2c211d2a1049d8e322415c0a491663fb465459bf3a1e2cffcbf111be50be7049d9635e678e89bae0961a1e1cff24dc168785af3fcd1cfbb043ed6158635ccd7be66f1ec3026f9d54669906e72246268bb32676a2de7285ea82586e4c8b6afeb (by decide +kernel))) (splitAt 76 (group 6 7 13 0x59a65507693624bdf046261b466a574dea9e365d48737d4c1699216d33cc11546f35227c4f5b0df2877cf1e3b5ef4188d399a971548b55c2e06b577cfd6899a533e2dc78d971cefde6ac7419aa1d8ebcdf989305ac567888515fca99ec5dd66946643 (by decide +kernel)) (group 6 9 15 0x25493fb4e70a4bcd26bccd09baf1e99b4c49e6ed54ce40d417aa497ad064ce551b18df6a83356afebc6d3f534f9ae78f29b6aace9699f05c2b419337c927c72a2432feba9ae0769f384a1e13778871c5933d56bcfba1346304feb20daa9f773bed426ebc792f5f0b05c2b4193325ee44d1ace6d5e83356afeb62734ea6fada7dc6aa4bc58ed426aa25f39d17035cf9c1cc264b966b9a66873f164ae7a57bf5776e17a3eae542b4193311ab91272b49654cfd56bd1993395f19b341f8db3d78d423fadd99260f0cdaeebe17ef219ed0c9a4f69137aed77dc04872ab6192c2933ae76309a2721a43659959cd1267360b8ae7339a3efbe4324f531add78f0dbc7e563b417eb126099652de2e0b61d964360979c249ba284f8f1db679ad11c0df27189339b4b63b4642a5705f3329bd5ccbf2c9c92932466b9dc8990de4e73ccdce494992391a35e06c9376ddf571e7209f3f5ab3d1a59b6df5e4ded587d6b963f399a70313782f6b24a3726eb953cc6bf342c2b419d7bb776eabd35e23460f40d7d97558cd63af20f41bb505d62279e2d39b44835af6ab98261cfc64983e96e0fdce194e68342c8b (by decide +kernel)))) (splitAt 120 (group 6 8 11 0x376d6ea57a552e50dee5164b5c67cd0b0cdcebee33580feed7f43486f57a21af54e98765daaf3f19ac9ccbf94ec9e5059ebcba7ab64216bbddbdcf99f6446df721b4100feed77bb7b9f65553bad0d6c964052db6435a9d96198205179b0e7992554bf7b5e8a2ba1ee9baeb7ae338196afa383d26f5e27f94d571fd9aaf341d961b428f6fd31a9563a0d6b0cad70e22d3633ef542b9f77a6acc6ca93efc6cde82f9f9754fdfbb43ba5614d7434c6d16832fdd2ad65588eab (by decide +kernel)) (group 6 9 15 0xf55591a4cf43d74515c9d07cdd249aacb33cce6e832fc30cd69f31687726619e6e95fa9cdb3e2bf5e667b49bd730ae9982da53e2d762e46951c4130dac0d62bb3da87984dabe795cc96831c9509e3641dd8fc9ae6d4958cd3db678f30daf575c36d56791159b2d861cf76cf7052af6465d73267acd72b5d8f14d2b55cee952f2620e09e2fdcf804f53a4661ccf6929975cd59fa8775e1652f450b9f3e6673509159ed5c9975ce99f16734e6c56c2cf35bcdccf553eec2cf42d8b559ee544bbb4999975ced60b93746fc90562f3940ecd73fde864cccb39ac10b6ae47f943ca69f3ebec9f2b2c3ce629ea0dad78e5077182bc1b67b3fe7be2996c32678b37d1f47466fa3b0eb28cd6d5ae4cf6a39b27aaf16af0c996c341a5785aa937fac521a65b9c953a5fbc988335bf7cd36276b9c439ad261577af35bc3a2e0b35b73557aba2feb7664b432f7a0eb6be49bd1705caa0a3feb21a819ff24ce675daa1182542a5e1933d2fb9d9531da4dd08f782deeeb49588e170fa3d12bdef2670b87b0d06a943daf1c80cf7f8cfbbad6b39d0c6b (by decide +kernel)))))))))))) (splitAt 98 (splitAt 101 (splitAt 111 (group 6 6 9 0x6666f0385eab48e17d05af880bd652fe3f127cd5a381e344af4b6e72b8c17a599ca301781785a6f55e30188d24ede632bdd6cd3e8c00645cb3 (by decide +kernel)) (splitAt 127 (group 6 8 14 0xbcf9dce20efa223f12c85eeb509a8dc5b4cc8b726037da49427b788d052ba19cd4bf4b51badc0e05e16a13f1a64f1857ea737d9e4df6f0927c3376953bfa654c9688d92dc6491211de71cbd299b7327e4cc60913cdeafeb45933a9e9d7a3b1db9aed041be6942b95c97990ef63fbee33436873dac327c12629abce8035ad09b36ed68ea375b856071da1dfd6b98a4064ce93952dd36e93a27db4dc08b5b5916235c6ed78481e19ad6e376bfac33bad09b969b469132351a85c4691644c0b468f37cb336e1792cb6a509355d4f7c8e41c7260379a0a330e13324de5c991703 (by decide +kernel)) (splitAt 135 (group 6 7 12 0x19b72959d3fd6ad6c4ed6e7e7c0db558d43355ba7cdecd846562af95ad168f4dc0e8b75ea96f4670cf128dc9b90f99b6509a28b0782725b591198fd337d0dc38d1199372221f2da2f136a9e1c18343195cb3b553ecf83af3c4a5373 (by decide +kernel)) (splitAt 143 (group 6 7 14 0x35b291ee8c02ec37c6030729e08be546f23479933a5f38100e8435b8b58637c5bacc0645bcdc7064cf0b779a39df55c70381719ac9e3a9605c79a25920302f94f96c7e79826dcdc9aad03817e52668d9afc9b1de1d6b4660da9331e6f35b99f344c1719ae574f951ba6da9fc133a69425acd9094ccc9829670656625b88d9ef29c660739a079ad798b3 (by decide +kernel)) (splitAt 151 (group 6 8 13 0xd923d1597d3040322e59b648f426895bfd68fc58ed22d26e3482dfb5d26138cfcb026d9055a02f35ea91fa4d1606c275bcd607026e4fc8196e6b409d270f4901933466ca27c1ebcc2c9f6f9caebc49b95c4b2ccf719a43f160205fcbea6e763cf69a23df19c266f96f94d49d977bd1e4f79596e09338491ef5265b52fb4f932df926dcc98f319b8dd3c9bd2d19a73519a9396794f2b448640e47f33051bd6579fad4665789d3df3b5e1c04d64cf1685f99d6ef7d0c0e04d13b7805bee909c33 (by decide +kernel)) (group 6 9 14 0x1ab247c9664bc33b9df26d44f81fa89f04f299ad4a6e6f34d6c8d13030b8568a14d06e17e906003003b6b7e97d34571a288d14987cd19cf3959ee2c06fe5c66bdfc9f6f3cfa66b459c24f9987cb704b8e6690034d3689e6b619b700b75b179377c80e933dd96d5b955cf219c90f9c0edf60b598ab4099bb4d44a53ee664d96c717fefbb2893f5c2cd6917e48930956e53c1a33c269b7bb88ec81cf9ddd1982d449d7ee6cdc0b9e75963e3ede5679e2fcfe9f2c5feb6798138e54c9c13e4a8d025ee2cc9c36d4ff13e9c1fd3ca68cf09eaa5755acb25f866664f26d50f7cc8323bdd9a4039739a94fb9f264fca3339276b4b3acea7a59fd601f7bf1e48d13aa7ceb27dc2803ee6fb48f049981ecce79baa26cbcb7cae25bae575262afcfae64159ef8816e336704eff66b52bd689c0b570936c97a48cf09dedb5d7380a57c25339bc5f0999b2fadd31a35b15d4ee49a6d5da23f31caa972cdf366f88f128cc483688fe4f06cbcb302e79a0da5153bd2facfb39e7d332d96418ef3cc081f1b8e09dbef2b (by decide +kernel))))))) (splitAt 102 (splitAt 91 (group 6 7 11 0x306b4d2a737a347da82dcfca9990cfc6ebb0c99f560b8733c969d751a6793347ca8b22dc70a23456e165c15b87db33ae6af580f145be7b672aa7c9f297210f13195324f9c46c3a1f28a966c2b8ad33e38deeb15b591ed88c39a2b97450a78996457261cc4fd943cc7c38526eb34140675e87858e6cbf5e83789a9e27cafeb (by decide +kernel)) (group 6 9 15 0x53ae597af00dfcb673268d1d86d952f09a5a1adfeba590fd74f318add68b7af7169f2c223149d6d23db31bf1f3f48c62aa76cb00e74a4746743267359a74fa14b6dc46d8ccb8d3e46fd2e94c91bd2e57432666934d1ed36ebf51864ce08d3a5a8d03a8d267236e865f3254f0f61d0cab92cd20ad79f30da6a471147ae6191acb2276afebc44ffbe184ebc976dd7bf3274c6b8c881e779f1d0d86dccd60bcf05e2e192f168f6cd0d6a67cd06e664fba2ad49b0ef2a4f5ca93ec664d18490c0685763e2b927235772ae0c21d297706e4c11f168a2720b5d2e2b9304af72f7ce972b92e867b5cf26e2cd58af629eaf02149932ac17bbea5cf062b91ea6b83cd0b31a131c8e54b522274be94f41bf7a0de2d49e5749e3dfbb654b34834384c1f95f58b38a74a350926f951b8a4e978f6339bc7b38552bdea9ead4ba1faf5e2b66b6be1255db943d2e16a9252cf5953d86b588f1ebfd68f2658d8f29ebf4ad6937ebe0ac76c327e91ac56837ccc98b0cd6e2c30a6736946bcaed20457b1f0ba1c96734a68ed0ae13f9faec6c345286bbaed374734fb88a3ad66a4cd2cc6cfb (by decide +kernel))) (splitAt 103 (splitAt 114 (group 6 7 11 0x2dac7a5ba4ac28fb42fbcdd04d11d0d2f1db447da23266058ab9cf2f406f0931eae9117a605d0cf26055e98e64e05d1d2ba545ebd1645c4deaecb4582da24e699c564ccab153bd8e44e7b5b493ad8f43c1ac7960562a17bed12c565bf2af311c1603 (by decide +kernel)) (splitAt 128 (group 6 6 9 0x23a40a136593cd2d423a51abadb9b6d2bdb689c0b3480fc659a6ec9a6e85c0b8bc04cf327b56a48d423c5a399ae099e4c26d30f4cab6480c8b (by decide +kernel)) (splitAt 135 (group 6 8 11 0x7213449f85fb2b6ce5315aa783877e7e7c48b38a78a2c319cd614713e06c1def8a6837fb90e13d148a29b93456aedc3e789ac8966059d2aad09afceff7595e7ca4de057314bdff78072ca9dd65b6472b9556c745abc58f7cf2b9b6d05a34fdce6fa4f9d7381ca49b9e6b855e06e5d0fd34a47b9e0b7cf83fadabc40f6a45ce6d6b1c8b1eda2dbbff9af3c57da94448fed4fabc58f5c265b9f3048f813ccc623 (by decide +kernel)) (group 6 9 15 0x1ad7535e3fc48c86cb722643706c3a516e87e2dc1ac3f180f94cbfa70fccdd7e8030c8bc5a6b4cbe0c8f21b8775478ff5916c3c71fa78e57b9d8825ac05980ec76734d3a5ea8d116b5eab549e0c5bca4d2f5a260f829988feb29a3b48f61a1385b178d42ad23b9d30c0608215a3f59cd33ccda27510fc47a5a4da2e224b02c56cf4da4dc0b4dbe3739cd3399305ac95a296e37ef12d36b9e61298a8162cd12d7dab01ae3247c8eb3f7c5334b2b0c0623d27883e785f173b32da6df3b8cd357f2801cad752fc62325a07d3d923541abeb1670b7c193b1de571952e47b1d1264f16ae96964ba21e4aa06dd00c4bc5ba7e1e6b81a23549e5306c534c8918f75fd60379bd0bbd32c719b15f999924b42659b35ac7a591ee50beab1ecff5e0f958fa5ef6b1e468b15e72ece2b0190dc3baa9347ef45bf7c733264345bb5779e6645f0cf227a24f39412c074a89a26558347bbe49d5a88f8a735e2d6ef77b295f25a13be689cae3916715d95c690ec460c1c172eb2837c29361dd615b93a54206d425338490de2c42b61a1246f35ef425adb3d1c1bb0c89e2e7848e46935e966bb5fdbd9d16f1ecec3faf16b042783c4e3833dbf5cb6c570301853 (by decide +kernel))))) (splitAt 105 (group 6 9 14 0x36a9e62726273438adb2a06b9cf1eb4c30436c0e97c7690bcd2a7cac8bb1b1781c886a946b2b2cc5319f7a81bd19dad1eb8c0b2a77bc6b0e64ce6ba546f979374546e2ae7c3c898f4ae71ac0b0daf5fd68b98d13ddecf0dc0b32655c970923eae9e179f72da077ae867362b39b0a2c23c96976a07c4a5743ae6ea5b7880f43150ad8604c1cbecf11aa4fd3044344a266b042b53d644691f37813166639da15a7d2d26f05d25140724a3e7cc2bd3e33f598c36932268ad17b8dbd6676f82c07438afd22dc8f478c98c126ef9d3c0989f65d735c89ea02fcbe1309b2c8f9ae93420b8c8ad13e878877fad122dd127cc2b31b0ee6b02a0be68cec5d7337c305cc6a4fd28de891439ac54321b2c515f25993967aa47ba80fd2e781c161864a2fbcd6e4f974f0a66926fa537e255d270fa780c39de6112c0f0159bbcab4ac159b8023cce091ea744f9cef82e59a25124701ad79902e0ab92ae2971dcef1726b9fa60301a40c0365c9e170645e9615f33 (by decide +kernel)) (splitAt 106 (splitAt 120 (group 6 8 13 0x2f2eb44e59084cc739c74b1383a7ad10f1325125dd4257ade47c506f75c3a4070509c9659b05cf27f0dc99ad1ef9adfe737c25591c19ee4b5478bb79f335b71f85d27034b37c1c663c52bdf701992cf95775873c513af7ada0a25cd6799656d9afabdcd141695b65ab9cd9ac54f3834808c19d24459745a980d28fa1048a9909af6bc5a9d20deeb74ad7ea5c35a49b46cbb50d6953dae6bead95d8d5c862070502cc7899ea24bd5a52ef9376bd2735b8d16bdea6f0511cb5af12c0b755cc1d4b102b606af8c4b018e4bfe943efb7b64fbad355a0362f4bf2d169dffb7144f2cf72a5d16807390d46630515be5cd7a9ebc8025a99de0a035af183b2c1f07fb4cfe755a04e4749a4e33862edc67f332c03d2c2b (by decide +kernel)) (group 6 9 16 0x1b2901ad4ef2601b9972c2eef5b2c37f02b47903c714abf9c44b32ca8cc70cd7296ae2a54f958886b58560775bb902607068f7ab5f6635ee68600015a577946e37be406f7a50a40ec1c7ea34f912f3583eac99e26b837ca1fe089b2f9c6b470e8c92d0d695a379467877c8d64ce0bf53e0ac1cef0ae15d6d2cfb3607c919cdb61cdb6093455bc2b3533829cdf2e6b41b25c96c5775ed78314c7773926cef912687d16293e6497be39432262946e5933c94f75db34b5e7c9393d499f52672a77996715c0e156f0be156fba0a6fb40f0dac92a665f96c58a8a900bd6b64f04abacab01a13b5f3ef307b51ad19b2756e36735eb3e679c7cb14a33d57279715c6e94f56a839c53ed459eefb7c7e5c6778a535cc1e1915fd30ac068a5198289c2b63d1910b4a9c0deb0182a3701b359abad6ac08004b25be7dad03a33c8dbe516e6f3568d7b1709b4f857d523a3342d76a92ceb4ae5276b027ecef255ef30cdd287a93da66a6b0cc96a1f15ad2ad84ad37c956ef28def9d276b026ab4ab99ec780d4b159286e2b0ddcbbca161c81e0f4b (by decide +kernel))) (splitAt 91 (splitAt 92 (group 6 8 12 0x393aec00e3344bcd60cf304e499dab03f6d33917ca6b0445ab01b93e1bad2272ed68b2dc8b9ae0ec614cd48e6a5431e254b4eff0f9f2c0727759e60e89608be3063db45526a039170c461ce3345c15c68b4e6b029a34cab635a2d45a609368b4ab6458e6e301e535f9bed83a96271618766c34db8b739a4325b40c624f2b55b75ca6dd0d6b7f63e1e1c2beac1e47a6443755c7e7360e9e0e59820fd2d9a3d594dc1d1739c38b714b9e2dfc533e516e0319b179564cf0b (by decide +kernel)) (splitAt 80 (group 6 8 12 0x5640f6bd0997c62b2a5cc96b2f64c791b659531906ed3655e299e2be3b9c0a55fc3931db29a1b1e64d3249995a9e2f9eeb8d6d69924fca973d5becc222d29eaf6ba188d2bdcfaedf1cf13be5996d6ae4b5c6c3653231e8873c6e7190a6b5fc4234ae8b22e33cb71f1608e09a91211a2302c92948d378bf0b2ac99e2658ca4763da98adf3e6bc1afde4f8c9536f714a87f1643a5b192a66312c147bb17ea4c30dc687e66f3871a3921654dd6e1c682cd4b34e1dce4b65825e2e71cd5e47b112bfde1edf9ead1a0ccb22bdcd0e99c90e6d68f57c0c26b5016d4fd409c93c72c4603 (by decide +kernel)) (group 6 9 15 0xa1b437cbc213f174419a2651911146a6034a3fa912ca9ced06fe7cb39ac36de4abd4b174be7e17170db2cc46035ab97353479f0937a9bafb5cd74a220989d22523e58168894ad172455933eae140f8746ce0b24e599592dc381f880fcb74cd1adf79bcce7b4461ce944e8b66b6ae079cdb6ecac301ced1aa3d8bf2e66c51ab90b0279acac8b719a4d2f78737db448bcafc2c5255e54872336897ca9489e0c3185ca515cb967c498ad73f0bb672901a14c2326a799326bdc9936fb622a62a55e599733a68b793ca288c39df3b1a41f2e70d1cadeb0182893ec96e6d45b7c18fe6d2e6d4ece230672b73406692eea9b1e108ff2071a9acc60e37ccd2f5c39e2dcd53d0b03e1625b0ff2078d0564e342a57b161649b478f1ac22e649b389f8fa6f6ae9a2c6bc5c2c1714c7e5d86d1ec7b961902e47b5b24ebb2409b2b93170a37f8f12ae21ab01a5743 (by decide +kernel)))) (splitAt 94 (splitAt 111 (group 6 8 12 0x21245f0b942fb4fd0a282f920a65e13e434d8fec92df67e37cea58b02783d2f722a5cf5227b8d7051b7ad4b1f83d2c1516909af1caf13e2831857882ca9d7c2d99f1454e171c18138e970fe4e4e0b01ca45bba496a4dcaf0fe38a70a0702f298c89685e4d13c26e56fdd86993e5167e331fd64370ea78122d0bd8b21a27c5745b35e932fdf958b39daf7b132406234480bf2f7395340c1649b6f3785696435ce17fefcbc46873ef8a6cb874c9f3fbf0ba5d4bdff4c07cb230f72d4efa69961b41c4d8e6d56fde0043f71b71b2962ea4c3dc8dc4f9960d4eca364b6ebd17b598c8b (by decide +kernel)) (splitAt 131 (group 6 8 12 0x18aa2ce2745a058b2126dd4e89abcaf36fe3e4a4df1e3331b1745acbe5d2d838b2cff4d8c478a2dc4d8d319e936663cac46c57e5c5667b4027ef6335a6392cd688459391302330cb67871462ef22344e85d92c5bf3666c913f8d13bf344877b4fb2a725a5ffcbfc6846344c2adbdd63b2b166a4c46cf744a5744d17a005a1623489848cce69b7a2f419b8262b021568927fb9e19adb63fc1996c92ad1285b1643 (by decide +kernel)) (group 6 9 16 0x468b752e4342f15bea65b71a5dd47a588c1dbc968560957d2f0886e344ed90232d500c5d4655a33de060e1e2b54827fd35085c254e73686490262ccc6237cff48b3f4ce44b8c8f272ca84e0795cafdedcc46599ce9216433551f5e135fe789bb9aa2e3639f35fee51b820da49f3c0c1c4d18f9aff301e9649a495627450bcf988db5ca0e62cfeb4522e0394d40631b24a883c650bfe684cc70929a51f3107d2cfb8cdfbd46d33c2f8793389b7dcb82b49be2b44ee368b487d7dbe0b851bb1ef580e8715c2279ce9e2712e329342fd3c46a4d11ee844364e02ef148612270e0d0bc97ca47fbd6bf5ecc1e2bf5c004c97afdc5827a27ca475af4bb1d2d16452128bf7d8e3235e01cdabdfbed078a3d2c470a05caf7af2a4b42b72dd3a78d321d0e14090c2659564951579ad9e70335a7369254f1449f9fd350859cd2481316663ae68f245be5689c253e72ecc866b48febdc4cdfad1369d9380e6fe502e3df97c795856a4f135ae7caf9285fafe4a1771c965b48fc085fe96bb1e245c032e1743050ef67fbf1c2c55e92231641631d93d9d12bf0ba1e2fdc4622cfef15b67c489e150f1544287f8fa603e4e1111f30acc6c3 (by decide +kernel)))) (splitAt 112 (splitAt 131 (group 6 7 12 0x16b516e9fab6dacc353be3d2b62fb303a6779c621ea342b91d0fb19904d61e0df275ed3b448b1cd46e6639c1ef215d0b152aec6cb15c2ba1e192ac87dcdf257a53eca1ec3227cb434f9e91a6e0e5f658ef4995f2a1e470cc96e4c8b (by decide +kernel)) (splitAt 136 (group 6 7 11 0xed4aac9de0706c60c11660e01e604e134787afe2e4ef97bc898ac173be2f01957d9a3d7787afa3c5324383c02723b5b47e3ee3b1591384c2448a4c868a40875d8f06d923c90919c06e97bdba44a769dbcdbeed6e1fb9d576b70e75a931dbab7785e59b06164eba180d0bcccf086801661b6fbadfc400abc5bcdc53364e0342c8b (by decide +kernel)) (group 6 9 13 0xd982d48f3840bc254ea4c6bb5484c9cf6a53b670ccabcd60c301b6f23b10425e50245ba972c81d6ffa4c9501b824cf8b11fe412b5a83183490af0b823ddc98277b1faa3cd2bbae868a5b60e15d3711b347dc96ff7ba027232232672ec9c9d70325a85be6734c827964cc060986af0195e09d1a478201ca613e581e4685ba92d2a705abb5eab0f5cdfe0c61add8e06632db0739bace2c543bd8ddbcb6857033ee9902723d543e1371fd640c89acd43cb3e334eb19a4cc969de5df5980e8715ea61335a9759a2759a27f2da62c15b75896db4864b75254c404a3fa9918972454ef305f2de4063ce32499af810b2198c57cffa3da2721b5789df98b3526312f154e6784af7a66a6735fbc47178321c2979af97a946725d8f14cfeb7585febd992ece298d4763353386d0a4295dd6158298f5baf6b9191193258a5c2ae37f3bcc8969de17a535180d72273ca64fbcf046e5966cf139276fb23e703f57ee2cc9a2c8a70b447eb75b6d21a8f8ba1d73 (by decide +kernel)))) (splitAt 115 (group 6 8 12 0x7ed13cde41afb54a79f1df3274e6f1af13840e51c92476acf9ca9f77ad57be54f9d9773416cbc4d0eb9f2da95e0589dabe5ada34a1458d7f592d25bc505c2470caa64623e3e87aa0789d121e96e9acc34762e8b874f8e4d635a561923f1f69dc0e2cf25c1f494cf1c4b07f5a3042a8e1a7170bc592d66bde27e2c199664e444cdb7756a77c31ac4e091385384c131db5dc1449e0de3f1e479205b75c8cab519e70f02e86c3 (by decide +kernel)) (splitAt 118 (group 6 9 16 0x353146bfd217a2787e90bdd45685651bd491e15c34a66362e29b3f5295cc9098acabc66287998ed2676a6a48fd2918f1ab8662b0961fa5af8a21a47b0ec9c26efb3d53e54a0982b3195312e13e9b27e9f9a1595364ced84fd384b0d2981c06931abc24a9b9fab35fe9aac34a77422f86296165fd21454c4be5d3c69a938c8f7e5d3e2b33d6d93d823cc9a2d151609fa7fd48d104598f36ac86f281c2ffa1da4574f864361207b8df2915d312d879586de56380c2fd49f763ccb8ed0bcfb8edaa6d9b1db1ab6045a2582971dbb5659cdda0a03d291663faf96cf5de152bc644ba1a348ca5372f962b31d6dd4a5323cc9c26868ce0e2578a1b58b22e158fd54678385b6eab6a980dabd2c868973f2fa84dc198ae7ea8b992be4645993d2e4bbda9786ddcbcdf6767d0a74dd2bd2ed5e6b0ed6b897eb345cfdbf72a379a25a5f4cf8bec8a95e1483857a79f784c27abde7ceb8fdaf15cf0efa5a568a338829872301beba5d71d6a5eeb77b9de73759bd6e5dad9ae77850c749859067c5b0c0743 (by decide +kernel)) (splitAt 85 (group 6 8 12 0x525dc0e2346f03c16e9aeee9c399311a2340635e96e34c8352a340b938e0e1794c3718abd0098e020b34f5e2b35e97234e917c1d140694a94678ecbd0c60d02f0b61d0cab0513e9305e2ca4cf467d5c3e4a37bbd2545568ce14a9bca8669d785c1a333276cd46b572a39f17ab1bf95439d86a4df2f34af81ce4151b8d75c12e55d440d79b61841f3619302ec749f3f2a9337f9f8b85b8dd4a84a0b31d289ff2a78055a54e58107caf31030b05600786d5eb81635a33a1933 (by decide +kernel)) (group 6 9 14 0xf489c107ef21d831bad83a2e1789faf0780fd259facc63b47be14e407438ac16b305f5729b0515e1f434fbb4d4afd4c8b45bf7be7b99960cc994dda09e0f85a6053c721956ebf7e910daa6a08e8cfd207fa4070a078afac59b8d8bef90bdf80498f31adb255dfa0154f97a9e0dfaba6d983d1691e03eb21b71b1da55f6a7d5d3e182edc49f7f109643493b75deb1bf0ad6bde03a1b0e1c6feab5a97f4b552686f97afc3d3436ae592a6a4c470a97a381d0fb4bd77262ed234d44590d1234a5e9235b40a59f127eba582c02ba1dd62b68e1966e008f51a278fcb4d995fd68951a47924a3694d137415a74c4bf5a1fad17a598e76d079a59a67a5ee51b91f12a4ccbd272fa4b8f6853890ade9663c1bad24f95739c977caf28af5359a4956f49b0c06a92ae4156f9e64d538896c322eb2a714c6469c931317c9256e96b4a2c7795aad8bc7bf9659005981acdef0e6e37cf023db1789c79a2d126d56da1a590d198d64ce6b (by decide +kernel))))))))))))) (splitAt 100 (splitAt 102 (splitAt 131 (group 6 9 16 0x86b375e3f7d56bd0f8dd56d524d666bcd4b6521d8ba53ba91e9b3731aa4aadf9ce729694bf2e738b0f45ed1ce335099ebd8be540d367e9d3a937e6cce97182f69ce4a8393679b4d8fcda6e9d26c165421d817cb21eb84d1ce3309be309b3cea775b6b6b3fe79e33959ffe3aacd59f3a679c0dc67b967ff8d99eae1337da6a588f10cfe7ab83ec35693526ab7f2ee9f2f558feea7a6dd29be596d115619ea83f960fb1f778662374f53fa57ae3fbb5b8c5a11dcd49951f9b3369b4aa5df9ed311aab62bd1b0dca8fdd99816db4f6a2b3fd29e2b4ea778cac9ecfeb05b575592d2b5e55bc5e5f1b110e04a5791ac32adad315ac7c8d56b5e6df0b0db4503666a5c9693548ab54b9b18fcaf954f5af19ce9699ea83f161a0c462cc66ce6b9aedd39cd86f272ad99dad4ae57c56ab55bc2ad31bd76de64f63266d5c2e1fc663 (by decide +kernel)) (splitAt 76 (group 6 9 16 0x595246d6e69dc4e8bd5c57aa420f9772aee3d99aede0cc868acdb225343e011d6b8dac7e3b88da84caf8535becc6b31a0d16ea5c069575bcc64dd35bb7db01990f129dfc6ede4759a0db34e735ced0664dd2a37006b17b2744c47a5caade59cac5b9672f2cad62dd49a64bfe5412f4a2de0b8a72984f05ad6695712643c5062980b7f1ba8d66341b87d5734f506dc2ec7b37c1a9d77a61ecf8623fac468b761a2dd49aa6dbd2bf74e66360f34b7361e33583db82ce2994dddbd79a5668f3526a5aa7ab163833dae280f9dbbe25df288be0c61c2d22f977ea82d3988d06ea23f03e95f9f9e2be281157f063748ad29b47833708590dd3e10b8f6a87f867dba636a164311af36cb662f6084caf31a43fabd4e7b4463de18bc69b167b54f038db07fd7aa9c81e2b09a45d87e30c89d044d42e29bbcfc4d1e1d7604b781d76191b20dc2473aea961db385c7f8ffc4b51e35cc6cd7620b1ae4b (by decide +kernel)) (splitAt 142 (group 6 8 14 0x8a0d9af54ef2cfbe9acdc3d2ac789f2f29dc06f5e95c5980cb3e1892b41e2aadf190dfae07ebd7994d03a0e2b41bbb50b13a0df516663c5428619dac285f4d99dad9272b15d8cd40f5b59fe2dd2b41d73c5b2ca5dd9bc53178be392f17af8be159b3edd284d86834eb977c489e2acdc3644fea4f3a8dbcf977de3842c7f70a1ee37c651b5516fe98bec10d0f4aa2fd649e2a3e367da355cb2277be2bd3d1688deaf96c6831a70be792dab (by decide +kernel)) (splitAt 153 (group 6 9 14 0x3a9b7c44757af74456e275e536cc46bcc5547a364b6af76d5e6a0a23abd79a267f5257acf963abeb9fa824e996612189f150632c9092ed9fa8d156d3790343e7636ae69b2b244fa364b7ef0cde8790f167863ae66b276e55ebcf13396645b396c771b850f91a51b3ee94c150f4aa2d9f1cdf125b57f4cd44efdcd4878e9ea04f090df2c7f892dabc5dda07a256e7b5ebd1aadf198f1fbd568289343c46bce2b9490e392d4e727aa7efd9aa2aff1e5c3996ae4e4b62b92ec7bb67b89c72540dd6b93dd3e04eb5f5e2b128d49e22b7cf07c963936fe02fe3fd64aa331ba4a9e056f8066e924f8c46bcd874b54e1b50b11a05d2d578e2b98de3928e4a9f5699ae3e5cfae756f9f0c7e1b1394d9e5254d7992416e9fc33ed0949a658b4656231c8ad15a058cecc6a2d51a30877bb6afd3e2b0c9715863fbc5c561953ddad455dcdf994d2addab42a61e2d59289d6b147f78eab52e4b6505a54cfb464bc753b73a541ad5f8cc683 (by decide +kernel)) (splitAt 54 (group 6 9 15 0x94c02e96e1d4cff5a64a3ef794777bf12d983339a94ebd5cf9ca68f54eb3d200d468f7b5d1ba8672a4a29c1644d073b71bced067778674e2dc792b39fafc5c93619bcc193a754d6bdda0331b645ba9186dd6098d06e5dae9eef8c82ad7c53a714e109ba71e2572cc1316603b9bb4f61262cbada2d1d535acc61b55bc92f34dcfb9d3b1aa648c34064aa5c1bb85ae325ff05a5584d23fe9db8a30ca1714d075cdf35df3304ef274cf6f4d7ace9d368bd380c26bde45fc7734c6edf25e40a41fe3f13527198a6e74e0cd06b5b0dd6aab3ed3adfe18fd4cf6e2b9391b79a02d723732654ce49ce779a701d16d99db758274b0cb90dbdd7841a673377d1ebb6ef9278b25e8e0b3a63588d11a0a0d4ba55bd498b711bc10f3943f8c32bb507078b38a789f6fa790eebb05c6bd2a37330de31b8c82a8c876b4d46977a2c4a889faa882714c125350fc33af897ac1234a2c061b52bd17df8598e7287f39a48e8cf568e60bd02d70926e34a392dab (by decide +kernel)) (splitAt 43 (group 6 9 15 0x36c55cfc53ddeb76651b62f7aeb6c57ae97a3e164b6ae46aab7c92bbfacde44b3eb9732a2c6b6533fa8b30516493c4ca4b34d16d5bad5728d2524c3dadc6cd284cd26571d6e7a28b8ae99fed95f2ee7e8c53e5e16d6ef940bee78a6732c96a84bc4fc9637c8f4f97b98fed545b71973d0f0e8d72c6b45a41ab9270e8d6ae96b865c9674d468f080de0ad58adfff2f4551e2c4658cd1bfc3135725c662fb39a4a8c684f09c2f8a567fc562a67b3ea9d9a7c7aca98dabe58ef15e8d6be4b427a8de0a2c6ae49d33adec2e376e773c1fe299d935c0035a1374b1f46b560467c9753df516e871a8cb57dce499d334e65e986c91a2a33a13c7161a28d62ad5c97a348e078ded524f098267253aecf8f324d067943aa40e63ae78a0715f1b0d06ad00bc81f24c57c63582c2eadc6db2cfb318a9092dab5a78bbd5c5eb7af4ab54ad5ad3b5af4b5b4af5ad3ee1d3ccf5055af919670bad1af60f5dc6ed6eabb9e5cb438a7d36cd01d71ad55ab9274b53a97abfac57bbe4649138e40b7ade9c6d65a7cdead642574cc95b839b5f1b0d69b3ef1f4e8c26a9eb9a8dd3c6bddb05f15a6c3841519f86ae4bbc9f760c94bc53778115663658a1ad09cd3 (by decide +kernel)) (splitAt 32 (splitAt 186 (group 6 8 13 0x29a9d8bd3b5b58a4a65992f09e2c9e74ed41add83559adb5d6e1b52b9d35ac16bd1d006e5e3f5d46f93c5eb83e309bd6c341b24cfb4f0957e22b31fad6dae2a40f5b489d571474f7687168d91eedcd1558203746e5fe62b7ad068371defa3abf161bdf4a4b24c977bc978917e19d3b53513fc9248e9b08ad79c8d59b8cbbd681698dd7a90735ea44d2ce98d71b403ad91a95c86dc0bcf9aaf1e4e95e270b937c88248bef20dfd54f35fae976cc57af1eedc41bd76a45dbbc8c5bbe0ec120934c57c4dd6a9dad22e2db06d6913e1a53474f5e231417fe310724e11ef2921c9674d46dadc6e46fdf8af34a6cf9b30893c56f0ac1925b0dab (by decide +kernel)) (group 6 9 14 0x7e40fe093adf76f735aff6c374ae843aea3497137f401fed53dafd75ad46db705ba5fe980eb9daeb73a2a41bc3c4c0609c2fe361967c152119f14d92e2b31bcd06ef7bcd3a608377bde69d3c4ddb7fcbde072503f1e48e9fd351ac304e28424ff3f5b88ad798274b9d746bbd3325bc247aa97c27d223063d68c9704d72470e48e98251ae6a3407e99291e26ed982f00daa93a624f548e95eafb38e75d56c9f79ce5ef1a649b549d77a078f23b67f4d56bdfbddd70ff9a2ef5dc6c547f49248e9c562991dcb1ab4ec6a5725b259d3b58ca530592f09b0dab75bca4ba5f8b9177074d69aa628b227848724d6ab9c0b9a0a95eab79c5e4a74c0635a2a926fbdf8cc16cb0fcbaa4ce2c03e335267910c3445c6f9416eb77bd13a649b8cdd6339274a2767dce44e2492d398c778e634d897e566348ba570118a71c18d7c4a56a91a00c49f57ea2dd5275c52cffc198dc683 (by decide +kernel))) (group 6 8 13 0x968cd92d4e2959b14eeb84f20309ba716eb5925cb4fe21abcab8acc6793ee7906f8c09b14deb07a9598a74c1e3a2d28dd6d01d5bd60c9d2baad16db707ab8ad0629c58a72777b240bf0bcf26c38bb040bf18f131066bcf33e212a0b98cd3c95714cd6f17062d6a4ec6f8958aec6c329ba475f3275d875365a835099e7af3a7158d6c350ea7d2adea4c5ba0d16453c756e36346cb3ee325471ab5a84a66355a31f9bcc29c86abc7208dc156bada34c4a392dab (by decide +kernel))))))))) (splitAt 103 (splitAt 81 (group 6 9 13 0x1a56f049971ace6eb87d88ad26e9197162d20d52e834d99a619f17badb39dc59a780dbaff9dcdbbe3377eb7a1b29912bde679e733c95e991ae2b34e92d65fb426fb576f97bafb36732669a3dde991bf3b8b0c9a5a1334a1e2fce2aad7a3f4d6f56bacf12ebf4d2a0c5980d4ba9b07c3703e73a7d4d32f259b31622d5f0dd33d483619e968b659d96b48b9dc587c255bd26a9339b96d9e3d061a0d3ee73739a0d166e3467e335b9ca439e8e2bbac2b8c8c7e132cd26c9ee304db81e3936193f5b380166831ce9771be76b771ced8f4b4cf0b64b3b2c52a7d2f0e52ddc47773555b9aae8c6360f1754d4d52c2b26d92c5e9368129d79cec775cd639b3e01cbdfa5801cb734bd3374cb276dac7aaf0b2aeb3a7a17b3b25867b5b98d6290224a9ef5dcdb9a6ce96a53870582eb41e3ef3c7db278e94e59b2d932665b6cf17c9ea6c5116856134ab452af2e644f549315e52bdf39d57859e45355992a6acd8aceb1ada680f4623 (by decide +kernel)) (splitAt 89 (group 6 8 12 0x9906e09d650c94960724f967303ce609e522493e513e7341a28e7344064aa7e71101a0c143c56a9f03a1b967364f8555d14183d4c1255e981608d38aeb2a5ec910622c9d2965a39dc020da9a2a97a38f346818d41c166b8b893ac99e2c0ec75cdb387dae9e82d782278917c225c3f6b7a759cda44db3a7c2d9680dcbac8002dc6a0ecd8f06c34ccdeab3477b8d42fa7a076765a0d25a55e69b2b13f4d57c034c5d1b59d6232db47a28e739488426e59add3e6a0688168366b907d06b1335a75e0f89ca4a885cd6b96d6aa05b295781d0c6b (by decide +kernel)) (splitAt 113 (group 6 7 12 0xaba5e99aecfadb63f02c66435afdcfdf3483cae069652b8e609f9324d8fc96e7f3c4a70472db363dcafefc1bcd5bd92c9cbff9d8ef333c2fd8d3526abe5d572f84f9fef6bd02d78309a34c93978e406956ef909c3ed784b5b96a58e46be27eb8a64a398e7e926255770e04d226e584dc9c39b2605b0d81b55e16af7b1eabdf04834ad56a6af342ed6af4a2d3c783559604d0a664b4d70eb1a623 (by decide +kernel)) (group 6 9 15 0x8bf7bf76cbed7da6dc8995ad7d6a592910949363b72eb6871b9e9dbc2be07e068778a7e3c192b910b1bcf095cb0636b8f6da71f753bee0d37e6ccf46e1f468d37259a692266ba590ecd6cf72a9be104ae363dbd79e0cd7c03381b89df633582f196634c677b4f73474af6ff1cad3d51bd7b9927255c268c6f5473415536ade98e7ce39c672b55de9957666c9b7fd3761b8f999bf341b57833cc19ee55f576394af64edfe392ae39b26b4c7255f1bb3321d81619b8fed06f04a1c19820901a3426cedf578d6e59a6af3240d666d10bb4da54982d6ae9416a5341f8f07034d314c2b19dfa018be598d352c46b9c446691390ef6b9af801b00d6fd61e017ecc6b9265cb6b2506623aadf98f01b3e54cbc526b05a5ff45b2fcf95c0d5cb578f1c3b5fb7832ab85a64c46a5d2dc659f76bd9156c3704c371cb53b2633b05a887629ea54ff1aadf9d9639e5a33b05afcc4605f9669f10350bb489cd6d353b84b1c63a27b1d56a59a8f33672a15e28021f690ae03c754c7369d382d63f8cd4c985b529e6ac76a1e7e4e950f1ef8b87d5ec7a9b8799352de9aae7743c96f8f060cd17ee33443f7da6334cf421e669b49af73b1e81e29634ed30315adb4d9b6d5eed34c995719dcadf2663f302e4b (by decide +kernel))))) (splitAt 104 (splitAt 114 (group 6 8 17 0x32f81c8b38ae4b772c7893b3d16d335d8c12c9838ced949f7432182bd7aee35d9c388d02dab118259299367d42bf0a0a6e3e75b654bc31d98fec128da67cf028b4575f1d0db2406998c1fab48106747036da3983e19a16891c06d9625e0b298bc48dfe3f2f167235b2dc6dc6b24efb1e2634a62bc5e966ba2cd234f156f45219a694883dbc4bf374b8d2adcbe1d0eeb9ce260f52ca80682c9146f0e0bd1aa680af13c7cfdcf0c1988c168be26ce23054af6731a648fc287f5af32532f39cbc183d698d6cac5ca41683761ca68603579a174a65deb811560b70fe02bf2a1e032a6ae4b (by decide +kernel)) (splitAt 126 (group 6 8 14 0xadbc5eef8be41df09d3d3a21dcc6e9ec413b2da07b58823badcbe532d09c4da389c0fe54aff5dad622ad9a72317a41f4af1580dab55bf78015d192b2dc1d913ab8e495699d302fc60991a75d56e0e8b8160146a57053be49e8d2681fa24e99a104add94e99134270311ba423507748aedbad1abfcf3db0deebaa60b74f5cd9b965b4cf49a473278305d3d05d4f73da47327035db0b72b474ab3f5b26eb218ad33e4b02fd285d1fbeea874b6f825e26d0e4b51b167973c8877e6616e93d99e50bb9e44ce99289feaaf3ca1713b96cb40b8acab (by decide +kernel)) (splitAt 132 (group 6 9 14 0x1889763ad7d2f8755b871a7e639e2749c5629e5d2e24e1353d23dc0a55aea5913b1b57ef37ae9503a44bf3391c64b2558ad8ae55f150ae0981126488aa786e05de58b2aaac06dcd3180d22fc229937795599134b05e6f1920d5a0df0630ad54942b22eadf05ad8acb9a53f593e277bbd76a6b62b9155dade3daf178bf79da764ef4037499134a641b9a7aa297a9125a107325f940a4b4262ef564be3d35eb3591c96849a74b87d2f4af7de508acc89e2d12e4491ad30c91765425148c7217a12f6da7e8b8aed6e35ad9266acaa18b92f1514c684f1776b25c5284e69d56c4f33cdeb98942396e9921a1f3a564ab722f2993e520cf49a53c4ca67844d69aaab783a9e45eaba2e978e0354fd2e6ec379ba4c0e79ba8f49aab77e6e0358644d561249beba06ad17998d37ad92c7c0d17936e9caaf79de60cc5406a73bc90c49cce46ecf14d6c8fd489a5e79bcd43f3182d374c9e2a84d5638635706a28baaf46d1ff5f1347e244f49e2acd2985341b57af7ae1a8375eff4ef23de455e8346f2c5a1c16a9db86335b2e2bc9af593779eae4d8afe9b0cf6b1e275a459ef65a2a8c95878f99b33 (by decide +kernel)) (splitAt 138 (group 6 9 14 0x62d4efc783d53d4436cb9cc534180d6af4a57c9e2b05e8e728b6c906c5da4bff27d2dd74782426534cee347bb2d12dd0feb766892e5fe59289d79a284a1a3a0ab6ad53f2f35b0cfcbb5138a8852d1af382dd221ef01ac780d11b53418282dd74779a4ffc4a9fbb6dee66cdd2a311d6556cd722d57c3384870731fd763d4b2bd7a99285eb2adb2a1f8f792bedbe55b8daf588d17164b4278b1c554b8f371a65facf0c87db68fbde181c39aee348be8bc3c1d8feb127892581a9e8ac7bdee90a62965bbc32fd0d0980dd1a93aca93518f10f780d13b10539dba399b474269cf113d4f60ec5bde0b47a2c97027a34533e2c567b5eab9a8d0556664d09d8f4b4542f9b44f6a3cdd243a192cd2ab86db668349506cd3aa76cb2cd699ddbe24eb35aedceb3b66b4fbbd4d3b1a29dfec74951f3adec1deba1d73bcab7d3de74f34eaba291f4129d79a76cdb34321bdb4085b469e9763326436192d8f41be36acabb591ee2ba332da8dae72c9365ba7a1321b7543b1de4af03cb2c7bcdd1a8f8715b2dc5623adb255d76196d2f192d43d7ccc2b (by decide +kernel)) (splitAt 144 (group 6 7 13 0xa573d289f9317f3129c9109c4d1f3f1215c4ebcc19aa556a93c4e562741ee756d132189c429d574bcd68130661942713d2ef285eebbc91aff4e28c6ab7ce35dab71b24d3cd47bc9605f99857a963d8e6b6f249ffa6c228c77911f48365bcb162b50f93f69c0e6624cd6f259599d14939335d09c8d46d112d43d0992da3d8f4af49c240bc240bc93e4a138acb6a2cd6a9023d704b4a131a763 (by decide +kernel)) (group 6 9 17 0x179acb1e95ba4f986d21b47928ac09e2fac138452a766e24c327c06ea169b176a2ab7d8ed92b4d11261cc33cdc36d139703c5c49d704dce4fb3c562d103ac866c71484eb9da4d6c5605de682f331ffbdf24294278b6b83fde6eedfa903a2f46f341bbb7a38574ac96f302b9658f8acf98a74fe0d6e8818d3567a592d0c81249d021a84fd515c99d0d6d6799bafd631bc0df24968b752601249a1281e6abea4ebb1f55c0bf59bd464abdc19866c968f0c9300924e810d42631bb4d9ad3386408c4dd3a07f51f24421b3844f749cc9368ba7a3f934384cf55ebbe9d09ab30ca973a31e84c5be7c1f16c9792a0a3c5aec15b0c333658c63781b4cfdee96be4b29a41bcb1cc9e8a474502fcb0cd9575ceec5dbe7fd58c63769b45b37d17ac9cd9aec7f79ad1ee0358b92c9366b52fbcfd013262b3127c90ae2755b07fca1f00f9a54d6294262a85c7bf2752428b81e8f4bc5b69d38aa9721cddeb4cc51f31fdf26c8c88f339264b144b494c7c9b1d73426e992c96890fb8128615f24982358f61f2453a73ac9499c9381a4713b150c86b1ecfc98ad09ed723 (by decide +kernel))))))) (splitAt 106 (splitAt 85 (group 6 8 12 0x4a7ce35d948803129dd964b810bf6c58a957c54f4e7035a67982fcba0088cd946ff18ad15a4fbe497ec1bb16659ed0381066ab74a0ad1820ba3b4936d20134662a95f97d80bd60582cc467035182a9d49b2159377482305c1a426c8cd1460d730596ae404b965abc290c2b519338503c2474663583e419b07a9e34c9698fc739e3a371155ed5a69931a7ca65c19b16d5a28e60fd3c2a99d2d06a020e58e24c72f7e97c926300ae47092cc0da0972a79342f1230ff2cb34d95899939214cb9e0d0b (by decide +kernel)) (splitAt 130 (group 6 7 13 0x95e8ef85eefa36e3747dac281dc9b333304f79d332ce26335bad29c2e92a6779e7466a87f2ba1e777b257ef0bb4f523cd131e3a2ebc267963ca877ba6ef82c55d3758f3848c6d4a97034f94e94cd0676ba785603d1c3384884531a2897f2eb375c25733dd8b83b4d63ccbf2d1e5c42d4bd2c864bf906203c9082d8b4cc1eca537123def329a55f6989311af3 (by decide +kernel)) (splitAt 76 (group 6 7 11 0x8491d32cb95f6ee856340f0321cd7eaa96ee23450acc6036cf52f295c81e0ec5c531083457eea567ca66acf068f025b706643dc8281d5bced7ac1988d131e972903e9170d22b595b980f86b509069acda279ade6f923d8246bd990eeb (by decide +kernel)) (splitAt 139 (group 6 7 12 0x11f2cdb6575aac57c447091009b555c92d53f65d7c319daa80dbafd3e529bafabf4f94a6ebe263fb29ba79666f5189e164a811ad797081dd2344461a9cc1826170791baa6f91bfd9b254bbad89b2e9f67ad79e590382506e0ea9be7d984dc1fba5cb52eeb86679656bc47caa799764cf2eb1c89cf365816c5af3 (by decide +kernel)) (splitAt 148 (splitAt 58 (group 6 5 8 0x155aff0b4aaaa07d1b100dbbd19bb33ca3762d075a0d62d1e7ba4d446bce722741b33 (by decide +kernel)) (splitAt 40 (group 6 7 13 0x4e74f3962dd447b9abd4fc4c6c9bacd277b33799e7113b935a65b6d895c9ad58d7afb4ee777b15a6ed9725568d5e64fd20029b3307645bb3eb4db6d8e76bf735a948c7d38cdcd275ef3c40057c4eb749a88d99e0ef1f6ca27349d739667d4e6bfcf9eb96c833bad333798e19ee51d2d14c0937c9a88ff344c19a93 (by decide +kernel)) (splitAt 31 (group 6 7 11 0x450fa4eb0583a735118e4c8934433362c1d39e58b76fe953d99b7394e9d19e962e7688d89f13c4bfe8aa5e9d19393ce96c5c333c891141acdd2ff33b506b90629e234b0adfe67681d060353ba9fa5916e1c00b1c1c1906c1d10b0f0173b67135263993e043df30389a25e0f5ef748ba5b1643 (by decide +kernel)) (group 6 9 17 0x7a463eea41b2e7a6a9fa463fe9da20dbe4b9916cf2c7dcb1c837e956fa72e68c17c4db68112a5f051cda6d52d42b936dbdcc952f828e66bdde9be8d32aaf1abcc9fa4005344d7b9b33c1d916f56aff4ed1d68a223b667d4e6b62e03463eea41b2e728a826dd222d76db75bfbcc9403a44026f07639b074e6a233dbadf0317c4fd5d60baa6bcdd3ddecf23d25dd2b462ad9bae0b867e9b6e037069505aba782f5d3c1473d59cd336ce8d72755ca6af3273944476ccc8b64acddd2759a6dbedb7b9fe56b8e789df3966783bc7db289f7275ce599f539acf2edf52cce268804db7c1d662a09bbbd826dbfac468809bc1dc4d054b1153b04db7f581bbb6ea4d5283f2b6cb82a764b7bf6a02bbd89ecf260f2c7a97fce72c7fe44633b5e6ea79b66f4837060ee48376c95a5cd864a37c16c4f899e58f6ee8b6c7a4ad18ae9f05c3305f2d78d60a3347ab810b65c8c47ff4a96e18b7cad7a74333b501c0c862db (by decide +kernel))))) (splitAt 157 (group 6 9 14 0x2daeb1ccf3e7a2893e512f35ff3454b1fe27f47cf127f301a05f0f54d73e4214fba6a6bce1b6590e74fbabe6e9f638840f03c26097bf047772f57021eb9819add316bcc862a17a90a8e669a2d3ac28230da8b457f35ff315cebc4db4d03827cf79babaf53757522de0ec29cd62a79366889385f2e17cfe512735ff3d4e1c94fb80157552f137f90daacc0e88977af798a4fbfe40771bead153ee9a9af384419f920df4aebf4c2178831dd3736cb6502831dd1567930bcd49946d96a1e1245d5406f59e7070922e79c19e407fce122be5838c2a53f14bfe63418accd41832eb527a9ba4512fe7dd61399b77b9643c1ba1122ef5ba706d355418f7bb301af3e1fa6ea537788f2d143e95d1e6111f97d5b2dc7e4f150922e2badc06f59e707c36ee6b8713a9f3378f75e2a58b5ed3713acab1198d79a28753f523ce9549154e15e2e2a8c466344cf3378e8344cfa5a65b3a5833bad49c256f444bf97b37d975f244fec7cc0c152f4b34e80145c422b16bcc863fb (by decide +kernel)) (group 6 9 14 0x6640e4aadc036d6bd96af01b0e479969af4ed2c7815ad9003aaed6eac735a783b1b57d8d5a7cbac03ad189d283239a60b77bd2897dee3fbe9adcd99aa917154380dbac06ecdeba51a918ef77bc89be792c5e0ceb85144cfe580dbacb691e70836e6899d962bb1e20c20c958bcb05a034a3f8169dd6c4d962f99b54077ae1257b2bd76aed7b0c26c26ab7acf35780e47bccf2791fdb4dc3f2bd60b75679b304f6a4f9716a6d3679fced416e0c7f67b45355b304f68a25fcf8db7590eef70912fe7dabb73abae19a2898d0e8ad22893f2dd2b5eeb6276bab8006bce39927cfba3541a2f9e82e84f6ca25fcfba844bf9f7427b218327439568a1d7247f09aa5dd67904a280d0633b448ff7790db9c24ce81d225fcb05ef76e093aeeb8664ac77ab4b1f8329af7bb7c59980d79d4eed6e1c56ea468812263d5dbeeb626097bed64734c163c9e1245d1406f5bb36562f3cd44ebcdf3d34468366669b591910ebc2771b (by decide +kernel)))))))) (splitAt 111 (splitAt 76 (group 6 8 12 0x5a6b7553676819034698b311a03415bd462cd49c0d70247c95712e33b03c66b9c6701ea5e39ccacb316714e11ee04339bb964068c6cb3ecf4f5260ede8731ba5e5729b9ed97f02cd7988dd4b3606f69995f26a7ad39ab4c1ea78f069d6d1eea392e126953cd70acd20d855a4d2a39ad966fb0036f9aa6c988f79c0d950664b546e344288ea8d4d6059a519fb395f2f278378cbde7c5e2cd13c9634d4b21b640e15e9700b71946b51cd719e3c265b7bc0bb646b8cca8f6c116f4cfc7f5ee56f2e6385cbf6a5dd456ea97ef86bcc4663 (by decide +kernel)) (splitAt 131 (group 6 8 13 0x85acdfbbba4cb5dbd9aa61b72b4a61955a35eb9de7d4c704c33b41592fbb864f894d83331278ac7653e78926785b6dfae336152bea6ab63ba855aadfabba5698d3a2e4681e74c6b65a0aadc86c1745c2c3bda0b8be4d56c7331bed1a6251ba40b3a644d17ee4176ca48497a905b25bf720f4e380cd560ba526f55a4dfeb39b79f268bd32acc6e966fb439bf798df24351a26931bed85c7944302e460a37f805051afc47305a8782d61e30a779c3e97abb3159d6f4ceb4e0982c971bc0b8509aac61a20e9de74f754d1927ee2cbc90dc7796382d91a977953c804d16795b1783 (by decide +kernel)) (splitAt 142 (group 6 8 16 0x469d7c0234ebe09a7140db770683602ab5ca2cfcfcaebe5f08a342ed613e5cc6f4f49d77a01d7a8ecfae5deb0604c7f72a15f5d59095380c54570990ca61b2d06e45debc55b81155c7f5f0651b29a63efd2f50dd94665ebfef31a5ea1bb28d9db24ecde4370fb1fd3062be51398f516683a2f9403774bfd63b837f551e002724c151b8b1431e3dc54ab0503c154685b66520dc0bcb1602d16e63f1cb3ccd873dad9c4709616101b305a59b4fdb62cf9372754e15cfe731fa96409a65c6eb67750afd74b10db6795ce85ad3759af1e573a17e58337529aecb00dc06e9604c2682e1342d4725b2d3ef197ac26816c7fed7ac085e4d8ca5332f1a50d3 (by decide +kernel)) (splitAt 153 (group 6 9 15 0xa07b9156f973ef0816e5be71207f933efc956ee4fb9a36a45f79de44ea5ba6f2fdf1982a178ac46cdc755c255b9f7d54aecfb4dcfb86d22674d9682d8e6caf9cbdb9c462e4f49e0c36aad2661786d3ae8342f7ac8986d3af85dafb7f2f88d7566bc4a2ad9a13933d2ed9824ebde5cbba71827ea05e93c1e277be5e727aa8deb6575be4c7ffa9926ab40f1a6f992cf9d8e69b2f9765223d78b93618641307932f6d8d0acf9dc6f92c47dd59b2dfbd96856c3c70b873572f7c9051085a8debc9a34c544b319b25eae17974a7838ac5769ece48a4f995ed29436a53864ba2126acef235f8a85b7cdb3b4f6156c368561b52b893a67ebeac5dafa4f9a17ea25c151be9604e477936f45d5be5e19f67c956fc9be75c0ac33e106cde4992b7c933c587b5fa8126bc9d94dbf9782f0e78af4963c1b295e84ab7c785fd3dce3765f1f7cd18c96ca5cf6119c9699c4d9951497ba664bbca77cac4683 (by decide +kernel)) (splitAt 54 (group 6 8 14 0x312f7f9ed499e397f9e69218242b02e337924ddb2f3b4ed46bd36cf2b54bd697e9b4ce73343af54c174f92b66c02b8cfd75aeab4cdef1af190cad751b04fc66352c06cb256a0b68ff27e7c42b3195633d03d56e5ed951810b36ced2811a05f97aaa3707785d1e06dc2e97a9ea8b7502dbfcd9054a970096a44fab28dda91791c34a60d2913f394d33c6ba2ce68b7071227c3042809cb331fd63340f94c960fac8e193933bcc9d0b846b21a3387d22deb775497c641bbe469b25467cf134a25c1b9f343d541b8d119825c6e9f4cc6b8b355def7923da2d92da6a37af53240dc15cb71b24a332c26ce487657970344680d5ee81409321daa90d5e625c6761372f16714d72fb4d9e5e4302d8b (by decide +kernel)) (splitAt 43 (group 6 9 14 0xb5a67ba4cfaddd4ee503fb9c2d4fe16b77cb71d8bd0017dce998299ecb87ee755b2caf9dd68d70ba9539acc641e9ea7550e2de29c243926e9c8f8a74bd4fc96d4fe8ab770b53fee1d37c937c272946315578319b53fee0cd05b7ec5753b41bdce9982d5605965f2c44321a637a72cf46d51874a30c3d319ac4db7090a0caad19e0d324746ec4a392f570bad23bb64c60c08564f0a675a6c345bf9183a783b55ca5216fe5090e49ba5efc8f8a84d43c8605ca5efabd85afd56d7e0e14560aa555f27c2d3a9d8a49bbe409f88562ce988d704dc5409e13c1b295704a96b3523dceecbc655b873355ac66e951b972cf131aa8de96b16a3555bd4f0384d85aa362f26d5233c1c978bbb5ab5f0f7b74bbd2aa47ea3c6561f53ccb2f77aace9a2df241b15d07191e2d6ca6dfc157d336cfef31dc6c141be9e80154724df3aa3c8e6e943c66ad68cc19874a8e4b6522ecb4288bbd6a362f65ba7bd64cdd76fc489e130f32f56a74c5709e66abdaa0e1b8fc575580ed49bbe5f315fb0098cd19a2a05ad3f1e0e59cd3 (by decide +kernel)) (splitAt 32 (splitAt 186 (group 6 9 15 0xafb7a5d26f4e9addeab93f5193a5ea8e9b2e1c19ab83ebb5fab55e624d1b56ee275e6a3558e3ff8da54feb31c8d1e29720b5a2ddd0771b45bc9cafd24393b282a8db9a28a0d1518f3927cae7f5026bdfbcf26bde3cc6980dd3da82905b17f73f48924643548acd624fce1033619ab1e55e9d2e031e725fa7abebc5e2941b1785771fe9a0dd53d5c9fd3bde2bfa603f4e0742b7cc5e17c274ad9fd33e64b75bc8ea1cdc28bf49b0c13a5c5b8a74b9b3cc9f019b247ba8cb3dde2fabfc18c11a02ce982da6f5bbe869abd4fe1dcdc22e05113550da0b69be46ea9a90132cbe63b8de05ded3e709aaea346baad94dbd13cbee47b9045b9d57e22b71e0c524db4f84f0c890922e24deb4a7098bc9bb29133af1349b69e447ae1245d87737cf6b7867342b09c6eb9785e44f728dc09e0dd681ed9f3dc9aabd76bbde2b01cb3 (by decide +kernel)) (group 6 9 12 0x63487f27c327a9c43c596e63b574cb7918b3d5d505c1dc6c5369d7ae49f2e5eca4396629d201f0f25d56836dbe836f2c3d2787074bc2489bd6bb4cf8a672171b39a2dc0a4988d84872cdd387059bd4725c8d69b244e897ecc81547aa4dd4e4b62fc1c960930139b6cd06f3042809cb365faee7c13f3f5deb1a74cf26c9d69e5c1c184d02d1302aa4c5619b2917657201af3c1d88d81aa58b7f285bb88df2a08724c16b817bad552260315c2e59967cb98075bd3026e0eea7a62399a64fe4d470934e17e18a409b8c1c9674c47bfccac5938092c7bb640f27e273383a9fde70ee55588d4b11a2354b64af7118270e4df14c2c3d2643446d734a4c598a61b67e9fa5b78a026c36480ea7b842d946b21b661e4936c7815ba97fca8a26b49be30bee704abfb415d5fd62b7f8c95e7197bc53e35262331a53 (by decide +kernel))) (group 6 8 15 0x2949683006435cf8301a0753feb940f724d631ba555e39d3f5753a781bf5ccb0d5982aaf0c164bc93e7c25371e0d46aa707c5c1831f048c7c1bb5389a0dca36ab0f8f3c19db384541689bed52d6beac0655b15fbd57e97381863fd5f14660e6b1af1337e16aa2b358acdf65ca66f2192d31c4c065ced7aff5618358f69bc4911532351a35e0d3aec3c0d8c6d52c72cf82d17eaef2dc204358651b5664b69ba5f7921b17a533a7799bd865cc49e2815170516f0b5c968a362d182348e62cf71b24a39af4b8c8ac372a70db7849bc5643e50179c3b9ea9e29177bed499db3059be131c65c6570c9715cb3c457ebc6cb50dcd94a85295c5b93309b7cb5c16fbf1b0c2b (by decide +kernel))))))))) (splitAt 126 (splitAt 76 (group 6 8 16 0x4ac2dbed5bd37e9a5df5bab78ad13390d72f0389b291200d33f5aaa9e07b1ae74ca972039f2cdcd64b666896cf367aa7f5973048eedf69554f03aafd7998391e6b2e76cd5998db4b1635ef29dd52ecf13c236cd65ccf25dfefb1c0e0ba2c158f03e022630688edf4ad9e658994474dd148edc018ae4dae40e36b7751cd65cd16b9c26f1d8b03d131ca53345ed255e6b92eea07059d374ca80fb6d8facb6a1dc9131e3d5c0b19ac4a39ad862b080e140ff19e4f2e4036b04e805c2de40b1e5d28d8b4af555b8a8d0ebb5fc90555bc562a2932fd9e43c4a77eda4311e96ea61f303148d392c146bc085238a56b45b9d953152efb5c711a2ca76bee56f866e5b93bad53e96ee2792da77902d06d2b73d998c97aedcb855c7bbaddb9f1eeb51a74e5e422dccb6c5ff36cf234664351a13 (by decide +kernel)) (splitAt 131 (group 6 7 13 0x3257de7cd6e9ea04e40330c303e1f978a07a4dcbe069920a392c9454ab5ae7285f4f239ad55a5598e123811892e199d317ec344c8f79a9e9d74a18cabdce25938321de4eb816c5c56cb27d8f526a9de990c2692bac8ceb816eb7ca5a93749af3c3ae7ef4264362e4984d8074c0a7aedfbc86c1309b47e8cc7e3 (by decide +kernel)) (splitAt 54 (group 6 8 11 0x12872ef83df2f92ade841be4698a0a8ce8b64b1d2af364bacd6b45faf0547fe64e75e92392dd745a1391a95c936563aedeae873384d53e0ebb56b98f468ca2fc7eb71fd3e670bf6a2c1f6db05bbcf46137ebc1f3dc69d160a25d8f0cb1f79a27d1734552edf78983f599adc77be8c69a5d330192ddee93678c17c60be345e9d4b4218dd33dee7e199eff4fd37795ee4cf39982f4703250ca5ec58a8ad9f4b426a309b45d725fa0f91b25e192e8992c9d09c0c964f279566b4f2b5e4bbfec9e49b16059d3 (by decide +kernel)) (splitAt 164 (group 6 9 15 0x560bb90f260bb92ddae8b87078b718698ba20f458af17126972a97a26190c98c33f980e5a932e684c9707f2544c74aa573e088b45a13bcd82dd1e614c65582a37426881b26fb8aa172aded0f3d66b58a89704c1f07c1b67518c6f160e2b4abfc712fc4519737c84d7278345159e767de519fa608326cf06298eeb25a3c9697792d33a7a1351c330c977bbf4bd354c968f81aa77bd1e5dd476b5cbe0e899ad73d182a558251ba13440d6b3a6f9826dae7e2d8ee984b63a98adfab82a2f14cea0e9c2c7763c68c96c99694f06199cf0f03254ff25670e0052a567634c8af138505466f354edcc54ab9acb9e2d77d2d09c57089e05e519ae51bbe6c768b55a968ad0be5e428dec7b945c0dc25df6a89d96436da85efbd8253daa5a118b85b9a8d4269e0775bcd8672f2b9e4f54c6944f72a7a0e170e799ee64e5df31e724ef28dc92a5f1365d2dbe12549e26cbb1da2d56a592d46ab84dfa7f5e8baef3794a737867ebfd62909b45e8cc7e3 (by decide +kernel)) (splitAt 43 (group 6 9 15 0x3549ba542b9f84aac1a2dfff2f4546e925466e59d365aaa9eb2e13aabfde5f9983a8dd6832332e4b14c8158bc53677262991e13d5caeab7b1becd1b53b8e715d570a9525e2a15c803a6684e16412b978a3a70d9f62b64b933cb1e65d33adaa70546ec4e59936df6e55d5745b0d250282c16f50e80e85a7c4f52604982b5ea826ba5cb3a783b45cbd43a7c1978ad392e36c6dd260c97966f10630f6add46c9ef2acd96f6d56c93a787ba26c9c0fce2bb9b77dad8aa262b6ef25aa3105cd13ca93301bbfcf2b779adf980c54af1e2d684e96e5e07be5cb91aa991a8cc6a3c43ca7324de31062926254274df3179d7655a6cb55e0ec64973d9569186583be724f176334ebb776c8979a61b28091d2f1774a8d2ac49dc6e183ba569c96cb7ff64a33255add78e75d2a6f059af5a27a5db329a75f4e83927aa97d6df67ca75c0b75752a64341e5151b738ad09cd3 (by decide +kernel)) (group 6 9 14 0x35b45c86b0ea7533a132afaa729689370a1733973e279918faa5f24792c7036e32ad9adccc4db6e39b566b9e1926e46f2d578c53c80b31a475239391a593ae4cf04565ce6bb9beaade1c1b8d26a9e5374edc8a649b5c99c96299734193754692a17e262914ef3c0c432e66b4eb913d542e4b24d2bd2f952a4bbe5cb92d55e1c9d8424302ce9be72fc3c574be31270ddf7340e63453b8ab8f8e2bd58cec545789ea586dd75bd0398f863fb6efea078a64f1ce9af3649d71512f234e9c4ee36881d6bc19d29c28c57f9d201a2ad684c68a4cd699e549c8446099e558cd16b6f2c0e06985a655bc22aeaf0c0aa93126e392dd2c35cb61ae932c9f68a9ccf6e31d499d6de1a8c878b17fd7f4ef7ea01bac5f1dd09de649d5d2bc7abb0c16be64edcc2ea35db17c774aee5aadf3ad3c1e30dc0f5ae7378e07956595db99e1b2d8d7263fb4a6f992679d084dcb65b8de9b6f24fd284cb25ddcf378934a4b519d39a641b (by decide +kernel))))))) (splitAt 131 (splitAt 114 (group 6 7 12 0xe360bfd7b64869b79827f5e2b59ac7acd59b6cfe982fde2992c0fc0cd3600a6498bfa6158a5599f30485f2dd94b9c5e6b436dab5b0f1821a9802ef30cbcc56c9d55a767926c5e0dc6f93a65b9b3549b2f227aa6c7e0d8689fc8d4aa4b066090a11d2b82d90242905b1703c56be335e214c52ab489f9f46995e71e48ab319d3 (by decide +kernel)) (splitAt 138 (group 6 8 12 0x64a573aefb509de596db786c643467798487a3657aed34094708149629bcc1e74c52b5a351a136afb3cb0d9fb00998cabbcce681ed8ad9247026ace10a3a9248da6a9eb982812e5114c16bcd01b3e48335024d8b69a60ebe005b8a55b5678acdc58ab4cbfd42af98d69c66725798c49f8cd6de7d6f35a6dd2bd9ccf67dc4c936c64386e0a95c540b9cd9317433a60ac782ab74266b63bbe64f0a6c94a674c099299fc703 (by decide +kernel)) (group 6 8 13 0x4a6a7e19bccd791aecc8762952e80ef2adb33ec9d70daccfb204d6992a9c158f1a75cf12ada7a3c99d5c26e84a48d3ac29c0f92b5e72c0ef7eec34186c21b3385d234eb989305a4dcaf35c1ca305b5a05cc6f4eb24b67d23184d92d9b813d2f4f498c96a574601497e474e06336f22c218ce97cb878f25a721af5f93d5edbf967ce1a3b0c2b15b474bd86d1d87b5aa581d765f266e9352f3e0135a7093ef69d0ced6959d7397503ce990d0bcf9c93b1b172311ab365bcd62974b3392c66f9cc71940fb7eba060cce48fb60b853c7237127582b9e3d8d6956e43d38af6b2db17e27499ad9c8d356744e94af4b1481f898a62ff6828d78add2c3527898dd22bf5a0c49ba6ebb44d9bc9310a6fb6f28dc99b37bca3726f24fc693a5ba5d8f3bd9b8d374b9ef5ed6bf766ec79d61b594999d38aec783 (by decide +kernel)))) (splitAt 136 (splitAt 144 (group 6 6 9 0x8535addc79aad16f9378e8ce2f266ebc1d2c5cd6e973af59aad0a2975adc69de95e6f4245619abd4f62ea953d79e4d94e87589852ab5260342e5357bd156997d996f5782d33a530e76b40f5a7e3 (by decide +kernel)) (group 6 9 15 0x2cb29cd826c5d4dd315b6d62e87b1f75d539abd31569aa30e709d6e99518131714f86c94df158a8dd0288518f36e66b75ba9e172d6f5cf722773c177223518f342e1e39e408196378ea3b1c224cf297b2b338adad8ba1c8c16e9d9855e79c855e6d4ebdd6ecf4f417215a75ac26d1fa745a14fc7e4e33a709b6fb171419d561374e540df164bf276a0dc4e51f252abe734fc66359a1356bd3b97f95aa5ba5d08dc8acaf54dc6f28afa952f15c2b6cf17b9af93bf86832e7a35191319a1964ade2cd92fde2f8a317a3ecd1d69d2f4c96d1d8f72c090b6c99c572b1513af36cd5fe5cc01496cb15d33ade6f6485743e38aad77595785aa72b72b5a972c91efbd918de0a78f149dd655d2cfab7b5aa7d1ea976e44c4841b54db341e0d61a235e788645bf82a41a3cfc998c945359de784eebb17e1771b918d6a97d5c1fe2ed898268755eb33dae36afc5ccc0a3a687e4e68acdc6b10298bf375bcd60ca1f67f343c8dced4ef37917f5b8328fe4ce6cd0330bcd3d26a3d595424b309eac5773cc917958ad59c2d96e948bdea6ba8dd3bb30543d8a87acdcb35b241178674bc0de3ef743e478ce086be581603 (by decide +kernel))) (splitAt 141 (splitAt 81 (group 6 7 10 0x853da04e4cd70ee27858228f46dcd56877abc16a579e70349a5ff817fd85a5fbbbebd3119656b4ca9735b35ec745f84d46c35d64eedc0b9b77a62926fa14665957d902e1dd06ad725d6e1ce69aad33d56c375a6136781cc6984d049be134ae4b0dc1d3b73826a32cd044b3f5ad649026e58b3 (by decide +kernel)) (splitAt 76 (group 6 7 10 0x12ad94e10d2cf3c94a11ed6e36ef2021330dc36a718b88ea9da81f5406f74af6b72c19bd2f2a0dafb74f4cc8d2b31b0b75980d8b053ef27b5a0342d46cb67b81c0ba50b70db19ba3be580903c164279b1634c12fde2b9654e85259abf7852bd5643c51eea5c85d703 (by decide +kernel)) (splitAt 86 (group 6 8 12 0x11fca9e4b45b2409d2aae2387b8dc8af2409d2aae237e6cccd62bc2998a3f392fd26b53ffa7e6c935c18d067623da66aa5c1d0226a4b1e6e925b65c38ce121a35f19a9374e01a4536488c59fa496f1fd4d9d8d86b57f5b19b725b3f0fd3a782e5b4b539a29b3b1826fd3a7454ef05a28cb187eea764a1ba8f49b0c624930787c4c17ce9ef2c5a7316413ada4aa78044e16a9c07c9daf03065ceeb (by decide +kernel)) (group 6 9 14 0x2319874f75c3341acc21fe24e84ee953c0aad93f5e2999bf385ba7b9e0e9ea3166ab5abc285034775a9345d3fd28b34666ecb67898ac866a6bb4d150ff4c1d0f116ccd62b21829f0160847ab5cf1a5ac0f4775aa71ba1e434f6f2813fda035a634fd345cf6c93f488026e58b35e6b348bc1ddb86d83e03da34ceb99a7dc2879c01b50f8182dd28e199a9ae0e51c245e0782299d3861c5dbdfea8af5bb3874b9edb4d85335a2dd2f3ae49f2b2d8183176090dba7b97e981bb365af5030053027ab80efbcd5e6364fbad5690cd6e00db0335a8b25a8e199a9ae0e51e29173ef03c114ce9de797177890be4fd2767cb278530276b5ef51a8af5bb3f57a0a64ae72542700eb92789b4576e199180ebf53cc3373fb3033a7195af19ba76e4a75b97ea1993e8d4724f55cfc18bfb1a03647a7bb3e50a604f95c9fb9ed43e0e43667f4c95468130fa2ab2dae78cd8aea393ba70695f2aad9181705acccf99ad5a4114e75cd7d4e9d1305a337599d229c3a7a17860724deb9a7d925049f3d285f4734d471974b8d098365b8069c5763 (by decide +kernel))))) (splitAt 146 (splitAt 76 (group 6 8 13 0x2ab1e05def424a9ad9ec598d04c821d826f99a80c47ab8575ded43cb2c581f6b72c145a208b9560b599f9d2c0e8582da6113480ec58170adc1ef234e83bf8db2272dbe372c9a55fce083c92a7f4cf975a0dabfc08fc98115663151119447981d8b75123ab16a942655dad7dba7e13b5aac0e85b2d4c9174260912ef581351d8d63cb2c789356e6b75bcf763ec6e97f49add6694fd384d0b018d3 (by decide +kernel)) (splitAt 81 (group 6 8 14 0x438755a0335a4435a1cc099ed5c8082789f49de84c39e8cb6ab72ee53516cb30ac8b8670b54cb2a7eab75980c86a215cb7870253026dcd1dbe186f35a5773cca14aedcfd30be7956d5bed48c4b9e6403d1c2a91e42bd50bd56893fad92230263ce1245edfeddc19eeaae209e564370fd9019964bcb2cdd6c2c737a5161cfc609bbe8f3abc92b796d51c265b97c35b97ff2fc2704f029a3dc49a8d6ad65bdbf529f8e69a0d138247835fabcb26cd46a37c78b8142e0b68b2cd5f6b57cb324d5e84e699270be2ed8986429867d357a130ef791e7c97bef274c16d1644cebf27cb55334ea7b6ffee3136611702cab (by decide +kernel)) (group 6 8 13 0x11941a47f49b302c11a64b74e2ddb8c962d476b0b58f72c86fa74645cd6e862d46343add6e12ad43c6b80c29cad1e0a8ddf6fd742dcbc5b805ba5467b74f63d5bf4d7bf4f43c0634d99da88d4c88f5305824034da3d8b366fb40eac05ebdadcb47cfbcd17d2c0ec92a22605ba74fb54aed37e8f5d96641784d58031a6c913cb721a2bb21a836582320dcd7dc9e7cff5c671285b1675b25142d99e0d79e26996a1dd11eff962e99928f18959e961b49923b5561b745a57d4fc0b21bd7cd73a3aee9d3deb519130cfe40b9dbd4a31eeb2d9a6241a60325b945982ea30e5e493e59f27e996e4372f16f24234463ce69906f192e799a7502e4b85f3b14b3626c91ae84f902675e397a882ee4e352ba16ccf0683 (by decide +kernel)))) (splitAt 151 (splitAt 76 (group 6 8 12 0x2ac1f67aed5bd78e9cac59ae6af85b3df9ba74f959ae163f2b048f75ac59a93e4bed62d968f3d3fd6cec7c8e142e579655bc862c899ed65daf3ce1b1e856b21f6d97abb58130188d1abd956a184e9a136ca8abcc9b2a2af32c4d8132ac16c0ed48b81716663f52ca9781826c0132efe360f53e54a9af74c91715a039ce170cfc68f7b08badc0f8454d49f0cb30dfd255d49ad729d5d264b40e4418d82756af01936c7b838505fa5d680d170b2a6c4eeb047ba300ba8ddee5955bacc8f789a3d4b03a16a3713779f30412231600d3e7bccf68b752dc316099eef9f6675deae7f1b68ffa6f9a3c00344f09c9ae57be640ec48c5667ce0643 (by decide +kernel)) (splitAt 86 (group 6 8 12 0xe543cb2fc0274b4780305acdecf52f9397ba7e80b90d5ad49f264997d912ad6a58b32504f1d29d12ad027fb5283461b34d4692a9f45b13c480de1bb30182723f55e04661bb114b92775b660ea36f845c59ae6af9e41c060b4ab04afe48b381f5b2b100f3598eb6810126be5e9980f9322d76f5bf2fb54ae345263cfd32ce699281e8816503cd396649b2e2dd8a49b13e55bcb225ed46bedf8302675865f2c4f2b4f57814e71bed10b66623 (by decide +kernel)) (group 6 9 13 0x128274ff425aa6b5a650b90d539130dbcb204217aac3981321ab7e24064dfd2445be1407a355b77daf459b64421771a94eab320263cc161967aedfaeb5d5eab679c0cd6882c9b36c8ffc9f3109789c9b1c33baecfb77828813518d77ebad755810265956a3649e992fa3ada01ef8da55f0694e3387cc82059d396739a24e68894e59ca35f952a5981365b2dd8bbb006cac796d16724f3207052b01ad4e4a572a719967832592e6b0b459cb33a734ea9fa68b9ab33e5026cb3c63e49b2c32b6d97033255ca7cf42c07cb5b70b35f3cc6a44603aa67995166fb66b906f540ea3669cb7627ab393af8580d94d1e9de0bbbc06ecd143d99926fe9caa8d01834dd5681deb54cb0e9cd30cfa40bcb3627c92501c658f0212d9fa7c100d4b3cc97fac140e2374ba26eccd654021ff4d99db33cb1ee9e19e5d32ce89f2a1eccff3cb6b80a3694ed7031e34f544f2cc09b2b1e5b459c93b1af3 (by decide +kernel)))) (splitAt 86 (group 6 9 14 0x74a5ee93e74dc947bf258b0ae4bd5c3bba4fbc0f5986d13d6dd18f70db4762e99e968a673a32b1f02cf14e848c26f9d170364a05c26f9e8b566cb252474a9fcb814f355b1421a24e415674d52f9c77b88fabe4837b1aa71067245a58ddee55f4dea40dd9d8d24f99c868c7f7b92bb7cad462bc9b1c0f037c9ecf9df204ec6d994f8dd9ab3c4af0e5646362b95a90ac0f4b7ac89dcd25f1825d6a5fd4fb47809ba9d864896ceae264aa7f8fc9ca413d92ef35f0d1184d0e15297e4d56877451f26b455cd331be5d22dd396cc86f56190cf901391baa6e9da65cd4609da71c0b85ab952c120962e29ce7bbb72a7f3922fa7f1375b47973baee6d929e638180f732de482b0cf06a577ceb70ef2cd5207c66a4f9225e4b7ccb74a61709b25a2d9df23ce19dcd7c893d27cd8f2b04a80e4811a4b619a5792490f381a1df7395cb320dcd3f5a9eb1e8c02675d6dcbd1546e95a684ccc129449c0fed25702614eb6e10d64b65ee609af733a82d53678aea901c8df2c465a284d4c89c39f8c15ae64c5cb362783 (by decide +kernel)) (group 6 9 15 0x28d6ef252429af780d22ef7e020d90d060534a623508eb90dc1cb365c533e170b4c0100e72a78307f97a503b3e97e5aea9fbd0bc1ea92c9e06e906f83e56efa5d17466a47fdef946be583301fe4b9737960b52d7213447e5e1649bfa6a340e881e4f2def32c03e2ed89ee748ebc70e3ff924a83792c29ce412275f0474dd9f2ce784e5dbe8cc6957fca26e960cc06b3457ef06232cfabc2fe9f280d6a48d469ae0d2bb730483772f234799478e07ebd2a464349223c1cb39a754c135038170115cbfa5eb9a7e947e983f9203e2eef3ab2ce69b1341a8cb3f483703e280c2fe9b330dac7e9e4a7de8b0b5cd1ef5e7d397fd154b29a67fac8980da2ec37eb2583a96037676cf95ef96e6b8be3a2f1723256ae902c1cb39a7c9939e4c69d49a82bf591376609f3fdf2983e8f133c02af940bb1675f2de409f2f8e4814f32879b794d978a236676305a2e0b6711837c7ef04f1de92be4caf1198c126ac5816b36c1e4fbb9089fde836ef52e0743 (by decide +kernel)))))))))))))) (splitAt 101 (splitAt 102 (splitAt 91 (group 6 7 10 0x7359b9ed66ed36ff795b4dc39370ce97f6116e5990673b8d28dd6e0ba5ca5a6d1d3990ce634db99e4cf0e78d76b9f29abd56d565ec8fed35efac93fc5f09eabbfd87381a275b92499a25924ce99ea91f4705cb8728b44b0d29ccd79b9dfc053ec83722c14936b94ba1d57535c9c7fca570b6ebf0a195d678f594e78f138eb224d0674cab (by decide +kernel)) (splitAt 112 (group 6 8 11 0x89b1edf75be9b8d6ebb9ae6977922c36f0b14036bde65e7cd7aa64f495a59331e63356fe1b3594df64de95d66b2b59179358b877dc9ed01e575b66f4af4b16623673e5e93cda3e928c93e9d4906e69ea438c4d46e9eecc6b6e6ea0ab7dac288e936121fbb1f91d6b11a0cd6293ee4c0af578f0de132721d0cc7ea672490f548b8ac5795e97ebb5eeb44df704ad090fb8268bad50c2b04f825f2b052b92cab (by decide +kernel)) (splitAt 115 (group 6 7 10 0x3353d15a47c275457d0d8f0a47caf3f12c344a6b4188d1398d41c967b7c61f27c3e0a94694da9de10d341d0c07596ad00b0379a34d56f6a57aa11a74e49daa771af97d4ec0669c1e978a47a5a0a771a797a0e1247c4e57a58288dd1fa469c051ca5af95a5cae12a3d1caa9e9dd5384431a6f34015725e73 (by decide +kernel)) (splitAt 85 (group 6 8 12 0x45c6001e0b11a95a5fa70b45653bf8f39b4d32f098490ef8ea9138f39eed35a6dfecc9e567b603cdcef24326a355b6fdd26af936670b7d87cee76a75eaa6fe3b4d4bd146643926d5da6c76532dffe9363b4ee2bd7f0d060b52b6cd8ec3c8008cccb266083e3f4e8d46957c2e0207537b20354837ebea6c1745aa55323cce9701e66074322e46a8dda71b78fb5ceba8d33fa9f7379aab5dfa9d17a907e6b912ad0e4755aa64f5943d16f34cb4a64ccab (by decide +kernel)) (group 6 8 16 0x159f225aca50d3d2eb3fc60637f97ff6023b1ef5963f1ca6f095a27a1a737043bd1b2a75f69d6d9e237666fcdd4c6837cc3723b2dbaf459ccfb82d8bd46b9301c1e96a7a03f1eae5ebb6dff7395bdaef379bd5dd647c34a60b24d46a5fd7fae9634c46d4d7bf8695ed6bdf24c173b88deac69eaa5eea7cc72e5d7853d62582d0daaddc6aeabd7c34a7aaf524d53d7e90d320dcd31503dce2ae7654ae1bba2d173a6437724d66b25eff3fab85c625b2b9d92c93a6ea94f863b746a53ab5593e7312ed69bb24e9aa595c694e49e2eec6b2f733afeb9c85eef83b12f113cf2678205f0d29eabad7ae49cd3626c361bdae92a839b64469206add50f95b33c4b4dda510d3a9d6d029e6cb25fd234e99aedb1fa9fa931a53326aae341546b5aad2d23856a7b67088d124a372a647d2e864ce6b (by decide +kernel)))))) (splitAt 104 (splitAt 91 (group 6 7 13 0x136a7733cd2ade46532b1203cc6b9e158ba708707e2dbce5690d3066b952cc6a1c1bc10960379af7b9e496e60b652f58778188d106f890c97e24c1d4be67a5e8d725c45b3f0bf1ae71269a4bace085ddcfb2f8b79a49caf03e1a8ae33648c33c71af89827a30b49ae3076349bd980948a05a3718b34b9ac16d72fca7d922e05aad0e064b3fc0ebab70e39381c2d55ca61c72cab (by decide +kernel)) (splitAt 85 (group 6 8 15 0x19a43d66f55c2f82f833db5982634da6e500bc9aca64c1d2224f321e817e4018d3904f13a798d01a1799cd9c13bfdc25fb98659eff982794e96810cd36e636e76fbcafc6a9f298272982fe4f968fe36f05c2f19b27013598f93c99ac01a509e0cd285c140634c668055b63f03c13c70942e00798969b40b32d26b9cce2b05d2b04c1336cc1753f4a6f6c982095c0634dabb5ecab74da45c13f48d6337c11395b9422e0595689d50add42f066d95dbe34d9b8c0e17cd633408789df150bb8f4b0c95fa7c54a1ee04c12472bc46e8c7295b73126a3 (by decide +kernel)) (splitAt 106 (group 6 8 13 0x8b37e2b778481e734ab82e68868ab5ae5c8b2440500ab11ca714877c150469a24cb2a0a7f9318ab587371a20c2d2295f0ddb8430af4b4506ea792d1231a0d2bc468394c3705cf86e258cd33c39e3f50399e1c6e649a48f3acc37215cc08abbad131bc4e18a45da25990930319a334cb13fc7e5a307238902ad6b340fd790051268828574331d24142f5ada69644b99aa96a64311f1709e50bc38490ad665ce9304c5612258f324c9f9383b1cd6a3 (by decide +kernel)) (group 6 9 15 0x227b2d9c46870cf1fa70cfb2c6ab0f98081d25ef64eb74a617baa9172b6a5198293ac2b01a2d84ae2923a57121cc9309aa552a312d2615b2a568a1cf8b26735ea44ba287caf721447a1e87490bfd6c659acd8d47270db6743aadb0a3c1cd604e12390af5a3d8e4feb25c69838480e6ba481e6f450ee542ad588e932a246aec5644f22795a0d165294e482712a4ded9bc2924c525b5874590f8b79ad789c6b91c96481425a2c69c4c54a3ff9cbc84932db89ff59a65dc69cd78945f6e34566ca97c8f120a55913a1e9633600304b7d8cd32f33072ac544be27861ceeb6e60b4016818f9412efacf160985eeb978176e60b1cd749bfd6799665284f72e1692e5dcbca6dc048115775c2d13fcbd5b3cd0d046d706bb7341b85cb30cc130df2b1593b9c4935b291721e8f13e790ca1ae13eb77e539604d951957a5a13 (by decide +kernel))))) (splitAt 84 (splitAt 112 (group 6 9 15 0x6e5efb3d1e19ad92a4c832e562340f5c14e91ced372bc39931481e07b5e6fa5e2b068cdf2e78a640a70795eacf77a0e794e175679b27e98911d6dcbc59bd63cc99d8debdc8140ee0b672270dd398c936e8c5ae187e9ea92d938d6ee9dd764fb537d8e89eadcd64cd324db24dbea66fa268cb1da877e670cd99fed2ce5e4921d8c930df99c93d4d77c9ae7e4d51913648d1c8adc549fe348e70b255b8d33ac39c57a3e592e0b40e1de6f520a4ef1ae1dc867b45439e562cc143b927c9ee72f32c1d6db7f990168cdf229dbdb224f2b326358379f26f8321cf566d964f3701b8c1274a2e01ce0b0e56b5e5311a09a188d34ede1cd6b2491f28062cc1217badc39132b32645c21c8649eacde074ae17321ceb397f733da655cc698ae5e236199e49243926337c8393c4a018d6dcc161bd05dab58019a978cdc26512d5e1cc193c112bf26631499dce2ab5a8c57892b4d8a4b7ed68cd7f342949ee5abadf0cc572b72d13aa35e4d4611302cab (by decide +kernel)) (splitAt 124 (group 6 9 15 0x1144a36eaf95af89be686c5f16a7e2a4fb75926347c86fe4b8d389be56fa1c33c5838d1498a4cbf0746f472182f9d184cc698da189cc156c5d173f09b45278a2073b9c3bd7a09628068cfc6b9f949c93fc39bae330ac872cc92a781d54ab248d7d1af3c526fc29dc161851f71e93652a4ac530746725c4dd5518205bedc3be4cbf630f54c1c0046cca6adea384816f326deadea19675af7d8f45cdea4ed0be9865b65b1b2e8c9b66376b8265c28d6f1c4c1896d5992a30aa46b3702d2be56601e4bc4e2690fca314d36f2598dc795ced66f41ef23b826eced218ac9258e3cac9205b9c182c961dc6fb64966d0e068cd76970588a5de8e55eb24df61b0c2e76cc86e34164982cb35db25b8c2b69aa0f30cdd74ba2e03774582c2239260a0a54c462e39661944b98d3f2ed47bd6439dad7356e4964bdf5ce99d66b334eb2e5d65472391a07c335ec3d7834ae6b (by decide +kernel)) (splitAt 120 (group 6 8 12 0x1626df28feadd7c35713a03b683572bf42f3850e5650fe4e472eb37caca0da855b268f24aab96a5927ceb45fbd1b24a847ab40e0a0b07a1c9113bcb8c2be668b99f240e588d36ed90540e5c052cab455bd73077252ee6d9353d182433d5fab46c358ba4d25eab7bcd84f69958169372f2ae8983c40dd7e3ed7460f1fbcc9b60b67d00f1695e3424e02f2420644c2b1573f55cf166646c957795af22493fc870311cb3 (by decide +kernel)) (splitAt 128 (group 6 7 10 0x56711a496c99bc96e2fd79bc0b1a78c9681e34d1af3e5e5fa63b43b88159be09810b379badca6872b8b7f12b364dd701e8e59bedc552f27d9a211b54967837db9799429d70192d92ff93af436ac0bbccded78d28c166f6bc69b73 (by decide +kernel)) (group 6 9 15 0x2b2d457b77ecc9c76c9ee37d7bed0af16b279b973c4af7e61778adf32dd6b64cb7e2d59bede3f133dc38ccff21de49bd7a35cd7196ab53871bbb2b2d53870298ed56fd7e8e59f66b6e8d79de496e4d92cbbc56b44b70bc9e0b2cf8b25badeebc255b910e99775a25a59f14ab72ae15b2d46643a195703c48b71bf12bdc1415eb0a551ee8ceae59aed7cdfeecf75722303982a37848f01519ab3cc91d18f5b97ccf46fb468a365b907e699252bf37963b3c5a9dde4ce343afc7d955ae4e49f36ffb3d96c3772caad6ebab039f33ace2be43990dd4969733a62923c178a63526953218562905badc36dd3753aee364b15f4c3274ff6d1f990a64969a54fc6f71aeeb72e715ab3eae59d9f436dffd4f0ef65af381bedb50efccc16a52d52b9d083734df6a1d89c279bbb38600d286b9dcfe52bdfeff9a8d83dad3725a74c699738249345d23a817e469e56fb42f654ee23418e4cbcba9d92da1398e78b8a95ccb55a0c7db4cfc9bac73319a547ab2df981481f667bbd0d33adb980dd72f96ffb60b811266b5e7e77cc3773f321cf9bc26680f09a2fec0a6a72da070a0739664b579c0c46c17faecb2de8bfd715aad4e0b439c0dd4a3f24929bc6bfc9254b052ee0a24e6bb504ebcc853118d36e783 (by decide +kernel)))))) (splitAt 80 (splitAt 124 (group 6 8 15 0x1120a2bde05e5e14aef326db240b0f14cb703e04665cc164f9745b29132f771ad9274ca74c46cf301f0ef2bc11a4ffa5a25cb7c592d39a2a9f2dc3bd25af2a92c878bc3463f35e260496cb1b62a072cf86fb786dcfdef0ee4364af3caf2c46c9457221a13964bc919b4dca7202d925599364cd3de8973d09814b705798b3148df2353270af548bacda91627a77c4816ac540f79936c96c9f06291749a1ad5f8f4e603a2f5408a92b25b99fb38c7e95cf9bf6b93ee66f1af148b649d25803e1a0d54bff272be4fa54e19e7781c4f8e72a44b34afa67b90a639891badc2a1b2a8332e2806e5828de8f9ef8b15c0e158bb30524953d89b30077933d8bb30c88cf06198a1481fb98a70fb5a0366749b3f2adfe892ac172e99da72f32c1816e3 (by decide +kernel)) (group 6 9 15 0x3b5a86f0495e6704c733481769c1f8f940866d55ed7aeffe336ab140bf2619a065a0fcf595e32cb3c2d9608235c9798b3fcb2e1705f121cc69d5987414c1b734ad97cf0b8957d96afc7b2c0a188d79e660814a4e578005a2e47f8fbcce73a55a1957ccf182f895677c4d0aeadd952b4513da6e3207d179516e804b95ecc0c4779ba1f0d238e50e2581f992ad960fc7b304745cb322d06e25c8b255b97bac12195a22e59d653681ee3cbc5265b295725a13ccc1ed5dbb5e3798d43f8e0154962364f19be5d291f8fbdac7c50a725d664f4e6e3164a446f978b896ae4b11d253989cad66907f684e6344ba188dc630d12e6b41b73c572e837cbcc81e3492d09a2e33ddc95971e272f16744f33c71ad07cc977838d352f1fc9d71a6446370f857ee9dd074312c92ddd73990e703452ac46234b904dbfcb149ff0c8cd96a5e25bbf8851678ce6b5e67b72f6a4572caa9446876dd6b960447828772c957037278e1f102fb3478a81b8d13896e799a18a5dfe9acd8ae062329a23652bcdc6a912f06c276b948111e25c04e68396603 (by decide +kernel))) (splitAt 76 (splitAt 90 (group 6 8 12 0xca57b2f8df2f9066335e6a3372d5337a8c09ea817c2fce10971b5d9d405f6b73c732784cad12e09817aa3c9bc401769adcd4695b28b7c9214c4f84492cff01215a475c8e6d3815c2b5591ae4b37a955bd623819164924a8e130386cf857854cb3b7a8550e40c46f5c0d15a433c8288f6b5512e125459b94c8ea911a8d76e170bd00ad7bc39c0cabb1a446342fc2f850302c9994db3edff0984f56795241996aa05f157bb70c6a1d1804fc983319bea8c29a8bd77fbb2d868b256a774199605e2e28f344c685645c0cb30795b9fb2d5e20c99be4b6a56eb5c981372d86cde0a1582b2d4ae150625bcd31af588d4603 (by decide +kernel)) (splitAt 86 (group 6 8 13 0x1085e5445f08a6cdf8f33dc89055371272313378cd96faadcc0bc2d2b466fe3853abaa3302c2c99de5c833addef8198db2e07897b36afd531b03da7ac472a8a07ed2775ae6615916637723dcb8a4cc6977b630dba11aa4ff9b0d11b8cdad4b88d61afcd39906d19b654bb8dc67b7cd6792ae9c8549857b92cbde47b2ca33dca9395bb4c911dbde8cc4c005ae591ed3988c3335035888f0d76ad7b5f27148fe6fe4ed75badfb781772c19aa7afada05cb98d36caf03be66a7e5424d5e5ccab81a973346ff8c99b64f92c4e66b8e06893dc8f711ff26cb8b35295a053b4cf166a4fcd3989603 (by decide +kernel)) (group 6 9 14 0x1098391c97a47a170aca67b61b91e15c3945c40233812ef8c6522c8655e2691e26f0d6a19856637cb9ef97cfd332db240f89b9dfadbe2a72fa654ff297828ccf9f25098a45b93bac153cc0d008cf35bc12915b815a8e4b8da790daadc9be0b5de01735193339b35d4ee55dd2b84c1702f1b50996daef234398f12b24c259fb66845e25f4cc499cd73c3feadd2f0501a214fdb6ebe1ed62b54f7473456ed37e5de6b498a3e1856a92c8578873638ac92f1425624e46a346bb92f74bd9499e172a25c2b73c7c52ae24e09d242f1e7db44f0be5456873dafd4ab98cb9fac37dbd6f5daa472fc35dbd780d7acb9a968349ff896ae1300ab92d16546be59acf1a65df193b4185df86d749b2126bcc92958dce691ff895b5d24a8f7b002e1c29b6c4ac49e2967cef5da659166b973eac56967ed6d9e972ee4cc2b5180e6b05dc8548f575691ec773b5cf23a530226eb903d2bc2d12eee372144301a281d13fc0a6b98387304892b31a35e0616bcd3689e2ca4d9776f61c689dcb9608d339b87db77eed344605a73cad12894ca5e04d899252a92159739daa7891252a26e172a39d2cfcd6159532198d166f4546787ae666a9371a65f953e639726a5c4d4491d86b9ec4d4b1cdca539f0d5207753e1c0f937dd988c06b5cb3 (by decide +kernel)))) (splitAt 112 (group 6 9 15 0x3252f7201c1d1134c9b9f9724836ff391cd13cabdc95f5b76f9a641bfcfe7ab04afdad899a4480dffcc9c992072ac2b3ac1e1b870279927dc24bf6ca55c97b986e1b61b933c399728738569a1cee7a8da6f6f016b73f104cdcb1e7cb893bccb849df80681cdb9f9649827919f19a92e608a4bb99dc635f29f3d40983ab2da37e071d8ed4e6c900923c06992e04c5dd8d1bc9357ea52980f058d1bf042a5724d5603d0deab275294c078bb626cc326d7eb8a4cc116fa0983340e559d6cc32056a39ace6fb73e724e6db3e4a9dc7c90af9334e4b13666d7232491f6f752ee15937876f0278361ae0bb92599b5fab3314eb0ac0608102fc399e540b97be253ad170015a8e4bd57ef25d33b569f753ac538726744f55ce89dadcf44a8dd436ed7830269358bf24dbb33a5766e725a49f8a3da05d861580f2bdc91f8a0311bb7e2fab907980dcb05dbc8f00a375bef67b4eb17dac9247b38a66bdbc99f26c7fd57deebbb5917835ad124c44937a26990261b48f41a5403eae269f04690a2e4cf14ab88649b73e6a00615f2700a7c9540324b171249b45f2b248cd02f95e86c377c90da03b6da4d2bc2ff2e5b4f8170195d4ef6b31cb3 (by decide +kernel)) (splitAt 72 (splitAt 124 (group 6 9 15 0x4dab78854c24313f33e5818a05c96d992437527253b8abf0abee312f16186ef0915606c9b62aeaa3d26d340b92d0623593659574a5f5205e12e6e219aed9380edb55ec11d49b3619f17c34a6a36a9cf05ae7e0ee12bf52a1cb4a78c28136af5d055ab1dd19e56d17cf5531e530f2b84ae694d46b270e97d57a3596b9675e98f37055795bb532aee8b231cab70da04de6b8f0694e69906de68033c76ea406e5c2d71299ed327efe193c5e0eceb12e5394e22df959b5d62bb593cd78ae190f56aba6d50e5eaf322a1a6f8779b9491cd320dbcdf51e6e79d625c932da27d26d2636ac14135c0a01560eb0bbe2d5f3c3bc79da5ab51c9735a30096a8d1804b54784e1aa09f928315b6535b96a5d86a88472a79a641b79ab354675cdec96ac6e635fba8d0639e05c3189649502761ae0a9b36d9cd71b45239f2cdacd6a1ad9571cdb3f1a6dc5239f2a744cc643b4cdf870233dd66fc3b560b0a490c12ef696ae6b51c20557c300092995725a26c73f006f5ab8cc66d9887037b053251f23c234da3df64cf08f76cd86e1f8771bf3d544e27ed9f27868ba6eb631cead3309639ef1cdf122ba2795cb3 (by decide +kernel)) (splitAt 132 (group 6 9 14 0x85c3817852a92f158fab7a9bb813418299d734951b573bfcb41aa792ef2a315daab4b3e43819d70c38ce15afab75b021409e0f8beda6786e94926a528a4d95bb99e8354725ccd36ee29467e3ddf8ea632adca5f89cc4b41f3351ba795c095b771cb90132ac6032409de5974bc936e6ccea7badfc254d4f64b92033c12992f2423b0a6c9cafe29287e625f08e6d1b7319aa7f0559d735c26dcb2592ada714992b73200b7dd93c71cd54dc6b5311b0dea6efc9c6ea4c729cc6e6354625a0e17fb9648f65149c395d4bd974b54873f944da7589635d363d15749a39f7190e6b8502e3923f8ffcd9f975e4ab9c608f86ddc4a1a2e497bfcbcf2b89454c866375e5be64bc7367635a9c936651d6a6640b9d39a649ba5a63689d0d44d17c4d956c7fb45ca3e49da2e47b366a9b5faa409837a5ae349b44f19d53ec9b784dbe26c73fb9c536e39bb8daa5ef41be0d9946e2b61b55dd5d980df2f7cc9541b361e578a64a216029ea929a47f954af5387366ccc6dccc681725cb3 (by decide +kernel)) (group 6 7 13 0x10c9f49f2eb6e225e305e3bb9f927ce4b41d2649cdc67b870292f8bc5d9ac7dbdc5d3861b7927df2b7c9abf0fc9c3e56c574d33a12f940bcae06e724f9613acb3fcad4dd6d9f24bfed4a0a873725cd7d96a61e55cf51cae3c70ed4cebe492713ecac3e2cf9cb30da0475e67cb7c8124eacbcb63bbe76a74e207ccf8b4522eb9826543b5a9ed1de0965c3e0716043e72cc8b (by decide +kernel)))) (splitAt 68 (group 6 9 14 0x29a27f9ecabce4b1689f83548a6f300825c4b366089fe34196da3c28bde92bdfab4da279007009f2581365044f73cb227a8c09f8e67c58249f1950a81fafd555019d7434675e4bf7830265b646c8d626334abe75ea4efc1d8970e0927cb6dd3239b92db9b2d27ab8cb9e75b4d7efe7c1af39adf38792e373672aa3746100c4b51b7403816999bf8f00a3ecd1fa5ececa14b3f16d36db410099203c2f072cd5257c9e0e3710bcdb38c11ccf17164b5e29e082c70409c978b83fa5a9cc1baf3c45407ccc4b419168f376510bcd970a4b4498c612af3151533d4b038a957a186a3392e540fa04f657ee3c46795a0e26c0c3e26e1f83f5e3caba1b87b574ce5f44f0e0588d94b1dcbc3f46d956e5de54162bc196d3642e0d4f99a2348365c12c430c072ce468d0091a291ac075619f3c93f87b28dfc5eab5e02d9de78f3eec927fe0ff0fa2cb9ab39db0a07f3cb99d3c51839b6e94c93c5eabed9266785b28d6a358bb2599de4ce7b546e47580d8619dbc93218fc5b2e1695de4c8ccbcc73b6d29abd8bb30075b54190161b7c3e4c857c69b76fb14931e2ec8376dd6bc93acf133a95bee143be387fc2d1934df3ab8582d0e78bb6262966694f0735933 (by decide +kernel)) (splitAt 120 (group 6 8 13 0x3c713d5227813b502e275e6c354f108f8f9a04c4be678aa7ea48f44c4ae6902bd6b54832c6578aa7864b3ed781046f8c4b41cb3a4f3292bcd947254430c81019c96192be4f06fc453c93bcde56a77e0bcf179863078e4dc0995896d9c5b79aac6b7790ced3d78b64b4991ec4683d5d56a693da2bdb3b7b1f46778ed9533d1303c06c9e61156b2af195a2ea209aad3389aa772667a3455bc4745b26f3fa72ac56ae93c5810f9b0dbc8ad2ee4731d132523c67c62af918d43d160cd4b4da674025c2aa47b24d13b283badabde89bf445588c072cfab (by decide +kernel)) (group 6 9 17 0x1332789f2bc4e06d253bc96234518a903bb7b5d0036b1e7aaf7e8b1e5749d0058def243e2d938de111b1706191e56c9eefeb55b249b1b146f0d26f1f34c8370ae475fbbe2a9d27ca95d56c4cd3a9019d625c385cab549b1715baae0fc09b96a5d738c8664ddcaf529375205e69906c72adc9b17009a953cd3d48e559936d497385027a1b627a9039d62592709951b8d77b556aa6980e1adc04a572e47c34a6f91bd55999a4eb6581671db91b24a9c09181ed69943b30c9830ddd2d20fd96321ba2c4f870b8a6589b1cb96693ac4ba2d1dce37867b9cad161ac4d730cf939586ee1c6f0c863995f0d72e7aa55334c837eb292e25686f98c36ffaa372d8982e79d625c9369ad35ef4a58d559bacd3ac06ab6cfe7ca56f85f2d0785b64b85b7abdd75eb56fc3a21ac69d24dba38c5ac5688c61a70a5493f34c83f8a75897c392e6b (by decide +kernel))))))))))) (splitAt 102 (splitAt 103 (splitAt 89 (group 6 8 14 0xfcd29f755266159a52f4266933d5479e978897fae967bd2cf74ce1ef8bd1b4dcd693349c93f14b4a94e78adce6bd6035daaabb6d77c59adb5e16a95933927e2940734c8367342f21a0376fd24ac6b6cbd731faaf325ac3f3d7dad77e3c2b266839cce6e986dea6694ae4cd098a57c569b0f177aae50b5cc689ba1076a5e85fe866a970ad8734d89fa8d75583e8bc44ff7aae9faf82d862a84dd9e21790d63d8fd31798f10bd06bc0a7d992e5366fba653406af31da1794da3c19a93ccdf7e3f33e3b1b0c06ede437cb4a1ac8b (by decide +kernel)) (splitAt 81 (group 6 7 11 0xb4da60b39a279523ecf2ac313d0fd6cfa1c6bcd86bf773c121e088fcb35f511fab9ecb99719ac92789ad63ce12276e6490a25417a5da5afd5b2e031c99ed9266e36c9370af1207ebe0ba4bad97266935268d722dc2930cb7d5e9683 (by decide +kernel)) (splitAt 113 (group 6 8 12 0x726b60b2b1c9ad526b5ce426d8ecd2a59a4c904e29d654f6ca9334d642bca4a11e967b58f15f822da3d2a975bcb37b952f145bf95808f8614db34ab7a9385bc2b23db11873e50ae3445a3cc0c30ac163b5528dea922e8795fd60c1f37d28e52b3da03caf46e0d7ee3faab856aca68dff7e96564b69686b5a967b40f41d69686b5eadacb0f19a93f4a5f6ac28e6360b0194d29b45e034b777af1eaec3fac4683 (by decide +kernel)) (splitAt 77 (group 6 9 14 0xe9a4df1ffd7a266b44cdfdcd57e913e287b9a0a9deff5d8f154d1c8b1fdb0fd77355d87e7ac91705a262a8febf161933466b5dbd01bfc373555e197e4e0b4a844c355224282ca697743e8ce6fd227b982d22bdb8ffb3aad1c7f7e361de6d24583bdf56b0fc70590d32f8fdf0483d1bf36670378317b4bcd9e6d37b997ecf6d7795abcc4bc7efe3ce7b865e6b99bf7d2a0e869cd12c7048a8f059edaeedcc8766b4721b1b7b9d8d12137c6c354d1f4b1fbcc6d0d06dcc46bb7fbe8ed367ba7741c16fcf698e4abd55dfc7255edf6cded355dafd4af3bbfd2950cbb55bede998d66ec9550a50b7fcf3b26fcc728368fa5f95678550e4d98648807ebe84168315abcc87605928a50b1cad7f1eaecd4aef4cc9c0d3da23b34af0f69933676993ed3a5af28982e346b6a3278ea767374bc9e65e57af5ef69b1c9f4309e7ca65d96bd0a3e393248d87e3666434cbc6dee767c586dcda70921a8354d1c8f29aa9b8da73eff18fed54e6e2c3faf4639d48d6dcdd55499d045f241b9e1fd763aad4b (by decide +kernel)) (group 6 8 12 0xb4c1eeabceb3c27214feb7efebc7a96ab8c9497eed369eae0f9cc5365c66fcfce73696e3343a2579a178993fbd8fe92e79bd4b1e4ad9cbf3c601654fcb69a65e8febc8f15a64e3ed2ccd09da654abf861e243debcc991743acdf70ae146b52bd2ed369126391e011b726e15ca68febcabc24b3292a7d5933852af4b7c6c3a1a0e16da4abc12d2cdea8ab7e63cacb1da6bf732605c166982556a26ea7857991ef4b5795f677e6aa2b5ef417cc061297435ae4b (by decide +kernel)))))) (splitAt 91 (splitAt 92 (group 6 8 14 0x52897a0fdff287aaa1e2340b8a72a84a5b169911a6cdc5cd126936b720d03cdbd2c573afecc7b72b72f426a41a536e363db4cd6ef66b96a594dc5860b746e3768a6a96dcdf9f0c462b788c9b1f1c4f8ca59a107e5589893bae269528e2b6b395b8e9456b9567af7e70cc32c0a378e9c736bec42c4764f8663aca667b977ba6879e41bae85866eba1ffcc39f650f8da24ea6a1e23350e11fe87c347f375f655275edb95013af44e8685e1683718655376f11e5643 (by decide +kernel)) (group 6 9 14 0x18dc7cf2aea9b188d5215d852d160cc33c7c693e7a70a9d89ad07eb37b523b80da5a59ac47434283b759e761a0c066a271dbbdc2834c0199e62899bbc198841d17f94bc7221ff212e23d491f4b14f2844ae869a34c49a0c99f564bc310a619f127c4cb9ad568f55ba05385f3dabe375e52612999153c7d9639ac8b1dba92516daa946e8bc6498291e2593371d2f9e481de7b0ab98c16fd7227ef6bfdd0f039a91654c874a57bf7f3c5715bd789715a47ca4af61f0c56a7392d074b45698cd4860a4cd5314b399d528790c8b719adf76eee7b52262d7a11d36ee2364fdc3553ece74c8b74fb7f0c3e18e7b2dc8db64d0b89a1cc8623a1fac9e62b243412941a5431b0d36e43719cdece265a51a9e225ca998d120d7f5267a3450390eebd2c56a7725a3f862b4866366fbaef26dccf0239a236ac32ca40ab468e471a6dcc26b907106e5e05d67cbe5f5589f66f77b3cdf75c0d5345d069b3852cc8873318af960b51b9dd9701a202bcf3c48670fa1b7321a17a9358afeb15fc867605ea41bc9f8ac79bcc6d0e2992446fcc96a77baf54cbe7433fb21cdce63f1e73 (by decide +kernel))) (splitAt 112 (splitAt 76 (group 6 7 10 0x2489de6f1de69570ac868c2469810d6b8dac7b5638d6840b553236055aa4af11a35b7331aa5ef23db116ecdbee430668b6324382d66828d6eafece502b023d88d1adbd73360b11f162356f6c8b311a83459a9341ab46301a430488d1acf588df672b68988f4bb4a7785855bc1566242aef9ce6956f2cd85305a229ed29dc46998a949935ac2ba5124a56bcae4b (by decide +kernel)) (group 6 9 15 0xa179f78519bc8e85f968937d5a47466b3e7c5fa85e7dd4f25c3c7c9d8f4bca9131cf6fe9a97d160b37f93662a4b8563cab8b3e6c972f3c1611f0b9ec588dabc8ea705ae5eeb2ad49b0fd64fbc95236b3786ab63d86a4c3319caf8fbcef1f15eb94cce4bb1993bcc10325c5ba93052f35f8a3669b1301cd73905dbc15c6a7f29aed76f26224c945f1763bc82a772e0a561c3cbaa8fcb9aed7721ddef4a7231345a459938b8c900ee953372bd2d49865abc9e890caf3f15cbfabb701c97059e6120d35e72c4c8bcb9ac11481c57735cf34bb4c9369dcac59b13ccd1e45864c9f160a084db4fa8d01e2ed898229a2dd999232c5e684f0a8bf7766430e694098cb6486091adda6db24714bb7167fcc15c713caf4bbe635c247f0f7822ca5f35893ae5e2340ee0868353239bc4d778a1cf90c13c4cfb9302b14fa80caff5038b3070bb739ad473986e296e6bb66b948205c5e4343fcb864b355a2ca5e2cc92148ca575ccc8eb97a50d6492bdd77b82ef782e421715e9663 (by decide +kernel))) (splitAt 115 (group 6 9 14 0x34aa9d7a3d77847b8d1ab3e6a90a51c6869890a60ee68a654e98d2867cc546873c4c52340572e37dc6fd85370ba1d17f5f666f551a6d7a8da21af1389c4c563443e27d779ebcd7ebf13bcc5619ebe4f51a149ad06aa35ddb8d78b17c4bb36ae0b14fed5645f0f5fa43514f58d3bce1e5354f27c2d11a0e8b85f1093fd59f4eac1695f17c1614d18616e1fe36aef2210e6b85d73c50e359d3a180ef20dc405703c2713f5c9028a7703c97d7cd20c549223d9a9dc4e83453bc97790490c4817e528e871590d23a08cc57867bd13d71cd45988f13a5f1363b3ae17e15ad105321d0cd4922dc6998eb9f66cfb85c2bb93503dfd215c3691c2b538d3151592fc6d5e730c91f8f401b617c617854be283aac0725e77ec95008f688fc01e4fd4c9f45c16391e09c54863b54bb565771f46166e43a2c1511521b1311aecc4bfac669d733cab8ac6d33f0c828caf05bc74e09c52805982c13333cd463cf3347c6d3a6a99aef58d68dbff8f27aa7eb09b5427b7fa772a41f8e86c3 (by decide +kernel)) (splitAt 85 (splitAt 124 (group 6 8 14 0x3d44b8e4ebc8b6f35ccdb63504f54db229a0e14cf1c7385a3047379e47227667eb2351999312623456668e7f2b1c88d2bf265cbed2d4234e6998ae39d31d2d49a39f31c295e8c61e56636db19609ad474c47c385aa6a3dbb361bef7caaad998a99312683eac144ed7a5e0ad7a33d2f145479c8d91aedcf995f5ce532743b575556fd5f463b50e2036ad7633272994936ccfb533c79dab4d1adc36cc87734fbade635060a23b1b570ad7c22584d320daa1ab626d9cade68cd33ee7633647930dbd5ff28791d5655b0c2b25a7dd6fc52cb56a3110a555dc16bbb57a4e978e27a5a57bf86345af2b05056bc478582b782a9c6b69a43a8b8979db45c470cc9ca5121b568ce176ea5c338bb5c0917bc79936d399177af1af8424e568ad2afaf2ccad3a7cb49b150ab4e6234a949f0d0743 (by decide +kernel)) (group 6 8 13 0x2cc5f07f14745ae4cd838d70a37aaf8dab03c168bd945cac078e0c7295e970a871bdaf85324e5abf1e733483701b1441aaa52ab3722e0b9563b520ce7735af8541ade459dcf9867161e77148f1696b50ed4e4e0b018e4fb9a407c5c36a54d7a5ca89387b765f044e88b2416b3bc03e73956eab5cbd170be2e99a5cb99783a6036cf01a69ae5e8f32645caa1f143e32933c0af3639da2c19f0d970f2ae43e5b692a69cdc6d5e3cd9b7ce395086ab7dfcbd9f6cfb55ad352d6b61d0cab (by decide +kernel))) (splitAt 82 (splitAt 124 (group 6 9 17 0x4258e8b9e47aa3c72d4bc28f32b2cb3246dad91c25eb7a62ab4c53a54b0a5d7d2a9c2b15719d36268a89e7e54bb1c9b7b944f5764f127ca10a369f0ab7533dd396a5cf262198e750f6c0bc72a733b8d899534646e739da678a43779af7c9d89a644f95f562b473f6923d8aa9eead9856f37dbbcdea6f36460a67e0dc7c34a6aa55d32792ad4b9e75294ea6a67ab43c8e19c28dfa9326c4c377aa87d499334dad41917c3a2df20b72b5d74be3a593b2699966e9cf3a61b5d4cbea6c9938add197459e61479e0ec56e8d3099ed590d29c2d5ae135ca3b82957043a639a67a356983b1cf84a78bba53ee7932e56d831743cc1dbcd7be4691ccba9a7cd29cd362619c6cf0b64e475350ee598df3b0c688b12ed66b89daf8da75ec6e0c6b51a37bae1dea8b49e2a78f2ea4683926e36b834d58812571cbde3cd46d706815ab20dcd32ca1d99c29931a74b48fee13887549575398cb29ddc0ad23fe364d89ee69532c4c8f6a4c47e979b63f79ba4cab8c746be47ad985f3b5ef1af82d23d873a5b6dd92d454d19a8c8743 (by decide +kernel)) (group 6 7 10 0x595be96a8c46ee436a0d6b52dc6adf4be3a503f9d0714f123dce8704db91ea331c6dce5660b2ae99cee95ea6f1e8b5adf2f971fad27d68b71e70a9e970a60699699ec323d46431522202ac4c36820b0d89910ab1728da53e1e9c58986d22c4b55550a6bb53ba1c8ba2eeb (by decide +kernel))) (group 6 6 11 0xa943c094b57aba5dcf9ef236e6f2fd754eb3f7f5759e3d87558f313967cb6cfe72b7d5df374ec427e94bf0ea6bae97f435b65ab21da552a921e8acd5e3cd4663 (by decide +kernel)))))))) (splitAt 103 (splitAt 105 (splitAt 86 (group 6 7 12 0x5cc1f4fc60f43653cf8e022a9655b2d9e09974a076af05e8f72b98380e558680e0b9ad727dc76e34361f67958679839298cf6f9e53a3c6d9732553d7307d2c79e91e0e6cf36ff15e67a7c5aede065cd59bedbc989adc603c48cd326cac319baa64d80b30747e12b0aeb2a449ba7e532fe35ac1d3b8d63f8f1994d03b2b0c2681fe3c4a6d936536703b2feb (by decide +kernel)) (splitAt 92 (group 6 7 10 0x3558f6745a1f2c00746bcd13218f6745a182bcf860d7395867b4c9e38dd7bce5e6e33b19e5ea0f43fe689b3e6f49b67dcd9705c0d83d0f8614dc689ec71a79b67452cff772e875952775ad527ce8b49f1dd6bcc399cdb5252659715d7196dfe898e749bbe8e35f1248d87b98ae64c2b (by decide +kernel)) (splitAt 84 (group 6 7 13 0x5260e0942fcdc8bbcad3244bbe66b62f35a64e179b91f99e6e0c56b932703be799e6e47f8fe614d9347e65de736ef5e719318731535b072659f15e56b9fae543e5e51263326b903c1c9917d7379937c527dd720383f84cade4cc5681ed24cc736acc36e05cc5e0383da74b9332e78f3703e2d22f1d0c1bfb5b53b266e30aeb68035a2deb98cd0bca90864d2b (by decide +kernel)) (group 6 9 13 0xd9ec91f9942775d1f113d8e08b7a4b1e2b4663ec957720648fd1f3389a55e3297e166d72625d0c56f0d36413152fdda4ab4c957c5b7ccc36d6615732605c96895cb9e03654ef8c2adab820e1e4ce89a2594050c4b5e705d26859f8791e636c9129de577be33039b382c19c9b702e55cf0464e13cdc8fc0345ae4ba498b56aedb7cec3a1caa2da380e0b4222dbe7376015c94575b826cd878591775cd62a65c8f45ac79a19a6de2b98c2f9585ae7d258795cacd743b2e93adf18c7cbdc78ede27e5526cb053be67cf8cd7bb281d97c7659b345f3f37f544edef4e06032714c103f4e641618e0b9678acbe3451ef49ebe92a565b2c0bae8603a5f389f47acf5732fcc2cedef5c66816c30ad2b6cfa95713eca86b9a187d652b71bcd2af47bbd68a6d1e5395d9615933e59bf3225f9c332b1cf479922e3c01e2d5c9b7e38564ac712d2b81b45d96e7ee34096b913cdb8564ce0b8c8df793268a65e2bc168b7068330c8de0de12a7b9763e62d799e6e2b52f7250eeba5cbc296953c48d20cc2681695d9684f8b (by decide +kernel))))) (splitAt 113 (splitAt 81 (group 6 8 12 0x93d94250fd48acf3dfb294dce5207e9aa59cc39cd6c9444987058248b3bc1039dcf689e0bc2c96a6d8e6f07bbc1695af39583d93ade8f14b53cdb9594bc66b95ab56458739667348b18dc41b63b41b9592d5afab6796414f329b07e336e2562953eef1137facdf04cd39de2909fa84d6ee3580c39e96737af0bcf69378ac96c9d2f26356836787342bec88e6b39a0d5af3c41b212bcf066cad0e37169cf04f75bb29b35e93bc4b7e6ab479aede2f354cc0683 (by decide +kernel)) (splitAt 130 (group 6 7 12 0x1ab4bf125cf256ce2fc676c3717e6cd69a96c340bcc8e5cba6f535795c1a6a5a7e956e35991cb974ce146f6a53d0688d69e2ec8360e976581a035673dd1d08455a3c06b4e7207425337667b4735c5a614d969179efd9a3dca733ce99993ecf66c75dc1264c10efa7d4dfcb64b36a4ff395fd635a2c952c86de6f964990d8acd214ce62901a0f979649f2f8c1215f39ca67bb9006bcceb (by decide +kernel)) (splitAt 137 (group 6 5 7 0x2d7ac34576693da64c738dc5777bba4bb725a14ecfb26ab6d33cedfeb4c9cc96ab2623 (by decide +kernel)) (group 6 9 14 0x1a60932c7f51adfbc26cb9ae14968731bd16af4ba5a0922526c78552e8b5fba90398d6336d46fb522c39b57f58305e6f4bc66c1feb05e533ce6bc2d7992488099f0426f34cf36411a49abcb37d4a5b13f4c32124c6003d553c0e695ef04f399d6236ebd223c1aa5d0d07aac7d563d11163923c7295cdf04c72478e472c30ac724788c299a48fd18ed1bd09866c7fe936774aaa5d2e0d22cf295cdf04c76a976afc02f95229ac29d291fa31da37a138e60ce73a75a1089b71bc9873746d9d5a608d2b6ce9f0bb9dd9734ca91375a203387fc2f2ee44a7dced5295ce79a269c24a52f69c4d0652ddad6fb3e91e19a0354bd3ad6a4e93f78de954ba3bac1689ec77bed48b2dbb7bde95b6746230e6e5aad63c2d558e6c02985e3961c35569d625aad26ec10ea580cd3c79a74b42709c78ba0f1bb0d09be36bc16ced625e741e5729b3af2eb11b6ddb3631c89714e1225eefc614d23fe332becf1ec36ab49c0da66ab95d4f6b6c94dcae1528d9abcc94b82633aa7f9cac6096a4e06c1e395afe7caee685f950be741e33367f5aabed2653309a9426eaabc966f5d2b173a01926cfa7a13a5b3b52678ff7b0d82d7982df384d4ad0614c4783 (by decide +kernel))))) (splitAt 89 (splitAt 142 (group 6 7 14 0x22d6fc8fe523fc739a1e94180c9691f59c2f39b6d23e7247e8ce7535075592f8a9a6722f1367c17cefe156bd26bc0d91c93f4d001fd32525448bd1d926f37cbb7cd744ad392755a24cf81139dccf82f3724aca5eddf000fb9f334542ae64b7cb98c159f2f800b8b25c2ce67b7000e1678f5fc6c3953da033386d421ed01c0e2b (by decide +kernel)) (splitAt 120 (group 6 8 13 0x194bc3337e77c2e736b8dfbe0f69af966f4ac10c9b7ce737e1774c324a4b4b993625a39f449b71cc4b0c833a9a63259bd2ba9a2799fe58d75929a67250678d8e0b951595bcd936c26b6d3bf066eca3e135297ceb355973b1b1def9e409ad0f0ba2e6b0cc11270a871dcd6e0dd1833c1c5b0f9692b5ef9822bbcc9bf3913e86e419973220259b45abdcc00b533cdf05a3fe7997a016b37c168ef98739dad415eac1dae6f4c99e862b820b0ce9e0f46860cd2b8542fa7d26fbf97f02a1ce49889e65cd7e5f33 (by decide +kernel)) (splitAt 76 (group 6 8 13 0x1119c3486d2640f069f78395669a1b03019a716e9e03c5a44c0b04a1fe18e019499e93651ac50261b28f099825484f09a4b679c0c077fb41e2827c74973cd69172c9f32cd373a01c57037274a0b58ef78d74af5c4fc5067e3449b09f393196578c1ef72c999cd0da55d4d1bcf9034a899bd68346f8ab59174c07030e6c92ae37e2877a57ae335cbae64cd946ff1b2d3703f3760db6dbe271adb9a56aa97cdf05fd426a5e4ca51af59d2457e2b6d7e8bace7b90ef36d93d341a1016cb75d2f652664b40a4f0e30cab3519aa53912dcba49ed21ddee02cc00f0b (by decide +kernel)) (splitAt 54 (group 6 7 11 0x694bfd41277e7734c56962982c0634e52dc03eaaa81db9e8ce7ccf7287ebc0e94aa0782e7269eafcffac1d3fd7cb120741f57a9c2e264bccf39d17290389d0fb9ebc4e24f3b94ddbc009c28c698d5e6d4e0b24891274ee5817d6c309b0dc564f14dcd06c1eaf8bcd26981c8ee362943c56078db2ce2f3372669d3f16f1695a13 (by decide +kernel)) (splitAt 164 (group 6 8 16 0x224debbd9ea692b0eb9659cdcee634cc1f3ba2d77451afeb21ba379b0a35c2dabe2f81a13c4e2d91a5316ad3019af813c2937f19ccd3a3d268b4ba341a65d281fd2679be2b42c26d9fe3c6d9adce86e69074fe66dcfc5fefcba9bf9faf149b8cd72d3b0ec76ac3f22149fdfe9451279cc6be5b07e92293336f5f35a3ce6630cb6d61f9e724cd7987325a89803c17f9c582d93a79af39e17095bc19c78ed04bba65a9e73150ae6bc581b73bc5b60470580d1bd0be969592f801a17f1f7b7eb5278e37bb4ca2fd714d79e3a31225f4909f3372739d239a279ad124d924dce6e8f8b478e24edafdfafe669688ed12e0bc4f5f89ae6c06fe5c0ac06737d234e0e277be469370be09e25bbb2d2240d5687733e784cc072343bed0abce683 (by decide +kernel)) (splitAt 43 (group 6 8 14 0x734ce8a8b7cd7b966fbf33727e95223f7b7764953b6637d4d319a66f064824d0b82d12f9cd06e97ccfcb81a4dd841f4a95f73d4f39e16034d3cce2f73cdcc7a579cd695ca71baec00e0a9fc79330ace6824552bf960382d1a9e81655d5d1408aaabc49894f39e2e2d01e968315a17f1ff9fac06a5f8f9635faca63993006b0d799676b8a5b998c87a83479f2b779bd0689342f8897ce608d377d2fcb9c8312be6753797cfdad173b9f3b9b044b75d805603d219a95eff63e593341e2ecd68ad0af8ffcfd7e95223f7e937764953b67844b7492b1ad0681e6f41ba598fd7abd5a992e125473604c5e7f9d2259beb689342e4b0dfc097ce67374bf2c76a57ccd14fb80cefa5790bf952bc2646d4db699ec94a654f413341cd3 (by decide +kernel)) (group 6 9 13 0xed4392d0dbd7f1e95a1305b6b1f8b19af5c4fe3c9ba0c2bd565c1cde8340f2a3e6001d50ad0e242679cfd73307da7258b4d265f8c113fcfe6edcf4ba5722e5c68939af2e96cf37873fae956be245d29e2c75afa4e956ba5013e60b5c885f100c3226ace974bab296d3e491beb8e4acd299ad074be8cd2dcc1d2ec35a6837cff6e6b489d56f59ed41aab87be2cd324e954ff19cd43f320f6e1a74769dd230f39f533da734e6daef9bf166b48b891e6a5724fc2ad72e68d66b6e6e97ccc074cc06c3721ac7f4df71af98735062b5eb90d34e9627b7334c50190ced77c5c249ba124990d1bd878c86aaf17e6fa58ed420d2e6e9fcce9980cd294aad2324fba0d5ae6b529e0d59d2a54dfeab5fd5e99adaaf79c8c93cdf48698e769d0daacf494a351cd699cd56e698e7559a74f2669734c770e6f4debf4b026ffa8dfcc2a74adcfa9e739a641b (by decide +kernel)))))))) (splitAt 81 (splitAt 77 (group 6 8 14 0x254cd0f3bee78226af0e60ed672861639b3e84ae6b89a0f0c380f5e95d64061705a666f5206dabd1679ff0399ed29b64ecf04dc25a5ff0e59db9043db25a34ce4f7fe695a0debd4815e966b47e08939b0279fa785561cd134744ad67b4069582a90105b8d23fd5f0529a2743c2d16b271ba1f299e603c589a51b71a5ff23dd0c2b967c344f2fc4a1dfd315b56714b1cd975ae05f2d6573ec9a1639da193f2c7365c95fbd8e53d7a900e15a4d044beda35f7bcd8397a95a03b2fabd2ce6bf78be9680fa6b5705ca6cf9ee0741b07abd176f529e6f5d240bce683 (by decide +kernel)) (splitAt 83 (group 6 6 9 0x1d54926a66af52cab34d9d2f42699d5b60abb678666df89a67ab0aca6bf73e29e1b5eb9b7522aca6e6dadfca9b3a2f05e8e59fa4a6b9c07a14f4c93736ebb6b7ffdeb7b54a592cf7367d585683 (by decide +kernel)) (group 6 9 15 0x4a4ddabc6c9f379cdd2dce53715c6a7a0d1bf9702b4180d1337bd76e2266f29a8366b0ae4bce7134d364deb99f0b5d666e7741d9312cf6aad9e4753746aa8ba382e1992c1e8b0dc2f41b512c1ec361817a0c06695af0493f4976a2b730bd079ccd9817899ef8a81afaae728786e05a66f337e938df6833c4a13164fbef2b27c33a2705bf3bc95f7983fab856ab0926e8482e2b554ae0b55529e1ede91342a0f92f399b3326ab5ba13272ad859de4fa9be5d56a7e6d02cf6b3257cbd92fbbd702cf6b379545b620fd1a08aeab2fdc0dc3fcbd39cc2f206729e127e96112d53fcb7183a549ce6837e6ca65f38bb6584b9de4bb1db6d03f3bce579cb30b75a29d3dce035da17c9f9cc299b342e12bb7455f9cc4bc260b35b7dd13ddf16b77cee4465b9aca682d2fd35a572965b2f45fab6512fcb95a0d979e689da6dccae739dc4fb4f5699a9bfddb9cd615e967b40ea7aedebcf6d6e039d60bb312c1cef35aed76e0cd7b3447bfcc874375db07d2367d58568305a47d1766e7362bb491e4c6ae52dc84a9eab5b9ed0cb29acc84bb302e26d6fc089bf65d4a728a39b4b7e7293673cc072cecb (by decide +kernel)))) (splitAt 85 (splitAt 137 (group 6 7 12 0x18d2a593d3274ee65deb9b309b7ffc66f63ad7c9f95334dbe55be277cdba3bf26f5d166755a4dadacc82d3bd9f73bbd74cc1e8766654cc9b4d6dba36aedb4abcd62b50e235e633b4c82dd1c373dab42a74a55d6bf967b4d2c169dffec982dbbfda61b8fe6e5a4a9dbed99bf3 (by decide +kernel)) (group 6 9 19 0x69a8a2d9bc43f3da709cee5ff43c799a85f099ad6ff488c1f3e7741a970bc5e06a1ee3824c91e3537bf784cd296b5ce6af92e2327d9adaef6713c0d322a46f5af7ff7eeaa67df35e58ee944211549be895eed4e56f9639aeab52cd6a9f0433de685e858f33668a2ccc87e1b4497c5be964f57a163ccb39df3691fcce147ff59c3d0fa9a231ffd570b7ccd70f526c3f4f0d52f7c5bef3759beeb7eb3f0358cdc3d9dfc2247a066664e95b2d99ae944743c53e6d5a978a64843de164fddd56ceb7d4d1ff88eab05b87b3bc919864d4b7a769c6a6b8f4829fa79bd2a9f9df482988e46fa6e9da6099a8f71ca9694d12e715ba58539aed247aad0bd0b1a42783b1e97fc26d8fc464a27d1ae5cc9a11f1bf36666a20d6887e7b4c96c7f0433d0879da70691ff4829d2ad7abdaab3a555ea6b0c2988c73ea35b77cda642a75370f954bc2bd4a57022f49a9cd689d51bdcf8b48f6a79cf46236b237a5684d4b8e60cd1721911f1bf719a21fbed3b1ebcd5a82667a10f3c5a346b416bf39cd68a26cc12070ac18481ccb1e67341da41b88d11e96a58d345fba28bf3da66a3ce069926fb4ea5c769cbc47a5da93741a9703 (by decide +kernel))) (splitAt 93 (group 6 9 15 0xc71b2d926409be3118e5cb89e55ee7a334c9d5597536af3208c877b5f115b8b57394ee64c46d57120ffd96f4c72e49dc49b6c5ed4edc4fb2ec9ecdb4bd72fda7712adaf5d6815c9599aa60f32765fa4286b78bfa44b76767d93b497fc73c71ccd69cd9225f2d1cbb7b276588c67688e6cb4af73fb2eab6e759f0cd92c0c86f05be5c16ad381ed381b658cc87605a0d41a23b13d4b828713c876e5ee7ac3487f55d97cb4143e33b9ed96858f361a210fb4e9f00d3c68bf7a109717ac7eb4260cd6c0cbf68941af5d4dd1b95a7cf8cb4a7341a1c2fde0e06f88af0311d578e374e06850a68cd5e78b574ce17a9d4ed1c3f82c7c66b9faec116afc6b4cc6d92d7f384d32c6755816fcee7bb4b3ee7af5f6864d9264135f98a6cbb7047539166685ae4cf058225ab5a7b4479b84d816bb7ee8b14356584d6aea7767d5ae64667e311a65c8f10d8af37e517efcfe906e9de2885a2fdfb45dba5d2607de83b2d56549f78785b34bc81a41be5a65b86f13aa70349f703f4f108f033556e08d26decdb1f8d25a27f23db5321a47d9f5e8aa15f07e31fded623aad4b (by decide +kernel)) (splitAt 77 (splitAt 57 (group 6 8 11 0x2252fe523c2bee52be1f8d2adbc16e73a185cdf59acad6c9a3e56a9c25e72cf56e2d76760a3e6582f4545b3e2b04ee52b1af736732795e970350fc382469da607b981b03abc73e345abd16af23d8e7c7c30e7ab4a3f67c5fcb63f3268370ed5f2ee40396c30ad726c29be7aa1b306691a76929b431bed57b2e064b49b0e787b5e57f583b7e9f728a8a47b9e6f5c0d9ee64b4d8ecd9c2d45cee8592d1ae8bb4d166999cf3b2ed21c5a0e4c894f6855d01cba2b323daea77691a7a4ab033b4f2b0f6b71b1799206ccfc66939b8dfc60cdbb646f251bf09e9e2c314a6d5ce6f8b1e0f6bf5acb0fcfa019d4d11cf7d4df094f149bd8f1659e881d5683 (by decide +kernel)) (splitAt 137 (group 6 8 13 0x2a853d56be9f43b3c26e287aa7ec6ac73f7f2da579030a639d3d2bacc1f858e6dff4be4e4f8b50c6f1f2f87a9a55f226b9c2ea9d4dda7ab73f5ee6495b47b2e06837a67b6547f0e427f6fb9ca1d7813ff26f4cbff4b67b50fe4e7691cf8c738ce56df22f937a654d99d6da9fb90397fa72f04a0e86149e76ffbfe88d766390a6fb47fe24e5e9b2e86b4f14382d9ef8fb666fccd3a7e5eb99ee735cb41dbfeffb83f4a0e7c98e6a76b4e54041f94237eb34e5fa586d22fbdf29076ff648274a79e3169eaeed7a0b4970feb4d06b57e4c134711bf5a0dcbf4ba9a836af3661b6695b9cd01f4d2acb3dbb482d076fbc9d928e4abe3366643b (by decide +kernel)) (group 6 9 15 0x7a6c7f1404ad7b5bffcf039896fb5efb9ee8f57ed9120ef63b72c469cd22f622dcadebb4ee57bc53f385311ba484f0643606a65b947fbd783db0e7e9caf0bd3d47bcaabb92d8ed07031caaf9752e5faab25f2ee481a810bc66898ee09320fd034fd3039e66a8745abc39a249469dedeef6ba073cf66c5313a597a04e7e91a601fda2f67078fbf1bf36672a9dec51e6f0cd0010582d0ef63db38711367f28f7e56c51a9a72c614f86636cfe23cd83d0c2bfade697fe0838b9fe76a2b4cb707a3857a5ae4bfe08ef7eb9bcbba29778204bbe96d7434e6f36b23df9ef65ad04df1d93419247bfb9cee15c06166a7b7c765d06bcd56cfea636e7fdcfd35bbfe61cc7ef2d92ae5273b7df7199dbf7b86a4ff12d936796e99fae25f83fa4cbfb587eecb21b67b4ff0d50795a5a73b1de8d5490de38fef2939e8d9ee35c46c0ecb5543eb20fb13f4f5bcf312ec9d2a24680c0e59a2492a9b3ed7831a7643903fae29bf3459ef638392abdc1a3ede83d665df170f5ee0a0e7307fac898369fac1682db1c8b52b0e0f6fb3cb6c9b5c6db28a7c35e645d642fb583da6cbcad720c16840c1db9a0f4b21ded3 (by decide +kernel)))) (group 6 6 8 0x26891562f2d8fca999927ef13e93f7e0c86c0eab7e6d9c4adefb489c0d34961936f2bfafb2c7a5bf789f1ceb20dc16896f4ed383e2d4b (by decide +kernel))))))))) (splitAt 104 (splitAt 106 (splitAt 86 (group 6 9 13 0xb247e66077993b071a0dccbf1b2dde55ea91e0922aa7a912fc5ea60607964c2e78b1533ef6917aa94f1a962b6ca060312e720fd76e78b2a50682454c79e5b8d71a94dc68d3fc89663acd64b24ce099cd02e17ce3cd5adcc072585783506a50568a5cc0f494eeb341b854244f4e725d64abd653bc1714c325dcc645cd68a9dc124409f1a168983fc35607a0db25a2a5bbb5609f3a1614f13679176e20dbe55392771544912e9e39cb72abb2e073923fc371ab7ad06d264fe76e2d3724ee137ce7b47bdbe6e76582dd52cab30ce93c8fd5381aa5b5603ec91e1b5168644c530701956236519f89ee9bb9e5bbd2a1f15f6688f69b135cc2e0d56d0fcf0c19c2d22e0206a4cd408d4caaf02b9dca6cb9e4676f4cb227ba9e60901c501b98960c57c1a158355c0bfc9f785018966a47f94b291e2a66583392d8b (by decide +kernel)) (splitAt 93 (group 6 8 12 0x8ab7b2b5fb945b9d8e40f7a6635afe1b035190c1595cfb9dbd147812c478b5e0a9ea5d6b05aea47b56cb03457bf8cc6eb85cbfec783e333e1546e994a8f0036ae4b0660a10e6c724fa3051266d5de51702599e92d7817e3451eacd6f1219a91944b14992cf052bf015a95c2b10a321c0d76d26cbabc14c982b5e05f2d06f75d12ccb62c49a3091045b25124d9755b93948b41963cd73b5e9367c330e40d76a2d9f57a93851ffc2a13218cf596c9c304ba5b85c48cf2af25b162b05f4ebc15b25f24ce4b75c281625f8f4b (by decide +kernel)) (splitAt 72 (group 6 8 13 0x5d63b9304b0509a268737b8d204a25c7f695c686b026f426092382449d0cc6cb39f1c5785d45be94e12a4265918f9538623ec91fb94549baa2031fda53f1a29d2e1423d8a60e8a8ee36091eb35a8f7c5133ba7c312dc93111ee0342643e2d135b63a1bdc75085cc08bb78bad6e0c6c932ecad9f1a54ccb0fdf6d65808a510b0fdba70bb91cf19dcf345b9e2ade33f3dbedcd70bcf0b3655e2b35b55e0b86643d2f110ab60884e7c6dc5a63364ed962de69b76e7e0cb85266ad9bf47ea0b66f1e6dcd460a9e4b5298f0e6c17e562e0b06d499b110c14bd4e0a9e934c7e36e6d5b6daee3c93a0da38a8573ac898262b96d73c8c8be4e9f8342e4b (by decide +kernel)) (splitAt 128 (group 6 7 11 0x44ceb368ba2410a356235e6a976e077500358e48b92f16147814c8fa1f66868f6e86cd32ac074c956bc8969ae4b632ad7ceb6a2d92daba2da18f6c8b9ac969825b7b88ffb911599af6996509dd7991eed52589335a2537ddf4934a1321b2db1c09f25825913ea7bd961a8dc65913cb215f87b588f8b (by decide +kernel)) (splitAt 135 (group 6 6 10 0x129e3dd57204044f5c81f1a2cb36e335ab5e964bda0eb35a975198fd2b559a2f599ac49fe6870eeb (by decide +kernel)) (group 6 9 15 0x306bb24f44c9e6b6c5d74385a31a4f4c8c6dee8ed304a13bac49d644927826eb82dd3b963d084782cd68281e89ee48e25893a5a4703e8bba91c4b92db6f866ed79adb5c0d4ec67b47988f8b71a25c78d75c6897f3f1a5ca4dbca5c6bcc4ecb08f312f25a225c7bdd6c93204a172504a1383f4b255e685a4dd3cab2192d122d5df134d44b12e089753b8e4b8616e6999bd4f03e54ae89d1a2917f4e0d09aada2ef792d23fb4d3670581685d0d09af5956432cd8648f1c80e4f3cc950c11ee41118dc9f8b08f3bac49ee54f21b93be85d72505de4d51344c0154e5156b426432ca15ab565423e2f86e4c12ea4b40f3348e87ba9b391d17a4c1c6f97789b45b8ba7e923d0aca773db895a7334c643a2c08e239a2688899c8bc2608ba1de40fa364f22c19baf29730cc928565a92591735ca48f796519fcf272dce488654dd7c6eaddc150bd666b108598f4b85d51375c8605f177cfd30d0dc6e9fc4274e66ac4b584d43e15a9e9b2a14f344d1e6b89463b6167285e9685c136bfd3c69b7321ff344ad60d76e47c96cb44ea799a0dd449e45d0d124482f948f07c304e0b3b588f8be1853 (by decide +kernel))))))) (splitAt 91 (splitAt 92 (group 6 8 13 0x99a6dd3808b7527c5d33c5c87a792d05d2c124b6eb9160ba5ff30a78915a1e92e604e522715a63718731eee24ab60745a45a291f4369a95c6bd9d06b5e0395aedec113dc85722c47c305b09923f57b9e382d83d938e6a34ec623edb608e0aecb09cc152bc1f874394866c6192e62b4ce19b18b395ad4258a6cb52bfb7a2c163e1aedbbe92e791f6329a739af0b19a6ddfbb29b7da956efc752c46935069b75210ef6f52166534887be9349fe8354b22dad26f17d2c86ea5347fe5366929828d375a1996c168998f2b31b2704b0f120b408d981112fc4552f86235cf9d7245f1d729cf29a64c6a6549e9fc4e818d36ea5958e76fb0a42316683 (by decide +kernel)) (splitAt 82 (group 6 9 16 0xb6c6589d6d12366cb95d398ac1711a94c09c7c96af8c1335317494f329405e0dd628791627382e2ac5c5429b566a95fb355f29861b4da3e9307966e1f65c715a974359b85294eaebe97c7b6637fba05552b7d98d6ace68d756f4a15f49faaad0a774c4b76b4e866aad8a6d354bba63db9a619e5d262966e7434cb6f9f0fab628698532ade643895c06927436a94aec7ba4d3626494075eb32e6034dba2093bc2e82512dcd315b2e67c168d66eb7deb6e5759b2f049dd07234db4780f5b5be680e6e9733f4096e698650faccb9bae1e07a85272834e78364f14cab64983866821c96f3424695ca6afd503ee98534e6935abc9c3357dd34714eb3d7ead1cabb8cc63db75e3e5f6b68f24fd2499a0ed687349b47b9d968695d8c8b25a3c552be8a3f152b36789822956528190198c59d2d2b33aa7ee8a5deeba5ca65b71343bbec69936f43469866065b44b52f8633614ab45d180d1cd9e60be1e03538cc170a50f1215d1267e8a2f1c180d39e16b902e9971f2b9ef81401acae34ae4b15a0dcbb80d367294c97ecd8547198e9205cbbd24d9a72ebc481f2fd50165d2b167a5d0d03c49fbca4db810939e4b0c9b126b57e1d278f5b49fe257cdc623a4bf7f3ce5c1b345b2f298cd36e88162cf8b (by decide +kernel)) (splitAt 77 (group 6 9 16 0x1b9e38270b033534522f44d32444cdc6f2f721a6ce958162351241b6b86f5e248b916278f85853ac8de35cd244eb385a4d33ba8df84a5957e554f2e7c4c15c5f7c48deea44fcbc1b430b766eb591edbad6ec46f9397632ae970d3541a06606a5a2d1e3df6a50d5ae376641da3d8e5473d9addf647b6e4c163850abdaf870586433818ab61922f819a9864ab025a9e2546d8e39816b36f6f0c6fdcd9c8b05b07a3e81137ad125368fa044c29e260e6df068b3c4b9729a44fcb99ba441a44e8f04b0d068d3e180d078b3c052bc2ba280c72db68fec91619d3913a50195647baac143c080b48b18fee72bda0af136816d93819af9e437231fda402e623b4495e0adcfc6d5f0323dbd66b6ba0088f71904b9b4ece32d78538cdcec14afabde9d933592f3245eb954ca15dab6e66cf52d5f4371fba0d36fe46341a390af64c59a6766d97dac8744c193a1e5575ecfa57a672baac143ca9d4ce1cd87a9e0083aad4db814dc6d5f8c198355c726ce969023c4bb8eede0b6b9344019c3c00370235c1dd36a614cd655c80457ce50b21d26fbe3e5b8c72079b7a5a6a4312e96bd7352a6a6e5b5f0d86b34a3e196a68a03d08a55a2910164cf8b (by decide +kernel)) (group 6 9 15 0x1393572603533434afcaf263629f920c13eb891ad3244e86c9a3c8ba66d31d7a38d60ceb2091a1a7a5d0d0ae4ce2e8981fa91afc4d3ce68cd1a7f5ce6f1e34ba76dd7bc6b8d705d0d66e6b75e5699fcbf5e237c8d4c937437ceab50baa614e76fd2e98dad7ac6b1a60ccd3c5c6bdcd43f0e1981dcd820d382d15369b72a7174db6599f73609058d3419ab1f8b52c569039b04c06c5354a1c76dd326117e91cfab7220d78200d8a675aa8d76134c4b01ce60e0b59bbe7295e8a810dcbb51bc3215c8981609c2bbe078a978a65745bc792d53946dd94a9caa1643066d4c16b377ee68e4372c1205caddf03bcf640994c3387e510c19d13f523c0f93f282b50886094dae5c0bac4b2ad972932d5e668248a8f2ae26c57c1a4776685c960dcd7397ecc60ced3ac773ccd6380d5245d1214c57ce091217e5d17a9e3e6680c99c166be7d1fc5c10cc5e29567c4c69c4da4b532483728dc9d3357c51133bc09e97a3 (by decide +kernel))))) (splitAt 112 (splitAt 126 (group 6 8 14 0x591396d21f1f3905d2d32adf13f434db47b55dbb4c4dc2343ae8f75f170f9478e192c7bbe8769f009b5cf63eb71e1d60bcae43ce168b314957a5df3727f9fbf49eff4c57f9fee59befb516fa5d0c12f78972cc8f179345b99cf68b7fee23d2d40961ceb2eb40eb639d1320ba31669fe9f480ceb8b91a56cbf912dcf85964bfc906e6bded8bdd9de4eb32d9357a224e7b9365af78d7fc896658f36cc376aee4c912c76a9c8703f2c158acf05abd469b4cb5da2cc170f0ffe52fce1051fdc2fcec6d94daa3be7098d56ee44955b26116557638cfa6e7e05e1786121dd2b1755df38c98f437b9127df08b38b85eee9b5cbf48d6b4ffa789d577ce32639a6c4c54f6a821c2472ae95ebc324aaf20c5c394c06fd690b33aff3f7c92ed2ad2e8673413f58ae970dc15472464f2b (by decide +kernel)) (splitAt 131 (group 6 6 10 0x46dd7d26662f0a71febeb5cfd7924029b17998be07a5ab3f4980ae87f658bc1d65968f43c8ee4e94c7a7e947d57604351b430a7d956fe9d2795913 (by decide +kernel)) (splitAt 136 (group 6 7 11 0x4366f12e4902e9537ce7cb24a1ff5d8cb6cd086a1fa4d4b8977543e6ff22dbc7d2e87fd763c1ea44bd1e2b97f298b212c4bfe44fb1fd7fb733f79b33335ebb4dd0c8982418b366b8563d0acbd4a1e630196552fcc4e27b676fcad5227859bb136bfa21c24774e570bf976609d625d96494a0492729e8e158b05ac5d98a77285e9956a4f8b (by decide +kernel)) (group 6 9 14 0xe5d3c38bb6cfe5aede5d2763bf3a4a039a54d6b92a0712b4f25ba44abafc84b4516657c953d9cf217cd72724d9fef8cd17b38f15bbd69799bac89d0d53c7e5e7378f41b85c0735ba75303d2f53c5e0eadc6692559f17c99188dadf9f2e6c1eab904972c0675ce4f227a290f4b76789038532513c869fa92195a7d8f5255f050f049211ab764ae581207a5f1375d3dd74f0e6091dc29ee82b9acc7897482a6409c0d599cd26fab02f23b815a17cdfe9b18139186dd254b92721cdd9c24cfa59983fd763227438afb3acd3f1203d54bd124ff33cb9e34866c90eea4ceb9ac1317fa52b3583f9708532192f648f68d7d115c4d728aa3353bec76945b62fd3c39cd66315f3f4fe584ce15e178cbdf53daad4b89dd74f318731da95cd7e98476f0f09c295c287f9643b1fac2e178bc389414567a790dd2f5aa7acd30be6b8a919e67bab73c9f70ae1d27bc29913a1d73 (by decide +kernel))))) (splitAt 115 (group 6 9 16 0xe90a25fab847ccb2602b80f12079bc4691c46bb20f5788ff337dd7f592d13c96c0f8bec82e56a3c4cdf899bd47c90bc4bbaf529c2f9ae4bc4e244995e266bfacc61b4084342f7bc0bc8cf275c2f2267965b4507faf0ba1eae106d02f4444c32ab47bc106980d0715aa89fd263ecf647b89e54ebf24a36634a7248cc64c634e6b070a10a66256c643c48cd0bd4e846392f9209da3531bd380090be88f69170a6a33da15e0834e875cd151c7fd11f72032be55cb139549cd783b1da9585ca3b669aa88552ad9d79590d15fcd7bdbd45afabbdfa9cb8bbaad89ca803ae6b95e522da8d9ae2ab5f54e9ab8bbaad8982eb859d735e0ee575476cd3049d7958a40fc4ee3625facaf13a2f36cde436c6abb5c244d94aaefc2e86b370f00078cd03f0fa1965ebaa54f1e033504b589d385c07835260cacd66a55c4b31c96c374e6d238571ee55ca00a85429a5623ecc73b3831eee4d72e92382634ac14699960adb416a5fdcca84605966f3c0805e4b748298d3748093c5426fb7bbd82b02cdcd695a8e520427ecb9e95cf1cc1b8d1a6d560d4f92c96e5ff792d23fc96e7bc89331f8dab (by decide +kernel)) (splitAt 118 (group 6 9 14 0x736ef5ca2e8d8bcb12fa9524225fcfb2ff3e78518febecd945fd9b3ee685f63ae78b2984a576219dcf3f54c8570ccc9e960ac7fde4b67d2e322790d1a094566321a27b0e163f5209faf86db58f926343260963d72a9dbda8f59d68932d820f2b15a0dc974f3e037b6665ca6c9dc097d2d398e94fb9310725da6f263a4a9ecf11a63bda67a139ccf278574955a41f9a674a2c72384baa576396dbad14e9d27cd0763c196d5602e26cbae6494aeab4295cd46e2559e08acc7799064f4ba4f2d907961327ddcb41fa9f7bcb1e949199322e6b149df05c858557be2f1e6f35e6b167ddd247a1becaee94cfbf64eb567a5b2db6ff790d0bc46857df15996c19eb6b17b95de15f674b9afd36391e28a53264cebc9b078beb993666ab7d263ddcb7ac86e077ef127618644d1643a7eae7e3fb87ab4065f56cf37824af04b17ab35e970952e21ef4182481883fd6e591743 (by decide +kernel)) (splitAt 85 (group 6 8 14 0x6bd9abc8bb1d13040522664c1478d596deae59618d79b42be1797b5a5b5f2777aab5ae9468cb05a8742c174a9654299d6893e664de98330523d12cdd499971a54d2bf7ba1e09363c8a86a36da4422a38268f41d646b02cd26ad5aa9ada88dab8e67b50f8be680711a25f466384829439b1d85f358e72897cb254ac49a8d540e3405933d499c0e87d7013390bcd66bc2cc984dcdbc77afce071ae541478277ae7217c13950a66b85e9267ad36cd8e303c8514d5742c8694c06d58d3 (by decide +kernel)) (group 6 9 15 0xe40fc75485eb912c49f9e898caa54b01956e4152c8952f7d8c4683c4d97d1db5d4ab63582f1c8b050acd3d5e2b4093faff2abbdda9eac26124dbde64aacea9e0d14edf5bf1cdef71203aa3794da20e6f79892e9946e48b9f3f282583178e7c60bf5a6d82649dbed3628d6ca0361f0f8b0553b5fd5d930c56e27a1d16926b4331dd565461dd2849d268524144ba578250d4659abc4fa4c134a20c2b918a990468aa8dab6489e2dd39274191629a56acaf5439e4da50e775e262f0bd47ab1455f0a4180dd44f63da6abe395c13ac4f619652b85f848aecb054aea049ab4da6de00171d5395d8ed425d8f8bf4d9c06b56993ee47a0e558ea5d95ab400b5e1b6c680a3694d131b4e98e501339500c3ecaaf53860e72bc1dca917de8a03ba7c3658ae8b15d128711b1345f4833454f003767973e028e1a9344a5f84996a28dda656c6d5c321d16b34ef039cd2cda6f0ac6c923d0789cd9aeca4588dab12e1eae4dfd602b7d2e72cad5c8d3279b449482721a4372c8beca04cb9f75e17432ae6b (by decide +kernel)))))))) (splitAt 106 (splitAt 112 (splitAt 90 (group 6 9 16 0xc34cff3eef2db37ee41607a582d0ecb35aaf874da4206b5fab03da0545bad7cddeb5a4ccfc1ea439159edbfc1c423cea6cb32f16ef72db2f933eebc18a679037caedd3fcbb3c0bb9d953bc9ae2957819a8164782cd70e9b71487035ae14aaeb727834a9240025cd4a88777fe594876594d43f0eb59f344e9703fb30323c1fd983ad7d9ca2285721d9664e928ddb8b44eea919fa93524341af99e6259ed022ccf781dfed6965f4d050a5642b457a23322709127cbb44c45a1f0d0ba5dbd52278248605be73369bcc953819574ad49db35d062e7b40fa5dbe7939c6775ea52879896e588d06cdeb9e3d2539d1d6b298ad13f17afc678368775c24aff9b67c51bff56ab4a82b5afd7c8e6f2966c2b9ad6692f6cb95b53fd9b53f39b87bb8c3db148a6461ec3befcda865b14eb72ef8c222a74321ea59805744276cde0993f1cab84ecde3b5321bedd4b732035bb4da0d02ba84ed10e2685fb4196a647b4dbcda11342bda23dfeff9bcd23a1f0923957a91bc88dcea76196ae15cbb5b0c46a3 (by decide +kernel)) (splitAt 84 (group 6 9 15 0x5a6d48fa325af943c8747b8ef29351843bca4de2e4382c168fbcc1305e26e3866c90bc68c7b25721ce07db65b89d3b926cf3da23218295730e342c16c856b8c16ff0afcdc4956c87c4e0b867ca474576e0a64ecb75b47e2c0566e32e7159e4475e49b5fdf69acf38dc431344a26a9babb74449bad53fcff3c2673707eeb95b099292e0ee8b62eea45cd6ea5ccf221f9896cb67f9eb9f3eeb86724df2274ef492aeedccb5a5dbee5f315996ecb7c937ddb8262f32d88d969701990c49433cb24aa0233474967a2d9e14c388c1d19cf35cc5fa4f239a8cc0b5cfcd2ee735f9ea7536592419e16ca9d2d03c525dce6bf3b9db24abf9e8cc2db8ccb248de49819e4ab726034da55f8bca41354cd98731d5b1715b3a4d32da92531d8fabd4dde1931f138666a15c9439f9293352a0c8f7ef984d3261a85853b5abb46741c1303055330b4c2be5c581a3305b0ce543f09d8ff86a5345466292ac3990d6b (by decide +kernel)) (splitAt 94 (group 6 7 10 0x65038370da1b6cf11eaa301f57cb179375cf1c4f8b45c8ea3018560aa70cc1d4eccce685f15a28354617c2c04551b8c0725f662b827845f4404c530ac3244b4eb229a3c76249322e0b456ae8ae74573d8c89a2f5ee92cfa575f0d8d72f1503719730180ddae0b47c17992be001fab22d6b (by decide +kernel)) (splitAt 82 (group 6 7 12 0x71a1dc29328dd2846493602c5d3357967d282949b8cc759b3967e176ffe61dd2b546f467cab7eae0666b362bc5d6f8c220185643052cdf3e512edb56f0cc931ad19d6d1bcb2034aeeb85bee95f91a466ebcab5d0d6e8973d053b3359a7364ee38ae101857259e576b9e07b64cb62d15a05b5a66cb25a8e0679451af501a8db9c25a6ed64de4f5b6d749c5137c1864ea4b8d68cfcb (by decide +kernel)) (group 6 9 16 0x59b6789b0c2a0564784d8c54a62b78f2355a0dffbc277bcad4a744c86a92af440bdb998c56820dcbbfa99655a07067b5824b3f081c97b6bb0a70a37a334a766432c89d10a391db913148ad10ecf576b01b0db5fa9e4ef494bb6d7e54e4c6be1dd62b56f7cb8d380fa916df2e74e0fecb3ea55e39ddffd518f973a70b234eef753bf5f5f5a9d8d3c7dfab134cb9caba73098e6f69be528b234df2944cee8f973a723998d842fc7de138668b40e0dcbbca5cb967ef88c766b35cbeb77ca9d99d8e132fd102b21c96885eb5eb20946685c256bb3384a30cf018255c111e841a09577c72659a6e348d9eddca80695e2b578af435baed9270b0a4cca8068ceeb5cc1dd25b607add6b3c894376cdd75724db38785ead924fb0db85d76d56e7f8d3cc33c5db13cc8f75ab8d732ceb01b6518ccfcb12759e396d24d59dacb6d04af72e4c6bac85722ce69deb45b7af92624d1287c256bc250bd66892ffad76667362b92e0b (by decide +kernel)))))) (splitAt 84 (splitAt 120 (group 6 9 14 0x18a27c513c0cdbb8456b9cb57c527d8ad32c864aeb7539e49532189659b1da078288819e54bc926d8592c8654cd60ff5fc68ae26f106a64a598dd48eeaeba32fd92b53bda67951b709b47e9debc50b52cb370a8a6cd38536190aadd49ad7b9a3e523fb355bd4f966c3467664c959ae44253a190ff98532553d6fa4b67c5f371e2dd609529eb9a3cd7392ae09b2c56f1f75896430e64ad9b1d87026e644764b444ef26dc156bb4d976b7c5908c09de6b6d573ab4d89b1cf93173a07febb64f93d8e9254ca36e30ae9254bbccfc64f7f9c86b2f2cf3ca571fec9048cbec8f30266cc153c9476c1627dd6fb54b8641aafa4e56dfec4b11a73b9b442a6594dd194d33cb35adc6ca579e5784a975ce0fc4b31b8d079904cb6c9246b757a2b4f5d6d03ecb81da5cfb4812d3a4f1e00ab996c5a2ca1903c6b6f5ba81e59ba4d25eb322ad02ecb15ae79bc158b2495712ccb6ae068ad03c1925924c8ce4b75c2af79381625f8fcb (by decide +kernel)) (splitAt 144 (group 6 8 14 0x3cc2588d20ceebcb1c8021a4debd48418f5adb217c2b177955a4346604df227ba39baa8ddab7cbe44603219e444977c80d16afcb049ba102e518b5ae1596d321641f269906ef30b24df2f93ee6534d29b1328ef51d604f2366a792ae8c2da55c49a7007a96adc6a1e77cb16b3ca970da51b7cddf25813da66b17b2d82ecd1e236adf287c24abf9462d6b7c8371127a2779f1a8f920f854734a604fd9acd4728ace889b82c248e5cc8885828c13eef41d96bd56a3742c4604f8b3ca6dbc9033c15cb4664ccf3e7a31cfb482ace8969b65f2b35060332d8b1da477cdf75ad0b46af073214eeb05cb9e47ff95c0e0b58bdfe62d066596d73fcf13e491981352ef2ca55d6a19d6d0217ed6bb641519c3772fb267a1b87fb9c434769f264b42c5588140e703 (by decide +kernel)) (splitAt 132 (splitAt 152 (group 6 7 11 0x26d0ddbdc32a5e9e16b178aaa6592adfe5e4cc6494ae644dc1729a385ac5b96137ce3919fc52f18b85f3c2a3326605c25d29b7460342f18def374cb7da6d9d3b137026f8d4b1a6d929a87b2d72ab4472324e175ccd654cb62f3ae869361248ca9926cf7cd9e54df3f4c56ad393104305b3cc688db9ae4ef8be86d17d35581cf4703 (by decide +kernel)) (group 6 9 16 0x627920fb269bcd35cb33f2e93e731aa7dd6839489e8a47a38979719d930970bc568cd167bae56bb37fcad7bffa910f231cb93f26b9f3d15484906bcf134ddd4c4091873048d3a88248ad714dccb52cc64a05ae6f3f2781a53c4b1eca34f19edbfd679502dd6e1ce07159e428836eff1e59e40849655952f7223c6cbdffc4b41bed12649ed0afe4c6764c3db073dae5c568cfe9f56790da1cdd54f5c89799f023f2d1616b968cd124c0d11a6a4f33990a78b2469a324c0e2b74b9e34e498cf9dfecf2473c9e6ffe5475f1b93be6c9a6e449aeccf2cf6bb70510fb962981928334678952e8d0c1279767404b41db385f3d01e573757cc56eff2e6b853ee1b6cf0e789329beb03ba2b93be68abb7c7e5b258ff199f10341a96b93cb97be79933cf935fcb12c320b57cf206793da4372d199735668b79fde45f99def4cd124833938132db99ee7e5d298b15913d5be35d6973aa086d56837aa146e93498662b4862dfaa47371b8d96eb922e25e24ff738124f8853755cd0f86e304f652cc89f9719df264e144a6c9d0b351bd940dd65bf8e2bfa6837cfb5dc80ba732f3214df6d9f3ddc844cf6b9fe192b91a7a3d4ae4eb7cd90f381c56acc2b (by decide +kernel))) (group 6 8 12 0x74f9f8a3ddf2d5c8dd6913251efd962f147bb548dd34dc89ba48bf242b95fc9d1c8ee37d5d263ba3702f0b73f64a332aea0d8b7ca9e05f47d902eeb7cf4642edef5c6814d8be4c51e43b81766146e8b465cc43b378500bd2469e7d2519b178966e59150e715b252b89013d1f56acd978f120256b43d96ef75266f24d1bd76a1b4ab69a7ddb3fcd5bb65ebd1a2eb7a4f57f5cf295e6fd0acd15ebf2c962fa246891449bd6eba783ff2f5c8df6e85668324ce62f054aef5c0c33f97ac6bbda8b71b45c0d8a60ef5c8c1755cbdbcf21dc4bb5a3e06acd19ea89ee7b4d81f65a6ef363900c39e4771b6cbb733eb72e3d70a95cab90a4e8fabf25178f71c8d16ce8df699c4b20deb56615933 (by decide +kernel))))) (splitAt 80 (splitAt 124 (group 6 7 14 0x8905e1a5788f8b2593e0bad94488f69dbcaf238ab0d11b171512c94410f099291c948fab78f11f0f55c7a4e5992f1d95c7a5e4b0ac166f2ac5c2d82c10a9c7a039b2eb72c8c6d3b80a0cf174ced3834ae1247dbeea49120ccc3260d1adb896ae4b1ad19c26d703097bcd51ce240ae9227c5bae9263dae464b65815830cbd5add319aebc0ab9191683 (by decide +kernel)) (group 6 9 14 0xed1fc4712ecaf7b4857e2f86b348e4bc39660993f9449d278bfcfe58825e31b7cfc5f0f6b8e6696491365bd9dadb6f9c2b91b4d0a3d774b9749e3c0bb4db2d22e3b50fa4c978e471cdc7cac7a1457cc967e4fc3a1eb5c2bd7b4b96c7ba5cf2ceb3222ad6af8342f8b1522fe33adf357bd0d7c1d6f9d0ccdd3a0c9d16eb6b23376b7ae05c5b2851cbf644783c5caf05e86d370e7e30c91fdc097a6fa3b57af47e2e3222f7de67cd1743c4eb1ad2bc4af5562c7685fc701af7a579913e1325917a48f7c0685727a579b53b9560a93d1e2f871cda9b2d4ac7874943f67cfaad5af38e7b5f67af56ecbade4ec3ecf53b3f364becc1c4b8bc8dd52d368b50f2745226c9619d6e365b27ccdaffc2b70a68bd5d9659aa5cb8337ad140f7bedfae07fed81853bcd82454572360c0a769b45afca3de4b7821e46e95502c8980d63fd66b1014e39d0c7379d19e515eb9bc7205c8d83cb7d1df37db7902f470c957bcb781a59aab25ba472f5b747dcd17dba3b5d85305ba9bc39e666f09a23656af2895c0d2ef2dd4f158a6812c93b2dc46ea746376fc1cd683a2c8b (by decide +kernel))) (splitAt 76 (splitAt 120 (group 6 8 13 0x7a89c9247fdbffb8510e6f2c857cdbfc0ee594ae6b2ca508d948e47feccf702057ae061598e12a723fa89d131a2a9f9b446435ae59b6d0047ec89e068b52f138965913f6dfef37c8d55af591fccbe15ae7fb88c86a3e2ed66f538ed12e18429d24cf4ad89ad7cdde12d23da2a712e2c877580da2e15f920780a008269942bd7840a77cc9699f08f34add308172023e192d2047fb581a9c2b92d534953dc68e349766e39da0349368ed69cef3c1c15391d24f32454c96a9e0de4fb2665b2d3e42f07123bcf9706f0140531e69b442775a96683 (by decide +kernel)) (splitAt 128 (group 6 7 10 0x108107bc17eaf0b5eb84af9ac571aaa823fa90574cef6933abbcd13de6a8deb91a5b429bd73cc1712c66811b8a35664b446df092cbb7a9f88d464975caf04c4ba67c58cd09b75ccb96436bfa23c99c66a8c29b2a943c5d336e67973c4f2cc93b7066c9bbcc749f2e1c33c72dcc78a30260315e21592d969255eef920199fe385a277bc5466a8c06dcc6b (by decide +kernel)) (splitAt 132 (group 6 9 15 0x2a6efe4a0d4f0db85c1beb2fb80d41cd67b48f990a6fb7ebc567c4678f04649fc946f7580d2ee24c5c52af23c51e6ecd070f00c91d19c9f635c97df6691d19f0bac97b71f76fc5c3779e479bad06edcc97b3465a0d59db36ceab937baa54bbad14552d0635d02f01d63989fc5e6d72f4dd162b3ced14e25d06f176cf14391028836df5c7e3bc56e304f0b8e8d119e248ba0f12edf88299d6ab490621d8b3ca571dbe5df2e590db804cf9ab37ccb210ae5946775a3075025b42445adde6f3ca965cd07f4fab39b6dfa6f14fb72360983a1c1779204b9114659b5cf822e75c3c5f90220ed9e27af9645efb7236736d98a6e7393f235e020cb24c80a33ad599660f09df0bb392fb6f5f7912eecd072cfa615aa536d17520ee8c5bcf2835076cd86ddfbdd56e12ffffde08626982780d3eadd9828102a8d5607c5c2d5c144a89d5c4dba20a725a25b1a5b389b71f22f9e4ab9e48659b3c9e487d5906c49ca56fba72e8a479bd4e836eb0e7793ce1732e588cc06b57c4a9e65cb096b734197386f265e281129b0de3d14480441953478bf301464345438260ea36e72c0adeb (by decide +kernel)) (group 6 7 12 0x36a0821502890322186b9bd19ab77c8c7c9349c14f21cd1bab312e0aa79bc3ba283e2c928acd23a8d198d6f582a9defb4df953bdf4cc56f14971e66957b5b5c672ae59bb629d0093918ed2ae43abaaf6d238901786a391a2a09db378771ce93aee4751bd6acc2b (by decide +kernel))))) (splitAt 72 (splitAt 132 (splitAt 86 (group 6 8 14 0xa8f744a968e1b96d2afa189f5f0f9e5b60f659676b527c3596b17e26836cf526935bbf270ec4c569b1bba22b60ea463627d5a0d2bcc9412f60f65a931fda53e4e0d9ad1d08b47ff0cd16886e7d5c932da0986659838244883742b3867d5ea473e5c56e83489ecd126a4c69b2a979e2be0d19fc2b950758f35cf9d4bf2c56f10c6258e4dba2d519654e634726dccb05a6ddd8a36e623b861d198d71a9c51b7318d8e774e5b5c696d8ef54f09811b9b28a700119683546c31fd80dbdac719fdf6e14a7335c1336a725e2678a425445d068574acd9ae54f22f8b574ac56973f2f56ab77ee55df5aa714ef3e45cd39e0da4bb314c8a655371cb3 (by decide +kernel)) (group 6 8 12 0x256e0d7451ff9b7e268a4333b8d2cdd70523f82c0f176c4e1ebf878db2a49051b536cb9f64835f30351c333ad76c235d768d7de647bda38667e5e6468d792a4d02719970b4868158182b7351c97492af492aee394c316b1515a6720834ce51b4a724d49012d46bb48f1b1cfcb016b251eee35ef81aad2cfb8d066dcd4725cd74b6cfa5b2d1e2f1c46e368b8260e6cd2690d463906e6340f718831b546eea392e59b2e2ae4ab53623055bff367a2ad654df6b2d75b1455b2ce53267a973ceb71ae4a9c84773be522f0c9f3dd69d1163c81b930512efb446e352bc93cf81bed2395223cc8b25a55c52c37389099a8f8b (by decide +kernel))) (group 6 8 13 0x56de3dd6b8ed3fa9ea60fc4fba4952f8dd6957f2b0d249b9c7375a8a8c3b73f075aa91786d70e23e3ef297cde09e2ceb6a7492ae87553af6b01b8a1e4ec3c64f63f572ae827fabf1769ba5e2c1b2006c9ec39aceb719162b7af206705a49535c966e1e3db3a4b8fcbd573b571ca9c722321c962b5409eebe7c93656391f69566e72cb5e63649b579dad790d4725cd6e344ea98bda946ea51f755270c4d28df0de6ea399d4a3e8a8de70c4f777b1ca9dc0821bab0e4b96659bc8c6f4f492a76a45e2add17cf148f31266b27bf7863ed8a6e391fe69255c09e0d068a24e70551d254f082c0c46f5d2d92f03ca4d9f4912eb4a3ca704d14571aa34659c22590cab470f6a45817c5933 (by decide +kernel))) (splitAt 120 (splitAt 68 (group 6 8 12 0x2b8a5e145e655decd135e6594da268a05278978fcba491e6f05f0c0477dc13134051771d0a7c345cf6481c7ba8cb681dcbc0e93d7cdf3348e2302fcbe2d96f20419cae60330302d197ec5406b162b035cb800345a2b1af5dc9862bd5e8d4b0db4a1b62baf728da5315a0357b8e4cec4c06c330dd8ad06e51ba2c961baf24980d2649d26d972a0372e6734ab725cd70aa7c2071ee43d02fcb851ee6340b92cc09683 (by decide +kernel)) (group 6 9 13 0x25457b8e7c9493734c0f0b918bf9e074a6bb6ef53e0096b34b3e7813052b9274953fac97d48174a12e6b94f1e48b5f164bc9447f64b47f0174a659d124f520412cf9a2f7d266b2660354fba2324e6689f868aa43df455224df10960341b67d56f6a63b48fe579d2395eb59f35cf9e2731a634936635d989d060ae40dd46654b9081ad6aa27aa32906d544a1a265ce104dd2454ef5759faf91d649b3180e59a2d8503f114ba2037f5a3c406692470e695fdd1be6a3adb7c4ee42eb4596e6409a2d62e51b4a655d9da55f598add6f8c0dd946a2e1ba62f0c9268a2715b75897e5cd6fb576d1715d9bc9393c01b95662e178fc93ae140b9f329b8a9329b0cf46bb41bb8db2c06a906f8c2ad4b1cf9e8b4099464af8837b2f88372a745cad92735aa552c3c7cf2a6bdcb205d4988d13c8f2a9ae54b5cc0fcfb9b292adf0c33889ea9c04e625a0f6b (by decide +kernel))) (group 6 8 14 0x75a5ca1a77956e6f2da67d3702e9b746eb7c683a5ea3e4c875458d72349639d5df3458d6334ef3e12d174cc54cfd03ca6f035bbd1603127b95123698258174448b227518137319a9b63989e4b57bc90644b02fc7c592d400725a821127f99aa4e926ff2ff28ccb9ab355d392ddbcb84b559f163b4ef1ad54f6c13552aef337a33919ed558ad56f2874667580d8779eaf2368a99bad13caf02e2d2b86175c26c4fd51709af32ce1f96a777dbd4ff1d66841b0467e75a2a503cf62639458b8ae9a675e7a532daeae5bae86e498968ad7a98d798a97aa51bb13f505199d775b67724fadbaa3467e3482a54ec4c47335ce25f9624fd6a77ae86e6f28c2b48517e1c4d7025c56f9f35897c5ca559c04e4b55323478e03dad1c3b57d189c4b5310240312749e2d07d5933 (by decide +kernel)))))))) (splitAt 94 (splitAt 111 (splitAt 120 (group 6 8 12 0xcafdc66e1d4be38cd55e181f15e154b62ed2b587a4d5efdd4725d24876d774d53f311ad972dd2b7f8c1a972b496c535e2e72b85a87552a6ab6589605f964361354e1d2e084fca11ae7e397e0d4b9c81653a70b927cbc1eca635eb41c1312e29b65b3838da27cdee95ad46a4c59b2b29b332e2c24953f4894def5ecbecb1ee5b963f06b5ee436877a1833a492786df358ed0ad464321bbdf58cb45d53f5913acfd537652265cf5337e9749f4cd6b9b1c7fae93e99ad53f590efd337fd0c6e464b608f84c84d0d73b5f2b8e4962f9447b5e7d714c86997c86f0e26aa7ebb1831520c59b6dc3239b8ca5762e47b41b8d9da4351cd7b593756b97ce2dd29fdf0a7c0a60932e55867e80bc2ecfaf7ea40bfaea9d2a4d5683550a51e4d84917d67847cc0663 (by decide +kernel)) (splitAt 124 (group 6 8 13 0x84ce2aa5e112c598ac9ccbd655bd1f80cbe51db05badc015c274b8ac57cf08b38263b61a6e0aa7c1857a5085f437ae6b0cf8acd37baea1c168634deb75520af4c215c217906e69e3877250c4e92b90add9c56d920fcd725a17a1e4b14dcff0ee7504351aa212833199603c4ab94e1d4825e7f2b3292fdf69c2dc3a9725ce43307ed739b6fb96a24f8901ce67391b5261b95aad33dc78321a3311a24a5cd8d955b95e0e12a316f3b74f0a59be7502cd685257e1f8fd74003e198feb (by decide +kernel)) (group 6 9 15 0x9a4732ec7ee7c64b7cf193231634df3b9327cfb362c09828111b8a9567cd66c64c9c3e59183fdc892739bc52e7ba70617b4d9aed36e3b4e0e29be8b01b344725ae7b1c248fc5c2f7913152ac2e86c311a83968bd532afc2887eebd526b551a6eb45c49f3f4de997cf31e371bb5d8b8ad962f04927febbaa0ce98a7094f618295100d3e502d0cc4dd2e7ba40b94a1c69bb382c53871a49e2b4d8638486aae402e2933c098bcc8addafe5b2b8fc62be783751e971de5268968320dcd374aad37758af0788178d37c62bc3829872c140bc5dea71c70f55a97090d46b1fe00b84c734d89aa9171a42e101171a1d355a670b89cf0e2b7662354f55f2e63c10a34c150f62518530ae154f8a06dc3d4f5bcc6d946637b5b9f9f03982d0ee87a8c874301964d8fc6cbe4078752c4688dc0a5ecdcbc0be397e0d4293166f90381ea18f948cd12da74916787a5ae702fc714f162f2aa4e9402d77ee81c6993f3f658fb7e15a913c40685f0f5540710f55b87b0c3f8c59d2825eb85ef75a6580c0998feb (by decide +kernel)))) (splitAt 131 (splitAt 120 (group 6 9 16 0xd4a4dcae874e36d022ae2998db1407ff0c38cb1d07eeccd16d9d45664e6accde98cfc0b1608d3697fe0b99e8df70ffe53192be32af92875198d8ba2d318a2315fbd56c1c4785e395d7314d9458234184da3f4ec358bf2d79a6d30f5c66b160ccf85a2783a16e966e61a6e53519add0278ca538234d166518b72d49e648bc882c56015e307af7c57ef94b1b53452cfe2df3858f69a55a56e9f2c96a0fafadb4352b74817968a0e0ba2fd56bcbafe49b7f20acf9dcd83f1716d370a730ac99f25cba4d4afcb4b92eb2271da5de76f0c9b92da1a8f94d75547fcc96d0ec770c1fef9ce47eebb254693a2c336db4543caaa7664e4d723b50b458bf2fa69aa53d0b983b4d42c0b6dacdcabc2cc6b1fab646f1655a564305dbfdbb4d3e72066dd795d260eeba77fb319b8a4cfea46337dbc8de74358f807fb87fdf23bcdf0dd304f6ec963d867cb1ec1232c582e462cc55c8c09eaeab16d37ab8a8179195695e291d2698d9295c59b4d05d3fe8e981644f2b (by decide +kernel)) (group 6 9 14 0x2f30c5364c10d6b33638652b62cd6ede9b5b690d475cfb285e0619b3c1c2ba1779ae78bcef3e0a6c7f07c4e97ae64cc2b749ad39aa30251573d2e99f242f45738134b3eef90ce9f6cd160be4bd140cde3b8ca6f9818564cce686793f5be6cee7a1b16c3a573d0acd8e13bc2b63d2b91bada776f714186eb178a452e73e78af5e4f1571b0add715cf15c17d346bf03a74371be5df832b8d864cf52db4878af5c8e2c3661b7ab82d1e4605e298eb3d5c669d31a695e17d9467d7452ee15d1874d46c1ca919c9fa3e4e9fd67cc320344f085743fda63eb6186dd265e8c0a11df204cebdaf60e8b67238534546745a13226d35ce8dd945988d3afb5e0697fdc986816974a51e5305a478a64b33b5ae7abe88e9a33267a94c9d74664dd32b5c415e869d00bd2d17cd9d4e43fac527dc296722213818ac1733df22c3195f8c53b7c8d73b374ac15cf97a1311a23629acd4eef5edbbe6c6430fee2fd86bd2e36f97e6a4febd4d5efdc59944da55cefb5b8fb847bf8f954eb2e6ccc13158264982ad7a5b1783 (by decide +kernel))) (splitAt 136 (splitAt 144 (group 6 7 11 0x148a6e7e80cb03b1fb909b15cefb1b9c02170260e5e0996eb036af0af05e664e09d4676f0a755fd61cfc6d9f1d7c1127f93edd8f35b8cd745ed78cd7d228d9aed92af927f49de6f8e44fac8b2482a3732c76dd7d20176352be11d72f19a6dec6a534db84e69906d9304626c966715933 (by decide +kernel)) (splitAt 137 (group 6 8 10 0x56558c78edb395fe2b35942d8b91865cf054359b9334c89d3bae44ee36db8c9bc8743c2da6dd7ec930b9eaeade6fcff7f0c26bf7f3fdf8a274ee4286acdb6cdf87eb7ccae66fc2ee9aae8423d7c647a4e8b22f32adcebbae9f598cd19b34f0be4dd679376bb1fe159c578d54d26f8afafa943dcface46893531c2dca352efe5af3d4a7735d0d84d6672ba08b41c2d63e568b4ee0a55dc743ba603 (by decide +kernel)) (splitAt 151 (group 6 9 14 0x18a6b496e97fbf6b2c93fd882b0260a27713782cdfb5a29dc9690c2ba19ad69a5df4e84a2dd554db980ac0bfd61354f2eff46b27bcf857432278b079702f8be72a7e9e7335ad7eaeb23c553dc1d349865c6b39be8785824668cd4e6e921cd60911a8159fd747258202956b5b6442971512ec74674bcde94e08c404c8ba5b57a9d4b86d7cb93f2dd24924ab72ae162df9d5ef9666e9da7591e62311aa771b6a05f43f33659794eb2e349bc270a8795b44e26d2bbace70be57d15177ba195737d66d3f59d66f5baaf7b2d190f8b5c8ad91df458cef7b95acf9ee75debeb9ed2cb9356644cf6c8f26fd7d1b0a979411c67592c3b462d59c5767dc2e093aef592e11d732cb2278729baa8d52e8e43726b922eeaf4c5ed7f15ea916291398b5ea9f335c643a1d570ac48537c2d43b910b0b35a6ac4e3564569b4885416a777e615e8cebd6603 (by decide +kernel)) (splitAt 95 (group 6 8 13 0x2a05f933791e863362bd00ad16a6d3ee85c09c6d73a101287638552ec7b9c993b4fba6ddad099644f37b9d1d513cd604fb6887bc285443a1f1629ccda6e8952b7857d7c9ecbd217432277946866196cf735aad49e4daceb3c8dae6dfe95e14161729a9339b95ecb3184e6982d5237ce8fb923d970b482a9b7ca6a4c9205cc7e4c0633476d52d371b7144aabb5ddd735bacf321c56649abcd689f3cd69a4f9395e7ba6d32c921b429d56f4c66fb771bec72719072999734c16e66421785f33a5c1aac39ad246eb732f2371921098491e868076c2686807f755de4b3fb509aaf948346877cc46e5745a2cecb05c5aac47274bb642986d2bf099b319a2ccc7e4c8b (by decide +kernel)) (group 6 9 13 0xb4ead70505d661cc790982750aeea15ec6e923ed743919ad9497709a5dc4e14e8644dc6a9f8be78a6eb8a9e5ce8e233dbb7d9412287d0c8603050383041449b9c91c3325966e06c5781a43dad10553c400d1217dd159b14d0735d0c8bb5c2e1de168279323c5de1704ad342d5687744af14e5073c26b4f1820e8c5865826dccf443b8f32ac9a05f93a76ca0eab09a45c069cd9830b6f9c811a17b915a200647837e382c5d6b0278cd4cad70bdad578cf3e4c130e62cfc998f1493e4ec896dffc7e579e6ea5463ccb9593dd2fc1e08d0b24c5753f54afca7e3ac9170dae287164a4a55ba2e49f3ecd0c8b0678a102ae44f2aaaf598cd623e685666b23357ef8b71b3e6165b58f5bccf6ca1729e4dbff29f8c8bdaf142c4af40437cf6a8588c86e8c89c295f85c2a17ede395e140cdf7aad1f8c8b31bd3 (by decide +kernel)))))) (splitAt 141 (splitAt 81 (group 6 8 12 0x22a9f943b8176ef7fd0ef0313ddf605fe5ac9aa32aeab8592ede12663cdb908503885e073cc66f0d36e243cf940e05db9dacd736e9371b86ff798ad0dfc243ff8dcd9d532accbd1a641b5eaef7fdc15fbf6708d995649a5a4304ab8277bf3e18971b5ef24e9e7ce1327a4e964cf52ccd4c561b409a1324bdf39aa6e36ca090980c4685927069e4b429a21d3e09a57085e4b5eb842f827090dfef7d3f464ccd54297126c8c6f7bc2488336f76092385f85bcc8f7ca3de134df4bd526f04ea9fd649ecd173a66b1582d0ee04d098b3 (by decide +kernel)) (splitAt 76 (group 6 8 13 0x84c6e37c9aa75adfbae729b67d74f9bc4b538b352708b229e29f783f0d1fc1ddc6a8c873336c8de27d0c36ce12e69cd4b8f76dba777c8de17c5cc4b7cd510ed93025518e3354609edc4e633bda74935526c941aa3050b11dc243b1e7eba789feba5fd834c5988e14bbe1ef56a1509facf9a25df8f53bdf0a95cab0b75a5ded93788d5bf58564cc930b85b9e7b4c86980c174d538c896e78d1425643 (by decide +kernel)) (splitAt 86 (group 6 7 13 0x42d13e53042d4ee34f56ed1d2acc89e5c370428d3026e93af81d2a3718560706103857cb87c20371a5789d097d2519e7b64467cd86bf785be5e2723fcbb4c46b9ca603d2f144e6a43bdaf2b2795efcc176e3cc96082cc99ae4dbaf7caf1425ec657990744b119246bc6414eec5b96c35fbe51b22cd46a4feb (by decide +kernel)) (group 6 9 14 0x3db845389f524bc79b7cafe519d3c46758ed021b7cafe5e91bc43f6490fc798b046ecc4b2cbaf16278cad6537d70b75e2cb22dc2b9ae9685ee2129ce92e7ca63b46873546178cd73d2b1666be5e96a4c968ed138d0d6c0e66bd382e668d7c4f73c1aae34c1687781e9643d9a8b65a6db3e79a4dcae659cd8391d0b5ce9e97b9e2cd79c65a98a7cc0680de3e46d9c2dcf50f964993178371c4d2bfd5cf81826be573cde202b2660a1b519a93ef55bd3571186d39bc9d6ec9b4d9f3e2d1da4515268896e586d8182d1383ee94a391a2a30735e2a10378183142f4a23a8e4b427136280b8385a3cebe17097766e8a1dc92a38ac1478c916724c476b6bf16ea5c938745c3e16435afeb5cc5ee74a754a3535a1481c56fcd1d4c93531588ed125b25bf35cb9f29a3142ce89e6d1382ed6ea4de33274adcb39b835c86d7cdffff9950470331b53f13a8f8b057382c01a596b9f622e0aad1823027ab4d9d42762e1913a932489dc6877fac86b5e9763 (by decide +kernel))))) (splitAt 146 (splitAt 76 (group 6 8 13 0xab8a41f22f85f4d76f34e49730b8704b645deb05c3c142bd543d72adc2b91e069b4af027a59f384f1f09a6721170bd138c2c99fed1aefd02b05a7789c3b95285663fd7c95715e0b45ac7acd2c965598562b60f05e5384ead95767d5aadf1ef85b0597311a7385fbe254b25aa5dea152fd588e57af52e635ac93a7ce75be9173edbd7fd20e497bd0b1cda2fd1e856f64b9dbff5905d172a44d173d8ff9b3378babf9b3976fac4665ce1021385703566437499fe25476e12b345b8df56cb6a8cb40b55a3c290382dc603 (by decide +kernel)) (splitAt 81 (group 6 8 13 0x584b98a76e3e44f875eb9fae35f14dc713946cb26dc8e8f0d73e58e6d176e8946ec6d1705aa81f170b89bbce381397785df14012d2abcd9b7e1812d370977355033406f3e19a813fe61593389b6dc125182beca9e0e6dec8b2ade47660744fabb50249c999cd2eeac22013064b648ad70be7bc8dfd0bf2e73d431a136f0d13b2fe7d34a6ab332dc0c07a58240030e538ce57a9df243b8d6f4be485f4dc36932478315080631be4a9c9204260b3861c3d9edb3d40d6e064902c2e085466cf59a230e625a17fce1235f839f73505badd72a06b70301b734278fa42809c2492a207090e0b32e709950a32e12e5e52e55547d78272b819285e04cd9a2d62f8d9d49ad719948f6e33fcc3be50df4dbc646bf44e1b18568bd7d1e44c2c867370223dc068a4a1dff9da62278b8426f4585f0feb (by decide +kernel)) (splitAt 86 (group 6 7 12 0xb8e917022e514db88df3e59f3d3ee6977edbd5f2dd71a3f7758a7d7d8d83a776e51705c2f9ffdcc6de456f97a1b1cdacd2250d1a2b3eaf52e2f239b95eaee361580c128be5d16ab36e27ca1f345b8ab9fa6b983b92b313f56eaac75b8d85603e4e137b897c8baa7af63c06f5ba99f0aa7b863fc1244f03eaf13a783fae12319cf87aa5c41fa9701580e13c014eee384813c1933 (by decide +kernel)) (group 6 9 14 0x72f2e565349893753d580f1f3d26cdf95e0f4b75f2c226e0a87d264f9490cd9ea649cf73d73f8f0c97353c862454e53c7b24873171ececc460382c924724e5713c9314e6bdce915723c172a57a2a91777622f8b187311b2bb794ed60ba5e57f58270b92f5ca89faf0a0490d927255bb33b67ab54b824e99460acd43b8f3b3e7f648703eaf4b3e60a85e34f469287c023e3e5e97d5ea72f75d3eaba971da519fbe1754ed3cac461582bb735470bbb702ec6bb73a0a40c6851ba491c15db88fab4518edc2945c1603f4fa5ebd576eccd3ed9ee536af152e32b667a95ee089c86ece0bf4a6d1efe179ac4b56bb754b8667c936f69b077b937c09fcf2b0ac999cd01379cd0bf2b075303d2c132c27b9e4900a34da99e9a07d1a58d6c16c2d1190ca13ee06759ac2d04864ff818539cea752a4d1487a5a6d45218132b76684ecb (by decide +kernel))))) (splitAt 151 (splitAt 91 (group 6 8 11 0x2ae5715c594a1c8f4e794ccb2491d88a9a274e47252253e544b054f23ccb02ca765ea48f3ee89d1d9ee48383e444eb70ef7fb69a47816e42ac46ab8dc0f593ee4cd4d9f99a3e0b01fd3953e132c6cf795f2c66033a7a903bd759fbc8eaa31f03f0d1e3d1c6e03f2c8b42f97d70a0992a9feac5a7704a1787bb2e8993cf34666ca89ea7d0ce9a3c5ed321a4b8793311a23686ab3781322f298b3 (by decide +kernel)) (splitAt 76 (group 6 8 13 0x119e2f7ded3bf49cc4e8adea588d53d94654b21a2dcc7e9bef6a948c7cdf32e63b5c64372f417c4e62312e32a7d254a3255c576d925a2cec998c18119438295e1eecb9abe6ab7a659a2232fba8c1682d22cfbea95e012b2c91e2c7ac3988d89be49bc66cb3515da0700f0313b13a7e859f563b44ee774aa88d39ad7a489576b44e5319b858b39adf29425a1581c13eeaccb227627ce5303bd6e993ba40695e66009f290b164b6f96b94f685991604d49a670a8f84ced7a0ad2cf9be709f384acd10db6b95b02ee4cd70b4a6f951b85c17c93eeadde83980c36ab70c81d198eda3def0e619b1a7dd59e164ce54283337fd69321a59b84d1325ba5eabd1ee5e0b0da1dd94fbe164fb06f82bf415a6d56f4585996c445e6d23f151255d8b919240b80c7689e60161a458af4e6baa785a5643 (by decide +kernel)) (splitAt 86 (group 6 8 15 0x8bf731aa595cc08018ae9e6348ffac09ad12d955216e21f9ea48f65f3cc0ded12677e60339a73772039a7e9f4f5675c6614c699d3ce9dad2662b614c7d591604c4b3551ba9266735d6d17a91bc5c0bdc1d3b5da8d266d34da17c357b33dc91735a6db3d17e68973eac06f949ba788c8698c86e9fe5c86e162cd6b39a2dd5b8039aeb4e8039a6b340fcb8901e9675c357b3306af7a21af786efd3f435b323da64c591604d498648f4a451397794f92288df9c9394be7cb59bb35f9b0d6660423310e5301be59ba909d1319254f166b5b6d13f902272eff4a5be44ecce522059e53d235fe5006598c09b13 (by decide +kernel)) (group 6 8 13 0x849b721bc3f295e3f90971936f0fdfc3cace6a27eb21c26aa4cd408866a8923a8cb9b338746ad3216261b6d3e94ecf5698459ab288fd4ebe8c868511d4734ea9bad0dfcaae787e44fbd4db6cb68d344dbd971cd7cb24d9a9a90f0f4a35f2c6b7f4e142e1bd79506eca6d9fe44b67f0c9f64ac43a32cd7cf442ffae1926cd6af05a1bb355cf0fc89f6cb4dedb7c34e8cbaa70889bd1e39dea922c4b24d5e2750c4d94f8a3d746431addd301d9f6c856d9196c342ff242c46d9f95c94fb873167e94bfd29376b2bf2b5181346af443b8b3852ad15084a4d2695ffb40fab746a5c654f0efab6c617f590d6b (by decide +kernel))))) (splitAt 91 (group 6 9 13 0xa073521fa243a49b7102cc8bc5ece9c58859282459fdfd92bf6687311cd331826568b3e132cfa272bf14c78c55d3e5a1645bd3754bdbb89c86b10b3bfe89dfb877f1e0f549802541f2e8b43c948f65badccfd340aa45ddb9728607266a6cf2ae50e645d6d95b2f550f8455ea91ff56cb0e72aa7e57f588e07cbf780448ffbf8e14c2695e47b125789820091776f604795e2b942fcb75c6efdcc68cfdf925b0d21fccd7e623c72f2ab28a68302c960f0511ac8250c0feb27c3f15088b8536e7c2a1ed43c4603ec8b7fbc86857da08e6998e568f3e4a933c50936f9f6b21a6a2331916f4dd38ea50b01a6d9ee9b6cbd5c4f80f536f94c58b4c26b4dbfdeaf975a65655aa84d15a03f2d0b22c0b95d4d9fd7e9e7cf525cacd5fa902fab01ea93311ad348e85a2df1e28305a9b40b4dbe3b2e16a2d9bec48d66d0c3357929d7a93e7d588c8b818cdf3a6d55b25e09e3bfde5ee9e5b0303e1690dca62cd698af9c3990dc719a6c4f13accbc1dd3 (by decide +kernel)) (group 6 9 16 0x22a77060f6589f3698c555267040b118fef958f5bd4f654efe5be43bb2f9cab8a729c523de84953f06636ab8cfc0b1fda0d822ffad7045fe5fa0e1cd96e7a0b7381956fcc468aa7c54f25a437d22ff52fab118733247afb5904794d8a55345a270ddef36cd9f7c6a5925440cab31b1394e3e5e6dac91fa40d4efea96f8ea983e369ce48acff4fd787e70311a25fbf0d44916df9e395b0368b90ddf0d7e7d781331f2d5aef921a2cc39830b7cb9162754f8cab448b751c5312f92d921b87166a5baced22ff5bf725b87fbd4bf390dc38b38a72b2903c17337eb95a6dd3bce44bd2c477354f36f498a7d663cae12072cbdff79303bb64cb6c9cdfbd5bbd08c3b8285f9331ea58b6fc44bc43b992118de99249374c8f16f0a47d2d01b16a387922dce6a33e48fff2bc61cdd2e9026e90199783e546e4dc3219d19166aa7896df408f04ed786ebcd6040add6e2625b8dbada2cd58bcdfa2e9f560381a93c4afa3cf8ca03e507092b71e29f74bf95fbe2c532666aa219bf069340b018568b48f2608d4e00c0f09a658382e4b (by decide +kernel))))))))) (splitAt 82 (splitAt 112 (splitAt 126 (splitAt 128 (group 6 7 11 0x15b638e3969d7d2ca680d71dae96eba441b9a75b6d639b8adba5fa64e03ada8374fa6e03d0d836bb783307ab074b9a6c4ca683348c9eadac7701d5bad2ee0cd32a7bcfedef354f79f2e7eced7a68b73a7a5d0c33c7baeae9fc5a655bb258ef45cf574ba1daee48b36ebba59d319a2df55b980ceb (by decide +kernel)) (splitAt 107 (group 6 8 14 0x1636936ba4923bda43559c570d1793b9ff37cd2ce9aa452735eb7af0af51494ed6d3e5caaef9dac5293e5f4c8c0ff4bd64a5de2b15dcd37552f5b6d3eebaceaf59af4ef98f7ed68b5b866498662bc6daad1db73bc382d9248e28536ddc7e6f9a59d3c5dd2414577a972eb9634bbbf3d4a577a4adb521d577cd469377be2949cd3626299ce57f490ce999395b0df2bfa48629aa59b17fd7ca5dcebb8d498ad24c2b499966f9bc449a0b05f3dc62b6ef1490f4bbe7e99287cba4f9e3cc53f7b82190d13c68a329d8cebfcdde55e1927ee3c75ca76365bc1c416a35cbb6d32c2eb3469c568aa21b5fe3391fe452579737ac8743 (by decide +kernel)) (group 6 9 16 0x2b458b911828ab1722dadb2e395a546e19cc687fc97a39b4cbf321d0d463b4cf41b5b6cb5a16193aa8cebe58a86e0aa3327197a14d56990454736adc498db14a65c63db86336fdabd472386cf7cb9de2ee186f9c2639a6c4c868e656fc1530a3db719170b25173c683cecb86f9baa9cc675e13cad1d3c86db3f4b83bd49828f15bfdecb7ef00c4fd247326c9508b729633ae32a71a28d2efbcdb3671cc0aa0b9ab371432cdee6ceb7f288d9295f2947bacc6ed5a48f94b1a8f865b68f8aa5f2b8759c80e1d0db13b5b4facd01d0e12a3cdefdcfca675eb364d1f63bb995c8bacb9f778f3b3ed17aac6ebd62705fcb731e5d7a5df37270c5f4baddcf02eb691f09d665b65cbb9f492af2471ab59963ce16b6fa669a385d89ba9d6a36e708a5ead7176e441b75aa762703f2f86e46f4e2e33cebccd5e653973f58c9019d6c30553b2d3a65b87be2cb6c93f4a9dce7780e47193bd173e0f7266545fe63b9378c905396dbe16549ad6d956fc04943b5db649fee796d518ede19cd566ab488ea8bd66f5ded9a32dfbfcbabbdba5907495b8c4d06d0f59c3892cde274bc49889aa3add8aa8a670e57b5aa166e59d715873 (by decide +kernel)))) (splitAt 131 (group 6 7 10 0x158dbf5fafb289e691cabe8b638af4b0ce674f15f16991490d8f450ae36b1fa4dc8c9a3d8f4ae99bad3ee0aa7f6633586930dba4cae86e93d39dfb3d33bef47fb1c99169b4d586f92a6f944b9330f97cfd6a2d990e123e53ab1f95a4fd277e9743dc9a32c783 (by decide +kernel)) (splitAt 136 (group 6 9 19 0x768021bc78ed50033ac7689e3b72b22e32e795257e59a01712e41b054ecb41c1db9629c1a5714877d6e07538ed93d8d01b960817a1ba442f0755faf28737a6c92bc520742c9287ea54604d2bded726ca1f83aaf177ebd7c9deb8ed46f0a1cd29cd3626495a9e392c6e0e3c028d99f25ce158724efd716037525dd470dcfe2f01aa3498566be7ea4bba8dc6033ae15933ccb6a9c0e15e9764a1fe59ae2a8f05ad72dc9c671511add566b659907322d49c25dd9bf2c568916e8404f721585eef84e10d439a8d9277a1fe580cc6435a6c57875b967f86a9fab3ee04e4629b1ac5e36b9fe8eb5ad0f7cb1793dce04f071b54e5dc1466e17bcdc6d666a75add54e04c8bd494d3e6534a6cd39db04c4ca6eb7c0ccf6b35c3fd7c5d8e12751b7ef75bef1b5162fd5f0d4763449fcdd6f77aa546158a90b1b75ed723b1bb9b1a15e13725dfb90eeb342b5180e1375e132322c154fc9538c6cef45b74279e547d5f1743 (by decide +kernel)) (splitAt 141 (group 6 9 15 0x1da1de116e95a30974f14f1627faa0d7a63b74fe9aae95cd351fa4583c13dd26dba866f9526e583eba58d33ac53a98be4fca24f4a699e492a3abe1166c4fd275d73758b85d4617c57fb4d6e982d8ac0675e2d5ea7443ba3e5a16cccc71913980ef5b54e95a305617bb8f3f2c368774a53fa72ba3335abcb265f9e1b4d70757993d073454257cb578f2c6e9f29a3320dcd38cb8d488d36a330ca51f036c57eb24d47eb5bfb5c9b273e703d4fb7a6f0a7c91b96f9f489d479783c5dfa7d74f11fa7d4f9a8df2a2151895a5b8e69b1339a6aa2199ac53939d789b0cd3d449335506af4c69822b358cc64d9a6d12dcbc09b6a7e19b6de9d47c59d7cb67993516c7f55a8f46b979f6b070e685f2e5119b33b1c2d5422de29658a515c08504de461b6ef3caad26e54435185784e36ab78db23467435efa1a0364b1e0b4c8ab85c859d333cb9fe9b059f51c8d2bd526e25c15196d3efadde9c596d8bdeb4b0e743 (by decide +kernel)) (group 6 9 14 0x1e9f48aee6bf29d699cbc8b84937fad29afca7591433655da859ad9f428d9992fd226ed43722d19caca6e9fb435b2524ddd3e5939f7fab67cb57e9fb37530cf1589e2e56a3b181305a6a54c780384abdde637d54b7e2cdbe62395a495054cc6c5e7367ad29e2b6eb84ab8afe1b2663866b953cc4e4b295a30b3203988f368f72a01762e099464a9973bac4b45cba261377f10f326d96438e4b27f916f195398f323deeb2a67343ba33ef4da2b9491a8ec6a4e860a0d0ad14149b80f09a32c687325a4e17d381246c4c9d3810681cfd2e4a068033ad14b6e80efa59285e7370bc0fd3add5be9e26e9e778130e723e48d7e4f074c9de85e251c2e85b73c1e2ea463f8b7595384870927f924b9eb7824285e5b730198d15324921eb3e9a4ce2d142fa66a926f137a94f67f9a4d98be17428ee8900ee75e9604e463b57255f122dcb6db1464dfd270c25cf5bc1166dde55f4bc2615e2ce75ba16e4c175bf16907301d0e2b (by decide +kernel)))))) (splitAt 124 (splitAt 76 (splitAt 107 (group 6 7 10 0x56bc15af4573c15abd67a582b5fb479ca3963923ede0a0a9589305cae15a8d46b9e64b1af7c57039186d2ef893264719a75c3691ff59b9f75c93aa0f0bdc91edb91748f47973652af62112fa56cc66e248f45e262b2e674e123fb780f5ee553b7a8c669d702d8699dabc97382c6b (by decide +kernel)) (group 6 9 15 0x2723dba689303b245698c8bfced01eeb05b6f9493897a57a1ac555690c8b518cdb5225278a881643653af24d7395dc688d29f1679323cd7a01778b39db3b48f54c1d523de6c56db159936c568b79da3b6bb95321973b523e7695f23e1a8c55c6d776af25d2d18f966b6ecb4cf73cb315da99f5cca990d4f63b458bdc8cbf0b7287cd922ceef79a55c5baa54bb5745d22a775aa54b98cc6acd1dfd57816cc86a3c2615a3c7dbe734781273c30a01aa7a833c36b1af73478de59c238876b87238c8f7f5947e2f07123d2645a0e94c79ed3a95e9406196095edb74a75cf391b4495c540665b272ba125764ddec9ea6b7aacab3e68a57854b89d6b9daa726cadd171a3dfe3d46ab6bba9cf8acde6ef32e76b6e7ee7c235d164315803464c1c4f73b476f419e54bd2d21a8f860b0745bbca9badbbeef3599f3159da9b7f990d4624deb0e6599af62d5afe2c66b5fd5c49d28f7051253b56598270b9ec951b6b9475cf16acab9196db9fb9e3c64c171e32541575cc54b2a7828c82a8c4b7af5609b574cd2b0582851af04c143689689fbee8c63916f7bf1ca9634e006d86e2dee9cb4a6c98c9d733c6980d55cfbbfc0a9960ae4cb64ff798cc99570bfb60b69a57b0faba6d73e8b02f0b (by decide +kernel))) (splitAt 85 (group 6 9 15 0x62ed7bef6dc7227b1dcdf2d336b614689710fdb31ae16ad19fe51542d6399af27125b71dac379b8a2f846b5634ad1594af94b5623c2f94cbb4d6ad146b4668926e914531efcad49b65c6b25c2c9379b54fc58198ddae079e60641b95afce38966256a7744cd0ab3676341f5729b6f61971cdd91669654ee458aa240bb1dfef96cf0b8ea99783b8518d91763b35abd2b8ac13e543c269d7f18162a87d5e8932fc58ec13afe7852bb57a4fcbf48e559b093da5ab069923a8d02c6b466e345569a25958655b561789d51b34e4e2479a6dec681668e44bf12b361a56e3b5ae74397197cf460e5185cc6b45b5a55f4191789e52ee65c6fbe74abcca6e0d1efa7771a0f0b4545f3d9602331af570bd5c222e924f89bb692cdca8e6d4bb4a1f036ccaa3189c31c783b1c176959b0c5135ccbf2b9cb24146d5db3c55bf4365c75dc54d8c5e18e7c4ad664ec7ca87be70e64ed6a8318ab9d435715ca61ead3263870a9371aa72afd4ce39d2e95d18a36270ba2cf046a3389bea5dc60ad7a8c4b61b67e6d9d3239b566d953c06ce1fbcdb2d4acc9b72b8c8d2be5026399517da9ec5d33cb49b6a4fe6c33d553b5371a0c2b (by decide +kernel)) (splitAt 130 (group 6 8 14 0x4ab5f0b46bb555b15e1f872a95a64296f8db0af5b56acd76db781a3bfb7fd25462979b0ced654e9b96432e7eba5b28a45b81253d02345b8f3eac5240730e1e2b4a629d1856a34869d77abdded072679d751a95e2bc3f0c72959a4eb8299ed5ab320dcd379b6a07c115b337ce1eaa03bcec2449c570a071eeeb61680c59d738549b37de88a595d58660b1acebbae855d759bb5697e99db602ba66d37d50ff5d4d56852ac163341669a9e5dfeb3a785a8d2af7ddb1f5ea34bbbe68b82c6b057cf7351a8dccbc1993 (by decide +kernel)) (splitAt 139 (splitAt 67 (group 6 7 11 0x13770f6517ae6b9ce503aba90e0af9d81ae123baf94243759a641b05502c62644d5f2e978a2cd8b2ae68944db323d87582c6bd58ee299a641f05502c62644d5d5384f365ea9e70687056ac72ea790ad0734c836f9d543a8c730a839a708de7946e2c41c65abd0db134cc26ef1ee2cb2c1419d7a91bf545ba0c8b72c9494c89669906f536455b1cac1645a6d8eee475af3 (by decide +kernel)) (splitAt 58 (group 6 8 14 0xf23dc9b22debdc5936cf9f75059e42681701722427ce5d8f546f2db15ea96d8aea9da9a707ab54f964ef4e5e0ec72f79a647693a8aed763364ef4aa6ded50fb5aad928ed7639521665052397af0086f5221cb4a795b19aa78502d2681f0172a310da64103f041754d11cf96e5c64cbb50d60ef52aa6cd72a35520de56ce9ee5af29a35c65071cf2bd4f28158ccbe0d460b3cdb3b035c3e7b57195be7255fb074d06c4c9295d162acb86dbf2fdf633268a295f8b55aa36afc6f2826f09ce5b4c9058d643 (by decide +kernel)) (group 6 9 14 0x1a94ee4a23d4f7727d948cc172511fa81627b31a4f996068b446d60fb6a64a278cc13f502d7314251183eea9a3a519e5c2c39f5ae7529ce0bfe7a9dc88e729923c2809a36dd2b84893fe7398486d22ed6da699d1083a9de2bc1b8f952baa65973e29c94a7023651e797946a795f8d4e22c559689c1f5edba6db1993b4ede2951b57fb4cbc1f69c1910d6437cba906c89f24fb11a6ccd2d46434b519239aae0d470c0cd2644afa00b2ce5ed9b3b66c9e5365f2eea133b6c657dd63988ed2b8134dabce91990dcb866935ce934528009aaa5669d4db3127fcc73178d22d41f5709554ae72e3aa6b9d4aa936e3364c79aae8f536dcf3ddf6f0a41c170cf966939b6e35ea5ab84a56e68b7107a0d89c2e8d4b9c6fb5b6fc67b9a0e0b5e62db49ae7c21d052f499c1daecd28b50639f3ed2d4231cdf569344bce4cbb54738c9976a10d9a5aad77fcf94cbb542e71ada99e50f64a78079b3d2be802e19967288d7194c9d8f52d5c29dc43f74552e1bac588362739c3c04db05a0c80b5e61bb (by decide +kernel)))) (splitAt 67 (splitAt 120 (group 6 8 11 0x16b6b35ccbf483f5c2b57a95e60c9d06e5ea43835f25ebeab24ab822970ac92ad46817acef687361eae9743ead5e64d5964936324c16359ed93951ed02e543904d868964c64963af332872b8b1f9da81775a03c3dc2b56e5e0ef174ba1eafb5b0ad7c2b5f9dbb6760193e9106e5da8d745eaeae935c88e4a0dcbd503f86489f8bd5d2f83f9dbb43b42b8e70badc3995b026c3d49d71ac16f270ef5c20a55b874bb5ae5c6409996d5a53 (by decide +kernel)) (splitAt 164 (group 6 7 11 0x9357cd72efeb2a0186e39581bb7808e63b55406e5c16b993808bef681dc6d9716c345aea0341856691498fcb8edaeea346b8a7a6692ee75dcba2d92ade54e9977c443f097363b8c768ad33a0018ad5eab7cca9606beade68a639acd0079866e5c163b5cfaef73d7bc0f1582b9e2d8615a539585badc54cfd2603639af1ef5d55475cc1ebec28d82c6b040bf11a7880801f9b9783b (by decide +kernel)) (splitAt 43 (splitAt 186 (group 6 7 10 0x1f2394ad325dd32c34b9db3fac16dffd1bc8dc2d552b71b6d3177a8e9a644dfb0cb4a9a0c2b79b21cb17ae8215ab26da4d29a23854638ec9965ebe26363c2b5654c76b1f55abfbec783b15a5de1b67ca41f2499ed4abb565cd86977b67f58e788768ed10db0fe68a9532e7b9d2b66e3152ae2bb941d931ca01163eae126ed845a54d0615a53 (by decide +kernel)) (group 6 9 14 0x2a7bdc72a6ec902fe055ab5a68d9f8fadeab313ee7ef0931cc09dac77b7eb96d5d57aae71daacdcfd1b2784eb334ab3c8dc2d9c7b8d4736564a33c19d346cfc7f8c4ab99dabc1dfe7ef70c752e29e221ac38c89eb9d8d072d02fe0c62915ae5be7c60c1546d5a5319a33779c72d68a639bd70af7dcf51bc2bd71cdcbfdbb505e38698aa9de8d8eee5d33e593c5126291647bce384a291e65965a65c7372eab14a0148d7cad58a5ebe8daadb6c2d56a4e26b2db66d7b971cf143b562876a10dcad752a6a4ea77d4d96be708b9a55ad4a71aa85f2700acc8d9a4133e08d58267a93b5ae74a72e39a29771238c19d305b0b0b23821d385eee69c586f4c724dfa532b266982eabea6eb40e8d9c6b8b8cb56e5e0edf2394ae56ce5dd336cfeb55252e6ab6ce76a56e30db55271532d5747d59a6c6c9c020e0ba2e322721bf9fbdc29361c665719be729c2bd30e0d64913953efba318df7c45008838c8efc54bf76a65e0a982a8dab4a7a1b (by decide +kernel))) (group 6 9 15 0x54e367b66f95049aacb98e6d88de76a57a5be495cf46e5ce56d9ced4adc6c9a526daad8c5716eb2a7090c2b3ca6d51a6d02db6d578f0778a07a6d31e3f49a4bbfd68cd369051a531dac7518c9d06a35cfb3d771abbf16cbd9c9bb6ce4e23d2d325dc974fb16cfeb555af53954e9f1d1779c16ca8072348cc535ca591b2e0f498e70b554adc68d5f6734a6db3f1674cb2addcf24d6feb98ed61bcda5ca6fcf558e1bb027e146c6d825336af076790bd8ea5f922bde2c768d63b5cf815cec7881106bb6cf77baacdb197ef531792409f82a663445ba2ea54cc7ab486d5a53d555a55e70ad5936c72aa04fafc5a9c764e15af95e261953f4d2dd7b90a41e2b3781d3faec679f3d18994adb6b1d4200ad325dd33c981e55b3fac53d5d28b3029b7aac56d920be832c26c13c6696a466e3cad8ed02eab67e1d2a826ea0c2b34ddf2b4ebf9e23d2c73e7e569eb36abc0b1ea6cfc5fd74bc5e21709abc1fc26cabe3265d73a5f3f5371a539a641b (by decide +kernel))))) (splitAt 148 (group 6 9 15 0x2af17bbd12891be4764e76c520d1d9f4ce535c19d98e5a97f5666a9178bb7bd71dae59d6bcc53ea64cd2812b9162ae79d70cd66db3efb9ba5aaa5e6771b132a7a9b6fb92afa0e1ba2daafb9f3ed98255f45bb5a0d89f8d13f9e0957d76ed6835e70592556e0efd5576fead986922de9aad81c2997c18ab9fc8aa27502b5ce637a700ab52e136d304cf3e569d386dc8ff5e54f536331f93808932e05b2f7743b291664c1c3365f3e0fe5c7cb4a327397160693249febd33b582d82d0645cabae257ed6f4ceb5e649c5ce55e22b5aff398de9aae97abd5529da49235f934da61e994d5522f236a3d524a31041703050f148932605be64e9432c1b130dd8acafd79dfb3f2b5fe7fd38a05b27b380419a5070d7af5bf31ea8d28cd25df546b6b69bd7ab372cebdca2d8e4f39f205466359a51be0cc98e6d5afb6635e7e2ef719a557ffb1d23b4d56e46bee5e9341917c3 (by decide +kernel)) (splitAt 157 (splitAt 58 (group 6 9 17 0xea37c263b2b4fdfcae3b1e6db670db71da07d8cc1579b78fd63e62b20fcd73a656678346a16ac8bc262b7cf738e7cf82c56cbeb15b015b964755f1bd5e2b0ea3eb1daa70adf2620225470b8371b0d43c3f5c299d46e7137b932fc231b8e6c785c1dadde0c7c76e2663f5322dc6b973f1f743b54615e133c99e05291ea32ad1d9b6759a55c7693ec863b6cbfac769df236f1daace54631de03638a7072badf49208b71ced2eeb971c5856e5a9305b5e58aec62a2902c576cbe22f66629339d7cad7aa8d6458a8a48664ed305eb82951ea8171e57745a99b221c5703062f02dd48e2ba6b9155e39238ae9aecc8af0621bd9bab8326c575bb79b3dcd275f04563cf54738346754ed4c8ca45f28315d6ede6bde7b62b1e63915fcd73a32233c4d90db3856cd84db3054c85076e136cce9e3ec86d9c2b2b62bd5bf13679b3adf8c75b390cc13ee36db73c98eae7685624cd2f7c8c16db72e19c65737c83c465913f974a64518ad9e522dd1239f31e223dad0655d23c570b5cf1624faf2b444be32dbcadf3d4e63dca0f96f9210f63ebcaba39b66a70ad11541a26146e346ce818688f2eea0b1511d78ab8d54c4538db1dd168eeed55be0aac562bc8ec7f5b13 (by decide +kernel)) (group 6 8 13 0x2184923cc637644db014136d1857af2be4cc62aa314c0cab18ebac03ca8c9b6b9ebd86e2e20d9d115934556f83962b85338d7c933b0ca9e1359b67eaeaab305b3c1e631b61b29127568f938cf215936d86d95938cc24efbae125dc490b8cc654dcb52ff98bd96f5f6a31bd194d6cab31cf94d3a12764f73d7ee6a9b882c72cb4c9936f2b8611675e29538b0636aa4db1e6c9558aebce9fe4cfa4f5e8e32b9bae13a7977860e24cc654e769775571c170ce118ffdf6dcd344e73b5e379cc53f4973d2acc49c4cf2a5c9bf3b6d6897e3ba8419535582c2b45b9b4464918cab88732a66371b13 (by decide +kernel))) (group 6 8 13 0x335e6bd60b5ef8248c16e1cb6bd2471cc7217937ec80b466b9de9b53ea6f98252b57b015da4cb0ea3eb3a68a2074da8ce08e33cc25cf882b75b211f5b96a5c570f6789a6772fd757d9b56cb0423c6b8c983279582d1bd93a4d36d6ff1749ad7b4f86395fa5de9a29cdee8b9657d5723a5725ae3b598c7727a773d4a94f9e6039d56f59e5028c6b7e3c319a7d92a34c35bcd304e2f5406e59d76adb6098adb6193b5beeb7f10d7898cd2838582ed5f5315c5fa9e134163d71cb7bc47ea67827691a358ae8302ed6e1e95cf820d68cce9b13 (by decide +kernel))))))))) (splitAt 115 (splitAt 136 (splitAt 85 (group 6 7 10 0x3b70855fbe1718dda7cd25cc76b52b30dbb35c64a2a6ddc682e9d726c57ab5c69b1c6acd46030aef6b57a5b676ac3b8d66a9ee30e0382cd70f450b0f52e56550f7198cd70f3501816534b359e3685727b55afea1fbc5fbf06b31a1780d4743 (by decide +kernel)) (splitAt 76 (splitAt 193 (group 6 7 13 0x6a80dd262a05bcdd4491cda8ca63419ca98ca36b341b9822d9a49f5a99c0bab19a67b5a05946ed681e45b153a6ea2401b6a63fc8ab8fab28d80d6a62ae71512645b8e60fb3c98d11c0dba066a913a8c7275e2bea88c0b8cc17318cee32bcba06e0515e541ba811e28831b133caa6ef0666b7798dd399826a352608ae8cdb37511caee5069cc4b (by decide +kernel)) (splitAt 202 (group 6 9 14 0x16364f1b5eb04eb74814204d4d96a98ed84e17b331b27149d754c4b849384f4c5bea4d5759278daf582758cec137eb14cb6f3f69a4645b2da0837f26e9f2e137236a385823d36db2b55817bcc12ef15e06ed6f406fc36ef19abccc68a2c4c66b12a446a4fc695e43518205e139503bd3158bfd00de3af331ba516278ac4a4d4608172a4755c24e6e214ee24d96a57adbb1aaaa7067937a0205916ce980d01aea6301aea6301d946d130e74539c20c6a6eb54c6760a9e17380d4e633bfcb816da939506e334c72a05b137553833f23b5c625ea8053ba83384e17b73540e312c676035d4c6ea670600ed130e745398ceff249d718963dd02627a21946dd5d44b84b84a21d532dbc9d6e59b84fb3066ae16c4f5b7f34abf6ddaed9f970a4d14e5b1d448a4c676035d3ea0590c1ff6354e0c19db5375f521d5304d9a52f55c271ca89322dc73 (by decide +kernel)) (group 6 8 14 0x541f2e6a6535cc6a0086762a8a8c09898a813505408a36db48b6cb15ed446cb15c478d31f0d95e845bc508ce1354605d58cec26827598daa7f94e0cec26827582d74ad328da2e712229cc677d5b6d22d896cadb48b6ea0370b870a775571916e541bf1c76b8e14e7d58cec29ddedd2db40b6593bd35365aa63b613ecc164e7554c4b01b0856e484fb712d95435319d84d300cf2e0b40b95b4fbd322dca5173916e522db1573f1124c9eba96c4dd45479a70f20cc677d5daec16ad7b519a75a89a6136540e0ced4c7e4c1abc0b05b69f3a7a7bcc66cd3541b81debc9dabd3359381753b (by decide +kernel)))) (group 6 7 11 0x1da3b4eb753c80c2be53bfb2e00729d633b3c886270594ddbc046ddbf0007e6b9ebfd88e0f8bfaef6cd076b13953ac369d797958e655d3bc0615a8dea687d8b9d416cb704d083fcaa3743e45bdc893a9b13fcf11d7f5a8d73c114d93e0faf97ef15d34c1abd683b42a0bf3f59d36270b74b81c2ffa5582c76c2dd2e070ad560bfa04d8267403b5ce35f5675e0ec4b (by decide +kernel)))) (group 6 9 15 0xf4bcdf6fc58d3a81793e13242ae6b346bde5cb990136aed71b16d71e224fcfc4b931acb2ab7872a37c7714e11d312e55cf1dc6f927f91bc69fd7835595aa3ae04ae789c3c577924d0d73ddccab384cd4cbcb0e573d2cf9ced41d7f2f2f5e51929c9029acd43f2d73958589851ab3a7cbf93ae2f1a1a60b4eb97735c1d57b6577ecb57c375275ceb1af4bd1a29eef1cf1227eeebdd0053e593d0428d7ae6d5893bc6b3a705c2c939225b8d73c977b46bddff91aea32daa06bd977b468838aef275c6965636af3af35e1c18d0c75cd53e7517b5952b95350c4f10a6d58568a5dd0ed55c14ab7ebe08522956615c733dacca6ef4cb42fd2e1cb1b84e2b1a629523533a8aafaf953ae488ec2bfae2956614fb309774182b119e04cb53f5a78dab35ecd8d0be69a8e3267defc69d7384bba1f086b3a74301a674a170ee393f140e1c338150eb3272dbd9066036592f430b41c235e49563bed70b170a00c56b320becf64061366be97c38ed93c29c7371e0f6490c96d36abf726834f4b951af05cebc3c7fa699800a60bd603546e74829cae27d12cda5803a723a1b57cb64f9269e33466c2df260cc6698eb6e9e2a59fa1f914674f96cba8d62f95b19b8792c66c93b5a1c731ad2b (by decide +kernel))) (splitAt 118 (splitAt 120 (group 6 9 13 0xdb825349038b3b27d9c1cb0a03b2759064b18d8f3bc947dcf87b1f2f2d9ceb0db81299e74fc123ec9959701b4793f2a536a7ca97df395cfc34163aad79c30ea4a3694e1e1c289699abc4e65aa978b35e6eb4ef8571e1e86d269980cb6d9eebaad3bf799f3418add3fd8034b3ecdeb8da95eeb9f3f591d0dcbd4d3765aab6e99f3acb5761a6c53d15c9c934bbce9f3ab4cbac972419b74ceb91993dcfb7e5eee4305cbf2bd694f94c929a2ee4eb20df03d7238da27b96af1d4ea4c5bdac0de3c8ed4a8ab64f5b80cc7e9b67a686436caa6af51c9665b57aa3906ea24ee4cc806b17c1d47e1b0b63f2ffe1392c298aaf1721df3bd3397fb3bafc34da5b7d82cc4b85067b2871b5cb9949704e1357ad7827b719ae464eb3256b4ef3a70ccb62ec6eac6d8daaae33af59e56c36c9c1be0cc9d64933cb6b93d6734c1d60214d4a9f1de460ce172bcfc73d9925c855d13ccb751bfb9675e934a6c3 (by decide +kernel)) (splitAt 92 (group 6 7 11 0x29ba7c9fd21440acca6bad3a12639e2deb1cedfeddd3d5aa58f74fb31270b8ddafaf91b0d54bbe66d99d760a35968c6cbb924ce1df28fd64636c33ac469d7b6fa5d66b30dc4929b258fb58a96d12e860fe14cf53f3aba61b436957d1f4d54abaad933a65b58694e69dad7069f5603 (by decide +kernel)) (splitAt 84 (group 6 8 12 0x5ed8be4ef9ae3e607990a756f342b93fd3c5aee74d92c92aec921ad18be9bc7d1dcfacc561cfb3d9ecf73b1da487037470355be47983b9233acdde4b658575cd59ea4a3b5c33b5087ee9e64ab967fa82a870364ff5da6e9cfbab3bce652be664b9a6c5e06b333a76cc06536485364bc1a2b6953d97d58ac9e3410ddd371bd527c9cb2392ffaf247278d0e9db3bcea8e64fd590766874c4b1a58dd3bdcfb9e4cea029ab7865203fdbb9bcd9d7b3a663962f0f16f3769b254b91d0d2b4416857baef349bad199a991a995d78212529b971463152aee715b75af3bcb9d0f7593c8233d48cd4ef27b9385526a355af99a71b42982d8e33311b5783 (by decide +kernel)) (group 6 8 12 0x10c17628db1b5cb3cb9fd7897d93e46d3cf56accf3d7eb351f17f953967f72140ab4d0e57623e7d582af019c8c72e5e9377de4199e4c6d55b649d6e86c9669a0d899ad933355bcb0d564bc908ec29a2a87bf0b167d92f7ee463077d8675ced63e658f35d9281efd665cc19ced550a26dae472c14764f33f5f32f5b9f0b35c558b89793d572d8654faba180d56d36dfaa0cc07cc720dc06e04180f94b6b9ebde460f28028ddd31dbaac3050625aa81c170724d3215278406f3755abc1c96e32da5b76996df671b44f29ac751f17b912057b7a6699539e54f670adaeac72bc0672315ae7877cefe9a79506269da957dafabd52e03301d0d2b (by decide +kernel))))) (splitAt 91 (splitAt 80 (group 6 9 14 0xf29dc53b7d8e1e1e93692bd8f42f1b5a6ddbfcf8354d1f0b2db7962ed5a374b344fda166e7e640ba18d72a9dcdbe57c1aa97188cd76ff2f8b61b296d63dcf02daf3375f6ff3e0e33e4c9f6f8047c5c6546b50b772f05640b1ad320c01ad4f13bf6b01a34a1e169590d3a7beb2536f3fb5d66092472c0a47eaca74e3c1c6d03e8fcb79b65c174c29ee4a6e01da75b2536e0ed36e3fab4eaa64e14bcdd0d875b536d9f863b78ed4fb28792f4b6324fbca70f6bf526d794e68853bb93ea5b270a653e1d0e398c74efd4f1e8a99e236663493e8712e3992753229b20dc6555f9c97657efe345ab478f43dafabd495653cf4019b28712997cfccc4fb6511fd0d1cddb6d16bfb9e530745916895489f77ba91f5913cb988f6bc4810b736f493ae4f85b88f19e272f5ceb72ef1922d86aa9166cf29ba9524ba496dd66036f7fb4826aa2791775a739523f414dbaf562cf394dcb74f1e55c8143a16634ef287f5f0335bcb9d0f3ac16a1e14f06a5a2814a65383b42d14084f0afdfc72942ce9d2d3552dc9f9603 (by decide +kernel)) (splitAt 92 (group 6 8 13 0x94b524e79c3d36a0ec7e9ebc8b472a2a94ececb4fbcad17a32e699a38ad1d59aa94d33e17459a89f495672a778528b366896bfc4a8100fd3854582acc9b6085186a0f138597316719c48b7caf1231f59b478de4a5dc07d58670683253ae345c8b1cf22e14bbe0c9497ab2573e02b32580343a789960e8bc2d399af8c3a2d308b4c147d29a2d92795a24637526dc1a0dc6791cc5345c70e3db1545a54bacb361cd1698cad1497f9d1eac59a4a5dcf98ad019d315b0b6c783c2c49dacadb1b5edd87272da2b4abfd580d1b3857f6e458ab9e55cebf66cf6c8da57c0d0ace76f515729b47b269b483f633a74596d15b60c6896ce9c660bc7393d64ce14c8bc2d15c827a5be3fcb1e54f115b5bb5dae599d76dd7634cf9d8f4370b45a9971916d4f07c3 (by decide +kernel)) (splitAt 84 (group 6 7 12 0x463f19b26c3548d4cc6a4d1666b27de4e999bf7c4c7e5953c4a5ea7e254b9b12f16623729d968aa340f80b3614c49dea5c4b873ac957b18c33c592d2bbad133b572498023b8ac5203ec9174352bd1ea6f69464a653632606b04ed53f51bc5b64915f2ca37458aa5ee9f1e58966352ff1a61490ff2e4b2a7eb241528db2982ae6c92ec6e3 (by decide +kernel)) (splitAt 76 (group 6 8 11 0x30df3c64cbb2ff9b6eea0c322e675c06bd6d4ff3293ae67e176de56f9e0bb53aa97d59474eb99f8ab313a694cf295d8b74b9f291a76fb2e654e5406e13ad8d55ce2bc32a694ef255d0e8b50ee34dbe7c2e2a0c0a62b6cb144785f0e46ab794e62a0df879b4cee332c8b69a1495a2e336ff52ef6c65cb826eb42977a27d9e16289f9695733897bacebb1e279f266746e98f72f7239222a6536c605c8c06e255dce63ba32d2b44857478ff5b4c75c6b20da2dba11b5fe5c2704b3516e215247a2468bb890a99474b3ea5c2c6e331ee78f15d52478f7cd2672e7b454f133a705459d93066c3 (by decide +kernel)) (splitAt 120 (group 6 9 15 0x12b78f6713a6506aac066a7733d0f64c1689f0f14ee020c83b1e2871db6df0bd1926d325c92fc4992ef25f88736192efa71679126cf98ad59bc34775d52a926f9d6c72ae89ed9eac1f4e49f41c73548f7e94b9ced59a831cdaa9775cd93a5a4a1f4f74c9b649b9a631d59a29f31afdf8e934b9926ec9acd0cc54c1980f5362e83547a20c92da9e255ec4656697fcd963c44ff3ca9a0cb6d1ec201ad1e236499b3c1a39f054fcbbced1f5b9cace8b5a9f0c4719e3c77c68b54c7731b459965b5298be7a2d86190c946e9713e35c36a60f8a3ca9833daef35b64aab24ec9ecfb3c36f6423f3e7d7e27757ab0dbca75946ca9e389fe53bca3763e58da7cceb94a37251b49fe99367c36a774f547bf35faf59bd924d8332da49d9ae340cc636637cfe7c9fca778dfc36a78f9f75f1f3c4b34f9e8b54907258af0ca9f66af52b4d87e53aec674c946fb10a1ce168686fc29e3d46c4aef9d0d850e7cbd495f0d94ebf9dabc29d7f3953f2c9bb631f3d97cf2595341d162b8852f98a8c7f4ba4de5d2774f2b8da2b5af32d964f12f1f969362ba6d4efadc0f01b2e0f1a0d16ee62b9af961cc1d99629b8f50f7ca99575a9f2d8ed368b6889f6d6263158a03318df0d86e3 (by decide +kernel)) (group 6 6 9 0x1dac759a37de60b9b7126d4f52c00f63c768082ed42cf525b6098cd3aecc6afc654d2681ec934817ecce997cec583b1b2b1e9936ea50dc1f2e77cf3167a3 (by decide +kernel))))))) (splitAt 127 (splitAt 148 (group 6 9 17 0x16df659f89576b93805503d9be172a95e54cb2ef2b6ce55eac6b97563d257b532cb9fcd41856cc8b7fb5e8ab837eadd2f3492e5e1695a2875129badb279c7d9e76f3177bdcee589b6d22ddaedcf50a4e173896f9c286ef70dd3861874f70e56ee9c377bea6438483032120c0c28de0fe5654ab946c0680d0ddc225f06146e106420c28dcad53caddd3952ae036c980d01a1bb6a72b54cd38451bc1df53654cf1d16b8ea9ca946cd385d4e10600d6a70830a363b469970baa783bc7dc96c3a1aaedf272dae78d7b9dcf169580d01c164924966c280a0a59b0e22977ea0a60307c833f2fc1c4af4bacbe78f566aba7f632dda61c8c03e4b6a0c6baca671aad1f5759b5f801bda959a282e59d3c2feb3c90acad6c76aacbab1e4b84efb3a2debe8665f55ab4af1d26491cc28c398f6e934913896ea9d94a13e96ca2789aa5dce6351c20501cbe1254977cca689e8896ea96949ae731d2bd38005258aed58deaf434dabb4c7d5a8f862b77275b4d6cd8ca9b786f4c9c785eaf4ddae15cfb454c19d64ab977c447f0449bcda4da0893e936f8634eb926ec641b34927ef25dca9833d566fe386c1635d2ef6344a9ed7d5a0c8b (by decide +kernel)) (splitAt 136 (group 6 9 13 0x46e80f4c89d46435ce6344a1d12a315faf2b91a47a9fe887f9658ae20926371c247be7eb527635cf7522e09f3f590d96891962be6d1190d31b8c57ef73e56ea47c17d10ca3694ed3a745b60bd59562f8fb84e56dcf018edbcd272201f5ca91f69a13ac002dccfa25ebbf731b8de3d468902febba7d9bfc47da6449d7aae780d1691fd5cb37b01eafebc1df0d962b98d02062811c255e2975aa6e9418e173c2e785cfadba9db65cf061835e3b851e3ec5457283b6a75aef8ee14774cf2e783386f1eef319af1c55c6a3cada9315fbd522765b95babd5373d86817c5aa4b327ae216a321d0d96fdf23483ff7cd30da002f060b3483a1b29b34feb626695582fa019d64349bfb92e64353990de1c2b5716af8dc6458ed12fab7cda27e3cb9a56227fa409cc4845d13f1f9b448a371d0c4b6c977e00857043923f123cc72a97da4c88b7a60a8e56d3e47816e39595f26a79af972ff951ce63d5ae766ec364f79bc3f56f3fc79571916058adcda008b848924e010b51d0e4b (by decide +kernel)) (splitAt 166 (group 6 7 12 0xd514f128d8bcc6643c967c4bd0f4b3eeaa40738950b223ba31f932c89109470ac7e12aa16e582d1ef17c0c0788e6d2f4d45a4eba8e5b16f364f2da5b6470a0341e169590d7023f2db6382b1a7dc7983d78d7c4ec46bf793fc1e38d6cc61b436a2400b91d0dcb4da2bb4d46817273e19305dbd172f131a3a7c9c0b6af339991aa5eb1ac8b (by decide +kernel)) (group 6 9 17 0x5674f3ef696ab5ccb5769dd66359163913cb6b3732ed525ca96d66e64ef3a5b599b9779d93b57434ac8680556a689005b64e97912a80ed77d590d008900895501daefab8660b5f95a247295a27552bc4d98d5a44b8f0996d4455c62bd4e1c8c1221e777b8556e0722852bb5d98d93d5e74cb15cc026dd2592eee0a36798a180ddf57990391255aed1295d4cb6bcd91b4d821e0ab9e4645bb48ab57d5bcd03916295daed12394afa9b13c1dd0d140e0f5ed445bcd6a4ae4b0a669c8ffa669b17553ac0ef37d2d5a56aad4344596536a73151262ae37593a5e01140f394ac8b76bb2c89d3b8a89344b8f136894afc82e3fcb82ae2db15739660639beaff3eae3938ab9ccb24e8f322dbaa9d120cd140f0a5645bb5dced2e15744a53533c982aeb37e68e6c8358fabfcb8939e4c19649d8a1e645bc4d9e4f26344f1e4e64a31ee91fa40cf1f6a4d12952b2a95916e57552b44eaa57d4f136f9c2871895e3ec86a9d649c8f65b234869f2ea9d6ee583334bad54eb372f236a99a603864e2aa5ce95259f52919532db27b1d260bd5b8444434af2b743448e614c7e5d440cce670b72c0694d14564ed7d712b6dad796df4e65c723326aa359162b501a5470007259d3 (by decide +kernel))))) (group 6 6 10 0x60d3e428576bc07f344b957ebcf2470acd4b3fe0b6bd6ab70b9965cc0f43e5c25559b471ada80705bcd1ca578a1cab301f6428d28aa3f2f06394af4b (by decide +kernel)))))))) (splitAt 84 (splitAt 91 (splitAt 92 (group 6 7 11 0xa6c51e041481f00d3254ee438b81069c914f17b043fe614c144b8d7023a99fb690c7b67912e79e4dd742c87fcc39f24549b946c142894d86a92e4d8439273b48e25c69e5789c4a9789c6e6a6afccbf29311b3dc46f8e9234c666cc59e0dc6e8b478d2cbca683 (by decide +kernel)) (splitAt 117 (group 6 8 12 0x2b25de7203b4e0cf3c5eafba1160a079ed23a17fce33198ce26e376dd2690eacf9b291765e56c9322e54f2085ae6e7b07ae789d17790a64b0b6cf3e634c0bf2d942be254b8ad0a5d699d025d66cf4da94f9363e4e8d4be4d3088d4cf9f26b37ff804b0434d4b258212fb2046a603354af834180d93d9207d1fd5f289e04c142b829dee582817439cad7a6f45d9599b52667344d9599b5756a35d6d53e51cd81305d620d214ce8634d2b (by decide +kernel)) (group 6 9 15 0x8be3cf4db4dc8f05a1a5739a20a5e7cf43fb361b9033e64c39a342ad5e512ba260780d8cd959349b95d4865b72e6d1f736a9078d3a02b5916763bfe78b9d36dce33c53e32a789f3b9316413bcc1f9494191a79605ba95733dd1aa97c4e562cd29c66e8aa879add3c1f278be650b72eb287c05526715a29ab9644cd7922cf0fc5e64b3f9519b3f89ea4bbd9f19e2f05d1359a2dca91982d0634d4b64e2d5e265f246867906e76837bac4966ed439e26e906ecc76f11578f2667b4c8099168a440dc06dd23354d00138c80d21947566dc6d57ab2a70434ceb15ba95b0056f160dc874312c062a599ce8393010f758ed49a83f593c5690c19e64380352b01a07025041dd6d4fd4a86ccafea547386dca29a959b331926f342ce0c4aeeba267906e072cf872b204bbecfc40c4af929dd06259563b52f949b71241ae7cfc48f2e20f89a24c40ebeb6b530a7393ca9146c46a0eac0e34f565251fb62b3553daacb6603d5c4c39f6a25604f1297d77c4f95245ba0c06c962325d9873267a3 (by decide +kernel)))) (splitAt 85 (group 6 9 15 0x3f234cda2781a64b885c0ba7056a37126a3d4e9cd42ff249b95b8d17cfa2ebb4d9070ad4663252a09fc91a6f9c199fab3c83be7bbf10a98342d769ad7e6a3051a40447ba7751d0c942f36fcb42ff242e26b8d26e9b30ad4663ae7a906f4362a8fd1a6d2a7c9d38ad14e8dc7a92ae0ce130dd99e35315c1663f5f5a2fd469be52806957204581329af922d92a37126eb71fada95996ff3d788dbaed4e89933b66635abb289c1854df26344643a1ba52866b160c9442309982d125275d946773054a70cf13444da60a90cd9980de2e16a7720bb42fca71c5684e184e06c9bf09312bcb35b4b58b5a604d36f97f5a2cc28f53ae4781655d8cc9966ffe6b4cb065307426b4d1594e9a842e558af57868a86a3405645f77c42695828a509aed2628c16c5e4dc157691ef9fe68684cab467cb476e660b061534619e6b72681e89c4d47e5a4dbef620f35b45fcfa4f1049a8cd6ef0269134a4ee2339b134ce84dc7958d7490609fd6abfaf56a37cf901b982ae158f850a68c8d130f9f2e15c19a215d469582c73b20ce16a8cc1f3cca9e14ae0cc066ba9466f973a8f57549b6dc11e0c09a2f9739672b3663b5cef911897097398df2678f1464ced305a963e96f9e15a8c144634dab (by decide +kernel)) (splitAt 112 (splitAt 76 (group 6 8 14 0x42e173cb9732a6e0344fb31daadf4bd32f3b85c7bd374afd859560d37af328ad59d29b66cb922df498f32268f1f63d5398924699f6e6354e6499f6784dd6bde1cd18cb44e9dd144e430a6c913a8b3a2e7a8e2f922c0670a75d5bc66998d34aeb9c4d13c66d7f6bb4eeb04dde40b37abb95a3cda6f79b2ee44123d61cc57b6bde45c4795fe6d4bb88c0690d19c3ab61a67bcb1eaf168345b9d7f66647bdd77ac19a5635e648ff93a4ce5f4cfd9d9f58fa6ee956614c556f11992188dbcfae48e59b4a644cc9c64cfb2e8a77f6dedbbcc73649c2e25bdc5b936fa68d7fb3c5a2b8d5accb65cc93c5e42b71af8132a6881762e3b6c8274e68ba76b25e89c926381e27fbd9752ca6b5d8c4bab91adfcddc936c458c83b4c13f16495da059244e4bd7e68c81acd560d332d90e2b (by decide +kernel)) (splitAt 126 (group 6 8 13 0x1bbc97ab7a978c92f56b31873460ab1741a072cad6a4df373f7cb9373d06a8cb2292ccecc89f275d970cfcb85a5dc1bdde59aae592ac477dc55c0904e5b6169bbb701a7580c5987341a07e24ac768f731b75a3315bc5e113df32c89ec6621abe1bc2871412d5f0ce399670996769d97e5896d9524ade3e1864557cd952b41a67f972b4cf6da55aedb19ed5db6fbb2d19da89364c63b569e98a7f2758d3c576ef9d4fb1016ade8c1ed9d7030e64375ebc4e4afdeaf02838f3cb9493fe56c30d9ed10d1478f5a21828829be788478f5a218d6ed36ca2076d9eb4430589aa58b3fe6d923f13be7291251e7ca7aa33fcc4773515a27ddcd5bf6b21d8f52a7b6479fe526ed7562cea7b071a10d49a668b96dd3d178ac018f2b (by decide +kernel)) (group 6 9 14 0x4c908cff7b3e564a45c06a51903e26498391e32a705ca40f2be4926ce47167f3ba12cebd4dd09e8be792926a768cc860a048cf5f734abea44332de56ecd16988a030a67986e59f3d499e4b3e58edfa0edba63b411a754f13022b3af9259f3c76a5735c9360991a9a6609fa6a37d699c89a754f1255df385c09a38add98964bc7f66e93deabb2d8ac6992606437c9b75195df319a2e59e2d2b11f909e7b45f59f190e013354439c570c44d44f83450f81f1643b1d735db6595d4a12a4c13a75389f2b0ca8d86f47886eeb90dbe25232a988d8ac76830322370635bbaeb9eef094a70dea9c272a2b5278ab963e00ce9e6b95aca643619d8c8664c12492713727abc09a650f1610c9506a8c922cf8992aed5be3374c39f97ed03c66a87be8d4d958c098964b1902f67d8f2b72e7217f242ba510c66817cacc992b10e973a77661dfc972497ef0cb3c92b5d8c8631d1cff551745b3ec79592f56f5cb821c16249353b24d4fc8992699e8f89c5663 (by decide +kernel)))) (splitAt 115 (group 6 7 10 0x1ea14044f027c93efd975b4580f89ba7d6122403bafd6329df8f1fef974ee0cc0623a1c3e7ae4c62bc911a2600743a4d906d3513e0ec70a35c0f4321d7365138af132ca771398a1ce4cfb201b8a25ce40b1190dabe5cbfd61439eade3ceb765160e50d3b5038d72db45f13b5fca1ce983d376bd1695d0c6b (by decide +kernel)) (splitAt 118 (group 6 9 15 0x1198aa2e67f507060929f3c0e5c520df3271e3568932719b3d731599e1413ac8a171712f5e75a648bc1da272b783de1b6cc120f8a9d783feac94cfb7a5755f2c568385a2a2c918f1ab12d1265c11efeba3e516ea5be5cf53f29966cb82d1efb588d06596ae499292a578072031a65b55b9f7a4a5f03d469ea42f3ef8096eb92f44b1a25763ae6ab4dbadff4250a17a5721a34c49cbec9b729ba7b2cfbe08acc6f973ca956c1fd58bcc851286773cdf2ab56b8564c4a228673b71999384cad11c2406a3328df2f1e0c01b6cf94069f3ba6f9b2f234fb8735ca3219946e170e01d6cfc417f2a333e63fb4a7099276963c6982f93af0dc3965be6cb870462971896d590c5209eafae5342bab35cb1e27c0e3d15126de07d96adeb4ec6159f384dc7f541bfd32c91764b933ca577c871cf219f356603ecab7ecc8fb2adce6c8e699cd2bf73ece12ff853a665b69bb2d01b9e881dcf51f17134b2f36a760ac5ab70a7d990030665b58f1a695c3aa23b38a90066d78a95fb962cc9da6151a26558258b55a45c06e591743 (by decide +kernel)) (group 6 8 16 0x1239b7d58194d51f6db0336d669b17656664dbde69932f1941f29976a4025b8532e4db5662a1bfedb609f6d932dc60bf7893156bff2d7f53c1acb5c75332d9a6124dbdeeace2c143e8ed355c7247366396c8d76cf32c438ac768ded44dbde7cb675bc7243b56be46a0c7363926dab3e55bc54376b923997c56c64fb6c996e37cae7cf21f589328da5329a99aa62729a4ff5154f2ee6ead28d90c97b75fa9d6d534ac1497efbafd5a66a9f6dd1c4dc7a921a4312724f1e21da2730e58ab10834d7b9a536c9c4db193676715a67886b45322cdab12d17bdaf25326394aed3a728efd624c69a6713675bd2bc51af8f713936c4943 (by decide +kernel))))))) (splitAt 92 (splitAt 91 (splitAt 86 (group 6 8 13 0x5c88e03f94098eb928f81fa37e66afdd9487f4a07bf38a789aa5c993a5b3f8e85a96c5ee76bc332fc4e33c4bac375a669de0bfd3865f65abe1dabc6fb921fa962539e2719e566cd326b8cd868d7cad498b365ba745bc7618d056a2d9315b14e8788b3126cf19b4d5ae935d3b59d78565e5305ab902eb3291aeb9abe8beacb9e240e44a781344edeec59bb40922766fcf73408b3b013d5e0d1ce0fec78352f868acc0259b63698933db55cb4cbea4dbc49ebf05364e7354ac6d7e51b316623 (by decide +kernel)) (splitAt 79 (group 6 8 12 0x940f36efde52c5dcd36fc96a21fed6834db81e8903d1303e3bf3766536aba0d3660d5f03edbb5f1d4b11e254b94d21f81e24da65624e75b6723434f199b35daa9c183b7e10d352c59c649fe6ca2f8953e8b8c6f0f41aa7f246b8b7b9a35cd9e332ad8ff513c3600f1c69a2409ed63fd3ee6ded24fbc4913c49b7c6624c87135bba2582a6e9a50680582bf732693506bf33268e5a4a6cdc7e361a0e3704b0c9b72a03afd19a71bb739481db85346bd17c664316663 (by decide +kernel)) (splitAt 114 (group 6 8 12 0x9959a2314947f94b9a26ded9893dcf1d9be2a9aae0eecd1e3b378ca26df86eccc7d5a304198389d147fe95c168b31f57b9c3e387eacf367c3c16bb47b6d51f436e3b6343f064463e185359a75d46d174360f34c1f44e76c2d28d89301acdebcd6ce278da75edb893c6496782f87831a6192399e8ba262c6992ef05d260fe56a60a75c5305946c499338ca9f74b355bacd3a6a922c867959b55c86e7a263989699948f632d608713516db312609170cc61b436d15b3828575a472eee5d1ec9e38900674c698a71c5abecb88c12e4e8b65a47ec9d7bbcb99f30da6422e0743 (by decide +kernel)) (group 6 9 15 0x356a9067afb3ccdb1c4e0b45b3d1e3780a1dab01bf022de2f4b43c0da6df6f8ce36c136a1263916e9921f1713984cf1782cb6917b3a291743c516684cf5e6331a458b96782d13432cd853ac8abb7a397009ca78bd10b8893ab9b83dacf222c643c723e47f04bdf031275982026267c412edecb11b8cf26b87a275b51343b190c163e01263dbac81096c896eb94953219e4a80a8b6eb727a049966c39a25329982c1126891703a2f2d31917433a68a072202609ebce80e093bf0634c94548f42d9275b8d12e211ba7b7a244b3531ed399b60dbd041a6dfc18dc7ca45ecd8689b8fdad5f3ca542ceb353bc8b06273da55f94ab140623c2db2706974503c5634b9dd2e8c39a6d4c9de27dd642d60e45d16a2bb301d0c143f1c9fe1ec60a93572b5fbc574552c8988c13880c13b4f948bc0c138e0fd9893726891a02450344c1ddba254f83d8f138722dac46b37576b1489e0eeccf3591ef88ec705865db917dce26e30f7eb758f074b408031c9b7b8fd9e66a1feca1916630a7c3 (by decide +kernel))))) (splitAt 112 (splitAt 76 (group 6 8 14 0x1168ad83a8e3c878a37ca48bb9775d2bb722f6983f166ac5f0845da60fc7de76ce45966c29acd1242850d31571b7669959bdb487c5f57f945e2ef3b14359d7f90dae5c2f78d64cff2ea29b5a6771b7660918fe07ed30ed7bcb9f561b499a25df8f751aceb1ed8ed23957c491dc9e28dfc791d462956e3791059966c39f2d5399e18a4011d9e4e29b4c1c29ab714b091f16b36f6e17ccc5f276199b767334530756f632e7577b70bfb32262b2763a6d72c8be1eaf269303bbf8b6cdab0d91c5352657c4897bad32431ad19a385cafc9b85fccd0394d1116996d96c5eecc6b9ce67c4beedc8bd2f0c8b99a9de1e189c59c5c64ce24f2b (by decide +kernel)) (group 6 9 14 0x1192e37ea62bea61be375db14c4988e5abd26b97a9abd26b96359918bea619ad76394f9ed9dbeeb86f65d281712e89d5b8363c64388c2cf9635ad6a4d1475204c49ea44fc7fe4b22c8c873f211d73b194df3c4fa912e22c68c57f946e8893cbe2c6b05a3dfcf12e9921ebb32c90fc39f1cb3e588ecbd516f0ddcf04813c522f1582d44d38132758b38ac398a4e907b3eaf02f2cc625be672f912714358ed0ae8c8da3b546d9e2c1b0df3b95be2b24f971635a9386bb877f2b4b37b4c9312649aee64d9a1de2bd4f02e7b927da918df1623b5a87e17c399315438df9afcc39c29de8cc6b5aec6990ae3b7cb59bc5c3dcf0e3e0b448d0d3035af535dc6a0e343bc49d96096ca1f6943d26a8cb37636cd9f962fa26298cd8cb375bdc9b63f167fcc398a68bc1d4e85e5a6715fbb3302577a481761c3b582b7a5c22715f0cc6438cde662e45cb24c76ca60fb4c4dd5d9c57089ff3b4433260926fa276b87976be3e938049b0f736bffc9119292a36ad77cbb579be2e26b88ac6b5273362ff3e66bf713f90174a3cd1f252ed225e5265f6b21d9609a58aeb99381371bb7b4817126091a8a23b728998f2b (by decide +kernel))) (splitAt 115 (group 6 9 13 0x47b82271ee5954a9627b2f93c7b8f8215d298d0c71583c7f3857023576b79f121de35c6b1512e2a17b8d1bff16d7236501e38391b35dd96dcb6ede43d76623d591a2ba6982758e78a4e01d9dc6c4b6194d078677b28d76672a0029f678f71f29b8780e3d165b40e34cc6db6768951464486998fb347c2e1c69d8eb9924ea8f29a7781c698d7cbc78a80f93c5c9e2b8d896b966fc7d16c321a2d7b1c727dc2fa6688f76bf065b46b8522f6167a308f7f2d06cbd9c1b5603e520df93ac6b8e5873b44bf9e8313ae76f9e792cdbb3a2c6be2789e4c8f93c58d228929bc8451a6167cde6aa4ced5cacd784a8e00531c813851ab53be2b1a60315b8fc642b9a5c9966ca69505703f0c7697713a0f140f80c3505b356e8a8a55903a6692ae47c491fc462b619c731f5785d17f98e0205aa7888e99548562351e2cd07b81f8f09e127b198d8743 (by decide +kernel)) (splitAt 118 (group 6 9 15 0x2a5af54d1723e3227b56d4e3260cb552600d1e2632f7c5667b52273eb6d5683a489dc96a2cdab1e76963e32a3eda6384c0adc6f864a896a68a971da834efc38490fc48cb4e80639b048ae9ea9176d5380ee3625b0c12179165e73449bcd22132122e86e57639b7b9e94d86a4c76877a5e3f89e5a276f5ae976fcaed62f2ef6b5c66e64b670f9ec312765d2406dfd7ead14947c999252b91ffab0ac92e781c8b14a3e55f14997c5251f2ada53046985744d66a4d0bcd7cb28d89311a25c2adb82492032adf0cc643b526e2b49b04d21a2937e1c8e76c260821ad7f17996e9787897be99d2d2d2e06d6865bb5b6e67e1ab3126cb566c88da1790e3685ecb638259d989079bd7f945cbb6c73d527fd4e26f98dd9b0c89a2dd325cbbd5aed868ab56b4f814d648f760ecc8996d7bdcf1a603a576e25f99b336d499d3311a2a15f5332dccd99a43ba58a6a799bec2268b4cfd4f864586d004489093b0c14496b5dd845399bec63c732c9006eb72c4b85af347989eeb336b5cd1264c8703a58ae8b58f4a3cc474a4351f1743 (by decide +kernel)) (group 6 8 14 0x44d6c8edf2fab448a42b9529bc5eada205774ca3719f212cb2b78e4789cc4f69a4b57e5e248669042bb4d174185c261374ca3fa912d944e2ca1f17bcc9b773613c428d894ada194db2fa955d38c6ee6d9384f110ee6d9789a55fe20a21dd328d8edb209639b2c8b266850e4caab85f74ca372a076ae212c76d0c9b6ace1333428cb68b612890aba651b9dbd7d5084932add0d05c3d53c1a2b64c4b051c9832d8aa0ca362b276a50f0b7182c971a5b7a58cc9014cb8d3b66d4dc6db7b2e67a1d25fb8b22bc4d2cd9331ced27c69a2e3cc86bb5480db3f2ca3624c723de128b78be501b0c72276563cf72fcea6cd12a331d93557a61c7e1127ed225edbe0ed64ed7bab0c8b6a6cb55dfbd9fe7ca6cfa1496ac4705a25fbf2fe586a4c76ced12765fe42a56db39505cffcc5769b2ad98c87c3 (by decide +kernel)))))) (splitAt 80 (splitAt 91 (splitAt 124 (group 6 8 13 0x46d9e9b8d2e68d156871639adb7f91da47ccdff32876a1e2be3f2c9f669f3cbb9d33ca1c26dcf606234db97d1302e3377a3304f0f8ce1e5df1287a2c76b8d4bfcb83da2df0b1db19ee674418965b469a9e2f0b13e7e37cd7499edc2cb68d38b0adb6c9f3f0b0764fbfc8d7d4f178474c4603f5050f15eabdf59dbe4f44f552fa676315a4711a8047c5de715532c4bc2cab7564c962e6272a64c3234767a3 (by decide +kernel)) (splitAt 136 (group 6 9 15 0x2ad6a05e2ef2fcc94bf6996bdd26df8b52d26b37b179766d78a68f12efcc464a876ae21da870191e035fbba78b3ac4b69b145ddd255f8eed5d1fd922fa1c6ca199211b2454b9a972a742580f89ba4bbe2d4891203c76a53171ddeb40e6e8b648ed6a62cb6897d92abdbc7e2bf3f6788571eddab5feddcb11ed7b97ee15d13a3f3ba63bb56e94429f16e3b5a75c0f35ccbb7a2f3383b73c466b871cccda2cf223076e5a96097ee55fe22e58dc3b90f6e08ca2c82f2a3db22c4b01f0cf25340fc773e96f1d520331a96cb9b47bfece3b97b794de38577e66de3b966311cacaf10b7e39c653bbd7b94382f160c018974306545be3b78694c76f1e8b35e3c0e2759bc762c7681c4f2ac59b3c182c79b0120de93c695723b1e192aee047c5aa6e9adc0fa302c7201d2f4eb3edc0bdef4370e07e3aa687858e7db91f8bdad963bb5fe25407c723c66f1dfbf874f16758eda1896890047b48b18b11a07e2d1c6d35c3f8b12c19b53 (by decide +kernel)) (splitAt 132 (splitAt 130 (group 6 8 12 0x64fd72afa3b22cc9fe441ca2e513ec467b68fd4b9375b479a44993eeb244e32678cd8ef4691129816a4465b5cf43e565789cf352f1f623bcca9e0911a4debe8b88dd6e4ff2208ed5568b73e294b76619dbe52474e3b325ebb753e54465ce876ccf2a4ddf3345fc704c73ab453647f2d4c3705f3ca99a483e9ce89892a7c8bbbb1172af988e143285dcfc8e6be0c609b56afe6977a6e7b539a962cec99aea40b724a679e1eff249daa66973d4f94966f86a9a2f9954977166a5d0f199d3 (by decide +kernel)) (group 6 8 13 0x516037951da2583239ca4cb2bd9e0a85ee78f75aa446e5c4dd64641981603709000d4ee078d6034d251b4aecb25aa5cf02c5db1395fae8006e15d36676b7f269c3973c2c8875caf0fae2370995cbef7d270c6b76609e3830bbaa9174553d9355cc08f86ecd152e2e920dc16c73cc91dcbc2e8674e26f9e0dc521ddd9e380180348b14a269c0c8fd31ed9a4e9b93948841bb3e1fa872a7eab69955dc9d0d28d9e601853e52230dd80d54d171024c52e7a2f437b8dc7e655b55e2d9980db5a97d53c4fcede3dd3dcf109e8322e26d2d52e1b2439aa44e83767d5aa70b167d122f0772e8bac0e6ece53c7ee44e29839852f87d5a6dd65cfc5897b9019d0e8ba1bd7e2d0c669d716f75c199aa9e2066b10338e65b606eb4d7e98ed41d5f8dd3c1853 (by decide +kernel))) (group 6 8 15 0x4b0473c6f24f8ed1cf8ed24dda6d33c5b5ba7063b476b3364e063cebe1a670fc414dd375dd275edee9c3d1634d103d8fb3b2d9d36dd763c198d6ca27e2d4695f8962f0ba1cae0d91aa789ebc57af8a2702f9685e6eb31cd96e3a07de6f9685a6c9639dd30a78dd1d24a69066fce4baad5f74d63f7ec917d029bf1a65abd4b57128ca97c5f564a8dbfd56ab25ba493556665cd56c111abe2609139778cd0d7e7d9d05ce499a48b89f478f06e915489b56cac78e7447c5f0d5510662bdfc316db53178fd789eaf0a743a2c8b (by decide +kernel))))) (splitAt 85 (group 6 9 15 0x12ad44b478d6398ef2b441421ca666d16aa14fab019292f931cc7306e6a0753c48c6e9958a01e0f9726eb701816c3b499f5709e981567ab852d2d5459178d1e8953c8f43c4bfe3936663b4d1e881bda4c6f4e546b33e08b02d862901957cac7d670b32ee9ae65353bf7715afceeea78876f433da8798e16b994d3bd525cd1a614b7cc1376729852e7431af129b40d518ecd0729ebdef11b56031a689a3d17d5db80d46e660f45b28d0077cc6b6ca2a5791266c966e8bb49a4abc0dc763750bd76f968798d12034882346ba7370ecf3689f13014f5afb30771d8e8684cd24316bbb0b3a03acd5af22d16a2506891ed5c7309a27556600c72f9b193ed1225e0eb282a7ab4638cd5a0d6692bfb9bf306862b4d5a5fef17b9b0c2684d2a20ee635df3e5b3b1c6976a244b15fa24af7e683aaeb3cba5e562bb1a04da6ccc9816f91beb869c064df287958ee8c3260f5e4046d58d3958480eee83c5b3d02aef941b295f8b7fb7e6f99e0a40b09b7fbbe635d70d62f03d1864e063915a5f926f93f089bee05956ca17d8f4bf1504b050e55997492afcb449f043f2dbbfb2c33f2d0b31933 (by decide +kernel)) (group 6 9 13 0x5653b9013d649fe2728e890e6f79d2682578a1bfacb531cdb6c4fc394ba8b229a249b72e11b74ad13292af9711e3500ce9f0c46834c9902f65d18e408c9691aea78178c47e5ca89e8f59e3d035619a0359a68f88ded5e5e289e8e49a3c9234c6bbac72271af7b7a86bd1713a5a9de2ba2acdaae34c47434180d73edf2ad3ae31daf5ceb04f2c4f077cbe7ae78fe5f2c87458ed8eec4048f67f1e80eb12d944eca3ff074bb13e3a22443baf3255c8e0dd4fc50211b2917c4ee1d31dcaafbe110c4be2e86c36e68b6730c5d14086f310cd949fe37e56bb6fb8a596b9150cecb353190d12091dd9aa614877cfb22dc111c24efe389663f506e694647c3dbc069108f8994c5607e9ae5c6bcc913e1bb3a1dd6cb95bfb826d365b5871903992d9a2c7326df6349a4ded3b5d97b9dc8d7ed3654839cd02f52c5a93ae05d9f41bda40bfe74a0dd4b99bb788ecb2196d13b0051077d968e87d8b91664eb1ac4b64b174db14c1bb445fdcbb311a7365e9a44be76906e45c29b6d46061ce93b49590cf220f2236b73cd7fb91ce688c0b0513f0d1395381f0e87c5a13 (by decide +kernel)))) (splitAt 86 (splitAt 76 (group 6 9 16 0x4490695cdbe4d4f99b1405a5ff4497ffb23ff6a173f26a5b8c176ed5f860ce01e58f2ffb51b215a8edfa5dd286a658f00e34e533decfba63fb28eded4e46640344e034a985793991172913c654f32e522454cd78f1200d2e675c0680db5a94e8bba3d60352b6a6031daa953c46d643ddae5df8e27067f97025b0d79dad269999e3ce3fb26780d0a0f322d66ddee7a6d86ebb1af7b534a7d9b8ed33c4d8d72deb32f12f7d7116ab65b4dc06ed5d7d63d6e58f30196dca1da09dea9e2eadcbdae1245cb3e3b4f2c7bd3eac4b1da0904f1096d462ec6f1e8cd46b348acfa07226e98eef4f956e14cb375cb3e5f4980f8b066c30272a271295066048b56348b5964be4ef7aa5d60364f86192c76dd6c5b5345a043b4c6913518572a5dfb2097bde99770660423b58ae21592bb5ded22f15c2b12d870a97ba63d722b4b2a4eeb854ba724bc4fe54e2bb9db3b539c22bb2274a5cdaa298565985a2ced633e38a77425d28a53b8f6da806bb7dae39ed1ae9cc7998ddaf0b40b1a0662faa819731180db9820a2bde23e2f72a7b57a498d5ae1b5bdf6fd9ee031e627caff377885e72ac781b2a41b1a62b4790331a4df0bd4725933 (by decide +kernel)) (splitAt 72 (group 6 8 14 0x1fe81248250b5de286984d6e0d0efe502ee31cb77ebe14698e55be00267cdd4f94356bd9cfb81322f56f90f718fe27cb400dc005d863fb71a0def69a813a5ae78eec3aa7ab60167e948b810637c4d2689228e7cdbdf3847b81273eadb9e27135de946777db856a1ae94da980f93e7816a7174994744343e58168c63655dc3e171715ef90e7c4f52ea52936651bd9a33f36f2a6dc736634db966fab26de2c1cc09147f93c4ca3a49853870279b696d2d02cd98e6e52634d9936fabb1e25953bb11956bc332a367db4698700a329ac40788ebe5aecc4b6a64ce4b (by decide +kernel)) (splitAt 68 (group 6 8 13 0x5245689e0b74fc388a5d1f29abc299297fc7fbd7f0f2e614b044b61da6132d8f044b02725f64089378ec3a5d05fb45b3d4b8553d868b3049b30d03b1f47292a783ba5a4dae6e8d39896bce949588aba6712c09d289f0ba752068febd80960b532ae156ba9ff912c09c960340680d23f47d5ca78e996a614cd3c4c3850383785c18135e695928b725f2c94dbc50c65789a99e0429b7956a788ed32ca9896034515a25ea907f03e01a99578a5f8cecb4d40625e8d334aade16380e570783b455031bfcb0d2ac2db235f5346725933 (by decide +kernel)) (group 6 9 15 0x99e3aa47fec70580f354d8c09c66ce05d9265c0bb0d8f3cb026fd8b9a51b832f9765897c92ae3fd36e192e7c5f858e578bf06188d79dab1f6bb59f294061b69407335b2d9f2662029624cb004745dab1e7c450181392c36a2ddf25f46a4993ca73a3c1d4d1765896393efaa030af8edea901b0e5249fe38b2fff2b7cb5ce9c598ba5c9493e39ac776b40fb37c127f477fbe1e255fcbc1ddd766cfa12ba2c46bcf5227ea44f1260c9f53b5c4f61e811ca6549bea781cb3a31672b4dbae44b3196493e59227660a9f75d1e7b5f2d5bf870d0cfbdfa04bd57bc8376311e56ca25d26f1256124fcd312655b5711a0752e526df2f4cf132549aa1a989346733473f65ec71c729cf2f15a67be4ebe07c93eac0075c2d2ffbb3126258e54f31b0394adeca9cc8372b53b8904b1c927c124fa9624251e3b3a5baaf7906caf6ab19b311c964cfab (by decide +kernel))))) (splitAt 112 (splitAt 76 (group 6 9 13 0xda25993e017992bd0a074971a57e649f6f92ca563fb29b6de921db86654dcb458aea43c9e483d3dbf2691c0b3c86dc2e4381ff352fc907cdcfca9925cf02e9b449903e625d96594ef33486498a76e4731a41e98966358b98dcbce6a93dae66a704b72c1385e95ebc9b85bf5defc0d245bd664c02f553b902c817200a35bb4d964b2e7eb30dae7c9c9243cad965721c21dfeff99248e4df648132cf0ca9a8d0a028de77c56b9dee471e1d1f35495e04ec8d58d0ef5cc86f59738188e92a97ef49ca6535a9fc166a4d06a71f317b0cafc38a7ab7af8a1aae3cd23fff77bc568afc2f32d06d771a2cd996c5393607fdecb218245681189b8d0be00258e04cb9b8d0bcd2c3f9d2b53e1f24cbfd7c262b1a55b5cc8775a6506d28132e6b921fd2d5e9946764fcd16b1c88e35bb973baf874badf6b812734c8c7c525dc99aa4c849ae6ecc862351a3eb75e0d05cc7a5b0c952d69ed013bcd70927ddcb4649868a570e40d11665cd116f4b14d398242bfab6d0a75cd66bdf75c6b59a943df09a6b84c2b873f99aa51a853b3eb93be6c321833 (by decide +kernel)) (group 6 9 15 0x266ee486092dbfcd36c13dce9ea7795ee44e416682d7e6d3c53a11c3cc4f8ba9a2f8aa2ab7a6af0e2fd9814dac46430c8373511c9763ae68db724c5340680d13ed980deac7367ced6d93356a76f5ea30c8333e7db7b6ad7ca23e48333ada9f29a9b77a9a62723b64164ef99a76a7c0a79b59988f2bdac0691c9375e19ebca6850e6ca6926cf9ba4ef8453f0ef7126a4099d7d59edc57276cc067b74be6406bb322a2db6ef701b74c06d5e1df599f3e529aa341b440cceb6a68833154647e505067aa3dc4eece527b4468bde6c51b33caf6b527b9840bf5e021ebc184a5911bb3daf2b84f51f729b336d980fc6db04fb589765b0d101bd7d9c5980d651cf9f72605e8ab7b53b1be5f345db392d14406446b53da0668c1e948f22156a394edf65ae7fbc30ad7021cf9f379a27266159a8e7e0e93447095192f4b3057ca066d4ce6ed7632199301a39f93c06e54d0073b44fd370bff7cbed8893242473ad49d13072fbe5d712e77a26fb8711945833b4d1f4b27ea4865df5345f03aec6d4ce6cd04e41b37dc8f19c5d6794df3cad8988d327b5fe57377fa92f63b837801cd6b218295e409523392c112f75c1bd29cd1adfcdb1ee549ad629da2600b2f2beac6b (by decide +kernel))) (splitAt 76 (group 6 9 15 0xf1ac7c3ef82780891e95f30ce528dca9b8c19f646a2a536a14a2118cd0389f6a27a2c6b4aed6e7e2745d5d2238e625da8d6139edb9f9577259f446433503a9e24e911b8c19ced0a5c8023dd096200b45ac42344b71bc7bbc8057094ee5b5ef2cb16d4e188d46c36e7291215a47a562d66957238960cfd48e27d973b48bdaef723ca82d06e14d299163906e2b41b80da2dcb8da05a563ddbe3276fe1cafb7722492639bd04becfb7cdaf583354df00b21b0c46bcd72594e10c6d837cc9d6f7b9e036af15b7dc1ba2a36ac369938491ed688dcb22c72eb5e8abd7745af8e62596d32eadc2bf92d4abc11af8e60cfb335c4e64518adb3c58a47490cb25c2cdfee936dca9dd65901b95b01a5cd6689e0c81a436b2a62372d2b29a0e90eb849abde5976fec72c47b5a25b40f6343bee43e3d6e5ced76ee9827b38e6259e7cbe9713c46b176a0877fe66a15cd5c9ebbe794233cf97dcb2db66a7c734660cc93d781c4f29aa5f2b926eb466cb411e076cefcdaddc176b066cb7d988d46c3027089623dcea4ea050354616500c4bbcddf6415a25b6a574de95a9a2a80ad120305beef340bed6a9b9f96459edee59658350175188d0e40deb55a09130c0b11933 (by decide +kernel)) (group 6 8 14 0x64b8b78e4860de972f63cfb8002619d4c9f47b531206ebce92bc929495fa16f0512b2f2b267d7d2fa89ecf9b7b3c3262530c09ea65225c3d4b57a50afc311df76938cc958e278130536f49e5a9df874c776188f8695d269297f9633c52a5251f126a79623266bcd178f0be18fd5e7f6786bcfb3c70274901b0344beac72a78806f4a258134ae93494af154be164ce4b71bab1d163b57b356f5493711d8c0bd258e39548930c09b8d326e5ef13b574a33581de3dc636a925667f928ff02cede51fe0c33acc84dba4d8ecb26795a293744e6d03c99bae1dd4af066a4d868945b39333274a05cfb91131ab92c2b (by decide +kernel)))))))))))))))))))

private theorem endpoint_blocked_red (r : Fin 217 → Bool) (c : Nat → Bool)
    (agree : ∀ i : Fin 217, c i.val = r i) (endpoint : c 217 = true)
    (noRed : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (noBlue : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false)
    (forces : ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14)*d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a+t.val*d) = b) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  have color_at (p : Nat) (hp : p < 217) : c p = r (Fin.ofNat 217 p) := by
    have index : Fin.ofNat 217 p = ⟨p, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
    rw [index]
    exact agree ⟨p, hp⟩
  obtain ⟨b,a,d,positive,bounded,mono⟩ := forces
  cases b
  · simp only [Bool.false_eq_true, if_false] at bounded mono
    have inside : a+14*d < 217 := by
      by_contra! outside
      have last : a+14*d = 217 := by omega
      have endBlue := mono (14 : Fin 15) (by decide)
      change c (a+14*d) = false at endBlue
      rw [last, endpoint] at endBlue
      contradiction
    have ha : a < 217 := by omega
    have hd : d < 217 := by omega
    exfalso
    apply noBlue ⟨a,ha⟩ ⟨d,hd⟩ positive inside
    intro t
    have ht : t.val ≤ 14 := by omega
    have within : a+t.val*d < 217 :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right d ht) a).trans_lt inside
    rw [← color_at _ within]
    exact mono t ht
  · simp only [if_true] at bounded mono
    by_cases inside : a+2*d < 217
    · have ha : a < 217 := by omega
      have hd : d < 217 := by omega
      exfalso
      apply noRed ⟨a,ha⟩ ⟨d,hd⟩ positive inside
      intro t
      have ht : t.val ≤ 2 := by omega
      have within : a+t.val*d < 217 :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right d ht) a).trans_lt inside
      rw [← color_at _ within]
      exact mono ⟨t.val, by omega⟩ ht
    · have last : a+2*d = 217 := by omega
      refine ⟨⟨d, by omega⟩, positive, ?_⟩
      intro t
      have ht : t.val ≤ 1 := by omega
      have scaled := Nat.mul_le_mul_right d ht
      have within : a+t.val*d < 217 := by omega
      have same : 217 - (2-t.val)*d = a+t.val*d := by
        rw [Nat.sub_mul]
        omega
      rw [show 217-(2-t.val)*d = a+t.val*d from same, ← color_at _ within]
      exact mono ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem finish : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro r h108 h110 gap h99 h133 noRed noBlue
  let c (i : Nat) := if h : i < 217 then r ⟨i, h⟩ else true
  have agree (i : Fin 217) : c i.val = r i := by simp [c, i.isLt]
  have hEnd : c 217 = true := by simp [c]
  apply endpoint_blocked_red r c agree hEnd noRed noBlue
  change Goal 218 c
  by_contra hn
  apply checkedBranch c hn
  constructor
  · intro x hx hb
    have locations : ∀ j : Fin 218, (0x2000000000000000000002000004008000000000000000000000000 : Nat).testBit j.val = true → j.val = 99 ∨ j.val = 110 ∨ j.val = 133 ∨ j.val = 217 := by decide +kernel
    rcases locations ⟨x,hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl
    · exact (agree 99).trans h99
    · exact (agree 110).trans h110
    · exact (agree 133).trans h133
    · exact hEnd
  · intro x hx hb
    have locations : ∀ j : Fin 218, (0x3000000000000000000000000000 : Nat).testBit j.val = true → j.val = 108 ∨ j.val = 109 := by decide +kernel
    rcases locations ⟨x,hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl
    · exact (agree 108).trans h108
    · exact (agree 109).trans (gap 109 (by decide) (by decide))

end OMA.Green14Red133Endpoint

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 :=
  OMA.Green14Red133Endpoint.finish
