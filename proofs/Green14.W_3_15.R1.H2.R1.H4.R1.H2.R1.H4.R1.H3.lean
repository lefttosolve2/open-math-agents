import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib

/-!
# W(3,15), extending the case with red sites 107, 116 and blue sites 103, 105, 108, 109, 110, 111, 112, 113, 114, 115
We colour point 217 blue. A red triple cannot use it, so it suffices to rule out
a colouring of the extended interval having neither prohibited progression.
The masks below encode the fixed colours. Each split proves both colours of one
more point impossible. Within a block the same propagation runs on many partial
colourings in parallel. The certificate supplies only the splitting choices.
All terminal contradictions are recomputed in the kernel.

The numerical value is due to Michal Kouril, as tabulated by Ahmed, Kullmann
and Snevily. This case uses the bit-parallel checker and endpoint argument from
@elisemory's PR 226975, with new masks and a new search certificate.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/226975
namespace OMA.W315Endpoint116Case3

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
  let mu := firstPerLane g M (Nat.land u (tiles g 0x3fffffffffffffffffffffffffffff8000000000000000000000000))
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
  · exact hu_sub i (bit_and.mp (firstPerLane_sub (bit_and.mp hmu).1)).1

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
  let mu := firstPerLane g M (Nat.land u (tiles g 0x3fffffffffffffffffffffffffffff8000000000000000000000000))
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
    have hu_cut : (Nat.land u (tiles g 0x3fffffffffffffffffffffffffffff8000000000000000000000000)) < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hu_lt
    exact firstPerLane_uniq (by omega) hu_cut hj hy hz hmuy hmuz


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



def initR : Nat := 0x100800000000000000000000000000
def initB : Nat := 0x20000000000000000000000000ff280000000000000000000000000

def palCh0 : Nat := 0xaaaf2eadb4292aab28aeaca42b342f9ca6332d3532a7a9a8a5a3317630633a3c39a2793678a1373b609f433861a03e989e9d8e9b409597774142517b939a483f5d7c7e47827a89993d835c804a56944696904c457f5f44888b5e814f8f8492874958868c574b508a5a8d555b54854d599153524e
def palNc0 : Nat := 0xab292e65ad34af2b35642d339ca475a632a9a731a3a536a830399fa23e3a3b3ca1439d97603840379848958e9ea09b429347615c6378513d9a76413f4a9990564c8994837996455d4f4446888f92575f7e8b5e84495b7c4d8d8c4b58805054527a7b7787828a7f55865391594e5a8185

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 12 5 st = true) : Impossible st :=
  of_leaf0 h

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 12 5 height code st = true) : Impossible st :=
  of_check4 h

private lemma closed_to_case (hclosed : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro r h108 h116 hgap h105 h103 h107 noRed noBlue
  by_contra hnoTail
  let c : Nat → Bool := fun i => if h : i < 217 then r ⟨i, h⟩ else false
  have hc_lt : ∀ (i : Nat) (hi : i < 217), c i = r (Fin.ofNat 217 i) := by
    intro i hi
    simp only [c, dif_pos hi]
    congr 1
    ext
    exact (Nat.mod_eq_of_lt hi).symm
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hlt, hall⟩
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      have h217 : a + 2 * d < 217 := by
        by_contra hge
        have heq : a + 2 * d = 217 := by omega
        have hct : c 217 = true := by
          have := hall ⟨2, by omega⟩ (by dsimp; omega)
          simpa [heq] using this
        simp [c] at hct
      apply noRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd h217
      intro t
      have hi : a + t.val * d < 217 := by
        have := t.isLt
        nlinarith
      rw [← hc_lt _ hi]
      exact hall ⟨t.val, by omega⟩ (by dsimp; omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      by_cases h217 : a + 14 * d < 217
      · apply noBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd h217
        intro t
        have hi : a + t.val * d < 217 := by
          have := t.isLt
          nlinarith
        rw [← hc_lt _ hi]
        exact hall t (by omega)
      · have heq : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hnoTail
        refine ⟨⟨d, hd16⟩, hd, ?_⟩
        intro t
        have hpos : 0 < (14 - t.val) * d := Nat.mul_pos (by have := t.isLt; omega) hd
        have hi : 217 - (14 - t.val) * d < 217 := by omega
        have hidx : 217 - (14 - t.val) * d = a + t.val * d := by
          have := t.isLt
          have hmul : (14 - t.val) * d + t.val * d = 14 * d := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        rw [← hc_lt _ hi, hidx]
        exact hall ⟨t.val, by omega⟩ (by dsimp; omega)
  apply hclosed c hn
  constructor
  · intro x hx hrx
    have bits : ∀ i : Fin 218, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 116 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl
    · rw [hc_lt 107 (by decide)]; exact h107
    · rw [hc_lt 116 (by decide)]; exact h116
  · intro x hx hbx
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        i.val = 103 ∨ i.val = 105 ∨ i.val = 108 ∨ i.val = 109 ∨ i.val = 110 ∨ i.val = 111 ∨ i.val = 112 ∨ i.val = 113 ∨ i.val = 114 ∨ i.val = 115 ∨ i.val = 217 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hc_lt 103 (by decide)]; exact h103
    · rw [hc_lt 105 (by decide)]; exact h105
    · simp only [c, dif_pos (by decide : 108 < 217)]; exact h108
    · simp only [c, dif_pos (by decide : 109 < 217)]
      exact hgap ⟨109, by decide⟩ (by decide) (by decide)
    · simp only [c, dif_pos (by decide : 110 < 217)]
      exact hgap ⟨110, by decide⟩ (by decide) (by decide)
    · simp only [c, dif_pos (by decide : 111 < 217)]
      exact hgap ⟨111, by decide⟩ (by decide) (by decide)
    · simp only [c, dif_pos (by decide : 112 < 217)]
      exact hgap ⟨112, by decide⟩ (by decide) (by decide)
    · simp only [c, dif_pos (by decide : 113 < 217)]
      exact hgap ⟨113, by decide⟩ (by decide) (by decide)
    · simp only [c, dif_pos (by decide : 114 < 217)]
      exact hgap ⟨114, by decide⟩ (by decide) (by decide)
    · simp only [c, dif_pos (by decide : 115 < 217)]
      exact hgap ⟨115, by decide⟩ (by decide) (by decide)
    · simp [c]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 106 (s 104 (s 117 (s 100 (k 8 7 14 0xb6cf5a15d06b67bcacd3d3837954be86033188d2492c0cc608297d0e13c326604e149be2d031917cbca4cd06e994a5f4303b6466ad0a8058116bb488854ac66e9c4037a00331964ce4580dd177ba65397d0c07c38ae178f15b142333be44f42888b25e58a26517c3218e5d44e946325ae479118314800895d0c96b951f8f44f8c5a188c8b24c5f0a4590e1973 (by decide +kernel))
    (s 99 (k 8 8 12 0x295bc0849e55bee9c9f2ed6291004149162a212b0b519560b8467850ac67b45cbf42f1e21d99170d57e972fc9c3c4e94a38ced6559960a27050e45a5f2a8cf3b4672213c2a56658966b09d2f970bd4c665f1f09b5f015c250b4bc4d0158485735a8e1668cb62df2b5e14c695c0f15cf44cd28d8fe5c21eff9a2f8bfc99e45d4fcae588c96a8cc8aa8eebe1f2f0dac87eac26f75a1fabe66a06a7c2d8ff59bcf34325b85f17f911953 (by decide +kernel))
    (k 8 9 16 0x396efe5dafd2334c69625be4ce15035563c8f0ae5992fa5d5da529cbd0e544bb9196891c815cac560332d96bd1cf80836b331702a2f385f1403c1da4475e67607963c13572f8ba1953c544c0c128315bab030581430165e2f1edb5cfc5dac475354ee5378ad0d8bc580811811580cc639a235a3b9729aa01aad8067e8c5254c668e4cf01b16d6c32516f17dad140c962f11aad10ac0a188d1e38340b73ed76a223be17d2b5318adb572f69c6c5917ca3ddaba252bc6dabf46966ba28f450b7698b518b344e96570900495380da16794c3ccc2059101e2b75ba7e8d8afd5478cd172b51314f698b51a178e375ed133e190d122df0e40d69530488d21da4a9b937ae1b448e4a532c969535ae16a8d6015f5967811c8ba5603c1c9661cf562732c899ab1e20abad6a30409a94a04462cf0e097ae444301a2472a363fc254cdea52517176944c338f6a63cc76f9397e3c14aca8658254ba278b14f1153c7c615d2d1ca9ccb0433e2854ada6a8c3f8c0703c2f5614ad0be9e2bc70662b378aa9f070d8b25c3c08af11da558381858a58e595055c2804bb4b10081de5e9880c97440f066375bc0416516e38dd724f8745e28780dbdc70cdfc2af0c8e6e986a742c193c06c590dab (by decide +kernel))))
    (s 99 (k 8 9 18 0x4a90a3ca68e65aa810133c4b4ac368357c283c253aaf96959ac1cefc2f1e0e7217cdec79e5419f14288b3ac96d1fcb07afccd0d07ea6cf14d5cbaa58946b5a270f04a3479db75abaa459f9196c366f61b830ae078b6966b839b3c2f8b750a3bc1214d8e6b81888b438a58e6cf1484150d548f344cd196759ae0d12c5e1723355be6f5cde54e0ae5aa56beae732743c993598d369ad96eae798e54296ba19cd29a678528f191d299e144cce68260947797a3966b2341917e9a2060f76eb5f2fd19e14392262a672283d6b51bac1f610f0488a6d730ca739a32dd42b919b30b119af9f891e0a4e4c54ad6231da15ca43f51e21417859a89e6cf862915a235489fab339cd33c292775b3e2c8c29d475b130c3699051275f325adea9f1aaadfe029b172a87b499e1474c16460a67c162322d924709b5505f0f6b95e3ed446aa595ae6b4dbc7d0d9303cfda61e3079bfc61fd5468f7320a819a9b3e2d36e2a6d0ad476047292059f0e356b0ae47858ac9c4e2ab90af0b5c85e590266ccd7cfdaf8654e17cd1ca9e563041c1f92570715b6b2b608b5ac46aa04606cc10a20a733c8f13ed7a354c9e94732732c10ae3e0675aac11968a1fa4ea0f8ea4eb41ae7c6178304bad82f8634f338a77f1f8be5c0e18522d060bb78bc122ed4121a176b044cf168e47a0c460adb78ec33660b6d61ae6084e45c2787b5aa88da3668d5501b36869ed3 (by decide +kernel))
    (s 120 (k 8 9 17 0x1eb277cf8e3ed56f59bb588fab33e2413d5b0cd54f876573f8ba1aaa6686593ced271192c4fd5a22743e4f9aed34331b282f972bb5b0c56ae4465993c5689c19b16d7c321e337d0b3fab081a0f3c42960a1cef07808d7287967ab2cc89accf6962e1ed705a2d1e166947a365805c829f637585f3e19aaa92a85ea4a39ad162b455258f1e0f337fd25f82049e799867d5f256f7cb571ee6408570394a96a345b1f167356fb481752e52608bad19e395bc2b3502296a375c409a9f631192d09a45c54296b51f0db38dd7564ad566b375ea735da66f56f2b558824b9851a2f96b5a28370cb168b6399b346364939996230413daa4c2bf1c8f0b5489e0459a0c0b3a7538a76be19336593857a16939bbdce9094629918a76be1856f953a90b26b7c7230bd86ad5a4d5494623027859b31cd0609b786a931c38754cde2354f0c9982f9f293135c047158644e67b561f021ed3 (by decide +kernel))
    (s 123 (k 8 8 13 0xa8d1e67c4253f2c244d4e3b42bc7d2a05980f072aa743e2854afc2dab14c24c0acd4542f870b519570b97e9280bc4b3666379323429c94332311a166b4789d44668f468f1daa3f2eeb26708f2101a25c92012037a74a8444538a80e41169930c7426af0b1db2ad595d28b11cad861b58f11a78658f51a165945c6135469ec5933dac872a8a164b210fa502225ac470901a035bf950bdacb289102782d02cd98327a1e27dac99ced854677ddb2d504d6f4203c561b6a85354607c50f038650f9188c944e2dc322742cb24cf6b218a89c56b507b9171533912d6a3e543e46d982e6720e3701022c0785c16a9dbdd2c9a19cd8501ade238ac83e468eae3549b7b2e7cce689cb340d9ed0932ce9f0790aac99ed3 (by decide +kernel))
    (s 93 (k 8 9 14 0x2d53c888255ac10e6ad3b5424211633486956b07048f82c6980c6681d560bc4ad20e8921c16964b6df6ae2cf232e069110b1f16ab4d6066a2c218f940d4b45d3f96864a896a52c8763dcb876e85e8914769001b57234553e284f4f6cbe409ad3e5a9df48c60b726ad009d0d2b550bd49166b53aa85e75a242f83c80a60e77050ac07e3b5a3aa5064b5ebe217c0d554be2c66c8db20419b14634adf20cfa222531828b7b4c0c2bf18d3c1ca5a94f59aa7cd68a05e8782d40be281ab01e2aa676a01f8d1716d367c5662e0f2e96bb82853d59ad470aa4d15a82be9f81d2a3a2f8bd1ab794d19a47ba735d1425799f8196c78a84631367b0c86d5c8d8b23ee71b2814667e4d1006543c8c2be4a9c002c8c8b053bd13568a8aa335a380e5261b2a415c8d12a35203079215c8c56ea856a58b3c180d3251ab484d90409d444c72b5996a3361a50f0c8fff019ccb9195729ebdb2f37a804d369f7424268bf54a04d69e962a54c92a5a647db2fbe7d9a882799162108ba1da9130da3ad72ac6098134592f4a8049b56c5d8c565325c2ba3d9476a1ed5825444d47c953825eb9150d000c12a04a939cd19e140a1c072371aa7b21cd0e06b0da3f12d342026735e875d6815a24769171cbd3b1d9e4cd4b218244b7f2a1f4ad5ccf4233912d6a36cc1704996672009a3faa0c8b018e79bf2d13e50482739a32f941528c60391c1623 (by decide +kernel))
    (k 8 9 14 0x5854007b18281fc679a3d29161933d72f4c180f145692a0f064a25a9629bdbf5216ba1889e033677933912922fa50b151204ba58bc16634180cd20b4c75f0b63da669b169ebe0b9499e97d1c1698eaf69bb345a4404daea596d46fa2c02c9e8c9a7ee7482ce6a37a3ed301ad71588df34753fcfb3824509524cd001d8e173202c7a381c2d0d6380ecf8963a2648072341f2a0554147f3ed601a58e8301d8c950f23556bc66a65ab61e2a115ed78ab5e14c8b056bc07b5b164350fcca129f672672a14874273d4855cfbce51374252ecba18a66ba9d934343c544906a942a3cad52da75a77a1605a8d9243cd225ae4ef8a02d0624cd50faa2df42176580cd34a44d4f0a45dcbc54e2325b27686031c8091a1e797a1333ca2c41db1791301c841e28b7d1792a0292d1ea9a2668057aa680417b598dc68a639a28d7edb76d628e61b513dcdc6d4cf319b7d9ed5cb8dd98b31de8b00f0aa6e6ad4c1a3b145392e168ad6c7a3dca8c522ef472c52f5ef365dae842d4b266fb54e75d116e24c33a0ab64e813d346956742668ae4090b82f6b22c4643 (by decide +kernel)))))))
    (s 102 (s 101 (s 117 (k 8 6 9 0x44f0ac12b44fe5c6a72ac17d2a5d5e54658227e02592dfca8dca144e950b55a9783454fc3c4fb4eb7864305d1878ca9e67c211953 (by decide +kernel))
    (s 118 (k 8 6 10 0x4354e57ba4ce0465e29e64e77e281e86837ca832625fa405a9736be10375ab9da72d32246781e56a808ef91ed20d73c76cb1fb59736533c0ed90206f2344ef1af4643 (by decide +kernel))
    (k 8 9 20 0x3a92d06ed7b801a2b8453da0ce129dec9cb70835553cf6833053bc9396e1abc1b662f33f168607459ca0e2996a1c2bfd0b3a49a74bc122939dcd8a63e968a64a1d56d34294f6a032af13f4b79a58703c1a57f95563e1053c4d2c7996abf7b12f7a241ae5a252bc180fc61912e4c01aa599006b57f92242dd66aa58e406a352945559960a07c48325827c72d4bb5c3c0f899252c5982c50dee78001b651b4c6a5d5783b503d91a4c6258ae1ff9226e549470b52c72a7449976b830190c46d9c3ea8cff48b7aa03a28b73ca555635e0eb20ad58979b4efc134c72c80cd3871ad924a07a0dd2c1abc2c872334e909e6a9464c495ef94adab819a60f202f34a500f0799ca259015884c9535643e18289c5359a4b56a32acb2a712c531469e1c0f12cd9747008e5e81a92859518d62a235589f3430ae95abe190f6b9cdd5254fb530a78ad91e1623fcba54f87112368c70f4db21ac4ba4e110d0654c12071ae049da31834156ad32b13c592dc80679c054b3c6b41bad424c8964c25e0e346baaed40fc3eb05bc29365816434c98139ad9e34b5092a18f06a5d2fa8974a25836c90cc9ba8de77ca81c1121af064a3423e0d5e8fd2793ef0932842b4af13e30daa7c581953c18291734dd72a671a72c460a27902a4d0d04d51a6716e5409a55ecf604332f0b919ab97c39516f4ca548d1215fc92f81f0e3267c6870a243e0d66b07d5a043e1ed6237ef8aa4a0d5690e944685641abd1973 (by decide +kernel))))
    (s 117 (k 8 9 18 0x3499dd70bd3c16dbed5dd459f9196eb834545abccb45c21622d5783349e4020c4b95a3d9e6953e8fc2c862384cbb57e512d5a9cab442aaf2a526cc255e1665fe61166835af85070f5e02829755e3080cabc1a2586e51976a40b5faa9ed463349ed02193619a58815fe98617034adb2ac448562af9a2c038fd2c7254be0664dd4548f758ad1ea700c39515ac857a42aa3c145c0dab5500e7756ae14af0be1c200960ea5928b7c3fa40e55ea87704a5703c2cc6c1d126b0b8c015719a3c4b8cd1ee0040d47f9c66b4480f860dabf1aaf1ccbd28289609aa5773f0e06d582d1ecf553573dd7c321ed72bd799d8102cad7ebccfa961a976906e83d549168bf552660714623c2ca98252f2cfa85e2599ecac7c180e15c21c0f67925cf73aad01b0f810fd357902a2970b895e41c609c701569599375c023808d5264a4771c29963af3c3a56d5e8d96b05bfd2d592dda94ed43a7b9d2b51957885fea82ab2a32f1446e521013c541da4469e234428dab12ed3e78533b65878b85a56a349fb75559250b65b47b846280af8703fc82d1253d1dc126004dd2cd72ba8e8be190ff347f17e44654cb9825d6a919047595be6bf4cde05e720dca827ebd4b31d66c90ee790c68ab2a56461cb11a251935648a6373d2b2c8e5cf4af6ba1ba9e712b5984be0739f3b9e40f345f2849cab9e42cb0ce52d68394db1c980e6ade2346a580dd7d30394ca68f21973e1ed3 (by decide +kernel))
    (s 100 (s 121 (k 8 8 13 0x12877d149d390d9240c84cc55978397cbc380381fa6a9a459aafcad5301ca810d7c086b6699b6599b640bc2993cad6bf4964f3544a256cccb6e8cc71596455cf2164b5432cadf2780d063964006ca035699529e562b25a644f8a8511b976a036c90f1190c6b4192b3773daade4c456f264334cade844c6662345ae495b2d03e4f951bdcb41c171933da406d508cf295d0dd5d5f98976513d0e40f9bae8c6b01a3deab865ceb20b54900a27901ac19caa1c18af4e379d76a5df8fa1c4de18d3 (by decide +kernel))
    (k 8 9 16 0x8b2114a99e62f3202d1af85dc94b4afcff4b64af026cd56cc8b6e0f868e2f8ca97e982f11bdcf8a56c90aec93e7140ced52fa1b24396ba33ad0b01a2f128de3f862a35eefc5421ae5cf8f24c5353867594de2e3b507b995ae1d2f52fcb45c834727197b2e0e01ced6d6860b6181cc1fabb22b12c28be1a560381be70e35fd5f2fcef27cd4a46f17491a48d72c71a0256f121af46a3c4c9d8eebc7c8b595b2d3285e8c6bb5b242d38df897ee3c32e2f165747231a675e2b1ce6d9fc4358264e9434fcbb5738de898a4ae972a18afc7e93ef2a55a2a344c2b9cd4a3e795a225158330da798ad2fb51a74385b2be2cbb5d3f861ba4e6e8dd5cb1a675c0d3ccae8ceba55a8af060341d66924bc38ac930a946352c4681d15cba39252b82d92642e4a68e049515c2d1253b7508a53f701c1749b58e05355a7cd195c2c96a5ad739d04a25cc2d45689b2a38046297951a05893b21ac860b480fffc59eb4398ad06352d3205140a9705a17e945b2a34c8118fab6c906cad68a518e6bc64f4490c56d8ec72cf242cb0cad6194572cc743a1b4773cf33cd52a59586d52218d64ced58815f2a4892a14aa68abd3b6edd6a4e5cad96cb7282bc92d7431db75b2f15c40bbc89744cf2c5e3244e2b12e5b44acb85ab580e54958985725cad183e4b441baa64bc4d8e457674372cf200989902c06dd6431ad0623 (by decide +kernel)))
    (s 118 (k 8 9 15 0x31239924f59248d1a8379190fcb87d3a30717c270ea5da8125f05a28ed6017a20dccfd190fd305a16033504f166a65e085428b9f0cf240c80b468b9f1f692efc33af17152fe20acd4866afc1e193a4c2e04ad4bf2ed5cfac873acba62b0ae14d4c905498af07c12b01c0f154fa17295e58215f162b018215f162be225d095d0d72634c895f8d0ef25e30417e7e95506f45e30ace6a5fa351ae6d6aa0257e5a22785255e56b470925ac4e5489b971780f07699003428125ce2ca6c8d467923c0f2c9695e15cf315ba7060362d1234aa17f8f0f8b2b65c0b060ded70ee580c938b15e0e2d5684d2e3b304b97233c89f152b67a10d6f93c89723d19d683758293a8d2a51a014a074a0901030661cd5207a24354b333220c12da1cd1714062cf0e536d70e038cfd28cab8561a1cc1f081ae513c353e299d12d5c5834059900705a561b4c9578b74fde67c8c26a170cb9e176a80b699c290fea64d4657b2e343439904b35d3d9507899384da42b2e703ccc9c1bda9af0d2e26a8e866a0dd8bb5ce751de7b44f066c43590c568aab7e3dd6b34992b15a0d558f8498c817382f6b (by decide +kernel))
    (s 99 (k 8 9 14 0x3326a0f16136af86ef8242c2b8788d71f0bc5c33ae93c38f85c1c12bf2e07290a4bca9891bf8b9179d1a9e3340ce435863475c28d796838504a5617aa5dba5f15aa56912957586438ea35ddea30492a7238d6e5a17eb400914b95a82c99facaadfd599ef2295ad4e2b6461cba18aadea755ae58d68311fa44fc1c8f5d52eddc84c40b5f244ff7c241ab9491f8fa9b8047c08988d26205ad47e9c3ce68fe2db3c07305c7e3c36a63cdb3c7997037582752a6a9fbd811da98907bc2d7bab0fadb2ea61a9892b9a24ef0c88d398ed613599723c2e560a07519ed6ca09d578c3442d2d3044097a5fab1254cd7275d188d474364da607ebbc75aa113cabce53f312669cbd011cf9bae8c6bb5d5a179ca7e624d9247b580d4d92471263ced486ed2240eab755a8015f0f6b (by decide +kernel))
    (s 119 (k 8 8 13 0x3a993d3e593784e1d4f856cc2587838ad96a908d6bd468b17e262fa1c2476a3accb42c066913ca9778253254d4b450ccab568a4342c32414f266a304adea7ba448cf42c072046eac773c88560959a59b9a4c9a7734bb2cb421af5712c791dab30c92baad5d96ea5442c6b3ae52e12bafa1e5b25dba922b170ae08d4964147204759a3886510a3b513e18be861995619d68a15c113e4b119968b51de2087036122eb4a463956a34cd32a3ae122f0ad715e0c0683349a54e55be4154625a644f47002b53283053bc4253054669943c9881463590f6b (by decide +kernel))
    (s 120 (k 8 8 11 0x3f327f2da51a8587b4d1e6654bc3c1987315e3ab775a0ceebcc937a4c0d12498c8410dfb5b96b340b89112f278df6aeb50be190fd50f9bc722b94b5fab31e2e435a9749a4e139659eeb59bdd21e391a26605d27865e85c5c17695a6490b3c324169a97695a75e3d4ba2f148b8656b7552c52a7b33155bd4839a8d11ef3366b28cb7502e04a5c8f0b11b244f13aac264f0149cb04c0da9cd9769f511897d598d971277c8fc986caf378ff2c196e0c044f062b72f6b0ca9c06c1f27b967b55325ed6231add68f138256b048bad28dd47ba66bba70cb91e1683 (by decide +kernel))
    (s 121 (k 8 9 13 0x1a3789c9864a4dde81ab0511ad5fa99714a1dab5195669a4a0cb2638206ad2c06981be93c2eb6bc568dee7a0d4625fa56f310a1799f86964b6ea58579d20cc6a83276a74c5c364814e1b570394c5e20169a8812f4b2ca8e550f65d1c06a1e562b4600cb2d515eca56ef95c0c54831269943cef6210874a6494ca0d198ac57125de1b44e834c89356a31acd3a7a801b491672912f95a15d6691025e2b356a81f0c870bc01416a9bced6ef1d9912f2fcc49faba8b16b86235a9a355e8fc0498f3058526644810a27a6f0a958a46fe0d5d13bcc07e70b67c2ad7e9e18f3aad96b12648637f011aeb6789730d344c6b4a6236ef40d5a5a8d148b305113f0e4b84b5734b17216589732550e99126ae898d6a342ed6d50e7582b9e23756bf86c3440b72cad70297d452638ad0754c06a1c4fc11980e0b (by decide +kernel))
    (s 122 (k 8 8 13 0x1ce1f84678f61c0eb83ae7a8ceca1490c341c24481315c254bb56bdb3812b82fd549cbcd35e656aa505a1669f4e0d88d3c3818660fc5823ad52c594d4572d2b0683018acde014f6a4574b56a36ab32c97064a87152541b56258e7d3d78aa5f3598fd32a8301f082c46e913b5e0b65345a28016783c5c0076533e4655a2a2f17c0d2940381aae5eb5d92594afeb82f0b (by decide +kernel))
    (s 123 (k 8 7 12 0x698a958a6bd93f495c16a942c0eeb14b982f190d340707ad649538023caad5d29c320382d0b119a9a99382a4d107957a105356134d2159d6ead43ded79b8f02bf2d52e7c4997824ae541345b560381aa52f758255823490da98f375823e6a942dd7018d50276ca570580f0b (by decide +kernel))
    (s 124 (k 8 8 12 0x18a4a5582a37500782f138b87c9ff21484cb01956135b387f168fd0519e0381dae5ff56ddc80f05833b544a8ff2ec74c5665b25ca0b03d0f13f4c0986a0b58ea58234c3cb79a6ad49ce800e0608b216ab819900c4c2bc28d29ed406e58cdd3d3263f23499f162b01b0d068be4083142ccd303bae9a4c7a514c4c29e27dcc807d60c5129560c0d8785e0cf2a79e507f94af990a60a946a5155665b2d0ae0b9687041408c4c2bfd6160af9c2d891c0aff42ccf2a7937852562615e92e5a0eabc1fe526c7325b6e94cac540f8809185fd749010a37a170a8a35933348de0106e5c1623 (by decide +kernel))
    (s 127 (k 8 7 10 0x18962a56bf064a8b04b588f1f2c66f11933749a58bc50a3bcf6d91de14d87083733cef74e0c19a02c424d532b3c221979588c0629cc80c1929d635a0d143c2d5ca54f451678309a29c0033499655a2508e1111e5e89604c7ae9902d06e9fbd32c36ac867b50e67a2270409060382f0b (by decide +kernel))
    (k 8 9 14 0xea08376be0b01a601b8b30e2a4ef3552823506ed598e06aa0dd4ee52bd5e66879933c76c176b7df02037a025ec88603418a60eaaac72e031c1070e60cc76dae5e1c0a6a1c6ab5d40683a564c12062bf4436af0b4c987582c2e15dbad6eb5ddd68e61d9dd6e954fe486b4d4b15b635588a85ad73782adea5d48b3598d52a40a9e4ce1285646107899592d896ba182d7e0156bc865b4156b82f0b51cac1ea942ef22793399a45ee9e827a0d53d4c565d1e137943896c96a43d1499a2a0e0b31b960aa09273487048a470bf4b054251e054e05ae868a9e2df0f2942508c175a29643f55105e1745a2aad5246f4782c12a7c2813f75282d6b74a8238e45bbab9496658ed464b82d0b1ce0468f21828df051d86b300b82f0b01aa1135798d6592c4b32c06ca9178ac87034c7a9122bc1ba4ce5b41bd10174362ac8c2d09705a0c0623d5454ee797165aaa9f05a1d47093ac54ef35a095075a0cd385f16d36d287c23e7f9c39014e081a97e5b2c1e7b64b068a1da896b5ea3b5f5aa6eacc1241bafad5350d5c17f96bd060c19aa8648f6b05a2a2a49cd5325e0d06e5a28723e305a2a01544160ccc691e76c16a0eb7180c143ee83864156ac06cb05375a0ed502cdba320aa06ad4625a2937c4c92640faa1272d068b6b2780ed54f002cf0bc19e54a289514a72b77b528d0b3c891909992436a8ce69f248f6d0dcb4c81e0341e2000fc2c868a290ae87865896b15bad4947eb74a752a2c36a95a4093b80d03e4b9553d0d0b24e254b266ab6e8554b41b962aa7fc8168a74cb712a59f37245c1a0c070588c6b (by decide +kernel))))))))))))))
    (s 117 (s 101 (k 8 9 19 0x3c8ed9ac1fe54e55a285269af53f2cd1ad0dcb21ba92728ac6bccfd5babaa7375eac8b0524a2a0dcba1ea92dc0d5e1763e5750ac2c724743ca8368265e1644f954f759a91e8f6af4ba31cada853510c8b72dd7af75b3c52e798e862a144722c126a74c8f85a962305b348a8a15a2993b205a1465d6ba19a62aaf2a19ab40a12d87eaa72bec6169592d04ad7c3fca9caf55ab415fa8cb3c951122a77c2c96f0f0719c233d8fc6692cb5ea32bcd69507cbe963d56551599669339109c4b0496c57632cd1cb26305ae7619ab5117aa17b570c87b5fe4181df954aeb74a9f87055bb16159241214a5ed20e36c9f94414febcced96253ddeeaa5e2ed6459a91fca44cd452459052f0b119536dab4f59ad17af45b18831a2d9c8f67e24cbad68a42ce20c7434535c02b45f4b9d4539e4371ca950829c476a694e034321d8c8bf5e1e8e16bc93b5843963ff2236ad4e55c2e105fab45cbf31e45c285f55927682f2accb04f34722c4fc213150a836a4ac4b0dac049af33f5e2922f1726172a47d0ec64b6970f61b91c88c89a8e1796c7ca2372c160446ae7e1ed64375f52afb308b53c2ed6c7ba9158f1bbf688fc2119532e71913ddfb441d30df2916dd61c13f5ea599c173eceeb679811866c9692ba182948ee590a60b7726372c8690c8bf5dae1ed3 (by decide +kernel))
    (s 100 (k 8 9 19 0x74a29904eb4eb2eb44f15adf35a2e9fe56a234bc93c7d824907c83752c47d5da9013be62f4ae6b31d6653253423ac8112bda73c9bb276fa9a8a97e732cdd6e5c56c931a8a5fb1613772dd6a1c410ecb65b29cae1325ad62b72fba73ece798bc81e54b118ab9f17f256bb9ea5a5663a1ce76fb5b5daf195871cb8481236d066f94b5ca6330cd98638bc1c3fac56a588d931dc0857ce4c70785b399d4b848104ee9a1b5d2db2e23296b3cc3731c5695ba59343468ec9a3ad715904180c56c559e8e790e60904efc9a1b9f67f175a005624702bbe56b9872c56dd10c4645e240f178701bc26888eac065d78903c1c26e240715a57c3458a755a9af728a23ebe68c76a0937b3e56e7ee6eb94d92d20e86790ee79b079f1dd64973e8ac3addfd588d011654d16c1c94894b2492a0c46ba407032ac9247ee5936de564b92f29cbc3879928660cc07032cf5e44fb56f0c896224bcacf7959a6201980d4b31de41bb6d13cd02d6c91e94e73066035ae33348b64bd4d8eee5f40cc066345ae445aa9ad4a8183a245ae9cafe807c38ad553bd9c8f3da4799f2992e136cb22a2ec00c26c1f8643d1b6dabe2f412921698a5ae6bf49244f1790eacb2953598e55001015978f1043b2ed502d6798bc818e872985cbe8f09bc5c570924c0a2c87c3c5b3a523bfac0da55626598e614ed45ba0852a08f03cc14f999397c9c5d02cc8645973 (by decide +kernel))
    (s 99 (s 119 (k 8 6 9 0xae4845bc24791351e66ce54dcbb3e5b3b93e48ed13f086c6458214d5a8d6b65f26551f2b1c8bb9232eb43f2ec60d1d8fe53495c2414f09053d16e31f2f8703 (by decide +kernel))
    (s 120 (k 8 7 10 0x9490b4c0cd56b9bcd4168531e04e52438f7562ecb355ae86eb4759be535b1f8e67ab0da042143b1b0ed22026e9e79d3ec99f3448177e0f0f824e96e848c6b0f22addb745b96519f95931cb9e24ccb3daa40ac8bdcb97e55ac7245d6ac0e446a369b626bc873c5c0f0b (by decide +kernel))
    (k 8 9 17 0x6a3922fca4b42b5acd684d5d6a72acf3545465a642f84d48b0a6b35c95c0a796178a4b6e94743d1a0c5251392cd72e1ae351cd70324c0a234e1f75cb65f09abce0709a29bc89a8c738d0dcb218e58ffc8567913f32d41ef548503d2ff347a5709bf9a2f4b21e27d5568955c9b95b6da9aab97e572c59f9197c582404f0569926011d8e69207dcc7d5a8d12271d7ab3ef1932c8b75e3fcb28ac15a9b74a3153e20dcba192df2e233c15bcf9e1763dcbb75bdd7968be5b1dd7c931ac4fd7d4e9fae1313b67f9e55ae6b148fefee443a5d6a3b50a13eca8e498bc5be2f442d018c76d9c4ad48645b962335355ae6f2c82b57573463b50a64b26cb0278a048a40ab60663a1aacdfe4690606a31da8089c9bae0396c36cd9c96cd12df2e0785a560ade046a44a9c4b34b50931544348f3aadf2a10b35acb58a8b4a4670d7231ea30ae07abd78edf2bbc268a8570394a128616974594da39ad16ab87b16a321f0cb3a789e7963c528cf12e7f1fa5c0cf215fa896b94d66583d41b4c88b55c2ec7e305123563f8ad56846598bc36a0c875663d50db63a9a74eae5b9f92e7b1614c121d5b0c1605aee50625c244a569d3c8cb0ae55419580272ac5cc0a6c30c8743b495e24fc12e089e40f996d1da275acb2e14665bab1eeb0029d00ac8b14891a47bd5e9912461a58f518570309a0b6ab0a21f0f6b (by decide +kernel))))
    (s 94 (k 8 9 18 0x4b6711a2343691684f4bac92c1381bc74260cf12478acd75b54f7789755aad0b863983a9c3283419e0f972b88b180d8b0cca917500dc003b192c1e57af925260e32aad5c480657f52aa344bab0480d876392739e3d4bce79539d8d1506b530489695e965945d2e15189e8b8349a8bc7877d2d1609bed12e060cdd2aa07529e60941a8752b1b339ca1e45b166345066f1563c8bcca12244bf5327c3d5ccb17678919119c0c46b052149170bbd815708b215ad084b0cb9728edf2b2c32859918b81a8f522df296894521912fd4c9f0e06c95a800752f06158a8359e19a917cb59e1a33acf1c66917a5c0d17af9a74b978f54add2230192adf9981f0f071b4435733f5e2a45c2cdc88c1e57baa916c580ec71580d22eb5ea0353ca58f0ee293182813ebc42f002cc16203957836ca134fe52dac7927a4634553a2d73d1a2006c5d8c174d95add722d8b03a64cea5a64c05703c2c46be705a91f842320ed67e1b3c544b92789f2518239f0e8b44e1e4427ccf0d46be78e94c97b5dd4117b5b8db364a7c3f1dae1be7f3f5a642b7cd9e51b5e61374acf09b2415d17085e134068b5122cd821645b16196ae248a249912ead876a030dab3614e72bd5a16008b1572e0a9f83c2ec64311a84d3f73a5159652a3202c60993e3202cec3926a357825a598c46a320eab24ce28d156f81830ad468aaf31512c0fc1564bcac97c181f3307e1d16a358e45cae5be68be501b8d55553991e8a8aa301d8c87a3 (by decide +kernel))
    (s 93 (k 8 8 13 0x3d5c97344f378e44e9444d694659720a66be201a2c712bbe496d9e294feb2da07e1e24bc5480317ebeae4cb2b785ea335e3b4d4649e234a018b3c1b0d41694a5bdc98298d9a118e4ce958327fd09d2b06031ca37e53a645d684e8f5ec5d87269bb33eb4ad465582f288c1699cc89582d4a7def992ed6588c13b1704f10027aca562cef2b4a72cc29580cabb1d64954915c61cc136c4e49fc9faf8ed9f1ba54bba4c7a95238d8b0aeb204064a19c21cd86b5733867e9c615a5703b4826c64bc3c400adb3d4ba3c554f22f148ba9c062d3a66706a5c3311ea92f163368b868aa0008c2b04f1ee5c020c862ad9e3c19a2ab0198ab762c5383c6aaa447a3f8b0ad0226c1abb16bb9bca74d86b30cf2260956212d6a3751551be40945bad8d4b11953 (by decide +kernel))
    (s 92 (k 8 8 15 0x2f317b9e0b6cf75964d52b13ed6c6a5ca8242b2081481217a9e8a27c3c2b158e2b1260374eae96a8335a74aa7a51226715026b552a26453e70580490db1db3caf10a6eb64b55b0c5d0d92578242bdc8520cd54b3da04c3d88ac06b5be6a9d6a0abed52fd2c3297d5ee971d1e12e007f4ed99282d8f4e6a95ed3aa1f459f68168525641b754382d0a4af695481ab95159ed5485b3014b012bb542eb42163d1fd34e74b00d7410c09b0e14268062e15158b266f971a84a1ce69939426c5c564ac795f0ba781ad322e576b1d3adfb4c325da8ac96894a8a4ab518ad21dd7e905a9780c9315f556b0af101472571bab256b227561d170a85e15a61495e8e07c3 (by decide +kernel))
    (k 8 9 15 0x15beb14e905d3dcbe2c54f682e96e588cf227e66069582cd73e7821b6355f2b5d2c1bcdd2b1a57b9aa3c8ad0e71b5888312de699582188c12c97264b920f8bb0c35039f899e67922e84818982d6255656c9baa610c4654fab31ead853bad9c10a4adcb354bcd7c6434a9e0cf2c7cac04ac29fa7c19c8756c3b5b502d92c98ac09ca9502b94931132a230acd59274c023dccad9ca6d1623d190ecb45a4cb5026c9620ad6b94931b68905643486c3b573d8f7482b97c582da9379541b96f95a0512e2b47637501aa3354027ca90dcb14ca90ec623c6096705b55ba56903748f7408ccc2957aba0c4b4acc7439c812656980132c96d5a09c53e32cc13b1fa44f4762aacd6e9e4f72f542a3b330e1add399f63020c4b04cac970602d0f4703319672b3209421198e52b5c5679622db4467b8d8ac1d560ad024ce8312d32c984b16b5828918e0615826c8c09e105b4595e285dad140f464301de508522705f198e28f287338962b0a75c5569dd615889c99a3218215142b42a29cfbe62a804e670a8a6267926450966ba08654c8b (by decide +kernel))))))))
    (s 99 (s 101 (k 8 9 18 0x368de6b474ae15cbc2a8ec0d1537495734b658056958cdaa3e1a52f32df389f19502b727f92a05e1b489c3f417a5eb5a8e54831f14bfc31c886989e244dcba4b4daacd3e1d254ccbe5f39ad23ca985703c198dfcdb3e4e1e17e0f14141b6d22f170ffc98c15a7e7eb2ac728590c89d2b66b9ca9508fdccded5a8eeb75a3babd2e8c61b5088e3582278a6288645b96234cc250677e282a509e402bc195014402953c575052a615a7322f12ae45090f16ae6b14fd0b70bf0f63163d068b75080eb21dedd2a6f1c2a6ca0a2323ba99e996ca0c2b2a75cfd3f78b70bf0e0d8c14efc00a2321ba8285654d39aad23e254e6bc2f13bdf825c78695391d0b1ae469923b97852f0bd329417b93c3c2e1111535ac56b00bf0f795e5910d56911d579c3844442cb2a72304d5e848368f0aecf44bb77250f57005e15fc92b81f0e32c75520a71af9794121a9c6bc5c50ad2b9522b1d0d5482a9061913abaa8ccac50d543690d4e35b1719b523d7772a1ccda2f25604881161b48e3588df26b034cc242996ad7d2e8643e18282896ab474cd0e1857b363ba706f3556fe547e190da6acd1025cf9993e5481591654f6b25bca55ca836ca1c89a8c33f52b49e054c8bc70e836a5adb6a9c6f4a477950a2292db6f071606beb1c8dea711b45d821c0d94a837c8e9294c9e521d8e8e0d1c6a54811623daf46eb58f33c534906fa3e103fcc9ccf2a21bc206631490d8191653547deab4170ffaccf1a3aff2c5c284de532f94f9b17b5aae2342b233ae868d56c091b5c3218d3 (by decide +kernel))
    (s 100 (k 8 9 16 0x3164fc212498ac8bcb152afc7f009a8465c7f03ad468f732f2e061b54e75893bf8ba4c8c269f214cbf2d06734e68b7828ad16e214f154f259160b4c01092e51582344342ed715cf22c33f4e5059333c9e6cb5aa3b6d22c6906230da378edf2a3ad3a8d7c5c23523a4a1f546f2188d1205e140b907e625c16c1c83ab5394901263cd33472a4295009ca6ef21d57c3367080d1af148f04f8359d78aaae783d5ed56990cd9c594d3ee656301a3c04f98d72a0401b546354c05a695d0c1ebd53d7916a364936d7372753671743bc9d0d6237cd1e1615f9893b5210a41a9ba8931e6ea6c709555f0df30ae579ca7e624dd78f1e76bc28f55f2d810347cca9ed609a4f0e7247d9c68a9e26720379d7090e3d9e95e5c1ef2a723d0847cbaa472a0d683d5751bceb7523c6847b5964a8eb9981f0cd9e8c12437862a65c7f0d075c1f174c9d0bbe6288675a0df2654791a212435c7c523866cce699e34e1f3a7939d76b6bf96557d232e3e86136aa8ee387b58d3 (by decide +kernel))
    (s 118 (k 8 9 14 0x1cba0cf3cc8c1c2695282b35a524cd600ad8be2cd52fa38214044bf07a305a446b42fa2ef24cd3e0e14298b35e2f876be2d45bbb37251c784d85e20af878f1f4675c0c3217f9f885323355521a3a06ad95be46c5c26ab5e0d474935f1aa857e2e138a4376e79d2cd70fe391e234f991e8ceb41fa7c627cc96c032d554e97fac0f18560929ae5db307b1ea35acd70f8b05c0f8bc515a17e0df2a75bd8b7c9cdc5d2d09f83ae462a15eaeaead4c79a12a856a33542239d7c3c2e9573a0cb61b45e18f6551c3d103c514f0d103026499aa18e177cc5344c0d8b159bd8f91e835b231aa0099245be842f864336788d6295e43160b91aa85f6a431ac414d50f55a0dd3fc15665be487233aed609d7d6d9babb3519956dd3ccb8ba1f2c1eeb0b42b2275caea6ab5de19e96a956f0157483691649b558a794b5aa554cb8acd6ef8a83c178d8b3583be5091443751ef5505f0f6b (by decide +kernel))
    (s 119 (k 8 9 16 0x72c9c7327f2c9b82c7215475e561cb3a3c297bf70ccde0b0c89b6499e0f943bd9d66c106b2a66a1961908485170c91172660fd244721306be1f2d0539a7bba25a986a71ad06d9f41d68f1abcd960d47c33af16c2b9df383d4a9a97a21ce02628f8765826863c34afcb81eac81a157581d0c56e0e06dafc8bd25f9930a9f2d055538d6d9220a0d48ceb8ce343f2d060b6705766b7829171539a45b648ba0cd5ab5ad477b544de0a45c8c4708d1ad81a7ca9fc84f4ae863995d3e863423ccc8639ad13c80d654d928427ca9ad9ec28b1a53e367a57970315814790c56051d554f45ca541a81149d179620a9f0cd9c2340b42845ca1491aa82a7753e57128a6a218d675f2da90e554e35ca9f2183a8c1aaf00cb4aed718194db6f95e3e4c3363e628488763a18ad33ab73aa3866c46d93fe8ab1220458d08f6b (by decide +kernel))
    (s 120 (k 8 9 15 0xd426ad0a8d66a45f16136af24a16990af86b90bc8f15a09e2e428d066b07a572f07e2dd47ba17af80ae46abc7f07543cc956ad05723567ea17ca65243a523d6b04c0f8bc522f379a912d72351a3dd09136963d6b0af86a3c2f14a685699e57e6179940d54f8641483b5b0c7ca916b0bf0bf2cd673a7be7d98a74fa677953f147322dd56a6f751add54f238685f2ae70bd96546a47a8c99e2c67c8499ed0ac8f3c8d68339ab7d4dc1f7f248be5203dcc8898a42f1ce022d6b51a66f69577365244cd499a8cf6e3a58110723c2c4709670bb4da78707850625faf1f4725bc78815b67e250b6123c2c76d37aab3d86f77c8eda66a442d3303c7c84617c30aed2c0d78f90b953f108f0b2db57a10ac0dc2c2be1813b49646b94d1fc7c81488f0bc48cd1262e2a251f908e190cd9caaa8108028502d67c099247b90cb6ca91c79d96b5c5fad8e876b47b121868b408fc05b2090f9b8d29accccb0cb1fa796429da686159168b5d6f394fcc49aa89e8b538431e6c964a73521f31add616f2eb95bf31270bc427a2d6ae24218f3c58f64f97292143aace6ef7565a60615f0f6b (by decide +kernel))
    (s 121 (k 8 9 14 0x12b8f1fd798f164e14ea61aa5abbac1093aaf006b05a0b637533e478c80a7d4c7c575b5818502b73829f732b1e28548c8b25e8ed40a334c5313906996e25ccf674db6a9dd06433e6359d78aaa7c0da65b53053bc49d290b581856cb95090a81b2c061b2da85f0322c29ba84d82c6b62e5456c25f87c9532fab3182c9e9541d30da3b48e65a7329a14c0699c875645da8f73e11d9479058d62339a85e29323df8bb5b512635da88c26897aa82dd57929a1ac5c86b4d54805e45fa8f70a29a74234a12f4b19a472205a15e4d8611fa7be6e96b62c335c7211aa89e59218d7793581a56a3f529b15b1f8c9f6dd6ae291675cc465b408aa15dad76f6ae5c13e795c012d2b64db66aeaa9b5d98b3f2e2ccb2cf150daae93c5e549966f9566947cfd265d8e876b728769b32887eb69227058cda047f582d9379ca21c13f31266934c169b44e438513e96eab54f321b5364b24926cc87eb058931e70aeb4c6a4a7571d1314cae9ea286fcc16b9c8e0b4084286a920c58f3aae5485af1e1cb4896cb6eacb81857c3 (by decide +kernel))
    (s 97 (k 8 8 13 0x753ee37ca44fa3a566aa763dd45bcaf96654334ad62953d81af16b0d2a9ae0e4b4e872c5a9d568b21e17c594d5025f932c570f219a5698a15852698f4a8791c6b3495f8b631cd152a135643c2cebc4c882d309bc6b7289156ac8785b172334e295091095956ad6b9add42f6522237959502640bf7e565ad50c92779f70c897b253a16471ae06817b3e2d9fc9faf9204c2b16af4b258d21643c2c468902ed46b474a348a857a59a50f518970a27b5352f36545c79558cd5a5de85a27892a152919c2a278b4ad2c724b5898edbad4615c0d96668f3ab01a036eb85b650315c2d478a1e69857a7a7a805ac544c2bc50f12e2b658ae16fccd30a8ced3a58f3a2c06d921e2b85c8c87c3 (by decide +kernel))
    (s 129 (k 8 8 13 0x14d1cf082f640896d5d8d6cbb35605733552d51dfe9d9c57791da5542cf5cf72249982dd99cd355674a44d478937fca4645d282e789739027b98ae554e099761ab6cb9357064b3c8d627c54170a0b54ef4906301b77a9e470c7374a7bcdd29dcb1ac8685fafad0f84ad1cc700270a95159ab6588ab044b22f15bdb35799c097588d91c164cf736c148938a0cfd2deecd9406db30113bcdb04980560b5ad4788973bdd20d0c886889a65948b1a7a6e59ed0a11f23418ed824490c53671dad982dd9ad773715d5a9851d3e491ed98ed0bcebe0c769d3ef82c127dca69d723db076cd665913e59bcafb06b8351a67a119ed245c16b5a8f16c90dd5a9058f71499e0f6521a16e933b5110edf2ae62a672127a731daa12a6b32c5381948615c8f0b (by decide +kernel))
    (k 8 9 14 0x1e5b354c78409d260ba50bc8b91ae54fc384c5117a413c30afcb85aff1a0b0d2babc2a926b83a495fcb65e0937856c5f168934a55131e55e394cb0badb305a160934d9317401375c5857c341be7dcbb026b97ca34a3e2f1c689a1f0a3cd3343882be19d70bc7d53ad9fc7e27e057cb0ad41ad2ad239c6cbdd765e295f0c79ee433474accbf2e061b46af26b034ad4e746b0ad4c3949c0c4a3f5ba445dcf12f0b07c1c299d7c5f2a8756c856d90a6c735354e66a14c8bc6c21e359d723f4f5e4b60f60d557284b4ae876a67e3c483c3e0d7e5a0f73a90416ad2bf5848bb656b4bd467cccbd54e2dd3303f015e0dd3f782486c40904f2c16acf2726a935fbf06d983d8b51ad7eaa28b11cc13531e76dd6aea9167e4658e58f0ee15c0f8be516f05890dd4e8d3050c1c86d4c79a17ae22cd5690c5242cf0e40c2be194d50578cdfbda886ea8799416ea15b96cb021b65a90b0aa268923c10f305a816b986476951061a739a32ceb654e7a9325693314eb166402bc1be48f80560b54a1e6414ace92b7e266b4c8a956e5f89ab51e24694ed79d6c58ad651670a105e437543e0be1c8f0b (by decide +kernel))))))))))
    (s 120 (s 101 (k 8 9 16 0x22e122d4ee6087f9fc8330e76bb7dd7cb0d37c54965d0e51765a9787cca9755a2cdbf0f336452c3e569b387235c88d62f6b55a3d8b8ff9538e48b832e1765c8c79e3871ca9fd6cbc3e461b68f236b14edff991f0d59ae698bdff2a32a45c3f0a18330ad16c3590df8c1f1c42b52ff2a75661b5494e0cf06d9b0778ad4ee45be4c72903067f2fd0575cf1797e82b4e7858ad09a43c21ae46eb947dc92379f72ac11bcfbf9457b5a0c46c9f69d6c5e23487848b142372f218327c2e59913659a93ed1b112a5ee6479f8309bad23be4f699727c2e59d966a47dbcd855d248e1981ac59033a960922e8b4dec82b15054b21a66413322c548fc523c899aa779a91f242f7531a9785a8d176baf1da244c0a22f1da1ac122e0bad73354e723c2d0623c48545297a253e32675523d0dd4c116a3c66f75a1bae2672671445d8f1b067064f20a7916230512f344c1047c8d16fd11e19fa4ef648364a9667c68f1dfe88f2668b158327d0054e6a7b0cb23218d76bd7a91669550a2f87a3 (by decide +kernel))
    (s 100 (k 8 8 13 0x43693a73ad72a75c9d68354a01196594420f6b2cda7e9066cd97cb4f07454551616b45a47b254b42c46795488f6b31bad2cf0cf6e9293944e04cf99e5d6a0f974f30797ee8f83e604c4624e92873655639820511232ced685e264ee7f9ec936612cf1551a011a964cc1601de4360e83cbdcbb774932b8e97674562eb59bc4a5828dee588cb6e509e141ed715a6dda724db7588d36f6bc09b9b219d2786562a3784de1dd6234cb0b5abc6b41b2f941d02278e6cf4643 (by decide +kernel))
    (s 97 (k 8 8 13 0x288d13c1f0a0c4b11aa9ebd6b138162360f608ba712e12271bd320c45b5423d1c302e158425084f991145a3e1813266d93be4e2b4a25883624cceb938537cedec7faf174301b979264217019642658b4cf16caa36a863ccf6d044d0b2dc2af30664955b45ed32a148c46aac980a5fcb1145a3e18560ba2cf950cd768ee2b27d569c118d6036c6890269f019dd603616cb44d9e3cc1815fcd43d330c4ce5763449758f344ed1f314ca68b0ac470aa7a2d1f0c864b78fa4c8f820d72fc7ea47883419f0ca6adecb45e2d93ad59e3918562b7ff2247703df3270cc9d0b0ad3384a6feb539a2640b50b8e64345c545ee65fb15520aca6c96629e2b54e15a3345f2c0988f0b (by decide +kernel))
    (s 95 (k 8 8 12 0xcb87daedee5bab573242dbeeb1593da7170f91ab33caad8758a72f8bfc8d21f233ac56c2da46b8af6b41b250a8ac2347d8c3ed28e1f45d85add6eb7662b956112660a1e4352d14540f1552fab9a33a245bc92022d150f2799c6b72ef6e270fe02bdcff3c309957f902f971327a1f85a0e462b61881f825dd5d8ac756a6241e608ed22ccb23e8648ee5daa2d31b33ba4085ed623 (by decide +kernel))
    (k 8 9 16 0x3c85e2b747879daec9cc0f0f636061c2b3cc8d04cd06b90ae7c73f1525e72ac723466b6bd7c2d8f4703649cdc1932142b41f962ab5378ab250b4f72e43a9373c91741ea6c9320583f948935a795e258be51042fabc48b93765a410b9acc62b4290eea2b4290facdd98ad049310644d162e4c8a048685917090c98c56917050b51bad5ec9429231b963588d738aacce972a7f96a3456c9d0b5c8abf31e6654b0661cc96dad161f8b840e5347a8e261b15e5a96fb45875e5479ad5075f7b0f1c8ed347ea5478992f39d72714ae4ebe18f3c68b0eabc5fad1d8949eb0147c323e8728fe4b175af92c4827dfe391ab385c3f17ac051c344a3f7ad6c93da63ebc587e3918330aca68330f995acd70ea3757ae246c91757d2f148bd2f16b5824f69d7e5ca87fcdb2eecf57a615853a2f106b8135399d6190e21f0da707d615853f1c8d078b2df8b668100f8ef948b5380421d176315f215d8a8bb1e378a8ac3b35ae52e9660aa0f924bf4e057f5ca47fffdf487405e266fd2e6a74ce88b9c8e5a8241e6191e03396198e599828332c8998de024b4f373a6535b389b35d3c6f6d9e2e6bc0b5a8dd4123c330e72d05a04f2b0cb12f6b16290c98e1b8510d467348b4f1490c4904e60b42bb169604e8b94cb722e39b2c5241476352c148f75756a6ea4424c7988d93e69141ca3bb6a49e1ce66e35b21ce89ba910f342ee3b4ddd59882b9f2c9f952941a739a32d66d9e29200810bff39a67f5a8c09d47fffdd569d64c41856ea9dd15014f19ad4b9188f0b (by decide +kernel))))))
    (s 123 (s 101 (k 8 9 14 0x290a2dee5db2590bdabdaef6fd3a5ab15dac2f36669854a366179ed5625e078acd24c34c2a51b30ae2b4b12c53179874d1e8a538d882b21b1786588cbd2b574a6cf32148ac2b4664362f148a4aba1aa95857a5c0d5697a8686ce43244f0aaaaddc615b56d62a078844540f71bad11e570945c615acd44d9699a3cdbed156d592da53be8f81a26cf4694e4694d7188cbdc68ff587b139a26aba585166744e2b1c615de6c936ed156d5aa9b1129b68603d1a3385cbdcf7b65bc9f6846e9a3dd307a3cd9c8a551b43dac2bbcf2df763ecb35a3cab6ad54d9a3d2c8669c234e105ee4ce6e25c985fa2070ac417b552c5f843b5f8b415b5033b5c24ad54c8d417a2dfa8ac7690f460375abc04ad74ba699af3b2fc9002e16bd2b0ae4783acc084d64499b326e7352f6c8d346071dba78196614af6b8ac0686d001b72b718ad36f0dd36ed65623553622e28807a321ed3 (by decide +kernel))
    (s 100 (k 8 8 13 0xa913ed221c06f0a95a65286bf9f535d234c07a38182d22866fba3663360b99a6de0facc11260f36764cf9eaaa6465ff423e582dace6aa4eb2cbf0f904d080df16b002e64a19b3127aa94d9853662383eab26649f3f3399d1c0fd28a568d9297c8dd1c0c06ca0739a7368b4abc80d6b11fed0384d8501b8f12e06a808c18e16d0a60356b2b2561a57b5c5603413b46c01e6401b709a034db9f34480f2b71e6546c0e52ca25c19e65c66ceeb64edf1780d1ef547c26649b2020f724e51f3006cc464a2cf2a4a8e0e8903f2f46eb46066cf4643 (by decide +kernel))
    (s 97 (k 8 9 15 0x2ce8f503cc8a72af102e6412e16eb142ef4c6ebf2f4f036594d5f75b29276b71b2516c8931e6c9a1a3c467e2ab249f3a4a16230da2782e0dd68f91551d0d2b82c06b021a4cea8ecdee75080d120c34ede85b6769d2d59d70b5a90f61ae5e400d4655fa56b81e53474a35be2cbcadd2b4264e67b8d334d96b4742b62bd92d217a5c2d00ec150afea0cdab518976925b3414fd3c40cd868febad04cc734b65cd24b6cdc995b1374932ebd08ced3e414f483325a9942649e3c4b5a64cd2d8693e72f34c3586b939a6260b506833265d62b746a381856593da0789d2852d5a8cd2d5d5693e72e0b5898ad86f997a735856020785d9748904a9467f9d2c5608560969fd094a9f1f3c7c8d82da99cd3a1270b65f5e2160ceeb46895234cebc80220360869bb709b234b59a8dc36e9745e56893a47cbaceb79bd52b5d09ed775b8f1a3b0d4231673605164a0b44a863358b94a37d2a2c7998da5e2d2f333c5e28c19d6416a534a19be6ffe0b6a9a1331af97a68a334a0745b8c2bbc83725a2ed6d5ee06b157ca87cd172079e27cd94070cc5632f4a3e46d0f301a45cf9b2ed00f2bf9a879cd3a6cef36c8931e71b4f9dd6e909af5e8b01c34e8992331b2ba5ed61588ff3f785225128ccbf0a46b2aecf4cd1ee1ab9ac9699c7eb1ad0ba5748d15f14f3235658978b46933f59289657cac9e991ad0bb4ef78a5d705b562b15f09028ea77ca3133a7f96634466b07556ad4745b26051d1baaa8c078f9e028eab7181d16635c634f4643 (by decide +kernel))
    (s 95 (k 8 8 14 0xc913d6f4bd9227aded581c921b65406b5fab5e04448588ed6adefdcd2859a407b5b2e21b6c6a9eabbae120c9e85c8c465358f1202120f794ddf45e5377a50f3aafd285ed64ced344950357922314b577dd113b652b6a827e96aaad6f34966a9a17e96a8180c959bbe497e850cf5aae94666230cbe7eb4ac54af74b17160a56d5ed715e2d781c964124d203464f91a16b92662346d50b260ed6af547b75ba1775f295e5993c690b6af6b21b4dc0076539a2b54d182ddd2b580dc62a2ab5a9d1b2ec551d1996d5180dd5a8c942cc6a801c8c4769fbe1469a9f19023acdb7acc96e9fac11a6034af0b (by decide +kernel))
    (k 8 9 14 0x12bb4c7648d1969d029be646a8d69da52bd4abf5ca02c19bed4495675e48901e0e072b77e56de4b4a050de890815f27586a55a9fcb470321d2a57a88f69d685fa215291be001c0e2b2cb2bf39575a433e72a8a260bdd64335a343af2da8185649751c9151f8069e275fa7cb81e8c9992d90199cf9d8b13c64b6fd695a8e46a9d2fccb916940ad5aa2f123ccfac806e94a3166159aa22dfd62f2afd40f161507344328a73166158339cc8d166549580f07393af4a8f95a9e2e9c52bc180cc6a891aa31f2d2d69c2f1147d2b328c5005833263a68710a6cb64fd56469816c9fac469a57830ae06d3459e4aa00668b3cb2b71e24a4aa38664b27cac46ab496bd780021992f260f29f3de9936f3307010ce8b85f6e9dd5647b299a5c24df4e0d35ca30371a132545448c461590f0b0ced31713d4e87d279887e38701e881caed4aed30d6f4244c965724a94fc91bd8e6d2c4c93614f76f1e0957594ac19b25893274c4bd2b7993c1c0c2b3506e2a45edf4a9583c4bedee601f3b595e09e2dd6a57038aed61862b862b2bdaf1a553c9f88d7a0474bc419d2f958f0c8d6a3dad0b250af4a153b50b950a857f4e953215d9351a678bcb1491293659a957c5b5c0c87eaa70075c0817f2b1f4c2563c53ace9924c520cd4ed3568a6a8f0655824e817e38701c0d94012bf3a58390fe950ac9a8c36b5701c96015f964b8c8c4643c2dab (by decide +kernel))))))
    (s 93 (s 129 (s 95 (k 8 8 14 0x6ad1e0123458ad8c1cbfe92bd9b590275902517625397daf479f5a56b5ca455299883ebb9ad9423ace8458a99ffb8ae933a02db267ba0ffffbb8d3a64cc4f10e9f7b1716b5a8d951409525dcdf53a674a30516fa4c725996ca749e42c570ac40d96e790b15b3394d97e2a8f9582c5efffa5f1683f355a75a0d19daf79bad0adae3a6275b133e6d34af02509535a295c5d131037285763f9e9bf755a74f0603e1a4c7c85269a99675a839166ca8b539e214e6a4b42c14ce04440993d189ce68cb0cb250aff7a5d9274f13ac0723 (by decide +kernel))
    (s 90 (k 8 9 16 0x59b8393cdf922cea68973a233c145e2d8c1457fb99ce80ba54286e14458ed3a7de60a8150b6ad46891d2e7b09df574fb5c94eac68f982cf71483289a9b64b3fd44599644d462946e7c05ca0551995b331a2946e7ce66cacac4a31491e65db31277b681a48ba8ce9e335c2e5e8837221a31e0c064b05c1bf250f82e2b6cba2c54c1160b5c6a9c7343e242f17072707e34a30480c16de48bb198e16c932608b26689512df5456ff765a09825400318170cc10205a04f2b05a734e99cda669e735c60b409d1639c0030ad46d919d1275c2b6ad4b6c99c1be28500516390045ba568b368b450a6880f2be555ae72af8114bb3effbc99e645c952d4699f6277bfeb8c0b0af1538144af8a9dc2800198adaed81eb81516830506e2a1545a6542ad2ac8b6ae462aa7e9f478d5a56b8a813c499a65094e05a6494c99570cd12b402e6340b45b65f44a64cabcac56a12cd7af4580d9a01a64999485230add23475fef0a0c8d216d59b3 (by decide +kernel))
    (s 130 (k 8 8 12 0x24d66e5b58f5a65b56bb1f995ae6cc098367b56295a7d60fde0c9639bcd9333400354ed5b1645b643bca5ab53a522e9ec52996f67a54f34a62979a691264c63ec36294a6cce86b129e6714e64386cc0999169c29b762324a589aba2e098295df3f59299e4bc6847745d2c94c63953eb24b828936ad8b1678a24c57cc963fdf0c5a8f97964f42c5265c8cd80358fb0fb3794ad379ad7b1e4580cab (by decide +kernel))
    (k 8 9 14 0x568ad33bcdce0578c9d2819a530472b5a9d97b0a8cc066964856a5853f9b2c538046e096742b4ee6a43f4a01c8e4b1cfdee76c98c1b4ce9ba6d582396ac06393480d4e4a8391b16c9a3d28b6e5f479a72ffa4ad6b65beac43e6693afcb598b5856a39ca2dca02da8081951a4d94e9f4029a325d16882c40a68a570a65695a96881156b506d065b3cae169355b3499614dd3f58281577c11cc56cce4b0180d526cd86f93e40bd89a1197a17b17422737c9d72605ea414c32678641980e46d95bc16c957d98b585ea37499067193d398ad0a615c8db30b8b5019614cb699fe24b018660bd00cad36a227cb13282bc9056a58b3c1a25b29582ca5a8241e66942e466c6cb52280083fbea65ac429fae15011353852afb64d9a59d6a58b1263cea6a8d121d7226b46c3e6cb6de690488c81e6cd0b31a244da74ef682fd6cbe41269b4e9db39a748fffc48c06a36ca5e2bcbccceb8ff7c5b39a6cf247f7d5199af1913051202892d9cd2d6a3064ff272d1e52c5893e5e522674edb867c95c8546715cd00c16212df7e47c76b1e4b258fedd263c72336197ea3bf3a02adec43e6d90cc2956e528209d130da0de86577b528339cd6b86419d672fa1c563dda491fdb2d4e09e27964b32cc60381a5353865ba714c60391e0cab (by decide +kernel)))))
    (s 132 (k 8 9 14 0x3546e6b2ce0e6a808635d148e8b35b5f633591ab586d22e1b4296b51e28540cd245c73e71ab2d4bc1d292d5620c1240166f2922f29ba91eacdabadb80af81caa79221b5e35ca42900268f04af3581916d5f8e142fc5c057b67cb90f9753f5c16831a6039cb25c6ea15e2da7e787c6ad02b13691cd303f2d160e0ddd215aa788b7a0d55f2431e2b096d573a0a0d0336ae769d57734d9fd005361aac9adc6a354a83a52669d2c0f982c0acfc9d2a3a2d55d603a8f304c1c82b30af1caf15e1c7eaa7418d3e2cd65bb8c3da42f40f9c0d590df28743e0bdce29566a8396ebd135643c543c16acdb22a57873750adf3e441b641b90f48b04900a7caeb54c29358a95fca431adab519a9a50f0aa26a91e733669af32ceb448702b1c0409fb64baeacca2adabc53bd06837c1a0c0723 (by decide +kernel))
    (s 135 (k 8 9 16 0x96c05244e28b34490e46ab64ea42dfc66a6ae4debe28ed2015c8d0689a23501039568b0344c9fc5a7c40d72430aed24b6381a55e335012341ab3751be95420919af8f728a471afc0ed2017baa97239668993baa9f6335f1ab36ae103da6d0c321ce14082b7576f24060f2005a9106937ef3490d4fc5c8d41a030c8d21bf10730db234068345a4abcdab1ad9415a9460ad49c051a665a264161a486c943e28b334d173221a733da41f42eb434c2b1da414b46eba375d6b34a8dd686c1325b959cdfbc8fe4b5d8d4c28c689f252bd1ab3ad0603919a641a5542b4e734ab0374f3017a8f17ee64758d3f1833a4a9dd50ed4a79192d5bdf2a33e6b932f1162dec34e8a781be52b8571a56db2a2e642cce6b5790872374ae459e303f185669020541785226a0a1666b0361be46a21a96e33583b529cd7c98315e59aa25ab0516c3551166b0ac598255eacde178367871ab8182e2d6a773f21af50bfc9be4c22c562ceb3e42ad32743205e0f242b6ae06c4c29c28d34d16e3403ccf93050e191a6d2d7e2d68007e4b6759f235f2694e527b4abf25c0bc056690bd4f1664a55a24d21c320116bd5356ae2b81853caf15396314abf8ad4e4999c7224a9a94539f332d2c368053aa40f23b6e6942e612983349a64e12683365e937f4f70f95bf53236acc0b3e48720615fd64a0d9fe14f8be5ee4cf14031660910fba9c162f01956081d32675a297036182c5d0817daa90fff78cc0e739f2026b9523551a2c5fe5d25d26580c5986d53a27c4500cabd9a640b4081b80d182f295a6a5a3592add7619bbcc2b81ced123f73e29c101c1634d2b (by decide +kernel))
    (k 8 6 9 0xf4d9e13629cb6a20cccbb097f2a1e0f7543a33758280a3758225c8b3722b4dba92daa6750cccb1a60351aea2cccf73aaa2a2469a59910c2b2523fae9f9932c69a0f8b (by decide +kernel)))))
    (s 90 (s 129 (s 88 (k 8 8 15 0x51af4166b78adcd1c0b5bf2669ee68fc515c331da43f05ba5b102d8aeeb85d6f15a3c5b6ddc356201b14ecc4859b2836353d8f4ab92cf295c339c62518d6992ad1b57db4f9adc76f538a475bb8d9a775d2c9f88d6d5c168b6d5c6898c16dd74a05a3da629127af7916779b2c768e619dae8d0b4565a6f65a16d32663b62f95b8cb3a53a685e2a2d40323eb9453edbaf190d5a170590dda7b5a2199a0902b6c91735b2dab59a63468c9eb4b7e98d56a28c962474f59f2669ae6f2a7a114e484849a1639939331522e09178670a0986fa00b018aa3a3dae2b59a61568170a67075b82d8ac0b866993ae15830bace2b46a5f93 (by decide +kernel))
    (s 128 (k 8 9 15 0x2972a154197da2a5a99e7698faac79a2dedbab74ea9a9c268a0fda73354ad3eb683cd0b4412e7ed20f89d305ce878e1467cd92d5ddd415ec902ed51827d4168301b2a6da2d16ca120c0703728eb6bd18668f57d64b3e0b6498d0f29d66b3eceb31cc19a73956ac5682dda216a76553a0066cbb5430daa5b4c5b8e299250969fac338d0f11e76904d0ebb71ced4cbe7762c1ac36d9c1496136d304e7ed5b6ebb50eab95749934493a169a264fd9b2f4b3031156989124d864e3982dde4cfa2cf8f2ab4e60b9c45066ca0de8127ef62d4619aed45a6d06e07a28301b64dbe3e4c5769ed6e345baac7fd76dd1e157ed31cc4b6ac49e3b41ef54d9448f28473aaaeda259f1e04d8e6136ab4e60b07c2ed3c1a1b72b3a62366e315128ee291e62ae36aecb24a9e0a03da156a6c957d68050582a8f269cc976bcbdb74e4af97da216d9a6e0c6a82e4b39ac9d72f6a8663 (by decide +kernel))
    (k 8 9 16 0x6963f56c4f334b534ae9b5ceb4df2d7be5afb18968bd7d77d93b2de53a5c56534551b4e384a6d72d36d8f6ae36cb54ac36b5d16a6a8e52e5ed3ad75b63bcafe69d1cfda8ac19be776d764e0c6cae491e76a0ce398104b84acd3a53a2e0ec27309b590af4bc5b944da8cc569b0c9e802745ea8116ba2d35026259ac72a93b9ae969b4bfe6a6a5fb467a009d1765d0e14d68f71b853bee3e25c29521f0b2ad4ca491566cc5394830674aa743e97c9b24e9890745a397a315a2ed28f71b4564829d6c46ccf279aa705b2e86571a8cd28c130aa502faccb450f6be4f074a05dc6d30668b408cad58968a122a0d9eab529e879315ca55ba70db059d72b159a58b41d1624e528b4094734d8c4b84a770232c97626adc5176580f66b562d8ebe69a9a57dca342e376194f85e282c33b445caf4217b58e5753e8e8b95e8f26b4e52b5c869d7ca6aec9d0b4d0b2612a1fef6ad143a2a1e4c4104d684a87fae0b8553dd6e1702e154f55a05c1364e85a78fd7e4e530a4dfc841b9e32f72ae969ed30660be5ed2e94ccd74099a96f9acfc9303bd5f0b8337492f549332d1669e680ec6d589663 (by decide +kernel))))
    (k 8 9 14 0x64eb27486a97e590df2b5d380e46e9cc9a2a00fa7da68a02cfb97167910d6998a4481cabd1b5703254efab14ed245e55e98931bc869de013bb0f549740d634d72c774c9c06b92afd666caf31adabbcc8539d364481b8d7a59180e0b91a4b0dcf68de34426ecf49c68328b258af69a0f95af8500e5b80daa41b712a5b9f95ba586d93961b5c6833cc902d8f95c6d58d66bf35066ad59a48b050506603d5cbe1201072a9961b5635c8d1689968ad81e2a5b9637b2d73f18182a5d8f1411565d94afa541b13c5015f150365b479af0b15a9603d1f93846bc8d0be07e780248d7f3cd46bc0f6a92898afa4485634d0664dd6928d0364334abeb1a68382d964f6112443549e2e064a34835491780578287c561960879ac0c29ccd0191e1b426b8c36d9f249971fd64435ed6d59a5d6d9f4334a6647b403a5701b649c7d6d78d7ab0356864baff6e9f0b54a6ba20ad1217857cbca91275a0c699b3cc8deb91a6eb46ba0d91b435dcb1ae9936f1aee3cac94976b0af546f09b67e2da80feb1a683e59a04c9f6807ca35b57e4d8b (by decide +kernel)))
    (s 129 (s 87 (k 8 9 15 0xc9d76f09d2c1620996124cc5416d9b130503d9264eebda6e5a26be4c73278ab97b4f6b94e1f6961924cfc8a5d660b6885b559da793a382ddaec9dafb58166354f42da31b279afd7e4d2b14e523e485da6c4c88a985da7b5a0c06e903c0fe5c140f05ead0da67b4cb82d53f0629aa2536f82d173925cfabdc50f698931ae528ad901e1c15285343b199374d115e0733fd2a7d28370a01e0fd3636ae14683264464d607ee7401d2614064b358af17b5c171b63680d1cefa5d5ad7cc8579a8cb9c075982ee71ac1992b1253b792a33c195c264ba1ed35ae120b6ce858ad9eabd2259337499e4a87c1fa6c6d5d252f7201a1b6fffa5de69d6c4d0e2afdcd274d6b01a3546477facac9ee48301b2d66f695ad0bdae0bf4d8b48b382021e599a10b6cb9133948e4049e350cc94495484cce9747b5ed345aa7a2d8c13752bb452dcb0504ed2c42c336ce1702666d94191304a960395da557dcde7698b371b25c28c9d06655ed7e4cc6a9da19e814d54ed1d9d170b638583ccf85b1ed0070b67b49519f61ab2582d1698da68582d123222e7ed3267b92bdaf255a2da85c171b64f0639b96d3dac195da4b322e79c3d816e2479da7433ce1c4866ad369817e4c8b (by decide +kernel))
    (k 8 8 14 0x114c1a4dbef7562d737d65680b689a6df226db2d6a8ba19a7c8695bcd9a244ba0c06496bfc8694bf696a81b375a2943dab34ad42dc250c72cb23019b306854d9a36e03f26a32afd5d995aa03252259a87ed11f75a9356081c954b4503b5629b1a4c15a33ba262b14dc6986a92c92a5917e4e1512036a25054b256afc9c2a24066ceab0ce8ba31b67d0006cc8681f6895ab1c81cd9f932accbc552f226d4dbe4f4f4bc56f9736e6592f4dbab7425acc4d679f5d3ea8c9a2f93f5b540b409ad1b3a1fa64fa2acd0eb2d527c2e178aed46cd468ad5e5ed6d90651746b59b332c062592a1da8964832e44ccf347064f7201a0fd50e15c0f95a97cae40952001c865b9415d1320162bb500e4b2572d4bf2783 (by decide +kernel)))
    (k 8 7 12 0x4af983e6400d7c182d8cc9e64166e446782e0fcfca095e7099d9ba0ec60355e55e7105741a0a0c0665d2a0d4003b1ed6d5d2b5f23596ad18f5234027a91a6ad06070488685b5c7534b6e7333811062a2a1422c164f32b00349a35b57b5c16090482d8c074a67c0b1b5f93 (by decide +kernel)))))))))))
    (s 104 (s 102 (s 118 (k 8 9 15 0x1994564c522cc31238705a387126bcef95826bcc68580cd70f07ae4b9e2f1eb96ac12a38f905ccebf57bfd4d62b7bd4b957bdabf2d9514a33b5e0e9782f0789a3a26783354bd63b40f4ac1c56038198d4bd164ff1f12a99f0f23c5c1c335f3c1dab0e89ba0254b57c351aa8b7e3e113da8cf34e0e46496ae19d68b873499e77a2b560e46899f8b834ae14cf34c1d4b06f5ccd5177824ca47c3f2e1552f5e5f1469aa33cd225ae60675b29a4c72ad515e0d1267e0abd56d6d33dab12cd2cc3498d932382f860341d292c16081fb3231553f0c4b7cd112a5ec78af4b1c59e0d72a0ab74c9c8b8042f8873f025ae55ba8040705fd6094bf8878b932db224f5ce753f5daf831a268fc42580e0739fa16f87ece00eff50352c16cb1cc4e517ebc590631678304b970551e2c741232af26d308b5f24f5c91039f812c12f5036af0b45839aa96941747809572f291837556bceb44952244b43a34789ed5bcd53e951f05f0f6b (by decide +kernel))
    (s 121 (k 8 8 12 0x2287527cc16dcd50e6843d76aa54b266db555ab6e0a89e0b5ae6b45b86b072e62b076ad550edc1582fab5524b7351a8c5cc9705cd66334a1c72b7fa98dafc6e8c8184d71aa24d16cb21b2a288935ad0832e149a91bb920c4e634ef108b50931dae7b2c5595af41b2c0cc78ce0b019ac1fea1507d28668f12e08a88384be406f53aa0546ea229d1643bac06ddedcc71a3c8654419640f27a56345b6d93c9519b8e0b02dd4f6d1ec42780dca4221dd60a82bd1a3d884b5ca284e321a0c938c952502d6bd593d0bc4eb5645174e1892d0705b57c3 (by decide +kernel))
    (s 94 (k 8 9 16 0x2cfacd7eb0152272cf8fab9a31e25d7ab4389fb3e319b0e13e26b154b92e029e6d22557562704e37f1b0cd6f1eebde21ed4a71933d488988f1335c58cf1e17eb8a45fc457c54e7d4a3849de87c719dd7c3a2dd274334160f02c832d0dead52b7fac1e05a831c96891cc69f10f05b8c46bb70f0ca0c141519c0c929405466430580cdd554bc1daade740ae38105bd6194399f82af09b193a92c12f5896197a3bc55328702dc643456f464f42c32e731793ab667c6241c17c3fca813e032b2a0d122c12c2c143c0f07aa87c277b8418270bfcc0c86aa2b4cc88bdd47162d2498166cb25a0e0bf18670f541912c821e835b985e8ff2a04f31aa3cf03870b87e74727a93193e8bc78384ef80e0873b7544733478f580dd5ea31f8c9363f93d0f15b25d20f8705e3301aa78eca475282440e67a92305ad623c533a3e40951b0c1207f100e0629abf17ab33b28855c3853658488fab61c2611449e1d5224197005b2448c31180c1327bf7a5ca726ade96cbdd1d609abc33ec6e0968b021b260b01f0d06bb78bb1295efd0b5c0b4956ada58e68cc864b548d45520035251baf1254aba9b2dffea8f4e4d48aa1912c800ccb9543b700eeac780a592f07af0785c8f52ebd5395659abc6689c143e115724c08cb8489e101c107ab218e4afcd231a2c80afd40059ae4abc2ef2f453b90063a0c67831553e2f9600ce0af72a618385fe43bbd7790ee040943c018f19c0c19a2ce33878ae00f07c60382d2b (by decide +kernel))
    (k 8 9 15 0x1cb4eb4372084f8bd799f144f7913893ca61b264f702701fa8cd03ff24f3212e322325a2f8683460901df8294725cd6b14d5fd4001788efc105c2669a6e032eacb998e94efa5c18e7c32d1643c632833be9507965cd878a243bfd106a70b4126b4a9fd665e2d2229f88074a6b78b7af0b81ce40bc1c861fe355dbb1dd70b1182609122704909a6a96668cd76d76a249f3b70e420a862775f1e8ead123829f2684f05b8ed5effcf8e06035503857cbc950f83448f0407448111d12a6c354b64a9ad6c96382608068311b6d16edb4830c097953f140f0b91a974abb466a1eab75e9566582ddd0f05d0deae0b535a12e977e6330609aad0f4a59aa2a32dd7b836e6094381e329dcf2028623448803e3382c0bb533f12678bc96e1603ccc2f80199e26b0c1a3996a40785e0ed40feb15c39f78130b7ae13039006782c73f58b47319e65347f135b0cb983479cb571e60810cb7a1ce001e178ce07a913b640aa8cb69baba5e1f0da877fac2c59c355e0fb2fb70ec385ceef95187785027877ac2e07ea272c80e0b52d2b (by decide +kernel)))))
    (s 117 (s 100 (k 8 9 16 0x30d4a03e2a11e4400e2b2cf079aa44ac8b554bd540705da81c46e13a6e9c5202db203c5e3b6c89569c17992c8b322cc74702d54ce7913f0c4cf3c89346e959330784574702659e4ed7c9e1d1e2b6284e6792e52073c831780c465444e662f654180f874321daa20dc0fb5a549ea433906afd4c4dee9550619c09d0d54193c121cd6498bcce0a970264286e5aa49355e4f9a1ada1c0cce7946ff4250a20c7f37d519813c9aa46ae2b55e4c1ecb05b40c7c0860394d1c042f900e1c2811551865478acd6b5704634adebec81ecf5a45060340fc20bf59bd5343e04455faa0828522c99f64a9d9038ed7bdcb42719422d00f472a016d515b6d81d9a182c51a5ea06038cd08db1deaa8b22c36d1e0a03e190fc669206911a43bafb2ea0381babab56f515e8f162fc522d2f052fe147026899211b4321c2925494772e5347ccf0d2b7afd66f9c90a1a248e45f0f1973 (by decide +kernel))
    (s 121 (k 8 9 16 0x2a552076e71340988da3e03cd95c6d86d76e2555ba3e558b22e13450963d1f0307158607e005c96438489723ee8cf2a4005ba800a8dcb22cc8b82db9436af19a65f2c00afc02b2e66b57c033ca98a546e639107350bd108bec0916c598207e125c1605e65b9ca5cc09c6478c5d455f09e3d178d5f37d2b1e8b819cd84dd009aef6f508e133e8b02c97b5dde6e93128c722309d405e2e2c93d2a2c8b21b8f974f6e1ac1cb9a251303058017191cd775004e33ca862e888b218e57681e25d1806301c6649a4c46744e2c58577935002cd088645c17e3ada85f4f11a0cf94b6b8e1b170942155195ef963a012c5357a10081b4d12e29aac722742c520382cc7cbc34f55abd0b4f62c161c24b55a3f95080317e3c68a954f44c7957be7bb8b24892c342c330780dc6437c89e0b8cde878061b9c86dcdab (by decide +kernel))
    (k 8 9 16 0x12b028e14cae109040f39aa100bcf15c29a884224a0cd607e331c17197067020347c58bf1e16293ae9ca62ac738c98c7688a1b4386e344d77f5689eaf5f454355c2f44c5f8c877963a013e1eac1f666bc0d562b9521bd5836e63933de4e9862bc4e714f8c8b21e227e0e742e3378f15840cc554f801315aae16c5ea586a8abf7249f3f1916ab8586dbee493ac92e3e190e8b47ce0c54a9c159ba8b3fe0e4f04d97fc6c5aa92436892b9c16f58edeca37c10344c41715822ceca8c0258e54f818f31af5c0f0b05f5c2d409f88129257c7836e66358f042681fc35530bdc0b46caa7c013519b17258ed10a9e1b8c52675492fd545263f675cd06b10f37ad97b2c46354b51b8198be08977d962f675cf068658b5186706b8c0b14d17e32180dabc52e4ab73060b044a8e67838305a0b7dc9200cba398e0b19b82aa09cfe1b9817999533e8ef40325c199f57c3d19c0985e3479bf012da3bd00ccf059ad66f47338e7cb0f0265ce06f97382649aa234bf199e944a019e570e6525d49e0cf85fa89f001128004fc17325ba806782e8645fe7f27ddce84f4fd592eaa334398370234b31fac1e09eb31b35df26313cd699cf2e3c1b736ad2b (by decide +kernel))))
    (s 100 (s 99 (k 8 8 13 0x93caf5ee80bf962ba30e09171f2341d70af799fb3a18110130581110fcb81ea6a8090f021a0c18be14c11779638178a3c832321a17ea097a01751aad5a72c99f2b9f23cf5781172c7e0434188e16ceb963d5ef5aaa022f1c289d8e45d9e1813367abd4675cd11de54d5f014cb254ead8708b780477511916ea67b9f87b5daf0bbc12398af075c0fb327e05378ea311a335dbf8919d683c5a3ca5eb900a0422e1e8366b93bf5787b58d3 (by decide +kernel))
    (s 120 (k 8 7 11 0x39a089b72c81361ea787d9d1078231ea967878d49199a4dbc7d0dcb54aa44eb5cdfeb43616386cfb59338573c668e680170813b1c56a37bba33c9cfb97af3367d0cb2b5dc2e5eba06355c9bb5c57807ab52e1e90f264d62361ae76b8643 (by decide +kernel))
    (k 8 9 16 0xdc8295bb0556f72d940f738374454c60ae95ac09d0c066952d96cecb23c7992670c8848bc687a9681532d075ee647968d17a167e5f6f1cc58ed5f8c070355b3f803ae7c30d079b40e390123862b4cc9d8ea5a292a9f34eac94ebb522e398a3ac0e9952dc679a3b80398c125bedc10768244d32a5b8f96c709178e4685e28287993d353be48f7a39699d561912964cf158e1943d96280bbcb0c068345bccdf27b8d5266638c8ada542e6b61e27a806954d687c644bcd13322d16102d944ba0c07b588c86caaa05c6b9b7e2d140937ba40bd81cbb7338204d2ba18e68e677da39bac098d3f2e5367068e9588c1839de4933fa8138533d28d76ae07ea33409d2dd78635635d07e5a2d0b39e4ce9588fd4c3547313a42241cce0ade8404e861b752844a760d303e2c176ee4d469b1ade0b842cd3034ac16a37bce9d649d55ad94698134ca97f0d5a0c071582b1e82668e5961d8d54c52a0f210c3918ed43ed607aa87a6569e20743e2152489315b2cd3e186830190deb3480dca82c41a7d60bdafb3e7ea88e46ed78d1c8bc6efda419276a0b94b87af03348f8201b477a02634cd99332cadecbe487badd3e97af55dbca7aba1aded97bdb234e156bb9c0b023520c0715dae66ef504cd9596efa2e32d477b262fba7180e1f3c8d068960834fc5a50261d2b5e2106e3dac87c3 (by decide +kernel))))
    (s 118 (s 99 (k 8 8 14 0xf3c2eff533a5f4761ac366ba2c1ce458edd43971e39f123ece8ceb81a8de3fb323e10e1e1305c351825cf90737c49c8b35f3e1f5323819d6835499c2b125a94ede4685c46a9e8b11ab5fd78976ea30f05c7c8d1035ce2e8338560d53c355e3d53c3d14322f0b05a15b9a1ee40bbd6caf523e1caa77ab3e8cd9aae217b8d52734cb91a6d0bd55c7a99186dd3ec675fae95155e67c170f6b (by decide +kernel))
    (s 123 (k 8 8 13 0xf9a2462b04088b07d9267a99eb9c185755e299c2b1409759a94dde67595f59a91655c67688898144b77c5625bad2bde6f84389714d592642e49814a32489328d285b67b2d5a0e57c200af9365f290916a41c56032526728e6880b0af6b82f1794abc59be33a312e32050592caf11d6cd33ad124bb505b8c722467c148c2b3664a146c44fd62b48b0cba54fe384c3567b49885cd68bf0d942ed9319162cf06b94da75a6df2d369f744ba5ab32d36a16a32af321b62bd1cc8064b6428e0692a1306ef5f58cda39822e068377498de6bd6d590da3b2e966aa3cc803a32cd98970b40e2aa7040625827894ee97a01fd70b25f021730a785b4d4df000c8b82f0b (by decide +kernel))
    (k 8 9 15 0xe52ac67a6d1260b54b4a94911b2cbca548d914d1b89e1b51b9d58c669823e0bc48d7dd35de199ad170301ca9a9a873310351aca2cfc8cb5545360960b4099158c1839291705f178a8955f2d5407634ad192d7cf9c886af4d46e943a500dd395dd885c48d7c72307cf0a979970a9403254bf466b4079cbfe4b43c5aa5f8b0ae06f92542f435c8ffc95e9fd12e88198c9644e4c40c182c2b22e57cfb3f8550a00e8eab456ab355f2f8b8502256a5cad9d2b1427a7a2d93f806641dacf8ae8927abe331b57839cc1e0917cf419260eaaa912f7204f8b95d19b395aa8531c1c56c1fcf00a5c132c87cc37c59ac56897033661582b5e6a990e70741b67cd72a6afd6e907e5d2d8607783a9e8360ed582d7c082c071582e5f8896e8f155bca6cfe5c8e15058820190d5bd96ce0c16033db947621754ad6ca9c4209723fad9699c08150dc86da52a46b592d1d53c5c2d33a56259a90f6d23cc39d87588638ae07b931a749025cada639da7db92e730e60481a97e9c3828b7b1fa64e55b8deaf0b6c49312c959b8940dab34da74b65939972a046ab19b3c2deb (by decide +kernel))))
    (s 99 (k 8 9 15 0x869d428e4ab41e5b1e97cf7bdd409e5a3c2cb23dbf204ff20a85c09d0d550780e2ad5e049e7790e131053362ed255e7e3030b219166b66ba8ce39b39579db9c2a3adb6bdf37f96c3ccbde1ddb263ec813c9b6721e1629753ae0e5973f833a0f526706c787043c2c8b91ca74f2953c299fcbc18e653437ae0ef919be2864368ea7ada24f34cba3f97899f4704f8c466322d2b54d88cb1f80133c8976ef09de54ead124773f0eeb7533f42e429ba9de54ead8f03042a9540b780430cadee77daa0380421637cd8f1c6d15b4ccc0101f1aa90d39b2c00a6c5bad2c1010d45b90dc7390238d0227363c858dd77240e9c80582fc6230c91d52ca2dc86e3e1917b58289ec714916bb44e1b4b3a362e6f01a84aaa096933cb11a3a1873b38ed2a6563ee70b12c2872c7e155bedc3e6f86570ba1d9c39bd719a0634c6cd704f114913aaece0b606592a6c795814784cf7a631645be58a0b8959f15ebd3a381ee4a9e16db78604cd489b68a853d09684e115a158a48baadd6c1ec073f19b3 (by decide +kernel))
    (s 119 (k 8 9 15 0x230be7b1c048da81b29881231f6e879304fb5aad0d7302c645a3e7fab01196529eb0af583fa9159c472910038acb2ab67a002cb04ae473672a623618a9308b21a976b37d0bc950e5efb2fcb014a4b430279353255e58021ee4abe65eb91ca7cf7bd2b95809409809547026ab47904394b1e42c6458ada3b10a4d6953f2c022d49ba588f32224253d779f5004be5f2401108ecf43857a4ac09c2d1fcb67f280a1d8c86a5e16eb40f850167b07ce161dc0ace392afe788b3a561e1ddeb8486a5b73dc89d0895ea0717d28846c317046c01f732311a3edf4a4fb027dad0b4c9531ef50321827849f6087b221b188c958fdadb98258f3daab35b1e9983cdef5bac1d8f557afcbbca9e23b1aae0b0add57cb7bf825659dcb16bdd2a564f2cd8db980f17d6c6c7aed33c72476e58c46eabb52ab93465e64458deb91e16d5c2d9cabee529eb94bd0572b03c800835ac5c2d9c3bbd7794ac580fb4c6c1331bd425c0b19528604f7367b1fe97adabc2f17b259e0d58965494d901d725413b0cb2f427a9e1de06965e84b2a013ecb5785d8db99b3 (by decide +kernel))
    (s 120 (k 8 8 14 0x21c2f5c2e2e12390210c3debf2d66e1ff9e2e52c0f2eae35a616ab4c20735dac1d050fd6fd69eb35498e5ebb564c3329da894b37004c56bb761b358910f0bf2f3249aabde72b429cb775ae6f9c8e72f21ba9176e6c349ba7bd16d46e7422e04e5251f7e11721e162352f5287ea50f6e70427d4b023f5fc10789f399f526765f0c3219adf399cef82dd4c828d6e66c6f5e1703dca111db82763e25ef957a2cd8c09de44f6721e16a5c8cb2c7a0e7c3848a07fe409d0ff3c5c658e8a8c02f8588ec68e242b6e31e3277f9f866b0b44f7ab004f0b919b345bbd9d76d9e1207d87390f72ddd6b9ad183cb247eadd66b31ca4dba2e746c6dcf5513bc44df6321b0cb20791e13f58beae93211e1339b0c52ca0bd473f45db9cd63cc0b71f0f6b (by decide +kernel))
    (s 96 (s 97 (k 8 8 13 0x34f1c55af93a529cab34eabd49f6b8f55c2bd08dc260d595665ca5c681e4f523566b7fbeb714d335c85303a978cd295a5c2817256afd24ad5f8d470a05de846adf035870b70b6accb12c72c71cb1f2876d761db44c4980cd204c2d19503f1013a1ae66fa0c9fef35f091b84d1cbf37da744e67580d8b1cb9e41a7584a05ff3acc837fcc97f202095569be4af213a03e149729aac44beaff9d33840f02713d70b99ca81e04aaa66b4f566f5bd86113311cab508c2039d701a0734b0e53859d7299bf0f91bd763 (by decide +kernel))
    (k 8 9 15 0x5a81c95eb2594bd20f87b9ea9adc89735b67cac06ca0762dd787b59656f85cfe2c09d0b11a840715bd7d1f92c7b1f811a56a942ca038ed75caca9870aa4cec3ab86c70f8c462b6af2c956137a8878a2dc15a46705f0f6b02e56549989d6f9bfd6322589c060b820ac01debabf522b70f75a07c246eccff274df227eaff323b18732560058aa5715a44ecec713ee58e8403844fb590d4b0da27ee5eb844fe1838725ac73bec755ea624f12da6b91df2053e3654a58c0f5e3c321a1607440f2b5e9237563c57b923b1d4b951c81e9bbd58fb3678ad7227a96b5a2d9e40779c80e566f9501ad64b208e63253271e24e95c31ceae1c599512b2b8b192c8c86c342c471933a289d970f270a7d4c386ce9963d9c59826ab0cb2d8d73e312c26a804c8c860304d5e24135410e964ff0a70cb87a32d94afb2ef4c1c8d2b8683eca2f8c5be1c26c93dfea75e6bc6a0cb00970e29adc1957295bdef2552519ad7a32fb26b7c78312e478b8af5caf0e73899c59dcf4ab0104b5c957834ac0681e462f5e421f2aa7f252e116e2403c180d03c8c0c5a2fac8c4ff3d321c6512c06f5f6d94897f3a6e4b396389297834c87049eb11d8f0b64a0f1670a3266b63a37780f14ef952014d8fb93ee136ef3ac06c592ee66f90c311e2ca9062c1612ac55010dc7c3dadab (by decide +kernel)))
    (s 123 (k 8 9 14 0x65bbd0e47c4af14897890f0b54f9f542bd489f859b385f06799a74e3041704343e0b850a41cac102bdc12260f5e09d743bc99fc6e08785826af1264adf05a3c4b7a245f52b5a0e0f8acb207a843e33a93ac53e731a25d205b8d064395e4e021e16d5c260f9a79f52f5079d6a97192d13f0b3660335f107f25cfe04e87b4d22ef413965c6337c683219670bf241c7f923f8c8bece307f8f08d9aa56fd4994109d0b9570f467e04589c787a82d078eaf811a1eca57aad71e04659f66596a708ad9385afdde9dd2134190dc6fd19e5782c40af589659514af44190f0b6ae465983df267c1014668ee08b958292e04d5a0d52a93664cd18254b5715bcd700436764af126af0b4af26d551e89e49862c8b44964ebc884801398c0b5482c20859be44e089685c24c13322e4b238a716a908af1225450b14a0e0b92dd267a2dc502e8b153ae0b2362d9284834b54c39582758c8d0b05c699f2341c96436acd2f9103340aab2c95667363658e57b566582dbee8b7920ada8945692a0d19f2810b3050bc14072598e0b5cd5ee98af5545964335482c56cde20968b4670cde6b45a27a846658170c122c759bc5058b3c9b8a2342f168fc502c99917f358f4b05a2c7caf1257b1d0b24dd620f8af483733e27120dab21b8f6b (by decide +kernel))
    (s 93 (s 97 (k 8 7 10 0x4545026944b496813b3f801a2812cfc582df007e2c5b0d7c8d8b5ce96664e6584d9be0e01960f379d38b14cde75e523b1bd6694bfb3d96afd3e312f927c9a9005e1520eed589d79004e099a48f2ae32748b2dd4e74fb32312ec623 (by decide +kernel))
    (s 94 (k 8 9 12 0x45b3a2ab74551a578d9f554e95a13d3c16dff1c9383315acfc9f15238f09598c7203ce4b8e2a5d1315cca9724c554b4bb1e282b3fcae345b18aa900f1c8c86aa395391f001fc6aa473da8b35e0dd48bbad96cb008ea3654180ec60945325663b51429a2cd6a315323ac320aa4c072362e3294223afc9ea92d148ee31db87120521b8c48fe30192a9e9501960d67f060920e3255223f8e461904f8cce95a2e284d164bae449b16cb0b8c554e9354b0074cf6dd72233d4a4643b188d15026506012e36a37c0bdd86f1703057ba2af7b2d26f168086aabdd079e2132bdc47157317eaad2ad7bf9e238a6b55b3f89950603b182adf4b03a5e24610c96a1ed35ce68cbd5a0b75c2980c1ead5af3eb88378a6bb1c8e54cf252a12c18e7cf04f1480a60206ab634adeb (by decide +kernel))
    (k 8 9 13 0x4a4831e077da39b2fcf4caf7a0c378b01da67bad00992f14decb707d5c86f59adb0c792d25fa73ef523af9f637ae464b8a030799f5b380ed321592b8732f2c120331f2df3f7203026f5a578b292147757188dd440254b99f1ebe888743858ee618bf18cd9542e04e8f4a8402fe18ba1a751dc0e8b40ec5e21b68bc18aa9c008c8763750503f9cc7aacb6362d5267c5021071d875f188e46f9f399c1119ad1553f8f0e20019e8695916aa079160d69ad918252b83824eb81e409e4b03f1daa37a3b10246fb95e58014f274b7a118b3e4c11694762f5af58970b9900c5be6cff3deb81d8c399adcc887c882513a37a1b1413b18a6ce0b6ce95437a12c16fa56943dcb167b56ba5ef5c0c09ea4411f211689faf812192e713c5314f264381191745964b2018992bd39c930b2c3e489644e17af49a8cea139d304c0e47b331af492f430ec5997ae122e004714f565be961d8b92e2408c8bb190d4b (by decide +kernel))))
    (s 126 (k 8 7 10 0x2c87753d2fd5a0b7b0366a909aaaa4eaf54fd64b2352c96af5481feb36615fa4418db3e656a061dc080353cf2279be568b7b383035514ad767c0d5bcc70580dab8aed6cf03e8df3e6f61d9c9496c6a582c06127a593a109e04d60af75c90fd06d73b2d0f45b3ed78b81924cfb963c79826468301b5643 (by decide +kernel))
    (s 90 (k 8 9 15 0xe5460e824fa26ac0fe715a4aa5d0d40d58e6822a2d0ed40765a2cd72a153afcb66d001b0cd284a7c5f98022e076347c6248fccb0f964fa2f380e06aa8340bc01dab41c8c96cf65c0c3b3c1d124b6352f532197cfb393384d9e440d945907a1402bdf327b8b04cd948b8adb2f524bfaef4520ab4e6f9a22be4f717b68bc614c06d645ea642e4eff2d4917b201c0d56cfe00e8355a5439dec92be954614d860361245e0f6542c56065592f6bbd1482bd39e287d2c0c29916893bd0e03dadab62f57c01c32676561a17a9ebd86af801a0f526784e24cf71d8f0c364b1c112e8315410580f6b849de62878b571de54ecae5c24ef7003b1e382fbe2971a2daa3bd8ac60f8e46ab54fc93a72c99e2805c8b3c5b1a14fa804172b8fb7d292df3ddc5924c1c78f8d66e92a4eb2562ec685ccd25f866c38a2c102c4ba64a808e9cd133dac8b1cbb18f6794b9fc0e6c6c791a3c95ae1407893b204ea646c301a3978ed0e596c993b0e32747002d4974f7ebdc58e41168598deab57191f099ef0d5264a6a33ea22e69da91ee3b1933458e4b8816b74ccd342c724cc8bdad4b8ccd19ea4c793a66d5480b018e58af265c664b041bb178cf247d16fb5c31cf3aa7451917638499d954987b9a6f645445c8d146c7688207d8efd9c35ddc629b1e0d62f180d0bc563de5e8ab6477df822a41bb8e1b1de7c60341d2c14de67bca95b07699ea474e40a853a55087cd6c301a54f993d82730a4d21e45a2c101e8007b5b5623 (by decide +kernel))
    (k 8 7 12 0x1caa96ac0fe7ccaa8770229e096541b5603b1a268fca0484a91b0564f36e0706466340fb5c1605b8ef681e4bb7c1e45f8d524ab791673414560f5adcb04d816f2b416c787eee9623a6b5c16036af945be1c4bd2440404a398d66e7462ec6a5c5623 (by decide +kernel))))))))))))))
    (s 102 (s 101 (s 118 (k 8 9 13 0x21a0bb5d252995af0572f8580cd264dacd237e8d46579a4eff49730f47ef06ed5c8f822875c81f85a928d6af46d905a07a0fb2a5d56693bc0e6903f0c92779803e8cab32ed6ef11a05a1c17ead4aaeb326d902c2ca6c9f4a815b873ec816d5fe5d6f1d07f5741929a1cdabd2c56fd5d197650395ed592d6bc0e4b23c2d468e9f0f85ba71a0c02d07d91e38d22d7c92d964ef4b9e1816d599625e2a90d5ad04aec3aac46e6932deb349dfe933e2b01c274f329ae4c05a874a14a8cb9c8ed6f23caa2e7b5caa17312743f65ab2e02972af00535eb4674350816890f3d2c16c9d0e8982e24d5b297332f87035cbad90e5a0d63c196ae58734c9531fa321bb7b1e99c2919735ced3932e29dff97af848d07c9851a0601ceb15b840de47a302db20ddc972b5cc88311b09dacb9c0cf2eb41bb9073fce8d4b15050e7f9e005a304d969255d274fc002162340bec8091c18765a0d2593833a2fadf6a37ea15d0c7ede74ce9f6e531d01de0bc3459283c2e4625b5643 (by decide +kernel))
    (s 121 (k 8 8 12 0x1ac8d627acb5428d2978cc5287bbc3237f00bd03562943992ef02148ded5a8cab25bbc0894a6c9e29db0de4a4f86d5dad5ff4191be7325c36af4bacdde047992021bdab518960d0627cc560c285e35973348572bd0227125c71a571342f008cca6d52102d2e057a5f0e070a0a25ec91803450295dda94a2d2e49c35635d2eae330546e05828297379d2a02e45381eac4d05c638d298a47345a33054aee7358ae3545e96d5f0c86ea6435a37dd7094281facde60d68d6a5953 (by decide +kernel))
    (s 94 (k 8 9 15 0xea271cad7a99513f8eae68c789c679d76e295d7955ce4084b51bc92e2f37da742e59e140cd322590c46c32ce823bedaafbd497abd01490960a840a4649c18e06996390f0635a285e473c8968a14db38a25f578a45db275dc11d4bc2c4f89c2c678c122704e3302957c856431ac1493eecc60291cc9e9b97c576228318e4d6b750e1d7915eea058250703e1d1639d5d191fd67bb07bf86881035c935a0868cf57c6801aab6b3758964046a37562d3bed31f7b14355f4dfa60258e7410c47aae5c524347c332c532adce1a2c90cf6fd9240d19e30c8330cbed7ac160ebddb9e372d76e1f6405c2058644e069852c46291a4ef836cbf840649a2a333a3db550ceae4b849509293d1e0c062906f44bb6ab33db20a028b6e2246a4f62166191bdb955e0e1c200270596373862350ff96e7a5fe4ef1488d47191eecba24b64b1d938581665f670f14b92d6cac3c1896092e02780170cd7c3aad622561f0d070325b54c795fcd73d185e104b93aa96765b8d51b65dcfe125c2cebd0a355e3b2e56c755b94c961e1605ce40916147c136563d974b446f531dae4d56b1e0312d064391d64b98dd12358dd4e55fe44fa9aac46956659a8169e13ae5c5e67b68b355bc1439b737cb72388b1c5dac4c29fae17d62ce18ae84aafc2a485eb0e7e2ab84d56b5db09135a51c3595ac0655e0e928b428fb4b8e5ad78be17bc1761e1d169ab178e05381ac3e1c0d2b (by decide +kernel))
    (k 8 9 16 0x15b5799e247961836ce5606ce9032876265964a0d8625e170987084b6e6ab50fc705b2d972f64a0d86c9b7e9461a41b2499a3c2c86d34bbc4d967598ccd31c68b9a8c08946a1351ac946a69e0dd5e84ac3e1c265568c7eac6a13be1f2f865cd07030585f19530eea241bf55133ce991e668254654d86096c9d77043c4a9e1623a4d5fc9c185e0d46b21e27a98eb37009f0b2a78cd17dbf589c113d566796dec873ebc57ea8b13daf5fa3b5ebfe84f19d18b3d4b9f39b1fc575e64853188e32679afa48ad1d57830573e2a060986e276c873d513857a0860305050531b0eac141803350c897418d7876c9574487092a36d20c3eaf148152cf9ae1267c27063982ec4430188c138fde4340b21e3f789f4153c2e46a5aed2a6caedaaca8cb056aedc42e14cafa5ca1db955fe5b85599e4b6a14f5aa72d820c4685173f5b0c2cb21472a561b73c18178912e27846b1996743170af95f5089e1c67559964379215d1ecbb640b599d5d00e7f96005dac7116f5e14ff3f58b32db55baf0ef0b9e059e687e2abc1a968a8857873cd285e5ccc9878a637b67488a5c8268ad90bcb9e97875ae720b507871542785ee5587fa2e6c36cce413f5ef32563a0d26c77257a62f1c0a64bf5993ccb1f13e5f584d0afe415973e1c0d2b (by decide +kernel)))))
    (s 117 (s 100 (s 99 (k 8 7 11 0x2b5190d377aab5e645ae6b1cf509d28c60a64052165b2d1221cc8b5d65cf4bcc7430cc2a1f6443050ca17bbe0356a4c156f3ef2a410ba2eb295bacaa0cfbed635b654b80d01a94d21e72a692175d56a371167e465d16ab97a56136568fa155ed7c3 (by decide +kernel))
    (s 119 (k 8 7 12 0x83278205b564a04c9486c9f4a900fc0099064c97bee1c2064c1522501d964f2035b577588dc4b2d5acac8125dba1739ab5b52731e32595cb526f344bc6598b5c960341821913b5626e76b79498466a05706b580c127356f10d4031ad4b (by decide +kernel))
    (k 8 9 15 0x1a4fbf9c069e6ebc02334f9c36f9cbf7246473deb15b04757c662ed822a64909a7c7a32edc266c94bfb36ffd2397035ae6b2ca3e4212b35bc788ead53b789d14ae6b318651456dd2914bab052488c92f5829312b326e582a939e42cb75a0ba7b1745cac29c922a2f57e981ca831efda74d125664dcb5ac5549cfe3d15cf54a96d6232db595a60c73d2b31d0fd5ef4581e3f57bf683395e3418260bf68aadf25bdec943c0f18f36af12937d6ebf513d06c9f5fadab7af12a96bccf25ed60ce5669a95616a0ddbcd26569ab7acd3b5ce50f027287ebc49a2a0b2d17af80b5f8dcb01a04d781080edfe566c8c3f3acd70f844eeb859a3311b927075649326833ca32dfae7dd619a1e306a5a2845b51beecceacc824ec8564fa06382c460e6d0459d13056e60b7317fc5d5799d33164b8f3c2538e6595da8362e14c728c04cbf3724d33b67f35e6a3059a535dae5d8ba28930a795f6557c6e5a560345b7589aac07dacad12ebb5b2484b30c83341c2867af01b778ad52cc9d1639c1d79cdea92de806e904a9a582c1f25d0dac46eba7c90e4e92814cbe4949864ea0064c9d17d9bbf03260bc4c90334512e620f7a1180c36803bc181a59664bdadab04e9f594a4978e6ab4b44206271c0a67b74ab343b6ef94a73953c29e56958d6335afbcc7719b95b5e94fe87692ef321f67b2d5d64d295e39d2d62f1c0a64af595a570364c06bd16aae5695c16a983aaaa8f7554ac060376bcad5406d10d07c3 (by decide +kernel))))
    (s 121 (k 8 9 15 0x565b8d559a38d2960ad7c4d6bd46559a50e692e6190e35fa5aedf52eed5a8c4b4499724b56ca8cd93597cb5694d86cd35e14c6b1cc305589866eb6bcd4b99a4b815d969add6d7a538a7c325a0764c0dcce56e4d5cd6cb4e9c3cc92b96cb5065c4662aa5a59a4b8a35af528c15d2d48d50f12248d7041ce4490233ccc104b4b0c8dee4a36ad96dd05e5ccc70349ae7a2d4d0b2e12042a14d5967af5552a2d1205b5453154aee76becb1af1a3cd749451f03a1bd4e7fae7307426acd2396a7ca8a2eebde68ad734b5115a6694a6e31ce928a2cd235c5334d97c321965334335bbcd639a57550a66a2dd0a07d68916e647390e32d903c15ab5271893056c901676580cd2850b1b66b0af152dcfc5ab69eac56dd010ed426ae6ba02334815d21065af819ac9e830198d554996abed59a4d375c41718985334a9125af9e66a4ff2e313456a126695ef3c89ac4cc7259a512a404d514f55afb2c8635b0d0bc5ba1226b3bccc49ec342f16e85f5e347e347ef3b5ea522990eeb6c9002f1a3d2b13f514c94c7031ce97a54747864c9fb6293cd2ba4d66744e3c4c9101adabe1c16594512dc5ae6b8cf1f191198d17af455260435953 (by decide +kernel))
    (s 124 (k 8 9 14 0x56d32e54a784b90c66ab6e665f262bf885be12bc732cb90b203caeb207e1e3eb82d92c01aae184b978387100e7d52accb11babf582c3c1e1789ca25618ad5667c3836e639a225aa3d08f105c00feb82c0b8617e985b32c81e94c968396891079a380f1967c75fa9319968d0f183aac144ed96c98fc607648d705a9739d3d49e293590a473ebd586a32aff28015efaa0af36e68d860e1f1cfa453bf803b0c59d66abe1cf155b2d63a9e10195783a4a4d8e7a97cdb379a898a7e129e57a9fae0b6af12e4c9326896adb26a94e0b7cc73292b928531aeb3396ae160b356a2e60b6deb26b1cf2be929f0dfae39623933a0538a7c3c5a6ac4dcbe03572e7415c1a978b446b1372e7461b94e535a2e0cc98cdca04c130a1ce0326d5b2d72e2a3ff9acb9ad78965b95825cbb96095bfc29679ca51b04d46a1056d5a4d8ef95f505bcdc4b950fc17331d2c1704ad39c82506a58287f8a9a8a9cfc4136acd2337c413c50f85f065ad319bf5973e9b6dc66a7302193619a4c83962053d48ed82cc80494c13330e4a4b9fd7a96aec97361e1703 (by decide +kernel))
    (k 8 9 16 0x1b6aa56a8709e4b821e2b3429f509ca9b6d73d47d75f43c6c374b6d71f25c11d66f1602a623c2c128166908253b8e1387151561e110c06c16231ae3219a2c4f1913e8c86967af3065d653b990285c9f43c09c193c4fa3c1d560981c660be1f409c86035c79cd7e8c69f3c70216c949a8c3e781062382c07d913e07acd7a9ebe68c6ea7b418239523bd6ea279523bd783c6c365f04fdbaabd0910af87aa37c4dbbe068540f864385a2455e1c17f913ba89064c98d7ead932095d62b03e1e970e1225b65bd674b92ef287b9c4828863586d63e178cf6f94a9043fc126041794dd5281469b25cb3e1a8ff3d789fc3abae96b364b1af143c2b2bc65ebc0967c3c1d17ea87c21ca26eb1ca338192478205595498d68c931dfe98156e9104943e4f5268c4bd4c0d4679c5861409ad26a8bac268cdb29e265098ed4d298d39f4643653da852586419f0a4a7785383b4cedc42e4b11836dc7295d15b9a7395b1cb4858aa575e09293a9a9c4293c6bd1964b3258668bf1e0d57eb85704d9375e1e146c920836580647bfc2af0c798646f49af583345428015dd6c705059baf85196db241b8c1fa5afdf8394ae8a8cf2b69aa485833c93f28820c470580dab (by decide +kernel)))))
    (s 100 (s 121 (s 118 (k 8 6 10 0x5a4d3a0b835aac5f54054a721f2eae582a9fe5dad50063583321b2725057bc5e992bc490907a31aceb74b901eb30272e5d65060b5785cf8ba184d00add0eab145ce8fc3 (by decide +kernel))
    (s 99 (k 8 7 10 0x2d44fabd798e5315094a419e41690ecb84c9f594bdcb5ae1263a1ba882a4abf049de512e56baa9959d1f364a03bcb2e3d18d6f9a10a897e624ed41607ac56d4e15cf4424c79bae90f28f75a1d57c3 (by decide +kernel))
    (k 8 9 15 0xb150427649645bba87342cb6e5e8b05f5b6d0ee4326689700dd768578a73953c6095bc25290b11ad735966720df4fe2db6ce799a938cb28ae3ead5225eab56483885bcd738779252e6b31fa6f27913d57d5fa50ff4a96e365b39cac2beab960b41843b2eb30913a53127264cac29c96ae264d2f72d6bace5e15e48b6d5e27aca56e598e860abca22dbe349adcf5326c9725e74495aa5925414c06a1d48f9c65d5c767864f355b3cd5319a874a4a6b5b65af31c560cc156f3117d2e51e4f9ead9f99cbd6b3115d56d92a47dca8f3ea838aea9d0c1608d317c156d6620ecbd5d56acc6759a44bcd54d62f0372a8824d060a6366b52f55468b2cb65a2c3cd535acc456391cb96a8933cc56b5a11e5070588c060a196aeb3478092e95a215c964b724c87740996ac860cc1432d5be5af42dd5af3e679b543b71c6033ae12e79e507f3549c7596265057acb872d2ba1ba6327545b2ce4c7a582a1e8a082e4b64c90ce7464a1f8de2e44bcf3305018a8052dc6230c87772416a834f158292c4779e6e9354b719531aed200b6e516dca01b2d162d239588dd6b203738d3569363bfac00a699acad795a5715ea80d91598aed9dad1225355b5425c3b80db22ad56c57b26da24c0b21a0de6a578ee690a7abf5c17c305a810004f1b3cd255810de434ce27c96b2da63038355aa8071ac1bbe46f3075cedd5d51ac5988e2b4c9de200e8a77cdaccb2e969de693bc438d0b1ad060c5e4a0dd32b4bb4c6e311a97a3 (by decide +kernel))))
    (s 129 (s 89 (k 8 9 17 0x19a3c92e5ae5db8ad76fbcfd72b5cd9e190cddeeaf4a3add665c26e9cfc591f8fab618648426e9870c2f4d4ab22b4b9e26d94c975b97592e55f75592e2d6c28b45b255ab5857ac971cbac9718695d0d921dd0992058aa2dd705d145ba375bcac3341ea688dcf3a116f9cd3ab34c9e8e572324993a277358b8a91369a44bae2b126bb68e0462e15e73d79d39688b70e5ab9f4795b24ea2887659e776b549ee505d17a8c944c49a327e25d9f5565cb4629aa5abcae32c5eb2e5e5456b584d462f2e3bfb703b3acb97ead5fd3b6e6973c6d9a722cb05a2555ab459976a77b891e36180c3379b3d864921aa493430cd5e2a7575bd6e586d12f0b55db749f2173952e8b74f532c1f259274287df438c320c70f580cf3474ac6b2513ee6910d2b58cd91e564903aadba91b0ef374072505a65c8c87c3 (by decide +kernel))
    (s 81 (k 8 8 12 0x3d28b23b1a9902167e4f95a130d53f7866f3f5d17a9aaee5b6576c9ee5c254a466304e32922745a66af72dc6cb750dc91b0fabb1b55d593953d0b84ddf5486cbbb926a9e570942dcb64a894816dc45b8635dac391b25c9825735c6d93e725c619064ade8aca5cc4daa56fbbdd57599cd96bb7296b4531dd6e5d6d9a75e6489ab5ca58745a2e522dafd1429b0eb22a5cdcb4ae870a290e12ddd5205b2d5e8b75d0dd649955374fabdd03384dd50deb72dd4c8fdfd6e8f9de43ba9745be4f3434ac6b (by decide +kernel))
    (s 77 (k 8 8 13 0x89b57c27fbad6934321b70e1cd76e8f89865bbd56a5c3a793e83aa5013258d644c32c74563cd6eb4334b9c8e4366a4b1aeebd4da789a5211ab3c0816e755c2877b5b354187d91aeeb72d1f5a1b291702ebe830c9251f24a911c89aa40b1ae8b0da19f183d119067aa9ee38c9d79d79d96ea1434a9496692044fd5af2165a8f548964eb5ce3274e5ce7afc1d0d948feb6f87462f274e36acf3f4d7c1605c2bd75e3b6298e75a66f2a4b5c6516ad86e344c6dcc065b51616098118cf3179a5865cd2b (by decide +kernel))
    (k 8 9 14 0xc5be5a00b80d21822dd96fb98b2c49abf4913e80864e9277ddee790d3499cc97580e33c09354e528dc59ac11bd4cb363b5f9f5f48bb4eb9ae46c3f4a66ef7ee74e5a66efac8aed969134cbaf0ef2c33ac0715b2d05e9b9ebb40914c5c072991d8de3d942f5e0731dd705a665377d0ce6af76e70d176ad5d7de426f8b2d79c64c6b97438c99c86b0db980dd20b8c7384e596796d8746dce464924d966931ca58695a96a9acdde253ce4f4549b2575c73fabdea93b0d3a5f79827411361ced24d1ea6bde35bb35482d7abaf48bb408c333158e68416fcd32136d66bbad4bcadcb455e10f6c317146a902fafb5b6f0435b25d9c35481f3446ea9ead1487e3c326a92e743a2d92e405e14c9e2192260a1364b736adf6a2e76adf6ddee76e729326c35da09def0dfef498edbbd76b56bb5af1dd9e533f592ed06b5f5915de56fcc928dfa976946d1fad76d33435644e2b8cb80cc67c6bcc1209d1a8ed7075ee54364dde998adb9a96bb5112795f5e32c966619a063323f324ea893856e656a5c1603b564ddf0bf724b529734d199e62f6676aa5a4a946ee7d0cc72994c1679bacd2e515ca58664c92c2f3159734ad6b (by decide +kernel)))))
    (s 89 (s 133 (k 8 9 16 0x5668bfab737bd143344f2fe1a57b7364b7287292af9a4d375ba2413954e5537354bf75294a95d6cc6ddfd2a89ea5a9b9e56ebea042adc304d53232b34f86e655bd614f5753e9badc13a2464d3e1c6dcfc6f91cd6a7ad2bc56655a9ebf167b25bd94a52c29e56c924eb31c6642acf9a25af64ba95714dd668552be18b9132bb2cd3a7959cb564b6478e69e52a956c33ad552ff56ad190f71334f1224cd335c485575b82779d3c334cd6c9c1be82aceb2db204bb2d6055b73c18add015e408f2c5c4b9da7cbac49c642b8a8573272d8bb2b1722656890ecbc4b17eccf188e5e25ef720daf7b5795ad6bb576906d3bb2cd2cb65d3996793bdc78d87159a62f5bcd225faa53d429c5741b43ab5ca244ef317c12d6d5fac1f03cacd6f824cd7803cd768b76c3669f154e72043cdc6ab47c522d5a56699aee0c9a361aa84d71d1f198afc4e5cf47b5643e1f655321efcbc29d668e6966e649531a84c29bd7159a59b9922fc1dadabb20033958ab5767a32db55a424a138bdcb24cf79520fc922974ef3678921139991ab3afd3ccb2f1429a95039533dabe18d3 (by decide +kernel))
    (k 8 9 15 0xf4a678ba3fa5f3e3956a0701264f8b59ba58704971eb918d35ceac9f2b210ab9c18d3e1c2b1c68aa35fc709530daa49deca09d469ddd5548299e468b5a1635babe469f168a15fa8d2a7e1c669531ac692339a15fa9cf218e343c837f573953453bd922a17831af46aaab4755a2c269708bc04a6aa14d8653605a5568bb5daad1f8129aa85321e2cad0f014d81c58d3e1a8e3235f73defc57a69ba97ac29e2ea5ebeae4669523939de8d244919e5cef52ad5230a66993f57a3639e756bb1ebecb9fc586532c7abdf9c8d163a314bcd5e04c34e6798a21649755190f7d8e5b4d34911089ce4765e8c6b55727be14ee5b4b965a1126d5a9cb7af474a4cbbe2abb9e60053e2f12c2af7efa963996697ac92d7894ae5699322ae1d3cb9e8e4634cd38b478d1e990d7aea3c6aa8f23da5e869dd7099ef503349a6af7e6658af5c8f8675fad1ce6c9db6c8eae81930fb2eb61b7526fa2af1f8c7201cfb3dc71f670b78949ac32161bb2cf2438b1ad92b9850255b6dd5632d86aaaaa3c57a9190f87d905b5561a19ae48683793e16d1741ad7aec37659a4a3eb4e4f7ab3554a24c0e1cab549ef96a21c8ccb458147c18b41eb55e1f1634fcb (by decide +kernel)))
    (s 133 (k 8 9 18 0x1a5ef5db59bcb5795d65a8ab3e7c355f6b86ae9493c373b73e9b6dd3804326c3ac9e5cf4cf86e0e1aa8e0f8533d1c2b7215b8e34ac486707c346cceb2435f9d64a339ff4e4c8995a650bb7192e404eeb41adcf38d128329408d3066996064c18cd1a7d59ec0c8f5fa616e7c36ae2b24e5e7dd76a5032824d0da8cdeb8ac868ce7210fcf354e6b06a586d25aa47df2bacbde14bcb90f99564b41943d21b5ab7ae2b0629afc1de5cf8b56694af8705bab32e9ceea0dce9ab16e1b4e839b286706e5ebdde76b7350693adc6ea4919b55f0220d5a7392c4b929345b8a1c60cc6bb5739d3a5cbd5c7aa25eea09abaa669eef1993daf6e694cd3837ad9558093bdcb8ce07a9cd9e135c98675b56bb613ad76d0c76b07adc7e32da7b6818c1cee136a9a85db437a71a5669b5666793c90d06a8e26aceb45fdad598c69c654f8bdd5af5ee6933db9bab5ea33af1528697699e698a1ad2939faff26b1b1cb4d5c96698a5278a50d3c1e8d0becb2d82a1fafd7115642a069a2ef5ae496d0de8299568984bf13541ac680a2b9e9434e8759cbda96ff51a6f5c5739c78aeb06f2b15e1cbecc3e3c46b71e257f6640176bc5b56759e43be2e92afb205b578f37b1fe97c4a8d26266994d91aa3badd253baf2c7704d160b8118cd2b7c5695e0e56bd5a6cbddeacfc6b243805d0c4f16e34495eea05f13578a690e2578e69372b64b97e20a688728f6a61fac5350d34af8703 (by decide +kernel))
    (k 8 8 15 0x3cd25cfac8d3baf8f3c971f864f5236da94eaf7a948e81e6152b4573cde54d6b84d654b31c4d7be5254e73348b434ad8789cbff6813dee5a2d9ec33c90c6b24924861b49294f59931db814b1a7e5d24693994b303895fa5abbc8de54854acb99e4f3a4ca87fa5cf99c8d9a5af4b0df9a17734981de10ee95b52978751bc7c2d7970cbe18a993d7646f29ae577dcd2a8a6af116e1cb542cb98d3e2e4699e88d1eb91dacd6af135389a65bd70cebb0ec37567171ed3c76a63dcd235e4f0a95a347b244b6be1348d34af8665ae49bc542a5f8352c46b0b4b96236472963c3c34acf34912b523dba6c9dd72b2dcab89ab15ad50a64d2b1a6f5f9703 (by decide +kernel))))))
    (s 118 (s 121 (k 8 9 16 0x7ab293705bc3bbc0907ea5dcc9fad262b35ba419ad1e6a35b57eb636ef4194d5bcc992d43970d68f351aeeb6ad4655d280d063574ac79d7041b2c8bbd0e190c872eb40d5e96236ef0229bc7bbcc9de4afe177b2f041b56a312d06917356be725cfd4c9956e92e1deb9e1a0e269d029de692acb8c59a80e1a33b485f4a74b9e1a0cd5ab6cad2afb4a00acb9c2937858ad4bd2e9785a42f326496afd6af29bc41597351c0d56c6a975946693962b62ac6832c6b9703a4b9e0c52c39cad64fb9d51eca25ab3151553fd60344b0676a7c150075b9775a2cd4e673ace726456fc44dba2c544bc51977a940f185623406896645c816cbc20683e4e3a475e8d55967c3a3c1658e4778d68fd090551e02cba35b2c8c199a8ad2a8fac2819ce7e82a8b150a1ad728712d8b6ad16ebcf93925481b925a84b62c14094b143d01df2a14c5b5635e8ed4588996fc595d64285bdd7090a0ee6a838186dcbe007765351bd8b166d597321acd0a1a97349b1780e41e400d789352e6a7b501ea75354c93a5f174331ad792505e659fab5e14cab358399241335532457eae784daa2261368105666b032e6c58a8056f89838572b77811ac0d078e579651ed5e3475553d165358b55e2cb9f0e0b (by decide +kernel))
    (s 93 (k 8 9 17 0xb5b52566070b897a8d72129134198c59e1c1414c60b8732655fa62bc11986482e16143b83311a53418031fedcfd98552341d2d02541e8c4b752be4e2354e09e2c4f95b249e568889bd0872ba9218330e6897cad0b3c3c2642ac56c57f105a5769c787d942eb5232e7e903caca9964247a3fac1227ae654398332dab4c3902db05e2b40046c8c4b41a2694cb151bc950e67902cc19055e0d12a7b533c801c169582df75654d25e199609d01f063344a4e43d18176af78044aa46b96ae3def38701825ebec8261b80c19873d9accc38f186e5196b9a13953e375b311583c7860329bc711b837ad2bb4b6572d4c7982dfa32de8b9c0d72297a477983838ad21b660e40198738438d902b5f2c00b3c3f66738381a5799002df0e4346a5a28ba432043598f06334a3f89e2be68ba5877450eec0c608170315bcf141d72830e62a0590c4699ed5e72c7fa679e2e1da9a5375f0c7af3550481d4a0e1cd540b11a018e43a2e09a280102450b16eb96543ba74456032af0779b50ee0381b337daa21a3dd3442cf07c944b0cab441bc9cb9796ae74ef3e113c58732542c87f5b290df2c4688d226a311aa75af15ea06e972ecbc18846b12b314833c18a7460305e2f75e36a72cb76745d3ea78af5a1c9ba6c33a6a988d1e6ea57a062c072312dab (by decide +kernel))
    (s 89 (s 133 (k 8 8 15 0x214d2c5e65af7af96bdea945a198d52fdda9498b54dd7d54c74754b54054c06a6845262d52f5e578bfddc8b9e2818a5e9ab2ac29e296d30eae7d0cd2c5d53eca170a715e2c5086953d372b523bb77576fa37202cf25577b24a8192381d2e26425c0b59088dfa3b3c93234096436aceb459b82d81aaaa91c549689734ca9ab3ae15cb4357ab541e095224c0b31aa6a8147ee25ca8f3035226eaa9559095937a6ad8b04c9ea0a13220167983fd6cb3235715e0c5275889e65aaca90bbe07f3ecd9675fe6d5e265e31e6abfc5bd17af004b0cf8d26993d16d1262dab566abfc5bd18145c5352576b6a05d2aad12d6b756af47c3 (by decide +kernel))
    (k 8 9 16 0x2c69541f4f3097e8d552e07359b25f8d26b4df521042563bd264b6599e58b7ae549ba09aadb5345c3e270f94c39a2e1cc9f1629ec9ad7262c2997153adc0697089b91532c3005fa489036a74c1ea5e0e477962e2b4c0ebb9a44f2490dc9aa5ef52fa993ccb25aa9026a7e78391f0cd2793215aaab797362e47a0a6cab1361a414b37d03bf9024c86956a97eee42e6b9f5318170bf7abf12b485c4d7eeb7857031498e63f10fd0d5e0c5382ab92d93c12b354a170956e853b55885ecc5509c644f210444eeb448168929a444212c87add4882dab148ae95d7690bf060962f50a32e460b30112c2a0b81f0d478a89f114d7371f7a7a993f095d1f56e56b87abe112eb6cac8c86059a8dfe1e893838becab3070c16c25d9a1735aa388d619a134bc4f061a6335ac312cf2b5c4aaff1c8e06aae4f7ccd0a717d99532e4613559c3ac95f4a604b55b22cf1221e8dab3ad16a5a3a5efd02590d326f983906549a0c1a81e0e574f7c90d15142f81e0ec370cef3c753db74680f6a52c190456aaa2ac390c2dcaa2e0c8586ecb25b45c78cb8246946a3ce196d31b0349a438562c1bd6aced749a856cb734dde961d669c1c8fd5544b8a5576699448096d5bd76b477a34c560d2b05aca25ddf4b70f0355d3daa47c332cd3034f508a9406a32f13c20ea583e2fcb (by decide +kernel)))
    (s 85 (k 8 9 15 0x189549332e1a9978226fead45cd8f91c4d2afb30b6bf7aacd3e9e22e6692e733e5acc7e685c4dabd48a92e2579b6aa26a576dbacb51739996d9bdf98578335f54bc2f326090bc1295c1779ba4a6afa6dafcd6b1f23f99ad28fd0f1489c30547e0909592493359ae0e0b8b2e7c334bde54697a02cd46ff0a33cce416dd6490ac866a0986f14cc9e39515c4bae44ba6ac1339766e4a0b9f1709a8f756391936a850bb529c268b70e7165ce46534a6b570a73547165cf8675f641bb916dc5fad2b04c3744cb078b0ad8685e6a74c93c784de0f4add46f17bcc39b021c2470ef690aed70f65f8535166c269a56a5924a6947f8f29ab455856e4535efecf0f025664f19a61c72c1ef0a1d657e90bcab3532457c944c131233c12402b9533debe1b57e588d8db15c2f1057595254a90578754f0d599251215a90260b9cfd2225c28105715833658502c1a0db9a4452a1aa40be28adcb9c8561d13c732608ed0af4bf082f1683d70459bc29838ad2bb4850afa563d52f5c5769a5bae40ed8aceb1dafb62ae9c2fcca68319b9d28e92ac06156e972352afb30769d7a4cd4ab8a02d1255f81a155dbac95695e0e54cfa5e21e79b48bf12b34ae1b5603 (by decide +kernel))
    (k 8 8 12 0x1d5cfacc8eb35921dd66ba08e05ca826af52c92578919346b375ae54b21f970d24c8af125c824c9b0dabc50625f75dcab3796660cbc8d7a3c3c570a942caac3a97598beb395b9e1b4afe175a20c2c5664d2b444b526362b6668a518c13c246835404d2ad28c9b5705cab5f870490ed649876bed41be0b5e124e0b6676b63fc5c99e744d3adb2b4ca69dd6436f80591f1c39a9569912ed215e66d9e257cc92a79a6436aceb45a481f872a126acd413c00f6ae0b31a1603 (by decide +kernel))))))
    (s 121 (s 120 (k 8 8 12 0x1b689f324e589c06d52948ed47689e0b54dd6a902ec69cdcacb285a962aa415e29cf2176f5ea58fd604235ae6b35a048b270c88fab0cf5e8ae75273598c15484e1b603a672ccea94beac55fbc1c1b3d03714b5271993dc064721b62b72d49816358ab9ed4560b11ba9174491d79c59597344bafd6ea80f9b6415b2431e60a7cc49b24819026ab763c820eabb56c90c52410685dd61943e5ff4499512f6483218160a5c89b45c14b83ceab54b9d528342e07c3 (by decide +kernel))
    (s 95 (k 8 9 15 0xd5b55be6b5cf15649ba9fd5eaf14d663b4b5e142bd26852d31972ea9c560334c9e6b649cb2035ba95f64075cb64af8a0198dd5af24e3a4d5cab5f44d0b55024ca1f01ab0ae962806359d74a4c2e0662f62e40336ae590aa6a00bc4c91a99e2f2e397033c9026ea5d0f52d7a2a2d56a5e8a874a74935af8ac068aa5c96cb496ad9e436ac6b62c556f9bc5698c552f01fa937a2e3cdef578ad0adf68de8582d656f42d6603bad66c81572fd6449e0350f40e5b13fa21ead9204cdd50754c193fe882d131c681c9589b91041a3365b27b910abee9294605c2d2493acdd9924cf409ba0566990531bed5ad0b01b27a1fd51bcd62a81cb01a97ea842ab7cd67912452de85eb27a31c9060324816a8564ab5ba89f25a4e10b05c20c6b6ac466aca5dc862dd68b6a16ea0bbdceaab7549b64ea806ea85964e80210577580d3084b42793cc6a8fac542fd5908321816d9a2ed91e65deaf0542c05a42b93768f125a70bbc8a51e25145cc2b81ba95f748c572afc12e3c958aaad193d48035ad173c9faa35a16f34286a5ce06f3678136498bd5904341b57c3 (by decide +kernel))
    (s 90 (k 8 8 13 0x1a74f4a09e4464d2759a52b88dc669f1a2512a5e205965401f65d0cd20dd54af4094c9347a33d5054a60a2746624cd26941ba5cf97a968baa3dd49ab4a68cb2c075913c05255524513f57559a82d0a12755aab4325285714e1606a545e263547565985a2451d16058ac91650f71890af10ac96e02b4713bd0bdda94d2f56e2f962c425371d96d58d7c98ab4e5e5cc546f8cd5629fae9436a0f54af2541a330542150ade66b14f54b824f4b89b2c0da2351d177582fd6ae9ea28b19bf46b447c8f30145ef31c92b9c2a8b8a70395a3b81a1db02b6d1e834660a0a2351816a35282413426b5309ac44a6e39562e9501ac1d023310e9ac53d2c92ab2cc428e8b44c9387cd962a89d2e484b15d58185635b57c3 (by decide +kernel))
    (k 8 9 15 0x85b5a24139306be08714f1e685c327778ad73db8058a89c6f15e1ddf6b44827e0836ae15889b9cd5602b5d7a162352c18bc18bc528314b73baed66f9cb1e190ac52dcc6bd535a2c6b86d582c73e92bd664b448d7062eef020c8cd0e493163782f0dab51956995aa48658fe1b5687648dfc1af2e6593da35a2a5c6fb2e92dc25c267de920adc0188d6b6cb5edc01a035da29f5a27705567558642be1dd76b6b57a0eef1c82c9e1c1ac06dde035065ce1b57a588d12e548729a445bcc9dde035cf6e0168c90de1963d0fc36ad4625da81d0252df135a8af4094632579b14c6f3495e694198ceba55bcc01cd68d6c5d6712d595f395a30646a2e2571b7298907c34533a28d70b4c01ceb348dec5d0d89a3ceaf349702b3480f868ced596c5173a3c64d3359d5a58bf4d0cc619353ae81a58b1ae555bf150d29bc43ceab24a06a42c16da52901730af87a58ad852e6692e18eb2e90bdab2bf12a793305682f2e6359a4b945c7957a1625afadaace22e615f0d4703 (by decide +kernel)))))
    (s 94 (s 124 (k 8 9 16 0x17695fc733cf6bd4d0e6a8aa6b98324563952f06d9bbd87e043f3ca29dc1bbd700bda373fb2de087754e6a0b070e3b46a0b42c0e3931ea7931d6586bccd4abc3b2d8e057a561f0e1c39ad33c2b869378ef5f976af7f6638e4395ef05cc30f069371a2f86038188d45c3824ce34c4c2baed7037e1dcb55c3aaf0d86a304f5e350f0fcb1db558780a9caed4094b0ee5e2c0453bbd217c1b0c0683a4d57f121df4bf10929ab1e2992a13926bb53bbd0162b3780f1f6546f8eab32d76a29709586bce9245e1018b39cf8aae1fa6e75e5c45aad0b5dbd7c203c492b0c59ce7c55683c1bcd358a7e2b377c576cf8c096b1da6ba435a160e5ee48382c470a1792e04bb4ce0fd627f1a20a2c4c29fd464b8bdf430d32dc15f531e320cf6b658207b7362614d17ca97f5e27535db89abcf430c59e0d1a3d92b961d964a4bd91b1db9ea40beb2ac13a3170af958be1868358fc209c0f0b (by decide +kernel))
    (s 127 (k 8 9 15 0x52f4a90a65354f82c1d289e3ddc31ca6bf782f86ca88b733d13bc86c352ece120b54aa44b09cad5f74a95201a8e558f0405cab735ac46b36f6cb3cbac827b9ba70980d13e7c2400605c2d1bd94c7c5e258a92c797335b15cc0df4a04c33add30896ca549de086bc196d121eeac2a7502f86a3819244ebb6af52d0e9f63a54b21eb11b9f566375c0843bd9508a423a53bc469f81954614f13bd13ecd49b9d5b0fb30c255a9c8691fccb3adf6bf73a2be9559833064969b64f4c920961cd3c5a2f098d8849c267e562301824869529f01d635d2d8666f44344b02c30661f1901e6eac589761db0e8f313e886bd980d558221d966bbfeabd517a1a25d10f36a6a980d5ec3acce06b30c945c246b4274a4a25a9e16232c9706dcf8683ecb9004229b2c9684d01fd60ce88168f6e3a6886859e0e7207d18bf78700b6c92a8b26c4618cd1ab3d986b61c380db9a0cabe4b7702e2e596264bc90a724c4b5ce47b8a747a592d520f7dda29d271c1ab2eb40351a3e01aee9ce1c4dd25c7aea619027278f9293478ba2db26b40332e36c9ff5546203a678edc7af0625a8d527a8da9cb2de2bd5a54b726a3654cb527a527081fc5aaac5180e068c11112e55801e8255801e8389dd39525f8ed1efdfe13e79caa73959ee9cb2da8d45859e8872cbeb066a34cfa57af409774fa9cad9dad4ccf51a0cb9a25bd7b34ab2974963deb46e4d46ce516165a6439f5833c5c1458a697eb6481fc4d16d9312f546b0190f0b (by decide +kernel))
    (s 133 (s 93 (k 8 7 11 0x337aedd189ca6f82da60460a95db2c179b7347d95dbe30616d84c623840fb530b5dab714bd18b3c1c2bb78e65b282b33f531e0caba4a1d16e603741132c897d0b5b29116946cb65c8859e0b59971921a75d979dac444ef20b0cc4854b5e0c4b9c980204f1e098a43bb3347884b8198dea6cdb771ea93fdc9eabd75281358a7860f540f44ef7164d4b4643 (by decide +kernel))
    (s 89 (k 8 9 14 0x192401baa4eb24866af32d06c9e2caac1ccd33c4b80dbaf009709178bee8862a8bd305fbad7748824c6a5c162349b5485e540b651221a253bfaa160b304a0b92dd2a4d528d9e43718d68d93256b6102d6cf6512c7ba652b94d4660590c537da3259c7ddf65ad96280b14b714bc1aaa224456b8279b476df3b2d92b789705bd68985e6d16c49cf12a9a678149b248313d6f3448f442cb62279081fcd52a946665458f335b199e727e2c1656aa4349accace908825cab7362d59a4da2238660b71e29244b44c5e4369ab7dd41623e1a4d8554a37199e6bcef21dc8516899ee535c98bc38ed9282d99ba8a480b3750e683587658327b00cb0f664b5138382d26091133599c384eb22625e2b298c1b73f1c6d11ac751c26122395e1b1d88cbd524a9c08eb21ba8de9df1fa07a85292f142e84c495d7824a4f07a3 (by decide +kernel))
    (k 8 9 15 0x834bf5de8ddea535d50919e3953eb681f75a640a2b21a2d9f05a3dcc2372b2c30cd658ba532ec32ca96a35dae7300d5624278616ee55c658097c332cf69974c81372113e81667946e64bdfd570e9cab8ac32f4837476acdcc82ce76b92f7f0caad4bc1a3f5dc6d9013f3054b64c510804a4712a83541519392c6b9528fa519227df7eadc3644f2bcc9bd76abdd41578d33d35f844bcc5f84cab0201a534ab51f0e0b5ad1612ac46f5e7429318976ba73bd19bd46b734623c49df5592d6ee55865b3a312ccb5db17f9c196adcebf103e4f6063119ed06c7f8ad72591756949e8d86d56ab4ab5dbd79d464c625e0e93f425d7d242f12478b89ccdb3ef99254f34ceb4515221fa4dae765d8f6cb87d788f2882b7190d569deea0ddd6cf3075eabd7abe3459bc1c188c598207bd03e3951dcd4b1fa2b5f0e4b956675eeaa47ab3ceb35b2463c5c635c1685b2dab163078372075ba83745cb04558725e0c6b8700255bb941762fc649823bf0457a564816b5b07ad134a0583acc57044fdba358aed3058f3f56615e05c4accb6f715205f138f8703 (by decide +kernel))))
    (k 8 9 14 0xf55e78446f3af11bf8bf283d66d8f790dea31f674ec35592718785efe275d19d7e435a0df6c64e9b1cd649e86b23a2c93d0df05c66141adc32ef383aad92c72e0967372a0b5ae133d15860c3219464b0635897134482a49e86f21a65d4eb896e340a4b49af58df05a16a904f5e63653256429ca90ead86734e8875715325baf5ef58d68311be4e90065982585e1e54293587f8f15f38372ea4c3f8bc50a150aca6885e652cf12046a57e57519d68f105f0342848cbf2e0f8b07151581e53c583cb39523e2b9750c33ac9309bbe07e5a0cd6a1f95dd5ebc09660aa0eb81a250733fcbc2f862bc422066abba3523cae076eb5a1565068f1775cbd0929d5053454eeebf4ca2599685d5b0dd6726a43d2dc3260f351242e4b1af92475a75ae6a976777c26e90fbcca992eb41a8f86d9238929c09d54fe278a4594ea494e6696d5189f6950a4432278588e8b (by decide +kernel)))))
    (s 124 (s 91 (k 8 8 15 0x1b526928531572c47eb55d084fb364e270182dfad502f0b058505adcebdc80b8668039fe311d56658e487b55e684639a28a043b8215dc86b602342e73d7bd0958985701a1dcb2059ad62f647a50dcb60839ca2c4c2bc643bfd62a1dc098785fe639f97ae2ab78d7568e1ec4e3814c9673a7e17f59ae9cb205f8618b3d4cde84078c9843c56cf8ca8c9988e1632c4c2bc2be7c28c544601cb6083aaf064a15c998a078ac7207e264b047c7d723c2ed40f43256184f5a24f3a49a4171ca1696b5fa8ad0ef35f83182bc0230d4e390aff46761e5bed82f390a8ad6f6039f06301ce5162615f1701dfeb81be03bb0f0bc1c0c12814e79c380e32f445a137c65694fd40bc4dfea03fac96c7751928f3b669096f859acbd08018fc6e588e0b (by decide +kernel))
    (k 8 9 14 0x5da7911ac34182a9cab648cd61b7715adde141d560a559974a89e181e92e792e5f24d93537eb5c804a6f97aa4d56dcb8a719152e6e7d0e52b78adabc28018fc62382cf2c1b90e1e55da857ca05b67b0d0e89864ed4db2c169e1789ca2ce130db9c2b5d0e089db9d57ab230f2accb044e4c861a1bd09db9d26d53bbd00c18a0a6ab556fd32cb138533c5556e592b172219d8683d53dae0ce2cca8146fb50403731665414c17eeb5f5d245b9530f0bc1fe4fbfe78607a480d062731e3d08c5454982371b6a7b4782366785fd76a0715262005eaa1c2807ac46e5c1605824c7084cf7ae27cb577a91b2413c3eb56785fe4d64749f560fdeab3cc142f3217e65cd0b0712e4358578305b80b82a64c304a533532e4b788b9853e1a8ff23dd4942d35408d056658351a136ab6c97704c5615da997c38413858e62926fdf74c12ecf1647c37afcb49b87dab271364f0b4e76b4355395c56163ce94f2d5cf2638ad52e4c2e87f98ab546704f5c305a5e19a155d7e09b2c1b2c2cbb52eb785c13c4c128dc2cc78933e112d5ae2bc1c264c2ace17f75ac96f10270b827660b58e095064c96a8c2f182e8bb4e2b97e24264404bd7d715f0c0703 (by decide +kernel)))
    (s 127 (s 91 (k 8 8 13 0x3e608769662a6870af97ce48bdcd02e0e295394d0134ca6ba40624d0783a4e4dd3fc29d06aac355061e12a7d5cd36d1afcb267196e01157825498e129902218edeee8d532a6c3448f04032564f5e55c966be5613b2cb6f5e291e75557f4a335abdb9ad78d5f08535daa931b2587d5a2a9aa656ac9ac99b2428c764de67be518d92c3eac86d5e67c383072f82c068311e64ab9080b5e056d141c823c5071cd178fbc876951ebe59530661cd93690283900e6e39c8b7c3acda3d12af8132b0e10e96a6408cce52ea8cd116795e66cf02780e654c465903cb3678110fd7cf2dbd7fd0108ca9e8f0b (by decide +kernel))
    (k 8 9 16 0x39255f1da75e86e31db6b0825ac4f991bdb26713c16a973f29b993329a25f284e6b7d613a047d598d963223bc89c4998d13e56c3058b9095a2e604e24cb28c2399656036da6a242660c6b9533ca889c511b0c2689e4b45924c6bf72262321f0d072a67b290ca908370e73971a24cff501fa9137aecb17ecfd6ccf144f6521e2bd153cac26bde55c3988fd60f954ef44ca14fd46a0a4b6272a54cac138a51f1a12d1254d860b44877b6fbd503bd146c6816930168b32cbd382c868349a0decf2cb8ca848cfa4e5204aecb47990c6bb69f9552f74c9854f4785a245804351acd5c70e2b92872e986237540eb5b02bf8a73746b42b51993b481c9214a382e956f31096184d2270c26994a8b2ab63a9f88eb09bc72fd496055f17965ccd6d5e8b502bea33824b94b57d648984d327a426135e90ba77f014f1c5f6759227d59d7e4c314fab07ad12c7bd1578b979530c5cbca8199d6e9c180e965bb25cbabd52d5c2b00358a7e84435ae4c26856009ac59928f53ddc7bbe67bc9f944159e8d5662540f32e675f0d75ba6044e12eef956675f97c368bc2b3168ff0e301f0d064af48ade4af414c9517afcbc4f938f2ba50638a1bc7f86a75906ee00759478819b87ac39e379fbe89a9d2f112d5228fef32f3257e678b7acb9e1703 (by decide +kernel)))
    (k 8 9 16 0x35a4a9d0785887706ee30fe2e52e7c3cabf9619539e72906a926e8152b5d0cf3078a90d9224c570f04b58d60904f7343c128b9c86ecd865b4e98b373a0b3c3ce653f474d1fa96ee321bacb722f2966e1c51c2d75eac0bc71b2ff532271654f0b118e7409c52c903e688dc73a3ab99bf9d181ee311b8d1e75e6a6313d566582fab96f7a24b68de0873ebd0b040f46ebf45a0cb6e1623459887a0f5c2fafb9b348a6cade85a0c2527a32dbf5f966e05ce50f6c8cee06bd3a2c4e8b372cdd7e0bc5373abd18b39db34271cf5fa32da1c13aed8ad1f5e5b74e6342c19a16449a0eabc1ea70e0c57ea0c7185c0e19ae8dc36cd5f269d5a2e36cdf012279a7d7a2e342cb3d7a2e3c2ff3032182ea56fd4a0f2b3ef813319a272a182dcd1377b8d02e24d1205feb2b5ad14a284748bb72b9adc8b6e0d0bf512e0e5673629d47cdc8193dcb068311c1603 (by decide +kernel))))))))))
    (s 101 (s 100 (s 117 (k 8 8 14 0x429a46bf0196eed7f0f0695bc3375a93d6a4c32d48a67a1c28ad4669b9ad6695a85bae154b31bd7191391fe372f94d2471acd3c375f1d168b742745fbc835667a9b2a6772df69d0c10e862addd380d0dcf450ee4322dd5b8d78d7635db3446ecc85f3b9e479d311af79934acb20c5e6402e93256a27a190e144e9563ac8dfc1ab5da408ff1ed759200c0ef75392083e5b388ca9baa299dd48b0c99c829d170635d8df267204940dcdabb5b095ebeb75d4815cc6e5bd7a3 (by decide +kernel))
    (s 96 (k 8 9 17 0x136d9dd47bb5f6ae5b834d9c6bc4cb56c7e3018a8e4d235bf3320123f4ea52806fb4c15f14e7dae860a0773e331942dc6c940d435ee5a8ebe2b8d2b6543c282a1422e81ad656ac07e315cefa901ced420d723c1f28205f2e0da0478163fd93f5eb97a70ed66371f2d5e0a806398ef691f4ddc1802ec608e6460b76b33c6a92e7c80125b298a1bad33e2b0d868708b71c641cbc5439cd740058c864bb903c821f74630cb81ae93a59b42887c96e3169bcde49c003b1b0dab34d9e8b5c3530c0eb9d3dc117e311ea8dee7c2d8d2996c2e51316b73f069b69367b2b0c728dd66372c465b5291bae962816b1c8683a504462a27a09e72782ad5d3974a201445a7fb87cd862ac2c859226436ac073b49b8a88c56b0d949bca93733bae9e8c6188e6b24b01380e46f5f65c8f5cd2eddc8b5ce40f73a0366735cfe70eeea83463b8290f9213489ad30dab01e2c203739a5eb15ac3c72355ae703d8681ef5b52560d1e103c80f7c5a946592d8a01b8f6be1927d54f87e0c99bf98878f36b71ce69498c08683d48e6c70cdef7c8f576b1195305a8791e1931824405ce6af3109c18803c9e08ac5117c1c643c4948846ea54ec608235f07ac933799c06c9ee2944862c60c932799c4603d525c1887a1af8357a3 (by decide +kernel))
    (s 120 (k 8 7 12 0x421de0f394199017cf57d64399338a5552c3880ce8e72a4c554b6b73bd22f5e8aa79ac4ec904fd789172a92f47633180d53c38830f4973f811aaa91b06f73e8e17c06dd1c771d174973e1c1ebe68460910d68ec779403913e8b1bd7891ee4b34a8b4371e5659a16055c61ce93abc341ed643 (by decide +kernel))
    (s 123 (k 8 8 13 0xd5d1aba06b917eaeb4ab326c9fa4586992da24558d36afd646a1fb264e47e91af03ec8d26ff488919b3267e9d1076cb07381e8b583d6d943f8ef3548719a958cd06fa31a603840f738d36b8ae1415ebb9365d3c0d54c94317438fc1b3468f84a1e86537b8054026a0dc7198bd0ed4f59650225abf180c06d520d13b50cd84468332c141446678071eab546d4220deb056a9dae36499e23f1c8d5692691145e975913d65074329a3dcf6ab0068d0cbda896a0ccb71ed6e90ef4b42f255432bb9a1cdc6b36138ae300e4c49142b5b35db9eee94272341a4de5bd4920336ac15cef5a31a643 (by decide +kernel))
    (k 8 9 18 0xada600fa5a1b7b640fcbb5816e3e55ef40102ec60b595c55e0543f19a7950352b3e5a38072dc326f30106193cd8dc35635f282d6045d58034b81ae46534d2e56581c950f8900d5b0cf2e03b917e3a503d022800f278d6e314007b1e8c723409d192875b55864e315a608fb1f805bd7a64c50f173c80a2640bab05c50c8b4533c2dc7e991580eb36de4fa04ae31ae19ae58fd782b961cd7093639e89dae8679da1af2b1581a74037db47b2c1698e16c42f178ca268794c288582df1b0f5249a3245e8497810fd4b0d723991acd73a798126a59161ce158f6b57dab8c06c36c86b41ba4cf89ebd068326b61c0d3a7498c060a1f27ba50f718d6d583378e48bb503d049f6a07a071d80182a91b136d17aa031573ed635e8c464391b824125cf91b2341834902cc9c8d1120d9c2637302ef0dae58d305839f83a4d6d665d6a5678ed5231b073c47493c9d0d3d1a367c298d1b3d89a28d9e95c732ca5267c2640b41b0cf357a1c66d525634c0715c281c16f5f4111ae1406234da35d153689e86e9849b06b13816e5ba6cf840b91e5749b11991daaab0eaad6d7b9d05a60936402ac06b362800ad918d341c204d5e46b574a79340819a2880c6835b560da81e806b3ccd7c24b0a900d3d190deb (by decide +kernel))))))
    (s 96 (s 97 (k 8 8 14 0x428820e8504ed7b2e2447e303a9cab34fa78eb4c00fd5f2e3a56d6244fc2d3e594e6036acab15a47bd165e8d786d5d5665e2d1de8a6c9ea4a496587a5a65809d4623426d96b499ecc5361996d58973b49b9ad0ee046962e940fa1eb3e613409a6b5ee4035c60334cde35233af9207a015b65f0d2622f5cacacd703448074cd86e351265564588ec6999cb51d71391643426813574a8ce944ea33201829de07d0cb40059e2a4c22c4763251a253ae2722cb38ad5931070e47cac7ae6cf1a2211828ab56e7e1ed643851aa4bd7e2936721953 (by decide +kernel))
    (s 94 (k 8 9 17 0xc4f9f55e86bc38a91e092e11d86091bc88569b91d8644e113c561d670cd3ca2e10de9f2d519f1358e25dd62304e8cd6c6d4cb0debf5b5df547988d02f46b907bd2b002d1990c86ea58b75a49137a4d3ac9ee34749bac46a375d390d62cf6b1c809e8b1496e093e3118a4f689ec309a0443e19971905e182cf239a3512b48805ad2901059eec199cad22016535c96b7ad94f22059952243f1e0c0619bbd89e9d448ea5580dc2c06950a70b7af92242495629c2ceb0192bd68f17501928d396eaa77271de40fa3c1fe6b3fcba5be48e44ff3f91dde9226e96f4d11e4df5c51758a924cfd9205c61cd67b6688b72d122c29e72b97c3492254cd8b71af580a9c6896c33c99c122ceb950e7030c860311d8c942f60197233fd48f050783aacb3378d22990261e17f98267923eabb1ee72fc613833bff363d1258e469cbe4f6dba7d3b6f654b4cb61fae1f0b4a3fd4018246b04f0d8b12d17db94633aed35403c21275c8b11a160372a9b9dec9c18e4546b2e799e192dd7c83e3901c4c969988d872a6293c1868321c8c7fb73f2ad1f913ca949e2b785761cae5b8ff22dc94abf1c3135cbb1e1d16d2c97cb8563fc9178c463963805c89f85bd6b95cb136067ae5cef583e1a574989a7c2275604414c1b39f701e2f9218d6c5c234b984b9e978b090dc6ebe30584de008ac6235ca978588cb15153261a07390f87b58e749ef13f05e617a6437ccd7a4a9cb989e7973e0d2b951cb9c87b58ab24819f195bad87d5c24056cf148b3aa4cb021a7384875645827449ec18b0b3da852782449878ed10c6bb1e33 (by decide +kernel))
    (k 8 9 14 0x3d5efabcf2c4601ce126773c21de131d8c97c7b5826af2c965ea09d26abb1fe5ef12cb25942d5693333b021d668e7b58ef5ea44f8c5188dc262f9555192ad72f789665fe5846612a43a7897232743c4c2e5b8f121584e50a0390f58ed2af1e0ff324e4c5e93859596d953a6e187634af73099f6081571449752accf2a42cec311baf0dd5cfe21b1e33dac0bd4815ab9e088fcf8385c571d562b41c70044ee3c61de73aa85f26822e38af46433ce1dce234a9ce44fa0b92788d1ee59e01c2e756e389be321c8d9681fa946e7accf1b9783c545aa5dc39f8303eab4ac530a6555be43be89c9776190d84b9c56433530e72054f6b2526f9ad704d8969987335ae0b22ae5965874cc0b7ca9d9680c4f27a339d498e79ce4f6e3702d89b964a1dcb698d8b1663340f7c801cc8c4f258273b9664ba0cb70f13447ebea9cf19af38da2ac4d49baf6d70f8c62605b9755ea67b9adabd89c9f3961ce4c31654e93874cb1dd6c57335cf8cc8e1988f532b757ab42f5586eb62b0e609671885ae499bad8af476b396197321d8c8b (by decide +kernel))))
    (s 94 (s 99 (k 8 9 18 0xb35eff523fd6cf0a7e71ac1baea70bd96cb48ebce193d46233ce109f8031542bf9f4065cae847c02b62c4b2e588d8190e8b2c9e70fcae788e99ccde572c4e44cb2bdcab1cd17f9aaae1ca89a167c0cadfa3c39266f8c9266b61c2458e706162351d8dd733c732e125f98f65f06097efe4d963e108c13cb8427b18258bf22321d335e6599bdd2c42a431ac53f91197ec12208b089244279add70310d74cd470b1203de79f18f75a90714cb296d5112f321e9629d3d48a311b7dc8783cbd4b3d4d0d766510d79a832d9446a9311af5f8c1d972386111caf0f156f63e29178ac7848b11aaf0d09e9f8b24a442e0cd72aa85cf2c22be284eab7f9927cb35a7a937cd57f9649b8ff3e3c1926440dd292fc08e541323ccc0f8615c337e11cd55f2f86f5a57aa15d8e334829c6b3c9f1d48bd9117ab5400d750ad86eb008b0a6ab4a43d3c36bab972bc2b518d6c5e2a872249f3a9a14d8eea9c0a5d3ab0c8b95203588dd6c6d734b5259eaa95f0f6b74dde45e981d81dac54dd7bb2e93257b99765c38477b128c8689704775b21f7e53aec0a88e24f73e08196c5ed6aa37aac8dd76f6581b16ea393a81bd7a34ca526487c31a6334c69e297ca5749dad4e55bad44a56d696d37449fe9526a312df3aaa3a3e1dac861b5981b44b7563aad5a51b7598fab1486dbadd58645e225c55c9e8c2e974f95d3cc7f953ed10c6bb1e33 (by decide +kernel))
    (s 93 (k 8 9 16 0x22f9c1720aab036b8d47891d4bb1b656f3552cebf5228b70bdc695c0d3a055bd152cc7a76c99d4990d3394dd043b18ed0bca690fc60325a940a9cfa8041705aeffdf242ce10592c4b2553f912a0c872325b356759a25d4ea434ca6d9f07a1d6cbd7d7099570d9c123ece2cf72672ac1b22a21af365c06b46b0da75f078cc69f0ebd9f558e4c69a8c06c8d7278197068d060301a0cc1f37e8878a5fb53b648fa4a4c6c765e2a9f14eb85498701a0e46c5de6f275e4b71cbcb37bd3c512113b19ab173ae95a648f24e389aa94f92279134c8125775638122a04b22763353ae95a97c9f00358fb18a7538301ac7d8c5982397a6558a42b3690d52e4bb025eaf25c4131cbd73aedfafc1a31a0d0daa33aec590c061901a0c62f116f8305885be4d82763e54ad3c86c97604b051cf12e9d9747374fa9e34dec88bc58f450496e3c00c87231190d91b634eecd6fbca92cf4a1a297c99aa58dac04bc1a64af12b19aaf73af4a254a74e6919d8040f52c190c074b4b235bc03b59bd8e9681f4b5480106094ac4b05cdb74c76d9e2b75c0bea60087237ac17c01c1647eb800e55828d39295adf8a0b8301a2834817b2959960b8391897237936454048006cb97b047cb4446635eba0e4643e196dea7571825dbb916f1572fab8351c0d044bbce1f439086a5d8fb3d7ee5c695e33 (by decide +kernel))
    (s 90 (s 117 (k 8 6 7 0x2299c8852f409f1b0c13d79d10d1bd4ee3a2c1209ea61ccd6045e3aaa58d7637da8dcc52a1f37b8f6b (by decide +kernel))
    (s 123 (k 8 8 13 0x52bd772f4bf44015e965bf97033592f1073571d4d4e4938f08ce96d9e992ad069789a5beff59966cd36f730857aa9d7d005a0450164d883b98a48b09a3344e10af2c9d7d00590d419968e0c06ab58e6c99a6cc2f334d92cecbcca2446abe2cf3660592cf1d23484d36e53d046839198d323ae990a818299f23e4acd2268962c2eab2cecb84b90eb988055ae507a598d3ae634c7cb030591c970b6131cc2f2bd1267817037e906e3dad36aad50f8ab2cc89cadda1536789f2e5aa69b4f9e134db0259d96f906f8b45fd78d9609655e64d895d181b50945c18d5e968b59a2599605ce4c3241bd15966364ff5c6daa26d2ac4b418d3 (by decide +kernel))
    (k 8 9 15 0xc1ae7a2012b602901f47cb47f2c9f45caf3648c8c6acdc807e3e5e5eac06f9c07aa35c8c769501128d3f7f25e62b008f3cb0c869d712654a307558683b1ae7681245d2b1c8b6f0a643644d74a39122373e7c992d3f8b075a2d9f979559b978f06032504c8c36acd1eea0abdac6b19b236936ed053cbc14638c76f60a48ddc0934db2dc15e7b5959f325d149dbfeb4da7dc0e0ed7a04b2ae94db80d41b67a82a3a6030533ec00d51c8e940e95d19ca65e8ceb1a6c5f28d438963a0d22ccb042bcd317a58e58e457dd43c6b92dd214ea639178e32e7f25c05213d5a977963b9f8ba0e98a166cc8b41aa790d367a78d745a2cd704a9f6fd53e6b319e654ebe0ea7db35a96c34db2a9cea3afa35b8914645d8f1d4c933afd4e0d44bb0bafc65c58ee09dbf7536cceba26c2be6bd5d19d7c903f102227ca84f4d336b40b52cc61b5196fd95b678c97cbe39522b19d39adce8d8b01a28a9b374a9f3798d339575ea813c5fab01b35b0f163d374db1942d859645e275d8f71aa70201a8392dc7801c8dd2248b3599d1289b2d268976fd3af6c0a70340a6b619ed22e29b2cebe2c322f560bd29d762d13180df375cc56d4e6285b8c6bdac47199a33827122361ca89cd40f13a5345060c6b0584df6384b04506d9f2b97816239ae46cbedd491408e9f252bea57994d12d19d2cd090ea544763a585580ae5882a02cb367812972306034da25c1b3d4f3665654634fb9d00c7681203be468a03bcab4634deb (by decide +kernel))))
    (k 8 9 17 0x95c215e044b7420ccf0566e048a05af0709f5438970a1e07237495e67be44b1cc881ed65b4cf59ba46425ae7440c69ba58a11ab1be418f495ea8974206ec5b58e74f7bc4fc11b59824f9624ee45a8d22fbd852fdec249b658696f5d5be46bb18ab9c429caf31ba7897636b31e332561fc0a43a4f539df4849d276fd5bee60c807bbc73740736749dad4655be4c0a7e80629125de45e0de5d2eab853680cab32e16c324e969367df3251a8a63ce187498914f59dbcab4a92c4bf4a9f0c1730f37c60341be00f23c1a2794a61fa66b3c8d6aa8cf24f6572c57c30d06b178301bd619a3d28dbea8f792dafd24ab792a5511b32db440cdacab32d324bdc96156194ad3289da2ae16a264b4af4b59a194accb12f55c89780f5aa1291e0d8693f4e9e268fece001ed1568b5326cc0b45a8b178e05374bd4962a546cd2b81f0f573949dbcab35a25a9d128ae4e74af078cc2b (by decide +kernel)))))
    (s 92 (k 8 9 14 0xeb5169b11b85f07c1c784a5f4bb5e37539aa5f83a1816ab80a8aa54552a4335668b43428f6a9655f6b31d2c0354bf0605b8e26a17a4c53648f2e654ff3f9467e4f95255586e2691f6cf94a94786703509477ca918bfcc297323ca9ab30e6044b551344bf53ee29d195323c1255e122454c66a586d52c6fb598ec7eb19c3d8dca56058ad5bc132497f0e07ea17928704bc57b931a97b92a1b37ac56a033826c3df8588d93c0cf68df09e19811a23559b8c1b188d8a1802f542fe3c0f6b05149572789c4b81db204278a1afd0931af5518d9438148f576bd5d28571a424e8be19b321f281f43ae8a05ce5605821b0c0e66036ede45c36e87260216c0e550eaa4cd19b32192a1f47de4585ee76fd05cd8b554da8c219e586ab106eb2355bef2a1cc868f4b81b6199b94d0501c81ce8d7994d01f991fe55be8c4bb1bd7f921a95a589f00950e8df480817440f550f0ba336643e18d3 (by decide +kernel))
    (s 90 (s 97 (k 8 9 14 0x4d1be8896c64349b9174bb792c885dad576f900cc3982d2291b4e325a036a420c54fbaaab7267a31a6d9459ae2a4c64a9723b19ad1f6116f1744d9e99c676f45a2c29d974381a834eb6205b1d05dd2b493ceb3dac589314c25782563f16580e33a7edf537469ea28b1ac3224991ee2901e80e68c29170e7a0e9b8d5a232786f197a7acf171b14f92a792c49a168a8b380dd521d956966c36d6ae4498730ad2f9321c316a5f2d71ba59d38d62c999162301b600f0b400d73941a069bd74a88563cd0e73da7b687e1c2335555aaeb6c0fac0689c8bd2f525971996aa4b409038d968934233d50bd02ad43b9f466580d193de87b9a8f74192833adb3b6198071a65868910b31a4cd86891062391c66002c8e3302449740d5f217d87ef9a72174f42db2885680cb71ed6b91cc1c66c8c39b2438c90e2d3850e116e38495e1c02b225a2490b4d9640968305a44e781a31a7c34c964285688d19170a836f1ac069132d0c17c6b348b9510d41b8c144789196429002d0c96b8f6be1953 (by decide +kernel))
    (s 91 (k 8 9 17 0x5264f87c61cd7bc6be6646db76b91a6790c7c8d90f5e31cb8502c638f2be5c2e3ce59ae571e007231feead7323c731447e131e6d7cb85cbca14c0496d9c3c89c7c9a1d172b0b55820896035ce9eb962f562b9542c4d2b6fb31917636cde48fc242f540b6cc9733dad1debabc380edfa75f32022bfc80e629cebc51f3258a33b97cb85d7f299e87cb25ccfd403c1d8f368900680d22fab29aa00723867f9baee48a3d7cd156fb337af391a267615df471855bdac15ccd0e8c78268a574489d97f9faec79588e568cf6c9e5f2e37dafb235c19f670631cbcc9175141b6d8b523f6bc66e3c7538323db24523e4aad3a147ec98b2d50b23f6b29a854393216847e976a47b8e8b0708954f408b5c91f84601149567a451162fbfcde48b866acc1e57a4df232a5976a61c15319a91a17ab840b8eac15ee4403f1d8c461ce17cf87e53ae8364ba08b8c47f9223afcac3c67d91488c07ca006b0e8eb79a11e8366b1480c478d10ed3a1160585c8c369519255f4c9d79aef91275cc47c9c67b5856eb5e86b85791b67d03c8d77aca915d251a0031dafdd458f062975a35b6db3801a253af43b2c96ce6304a1fb9a6e0d0f59ee793b5c564588e96b82a09e1406d3794008ec6db4a680159ac47231a61749c29c99c68548b53f2d1c4763c67a3 (by decide +kernel))
    (s 88 (k 8 9 16 0x4681fa7069b9114eca6ba0e99802c47390a50c3428cb8cc5f8313f24eb92c4de9034743fcbd733c2c5627a1b2403e870dc7c9539960138387727179b21187365b002bf186d5395072f5c172d18bf0ad48770e145573018afe489bd013a4ef41cb0596dbe042f0833822b01c3311e387fca9f19baf5cb6daa7d4e33718ac2b0c242226391eef4ed66a8396135f69d189a80188c39eab11cf15b8dde982e0076a0a9e2b0703d180dbcb0cb225f0b53967198ac5c88c3bce2b138adcb805cec7a931b47c9ed9760f289c6192cb8de9c30c13964398ed2e644d56f9ecb9666a23f25ce1225b74292cb36384d9e17973c6bcff26a5cc1be5c316037030f1392e757392e59f44d6e3488e3c00c46cba2c782a6a311a0d9ef2844c867a0284605c8d17aec01c5b0e38ad5629c854038dd7a7dc0065eba16c1c689577a28ac461cd3225e022dce0b2682413aad1f87abe3199d32cb0c2bb59ca6759a6449f27112685a2e78ac47a335c6e3b68f8cf6759fbc8b7a3d73851db8ce8b55a6a25ec9911470b8ce491146c36da4b7450e078ba086fb3acff26e7f2badea98b2051d568e4bb2cfb3ae72a2de051715973dad66d0e3b292c8c2ed5cb5ced38d8f858571f0c39b8d5ee136981cb2dd6d0d8f55c501f0f478fe58bc59cb08a3e6c7ed70b0bb7b17a355b0246d70cb98d3 (by decide +kernel))
    (k 8 9 15 0x89bd799c144e031482d1f25e1347ad36211c4dc66e94ee8525d6d054e684e3b0358a79320b83cfab9320b9459a95f8b62a420c14b98ce4b648515f6b2106cb7a879458cdc7c3bcb9ecb23dacbc67b79a26eb72b120e7f993b571eff993ed1976a4b646160341d2d75bd4e9709c9d2e102c5048cbb003d1d2d7202a1725b859d7f962c9695ec7ed6f933c6a4e77d2edec5e8cb9badd575a0cd8adf147c86972b37a97e68cdd68a647a5ae50e434b88943b8c26a1c4b759b19b2743971f998d1621cb927d2ccbe18d3fca1ec7835c3dc6c963a2d0ac2e1bce16e38ccacd797b1c5746176384d70bf188ff2179ae120cc6b4d0a32c47334c30051562e15e16e30581ae17e3e188d15a00d5070ecb21b9c05b34004663cdbd5342740c345a27b9a2ac4c2b55a51f0a41b2dd1e16f5a6572c3bca1e320cc68c78a099f433529a8cd126a8169996e3e1eae5e140a0f19ed6cae7c9c56e149d06c9266149f46f7ae518658a0b72b71bad84cf42f8523418ed406781f47c31a605c4dd50efd941c345d4e87bd173c1d270e8701e2628e03101872a0d7a3059ae4c358404d32660e66cd19c73d4c34c91622264c7dee4c6b2e68d8fc988f964b09d66f460caab7cb2e683e1c8ed4ab8651257d0020ac9fae5e420f86db513628689320a5cd57c32e7b5da81e8b8774103456c57b2d2bd2b2c5603d1a4d06ee402452a0d725509266cb15e8deb85827d42be6890aecc19b80e70a1793a0fb344ec3bc1407a3e1828edb3c8b644ecd578941c309b54d9a2e65ed749a4d9fc4eebe367a1e290e694c268717bbdfc2abd19731a703 (by decide +kernel)))))
    (k 8 9 16 0xfc89c53c39cc089b8c51865558b32ca6953dae1217a6d254ac1baf4cb93d497e0eab12a1817e9c38252f8a2e40c5417ef6017ed654d54538046d5623607233cb162d5679622efc2070b140a238541c36cb16332a7b598f12e46cc09b78f8c33f055605b8db69e68f8c21a54e2b75ea0d4e735a7cae3773c83a9dcc9874371b45d16a93499ad3dac72ade934b8a2a65ccf3473cd1f19b2d374251d8b75e953856214ab712db2c454f0b85f27161a166ad9c654f421980daa1ee7c14e8d599730e7498bf1be10cda18168d50909c944e29d18a44bc2cb2678a746f9fbeab854025e38762d3c0cb9c2b9ec50ae7d570ae7a2d1d8b12f199671d1a5314125a2d139adaaa6f5db466b5c7f58e44fa18b2a663b18a7d2a4f4d876ab5fefd373bf4a337186d13e37dbcc70a058387b91a88c0e6b233573d2bc18a5b2e4c58dcc763167890027c62e787e92efc24e030617fa5d6c5659c4e0cb982e093f0fd2b5cc633d2dd7aeb528cb3ce3725bea17b965cd2fc1d0eab040fb46a6c0591f0c16e25cf0ad2fe0236466ac7ed65ce069b7f2a7050627b52e277eac2c6763fc9725bd9f1951c4dabe12ee1ccc20e4654fc7b93ce812d974f03dc896e4174e25b1785fe74f5a38d4063c583b17b9dcc062f6b55f499f01576fb1d0c183b17a32e72b7eb6816d1c0b310a5ddd698eab074bf295a0cb12c14980b52f8ad7357e804cb2e703e18d3 (by decide +kernel)))))))
    (s 117 (s 100 (s 99 (k 8 9 16 0x21473a791df324d58d6ab47e1b678fb5300c0cb736bc6ba49a46fccc732b8694cd237ba46abb623529fd724f5a9334facdebb48bf1daf9d6f0a0af9d0743e3c17e9a4150210a3f28ad0fc7c588c36b5fe73059f39834c9785ae6bacadf095220c9223a1bd6e5e246fe12509e3d0c8e2350b8304690dab859cd022e043f1d161b4c9e8ce2af46773c850c16501a9cc269f286e5a2d6a124f9d8d16e7432c86459a56f01b759f7755386d3af890b1aec6cb72ad4c92586d4272cf2478d58e56af2cb9e63a3f07ac73c32f55caa3b9604fd5cf8bd055e04a382d05b57d0f15b9b9e45f8c72e9312adcc6be0d5a56037d62f22325562372f026890da35c962f294de1d57432186d92751e637a274fe1b5669a48f3052037911f38532ec76a800964b5470db476e39f4b008645f8f6bd49e5d45bd17e73cdaf8d6b9ad9205cf347f9deacb05f3ad74395a7dcf3e712689f3d5645be5e880d654c1772f5dc9f66d5ab5ac7257a13d75a519a68f4a348d623446a56f5faf958e07a3 (by decide +kernel))
    (s 119 (k 8 8 12 0x8d1a42e55178371cda8d654dd2542531ba40ed9e1c5604d568fe3a67bbd715787478d74a9dc557bce569b700e636cc527263038d72590e92ebc704bad16359e52bd2c14be36c97338ac97304305054e68a6742db980c10391c540e94dcc6b92c46e945f2ba463526d5966d997b6dfae94abc9667c533aed4eee5aaa7721916c9200b4d2dcf94879ce564f9219c802b73c198d5067aed33c962301be4cef92a19feb5db25aaa957721a9c32ec51076daa5e0c3387018d76325beb030c98f13251df2bea2b75b55ae6f45ea9a31b97606681ee7cdeabe5c34adeb (by decide +kernel))
    (s 120 (k 8 8 13 0x6e4f2d5c5807bd68b15e37573defecb9e23c759abe4ad6ef02dcf7bc92f7b9ebb5cf11f8d6b9afb2ea0913d8dd5cf7afab7573def9acc6c9052492506a464266498adcb7556e0c458481326e88122b8490dcbb2c12149244d6d66eb26729bbe2b72d6b749cd450e22dd7c58aa958d16287395d656f39a4ceeb7adcb31d0ed347b1b9f1a2b9e1cc5549cfa3a2d073ec6536d361cbf1dd6f973fafb1e711c27cf0a4cf52dcdcf419168bdf63690e206b (by decide +kernel))
    (s 121 (k 8 8 14 0x1668819be884e35ce4cf2591ed60928b2c4eb2cc0e25f25a2e57594beb22372d86a5e831589c9e2b628c5afd3b5626e5aa992d69bd518aad9965605e2c973a3265e04ed728721cc4f6bc71a4190e869340e85e29b8eb45bab706b1cf07533a2c0c6bd2dd237a178aa490c566f13baaa41980c566f3a003598e4b6afd267f53159a38d7a5a8076cf2bfa064b9c89e9283046f6ac87632db0233016b9bd96c96a86bb6d68ecadcc49fa53b811aacb856e2d60305a0b686dc73c8117e3 (by decide +kernel))
    (s 96 (k 8 8 13 0x791ae07933a57e9e004e932790e32071bfd3a5928de8a674ae4bc42bc90de95c149b565933b29831a9cc924322cc6872db8ab5f25f273ba2a076714088cc69d2298dab72cd2088c8603a9aca61af92c16bc8635d8c328cd1a48fd79244f3598dcb7541047dc41e485deeb77a935669ebd0754d9279badd50799e2926ad29aa44ed52a834660309ad788d5a19a26e581ec6034b69d16b158206583181f8256f5aa502a51bee5cf3ac49b2b9e22cb24c50cd9268c66e745ac0fe98ee149cce6e99d74546674e59022c9787e3 (by decide +kernel))
    (s 122 (k 8 8 12 0x2a5001f808dc49250071cb22f4bf4e5f25093a43a94072e868a5965abc0906037acd2ccbbcb6f5e4a75a0cb69d00f05f2b512bde3cc16a57032ae1783b752cbfeb95e956cf555ae369174372c9988d19ba592e92d30c9ed5201dc6b33af3aaae54880e05811cba1d0da3d9e0b68eb5b9e791025c144596a3526b335a2d6037ae2b5584b9f439cb54e506e7bed1180d15cf108b749cf1175916896bf8643 (by decide +kernel))
    (s 94 (k 8 8 12 0x11b5942fa5d4d0a4103207839910983355b094a9659ef258e60aeb2b54997fac06f5aa40ee9038d7894a2301ba5688de15dc81ba93a4b6649d8e12aa85ee46f52f4b25b1d78660ea903a9694d15998e5cf4a85a840249b07c96030664b27ced9a40d560b8da0752c4bc4cb01884029245520c112580c6b7acc67b56fb2039ade1aa8de85f4b24fd5f7021ee4b04c9509833f4a92c5274b3196446a536af0352bfdeccc72e7a524dcbfe8060cd550b95165d3f580c6b7ae2b41b677ab3c0f197bd293dcc6aba4f5c37ca660f458640f7bc068983d9e8a63b18d643 (by decide +kernel))
    (s 126 (k 8 9 14 0x2d42b94d49a0ceeb554526714839490aa2aa53c4daaa98c0955b0da678a4a76b6a0581114aeab0de0a4b31dd60ced4080841d5d8934efe084d194956b5b651bc563ce54af8a0202033419cd3e49e1b46b4cc5e0b05f5e8ce76aa519cd62301fa81d592a245a39b143cc0e830c81c476345d60f5926e4942e4911c56b5cd68b590213395abd497515bab575a5171294833b2d1553213394837acd5e04b4e2b5ae86ca8b55b2dd21c0b0511c981559902c09659edb242e8b132a86216b8ac16c886031cc1e2948669f1554a87958cda10b3cc1bc2b338532e4dfc969dd60b6ef32ecb56aea2b8500a588cc6e5daf9e215568c4d76a618baacde22d863429e56e992c154a52743115a371cca56b7da6381dadaad6e93199372e87095502c1604174cad65655d6556cb84810116b8acb6892570cd574a0339da8ca1866c66301a2d0504505331a15e0eab6ca1f93a40795f0d2b (by decide +kernel))
    (k 8 9 13 0x61a97a2a5e276264aaa95e564a279531a640cc692b92d151589877b5bac935780228ca968a64c4709aafc922d4b954f46702d7954b32695b96a98a06e59052f052f62725daa1e3260c8235532256e5dadaa0c132795d0c0b3c9e52bc4f0c56a373222932b315a56599e6e7daa3703f03cd7606e0cde8412d1b820de88c9a5795d0c098e44e34fb7af3209c6fe145828789c6f92c12273ee900d12ab02681d07c3e573e8ab357812d56b9118c0623a190d924c3c8065b95a7b9f435a60b416db15498c903c56e5d0c0b256512e85598adcfa1813249298d5ef59cad1589941cd16eba1b96d992ebefba634cfaedc900679a188df27b4683680c96d9e57247b74f005351519d0dcb4acc67910628e0af7056980df2871ad143bb8d658a8e739425662a020e2a75b96088eeb22c8763 (by decide +kernel))))))))))
    (s 94 (s 121 (s 99 (k 8 8 13 0x2cb1783f2a556b54b9c2f8186db38974cf802556cb4491414d86f975a2757e215b9d5345eaf84f9d8d12c5e3861167016a88fcabdd6ce7cd399ad75a2f57dac1056e37582f185322c3361f825fd6ef74a176e106a6241e60a85da25b2e91885b9d8c81f3549031a2de041f25aac1293552cc1641c6158d6eb2424548f37573d177e60d63db84079d57ea3354bb2d9f04e381857c3 (by decide +kernel))
    (s 96 (k 8 6 9 0x22ea7f6c570e69625b29f0881b66652986d160930d8807536558635d8e93e194f698ec649abc7203858be9582ca8d0b649650b52dc643 (by decide +kernel))
    (s 90 (k 8 8 13 0x1e6c12258b14d9e15071ad548fe1cac5aac77ccb1635e96936ef82358ae35aafd25539a130d57872a3798e4b9544d5e7c42c68939916134ef01e8d0db2ccef30b36cf22818d76309b609783531cd9e14c709ac4e192d771e427b786c4e151cf3866f4501c284c5f86d4d299aa2d02b2d8ef360b4b8745e0dd243e12a784809ae968ba1e00ebb2d1a2e0b17f5a2d621e50da2c2b1ad522dd0b16c0d949775dc5429466a024bd1645b8c552bb9ed407ab612bead84aed4c48c72b6a14c06acd6c379b60f2a18bc4eb192ee38145917e3 (by decide +kernel))
    (k 8 9 14 0x4b072481c6ac61982c4684d73df20213d2d52f963c1053a4c1f25b4d3e0660f01c1315beea0920781ced4a01e0b4260cc54484a8772769aca9f8775d2656a17b1e08badb27a138705b17ababa5b100d05aad085546559ed56293c2885acb25a2873d2c4b1c8579273bed2af192a92331552519254eb5578e50b52d2e07cbe93a110c93620186d3ad21aec7abe0a6f10d0862615cb25b40f24f4b540f52067892da071673cd146f6272580daa2cdd00de68641981d07f5b4dabd094803170598d147237e8db6e85258e6e949b261bfad2ae6fa56a212eb71a8d4265ee454a48ce068b4961ebc7bacabacc9fe04ba4cd2293efd2c4c46dd70351ca4af11b75f2956ac37112798c32676a60c9e84f5448379adf1a982ee331917d62cc33f46b4768d38d29eacf7a251a16236ef19b77cd34cea8de63866c34ce196a6841670382c2b84a15f1ce0a84634c9103066b1619d5b2d68882bf503fab9c2bd5f1659e6abf2c42cc703466d962a45e9703ccb1e294e647a0d2231335c8c580d9748c0d7633573829ab8c6b7cb658807ab006bb2db20a559aa57d242c5449a8d051aecbe1b2d14b110b8dac493d8a0629d51ac53c34198db2337c5862c8b82e2b (by decide +kernel)))))
    (s 124 (s 99 (k 8 7 12 0x10e9ebb5cf55b21b2592d79ae733e250bb81035a5a8cab21af4b7965ca2ba25ca4bd2e16a92974496a312cd588b5459911ac4cd5eb42d68cc46e960ea856a381cab7176aed61e3e463eac16e1160bd6170a9f4f33cab731aec6599a33911a8d7c20b (by decide +kernel))
    (k 8 9 17 0x72c1e149ae7a2e1aaaa993427a5cacd73212c13aca13066aa0c11a51bdcd17d2e13cc97af9a1299312deb450681d103b533caf722f141a7cc6bb1ee5ab9e48bf1c367454a609ebdb2c007675e7b94ae0917fc367807675e6d4d2681e4f5232debc031ec625aa6cff791724e73611529af37295d78d4cf381f4a096d9054272c8b843bc9565ceb37a98ea3ace0ec635e968b65f922aa4d038882e4b3ca939513f8c19a6553f5a575492d8d79aa419bed4224d5e01ec704d4c328df4a0896c625bd663451cb9de896ade04d40783d10992a968ce06d9bbd815e6b7c097abe206a3878e8ae325f1e0d93abf5e267038d7092e0b0ae72a4f06719a64d15c787ec9640357221a31d8ef20782cd68f2516f49f2ecba481e2dcf367f96633522fb20cf32a15cee0c7a45ba3427d9aca33c015ad7038ac15383337aa6b9851896f34cfe1c46549e0d54ea4e3fad1548e9f199dc30f063374f7a04c97d267e848698663b1b0d4747678962c40a7ea1c13e4b21a85d14136346637a61c0f0b24a946673d7c654639aee83d54b46734d14b3a5ba6bbe85198c4b07d632e78b39cd56e3c190d53b1d66b1e6ba331da07866aba4e5f257ce73eb847b58625cd3eacd6f5e350e16450e1f3dda8442cc16ab0552d4b0e1c2c4b31c2a70507ea070da0761e141385c859e4d52556e3b1b73 (by decide +kernel)))
    (s 130 (s 93 (k 8 8 15 0x18d2ca9e7cce6a90a4066359bf57331276910a7bab1597c8b96529e6549a9e5fb55aa71489ea5893966295521a2aaa9fe5f16647b80c9f61340eab5dfcf00f58a5684f20136590352cbf6091d894e5354ff2d89b93c5b2b59f7055a5da335e9ad28d0b5596ee2f26711e2934469ccb2498ce4216e7d58d2966b64943a99cd6a862f29aed0cf518c4603c1e65d8e45be016432c504f330352c96f9e09c1b94dc293155dbe392c0715e225c06cb395a7dd09e9c9973a5bc9f7bcf961976719f3dc9ad619ea72117758c34c75ce52eaecf07035da9dd0a4f0caab9363fcb07d51bb16a4c064afdc956b25bd40d735501f962a95c04a91311a97a3 (by decide +kernel))
    (s 128 (k 8 8 12 0x173728e9962b0dba0b9f2992cbf945124fba1682e7a586d4afab25a0d63d96936484b41b25f5e66558ea3c0ff57ccaf35200daa3efa148c9e966365705c43f56be5798118e13f5da68b093072e28d0b61a2e7a2ea931fd6258c7155798166d73a263e668b57805acf5413a503a2ecbedb6bd65b5cc78a339c77c1abcc8b219adb654d054e60356893a6342e4b8c810ad90b31261a650883567c12e2f3040b21b73 (by decide +kernel))
    (s 133 (k 8 9 16 0x859b9102595556b60cb5de07911794ed7be43ccc6a9c466b746c58a4b36592d43dd2d6c1eb21a95d6f613de166e9cd06d979973d8116cb00d69d4f74a69981999ee64d79d2df23da84ca842df795a61e67334cecb6670922ff4cb4cf3284c8b62d26af1abc3d7d93337ae2b01a8b75b9ee113af5205834541a7cd4754908e56336cd285b4580a55a2a1e0bfaed6dbaafd742d1e07c36d9ec86c02ad8724e14164f364beb0ca5152a7a1b81cbf25e73cc327b6c369454e5710a7724cf96bcd99866dfe6412ed7a6b54136fc88b62ed60806dd4d70ca138da0362999fa89655e5349b27b961911bd6639571abc4e68a3466a92535e40d1755a9a2a2a4d4d29a67b3f5a67ea798ae07fb367b6a6bcd144b31a64180d4d33ab348061a9a5315f104b25e624c355b0194977ab34803cdf6b82498c130351916432c8cd4a725aab7b96fb59205d999ad8a9ee9cc6ef3e6e361eaddfab15cf773c939596d8bd03162be303e09d167b2da45b0c598acf7f5cac15efeb6b5cd4949b976a8ab48cce85483a8331b1755b2fab09a60aa46312f15243d9744d770c3d522ed3e2efd06321b73 (by decide +kernel))
    (k 8 9 14 0x106daca97344a13d2e26b168a29b2e12bdecf324f3c48ba918999c24154b12cc7095241a49a2f464354928aabcdf6c0a2ecb12219250ee78ed518970ca9f110e58b73cdd5f7cb84342c7691753eab9775a32da61c296dce562a54b9bd24dcbe49b986dcc88f5436f9781b0db9911926eb2cc122ac36a96ae0b66cb599595ac0896ad29694f2b9570dc7a92e36c12085fea36ef4541a0d3270581b8dacc2afeb41b67a67eb7da7c55524a739f125de979b5355aa55dc4b249654b6e64331aac51ed2e699fbe7ba2c06a6241b440bfcf6f8c0d9549349ad5c4b4b31bd26516cfa2d545ff67a2a254685967c6d4d14c1704b21fac0d12207dc5f67b4769042f036dcd87d59e62f2e5a86d2e7a59244baad5684cb4dcc6a138ac26897a1bf404aaf417362e86bcdd2facb2bdd66e96e5b4dbefe2af42d0c598e105abdd76ad5c7bc27ce1aac89a8d86abd02cc1c493f4471a1649b2e2b34c54876d34ef72e2779a2e5f9d8c38190c14397e0560ecc06e860edc5980db55ad7ba91cfb3e97e62eab8493b4442c86dce26e9621b46ff6bf96696e798c96c084a16831fad5f038b9ad4a70515ca5cfabf417362c55ebda9df03a5a3d469331ac2af850b22709d084c867943b0050b439e7962d80b335ae79e58baae1050b21b734e61b56fb5d436b9a0d01b24f574bfad56ccd60a31dad5d1285dd70d5e0942e064399b391630f1ba21b73eac8b (by decide +kernel)))))
    (s 133 (s 95 (k 8 8 13 0xc86609597084c19f2f2a3366e0af5ee8eb323165947ab05bee75b26cbe9c6647ad15eff0aa85ca855e8a423957bc76a53457bfab9e7259654fcac928b959254f41fd63364fa5f186419ea446c598d568327b5314a13d512e444931fd76966e642da61e9a252bdd7d342b86d11a9795966c893449e9eadd685833c93e39898af64632be51e0318b818562a8701bc08ac98ed227ca2de0715965142d48f045f3eae16f0e2f95c46df0799d6291382d2e5310f586d51a4594d1447e331e33dd2bd10ed22d97e8280f1adc643 (by decide +kernel))
    (k 8 9 15 0x294e0e653a35263952c2f1b245b587ea6d536212ee4fccd6f58a5eb16dd18c96cd04da2bacf324e7d1857996485716e33d16797658a4c66ac445cadace56e5a16b8ac523ddcbcd22d8acd6b1fa3c2c96b4d3cf9735b4d0a0b7b0ed9fe5b25c96b8acd426a979262f468ce062914b025ac7ad2961592486a96dcef26ba77a68b5d3f5b29924949e18bbacb335a169864b66b0b2ac53243049d0a4fc09639ba63c86c970631d88c71b64f8e12d9aba62c2b1ce170351aa93fd540f27fcd7535388527a36931c07adc5d6abe74549c715a2e1733d2607278e5c7a3551ef44aa4fbccc2239ae9349e125967838d86db1142f32838b7ac1587022f1dd7a933a2d9e450309b45c3689b235b700b5271c56291a44ef81a150392c33346a079d6e3d1a53b5d5d1a2a4f7c5fa2cb058bf45b35dba782ee493cf3a771a732cc5fe3466aa4ff63c687bc2279ac5786571e0893dc064494bc775c22c3db03658085c9e2aa79a9d6219666a314b926e3d1a8c86ea2595c69a6f0e32678a5269b85e8da69904982aa9e644512d1506aae4a4c3fa7f99c9910457eba752ef9fe78bb94ae9d4b8676cfd54a89d235ba7868b4b05c0b0909cd08d5695f9fad80fc61eed420b32dadc41e8d39bcd14f99cead44912a44321d82ab428ab120487ecdd44b2b831a68306be06a414fa38668e9c8ecc12442b81a1663649e69ed92f29831c91bae8de4b876b8461e6867398568b9de732446724c5e8d49a4d525116d5074c582c5f84ca60598a4c1568982ec78540d46b70cf27b12ad1643ca6eadc756e496a46272d76a3779a95cc72788fc783 (by decide +kernel)))
    (k 8 9 15 0x55557bcb9b722691ef2e4c4f170389a27da97206b5cd739d3c4f25ac47cc5703ecb821ea55676cd73e10deb1593debc08fab95d9a4b78aa98540f52f53dd5669f6446439acc65b5b86b41bb8f18ed412ddd7c41362d159be1c849e2923f8c472b0055158bd5427afc10c29aed10eaf5a8d1223bdfe3eafb3e7d25027c4d81ea48b90e6b6184d16e47c1adcd1b9e13145c839ed21ba8f2af42d2c6fb6bf9641d49823342b8390d09ac4515590dc6c59a8ac5170298b6e6a9ab1643f1917f9fcf170e108c33a72bd574f85f0d16b9e0729931bd55ebaaa0f875951bc781c57891391f5922e581c10d6a9e197304c0c2d09e34b8355c3c48a93e6a504cb34b1350f81c170d0983385f23dfc1178bcd6666415d103e18cd2ac3c57a98211ba5865465cd170e09667897381aa78274703c2d8bf522c2e3c6916cf1d315f0e4ad23589063170d49a8de3c9018e33da341963d49c246fd0e3550608d62fc6a311a2923c69578694f52478d7051c174911aa4d96078f0615b2da4699787031497392650a08da2639926e35515e5aacb9f8f5235c092478d704a705c644e1b78f8cddee42322c96f1e230b4c891147789abcc6bcc8a50777e65328381f0f4bbaec7789abcc6f59ba3871346fe125a2d02a2fcb1df4b1bf95f235e8dc70e5036cd7966e24bf2b17e351b2fe7840e068541e4b11a779e607e3c190e8b (by decide +kernel))))))
    (s 121 (s 96 (k 8 8 14 0x46c24865b672090eab54a56e3653e3a99d94f8c3eaed5c08852b01e2471aec639dc80fc60952869e4553bb0cf22deab32f16ef6390dd60b1c8f7520de54dc749b6f6ae7ac9f74aed446c386ef21d8c72c71dac0cf84858c07e302e93081149c207a267d562942e040282e521c840b2a78c66ef02c86e314ce4b8a9519240b21d8c96c5add17087898ef8ac59082fc645a2650489539cdd11e4373b2588521cd92c188c605abca004643b1ca908203f8d4b (by decide +kernel))
    (s 99 (k 8 8 14 0x2a5c71e1226551e560b877588d8781970351bd7ead9181acd52ba26ab73f0e134353d7ee4fbb950d86891ee7c6ae1435a25abb28b385caf8775a2446b01e60b024c570eab24b1d13c332c2a0643d5b08923d1e868f2af0a71fad1eafb1dd664d135508de7ccc9488b42bb92a4c98b44a248881f9b4daacf86404d5254c7a24f8655444d139472102ce010e8629338111243850210a27578ed5bd40121a3c8665dff497eab17cf3aa3382da3c8615b8c52890278e3449ce812f54512d513aae93f7ca58689219f331ac1d7aba065d8d968ad48ee5b4da255e7c4e74b05ab6b9442cf156bc50a818533c99c8757093e69f045b615accba1f8c8b (by decide +kernel))
    (k 8 9 13 0xd6e817e9df096ef4e6ac2491e6b095605aa8134486a704680f22848a8b2a743a4d17bbd48ce146a55ca606892521df9257517788d6103a481643bda94462b94c642898f2af442be533810114b2a6e3446f6a0f724884aa38d72f1760fcc534794b0c6879d57ca87851aabeeb3e629bbd6f601c021327204228ae1588a86352dd6123dd06cae30c9f0470a9580ec68b446a1feb2555e1b166a634d7ced4cd529dadab3711e2f9c2b0a71cc66a1c08e706c6f342ff1fd6336839ccf4aaa80c604f173c288fc6c59161903c5204e8e8a4a142cc982b78450885698c0be5e004dc76a4798b199315a0816a488b745490b22d13141bf868d23eb394e2a3f0d598e47314c6f304a2aa5917096542f86e309a0073a7c531bc76930c68a4a2cc528591623bae93c0a688a1a4d1e0cd9ae9244236516e478d3d7c4a100e8b71a25cfe30ac11bed689cfc3a4b2d31a278775eac57b22c98c0b4190e0b (by decide +kernel))))
    (s 124 (k 8 9 16 0x2f5072da43439c1d860c1c954bcbfb207c2e1f5c16c9a3f0610a5b5418cf3e4735c944d6c3c2ecf0e065cf15cfe254cf02d8b9a8298feb31a085353dc9af8ccff5c170d1d56571be66414d55cb79a85cf34371e2c97d2fbf14ee7b74ba0e5d8cc623749686066c1e3bb0a18138619ac9223c55a18d3c2a8397e32e645aa655cf22d5309eae120a4589ee5a960fe508146139a9d56dbe5e0b0c172f070405a2e1cab94136f99244c119ad381aae541604e8eab0dd26d505e05aab1c8fa385013e5a3a3f7a9cab45c19254a0b31b8e16fd01114ac1297cb19c38d61c022d7a49e4fb917191a52cc7a582d2e69fea638a04113c6ad9e57093027e8d22dcb07ebdb7a4a7305a04d8743b1fab03c98d4f254eec9027ebc361035510e34b3ce57ea13e8ec946554b31c500ec639b601fef040a4b82deb327d9f149b192b96a9b067ecf8a4d8e4b2572d89d26b204b380f2b95065304c58256361eae671001b5cb71c2e7bd6635c78f5446bd755997099e75cc825a4d5be151b939c768978f064ae4498a03e11262b0a4bb572d898ed72e443a5df14071acacb259c0d9916d7104fa6a7742f11900658b3ec9904b61d8fb29363992b4d502189c724b82c0b054e00f503d874364807b9e26c4d9ac039fe3d4b0c1eaa29cf54066b7d5c607b0ec62cd133f039df2a4453980b1b9f55c11176b57c139c94b3a59909f04f5fe404178cf2b781c688a9327b9300e60be7b7edd08cb355ce58fedea84b0cc1663b52522c2956188d53e302ec6a5b73 (by decide +kernel))
    (s 91 (k 8 9 15 0x1561622a605e72e704c370487311ea795c615ea9504fa321964b2e31bc54288e45c166a079ac551c099935522e4b9c36838311a26838d190c1050acd48b0413e781084e4382d15582027473583c138d5609eb3278b04e73c88827ad183fc7d913d5ec902cb3e08b21b730190d4aff7de4009ca90186596da250346c5b6dfbdb6e9d8b22c105bca1cdc7cb99c3c33c5a4a74f96800c1873118ad4489797ca0047a32182076cb121cce45eae6d22a00933a100c464382f546f12ec91205d1035acf6faa1fe9b0c86faa0c8b0512e441ce1220278a05481c15d9ccdd2e19ead5f0a3454d6b9ce8d0e20c4b0522c2ee9ef5d5aa72b87286297a0188cc7eb471a95fa2231811332ce5e45695af77ad749b4ad6441cc082b6ef31c5664f56eff5bbc46e344bf58ac0e796222c32358a4abc3d5e138d8a13c12d6ab120186580d61cc1619a792a1dcf71e325a6e637aa29925998a48b11eaade1922d5a600c47558a43b90da6ff90e714ea84b3cb841bd78270b11be448468ca9eac6455000c470598ff227d0e5f913b13251acaf539485842761817090213ea9504f77e074c84fd5b0f06b9ca82721a9ce737427eac8b2491785c698f2b421380f5740d6436e763 (by decide +kernel))
    (s 88 (k 8 9 18 0x21aa73ce0dc2ab1fa702e292027c4b110d1d0c12142741e3d4b64cf2af5217b674703c5d390dc785b658bce17a4d33f9f523cd066b87a046f8092858483c62304d52bc7345a590506c4c29ea42fface6d91085bdde144371c167b40f46ab33c574f17e2657590f12420b73ea9e4466b5cf118320490a738ae108c528382fc6dcc06b0438287302432962cab2642b116dd19e78f0e715be440973ee0214abe8eef1492b968331831cd5d399c174153fae722755001df464a8362d66e0d5101cd574643c2f105c00c959989c144b57d52262c45ae10b21dd64b84cb4cff592b168382d1aad511779650663b542400cf70533b131676b6a24c06c52d7558ad9cc561b58ba0ca9828287ee68cd0c5d39daa0b59ee0a21898b3f59eec48beab01b962be03b96509680b4459b2d1615361b4d423c8f3d10973d39ea714460362cf202d4398cd738b703ecbbe672638438e36a68b9d0bbaf158452113346436e679a39ed1199ff2a7a202788822eeaa785a24e5a73c7ab0513dcf1143bcd86b65f702411e7c679856b510d169cf53d5a0dbee04e273cf223a1d13aac16c1e0866813c6498ef0443b4f829bc504436a76902781277973fc8e976b115139c243abb52cf969659a2e87558f31db856bd87ebdb3226a78522ec76562e8372d769e4c679b667933b71c9b176cb90935db0973dce633a6b5bab29e56f31b71a9892eb3e6ea89b6c2dfd70919e24761a736c99f568f21f5629214332c521c1498d6f861b5f8b3856b51bab9799bf5e66ff394b93f2e07a32e763 (by decide +kernel))
    (k 8 7 10 0x25ac7e001a70582ff25ce66d072e7370633407a721b4931e6680d63d43504d12493adcbc969b0e95cbe9f0b2e64321a471be92f5aa80064b68f6a0305c38d7a35ac1747d7abc084ba72ac927b506db53be204f464361c66bbe08c80f4f85993 (by decide +kernel))))))))
    (s 100 (s 99 (s 118 (k 8 9 15 0x3c9e6ebe3c93c3c523cc9238581a639969a265b408fcd0fe9afc8489e8f078ba386d3498f7ba9ad7ac56da8b30e3b3518972f8bc5f88786581962b5eb91e2da5ebe1f65f82c51a33ae07597bc54cbc6a343864e2c54cb0ef97ae47eae5e048e190da18961737496bc1baf1feb25d4943e1a8dd683664f0006851d9a137505a43a993757364dd5eb427a5c54e64fa7ad7a1397e192d721f8ceb41d2cde4709b45f4856d5fbde6a598521284acce69d743ac8115874f58cd7eeea659de393a7ae46136af7a9bdc2af17690a7093291c4a339a85f4a6a17c675f0d7234f58973f0f466cc86c91033c6bd7d54673647a771dab569c1691c7bacd507cccac6034ce40fbbe629d5abd18d70d5029960ba7b568e4675ba488cf84986a517b5b8faadbffaa89ad38caf329bbce6eeddc8e445f17693ee6563a1ca6afacbf31e192b73499f235533c269cdaacca87c59a4cf71f0f6b (by decide +kernel))
    (s 121 (k 8 9 16 0x648ee0068ded5ea64eb348fb18d6a6ab1e3e48fb3acdb38d67cdd576d8c29a9ead8ebb48b32ceb4da7decf5352f0cb032ed48849da726b25699912baacc6993197fa7968b72d800da6e8485b99b3027b905e3ec757d2edfab5cc962b235a1385cb99fca638b05a62c608d715ca64bfadd3ea969ca58e64e8b219e4f81b6ab6e006ba9b28bbf2ab3e71709f276e539757aed02695f8e87798bc9bb23848b7bab029da50329f1cb8a2b65638ed22ccf91c17560a9509b385009365aadcea2b8275054a365b362e9b79be36cc49b2c575ce769d3960a4736717430da47b5b582166b4d58d623a4a171da6c402374b256a0696d5e2b1d96d98ac35db57991b302708f1abb4d1e09305a64aad9559178832c874334b779db42d50e6c1190c7bc2c2b1c09b53297fd56cf7944332dc7c30512550f7b01b78936d5fc3acb8ec013e51a94a17a4c278715bcd84ad3325174311b0bc71e6e39c9f7b190ca9b242bf531c69ceea191bdabc1a5447220a4ed2a1adc6759a4cf7015c10239c1b1f56691ac47a3 (by decide +kernel))
    (s 97 (k 8 8 15 0x15d0b5fd5811206e769a3f2b779bc568623b1c2df3d2f40279938f195bd87085cb11b23aadeb24c25ca8b8f849908ecba390decd4d9abaa188d860b038f1c88e8fc92615322c26d5e64abe7e8e72c75daedc8874a4a2aacca878ba1c6b955aa51f8bc92b7af8604f54b367d0df2c366ba27cde4e9c6e544231acb2741c87713c82ae01164924d5747d9a85c44e6e84bd550dc517d991f0c862b475a75a39508b6db0aed22ceb9180dba9da8535aed9bec6ea39619148f974f42ebb66fa004d2b11f642874ea54a2d94448f87e3 (by decide +kernel))
    (k 8 9 15 0x24b9fc7927878be7a563f07ae47e950e2c42436d06ee637ae172027e588d1ee6509524e69a4d97d34c6b593569a9878342da68e58113c3f0bcd9d12c7027aa432a7a3a4f87a39b6140ada3f770a397c5e30bf343e132e17ae47d9e1b4d16527828f46759a5468f394b508d21997b99057a550b4b9e359a52bb0b3f89d64695c37af125b20ab4a75b2e6f35b4567a570f47e5c0dd43b9938fa3ae70116097bcca4fc3dc813546fbcc0a3f0c86a3a593e863aed93f9c8b44c511c6bc51303ecc8f8675fae9ec3f67ab2c08daa7ac46813a4f021f96830cb053f8d7efc4e5dcde273ed2e7d53de70d9e14aebbee616ad4644f97f9a43cf16bb7afa10f0f59f0dd272f17bcf73d7d0e044dd9c2bb7b3867e946acda6d9793ad31ed5d54ee53923c8cc6798db5523aa62dc766bb64e75b0fabb520798bd6b8cbd18ef2a7725db05e36d5757797ae46c39ace6c2ca4351c2529978aeb72e86bb5afbcdd10d4e69b4b71eb72c6b42f520cf792c15cdd117636abc2bb35afb3b9657acc604fa7eaddf97c757d0d6e2158d5adddeb3192409cf372d53f5ca4bf4df821205dcb5a95a2374bd2a81fd97e2272361933d4f2877b3adeecc13a1d5e9ad28e92eac3f4910d3d384f9de96b72dd7afc5f3917a9e1c8d0623 (by decide +kernel)))))
    (s 96 (s 97 (k 8 9 16 0x1e5c20f389764ea50642cb03ba8d6034a80fe761ea877a5f3a0c8b29b67d54af127ddc0174bd97c603a5b3c88efe2c14ef4c914b77c994def9329bc49853c53adc7b5d0edbb1cb6e8f08f5a62a47b002dcf193a45bca05b8c09a674f8cb8d6b9338beaf2a8d3e7a056a973580a6719c25378cb8c0be1b4c1526604ec6f97380a167eac5116b9ecb1af564437d02b6b54b2a0e64590c55496a80aa94df41865b66f45919168b57204f1241c603f188f939781e042a659bd97c624c0f69110902cc9f71004c06b59679397dd01ea981e406b4594982ab423026c37ac15280bb298d0511d5964eb02642870fa91680e6a54df0ede2302c56c3776e0a075ac56cd6b9da118130513ede43718281e42e40895bd66b79bd977601dcfaa07419288fc7c3ec924e6c374268fb22302e1d522f8013dcc3776e8411a2321f2f0f1953 (by decide +kernel))
    (s 121 (k 8 9 17 0x1a6d58f0911a66b32c148f17c317b5603c9ad439a56ad866941a3ca438af46e3a4db026b5ee1860baac76ac8763c5b1218e4469c57180fc7e985680497e572ab5c39faa5f24cce0bc7d8eadd6ce873aed56986a16c5c7349b6729262945053cac268015b6cfc3967b40f9ca501361ba7abf894d9308ac38f9862bf08321b8e878a350de58e44658acd3af30751dc6ba4b57a5c397871d62f82eadd4eba1c2d48b615a61ce102f16e5294df0914568a87e8c864358e4361228ac8763b75a4df7ecf126d268f2d40795db365b6a87c730af94c093b7c59ba0c6437668a47759bcc62a4761ba9172371836a07b67b3719bc05b34569ca499b0df26233a7b0e6fa04348b8c80c8763ada8b236632549ceb5d0654571c89bd870aa5199d0e56f1cb0dc6032db37c522d7282e4117e311d24121431cc2616d5a99a62faaecf6eac1d9ca52b1e6534d2759963b569168b16a2b82754180dc7c305a3baa1e524dd8f1921cde23b18e5d62b416aedf2a6f846893f8920ecc7215c445657ccd0b1cdb7e4847b0ee506f02c7982414b71953 (by decide +kernel))
    (s 89 (k 8 9 13 0xf2073bca89df4972545262b473cd0922cb132856b9641bacd92f4d5bdcbb503e56b4e93279e686a4eab35a55d6f05a230482589b9faa071acadc69504ec3b1929648fd501b1325cacb3aa0361f8c3984df0f781f556f03c85c8249b52a33d4873d00362614e16d803e5769114724897b2d55ac06835485b50995c36b170e7e322dcb027693cd96cb8be5e2f5f4046c32cd890334428c6bd4c9f8633618489d542bd097e175c572905bd79d487ae92e311ce67365ce587b9226cac385d7e30190c86c9cef5c88c2bf531da6b959ef362824f0ba51f7e3930d9773a765f1b3301aa4a5f1c8f07935ceeb635cf8c476dd2af8672984930cd85272b27a90b6d938fc6f580c9207d04374fb123a593e0cd681deb6570231ad56ad482bd97d40625d2ea6cb5c8961c6192c821f0dab (by decide +kernel))
    (s 129 (s 81 (k 8 8 12 0xd4a3e27925ce66f45c1b0d56a94deab4554bc1d243804bac878a2b37c96478491c08a9bbd089244a598e872ab79268e630264d09af5eb36432499c0b7ac54abcdf43c6e5ba924888f6ac3eadd54fd9cbd09cbe5ba339248886a5cd6cb3953cc743b1b2592a591f573324f5ce50feaf5492a7d8d532792486f5cd6631549af5a95e529d598dcbd1439cd6c345b38ac33665d117c2465b51b9cd724651c7342c647dba9bc928ca1bd6631cb07bfc48d2b (by decide +kernel))
    (k 8 9 17 0x1e51647411608d31580ecf657bd32e303a50d68d901293a2cf55b1c61ab4c39a9729dca970598c957364c94efbaf52a5a2cde348dd2900fd27993cd63469b3f57c6031adda6e9773e04f78bb9f00320d9a644532481d06a961fb09b65c76dd607d4a9635bba70b600899eaf1c6ac9205c95abf1cf3b5c0e40b49519929de2ceeb25bbc59814b3e6c345b5aa7e0e1bae08e69a7c33785af5e604cadcb34f6715ebc7d9466ccc33415334663d7d5aa68ea97acc76b0565f9b88dcabbe0a29d9d8f66fe089f3eac9314d5b8c068b37aa40f6cd5383b2a14a6b958201c97ca080dcb4412077a0265b5c01dab61d8da6a96a518cce52a5d982cc695ad6992205a045b6b367c45ee75473e14d3877ac07090b1f568a03b295f66c366993ec7a432037aee9c2f2d1e12f5b9609a39a5eb01c242c7d598c93cb77d8c122b5b77c530dcb34cdf9b7282cbae09d5ea2b019d61945c3c14730482dbad868b37a29560ee886693bdd6ef8aae779507cc32a5d7ba40f7a6ae6b01be48fd7be7a8ca6b05a40076371ce515ef2083409ab14fba873318e40266d368b3402e9ea4d2439e6c3c4bab9dd6c7d5ce6e80b22e46b9dcf568bd7ea7553d8dd61374f5b97a97a91cd6ea49ebe49ef72c6b2a6196586924376296e38cb524d32aa3b37380f9719bc030ec709ebe68019fb6dd278c345cf608b91e8d0b (by decide +kernel)))
    (k 8 8 13 0x3c9248fa98abbdcbe2f834d7a73e46eb77b6d525890e3a4f65d8aca4e5654dcb861c1c299e52c37af8257e59e6cfabe3c481746e60f2e34ac173c68d2693a7e3061b1f84af06c9bbd5214d925504349272b2a619244be5296c982cf9e031a694639c57e636699f334b9cab461027438adebd5b2f779a52bc147345ad7c1053348efeebdab5f64df6dd6c3e19a66bd27478167ab20d2e7d1a5345a34d7a8f574fe1af32c169073ed7c38e92eb74e5b5763dceaf8f5314e74ae870911a6c8fccd3f5f97cf64c2990dbca9356a334a52d78394a2b9f95faca9d775fa924599f77da7595357e976fabd592529cb0da793ae336515b5694c87b279e549b5f8324b9f294ae1926aec6f5a1603 (by decide +kernel))))))
    (s 120 (s 90 (k 8 8 13 0xb9e1779e4927dde818a52dc7e593794b80ef75a0543bf66ebece8ceb9cb9d4f7ad57a9bf868fcb81da61365ea586336286b19b0be3c68b91c3418e5ef93c5524efbac723567a9609258e49b1e08beac153b903239ac13a73f65cb1ad0ba48e468ebd57a41b37d8cc6798af813324bdee78dfc1062361a272ce8c8f3c89c6b4c911f7d0e7f1c33668b199ab1d27851e934772f722325b450b37d1753a488d321358715b8f2b2c95e87ca68f73e87291c88ec659e6e87acd9bf8501a1e62b44296e30e7aa37f094d9622e89d5c4fd968aeab449b3a1a0f6b (by decide +kernel))
    (k 8 9 14 0x1122a0a3cf6b64b0b1c327abdeb5489d53b5ce733a381927b22336605b2e9e0e2a23e56cf0d07b9dac09b2ea9b34da47f1f094223e472929a7555f0d060a6c1cd8f97848c47e39ce1f554b11ba324bdfd9d19d7aae597dd3dec90c95737f0d1f970745ef8ccd3df23bca9f37d8d5337d9d6b4593bde199cef10935d8d0b11f2a1ea53789ecea9a50ae2399a1e2a2752dc7b598d165304e291c14e83ec9cdd2f0e7f160be71523d0efce17ae47abc33ad102350fbfa9f1ce05eabdc87704b9cc6a58e5cfb121ebf2f120cd688d62368b7384de3d02a66facc10d605c3237ad174f9bf81260baf9da859535b968b2961917091f8fb327b0ebe1054b04c98305c245cd76311c205e8e0aa90ae239ba1759021e659d3e6f1cc118d4b718e6dbc965f79fac544e05d8763dae1f3d5ec913d2553c3bac0b24b9ee397808c099b3266234934973d068c0cebd50dae59e74e6721a05c0c92e483f2d19ab4c2506936aae80b1adef848baf64a14d7e3a245ebc335cbbdc94a6bb188c26d5e8703d16159982828f302dc7aa04e528cde234163dae2b (by decide +kernel)))
    (s 123 (s 90 (k 8 9 16 0x216b224cc30853be2b03c32374b8bbd73ab47c899b2140d3bafcb447b9139eefd4a8e72fdd06996e1f267f8e462326643615a865235eb1da34a551e8ceb51a6932f56b5e35deb44a6794ab1a7a3f2f5695e49b1fd1dcfa059a3c4e74789ab0a66951eaa4d06ef59cd4245350d3f2c070355320dfa7d650949d2c450fc62136ff4557772283beebcce9e0745a2632aa9cd94c955aa813a1a4d24c4362984d2240cadc73b4cba1126eaad3064568b56f5ce6f8691075a25c60981f8c0709a5f3ef22332c95c6697ac76ce4498ed0e5965961f8e47a3789c577725df0245a5d34351be62bc3a5ab3ae3379ae6a1f3bcd85de69819a647e5aaad7ca21784d97fa8afc3a5ab018d341d646facd550fc2a90d12193ada6412f55432c98d6ce967cccb438fc51729415906729119cd0dac92ae8b249de23719cd423d7cae72488fc60374e2e2f8c4799327a00e391ce6e81bb0d76e1b4ca6bf0e3d1a85d574bf083d034cd98ad360ad3650c768ed8af1499929b371ecd3651e14698264a388d5473446cd36a6dd662359b43a9a3422b71e5749063a4450c680b47b807187355c59192d8a3be0526af3274364c5e207bc3179970e5f1780dc6d98bc69a0f92601b3c1619d22ba502462bcaed4af738d00f03555ce969346aab95628011b8c68836af6b (by decide +kernel))
    (k 8 9 14 0x1aa94d507ae5ceb4232cde72b6bc95cf8baa3401ad705ed6eb5ce94d455ff56a06e44e7958ee34cd383596833718d2811ecd343d5a9c7fb573e58d32ad80c76c2d7ba4af0291ba4e6c80a6c12b34e2d04ac69f97e37892829e91a6037af3397fd62c319b0dfcf9cd9789173a2af339901a5634f470355f3d2f7bc17c65932413b7e4857f3e06334ebc8448d540bdb25267b8f6bcaf5249403350f237afebace323576b026c3d55581ab40e61b4c99252a0ba181faa49c511897aaa181385f1a39902697bd66cd56080959948330e6cbca04f2f320ceb303cf56775ba416830122e86e305ef957bc09aad1c8b3279f594256439cabde04cd9a56a965c3bd365f2aeecb4751dd78af4adcea47cb4de8eb4426d6831a64cd97328734bb74a11ad64b666f9635d0e694a11dd6697bf45162bd681a6697bd2b85288a6bdfd9ecbb30a6958cd3097b53de694268c69f9703a522f0a75fcdd57a95a97e81a6ece17ab2ce8fad13d9b4d81fc494d5ad7a9f4f874a5681a684de6a12818fd3a00bece5ee91a6d5c0e195e62171a765e1eadd28ba509bd7f58cd06e3356fa55bfeb60347adab4180ea68174408c38574c355be5aa607856bb0d3199605c21403837026e319a0dc26a134b44cee36ae1410251dc7ab47abe1409a0dd2d58d3dae2b (by decide +kernel)))
    (s 126 (s 90 (k 8 9 16 0xb2e913d950c54980dc4e63059af3e172f854188d866905f2cd88aab50b24933362334ebce8c883118d74b6a05ba6874b150a23a5a4817432b85e2bae9526e002e922df8b6ad0b853da05b9f4a07d071e5f69badd2991ac0fe26ae06cae00fcbe2bc2dde0789336759f0cb1781e8b0326d4d97b9c499ee7101ed4d29dae57b571824ea76b8cc825d85c6c8bb95ed479d135a60b4e9c02d32625c368b7f2b2cb2d4c30676dd2af8a906acd815a4c98d68301c20ad4036ae99615913966e3744ca699615df05865322dd0d03b01e6b4ec79915a0dc4669838e60fe5a3d579c2f358371198c86b541f528334cd796e9cbd09d2495a7d59241bcd62361eab574afaab4c15a8ef45008c1980e475983d66ef05a0df424d2235759bae07e5926d2d5da6ef6a8180c16c3732e336296b990eb20ed67d696a3dcc9f96335aab31580d065378fbbd86a1107a0d98d3 (by decide +kernel))
    (s 87 (k 8 9 14 0x7ad5e94e7f151c86b9e8724b571f4a35f47033ac92a43b5cb85a5a0b5d2cdf40c6354b2a84c926319a54d58d381d2618572eb5dd390d341f960b68f4ae3acc2b96e32b0db470dbc5dd633436e0d4fdec3b99561b5085405d2fde34e2dab95aede142b9f30396e96ac166e0ad3b1a570d5e6009694a6acd255aa3b6eb6ae2c327dd2b4a7e9c186dc097d8d0b19b99cbc0b450be5ed5d9e3359205d66b395b56b5d2caa136a1a7698571a2d72e5a34d2b66e3b6eb6a31c0d32b5f786d79a34ec84b6cdf7c1aacf896f3272ad9b2d92b590753bd9786198d3a6c9931a75584d85b25abefd5e6dbe1d70a944638c0bc4b96516df3ecb74ad7cb6559884c69813a4d2d6509adf95d64f9592ad6ffad83cd320d36ad0603a5a945bec6bb33a24f5e6445ee6ec3acae578f16f81960b42cd31c2a6502e5279b2d850d92c30332639c2d7b4d6cb5113ee65582fdc8805ba6b2b4e86b5ca955042e12c5ef3958978c85772cafab2eb2fdd8995f4b59a6cff0c34180c14f2a5359e6868d04408d48301d8e551bd1d9b82d34a1709333182c095d3435acc9a5623 (by decide +kernel))
    (k 8 8 12 0x45e219b279924635e46dde7941f1e49a513c6ba0e4675c8d91b233667904cac8d2b94b0e52a488112f5acf26394b0e6b45cbe4915866c4be860a1350b81396358e645a516cfcadcb0548c8e966013bac668cdd2e1938968394ca509ad6574ccb735b83766792fcaa15cf874f006414272312e16abe09ad2b1a7e583d7da4106e05cd6e932ea952aafd4c5d66ca1d6756d56a931927ea0f249933601635825b40ba298e6b3cb03650ec68c1f59ebe5b8118c14c01187234561595bd82a548c735acd46e8a639482d1231993a1a5623 (by decide +kernel))))
    (s 90 (s 129 (s 97 (k 8 7 10 0x7c9d3e6c0addadc6eb5cf7cd92e7cdb63f123b8eaf16b8328b56f98aa534ecba1ca595c74b59b1fc13ca51bf4e7021d624c7277b9ecb01c26800d32f5912f45b2ed7a5bad8ca668b05daf4b25dacad32073adc635ee7c0a930554b73a2dbc8aa96e321da2db1e0ab72cf56421f0de95728580d73c852c39e974a878773ac8b (by decide +kernel))
    (s 121 (k 8 8 13 0x14b0d77caf8af94cea50a67f8618b38506f0d163569b2c5619164cc19becfbda55dad8a738df2cd123405c357dc7c19443543cad9367984ceb7ca7a7cb8c9e44ec8498337c82ae9753f55424c9980db6f89bcfc926b69b2361c2e5e9942e184893266a5873b59165d22f55436512f0c5603ac8ab8c6b41ba580ab9da895c106735a266a2806f9927c831c635b576aa56aa595bed6aff58a96e7b3c19bc680157b999ae302d0b65151ad07a3 (by decide +kernel))
    (k 8 9 16 0x2537de14c989774ad068c6736c5decae58e6cb91026d1c0aeb0190d9bf520391b0e9309d39759b26099cdac32268897b2bcb0ceb01c560af7857b91386f90cd3dc98ecb070e075ee890260d8e86a5c2a9cd2037cdad864547364c55564ad5ca5aaf99254e9953f89cbdce1c0734fabdcea6812d1ebb7559e66bc6639d56970813843363c00c69ab3ae92e48ae54b7902c072592e530d0e74305a4563318e700776a34910eb89e9866eb87068b4eb324e0d134d4b45ba447925486ba2d668172a9fd59256ba291735d8c124fd30ce27c9ac9d91385cbc436ab70b04e6681675c2a960371ce7af9a33a2e2f56034aa6b61e25179bbf03bdd7560445a28c13c7eb91149c6cbe301c8d0b8418670a341cc26990287c337a708ac337cf5f0b8cc07352f95146bbaf5619958af451d248aeb8cb852e8b51abdd15c6e9e04a1d169953c153e19be6eb22ec6c9eefd7da9d6648563e5ef4dc6813a4c634891775c2d833a96e5ee79429e2b1c186f7445f579b74f7498e72c3048b9ae464cf172acbb792bacf365ae546ae6cb33fabc5a1b0e19af0cd7bc893badb2d01ac089e568b05c91394a26dbe871b1334c9ec2eb3ad96e074c889dd026cbbcb0e2b0182413a1e9866eb53c2b962ae7018d683 (by decide +kernel))))
    (k 8 7 12 0x91a0c720ee8af346ab018a36ae97102f192f631a68e72e971e5933a59a21ea41ddf69521ea4d5e869ad35ab43ccb11bf46759a54fd1e5c8d063907741b4aa36af103d1b18d346038190db179127a9b2c0e4a8965ad5c8f412f8d878942513e5abdcbf7d075f90ad8018d60364fa92af90dd278368696a3f1aa2cbcb3a8ebc5d1e5e36b8189b6ab443a8ab26031a683 (by decide +kernel)))
    (k 8 8 13 0x8ca50aa293372e13cc336573f1586ccf6b84df761bb798c0b0cc343dbdb245ce80e4ba2abb658196b5d86e831ed605b8d968cd5bf2b6505255ad19c256f326e5fa81cf335b5b0d18218a0070686d6e3026a954b33acdd70acdd0b4545bac99b0d85667b5eae716bf298c1a1816f99bc019eb2634c8e5b0a1813b1a66ce0741b37d9d09a5d6d02d24c81dcf04e9284c19d64960b42c48324f74b8c96c7b598dab258481109a5ddf509080ce6cae34b5a709ebcea32e2af8cb37026034a8c9d38dae87e3 (by decide +kernel))))))))
    (s 96 (s 97 (s 120 (k 8 7 11 0x14976ee70232b9fc7c7ec8df4922e2d17bc6f11b249815f55e8f9e8dcb851a85221ac2e2f9247e104d3af2eac47f976f29d2e938425fe447a3b1fa89017e5020275e3563e5b0438709eb35b8922d11185f299f13549f0fc723a4c2d811a25c548b76e21c605a2e7b047eaf0df30ded6b11098950c098cd76e21cf49b190f6b (by decide +kernel))
    (s 90 (k 8 9 16 0x99a3f644807e2d58d643454eb88c8b24a04a3df59bbc0915ec84e3dfaaab11bc93209d3ba2da1bd45315325dfa049816393a09c3b8ab9c4fc34645d975269912efd95df55288c2cd2f0ccb1e7d98ae23449817193a11b25f870a36ac079b436e89a7a7b909e1367d0c7281c8efb8e967e98e347988f54f34cf15c390b33bc499e4ef116580c978a80d6692e71f4086b16795395290777cb9d0b8cd00074c4645d8dc6d5fa7b909ece2ad5e289e4f7a651276403dc9dfab67b5ec58d659abc099405d20c542dabe1d2b5e5c89ba78643b95e84d5b164a418285793093b242b54b42c478ad7a1e4ce191723a56bd921cd3ecf4ad588e320433748bbd8f7365d0d132a3b2881ef637da7789384d9c26b576580f544fd404135cfa4d5d81ae1456d9e84036bbc82bd4839b168b37c8d02322e54cf0532a184d4c89fab02229cdd20c542dab71f0f6b (by decide +kernel))
    (s 130 (k 8 9 15 0x34fb2b3f299bc79814240881a6b568b968dd4de3b512afc6035ab7180cd2006acfc4bb8e58b9a5e9956458e5afc2f8b8491f84d7f5f4ad7f29739ae26b90d72334e9f199a619102b56ed7180c6b6b35a0ba0b95db3db690edda48b63ce26e9f882c15aa7f17a780d2e0b7e2aacf25ce3eb2adcb9594af6b5261ceb297fb13bd56cd0eee494a4c0bb4d5e436cf5ac212c7bc0d35bc5558738cc17124ac09d0cd245b7b2ab24fa26b9cd5e0495dae13592e797b5a3a19e4cb9f7e1ad7f8723acd3a7c2c06c5eac8324a717a9abacbb3d6efd00334c8f59ff3e51efcae3840b09ae34e04d69c30922cb9c249bc2d5ec088b9ca51ebdabd9a3c02465abd67fdcd2c2124597320ddd6d73aa04b4cb88b541312e268a0308cbb240bf27f3236ae524a75c73236ac836399399359ff3e573fe74f701ce540be595c2c09ad394ca7d6abfc8962bbe213334d666ba1ea41daaca88b2e7ccc54fbe822c205a5cead72cb23f9ca569cd7aa1de7397816ca8f57fdd6804c07081e43792030264340bb5704d728ba7937155ae6b0573ade03f5ebed69310f9ac011755e645684d939716b9acd3d7b2cd6c37db779df19459af948dfa8e99d7f33db293e754b4c0789d791fde1681011699330b12e9988e52547427c64e846cb37a2d589303c4d56f392ef23f2a5b35c26c8d1021933497311cdf693c88e87c98ca056394a52b3267dd1021971180d6b24c17c512ca84e079660804d46bd26fe480dab61fad8a09feb40b025ad1da0313dabc2deb (by decide +kernel))
    (k 8 9 15 0xa6b3199188cb2e725a18163378f7340e2725e1d0d722771813a4c4d93b17aa0789ae79188d965285232e297e1b56eb52a72f5ae5d687722cb295f8fd21943f0872acd8f357ae106e80eb1c907f9214c4723050ee378a44117b5b5699abc892a33204ee72489c0e954302ef6fcdc245335a94f4fc65b78e4b752c59074282305bbf8603fc8d003be168ac96c5ba4b841fe4853118654b867c7c391ea44fc12b6ad46558cdf3b2edf477a1cf8e1817db47bf9f68ef21b0ed6c5bd356235cfcbb7d0c46e251be813ed50c77a5fb13a371813f5e0f5f6795ce84eab129109fd6f884b3fc53863cc178e6a45c96d5d565973fa76a868bd7aa47a17f9b84da02fc6234b24b6eb8603464ff211b991afdd268837ccc978ea4f8a478993fc09deb57869580db203e67870b508a471e08b6500c3dadab2accb11a237401eb295d0c978f19e1a00fea95d0c09a4d03b1e7b46b2cf0039240e9cd59258a4368500e1a936ad72e353b81c0b09a147b44fc148c4036afd49586274afc7f935ab58543fcf1ea5fd6abfca561dc08f5ae7f2274afc6395bdd6a92c9686bbca664e75b0c52239339cadeb93a5616d5e9649a3ae51bf971cb2e9bbc0fc3fca5743026295c8d6b94ad2cf30e12d533d213f092d7277c2dacd2762cd508049cb9c3526d588d2c8164ad5f26409d2bf1a8f33c7fca5f43f48177ae52274bfc7f92c8f30656debce9d991a5605dadb5af457f0c9753c3b2c726364bc09c064bc35aef2ec3ad492e4e00d87db538074a25ec88d3235b1c89c012eed3ee97aba723c2dab32c4b (by decide +kernel)))))
    (s 94 (s 121 (k 8 9 15 0x21952155c6b75bbe962ba5b38912c978a10d864a3447bbe544854434b9b0e1aae5433a8bbabb38ac59a2071a25b75fdc76bb331a2c2a9ad8749b3e9587159732bc694cbc52b8f08699021ee6780c732335aa06ba563be468876342f96109a4372019e480d6833add54ff52e64dddc9df64d924df15153aec985361c2da51521b8c548fe324ee64bf76369acdd6ace2b5dc869cc5429916634ead7fe4a4a512f199eca8be321827dcb6c56756301ced9c897a784d51be426b8c8635b16eae94eec7440665b10d2cd1491c5429b0f152a6bf4916e92e15e24406bd2d142bb10cd0e42c4a32ad1763104daac668115665a2dcef8b6ffe58e784e162e43546a494e938ac31e64371e2495c6cd63b58156658a541240e658970f2cde00cbbdae94a6e33da478062c87e3c53ad53043bc9737c91dd5399170357205b1e9bbe5f2636044439ae558ecac5d37d5304301d8c46eb89062c6853095641725c12ccb1495e2984ab32c1452a33212d498cd19a04c72ad163b2d3242d010dc7c3 (by decide +kernel))
    (s 93 (k 8 9 15 0x9be721ac5dacd065c68c468378685232f8cb28ba352165eb04e81ca623c62cf066b7c31ee90a09e1875924c19c332d15a74a93bcbd19bad4a50b2f6005bd60de4ceacc478f0655ea58f11db7869346b5d18f49ac7cf3bc81f295af2b39ac37af768318f51a4dd0c7ea4462961c332cd6c6dca5bc0949ebe4ab0478f0625a2c3d585d30c9d70bc97719524f301a43558c5880754ebc9c9ca438a4deb09b434b3c24b42d16b035b24c580d47cbcce2ecf052665f679405a6fd714d680c52f58d6ee9867c21ef4a405018a48b25d9ade65110f07a949e0064b40291eb9e7832af5227eda07e1dcd0cb12d7bb42b7ac326b4d6ab362eb6c2c514c38f5d2d11e9659e06b4d6d66c33d4d8b5184d8ca172788dbaec3f58ae51f11b59b62ccb0cd50d4d6bd6c4d169d49e85b160c4b919abde5951d9878665957a9c9ba5bd4267f0c4b2c831455b40b70641560c812f93ab73f04ab7a05990d2ad164096c4c29a28572a9502795cae20097b232ad725404f430f06959cd5be06e1d4b13ae5c688e320792a937acb3ea04071daa5e0da6ad15e24077ad29e578a90b7fda25cf7d553b13cac383211b4dd37b5a2a254cff9c6dca03a4d00a5e0c464a67bdf91fc112b2dcd1eb92c0681e47a6568b2d77a992cebca9295a007835c8edb4d92ff3a6ed340e0c105824a5e0c464a95a116408deb61a65ef1123416539825ea6b04bd6a4798801b83465b6e6bf089b25e982985acab0484d7ac4b01b1763 (by decide +kernel))
    (s 89 (k 8 9 16 0x7656948b3d599d942b86d13f56c3849160941ac4431ac32034ceb7a93d62901bc79ef27b024b1655bed30c76212d472ba18f107b44f6382540896c5f0ccb957bd6f01af789ea599e73a99ee2059d532bd192b5956ccf07abe2bbde6eb5529fadca3911992d32c79b2bf71a5190c06ca09202345cbc92433386d13b0fabc70f693ac12234ee09eac8b06d309081f72db67f5183eef5e3779e6cf95a4461c5675e20ab34572f460c536981c19258e4341af588c06834cf871aec74aa70af897add79468ab7da2912dd4499cf46cb34607de6e732ad464a65d2c27ab157e0d7633ad951449cae57191a2db3dc49d2406579cc946909fab01522f13bfab1a29aa429af594df180cabc1dedabd81105725ecf054ce4555f57db6a8cfecf8c180c464a4032c78658981565912c828e12c294498ba5104332fd65739baa131501897a1d655e0f87238cf919c558b857d4dd7dcb60a7718cd2a91c649380c7a99188c13e78861d5b901bd74a27e33ce4f9561f0d2b (by decide +kernel))
    (s 129 (k 8 9 15 0x173c99a31ae6cf30031a751ee07b3e2b35b3e724731a972a0a9ebdce8870348ea7a2f568b35d8d152b1ce1ece7b6ef601ce0b18b32ae481e258a740f52c5f1ecc8603dc956e44b25b4fa2cde02e990e46c33db55dd845ce6e555667de45bd560f92c7bca965c12f93778a6ef51f26a8ab92258a6ef19b15c97095e07b8dc6853c665c662f520cbd60f8f0603253553e725ceab8483e142ae95480f29bac4b91f2c770233f785527c26781ef58241b8e7135dfa200ccbf1a578aa4e3452c0b9e2d527322c33d9c52e6c3eae26f64b9dcd1483732a99175638dc08bd795cd709a6ef52b4de32f5f2706c38ce1dea2b1db6b558929603b1ad60972325cc1864cfc155faea4c625c666868cf6b587193a116430c95093a6c7eb554e9b1f810abd489665a2f467957aeaf07cbd947c3d5d331f67ab452864a0eb455043fedaf449f76295737190c072b408125c1665409708619452199c76953290d87d5c65e9686698d14cf2a61cd679955afb2792198c137df5a2ad5317df4522d90d8603b5bfdc322deaa99e0b5b14edebb9cd921e68358b4f725190c8bb1f666f4551a6753f0691725e270580e7cba3aaf94974e41b0a157b933c9e0e8c4b11bc9aa84df62e4964a1cf418e13d792f5f6b57aace99162bda5bf4dfbc4de2e19caa66758272f52d864391caef0a8cf0703d7e2c69549e1cd2c185efeacb9634ad0b (by decide +kernel))
    (k 8 8 14 0x649552f9d9bc274e2b52b5c3ee54b93678aeabb52ad144b62e13ef6a993ee14a5e0e5397b01daa59f7c14b15d8deb9563c1257924ebcadba91896c3849561e2be190d2be958ba50c897c3e58eec34fe3534a75e4b46c5d2a2d93f4097c332cf3e766fd9318652aab2da8a82278813d3c5ebd92465586433e312f06e3478fdf546b723c8254c3c1fa8dfed7ecb64ce8c5ced1cf11f306ab0da25953d7638c810b74a28b1eb90cba4b958d174e8aa2c61932b1e3c18df6d7eb9b26191bf13a33a6c583edeb935d32e7eafd42cd145b2f5587eb409c87431a53a53381ea52306d37af3ab1bd72b412acf4057a5ae49fe147c321a1607 (by decide +kernel))))))
    (s 91 (s 121 (k 8 8 12 0x3d47367750a79582897f5b3e567cf54cf75b1e2d82154c92e723d8166eaade121bcc86a16a31573c84164cf728d91139c8715ea9287721a63b1ee7c7cb6086c5f29248e64958c90dd5ca0b31d0c5289970519600792ae7af42c93a0999164371d66af3009974a79782d03d870a00cec5a649bac3cbf5641cd31a168b113321d8d11db63122573d8a0be521f8c462984916a88b1873e573966c66384f237b8b0398aa1e56059e4566f13d8ed71446e321953 (by decide +kernel))
    (s 124 (k 8 8 13 0xfc86d8ac201cad8d1b25ce15d86a50f01facad8fc07725b3ee7abf231a0c1c48edcaf52c302f0bc1838439a0830bcb46d687871c80dc18425a315d8e0806f58abd77213c32e505fe5526302cf3197222df21cff2058ad15ff3715b8389be56b81567cf96ff05a0575d3331d8e14f363dc873608e1609b157c2d812e16c39f0598deb04c68b3044be5dc8e403966382fc623 (by decide +kernel))
    (k 8 9 18 0x86b33afaa0490d6390c0bd584e1e09eb54f8d6bb58c91fca94d26c17bb5e9d4a37547c66588e72e796d7bfaf11e8c1a160912e27ea70e1ccd689fca2782cc683463227d0078b7c1a225e1679a3f14e693d463c3a8f08933b66f1a2aee586d61b65378d15371da8248bcd7a364ca87331a7a0ed448c4205e9f0bf2dd62f0556ee42b15e1317eb1584addc9eb0504c81dd6fd4a0dcb05d1e0c064ac7d9ec9e6ea24f722da55d8b9beb2c7d0ed426bedca8aaa70575a001ad62b75569cf18927b90a95762c8bfcf2e1425e999ea4e9a3364b0eae15afe1c664bce51e50b9bf08a98739cf2a17d9418ab0c2f575789d31c6b825d8adbe70a44010755a4d00e343914cf2c54deab12c93342612a0d0bd6afba9bc12f54dc0795c17f91ce17e7f9d33e5bad1044cd268e7085f78422c1a0d323d654cc7ab87b90a8949f87b13153219f545b81f0bcadb6b6d42c970b618168ce6876bd225bfeea6b84dd7e73654cc0667d585826b3f09dcf8c32576e67475bf86184debd1f0e3c66f2a645a168d0bcdbfeea6b33b0445bd91164cc8623b1f6713a0a98015ba9c187715a6a54c198d062906056813ca985a262afe593c0a0b0cb823d0fe587ab1593f95c73593321a3eb84670679838595b0850f849990fab856a76933c2b7faa4cf97f2dde85e17f3e571a2b4a9873f5eac2b7f990c70817a4e6bb1824199d782d93c38b798ebeab070615ed7cd539aec7899a26e67618405bd7f903c8812af042b487639bf960f01f8c4723 (by decide +kernel))))
    (s 88 (s 121 (k 8 8 13 0xcda0e73c96d61b9c0bb513b178cb681e08718bb1a204a3d4d73e8e2189c629a38a40804e332fd539392ef430163aacb2a0ca26967ce1cc559b8160461c2dd585f1a8e53e0cb9cd8d8b2ae320473a4d13f8d46a5352b48414e39ea92f8d97531597286f92542f188dcb358571d83392a1c098aa1354c64a04fc6c5c16795c8133cd25cf02f46e971700274345ac116b0e66878500d42e1ca06315a21901335a6b5cb6005b8e158fb195354ddfeb6154b025dea7d9d7354a8f73e2465cc938a000fbbdc7087356a82502eeb11dab9f470be3530be3d9d66e95842544bbd4fb3ae67350b88519731678bd7b9ed6c76be1cad7c38e962a5bf5127ed5d988c39ae71901cc0681775ee74685eadad8f140fbaf73a326643 (by decide +kernel))
    (s 124 (k 8 7 12 0x62d8a58ab542f5283c201e2d8d1ead2f8ed2a74392d03cab0b6271c0af8dad5f63c00dcb2561e0f14cf27b0a392e08271f0f1012782dabdcb15a8dcf357f56059e4aa0809d1c1699c0a780ad7f502d8996d5afaec45ae6358805b968b0ec70a2d3c98f15c9860c1b18b30cb02ac193c9509cb82fc623 (by decide +kernel))
    (k 8 9 17 0x127cf54492accfc16a67f9d9b89c46dd705ea89cb2b5ea89fc157a903ea8a8cb8c89cb3a3a3964abc7834413502fc705ea6cb967ab0ee8b9eeb0681cd3ae2771e8c8685c65c8cee784d1d52e30264932c057eaea8133c98e0bf1a0f5380526580ab94b3713a20913f8c2b94a0e0bc2cf2c7e089bc982252cd9c9e78837780d89c97393a17722f6b040372c102127c103c96c5a2db409b0c47ab418ad74f83064f6dac5822dca9acffbcad0261b1477952d360814a586c5fce998a757aaaf3125ad33cca587832524eb2dd6f14eceb9acdd6f14ede48799275b95016f96572e09464311a16ebc7c4d6dae5ca513a10eebf2c1209d173749e9a8d6b9247baed59b972af2a0207c37ba21b9623266ca20944e090389d89c96db609b6fd3c70e592e6c4dcb15bbf4577655a00c4e4be362e72c3419289c16da1ce7b967453703c7681c4e6362725ca56b81c4fa18bc2ec6a973c247265d8c960ff189fd7c34d0afc2fbb2791dd63bad2affeeea44dc60b4cf27b061b741c21d8fab756aeeb25ee74674efba1909bd59cdc7190ccd763a5b0cf18162342db69011bb92a7e5d2ee7c1531515618ac33ba1ce8c8623266592be32e4633c9e58ba582718137c9df0e2b16232cc9ec3ab651aec6ab58815c192d815f04f952057e054fc68305d4b1029b2d92e52c595e5945a75d0bce15ca507058a6cf6b5ebc770bc141f8ca9e1723 (by decide +kernel))))
    (s 82 (s 121 (k 8 8 15 0x62d812e600fb91ac76a11545128d39ecf95b0ed6132095d76b97e8e112eeac0ab3c90266a315b1dc2bfa98b610d0a79590f4dfffd29ccf8c332d1685e15fd62f72c84160dae9ed982643ee97dae8d8642c7437583fa811e751d78c119364adea9c52198cf691d86a90aeb7bab0c799291cceeac3eadc60da81ed98ac119c87c34cfaefcadb3f55a6c93399086c3b1e2d8dca5667bcb57a5a67d801e2d842d87e311a2d610d64c10e862b42bc7761eb8a15e39c170e2c1423ced7abbac86e3e1c3c79a939acacd4539635c2568c1a82a472c6b35e1d0fd62a8f88d78bc375dee5439a6f3ae3d17248975a6143759bdd68649126b4c06b1e70f1cce6a3c1ad49b8e16936cd86adde43b1953 (by decide +kernel))
    (k 8 9 15 0x7b6dd0c8c324f1e9596c96e559cac6bb69fd4dd33230c93c0aa0b11ad7aba06b5a7ee9544bc28bc0dd2756b7d2d1cd45fa987d911b27b04a6c36a9efeaec18c4685d2781cd5a94cd7e5ced1e14d9afb294757beaba175759238ac173598c123f0c464cfb3d7d82c9289f2b0ad1b9520d6ed36c9605796740965b44e1505cad5abffe97ccb9335a7587ecd6c3631addd35496741538ee4cd52e7b1b9ebcc3d664f0b04c7704e57b92be29532963d8fc60ed6cf4b05bd6a98e30ebf861b5ea3260e6c666bb1ee5ebf18395e1a160306282684db2e031ced91eb61ee4a9c81b3f02a62759cad92d4acd974ee0401d66ce64f5b0e2996c724fb572e0b5ad53e7b175cce09a3d87aeae42174a7982d6f64d54118c9988d520791a95481c43d6b95cfd37e4ad86393c38539533ec08d1105c96c4fb24bd9f094c9429e0fb295e480f63cae32578919f59acfd668ef4fcc6b078824400ec6c3c2d2b (by decide +kernel)))
    (k 8 9 15 0xf3b9cac46a8f241829f7f58aeb2b7a03ef1567a582deb0cb0e180e12540b4c905d6409d640f27b907008b7b08c81eb2d4eb35598ec76b1990b4cc81c022dec016c24c9d9d72020b31bd66a67a0080f72c3f188cf2c152545270a56292a8495335b0f04acc6e311b15c572914c7f1d09872127961d5aa4a6f02a6a4e14ae867962abd29c604e92e9a1ce6b3d5d1c46ae7ab9489714b12470c79b8eab2192a921a3884afc6db66f01eb579889a216f32f57d64c64a65f4013b662b44e549bc0253cac112e5401b94e73ae14a85cc19503db3a9ab4f148b97311b0e10034cb49680f6ec41e63b547438cd568338a8acd30479232bbc9736188f56b10c16586f34c83595321b294d2e2de25fdd32b51584d2afa590d11d0e5227d1ea7df03e27d04db65ab564fc806c5d8f6b (by decide +kernel)))))))
    (s 94 (s 99 (s 121 (k 8 9 15 0x2d323164eb90a6c3549111691ec685754e95282f818d74aa0cf1a55a2f13255b3d3695615b8c69ae5554eb92ae95cf2029b0c1849f0c8872b696066c0ad72671db014e54434e78b9e45285f033605322c145a430481f36c95f4b03a536615ca9016e0851081e8c6bdc90d0ab3e0779b296eaaa321acdd18ba1b300d815b8d66a83ee6563351db0346359272a0629b39195634cebf575cacd60699dcaf3652ae9728d877c00a6c3753af4ab59b15bea45b9b0eb35d103bcd29d7e4ad66c5674a2dcd875acd3259ba381a73549b15ba6d3ad6685f030a645baaa8f792208cc3689f9790d81e963b4ef80a31ad94afdcf290d96c99f39cab70da47c6c675893e4a3755166cac332f14d877dcd8af030af7240a6e29d703d18d362ca6adfe9c4f354f16c1076644d06a85ce81666c3ac28c3b5f4ba99674f171d2f24cf1660b12d7631490f1cad3a69fc93194d3a62ed58f8a74c3699681674a6cc869cc76ade73552b59b379a6d56614c8b4daa954d53de644d516e6c3ac6b1184d9233ca6e52dec936625a2dbbed315e2c319b959b08649bca9ce6ab38b4a5ae0b7514d1236b1e4079d569951c494658cd1ee42cf54890f721c5a6d52ee2492b0ae07c3 (by decide +kernel))
    (s 97 (k 8 9 16 0x148d25525eb44a561eeb8567351cdd10c699d66aa71bcd48f1a72c73459a91ca6e96ea17a8cc869b17f91a1da67ab0e869bd7c5fe47bf1eacf2d3ccb17fbb90d74fc3f8b51e2d8c5c78909e96aaab878d0cb42e0ced26b41834a3a5e232c2bdc8dfa9a5819162a1545f1367950371e74bc465e16993542c54398d3219d66b0735c2d58656306c8d15f67f455d25d469e93e80815c6d2087badd70af0b51b17f91a5a46b9d639c3fcb7ae4689902b449991996ca25f94e9e9f6dee9954364cb918ae169e9595769149d7baa2cd64f53c8cf68d49fe02f7a4ac4be51ac53ae358a75f0ba2e950b0f9190e566f14f54d30df334c52a5790c8b01a64634eb9f31553c8e958f7ac48735e176311a2642e4cbc4554fc5e2a8e3e8b1553c8cd5e92b12cd54b8d312262a85c668f7f015d97991ca8c52154592469f172a8417bd257035596ea053e38bc5b3d448d468710f1a643e1aacb75e2b7f27590eaa7b188f7245d7ba53d78c1d574f53d1634554af87a3 (by decide +kernel))
    (s 93 (k 8 9 16 0xeae4b489eb5da7944885b735d3f06230cade279ac910f86a314f1f8f0d97470341ae4b4ad609e59bf008d47d9d103b1fa8224c5c2f81e1cd42bb1735be4971542763eb555516e84ec30f0eabc351aad3522125afd5ef81f97b904bb75ae93f7b092b0a311a56cae5e072656b5089ad1f742f4856a304a9e970ea75ace6a8c3c0f8b3504c0c87b645390f86cb07d18d3dcf290e5726f77163975228cb363b4e9ea08ed4f7240ef14f1624c79d2fa64f33da7733ccc31625a678975cf6966789cb2dce585d3ea743478a7b2e997a6e4c8685c8d62e0a7f2a5a5abdf885992d2251f91d77fdd2ffcc4eb11997e994a974a51cacaa8e0699e2d3f95464365110b500825cac0ed2e5c8886658abad37b24a726993af061592de25be9506f10b33ae192a5bd5e55c990fcb41bd5d2846f5a0d33d958b75ae4d79ef5a0d33ec08f4723 (by decide +kernel))
    (k 8 9 15 0x1c35c9c527351af8365255f2e902b91b164b68bbf2af14d298d324342e46adf3415f4df4bf30489e8f066b42f4cc8e1524925689c06ac5f10d3e1d2f0d0a346b8b1af6993da46bda64764df9acdc3c9cd70f272ac54c781afc585391ac96a64d42426bde468374767925ab98f0ec1afe3428e58e5f81491f162cdd4a946e902bc4d2c9f430f87d387849c6964c66d9f27d0c7166a33ac52f9b48d6f5e367f171e8be52bec78825e85b850142e0452765a0d3bf03d157c523d5b187d5e1ae783d695f97078c8d39f0c8f93c4e7c883fd363e4a5fc4e7c8aa7bcc13caa7b19ede5be7e2cfdcc120a9ec78ee5cb4aea991344a170658d0ac28c774fa4c7e97afab5cb652b33e270726ab0ac8b54f0dd9f2d2f2a8ec6d3646acdb247a4bd3a4dd76b82aad225dac16b5e214ea639ab2af7218d7c28bbcbaa8ca98f6385dbade19b0a3c6eb8489413969588df539a7414b1b35b0f85934c91fab25ecf21aaf16cf2a4a9adeb91a1623 (by decide +kernel)))))
    (s 123 (s 93 (k 8 9 15 0x7a4969aa8c69e6433e02b91e2e96241e2ca83527e31c5680b74a5634c069b7b32371a0ae40ec5f299f958bd660d339262a0019a8c1a6e2966e2931acc1a6724d36a516d1a7096d92c060cd73991a6cddeb32f950664cbccb377ae4ecb65dfb90f6c8a394ad64b5569d68301e0cab048d73a74f252b14b9735c18d314d9705a991351ba7cb922364fd4664b4ac12e5fc8d58f72e6b83518d35add267e0c5cbe8f4bf750d350783b260982180562c170ef591321aa393a0cbe9a44f499faa199d316e82af06b580f92cb94c7a4c101bb13d15764c558597f1b34d4fe46a47a78236264a20b692d2ae4be4a9d03179905c380c969d14634d6b91a8d82052cd62eb6cd3d323d2c56080dc558b5cade15a8c52e90ade8cb3662583881d8bf4991831b99961d197449552e8f11979cc2b19ba798d67fcd46a574599e29176b74b42eb903e831a6dc26b0af500762e49a8d42fe919a60699976aa0132c07c91251a88f3cb1ab2c2b0664b345a2551ae428e68d7d1f9783f4cd731b800eb5a3c435ca6e1d2bf2f33a7991b37ae07c913b91569d751e64439cd9e2734894a459b3cb818282e10e4fbcce2233a60af58f8f06290592c15c7a30192aad43d94876ca992aec9a8f940796f9508912bae8901d29166588e9546b2dd77269634f4d069962e87ca92a1596559b3919292bf359aac3afc9818b2321db2c055b23b26a36c853648b29a438398930f2c955683791de6b6c87a7f59291712d07ca854a259b31a643 (by decide +kernel))
    (s 90 (s 121 (k 8 9 13 0x1560bc689d19965478f103732f16cf59a8dcca39e2d46ef34cb02e8b2cfd05037a2e4c812d8be49ac0e40d61342bcfe239b2046b9c22e507c465ead748827f86d0532ee9c934c91087c26f288f1b64fd55ba714e39d16c9358a60dc9fa6b74ecfa2c54eb8a98e40977dd4da258ac03645322d8b44b2a571e5b6cabeaaa755e2e39aac81eec58d7a5a6d40a34499484a9ca46674e12874292230c6881c6b10279a0483119d68a082055e6f25591703a5617dd722168c0f94af023665913fe9072392e734bcdf28c3652a8ac925505d29d1161c315e56cb67f17295704cb2cb3f94ab9cf17a5d2b1ccb42c9fb3c259659e05c484c669d2f2459568b40b8b93658570385a3485df20c11e2808270a176488c66957658cd25bbdd57d6832487109547f5520c5606646b48842aecb59a99be723eb15a582e97ebb1596158aaa8710a08ab22cd9b8da68559eacf3c03e4192a0780f8a94284f220648ccb74b2508e99d40a2d94ca8bf295f549278a0cdc6f9b3c2897a9c3e6ed2aecfa5fac2819aad162a75cc528548c4b99a54850154d9916c58d3 (by decide +kernel))
    (s 118 (k 8 8 12 0x3564025e9fd2c815d96428cd40f692ac2e98d0ac0614f94a372e93d2e53ae8415a8d128da54a15a285ca896cf220ace987112c3f2e06081e79394af54f26bcd7381684d558f9e607678d4d2b8cd2a0674b45d96a3636a10a819d2df7a2febd9b3dc948bce6ebaa6b97aeab6eb2ac4b41cab1f99befd582dd0f01875ce4540acb1519b058574a8445b8cd66fd01c24b570e6842d040d921c6ae4b4e819b24a84b22919b3 (by decide +kernel))
    (k 8 9 14 0x2d5d977aa5dbddea10bc755409de681783aeeb41d2852215d4203acc69910d15fdf68269724885ee3f2e06d374f92f07345717677cfab4c81e8b74bf075a640b8896f10534ccadee657a640b0da833acc682e97e5e2c9018f3716c73d2c46e33519b040ade74b6966bb2c56cb8a7255917033674b081769b210d03fe809fa3d3d5c215eca05d930a6cacb2594df1a8d959596c766a45193ab1dfb392fc10f6b8e311a174a6a05d2f1064d6c981614cd6948f0a92fc28edfb4bc575dede28af5747e5c0d193de9171b5745cf67b6679a32784d0271a2f5b534a7d903c780cc3373609c61b4439c0b62f145d6debcc6c1717be1d6604b41a37cebc0680dbac178bdf20b3af96d24bbe51e699222bf890516e901b6545816e305d1a1427d9add66ae5f470336603a524b0e0910aea35245fc6fbf2587195862342d103b29af4d22cab51e26cf0235222afcb81825f22b83aedcf71feaa40f5cdd36fb170576ceb42633556dd2adf662583f5957c34e81bd10adde2588d072a578a9520e06a3078562514cd5141c4e73040abe624eb6e5e854b03cdb99417cf2f42a581e96abf4d2391c7e2cbc6078d9604d10a32ac8b36723 (by decide +kernel))))
    (s 87 (k 8 8 14 0x24b2d973eecb4dc2955a10642bdacd5880fe942f25b5fadd42d96cd9604d561ad68429062de8301828325bcd06796335d205b0f6b2accbf4faa0fd2b7d57798506d3488635c9ad65581f06fb7bbbed4788298d37cd9e885f84f178b21b67a66669560584f8869e25197404bb34afcb35a5b34cd6c9340a7c94be56ef38b5aef6a571797ea05dc448984d1a21a2568cdd217b16656b2bc483069997895ac180c93b84b3cd7b86b84cab14ba42b1ee038b3573a5789abc5285ba42bd2c66db7fd325ba7cb32f6b81aa88bce10af91a05a53a5eb8b5ac56c9d94202226996616d30fcf5489f12d683038cd06ec419322b72511ad61995a206b42d1e24a81ba5f8076c8658b5667483dae0b (by decide +kernel))
    (s 84 (k 8 9 16 0x689ec173058644f954bd87b5c8d322bf112e564f2562c47292bc944bdad93b7b26af1285ab9f19560361ad70c9f0f65de84a2386168d6b95192d93b032f6b249df20c973835ca9c86996236590b951996d625ae5abe32592a32393c6846b96afab8c8e4b2c92fe780368b1af6b82d0b4484d4af1ced2956c4a657e992c940f254adf3c58d30cf80ce7762f66c986e8c1684c6693ecae52ace9ea5286923caa6b9241d78201d26cf02e24adac6f79925a75e44100cd68d36b0cf8f48d3a26b9da1a25673fda3cf4c97a5926c29c2da4d978a07cced7958676f62c33e3d38b220806058d3651cc8f2d26c9310d36b23df244be57bad5c801a60592a5765b35b14a5be45079c94f3067e91a0ae973a15f23c64f691a675fa4320434fcb04af02a50252619c5680b1a6537c603c1e246bd2e5f2497a4d062274c48c834fcb24caa3395c1c100deb81ae77b9d0a4076932ee6831e90a16837ee711d62a4b5b32301a8d96101eac863a16659574a9419d2cc892a38a12bc77769cacebc4ca4e85fa433e29ba8dd26580c4bf4a37320cd13e552f9cd3295c5a58a4961ba1319ab9d2637bc5a267096e9649b0a6c993c571a326cbf5a841bd15c6965b09b3cc198cd12323d7032da3dc9469c5dcd93d2b74d1fb520efece97fae5fa6635ce649164fb39580cab648845286f71a2f52342c332a354cc18f5759ad7cf1721164f1614d3365a780cdea07059b3 (by decide +kernel))
    (k 8 9 16 0x63f5eb2f5e1f995e04d9e2e0f5bf113e090b74ad24d22aacb69119f82e8abc48b8a7296b12c06da72f0cfd77e71156b5d2dd705a0f1f2a5418ef6df68e1f4982742d7737290f05c0e56960fc60f11ad72a8c9f05caa327c162342f1f24c8371a222ae9205c0c52f467fa95feb036582c19aac9e87b109765dc1ba53ce4ffa6cb16458a8d683918660feca1607151592c461974893dfe5a2e172f580e06b981888e516d25cc8039581053ce4b9571597ac0f95924af460bfac960ec341a563344be574de22ae0fc45229c199097eb05a1607c5d189d70893dfd9d1f976fd7db2349a327d0b5c100e065b7320722d6fe5bac5355d4ec340645e956b12c1375d46c3333d720395c3c87ae1d1c0f154e291bfdafeab013d00e0b418d3e533e1284036ab950b5182bcd1520d865998330522ccb2ad96449ec961c2d0e0a992d3e0c92d0625e2473a4a173ccd0b85d2d4f1355a119602078b0993d869932bc068c9e59e60d685fcd43cc8040e76e4d9e64a0dfeb2593d8b9da071a68382f6b (by decide +kernel))))))
    (s 93 (s 126 (s 118 (k 8 8 13 0x4091c1ce4c0140c17a8537cf01c4bcc3bda5018d86d6d31ae50b02c86e9d0544357255e0f96f9f69018b725f6f9c2aec64373244d7380066c81b3394f9ebde868d61ec0b35c802ad46a2d2deaf997272300bcd720cc946b21fd635d9203f07a788e90320159292e172af03bc5ba52beae0971a634b7ccd1f241b8a71b78fb1c93dcd4d92e9ba6d3be3323218169b7cf0185caf0daadf8b0481c96468362c4b (by decide +kernel))
    (k 8 9 15 0x3178fd1eacacb69b02fb6897418e47997b16138da8378a19b9746d30a6e9cf119c0e324ff553601e4ff9ad930dce9c09374b658879a91d3d54586e4ff727691e291d34a64fdb3fc4de3b48b65049d29d3466432db67fae10abbda05fa8120c559b96dc2657fabf72dab4a414d79d2c012555ee4302fd5d40b41e539caf766e0b1096c96281a290d59a0db566e558946514c64311e0c074a4a85c84f129c36bd4a10c73e78062d79a66978a79a57041219467dbd7c2639e6bcfeb4ca0d63cc7e78821a7423ab14af79ac320b16bdf8a3263dbb258b39a4d5e596558a57bf140c06ccf3220a98681fafee01609bbf81d06c3478c34f8acf8b12ec609e24199a511bad96fa9b2f93930480e16caf566cd97c94bba80e54afe23674a27b4d96fabba80f73c79b3bfd92ed36a6dae69b66b0480c96a6dae72b1436f35ba96706031ada6d750192eed364b548593612d521b3b9957298390a66260e4b4010ecb25aa40167c204facab5e6eae956097a7d8e2fd484a90d2e540f8341cf31cb3751a35ab8599ac15abd17c196db18b341a0c4da65617b833ebdcb332af7384651003b98b8309956e340bc480418966b7b5926076a16d97260179d964b402f7063a6cf3a7d70b45825956a3556e5597b95ee0c42d9225816ca14008321dd391b64b225a66bb853cf1ae9f046546a193189665ecdd0d5c86a5325ea8db235e633528b95e7f7957898cc8cae10ee6312f0769b4e979932e54ce836cf0a1262615e72836cb0a120af95b0c1c0d26e5ec126833de369f316e0956bcfeb8cc66999adebe04f384c625d8d2b (by decide +kernel)))
    (s 129 (s 130 (k 8 8 13 0x236ae67bd970a7766619361171b6884bda7d152b9b04bc931ca9f834c82fd74a25c8b427a5e0dd2fa610eb70cd330cb0a6f9cff9b665766a773e53361c936ccf7122264fd3667bc118724e5529978cd92da6b0f398ae89552f4bc198d93ea55d2af144f36495e84eeba3953f338a24d9ed33d46b392ed36d51bb334cda7f14674a83598254504d0924ce9a6d3af94d923126c5a669679ae58e62c9731b4c7f5af34613af65c678ba6d3a7f5d16cb89d3bca9e631cdd71c9b3918969900cb6cf7c957234cbe4ab367c95191643 (by decide +kernel))
    (k 8 9 15 0x316f295ceba9e634eb9b321a6d239d1a91e55dbad6935d48b51a67884423dd79c91d29a972b4b4866cce9e962966fcaa7bc91d4b7536674e4ba5c553de54b59ba2969d336643718a4c6cd0562933cab148975b79629b1e75c869d64305d396d062215fa9d0c6334103d0b32167831c90d32cb6833d4c7832acd695420318968a806f7643514cf8321d94d8223751034cf83f664392c1c42b04ab33f13af35a086e30482c93ce024482be52a33c14cfddaa312d8b51a0cdf8114e9af312c48b21f8c068a0ea20d500dee98a649c780180d63c8ba5bd40542fe007099f45ca846525f2b8dd3e3167838da7b6cb62a0df4f92ba629067a83732f5383018674b14c6034cf62c8b2553b64cb36655e2853163c4ea5d722a5506cf4b95a57dd704a80182b11166a6ce4ba5a6c82180af189629509b4ef6215f9eda2b1df24db97eccb45eae6c1cdd74c951b3a522ccba523cd945e24eba654b62f4b74dd1d34b44bea68b42806e9a2e4950966cf17c95645c969b68fe495e45b8d150681d478397abb6dd26be501997e321c8d16402a7524591c6712bdcca462cf060c82ad36c5792e1c12d3689e67c96083713e9448ce1465ae5d26463c1f8d2b (by decide +kernel)))
    (s 132 (s 118 (k 8 8 14 0xc5e4a9cb6ce48b36624f925ff0add2425b89e45d4b0580a41b6950216ab292fd856a3c1ba4c955d307e4fde43226bcea6c1ca69b33aecab503061b4ebb90a6e0cbf6eb6472ecafdd5983226a309a0c75c27b920bcf936ddd367f5639379a1c56f8351956d9c3aad25ab5827eb0491655900726917c390c4b4180d9448c05559a4e96cb097e74e533b6586597ed4e534969d09079f2a16d953b245b9d665cadbaeacca01957d371508039304d8323ad0723153e29cc8af09aa73212d164ba6d0bd4829c0f55cbeaa8f06f34c406525be5cb3651e739453e51796acdc10f8bdcb648675dd439e665bee579913f5ccc0e462e107ba4b529af301956caea6581d07a3 (by decide +kernel))
    (k 8 9 13 0x74e845ccc973af8e00bf32a14b81f17c98075e5a3a2e66a0d50a5a6d79b5ce6849a2a2d739a21d2d3af2453a4e68b35e0d329c2da0921033135a6d80eb5ce9658bc9afcbd1d8d32cddd48b94e5779a24203cc36f9eacd79826950f02653e523b971e6f370eacd476a0adea306835504d97e6a4b9580a4c6b55c13952f65ee79bb90d6e132ad56948789b62161e4bb5b25c4843058d79ba824ca4b04a939db82c683d1e247251f53a0c19aa9f19ac1706437528fa27eb0aa5c607792a2191794f94ebcf310ac798301e6e1c38bcde6e1d468159f8c06ea8ded2804f45818e6f68f019b268b21e96b34af4087852960f729b659af2cff531a0c36655a243be9fc5e2a0d59a2c972b8ec4adba6acb34014d144840a6d530a4d613794af120cb8bae4342dd6cfe20ad54829635a8f13da65824128392d481350f32b19d6635d5479b556cb62dee7bf5996436eb6515fca85fe907258270857a840a4c0723 (by decide +kernel)))
    (s 90 (k 8 8 13 0x1f237a2de48a07e3c481e834e8945ab9149f4594c32acfc60305057221e75de5c8a7f961b5b3caf4d0b29b65f72296a30503ed7b2595d58a301d8ca694da2c6aa68337cd10ffd97f9b2f94b30622447eace4b655621ea56365c539850078f36b93122dc723bdaa0c91a2d56c052e2db28a258cd4eee24b917638cb86cdb6cabf598f69ae730601635e2d79b4cd4fca55ba46aebd2539817aa0c1afa1241c8e86b2c93a3dc02ab73a5163c419f8f40d3 (by decide +kernel))
    (k 8 9 14 0x1549a725523891eaa564a95cb6914965b6c987635551a95e09a4d446b6676ab787016fb870085591634f16efaa5c9e168e43990d6c8d039ab3050e1f75251a56d3713e79952f458d97c9cbf24ebd2e351f2a1665383432e476b52f842ba5e65e881a13d2d1038d766f65293bc972b91a078acab59ba5234eb446b81c564795897a945012335be12bc6ef10fd1aa67b40f91bcdf502d2bc7c634e09c8d9399fe91ae03cca8c4ef1ae031678b270593a92d59bfd0d3019565b5a835c0f034260cd152ce22c93873ba93d3e2c0d93d4994e964f567e384e886f9602552be5e3b40ea5f5b4d61c9395954a797928e7e8925e66cf1530f39a2e8d2ec74a25d34e9cce943225d13cce9eb49cea32c156f1a01faa644b4606a5c8f328aa471e0f6c97e55268b8fc3130a74b62cfd489795d2a1f96b5059fd68a8aa3c5f2c030d2ba4e9e0c95eaf6db20ef53392a45a5d66d55abd174a03356ce45ae64fb025c93f54a333d41996dcee0c1ac0b0cf2997b9e571c93ce7a833f18d331ea40e4b714e64b54969fd20a7a901c8c142f25f12a4dc28d61e34ad119be0e9b0020d3d482a4f015e4ba2f92871a57995bd56bcd70b5a8d4869fa7d32cf2bd3cde88a37c9d7e52345174ea4d1cae95e305d32303d286980c59fedf4c2d52634927259b5480019095f8c4bd4b27ce034ca2d02e47cb25f96d765e3130af2b5d97995a57a916e07f16cdd074124ac69c0c2b (by decide +kernel))))))
    (s 90 (s 126 (k 8 9 17 0x2caaa0d5284e9124189fab9a338aa013b0c17cad36407aad1242d9654c68311da4d98d6837cf83986137d8e94ef83be4e90f118a89e96f17725520e9504acf2a847d5aa6eb83774a16279acc699400be5c25d367a168046c391a66fba55cac52654b6005a6654ab1dbc5b2d2cd3d52aa574c8ceb166b9520a6e91a1211d53b4a0db5e2ed3eceb9b2b81e69952c369512608eb24b2b9f0588c0b4a6b90cd27ab02f0719953aec6858cdc3c501f0464e662b03c13499af15a96e991d96ca837076785703060bfd2f707c739b2fa6c893163cd9436f5e44ba318978a55abdc1904d568978a6ae95d789341983006bb2c1fae32493e083ac4b02cc6cae0e46830555f6e4902d2982d574529c1715f92d5f5529d803d18220c499b301cade54ae999c26830eb74d57c12346083b78fd095c8965855ab0db1b74ec6dd7c4c3322da5361a44c5375f9609823a6d700d7658500e064b948e0c15ee047590d74c8cef25a842279749655e603b2d46b2af3061299c6bfae969629b666b95596c78968364877024609b2678292be29896b90acd98d3 (by decide +kernel))
    (s 129 (s 97 (k 8 7 12 0x14b2a77d9f6a4656297489496e0140b533c656a6bce72e1732583327ec91ab8e8b126a343877b11ac11ded5c39a0877a9ae76580f9397b106dd03c8eebc65daf4b358ae8fd2a4ef0ac49c968b74f6501a2836b718d7690ef6912ed229dc893fad32259d34ceb75ccb7adb23abc608e989342f069dec4f925d4800fd90e3ac94eba1093177db01b34d93bd880763b2ac8b (by decide +kernel))
    (s 121 (k 8 8 13 0x11334880f94486ba5a6ec3e4d26a9a658ec4caa2bc5d0ca4535df74af0201f2a77e21aef288972a3ae940806c38499c8b864eb0c80e2b440ea5e2852688fb1aec3a1acf20382c59acde21bd3315ee54b25b22a9502d8795acd021c98df6d1e149ab3c2986cb8b8ecbeaa7029352ce942927e83a645a6426d11568902c066ba4a9ba61931e3edf4a4f3ae960b4a967b9116687351b8c6b42d120d96256bc5ef8779844b8c0699fa738d683 (by decide +kernel))
    (k 8 9 16 0x117530599d1057ba96c39dbd7aa64b1acf2a414951efd5a2e9e35d16991224a931fab41aa7cd7634533a2d9e490ac1b9ad1624d3532a585309bd5b4d1da5475e2af752e6b61c8e9692c00b6c9117b95524480b09a57d240bcad8a6e540f4cc569993c17795efb9b2d3205a9643b6c9117b9a9572b14a43913d8605fb301ba7af3a8c99d80ed6065b169688de77fadce75725ccd5047c66cf1206ec463f1b2e9ee2cf0a01a1970a3d5b4a73eabae32e59168a8b63f8e6cabcf4f1ae8b49aa052757dba4e8921d7ea14991d763bc408112d942bc48b45058946034ef3005d8ef1040b120a14a9c8b049117ba8e5223d0ab01a77a298c0bb1dfb392f102466bb1ec9339a321ffed3a0205d7371e204d5d328a636aebcd32604bc48bf180f554f1c98e36e72688bb35cc596c399b67f778caf346c8c096032525fa0d6275dd069e6598f324b9516091759bd47586741d35191763dc8b745b3c39e8654ca96c34ca802e541b65f2a8c0b2f62bb256523c9489798e4028e999af248b2ae540e05df6e124f5e47d8fc53774d131c8916b9a1c63939bd5d8cf277f8ecb0222dc8d0b5ccac9fab26e966bcd964912d7214c938d8f17c11772d9647d5b0e32a992df6af702a2c6b659515d8a44fbedaa44b268307af3b502d13bd884bbedb2df79025ef37463c561c1392d520c5481f45a235b8c36b578ccd730bce13025d8ef365f4bdc16025f8c0683 (by decide +kernel))))
    (s 132 (s 121 (k 8 8 13 0x2a27a250ecb0b419d15960a778966a2457aaa8c29b0d369d76188933bca69f0ea7300d94360b96655c259459d2c9e858ae881c56ca8996e7c59a759561b71becbc581abbe738ad39b29acb73a2166b2ded4e9c0d66ab0af36614c8bb5c259e8944fd619f025a248b658aee7a9c2655ba4487bd120c076b07c646b9fad722586dc4ab0aed529993e0f3d2d944863568f04b0a21a45c9788f7e1ba494d3285cabeb49a5415acd5045b8c6b153658d53cd449da429e574b4ce9b65ba84667ce55938189b76ba96f9653478890af44b3e583c10cd3a59e446cc299266b9d11b983e655a6d556134cd6cf36f2cd1235f58a259118db1dcdb37df724b32ac56028cf6d152fd67b508d857896833aed2ca21db8c0ce8af3006bb2ee3b4435f5aa44bd0d2fc2ce86a16f981917158d3 (by decide +kernel))
    (k 8 9 14 0x1ca2dd7ba83bc868d791f29de4b86f76bfa55e283bc1323b26095ccd341a14c3234a33a70ba68869825729346be8cebb5a2b08a4592b91069f9799b1e1068328a182fe4fcdc8268d634c0765d2616e652be203b2c69856b364f891afe5e642803150af24c8d7b2e7401e0f325781e2bb4e9719b67cd34cf145769938243b826cb1a6559d645c0f52078486d8f00365038cd9da3dca36bcc66907ca3033a5a2c69ae4f68f00e34c6bb2c103ae46bb564d9e51b15000ce968b13e9061ac69fd74921b27e363f003249de093ef3277dbfc1354e69ae65680c9749fd15634c4b41ae506832884bd900d56480e6a25c2b9d48c6b5c9f17335c487584d5601d5758535198091956458a9af9e6a00969d01bc8f8829e569903e846ee0f9f29d7e571f2c0f928de000f89668cd3a59e4414e4655f26cfcbd324455f244fe49160c019aa832e2d66a832b1233ac699b3 (by decide +kernel)))
    (k 8 8 13 0xf38b92478903c192e74a3d1822dc0f21a83649e714763e522fd8e0713af29a2a0cf2159b978df68b076957c932a2c260c816e3b7b9e100bdcb2833518d31db55d8f6741a2a43f9a4561d8f44d3e50a2af546ff1cbe7a2da6d5f4b15679121763c4c8d19a6541054cb45979b6eba502b221a675e176cf9be411752b9108869f97cb2297474aa4056329ae4607284c3a5a3e4117e3a5a5c2689e2e2afced459f77e5a540dc7345e1302f72999a66a55a8c6980e06ab27ebd557367891d6b90a61b64756c386ceb946c675a678acfe58d73943ccb1287e851c2241532d165fd3ed2a12ceb01ab932f479634dd32719a07e8de6e71540bb1c365e304668900ba4cad92eca05833b2d736798fae76a28589634c0683 (by decide +kernel)))))
    (s 87 (s 126 (k 8 8 14 0x1b9078f39ae5a31a6391a45b3cd4d5980af30659774cd506f11de3565c33320d3f2e0e4bd320b106a55565359b8d1567919dc255bb939344b6f169453614acfbe05e76364a648b8aefacfbc8dace561b4c9f5a13ace5e0830a30d7d655c16994aaa2af4d5e55631dab505a1789c18bfa48e6f3367a0d22db16934298961ae58e6da6a4d0aff9b176d459af74c6687382322d79582cdd06832ebe6619d9614641a70301825cf3beb22dece5435fcbbee810d08bc250b95528ceefba34726b582bdef2cdceb19ec8d726b7e0ec7037556fb2f54c7d70580d0709c0c9425be0b84d92d65fea57fd6c3d7281323f73a2dff5c1603f5455ef35a30a672b5e65b5788301d8df6929d328cbdcf202320129aa40ebcda9aa419a5623 (by decide +kernel))
    (k 8 9 16 0x52c8de2f46e4d413a3dca9634fcb83b2d28d7f2d077b6cf0484d71a243e6d37076369a1482d798cdf1878229afc04af3b1956a9e516f0444d7b8ed82b5f9d2cbe5e522655a176b41244d7baa519a9c19ae13b5a0cc0bcecb91a15eb2b5a0df2cab8196d1a78448d08b96d30645af0609ac946d7bbcd01a7cc769173afd706ccec65b4e8c4168301866fb8284c394979ae7f0458d0d46f4c850d3150a22f4b8184d92e55e71204260b37220386d16ec069f8ccb09b54144b50ee40309b8b509f84a619d2c3285fc19705b2acd5e2265baf13991693599ea4580d3eebccb6a0c06cb2df327c5e6ca831a763daca6dd250e64b8214ed20cf6bedbca24c283906744c963fcebdd9205a0018295f28df42982793e30e11bd83319ba7c978a66cb379e4064424f6b1cc203848ad368914b3375a4589309be1cfda0014eab0569a445ac0e1965b4df292926c720299c93250a60929f269860cf6b2accb454a9cd264bf0e5a4d81b25cc80cc55018d10acc6c902ff180f06eb5d69168a085c979f29d74ac0709e7688bd47b20d02735a13d2c83abdc9739e938d92709f732333d245893f4fa50b4183318283927569bc55ee0782e4a84c9658809368b3782d299ebcc074ce498e6122c01af74024d8bb1c650f40e96afbded395f27890b5adcf05b2364cec4e96c98c132316fcc1623a6b580c9472e4075ad0128b012292f5529a435a17b5c1623 (by decide +kernel)))
    (k 8 9 16 0x12a37e280e966f1a3bd126780d862933c0ea5d8d23d966b41ac527d537bbb0e86b464fb0c9534e40382c1a501a2cc0667e24cf1ce0d868340f5439c1a960a2e9f478652b1af56cf95af4ba2ad280705e56291bf9334e5224c52a72ad9244292bc0665ea40e34258ed7064a3c1275e4694edee6dcdabccb2ade72a55958a74824434ab538a6af122a32f1797c78301b0ca68014c9703be4c556658649459be6abc19cd5662940312d4b5ac73fb4868160359a45a327f8718355b63d02197815681e442d5065b591619f09595639f4c9f8be3018646b12c974bc2cd23c00b374fa78bbd049a26303b8d2a4a22e4b7c827525b81ae0b42c96b2b58a40e3575b2e92c689361da6c8cb6593a543b5ae52ba6ff7d21d00d462ac0cb2af52b58d92d00fd64f1ad9433e006c312c72cbb424f56cb0398d84c976457acd93d0b22eb3a4634e8c925a3b7b8c6b82cd98a4c49e940893c58d35cd2a573435693bf2f2a1a7e5c1e951707e3596424d7a655fa44b95a15e76a277a53f4e0c59c1685aa4c6850ab24a67c233823acf36794d2ad068d01695838180e930aa4cec26b91d64cec26f4ad170eb92bd2a0b01c2668049c952b63928b2ab0e24a5ad6a9c59be472ac2692b95339e7e80f910580d0b11d24690b44f81a58a81e35ccb65aa252b224d13bc4b81c6b1a4166cdeb (by decide +kernel)))))))
    (s 92 (s 118 (s 99 (k 8 7 12 0xe5dcd2de6ab51e34a75fd6cbeaa3abc8b419ab97918754b915323566a349b9f70ac3f051f641345f4bc4ceb5bad17f5ca4af060b22f0b85a3c46ad6cb479560dd1151c26da9f3e5a394da2f46c5d8ed593157590fd55bb1e6bc382f6b65e3b2c85055f6640a76b14bd68ec6737269ac33d2c92297a91f0d135927f215f1e8b219b3 (by decide +kernel))
    (s 123 (k 8 9 14 0x126da4a80a0e0b70bbab537a1b3866aaea1c3664df4dbf903da9a3077a70ce8bfcda606258ad856203aabd785ba86d7a26775da4a80a0f0df76d1e178b838976913f0fb48770281ad615ab3754612d03ed7d7b668923a73550bea832633da438670b8e00e69b6010f8b049055b0d0df8bcfd2d57084b8491d542ba2e59aaaa90cd60fa5aaad6ea24aa7eeaa15c2aaaab53fa62c073b589eb12d59a0c5685e895a05e8cc3295e0e17e0ed586bb76a6399e1cd9a6a694ed5698e5194590f126dd1217ed6ea05c5400705b8d16e906d8ac2a182628130585bd70af407254186dd5a00395c3bd78598e170ff912ee913878202c124ca3c2c73b9b35558e559c41ce168f02e070b1dc388902e0e4b059b30ad2b055395ff936fa78ad518978829adc2c078304f9e3922822d28ea351a4c8e5551e95581cf924c02c2bcc808ac13470204a5785c0f1f3eef3db77a0f0b1005781208192d1c72e3623553d166cc87a3 (by decide +kernel))
    (k 8 9 15 0x55a5e2aab487383da507e59e7442b9f39d1c0d000e72c93efa7b19ac17b592e8351bddbc3712a202d0fb94ae391ae1b8e49bf0ca2e2a0799da95258ae6b92982ad06a346a8bcf6544933cc808ad074a95fe994f945c56d77592d27798293fe85242b8a70dd86ef78a05f45d8d8ae066be7947cd5a9a57cceed4a433d2f561747ac21a95e19cd62b456ef321a24e8bddb9793056c5312cd9b16433513d2f95403df1820bd02b3e57183049580d3685e834f25a82c7c5ba81d555ba56aa0b45689e43366aaea6cfcb0163d1c2ca569a8d4bcfb80d063950ac19521fd788082524c62b5122ce082b21a37bb786e25444302fd20729ae214388902d2b0ae96bb3cff501e8e072905b43f481f418c8bc184d939b04bc280ed315d5b89f8b6814d9ca93e2e06ab69219b30af1f2caeb7c538e7260a681feb253045a0d73b90192c8fac96ce45d2d05c9d74be5d2d001c0f73e791794d9e16c021d0cd9e8d8bc2d5557060f1f633be7227ce60782d2e7a06c917d18e6494aebb1f96aaaa1cc932be7e8ec7046ce9307f4ab7b0e947d2b8b13c3be979901079c8120f070415aafad50720fb9e3d07e5ee60bd30340038aed6ef64ddfe58e486ef361799bd86c56f361e58266f8a01c0d06aae1ec3b3353bf13f7f97a5c3724810964b7515a0c964688215bbc1279fa592500add1d8cd990fd60e9b487691eec425da536f1e04acc2b0496411feb7513d5b8168394fd409502f0e881e0b4ad720599724813d6b049d5e6cfe5c0e148f0be563367a3c2deb (by decide +kernel))))
    (s 97 (k 8 9 15 0x6257da78f03851a20e8a5f2c454c8bea2cb14d659daef90dca60b6548f6084c79d0cb99add3ca88ca6b170901b547ccd6d1f465cc39d8db6c9fef527e7ef13e02570a5de570bb19ad0be556f61672a173aafd38789ff981fac2c2896b797325eaa027e17630e6f5b25cf7423b307f1cb237eaf0ca9933a4b9e0f7a9cc520e2b6ef8a5289382f87ea206f74e8a0eb5c7c32a615ca8ad0bf8ef503ecd8f95cf47c8b054f0b02d52a9e1aae9c8f2a64ae9a264a57c383c46d529784d1654c2bece9e174f04c46e9f72f5c0cd773234654f0b8521b4782424555d8ef2c7dcd022d1385c2e9d4bf0ca99730268d8dc855162764e572a59f460a9dd1a1a4d3bdc68a0b189c736705a0ca24ee8d150c1578b4b1e0d4ae0ca23bdc6238c83703e76c1761eb12603649f726170d6afc507d6c902c47134f6b803b240f73ed6238a6db74a6a8bb3094539b24e9c6a97ac06f927fd162312635c66afecfd7aba040165993dc45784f5e4bf59640b127234518a742168516406e3dac36e3a3353e0092cd6af02a1b0d8203d86a0dc673728e8e698d82cac04962b4e685f55b8d26e05d0c155205b8c49d17c36cf640b0cb8b48f7ead3ca8f5fdfaa434a8f58172355b03a85921a5cfebc9a537eb2c8172592e802a1a8d13a11d3c0a805b8e8bd5d1b37ca51b95657aaf4addb204c3988c725789cfbbd1739cf5709b14e8e05a3b1e1643 (by decide +kernel))
    (s 121 (k 8 9 14 0x114c30cce9c8ba382c2d534603b3daddf0c0c87ea80aa09ce0b01da45ad70499c145749dc98db27b68388a637ee4c60ac3bae1552e354b9e298de61929dd860590c4709a284c0d13f5ba5122302f1820bc08a4e52c762553502c86a775456a055314a8e0ba198d55bbd0517442b054ae8c0190d56882b40f8015baad4001c16e3e190d738a6c70ac73ee476a0395b95aeaba4baf0c2bbae1305eb07e8718121614a6d1d8b3e74b4756ec7e8ec645973051e514011bf5812e66f5c85fc315a3930b571f0ac6b1cf0026a4e134952d148b35aaa3c880990848b978b09a0c721add501ae1148accd419f0c0ba1ba81ed4472f456bb5ba41ce42bc51081baa5704b845bad1744e11e755c2600e7628c986f04498a7c35ad5a6302c2b35351182044ce294b71a2d41eec9e52eeb5c28d20ed50e21f99ed638d0f3aacb3a3c851a0e67ced54bb1953 (by decide +kernel))
    (s 124 (k 8 8 12 0x4ba21408c5fe88f05c5825a15f2f614302f06098203d140915f2e174705a634f45a1f2e176311aa703a3527916e9ada0dc2b54c9ec286059ac37e2839849a6b55816e35563d1ff2e3027c3058489f0a8e630211e5cc140fb98211aa546fe578ccc4b072b87d8c0b94d0606b146b1583e1f9f095be2f01b64d6c921a1e0c96c65378bef0e62370f600b64fd3002785c0e57cf3c99e0f1196400560b56fb381e2b52deb (by decide +kernel))
    (k 8 9 15 0x58a4409477185da82e1d8e4384868d654e5494ab7647bdc52b1e097ae940a6f2a7429614ab817e5fae1e52c580f47858ad800d1c982305a60169811d035aadc8698c8681362f0b05b4ca4463ce9499ea67418a54eb5859f38493106168cb9fa99d0faa042079e203499a03e609710f55c28753de40907e40bcd743cbc6153a73c66b11e8ca991763b594953d545ebecc1e2b01de6e84e8e5f3789c14ce39a202fcf466f119332a70b00f301eb03ca48baf78493192b5b9f0344bad16f263174311c576352c468a77b243b4ee47619aad627a4f094989bc68abeabd70fcbdcbde67e023267d92ae4c6da15b6d4489f865971d885eb21a0f542f250a7571d811eaea80f866a890bf1275a352760a9b6d1ef45f729cf720913e998290fab74950c6f5e168906e8b8de82fe388d604cec85654e92e993dc70e2bf67a6db321a77804e6046190e3247fbc09efecb8f2f252525a00ab76409aa4ea066e1eb0e6e9e39514bb87a03c2bccbdf992a7a3c2e0709fce8cab8adc2026290513973e0e3148f7d05dc147809713b8d21eab1c89f4654ec645aa5ce089d10adeb449bf9e2b66fb3bd08ca9a9723 (by decide +kernel))))))
    (s 90 (s 99 (s 97 (k 8 9 17 0x1caa38fa4b29d722c47f973957a49136da185f17f9a540f93a1276ce94f9f932ce9dd08e144e34e347b350b92d0af0741a7585649d02325a59d1e165943d5e734d6ab1553fd624f171bf5e16ab6c3222e4b651109157e6290af428e8699cccb3c488e2d33f7a0dc64b4ab8573af1f0e8b21b991ac36c3756190e681538b95853a639d3cab11e822c36897327a157ae2c0699727af3e6ca3dd44d6239522f21488e8fa3c2ec629fbcb2e3f0d9b21c897df62298d6592a4664fb1e0eb7c85e39aac7344c595206459edf5a0406f2962e56944725965c729222f72ae27afeb55f1d5f14af8124e3eba2e564ff1aac5882a117d92a5e748bf63bc1d7394215129bcab11d8f0b2c892a8f3aaab01b65842aa712f8e1725b87afad66b2af31da25ec90745a64d7181e1645f0e47b96236da2c291365c2d1f2a74e555bf243844df214759570ac45481916ca27d1364884635cedb4d1e84d12158288c164b449150c66bb7e542fa58288c1685e6545b8f87b5f26e8e6cd7ca8414aa2dccbb143c776a9f09b2a89bf4a29e337c37a2f10362e72778a609853d63b43835a794d63deb157bee78b3ae6b8cc1ec1dfe391c2a25c4d6f9e2e36d511284d55082b0a66b8547f12270f62e128415435180d65ae4e166b85e2baf53233af86c980c7927a9e9eb93be87042709b4bf30ae4dd1f332a2f1756405677d029a75c4c5f8f6b5cf00ae39a263ecfa0ace15568fe1a8c53436bd18d3 (by decide +kernel))
    (s 118 (k 8 8 15 0x799009e0a3c4ae78675829decae4e4f8e2dd74e48f4b7cc9ce6e949fa9be4ef5044d09da4d72ba3386a7a2ed2ab786a7d48720a4645e16e9d3f14f845ea99283a9d160a77f0426a9b4e56822b948976a5e6d7c1d62cdb2746004caeebc50da65439cd1fe15b9d3178bc3bcbb18a66f0d66c3a3a3e162b85f19d62cc8bdace6e1e414dc2ef327a08961b37c8d8bc4e11ab1efce29ae1b82d42629a2f077941c50b8451b94ca70b7a4f4912b5d882be1a8cf32c3ca0d12a3248b79be2bc026285ba0766e40951f167350bc38485f4bb48b70a4d63b5078e470bc42dd420e1da8f28815d9a8e591e8ceb1487740b36099479ab4d2d09d4d22317964242aeb84efd1d16990e45709320af1ed703 (by decide +kernel))
    (k 8 9 15 0x252c753d0d42dea9385c592d53e8f1a1c52963e12d7fa2ae9283f2d86f168c78f3af1a3f1157978a27b2e59126a78185917ab57865c7d7614f498cd83182f0c1483e144ce0d418b3619d639338e586343b6afb3d9507c3f2c73399c8f3427f7e27ca8b94fdf63c2db6f0c4a809b5415a0599d6234a9e5eaee4ef1263dd9440b7c64b7cf9665aad55b030ef69d50e705f5857b9d1e1645c8c144fd79662aa8db5071656a916f9480eb1ad522def283cabcc50c21e4bb5166562917ca41b8f861b44e235587545c28d58e53c7fadc6f1e54d5f7ba8d2262354e6a379572a15433ac59d2786e68a15a70d9c4ba1e5775a2617abc578318cdf18ba28b61a24781489d18d60b74f8aabed7eb09b579902d26fa102ba2f8703d4a26860aa49772153ede43f31267b51343e18d148a2689a3f87e755dad84abaeea1968b3e72b7191d5ccd5074cb3ea9a676dd6ae8c8561b8ccb11bc4ba3599b54f79e2da6577b147e24caa6bbd8a1eb36dbbcdd9c261354f54cfaa76644d134c0bf4fee15e8973d835f1cb30cbcda3dc61b4cac6a3d5bab6c2a4977ecae6a28a86758b314dac825ea8a29144e72c7951f9d57b3476b0aaff538ccb44f80ae17470322f6b (by decide +kernel))))
    (s 97 (s 120 (k 8 8 14 0x176f0cedf478563b68fb1c7e805daecbb4ea937733d5d8d721426ecb73aeae4ff286623c4da4451fb4e35cf8cf3b5430aee6b113714d9c47a322f72edf944b84a3979d3d7abb588c6b4573eaeab970af8b3dbcae311e8454618deac4f0a19a1e588d1d8f5217e859a75a90a7565615a04723c2d524dfeac2e0a17a7354937fab0ba704990d22f09d2aba35384d3ae86b34fbf11ab97820a68a03ac86f967b51baea9ea7659ae822c46e3c4a80632a0d95c7e395a23512e452a858588f97a8cf13f8e46885e8216d2a1e8208499108e56882f44a0e86737168b7484d3acc69962371ed7c3 (by decide +kernel))
    (s 123 (s 127 (k 8 8 12 0x89fcf9629f24186517ae9469a266a4f45eb148d30afb2341235d2cd64a8b418f3fc8d7a53bc05d6897af04b8434c2ba50a3bc020d17cb2cd634e2bce42b0b1ddb67a8efdae27d91c8d36c8d34f9a8a6c34aacb9c85617030671905f2f26a125ba0daef695e2b40bf3c56015e05b5cd6f935f2ee6b90066a6a3cccb6ba2d5728078dc63963ff28ddb3e5996f9e25f3ef74a7702c5569f5f3518a389a26f989384932fba85917392bf0b92c54786445d115c2c27f99664cc576b71c67ef4ce1017390a22fc623 (by decide +kernel))
    (k 8 9 14 0xd97672c9659a1f805118a27be7d5ba436995f71196687e0eb31aa93ef2de73c5e96394604dd2c54cb0a6c96c956d902db2833acd7423397eafbe97e5aa4e6e9e3cd537dfefd3cf998d26fa33211b8c72e77cb9d0217893a50e5ee9d263749c744c2bd5cca33cce963ccc69d39ccb8553865c797a38196617460a0c117ceac923dd522301b77828882f89c29cd7ac45f33ac920ae5ee8799241982d0d1c0d26c172a134518676902426ecc320a7783129aa6d3e8ccc6e832e8b24c11de23e5c5a2fc6e301a24144166f9f5689439d66a820659ea4501d7cb0392eb6e28f7ada233acd74f3281d0f9492847660b47bd5e458bd78f3a9f2a13d2db23dcd4d4cb02e6b09a49fabe323de323def9fd644a924d7c02c474b7481f2891f6784db46ffe84e89856f351bb674b1e663406634cba2dc7b584d43e844837401350f7cfab85a39e272b7ceefec8333ac94d48909a36fd0e7a21529050ce15288c426ecf94d4d7998f34253749123375a65cd6737692bc668bc90188cc9768cba2f0bb041415ce69d64b407e371e26b64f2f57542fb66c4c26a57320e62e56e761b15c56bb34ce5615cd66bc79552a2569a0eebc7e849f3c07f34cbd2ebcf267a3818d3 (by decide +kernel)))
    (s 126 (k 8 8 13 0x3720bf782f56c92a1005b66978b8cfd20c66e5e55191181694e320555cb294e0b05cae0a3ccefb1c67e9068300b051dbe4d402d29d6d3a1de3b649c705bed3a1df63126034609940f13a530585a2402d1aaf05ca884a6031acd40f3503d298ed222f7952acf6b80e05717f790d4a1ae832c0b9182d1211a2c785927f37c249d33ac66f26e90bcb39a81807ca0d5a58f32adeeb29b8b030ad9507c5ba6738935c2fcbd2d5215a4640de6b29a14291e68a006625c8ff3e7c1d14123d18d3 (by decide +kernel))
    (s 129 (s 93 (k 8 7 11 0x6555b4b941ca592feba50e11674f9325d68994202f93a7916e3653a15eca059aa37a1f24088bc6c944eb7180d16cb7d9b1dc0937f10eb24ecdfa16b8e4ef22dc70aa72a45bcaf32b0e2330cf5003e66374674ec6035080725094b65bc994a968cdb275db27595795a2a3751f7c67e88b4545a6ff535d8c39a365c99942b44ba16158a9269becf6798d02f4723 (by decide +kernel))
    (k 8 9 17 0x6c8a5d3f781656e347c727c56c8138d1f1ed68a4d71acd51a7a275c6d4aee3e26cb47ba8529a6c9a632799a9e5372f3a1e664c919a85e8e4763e4a28ed68a9fa28b7da6372b9d3b1ad365a3c2b451dad174726ab02a2f928b789f31134cec765d0d92c585c17ef024e754e903e86e9ca6ca573adc74b71f1245950694f92bcec74a0509a2eab1e23322c7704d16fba274f2be4b51190b77951d0d60b92febf2497e49d6795dcd46c9e1c42eb6cd2420ceb6cc2d16fb4169d3b1b1624c15156995829dec48344a896995a3335ca353adced4f721cf9367e4e538f476580d18a09287240f3db14db3c902c49f2729b295ceb7180f547bf555f2bf5b2b9c0bdacc6e5e1b747dfa5bed659ae35b6c9f7d1a793ed152c4992f67bfdf41b204e3b2e8b1ae9792058e60a6b9d2f323b19af8d72b9b3f81cd9dc75db5ced0e6c724f92e2877b69bae50f8e61986e14b9d1a73dc8aa9f23da7190ec7363fca465f6cd763f055b9669926e8a25d250b8ce64e68d7458e6c79991c33c48b9d70da55ae50b5c8aeb3bc89352c3998d44edee31591857a58ad3e5ad83caf01a8d1a42d730b4b0535d9c79ee4f9992a7eb95f4a8580e19929d094ab01a548587354cd7126a81e25d0bc4e946e22ac98159d7c9a638da3d871a1534fc27331a75d53343a1d66b6247559acd746f4922eac0ee74cd43923d2d73844a6dee362c8b (by decide +kernel)))
    (k 8 9 15 0x1b9e3d546b85ee006634ebc055f2ece63603801e8f546fa48f325fcae46b09c7e129ca8df843cfebd481e1347b2cd7475033e3ebc2e8b15ba7b3e8e793bc06ab47d3e17635c86448afc201ae5bad7187325657025d960bdad6695e2a4cf0b4f1cb8e4615ea937c2d19160a75b9948330ef7474c36cdee324a17a246ff9d3e1b92509d14b36485f35c0f972885ff28dce84b1eff946f0159b28e6060cc06aaaaadeeb09b39567070ad9506ca64a26ff0e3e2cd4ef1ef0b419e3a5a287745cbd17998573a06769cbd179985771cd70b42fe6ee9c27604b91f2ab70628d050664594c26833a8e922427a586d9ae493a64b712e5eebf99d6cb2312c92aa15ab77c8334145b2794ab262cd3afc7b592a12af9e5376be4b87c83745b3e6b91853caf54f9a0d1cc9d565baf159aaf96ab2df6bb2d56864cd122451f2fd47c2f4634d8b (by decide +kernel))))))
    (s 95 (k 8 9 14 0x4c9813eaf8e389c999678f642ac4ba1398d07d9fbcb2f4d0b369330bcf698b1e1c167c3d683c2f542997542be4f1eeb6ca327dd76341aa0091bac2a46231562ef403d2b2a172355a0786627e4b8d515657a67411c8c2bc2c8b3512fb95eff7d0e231ee497ebb2e548fe591f2eb701a677263cac5247dd68580d9a0687671c99e464cc4ea5a2dd6ac80ae66c8e3dde048e1e949977f0d460906470e578f75eaf1c0b01a0f56d21582e97123c392f0d066a0e1f820c0b259017917858d3258492fde8635281b1906868ae3b0458176bd7d895ac47202c152f57496681613a4e9fd5a2d8c8b42e12042a6752c99d2d8d1ae4cc56953c5dee740eb703ca8068bed8a6378a51d673422d0b451a26623a56afc970038db443ddabf2d91a803aa167636d3ca05eb342df2346ae535ab997634eaab267c3bad9754a9ea81f546b39ba792b16f9707591623e5253a26dd1faa07426ca0194499295623e1b65b68176b68ff14ba7a34474fa7188c8b42d146bea8de232a16509744902f864cc2bb51af4911950564e62c6ae6299892d73d5191e744e30469f0c9456d56671382d2cd56b9b1a2792dc7d6b914ef38a5172a34f87759e40e491383432c98da2dc634e188d73982a605a0f6b (by decide +kernel))
    (s 118 (k 8 9 15 0xab5cb82a8f142a46e9c221c154603cca25e982789e84b42b35c3a0d478e9f233522153a58b9509f45e1060362c94ef05d3e4685c140e2991896f582bd0e9cb9aaad41a8e57c02f537cf82272ae4e46334544be4d17e007c301ae495a2d181d268cda27aee4c1546080f768d21f5215c8f066a73508b912d067b5dba1712d1bd62b94e7d5420ac96420f32c5f47c302db285fc12e5ee309a09018a7e968f592bd033701ced28944f8066e00bc5b4388e9a258f01c78730ad14ae880f470385a2d4d8f0f8b2c333e7ed5a516c5e67862371706742542c66b1e4be30e6e3b9a74071556ee306f9f0b92fdd05cce607c5b16f99ca13a229ae3c7c30ae56d8a3b178581c8d19164b40e6bc5e815a0cccab01815d25dbf871a3a3c190dcc800ee44c974f43d529be415f16c5ca8303b8523a37ad4b (by decide +kernel))
    (s 127 (k 8 8 14 0x37692ca9138e7a91ca13c464ef12deb70ab7e84445a2dca8eb11e5609f0f5f54b2f5f8167a949af5d97d9f085857aaf5792cb1352f4c7776fb2cf87bca364a27f0158d20d168538b0cb6c1532ca2db262b75cb29cd89bd7a3453bbde15fc9c5a74b9d2c3de1cd12e5c0057b9027bc734454f47036512f2b7df93d0bd5b1c59abcd2ccb45ae0064b75e8846b8c54008c3994d63f808c69ba2d02e4b558efe32ca3c3718568b83db356313a399b1953d1917b9f00c701dc2b7337891aab00516c5da6c0770a95b1678168debecf9fa72a7a9222389a2ee9be4c116080e122e4bf7d8b2c068b7c005e5719b26cd16db7d845e6ac683541161cc968b522dec80b7c91615b8d5ee3b6cb45a142dc0bd188d4b (by decide +kernel))
    (k 8 9 14 0x72c3796ee72afcaadfce17e0dd21df942b71c58a7cfd1ce79639e9ee36f325d0c78975d2925f5be48b3a67b65bd372a7cb6f8ebca48bfd5e40b39a243a1172cd1d1b8c46ca74bcbd21b870c627552bc0b46034e9804e636e3b15ceb62f034743350410e61423f1c2f248b8e5e998c4e4b4e90ba3e1b8d1d3f862e522ec9c3e833817cb67a80271e2042922fc6234490d02e738713e822e8739e2fbc1227cbc280b7ad4b01f65c4a7ebbf726235dfabf0d96393f2c5203d1e209e2a2db6b8c5456198a873c522e3993e1987146cb4ce3b41325c33c43980c465933b17cc8081e8c8b15be58f2f970dfc5a7961bf9654dc72a0822580db68a98c8b1da8ad31da259170c8b006899c9b13748b81497e42c22e19a2045ae45c1c3ad701e572a75ca845ef2537c097ecc97eb8db0de984587311b4d2630d1272edb48bf2d26a26722c462944cee04603d1a9763 (by decide +kernel)))))))
    (s 88 (s 99 (s 118 (k 8 9 14 0xab626a2a124dfc293ce76bd2c06d9f7335159ce1327c5daf4b5a7435cff933e47a0369959f6b31da4c5a509a6dda33eabd4ede5590dc5504df966148f1323ce97c5c0c2b3c9deab858ed33c15587563366aaa794c17090be1217c16ca75ccb71aa9962d056f6a673600b382f8b39aadf8a89579f0cac7b5eaacd83a9d2b5553e20ab3daec7a3a1aac12b73af51eeaa1cd46aa0e16a75be6a478b63464348b9a877f5a19959f6c78beb632afd6528382d59ee4eb1bedafed67b85070096a6be331d56e7204a3e2a59c0f6b62cf322af2a14d1794bf3abf13acc2a0ac122e39267a3b4a87e195a54057a0eb81c242f26ed5e641555b5ccb3a1b0bf3abfd58057a146b9d4f7339aa1ebd8d0be0614e73798084d8675a0c96adf20d606a935d103566b9b4c0cebbca8d5acfbaa42b51e17834dbb477e132e1f8319af5fe90e297ae6cca6ed653536ed1d665e287c1d56335f285da9a6dda05b43162e89c2b10f3aaed636b16cb65e1415581169cad9661213fc98ccbd4c2a5132b941e972b719678465a134ca0aad86a1cc70aa36cb416b838b0e615de615eb933539d68e078a85cc0cd0ac66fa98e0ea741fa9afd6614f85d0d7e55eaa658cd83857b5c17c3 (by decide +kernel))
    (s 122 (k 8 8 13 0x6515b84bdca8f28311e8d3c87384c9655db6ab7c2d550613e569e298c56a1f082b3ad322b708ab84990ad0ad062391be50bc2d5619b1a4472cc72aedc99ae6c6911cb41e109d2bdcaa8f70af5785626afa2ec153dc850655b95391fa5b6d8c46db68f91c33660852aa5e4b554f8959973b749cf82e867b428f95a71b638630a39a75e1ae667d0c469b4af56f8b60eb54d57e07cb4c3377157a7329a746b030a78b4362f6b (by decide +kernel))
    (s 86 (k 8 8 13 0x136e2f1f4b75a63fc84d13e89071b60e6cf13c36b62ff2f5f17420f33a7e39b311bb5953558e0577260234c84b178fe9d1c0ca86cd36de5f982fa689aad1ec782f0df9d567c84cbc5d1ed743c5d1994adb6a014d17aacc95747b582d83e2edf4454cd9b8ed29b4460a6cc23e70ac565ccb3cb121c5385b6d36624cd6ad0369534dba4c26e9f416b9d74a5b56986d2a6c5d56db536d1ff26c21c54e59a6da3e34520db953d266306f9e9b4468b76b62f4763 (by decide +kernel))
    (k 8 9 14 0x8dd0a739a67c9fe5fa8579272118294d12e745ac4f3581d290d5bc98804b35d10351e24b325e658b32ce69d424c96b848540d66b1e8382f6b04e2c7f0819ac1cd9b6d14a6d505586606abf7b02a615e8dac142fa553b179943f0df315ef385f5a1c47994ae17922941c299755964b265b658b4b2ac16aff4e9f1415e881fa990a45344ccaabc4ef80802b82f6b31b8d0689f4fb5139ed3af1938f0f8aacbd483c1de572873ac47a5ad3bcad2569d101304ee590753b9930dd6a77c6598cd71a55bd2d123cd2789d66ce8659da9aecb9cdf3b7a8e9456a0c4e0b5dfca537955be0999ed69cef25344e744ce038d36735e0d50e509b313e84492fca6ad74decfa24ccf6ba1b169b5009cf6db68e51305364b335ab4053652967e89b8d3e63c2ade978cd50bef0c05bc5e9375b15d6d3db7dfb989f688bc00dba159b1654d36d1f08034fbe9629aadc36dfbdca14d9d86e150e273642e9f6bb660347bd526dda3e70a5462d1c336da8b5c097aa138f31cd03e77b6af5268d59d4daa36f476ca1ca9f161cef281b2c5b582ad762138a76b15ad94189ef2e789d7982c12d371ac5d13aafd74f43e385924f3e3489bb15984b588db2534e98bdacf9aa6842c829bb5b1619ebfd4e982f96b92ad8588ccbfce7713c9e3b4ab084ff5e64454d3db4339ed6c5e8cc763 (by decide +kernel)))))
    (s 97 (k 8 8 14 0x1960fc4af152a83c0b71c267c24ab4406d5705f8d552f91a27c0d1ead51519e59d2e8473c1607aa55285fe953ab031bdbe493614e12ca5592c1624d5499f8d1aa252ae95cf200e85058ad15a84c14668535a132ab05a1ce0634c2be18cdfa43c277f093a1eaff1e2a16dee713816b9f3f2792ccdc7a9aa2a3a6a6462314c240bd5b9ac563027a326623553b7d1f433c853851e5912e891105ed6e3553aa3f8eb350b8ad26f9e659d566b40b91f8c2b2a7b996e97eae2db74ac060b6cee02b8b59be4aa03b3e8e174e35e160fa7027aa578912b80ad1030e6c5ea7d229d1813e4e9f670ee0455b2d9c0f022128ec42588f5234f49564344b94f85ce81a703e1b664e17ae42f11ab4decfa302f722735b7358ac7a302654f0b (by decide +kernel))
    (s 95 (k 8 9 14 0x1f3b79d0f284800b05dbc09c6cb379e68603d205ab528c685a3b7a225ca80683f1b2e2b37dbdc67971e069b78564b0a95ade4a534f2035acb699d0bdac47159292b33badbdce8b68ee24ffadbd2b14b829bb7d280d6bd566216236c95f750053234ad563f6bc4041f6869a0c950b53690af8069c0d15cf8c153c1f6b52031a6830afd285000f33569ce045b42869ed715f0cd64e77a1c17cf27a5050b0507631194d72c54245b5dd9815a938d16c68aca84802b739ac73b572c0b4533813daca988d046bf0018678e0785c58b1a6ccd73ab8704f0c69856190cad6a392b7d1f56c317062a398160485442bf180cb68548c460f9cb2c5c0b31a04db6fde4a05d8bb1ee4b3e333816a40e04e465b408631e2e431eb9561aa8ca680f06b953cad24fd324be001f0c69a0cb3c04681729facd78e0a9f8024ce03a18d34af0b (by decide +kernel))
    (s 118 (k 8 9 15 0x154c92f95e4db781a9d55cfaa9599760060a3b5ce6582d8f8b5503aaff703a51962b51607978340763d1b2c50b7658a2ae062ab036a8d2fd2f7345dceaaede2b39ce52fd2d69866c22c97ce33038e339bf56106a3509b2558912c0d2bc5dcb9e49e2d8ce7a331fa7415655967a51485c7695405a7b9439cd7a404af418e86b9f4e96748b159cd7a7d18e17578bb53a180e257030af06897af2b7eac0964b0304e8d8a6674b0039b8e725ffa0334c02439f17070af1403d7a512faec6abd7905789073dc98e944809a0db32a65a2e0e5517cb016315a74537cbcc95e0b6860381e8d8b442f5ae4ccc90d01e0fd2b93af2006590d4007c1826421d56fd256a32ac12d941c2a562903e8c4b257382678240695ce6733928dd0c13c5f24c0712b0ae96da80caf25a1a568e07c3 (by decide +kernel))
    (k 8 9 14 0x959495311ae78502c14ce27f18223cf83a9b34274409e04e65828885d1e0cabd48227d014064b62a18972963fce29e1815bf9c2b94e8c16f1dc70301c674f1dcabca9510f2a55f4604d1040a8b9960c113f09cb1655ce58fe10371b6d700a295311b665b88c3eaf08180d3a1323be2de2faca98574bf7f1cd58bfd60f120c9729faca9a0fc72395f38223c503e8b5020212d2a02232b24faa868e91938f93e331e0e326795f188d89e2e281f4313c5f388c16b17706702e1c96f34cee735c64057d2fc72ba7f9c4729e1fd6958296d402333ca4a9a227339651d19538e60b417418cf681fa4f95a7881e42946406735ca1ea5a598c478c770ee8b9911a331eab1715311cc0b2a7258299e950e6711828134e59a609396cb73a8ac18732a7f5c2a2e0e42a80e534a046672924c3991ace4bca449b6d5a61cc46090399c16982bc48a804d070aa4cc8829a1dc8f75b5067331d2d04cf96004013d1b1763 (by decide +kernel))))))
    (s 99 (k 8 9 14 0x6cf6bd5b1cd50ee3878c24a8eb11aa7a3f0bb563f739588db562d07b58d32cee469c0db39504be28905254aaf2b1498a3f0dcc10d3267b5dd7d9d14350fa52af4346a7a5f2d87d9d185f67cf8c98c66e2541d7e4c31553aad0efe483e1e64cfccbd799d1e1723d521b63c3c3c3874f4353c347dccdf4383d7e5a56292a31d523de8fc344f86388d6cb0cab689f0c7e155996cbd4c744b1e87a3daf46a30382b74eadf0b6cbb046ba59994c15d9a1311b418a6bc5e3e8a2d460aedd0bb4d0a4e741339ae8b17c675c2d8a3fc31f0f9ccb65a3f47b58d381ead035b4762e38d3cce8e398dd034c66d0f0c332ce6dad3af2a8e2a74678ae9e2aa5d4714d9365f0f9285e98aecc26785896637a97335c1763ce52b4f13de58b82e2b5084bc2fb2295a634ec78ba28e297a93ed42e8d878b9993bd799d1e178ac7bd0cd9bfc48f6a1589eb4634c8682d1ee85a3d2f5e962b2a85d6947d1a8f96d5792652987a0cbe1c0cd6cb1b389d73e70a7a9eadd6d0d86892cc2e8ec7d9b1e24785eac242bf8e8f1515c26cdb6d73ccc2b19be0cbc4160fe5e8d49f0ca99b3 (by decide +kernel))
    (s 97 (k 8 9 13 0x8513d6f6169558291ee74634c93a0cff4f8dca42d1897d924d1d56dd797a381f8d2fff649b17ed25194e128ce0be1ee6cfdcad74715d3b0d13b4e710abe7d168f8654c951bc83ae390d73f87a5ce5fab200675c332fd7c62bd6ab769f68eff28068de46a6ab1527458a0c1a675f0c4bf4d951ff6a3773f801c8d7ad72b9eee5fbd5d250893be4136d1277be5c78c8cbf794d96c53eb2f74dd673728e899a33e1c166b50bae7c615dd6d1f4327edd35327066e3429784b842ee9d0e9d0cceaa86ab6abebc745f0ca98566b236868f93c901f811a26d3235ca57a588d4bc549815a8f17a3bf2cfd3467a42bcb19a0497bde8a50d287a332e158992f4c5a7d5d23af5cad8846b4c53193a31ab354674c732311c13ecc9ce999866e364bf2569bd65694637ca330dc061358b5c88deb4625d8c8690d426b4d5dcd9f4346c592e64068f86337e84ad297e97e9cca5fa332c86d8deb81ea85fc7d10be28b454609e57088ca3dedf2e3223d1d8db3e70bf5223dcbd68e4654f0b (by decide +kernel))
    (s 95 (k 8 9 16 0xf488d2a6d6a42b78f8e1634fb36069d9b034fa7d9b034de7d9b1d91a683ecd81a6e469bcf72235e869a0eff7d9b03491bf4fb363b234d0767b91a8246c8d41d9ed79c8ddc8d3e9c8dde7d9b1f91a683fced48dc5d8eff7234de77fbfced766c0d31763bffced7d3f4a96d7e469a0ecf665fa54b6bd207c3c69bf391a9dccb17e3bf2ced616e4689cd7865bcdd6e13f3e2d18097ed2912a1f6b8e535461634fb997efb207c04bcd62b6b5255e3ae55823546d9028003c2c69ae52846ed66aa5daf1d73f78140c2c69936d564e8fe60695daed6a5d9c5b20343ed70c113f73e3eb0281858d32fde53fcfe607272ca566aa58ad0a73f1cd5cfc72a7b582c50571db20487c2c69ae446a56a5b56a15c7450e07c2c698eefd20a17a97b4d90243e1e34c9b60b87c09388d4ad49b6ed68903a1f6b8ed9024381fb323e1858d32fda33 (by decide +kernel))
    (k 8 9 15 0x2dcee237079c19b244feb97a0f409ef5cad169ec62f8e96931eb2a64b97fd09e4344fbe72accfaf05a57b8fb3234afb2e2d69574af335c8c5b260855e66b918bf2c068f13e4f7e65ef5bfc38f2f15b2b419b87bc39b6da5027af472321b0be70392e8f07c0b685132889695c1689053cae54f6ad331f5e6586f5a5703452fa00b52f71a67e84ef7a57044ec307431609b5e804a4a31c465b48b8013c2e8d8b8276314d9c4e8b68e07910ac7d8f4789ecfd695897e933a258e97d1e0bfa7cf616996d4bcc7839cb825a3e8d8bc4f949ca6e27cb4add2e12806f5c0f12e7f3ef22321a8903c1305d8f8cdec591311d8e55ebc037d02922e239195352f5339f145c2eed8e32bf306605dad1296d9d3c2b8d104ec7ab22157297e85a605fa742ad41fd65582d31a077a4231a1d2bb30b6169826c18f465b63698f53238ae1582bd413eb19ab95a7c01b8cdf4ad3a192c842eb47ac0b04c37d398da3856a589609b2f2b277ad481207526cbd609b2e077a520661cc9549c60b41b81c16a97870481f860b44b0ef5a56097efe95acb6ad04899ae4eb7db3378667d88cdd114a76783f2e1407a3818d3 (by decide +kernel))))))))))))))))

end OMA.W315Endpoint116Case3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1.H3 :=
  OMA.W315Endpoint116Case3.closed_to_case OMA.W315Endpoint116Case3.closed_root
