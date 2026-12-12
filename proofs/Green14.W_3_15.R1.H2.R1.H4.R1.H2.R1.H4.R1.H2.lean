import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib

/-!
# W(3,15), extending the case with red sites 103, 116 and blue sites 105, 108, 109, 110, 111, 112, 113, 114, 115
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
namespace OMA.W315Endpoint116Case2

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



def initR : Nat := 0x100080000000000000000000000000
def initB : Nat := 0x20000000000000000000000000ff200000000000000000000000000

def palCh0 : Nat := 0x65ac35a6642b2a2e2faeadb2aa2daba529a8a931a7a4a3363233639e307637343d9f38989777783c7b79439da0449c3ea23fa139606294473b3a7d837c9b7a99827e928a40939a8f8042858651594c7f904896495f459591888c4a4b584f8984415d4655878b618d5e5c52565357504e548e5b4d
def palNc0 : Nat := 0x2f2e2cadb2ae2d31aaa5296533a9a8a39e98363d97ab38a46432a73034449c3794479f43a03f9d3c603ea239a13b766362939b3a9240837b49489979778f78584c51429a8a4f908c9180458896954a5c5d415f867c4b8546538d7e61595b56528984558b82577d4e7a5e7f5487504d8e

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
    OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro r h108 h116 hgap h105 h103 noRed noBlue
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
        i.val = 103 ∨ i.val = 116 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl
    · rw [hc_lt 103 (by decide)]; exact h103
    · rw [hc_lt 116 (by decide)]; exact h116
  · intro x hx hbx
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        i.val = 105 ∨ i.val = 108 ∨ i.val = 109 ∨ i.val = 110 ∨ i.val = 111 ∨ i.val = 112 ∨ i.val = 113 ∨ i.val = 114 ∨ i.val = 115 ∨ i.val = 217 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  (s 107 (s 106 (s 102 (k 8 9 15 0x11f39258e0b68f85a2d5a566b4584df116e44dd6f1e858483c6190db85984acc6f96343f3daa5625da9372219f6a1b68644f1daa57058a4cf54ad256d5e8c36f65c60c2cc1133ecf9e6751a8d69a2369a74da6f97836269cdc1b339231ba331dd609cce5f83a523d2e8d19937d552faa476beab65ad5e5a8c541bd9f3906ea30e665eae1e691273d08c76aa721e8f1a2494cb0b05a75dab82d8390aadab25c3a8708e1c94eb5acc6958d7c9e149600b0416ff44a8cd6b0dad5f09544b0da95b966344e129c88eb595acc6a5a29597b145f59da22164c6b5e8c0693750a962d146b5a6ac18c9375195c5eaaa71ac19bd6cb0a4461be78ea18e991eecac3bad4b5db07926cf61ca584d6cb0a4461dd643bc8246b066f3458a78234659cde3d084796cac7ad32b0c89b5624c16a1e8a828f71a3061aa1ed952cce13668c6b118f46b792714a5bf4644c4905d27177263fbd6b7ae929577a9f5921e274444414eb7198d86ebb (by decide +kernel))
    (s 117 (s 101 (k 8 7 11 0x7582c78ef58f1d8775a9fca84b35e94bc2db245f9335aa2585ad643c5cb152f1127a25a541c16c9f08761ad6ea879e5690644f94d2e5baa16eaa5b8cc7a90e2a700a813ab9af69d7868e1c396aac2c9726b4786c381d8f1078f27e9f3b78a192f8e830e013b5438704b7c99d0ef5833 (by decide +kernel))
    (k 8 9 15 0x4b001b8258b25c3b145619e3c97e41c206fc771e0c92c5e964a0913476a09d70c19a0cd29782d17208341bd176322073b504826ebc230a58290c96020e3e8da363b43914041b696ce1cc2b022a62b0fab672ce8cb2435ac55b23c21635a0e703c5020234d65a54c16c5643f2c556f0da634ac55bc5bf845ab791fcbc1d0d13410fd1590e62a67d51581e8d6ba5e00cd0625a26688e1b66aeb47ea3ca5caf696f31aa4e83be0dbf858ff3a7c9ebb44995e6449c762df36b636b5ac36a57274e799ad8be4d8c39a97d9e3a9e407bddea95bc886391ae9e3a164375bdf1126129b17a3418ab65b2b591346c9f0b7be589688998e92b4978958e8705be7f255df315b16cbc76504913d1831078c1e2c652e7b91e19feb5ac97c81408e599c36dab8c7345c2ef3044d4b3482a5643506b4e34669bbd01cdc24063066d1b7aed3c74512afc71e683b4b1f99e1e2c7b4d4ac735358907ab5fbc55b97076b178cdb6e308895e6b8be5b5bd9824a63db1db75b4af8775a975983a021b2a1dc992874a52d1381290b6ca2e564b72a6a07191eef4835ac550efb6ab11e6a5e23de86f444c958bea44b2f81a3c37198c727559a1bd529a83437aeae6b052936d115208094305ebe1d64ebfcd32c1698d53eaa4a9219d6acc725c1cc5735a34b75d2b2ae04e1c0ec6c3 (by decide +kernel)))
    (s 120 (k 8 9 18 0xe5868fe5baf49c2e289e07bad268941feda19a503d635e279d4d8c6b92d126b5e90f8465e227e2f59e6e86bd279582e20b60775990df83056a33f5262ef2c99679d4995322aeb41d2d833e8635e29d294cb22c155058af2b44d120e33c06b7ac99a307027be32277bf2a2b95c19ae90f24364f1e6c9abd86fd699e1e937ad3383fbd321a6e334b988e16af8552f57cb219e4cf3af06ce6eb33f4991683049fed409823535cd56678a99e99cad2663b5bbf494b779a4c6d465f970b5b375a260b8377916d4ea8cf85f2e133e46e5fa4cc6831cb25c7d627a1a04024cc0f0b3cc6749a0deb1ad46aa47f2e5f15cae978ba5c0ba24cb48f5e8da3f802e900439db6ca3d4693e2ff6e5645a0c898e5aa4fcad3d3205db299d27c7261acdf090f48a322d070a234eb9920c73c78e4df5378fd5ae4cf5390fcbbc9d7fcea6cb32c124ce86358931553c2e8c16c941116bfd79fa4c495267a9e1749e5dad82f7467a0c6b5501be7a9d064587359ad7a3e7a0bbc56819689414099da4819f692067a0d473912635a2802bc2d0dc2663301f9d849b37a1db2e20775933442b82dde3cc15c6a38482a0bacc889bd66a04a7f27a44acde1f268bcde4ced299ba1e7aa0086a341916d1b (by decide +kernel))
    (s 123 (k 8 9 15 0x68e8176c897ece9323b0d13a12f0449b578ba7b4614e9c398174569ba322c52d18cf04b47486041445e650f1024dabf2e7247acd0448ea65916796384dca22f49ba897754bc8bbad4b851241752abc8f64b258709abe0ba9117a4e13a5d8e2345b88d1273935b55997d90e08c26e569322e6beca771391f7590d92a7c1e4961e9731c67875f5903b151613668c69321aa4378930b76c8d3a4fed367357595b25f375f831c167916e19f2e13cb168ccac52a983e8b2049d266ccf22dccbc4d79974967abcae721ceeb22f46838ce970dba5ff6cd643c64fc58bc52a0b0da8092873661b504d7a4f4759c72fc58bc56bd2663a1ea440e58ed9dbe8872e7e1b46eebe4b906d52c33543b5c83cc3343f24192b0d83b47dcb44b1d694b4acc639a6f6a95da72ff27aee995cbc060515dcd4acbc323c31c1683d1b28f74a5bf520911a541eb307026d1b6adeb (by decide +kernel))
    (k 8 9 15 0x3ae91d4088a6a25d0625b961a166ac78c9d34989752f0b11ba394e17dac3c49a3bd92af071ad2b651bf73040461893b1d6754cff11973a56358e5cfa4cc7f9fcade95e219c2f4f6072d1f6ac99fe47b8d191ad1a4af48abd7a00db035a32468ca53a4eab6e67b66b52f94af1507d4dd6b53ab2f34c0e12b5a106dcfebc58f53ca4d2c371eadf1198add74982fd396cba452d96af8a0cc54120f46b58b3bc925a9475973d498f077197384b893db2a77195e2c5a2f978ac60b5ce2c578c1725fae866feba287e35ad19a268832e5e225a3056add227cde39daec67945cbe030d478be5e2a4916ed78d296b46ef45a95b8f15a941664bc2d78bf5a981b8d19b46cc6eb3968dd9d1a4ddf65a25c72905ac5a3331a254f63bab46dd6cb24b1da338d2b94e5f196eec582b46dc8ce435935505a1d121a8368de8f13548b5360635b466ac99a2c7d961565cb33a240bb1c72d1b52cd28ee409759930d1264d1bb183540a1435b241409b46dab51f0deb (by decide +kernel))))))
    (s 104 (s 117 (k 8 9 18 0x33676f962b030be1e392d22649d0d3486b581629e48bad29615ed769a004193a53c2b62ed3b7da7cfa1c309a548a23fa89e80af9663052b4703718e5d255cceb5c2b7b170765bf50703e2ad65582b129fc921d64afd18563915eaeb2622b0db59facb204e06e37ac130b4782f0f54409762c112ec7a2a28f742d1447c3bad4b04ee5eb05b75350321facdf07ecb11137cc1dc60af57789c54bbb84af866361d2d5bed3341462e72c5eac7893a483302c36c1cab25be7e8d536e5c21f2813c552f202c720168cfaa546dfd259db6d8a453ecb6ddceeff6f2f8a9366e5b17c393c0a92b81b8fd24008082973ea8722381b0dabc44bb1eaaaa1485e16ea0a0b16e373d08c60ac77583b8c86aac79506dac816e36ac9428aa07e0e31cea6d047378312637860607b17ab87039560cd79aab9f1768a92f73b56396af4856634a8c352eb295c283c2bf9204f9254d5d2a52d15e15c257900261c0c269136fcced61ed2b595617a291771b78135533b9ca9abf2d1582de0a078530227595afae4d283381828560a64c32aed2cb40b60e3a1cf3 (by decide +kernel))
    (s 120 (k 8 7 12 0xaad7ea812f324f94f7059ee65e8f1a007c26060b40906aeab9c066705a44e0775eae3400b8606658d7199cdd19429568a2a303ddee38ae121c0382dfae06f5c250ebc43caf2dae305be782d5187292e089816458ac2d4bcc5a3dcb6b27cb6665b429816c5a31405e78a950793912c57cf8ad92402805af3b1893 (by decide +kernel))
    (s 96 (k 8 8 13 0x9254aa2a859332207156d56b64c570a1015a115816acdf402815d8fc62b87fa98c94c5ad52e63539dd1976354911ab4ad15fb8a85e65c068d1ed48717b4d04cec4d49f68f08615d8c17f21599d1489925aa0e1455ad60ae799d16c76a1b54e15aeda1a970b02c6f85199c66947df680acdc73860b48990d86f5aed52d5c2d14d2a7e3f6489b0dc10c5668287352896a8c98c3550adac542f453da4361f0f12c0cf2aec645925a98f74a2b075c5d95ecd6aff2b6602c68a1ed90aece693bc294fccb8219cd7629e7449a65d8d87c33484d03daf62c89893 (by decide +kernel))
    (s 123 (k 8 8 14 0x5587ab5697c4d6bc122ad45cc72c5a318624c13d963a1f85d65cf54fcd4e4d2537da94d4d0b31f658fb5eb77b8cd3d911a3321a24c857d2c375dae054e34add51824dab1afd3e734a3049aab10579c4804ed207a304bb560a8de8bc0dea9aed3b48dc868b458377b8c6b15556ac8bf2ed23c43c80de7953e2690c8b7cd1e07b1f592ae1247a336ad06795a454673dfce948a05b7b885f3a3323aac4d2a0adf254c39e635d0c330746eea8913f2d5a20d19fa7ce94e598ed4d260cb89b13580561663c68a0b409dd6a586d25a05c86d16b41583072ee098135b0c144984adc7c93a3e76b93c4f0bf584a24c65cc46c94186439a3321a25280bad311541c14152b71e30206e5316e775a336adeb (by decide +kernel))
    (k 8 9 16 0x1b91bd859f152f71ca49bcf76ac58bc4fb48df891e06d85467d58573cfc68b8a179330e117aa67d0c9f3f4e9425da42897b563b50fc4a33d3d65ab22d07699ee37ca4999ac1c2a7bf260f3df47f985fa8c8562961cf31afc749813dd86b0b3ee7ea3215c2e1873cc6b0cc5fc983cf3d1a57432ac9408d5dd225e6708e912c2b1574890568ce26d85ac9496b99d1b69d02b5a5cb8d2b854747844b4c88fa3142b150a4676389ad5933349a56ba1a0317c6944b4d84b7c694158a8578467630e78b1f07c50ae92c33c828061b128c179215d260ec35ad11af037a868158a83d5b0e6f7489fe74a44f84a0af6bb19e5406d454725ea414462575a2dda4adc60b75e1cf2188968da91f39061378676bb1e3d79edca2182b0d46e9da34c0cb325f27c6b5ea4400da4f963525ea445d6e346663c519aac15e2d8946d9ace17b41cd0695386dd10e0695189a27abe4c739254c69d8c2f0502e97b8ed4d2a70e29799039714ed9c20e7597190e154e1c56e194a6a7ea274648c42198ec6c3e1b26879e0e1983b0c1582deeb192a40d19c67728de07e309aa136cd2069598c14bd83958c8fb0c46e6769a659a7ca80578d4b848b7849964bc7853c70925039b331894687634ae2ff9adca6e8126fd60734f9d296b8499326878d19c0d46cd4640e695add3630a6191e615e8e32a7320db074adab2adeb (by decide +kernel))))))
    (s 102 (s 117 (k 8 9 15 0xa55bcd2610ba4a8d1e15659c3b138f92e3c254e70e74635af4659b525ae78bcabc1b0d54e1f4700f2059e59344038ad8b09a3dcafc387306679625bee94f204b4af2266712c5da4788a14cd9cd2d7a38ce03a5bcc79963cabefd48931e24a2c19c16aa54c5fbe2b63ed52bc142dd38b3b52af15f5ad649c3eb243060737aeb2f343965acda3d668718b71a540ee95a0d3a6ee5cb2eef52eb3236cb65b3e6b64c2d9e237abac86097704eb2cfdf82962b8288ceb5acd6a5177fa2260a473a127198d87792a4aac9549656967922e0f909341a4d82fa650261ae7063ed127f59539cc082aacf2b5ea81faf4b8cdd097a3d06c5a24bbe22dccf0380d724acab01b57f66c84644c5449c70b0429b2397a88d8b14b7713a560c92085decb126c3054bd669ede27571b735a799706b659b2b9e97b73aacf255b8f9c89258796e664f15cff21238feb5adabbcb250fc2cd5c908c70af403e16b3036190f179addc4bbf0ab81316836a96b6acd7c99205e1caf86102d8b066bcef25519ec897cae2bac95f25192bf2bd2ed3558a5dfc696c9f26678b0414c1661770a15e0cc53f4422b4e145b4aff4d571425b8f078acb47e296d4a7792a7a4dcd69e2c1010bc33a35a62cc152f2269c4ab3a782eab09a1784d12c18a81b9d6eb40af46c9dbe0bc1ad75931afcfd24432e02ed70fdcc8a90086bb66bbf7328005ae48fa50592dabc4f004b6182979505e492ce9705926f2042341b83eb4b618215e0afb24a12c39cf3 (by decide +kernel))
    (s 121 (k 8 9 14 0x21515e796eac946e35913c68fb28cd0bc8f066d9e2341b0f1a157baf0d79a647ba647b8861e2c38ebceeb52c524491ac992d4bc6afacd5fa5924eb91079b0f540982f3f1a75ccaafd5e3f97136d3f5422635829e592a10b0550648cc6b5e3e4bbbe62b61cd6991ee218eebc75e7abc7d5467e783c799a0b5346644c6bbac87883c761c4dda14a65d9822cf86a5e2c7fde8c41a8cdae932951f0fcbac92446340827ea8f2083f2ccb45724cb1c79ba91c0a15898e83119cde3a306b226d5a31982ef24c13e0a2bcbd725b60b864c5cae60b864c92d95ab2bd2d95569bd0f8f8cd1c460342b9304b62c46cb1b957ea48947973d523c170c6b066cbc7d92de9793252caddd29868af5f3305ad745ea7134325fac96924a95d564a97b17d6dcc46e6d8cef22b0262c5982c125e0a2dd8b2e795ca732ddd298747ba8381d51578d61cecb75bd911e25bb9b12b046839b166592adf0b4b6c15562ce92345cf6b2554d1d2b63c958ac9864981475af26cb76e0d644d968fb28acbd525c1ad940926d336a4a4168623250ae4c12d8b067097caa46f0ee65d96ea4cd19cf3 (by decide +kernel))
    (s 93 (k 8 9 15 0xaccb13bd645993764992532d5c9535c997e952c59a8c92d95db759821aeda671e1922e958968f178f53833849569c185c5553d56cb406937704305a279568feb84a33cae2b19b0b40b09b75a731a94a6ac1854c06ae41325a8c88ca579b7c2d382b5695d56cb47e2ad72a605e9d3fd715b16aa0985bc118e598cf269f399233d9a8dc79a24c15334a3702c8609054664de170f2a518aa37bbcc889ee4088e95b5659a3e1305ea80b06635d64b23549044aebf094e598eb2099c0b5db87d64c74352d76a508d22289ac86937aca8c922089dd60953e2db6eaae159913c2f530a2389b27917c2df29598c86c384b8d8396d128ae72691103a0e59660b47eb5360b59a704a09d9f51ca66b669d9fd6e9a22a39ea45982d1a3331aed94c5fa1d5bbe28b3fad954fd0cad5a3331c971905466a5a30f01a9b459f582b031a448ac6a091998fc64a54445db85ca5960b8b335bf598f16055ff4d5a56b596d83f906d0add7ce958960a5e170994a5713489650bc14735c2f085e0a374a37f3baa5644f0b21c281de6cd70c481e4bc4ca48665a8c19873 (by decide +kernel))
    (s 89 (s 133 (k 8 8 13 0x176f2ae1bb6b82344aeb40daf81ab1dc4f72aeab05ad7dcd9e7b980d782db3f8b279d5674d733c359eec7526d370f23e8752bd548e1ce799e5835755997b9d054e0d56b055bdce6ac35261b45be062f038353319a4169e4d5cb425acc62b05e368304f0755aa75cf3a18ab9711eb8b93104fb05aa4cb2404353a0b901a0364b2192b843d800d92d883924cb9f64398791c54dbcf301b3ddcb1dba305a0ac36aeab84e8e3e11561c961ce1913 (by decide +kernel))
    (k 8 9 15 0x8e0659be02335bea6c56297371d2833ccb575ccf04b404ddde533a54652a3289c576b05933c5f2dcd5eb9f2c598244f34d97126a669f2cc6a30daa314d6a9e49973856a92a3aacd23df89470f15aa79b7f653b98f091991311acdc41d0128c501cf2db2e34eb05ce4c821d0b3c5538289c19b82e69b509151b80660f112f2628b3b2e1e2a7705e0233c9041a333188d13e84ca67432d11c932e62a84eb7a90f01d11cd119c5cf56c3e1faddae2a3cd2e6e235aa786bb92c9691c96b562314eb2d7e29aa79992267a346644eeba9b4354427389a83b3e940e9df0819aab33b6b330e8cead96e1e866aa5e830cab85a690655609bad13c701b2dabc55ab4bcbce76d0650f0659b2b582c8e99c1a3bcc14f34664cfd2f9d3ead13ebcb287e1209acd62a8b60a4ef7a9cc3d05cd6e4d4a67433854d304d3294c9f7a3349a516a16431542d1a06aeabb4832786bfbbdf6b91569d66304eedbdda71abf2d463b455c9880553a650f6124cb9fa405268bc5aaffcc5b2c4a6d7a8eabc5752be79f1f0923c968cc89c248985136c88b90db2aa07eac8033f4fa4d54f359a95ec3527099a8efd442ab224f30e665aedc1acc256085e16034eb860d89accdcb85a75c1e6c912ad68cd0b31ccdf22633326c96d366f05dae8dc8be166946e63b26d974e1660cb219e54b9a4ab38a4319a4bbf0a9a694135d1233227a31da2540b84a4a2ccb904c970663672a30db859d78aa5cce29ea1a1136c90f2e150fc214b1e08aba1a339e7e3 (by decide +kernel)))
    (k 8 9 15 0x59a5e6fb4304ce8f09ad1bcd9204fbc1937d52ac3d5f4a9b50af769c41a8dabf4a2400ad0c19330e621c0af88710f9e10d46bcc55156f9e74764d043cb2995ae79897ab8952c81acf35e7e301a5941e7a8f544f6205a5f2c4f8ad95a90663cc91daf439132ca07c967cf06f83008c2674916e44d124ddb20cabf152c5be375a8c8905e670efc004df54aaafc38a917d09520341a8e9244daba4d5664445739a39134b9e665e2e43b64b1304ce2b11b644421e0dc4adea4cf24de2ff2c46c37628be8625c2a9ed9a191292445bd018e0bdcb1e8c57134afd2dd6f1f845933896f90be26c1655ad73cfc7a324b1c5579b6d63baaf3f5a1e174afb406d735ac956f12c156f5e6f9456b450b049d296418663053245cb7571492265cfd6eacb6afd3c925bb5db8558b344fa89f55a91d35cd5ed354b32dd4156b3188d16fc5fb27564a4df3b454e5d0e79e255c0b7227c195e9955fa62d6889e314a5fc391b305b49226b585dad16157a25bcc60ae75bcce0a97f0e54312c956f32e01b489929952568899b3ba0da6382d5267984c88d16ec5ad1136ad76c92645ba9e153c57a595daaa74a8783652be8e4a579964ae1bbaa6285bd1644d8b24d0b5a635398b0c69b56bd51e4599135ae79e8d2b (by decide +kernel))))))
    (s 100 (s 117 (k 8 9 16 0x65dbc0f654be0e9b52f02cab05a896d965565b4b9d8d53b78565715927b3435aeca21a90f2bdc16d02eabf4fd6a954973b3c965b40fabfeb2bd2d944aafd22dba40596d922d34f0af144a6f45aaf2c7275c4a6f71bb5c0ee6e126fd4e935e7159640b6f6cf92f013a0940c940bb18336565ab48251d0b074f404a064a15a3235f9b54343ff689f0503c4ba672e7833a1c132d5e605d57ea07b2b9e0a15a3bcda2d0e665b743d3d2cab21a0412450209797c947c819d5f8ba5d0ed6bd7acc5e6cd56ce540cd79b8f062acb6bb45e9d5ef92e613743260bc196673b5e1c2b2db87adb579709519af07031caf26fc385763dce969dd34782d109b4374d1e0b42e96c932f25122a7f9c55cc17b58d35e40cb696dc18565592cd62a5f8b358d39cd036fa36b09a8b5586c2a7597a6bcdc6b580d6232f5797c642f4582cab5db1b72f866886b58acb0b82b37e0ec69b4a9d983c0b2b2ae06cb359962756560c0fd5961982d9757b9b252caba1ee6002da4cf80058508c16164be0fd6abd2c9692d1395304cba192dabc850f4d2d8e0625af361a33781230455b28159caa3215ee6c8af61a97596ce1255522c0b9b8d651a7a9ea21cdecb37833c1d8ea6b05ab0e953651a6cba30f95a3040ccab81d2d9ff275f4b85091568b1b70fa58225b0d79873 (by decide +kernel))
    (k 8 9 15 0x1691bd73a78d1335cf5e37a8c174fc57ca33d3cd7728cd6b0ac4853d78d7e33533da9928d0f021bf49da46fb51bc9980dabd89546b5ad26a356f055bc174bd1eadb2ecc09a60cb1adf28df4f1a74a1eb5e93f1da92d854e623459f1354a9eeab463526eb00d58edcf536372e3305d7d295781fad5e05e8cf6fde6a55e9469da6cb42f9335dfb84d3065b1017190ad52134c7d674c31ac5287c0148160a1e0504e92b4b4ceb49a5743a4a5f1356ff3a5156f92af3a370e7a77553da849b4d0252439058ab0f49ca416fed2ac6f6aaae52d5f5da7934cf08a9f317e90570aa3af34a10d32a1ad66b568cfcb4dab5dd608b4167c962fda55fed71acd61d56eae26f59ac7cac26981bd2f2afeb94a8d5bfd3a3c1b65ed4cb1afc72960f962c49ca5698b49a33a19135533d7207b1e24f485963c4f0e0a4af0e1968b1e24da681166b1e1c12e46c931f05e9381acd6bd132d268d86912efd239d0f8c9d5dfa473c5769a244b8c0b1afcb55d55da058de65e92539903d8b1274306749aa8a25226974a593afc749a487761d27058f6a16c6a73165d18ed42941c18d46af3a72e95b980d319adb1b0cab4af1342c1ad0abc92c7d811b0c36c172cb1f2c2cb1eb42ceab2cb1eb475ed60358f22659548572cd7ec47c424c7833127791cb161dd5277b1d474a97baa8ec66a25f6b753563a8d6b529587b1ea44f84c79af928dc66384c0a4c1cebd5a1c26afd2d4d5ea41cc0b54a901e9343303023ad8655b240f0250acaa81283735a6eac903c094209b240f02505a62cc89fe4882463c380cf49af3 (by decide +kernel)))
    (s 96 (s 117 (s 101 (k 8 7 12 0x18877b2d4e1caf03fb20457a178582d2b16e773d08c60ac721929d45e891381761a24483c02dd41bee05e1c163d68eb6274b836eb0f24d13878276a24aadcb85967a80a0dceaf2592e4b04e14c5565cd5207c10204d54afed9b66e403cb45be7f8a1e0d0b2ce1e86c50735a85353aef5036190ec7aa07839297763c38d36066b15d8ff255c3618f71833 (by decide +kernel))
    (k 8 9 16 0x352c941b1f4bc34f044b61fa436b8e0fa9c395fa97a62c0b59a1c03d8f0da5dd93430e0595685e160b4e9d5c60e92b7b1dd56a0fa9c3b16e372fb2c72ce1d6fe0c5a1663050bc19a19fca65cb9140781b0c8686db561c0dc64364d1e95ce75c5fca37fea829bd1c38e58b59ab5b8e076ac7b9c0b258bcb3471281a0581046c9c387303e8902675b0c960b929b3756e757a2cde8a6de0bc50cb2c79b1c64b178530f064ae115562b62d156b0e324aba257f00a4d8675b131c82d8261eaa2b64b29900935d2569c703a4d1e94e98f718164a4b24eab72a95a819d749ebe2b736962c0b074817075bd40f0364a4b24c96ab1aef55378af49119d767b5481f49a1f1325c3f0b58ae7581361b9749a4ad5531ee2983d26db7003dfcb1db391e625cd629ecb17d95ad15c8db957325562e0b07430481713b274b54e958d721208c7943a489c4b61a17397aecbf38da293a739b6f426999659eac3ea8507364892d6f4cf6f025ac7de3a80fa9b4d8acda0761ed3ea05b17a2742b91207926c33a7d9e0f5c0c36c1643b1be78fa7a059b6288ccebff335822dc4b95053868baa4d98281396e362d06d57e60e5cd6b6ac725902f0307b304f32dc5a789139d78c1c0964034dbc78e6c6f0c0c1f202783549d09302d8f15a157e961db34b4362e7337900e66b0c14de8d0f07158a9670e4370f741cd958b9ae0749a3817635533c3b80b08342bb171e4b40173ecd8e1b115c36206a3452e7f90539cd0c1c21e605e0cab55358ad20263901d863ee6c063f7265e01560796414e9cfd2d8f026abc7ce719843a65912ec78371833 (by decide +kernel)))
    (s 101 (k 8 9 14 0x35207f9ec7892cb6f75e3897c45bb1e1def2e36be175a963902f4b0d769501f8897e3956244d86a5aaedf2a07b02261b43be204a32ad0bc2da6d91136f03d13d9c2d4e7b788b9c304b25460785321c2e7859136190fb245c9327a1c0688d6b809b5094e4402d8fa4c247519ab1eb5b240ec444d86aa277631f7207b073c970688f2d0bc180dc0a18bc706de0c56c16b2add4d56b1ce1d841e96d7a2cee98b72eb2c783b1296e331aa91e898a95d2d8f95c0c34ae9552f56dc030d461b52f9593d6849d29cdf222c39ed64a5de8697761825dce98b5a75004a85884ef61d62823a695833182f2b9e293a52e15e8c10d87c384ca857c01ce1265caa1ea5e3a5cce061ad25655d8ff3a5995395e8344d9c88991c88e2f5db03126c58e6031faa67a9cab4cdd58c39833 (by decide +kernel))
    (s 121 (k 8 8 14 0x6953d931d570fcc8b7a0c735f2bac955be16a580d6ad8b6c91f25a7b292687579d1242b916c59a824b2cdb87555aa6db8022d8763bce1106a05ad340bc3c520ab5aac1e0839d8da6f378259e59d562b74eb5c83985e2d58b344aaa910c2c36ce439d8ceb457187e240fe3f4f455ad9439d8c8bdadb3b992c383963c543bd8e0769da6cb664bb1ea81d06d9b38739ce10e54b856ad8b0ad734902761c64b99b5ef8e3f0b42d5264ea06eb0cf1ee30b52f32e0861985d9a9e0a74d527348665d0b1b0f8649212a89c26a0ae12476180e576b25609b59bb2568058242b6ad8b2278943a9d33a7aed4181fb59640a4b4fb1cac2879ad8cd409c5639b1039cc2b5c59c2cb78459d564a758edea66e45816c5833 (by decide +kernel))
    (k 8 9 16 0x1498495f01a68571c9aff2a029a2966c64365b834c1332250cd6c12d9dcb34d2568c609b1a16d9450a6a5fe487e3ecb1c8b91f93c236ad18e44d4b24b1c3b99eeae089e160b70eb40a84ab45d68af84b8d4b05a436198c978e4b68e55d2b10ab0ccb35b6524c785c1d2b9eb598ec6490aff921d2569c6d5a566b5768f3ba35b7465e21c4ad12bb486d4890678965001e0462c384aa79022ec36e6b4e164adf8a8d8ba4a85bdc667063a99c3699d4b6a061577b6d7e9c125bd2877bc4caf24a365a1ce09aa8118f61090e6b4c599ad338f784a7148659addbcaa59e96e6959256fdc99d6f2661c4ab50628c59d57e9fcd65d8c5676398dcb34b1d4f6368a906b1f0f227492c9ad1620dbac46c331a968953b1f6a1533636398c323c6391321828135749514922709b01cc19973c40b8af9d2ac7079ca9c0e870cd9c398568907f30372d26bd040cd5afd5140ae81ed1618026a5a6d8aef5ccbf30354d8d166083c4eeb4cdd01c79a8c86c3e1bd609e485f0b0c89864af53bcd638205ceb86a72c8863913bad4bc4afc7488bb0d0fafe805386489b1d4bc2cd3b7aed8522fb5856497abac253c28cd53c66bd6a3e1925e8153dd789721203c2c89b0e12e3219cd63d2b1257935134cedb8063a8e16dd1330da954a4ce728af5873daf97c2505e1de178f4bc38893251b0f868ac753dcd63f8d558e959576384a24399538fcb1ea29244ed240398160cc8b (by decide +kernel)))))
    (s 94 (s 117 (s 93 (k 8 6 10 0x14981b9628175d65f8541bee55dfc78190c36b85a02adf37f51b9f5970f6b12203a24ae198d183955a569970c69b755a94895666c2a7e9b5a9586439c0f8763 (by decide +kernel))
    (k 8 9 18 0xe58ffc9de54e93790258e0b35b3a1e134e99e58f35b18731c8e58b45024d31cc17d5cd6bb576dd51663325cb2fb2d7a5749739d74a6273b4a86a1505f5795aed12f603205d942f85026d4f8ba4e32d7be38b42e1588736bbbc817e2623fc8e4d9a97549de042a70d832ed25dd1345f8ac705a56cbe7b3873e1de51406b51b62bb7765ba66a54ec7ea04148b05b5655f65c71d964bfa72b020225c721cd8f4a052b8775a96090009719278f75ea7c23d9927b5d4b873590cf6daf52f2e67b62800e58b5ac922a2322749a4ab31552cad1c3a570dc66344894973512526e37b324d18278715aadc6c5792e934438a660b486759d31cfedbbf0371dc56b360465f675227448978375a40eb31a64924796564409373aad10e59348c5f03b679cbb54bcaba97a952219d6accd44a2bc14974da2ba4875fb2270e29643024d66bb5e2ba2dde2bc1493a54bc386344b2a70d6438a590c1027c33535128a70525cd5bb8652ae9d330c9de2454cabb1a3a4caedd2919d2dcb01a8a9372aad534ddc912242397311b5703051efa403a2f678ee412e936bdf1c59738e3cf483340f3b4c8c597386c1e090ac79f640be81423ecfb73ae3d969352c1d20021dd60a5f655953c89b26e8156b05322260304a1ea4c598f55cbb285ea5acde3e961b52949e94e7592beb244c59d560a64c45dd36a244934d8fb2c46d5a0d928788bc956c90ce23cd0b0c8f14b05a19e1b9663e9ac5592a7994a82f544b32c7eac17d5cd76b25d49588c97024d7038dbd56b4c63dd1450bd54a72db6a1e243cfc60a650424f87ea9782a902c1396491e7e32aec743 (by decide +kernel)))
    (s 123 (k 8 9 14 0x894bdf2896eed9e004d0b8da5deabb2e38609dae8cc86893299ad484d5695b56358e70f53f369978a048b328b990c725dc4e09460d6d589324c2499255702e60946643d276a5dc388921a24bbb56978abe54b54a9e40799a6caf37584437c977b26ac4624c5239c2d669908acdd60e16a58cd19a6786547c5d0daaecaa059e517321ccd260b74a35a97a832df267b2a5765e275495a977963ec6d528c46cb6df28ab4b6ac8b19bc4b34b990d7cd129785e640e992e6335f3c59726b04cd73271e5cc2c862a2066ef72e0129663d268385628025fb2e14b0b3ca9e97da7efe0843598e8619d261e94aa839533fc0e79bdb15b8395dd60905cacab0b448670b4abcfd150ab31a972aadf0f0e1ad1e1155fc5f334ccd26046694a627959a5283909119776c8395a3381ca81cc8f9e2d1681cb9a0eb31b602270893619ac88baf99ab3ace65c5d795e29463e190deb (by decide +kernel))
    (k 8 9 16 0xacdaeaf50579cd4aba57631ac158bb20ae3c2c32adcabbcd9281c2d5232f26d57564176312649c3c36a5faaa5a4cc7d916f09dae97916d5ee44b72e7d8d2fbee8125e670cc2984aec635d0cab5562f0972e125452f53851920259261539d24e988eae6baca9cbba3016fd46569c3730dae119b13eacac16c2c4b7b80dae2098b324fe5c10ff29dc69b98a8b3aac1126489c8ea31571973acb9ff5dcddcb73ca75a271221a3381c251748b5a33b24341ee4090789aaddc23f7880606e598da682b9d2f51758e60f85c2a9cf6a33706352db33480a703a66e94f0a999a1cd326a3348730182828332e8cd59b4d3da2cac811a9a8d12a7926099741f167364fb511822503649120d4e690e65cc86c04bdc64384924836d41a14d2f8551caf84a0e649b84caf9c39a57335662a678abb7567a94af06bb2ef4c996a395f0941cda9a252f44552ba268bb3d4a252b0c91c4b92cc763e1aadb373e781f2da6edcba152a6a37055afc7b9fa13b8a2eb49586dd266305f386529cb05e3f9c12e5c53b19a6a6872c7f902e80641215d668714cd28a63fad4b2adeb (by decide +kernel))))
    (s 92 (s 117 (k 8 8 14 0xa9159acc352decb43bc0c5d220de80bb553c92f5a36a0af6fc41bb2d3c8379667906f25a531cddea78e56f31be408d5acdeaa512173fa0203381be586ed6c9b8fd95109019b270e2406f0385b0b492b4f47a464d10901bd568344d1253d605a24c29f595a0eef5a3c5e9ab0ad8b64cd101db37c56c9dbf0fc02b6c907db3a463c19f662be49e419816090ad4bdce936418c5ad52a57fdb25c56c90ae86097ad1d5d2d1c1b2d62d533459238136b5ad93c91ef2deab64ede4366fda1ee0cf06a93ac33c30e703b186d5525ab534ec37aa057cc3685735a70dad5c640819ba5147bc005da1ae0ca1e0dd387f04a95ad6c981876cf8c39d8cab (by decide +kernel))
    (k 8 9 16 0x5646f80158a10d79f482446761dbe4d69eb3a7ac8d7080dc0b5e9331d648f6aeb335a70cfedfdae932c6b4aec7235692fd3ee70eb4978d7f9d516f816bd2663a1957ead942cce094610c6f5c893159498f49aa57245e5fd922dac0fb54ae4c80f936186a02d8b0ab503f562b4ed4b5956990e193a59240c78dc3855e385aa23aae77d54a7a31ad7224f1599343cc56aa2f148645a33418a88d2a4668f54af460dfa431d0c89acd8bece550a442975a9942d8b126058ed2668d3229d66d9729227c917127b5a246f44783424cf245b1605c240011568394c29337489359b15d9ff695743fca8d92bae95400849d0aac665be48bedf6006a6dc66aa831262c49b4dc48b8700788909363ca93237b1072c7a4e060ce16c8b733ad76076e2933ac8e48fdada6833b1d876598a94c069169c99957158cd03812d56b5c8318bb54a1cf1c39d8db3616f5c833eb2ae078b1e0b63ac872572fd3b520d72c59138553c344c5d806603617492c16556a922e5ce66f5117b5ae4c5885066558164924f9f8e4563f4ba6cfc76c9132a0e7a30dad58578e86a94d8c9bcac9fe2ce1cc66e843e2b513394a05182c9e3366b23867460a15e7b1873e1fe43b957295a4e3570da74c36957496490dd6e8da90663d4ba74353248e19d1b518d065409da9bc8e19d18732268cdeb (by decide +kernel)))
    (s 88 (s 117 (k 8 8 15 0x3106029a43bf0c2b0da2df862b4d067c75ac180d3ac005d2870560eb5ce96b0af6be5b5250668314a056e09560578e2cd06fa4cc9ae50fd5b2dc3c5603606ad01be0c52cb70624e1ed703e4c0400356b83ebe5e0ce81981769f3de973030ad8b0544877f2e802e9e1c6e6b5cf22ba4818a56b920c801cfcbacb8d62b1db9fe4d9f1d0f07392cd0cb3a587255ac3834ceb9cf8a38540d2050c8561cf8763b5a0be540d9f1f57ca7343800cc176f4db07c024e1827cf0705881d0066c5b2d466fb3c0e861ff307a583d08cbd60cd8b8ae946bd2ed64b036f2a6e980d931b5c56b592f025eac13e7d0066d95cad31a75963dbbe05af49e1d67eb81e96e3 (by decide +kernel))
    (k 8 9 15 0x14d9e0f49d271b4d5ae2deb21c2e623516ce1cc8b051bd062b4c15ce8c1c296f827495a62cf11a622e68b2971fd663dcee439d9d3329bad4ec5c25af1be93a795f095630e615ca5c7c37ac96d364be4f0e1a56b2ef0c9e3787386b98621da691fb5817c97be1418225f08d2630cca799ab7848b3f231a384a5093af044bcd6d5c0cf2d7816c58246f948738fb5b4dd3b1609dac562fcbe4ae58b7ac2b1482b169992e5dfeb8790ab53d635b8c89d299c984b4bbacde19139512189499e1dc4965ca79439e26568b41a8f11bde88a532b25893dac0b94a64469343d085eb2c93781ab40e6db70b91744e970e603b51bf060a05af0fd6d99cd0f49c312703b566f87a5f2d00def4134cf22e1ca3c8b25c7cf5a674794391624c0b62e521cf3e872c572b7529539964ac78d09302e52f577834a9cc6f5399609f3de83be93a489381d8cb3a5d8f44e90174bf96aaf58d7391bc88151bbe2b63cb235bd64ce96720af58d6a314b1266efd2792abd63591371833 (by decide +kernel)))
    (k 8 9 15 0x1aa67acc1cabee589ee46885d8c2695781b9b3a30cb21892e452b41c34e9ca9b4d1a6459270f8543c6f31d648f6ad06aa19554ad0b33866d4abf1d2bb18df432ac1691f40ad1febaca1e821f090390f470d9287a069101c876fc207afda31f9619c3e860a0c87a11982518378a6268d7e59cdf21bd06d58a8a746296ac33c799fb7a308e63617cb1a6ad0645913649b72cadff92a0e7a30da47dcc568e0682928790a180dfeeb5feb73e7b120e1b56ebb24e824b64af12d1e57f9b1a25a309ad595724fa74715b167946f6aa732e074493141edea31f1d93b799089a3321c4d7cf93f9937673fce899b1ab41b65cff7c3c3052a61bc34658e2699d928746e44c46d17367e519e3e190d76eadfe709ba324a0532504db84913f9d1384910d9b5635fa43267166f97391016baed7255fd78a579108b0cb51172cf268be2c572592a96821e331a335ac66fd3242945859a4880aebb9522709a554bd6b0bdae178e440c917c2d1990c328df8f0a55c4d75ef1389a54e28d98258b6a54ab9ad86a572a617a309be1288fb9238af8d19c275c7bee7cb2274a571a85ba0a9f8f1295f0f72342af73e74ae3baeec61cdeb (by decide +kernel))))))))))
    (s 106 (s 104 (s 117 (s 101 (k 8 7 11 0x49c3fd70f5a2210c16a86a612031c267f55183384c1ce6e118d76c1c862a824604fd4ce0983a966983fa8135da83919cdc21da83c6478f0c9426a0d460cdeb04ef69ae4048604d53ae07a93382419f97a933c8048337ad8769f21a124eb606aa7238ed22296948f523c3a53833418a8aa9c19d0c8b (by decide +kernel))
    (s 99 (k 8 8 15 0x36de385e8a047a0429e94885893af8ec90a28eeb52f06bd41d4eb44a17813878825005685a278fcaa35a0af44a5e178b1e09105e0b44f43024d70b129c7244eeb7cc1d029d6b0b21d294dc3f89ae970b853a649d1b3350a6db7c775f1dd3016b6cf9dc7a3148a6c9c2a4292188c93a4458a63815fd5a68500694e14af07a2f145a036b21825c7a304e2a5304c0856a3986d4a735967c070299a513b590f93c318ac144fa3c6ab55ba1db307dac39d161582b9e635c94bf5d2f93c2ab04c041a302619ea04e14d78e10532cb9713e141cb3a741d16e1eb91ea8025407ce1e087a0a384a6b9f0fa3c5eb91833 (by decide +kernel))
    (s 98 (k 8 8 16 0x6b0013e5d2f1f13ac21a74e0db85159aaa138ae7c77c98d3a56fc351dd6a586d514742c4d053ad29785faccd1241dcf3acd6c91d7873e87abe7a5a0525e1cba582f7475f966325a54a7a6746ddf38bd3107414f1a1e3e3daa914a0ee35ad18244178274eeae78702b878e04d4b8ca9e1792546ed695c78e3470384ab7866270b45c0036ba9a3dcd214c0fc341c8d321455bac0243ad13bc1ae4b0ccc1a449a564af436e4344496435d2230a7890561834a121d7c3053be86df2020ed686a305d3a091833 (by decide +kernel))
    (k 8 9 16 0x332749bd16d9d527b48af976b43227b5da78f118559339a54bd1e5dafaa97a287c30cd1cce0b74a462b4568f7f79b7019adb385a964bc790e3460b55b8ad9ac932741aac227b590e064a79a01cd1c215f93c28b91a0c321972ccf49e1a9dc8104775c270bf531a97eaf436eb47378929c7a33cc1f6b929dda98e4734cc7214d4f8b0cb1176d1f69f72fd54b838642b050262345721652bb920f54f1367f05aa6a5e1629874695d86b932220e466933e285703a578b2750ab52bfac954ec991e1e134168534ae064ae5c13894ae4253418337aed31df8e09c3dc579e7962e1497ca8cd50fc488f8775a96f9bbe6a0e43acf84afaa9dd2a4bc3960a0a25f879687a51d66305eb8e390cb9293d6276cd1eb41ce072305a4ad43a00ccfcbc7dd3f771b95f2dde034aed26be7a170c0f87234abeac238265f29f2a5ee8eb81bd22da181c9786a3066c3c5527a55a97a82250f570a4b74e80a7a9c853d496f4cd2a7e243d095f17cf7a7a614f14552f066694252f57cb7506e97e150c92e91210c12b35460cd0675e29cd420acd249f20aba360a5ea857258b9904d09b14c2b860341e29a42b842906f5c8f164fb7aa8374ad969111742d7e58aba7460c220a831470ed48d061cc8b (by decide +kernel)))))
    (s 99 (k 8 9 17 0x84c297e3825d3c5c794332c976fe04a659a4f859a389663f1e2f8710ac9faf1d0c6b1cad7e3a23cd38d31cb8deb4c91dd203507a37ca4dfee074669ee6d8d0665e38cd7a3099287b1ed7aba7d5d3857c3d5d521f2cde848306645a2e79297333dab37700cd96a91150fe38304775f815138a99e86658df2933826c788337ac92432fe07b754cf41f0c2ee6a1d320857c3b1ca48e997abbd060cc8b518207c489fc7ca2783828351a2bd754de3434d4dbee14b18adf7465168322c14db8511e54a78a431a6200f0aec55bca34cd9853c72920d973dd3e30ac322a6dfc72cdf195232c4778fb94851b7f175b41917b5e3ea279f069b6428075af19e5478a35ca6c0dc663e56ca570ca570a61340f028b419e5ef1a2236e8d1ee5f80af338424497220c09a3541913c460a5771a3046b3e7c39570473e36481f06b7a05a473e0974a02151a0c19c8d124706ef2398f2fce8b9e0c7af12388d066458add3644f45f9d4683358345f0d17a718217e2f591723226234924311ee430b51fe46bba5470923c2d9bec6d99191665d254e95fa896f9d1529d434e6b94f9f172e37a8c87293afaa04051acf9b8cc62b45685f88adc676b2309a536672aab48bc9ea4fbc731ce1129cd6e943e3673e63cca6b8f878a82223f2f9cc644ca68d73522d0e2b09727891635bd0331268a94204cb035c0e2a55fdbc18079388d96b24cf126a315ba733f15dbcd59f1647b58ad227e34c91f4137501b713c8576379b3417c8f6b45226236411f4ee9008306645873 (by decide +kernel))
    (s 120 (s 101 (k 8 8 15 0x2e63275c14eb6bf33a93abad87e5a4d1a01c8f418afd7befc9b0475a65915fae2a6209d66f88480719c5fa759f2a40e863b6535c0a39304b894d0cd9e225bd66b6a77b0ed5ce35ea99c6827e2dca0399e45a0d068aa0bce91e49df007b9727d40e874b6d4af1b394c9f294adc9e225bd6a3c51284b86a61039541daa50d7c7878e17051b87ae464af46380a92c0cc3f3b5e0a346fbf122a2fbf1657a9e1f2f1e25b592893f771a5644cd58eeb036cd6407c723d06e910075da8761c3c46946f589305431c15abfc9110e45873 (by decide +kernel))
    (k 8 9 19 0x7529ba3d4824c6e71ad16a1aeb973b001a2c7700747769d35634ce9c32414fd753258d15448078335600b4ef3e70b9c6b6a31f972913cf939239168306325412f3d869973f42aad780c3cb3e74b0c9cc960a04ab95828179603f9a5402318d6aae992dd4eb4c80cbc6b22e860a825214aa695cb214315c94d70c052cf72ae2a9b93257a0d02da057b059541a5305acff13933661342807404b17b0c4b7ae53296c99e45a0dd4cf1bd29d2b5d3265358a58645d0dd6efacd0d1bbc06a56e349a8722deb266ea83d687ea0b408c62a6741dadefe186bec33997ea1340ee0c695d0c6b19ae4c7748170a75d4d1ee4921a0e524c33c546895d0c8b94fde0fd5662ba3c646b61be47bb0bbccb0f85cf639640ee34ae060f37948f394d0d06f5a8c54cb411f2a07b56c212abc33025aa4c81698c6fb5f27f7a202dd3da81e35d336ac11bd87031533c23416e604b049f36490a24d19e45a0e53f79a416a57036c83cdd2814e12c85703a8c79a0e3237830361bd723c7d686eaabc096b8dabf2d2f054123f5bae97d1f161c3449bddee9f27ee95b8d43d7ca97a7713e2f7933c5ea46d4459135515840b6aeebbea55b5391c130a214675b0ed7a878078dec91034d58a89d870395cac27501a5f2a07b2668f9ae56b882261f0e548e7c049130ec7e5a4d116acdfa87805c2b32692bf5424322fc6db728ed66e3cd700f9a0dd3f91181db23c0566f3495c78830561f0d9287751ad478916f58938503aa44fc251c9e151276bcf903849d72211e834cdd11f6775027501c2476045a57e5873 (by decide +kernel)))
    (s 123 (k 8 8 15 0x3f682d11c9c0b8a8a813618e472e71e0891aa8f012231260ee779b71080f21a9b669cf1208c09e936add44b2f4a75d6f3b639f9f868952dd514688a23f3b8229ac16ba7ce25b022bac86ea7dc4bcfa431aaf64380970e582d1ae6cc7fbe5eeb3095aab240f3e02c3e1893ac82dd3749d303dd7876ae3d26094a1ae8932d2eb224c8b6afcb69a47a93a796d661a4d7f34697591e43fda630c9cd461161922a2ed68f9bf6b872341faf9c52144cc8f74e93c48fd24d6470ce24bd1a7d65961b034bdb317896e5a2a5865c911a643d2663a1d24cf13893e68f36495d68f9d126788969305b27e912f25f274c5625b97fb44f52cc6c368bcd6936f3db45f9cf245bac0458eacc6863875983824098938e460b7cf75a75cf2543cf01e623cdac44ae060ae7b5e18136adeb (by decide +kernel))
    (k 8 9 15 0x5a580579e8a23959582e247cc69fae833d871da94df3ba48bd1933249895d258d470856204d6915cfb3864156bb950f122f46d44cc8fb74adaa4daf741a7ea141181d86e97fdaecd56b674834cd9a214fc629108719ae5e02b22e461b516b8dd7cf297daccf1d0ce6ca601d37192c1da984f98bc4b72c15cf16e8f8e8e0ad41271e8da899bae3d4f283445cbe274834fc60b34e391e274835c0f2972e3462f23c6f9838e53bb5361aa474d29c624d1860d7fdaade1987a540fa68969755a24e5a9356562b506a331ce40017250ae72e7b0f160ec1c60b8c0723182a57920bcd204e565629bd107a375b840a04dab2668b4b606991ffa9787a3278d690c6e90ae17838952d876355a3c05026d5a8e96a96e70b61a6dd2b9da79eaed58be8959a75342bd1690c980ed60683b512452bce14ed43225d1615b6d50191a6a6ab47f291c0b305a63026db4170ba205c3c9223125668f3773d48599861c8e53e348ea17a2b1d89d8ff6a968ae92241aadc2f89b3827885313cce129723acd6440136ac49f0deb (by decide +kernel))))))
    (s 102 (s 117 (s 99 (k 8 8 16 0xe4a835350ad6f3551acd5175a96790bdea12b485a2a9f94f215ad6a5e16e95382448304882b69aa79bee98643749de1599f3913749a487e771e8f129921ede2bb7e251227e30198d348aed775f8c53a22f0799e592e96c962f9ce82b457add9baab78abda75a313e1629120c29a642b068824309e6406f58a25e70ac89d16e9200715c2c54e8162f3a0ae8b51a2f42745ae4343af7234a20ad6bc48fb78aedfe007c9f0b58a81c570b5187391e27144b0f8b17b07521d17233551833 (by decide +kernel))
    (k 8 9 16 0x992cea1c06a99383340d3c5f38709204c941d2ad68e4715b0d2a41ccbb2d0ce1e4634c46e93087831d3a33acf2c5d4878e911c9cf2b78d34615d65400ddaa2625bd15464b58f73911158f51dd6a5d658f1a12449b254f35aa478291208eeb21a2a29b39a0c913a55a09b742b35b16e3d1b244b8578cf8c76e9205bceb31a289aae2b0e99daeced51683748f7218039b6416cd516e9a2dad6b91c176a8b92951727ecfd65719d2d06fd29e0b746c5e28b70c99f47d659468f11c1cb3a3dc8d1d30545857235adeb2489f19d2e33e5a26132e87e52af47897238ca5e0cc47eb8953f8126d347bb4d72d4b2489047ea22121cfcba4fa98f4b21926739c03b929dc10c568ae7b7cd5baf14d6b45c6633cb90af9c0788918e476a0a038498fac17c8860cceb25ae74a50b36ef52db229058f1277590cd6c86a3ceb2e598fd4b347c96624705b0d571c3d928791e269647a38ae958a1244abc398a43bc841e8c4872191b0c86694bc18e0930b9c03b90d086ea1dc19a8f156b0dac2141c270073919d73940473cadfa3a539b84b59aa0e120715c2dd2436b0e7230ac8b (by decide +kernel)))
    (s 118 (k 8 9 16 0x2595a6097c699c0b507a244e893ad09997a395bc747388493cc76b4a436521a332c6b0dae799ed62f82d186d6adeb5c8aa65098ad7a332f14ccd785b5f022cd377f87cb37f3ce5092598d7375c37cd919c819637fa99d4836b56f59a457c7979a548d24332f8116a3c4f2a4ef355e2a445b2788265560a9705b245bb2ad634f5e66490e345940b59168922d39250f69d188e54eb3c8d684c9265079121d53334cb557ac6b01aa7993d2d78e249895c472a75e235a13dac570f4037f2a047086b92e5383656ac46b61b347981896b598dd39d23073ca0c6b4266391ae508642b058897e3d3e34b05b52284e46295a0509bd62ba7f38af1e835a4211644f972f8bc55a97325f2b5657a5a660f15a45a0f143f2f33e38e566721dac8d55ef6ac6be58ad533e3231ad098936512e2ad4458ab511ea7cac5719bc848c6f0da2b65c9e0b32c557354b952f12420f32cd42ba1391ee469275af6b656adbe4eaa2a8322c89873 (by decide +kernel))
    (s 119 (k 8 9 15 0x125158fb2f037ca6f3e5de5099162421aa6f2c5e591ed5b266a5287c2d0f5259a85d53e419122131acd2806a12870af2f96c109ba8b24264590d46a5fa96490f2c8b9c8936af2b752e59f852b6722461a968a85d66d244bd9796c354de7cb420d64331a2b67d570d9eb505ca548a4c304546b4272335351e74a2393d29314bd50d6c910a789349bf4418f4a75848765b663be15af4d239f42de60585ba5badd56b51f96d5997b939b271a7748e0ad4a737de4d2b592594cb918f39542f270a7a96af55e4493293c1689eee97ee54f3db8465c8dabd4ae6a897d979645ca85e2b46b42643dadd5af4bc06a53acd788530bac8e2a0414d59172a35f0eea95caa23ddd62bc011f8dd44e2dc5619a56038704dee9038f35ce24590f6be4cad77447bc96c932c576b01cae0ecb91913849a70b6174736a76acd58e2ac7f2d2b35549ded58948ef22ac00f67996abd509ad96433561a570a84918d73942466724421b5635a9f215226058adc3931298645833 (by decide +kernel))
    (s 121 (k 8 9 16 0xc78e3788dabc8905de41060b11a35f0d86f963d33c3457a28f12f5dd44775a970ca40f65de7162c9995e294c7d91974964b0dd50988d22c89f24b845fcebb5ab9cda38d3011a4d33c89b48362e52c2af2561f5cad221164cf1cbe132c88a39ad525c1bf524cabd48890580dcbccaf244d877590c76b905741a5cd5fad3b9d1078c06f0b2f477a267ca9dce88216a1f1b6105b43826432e7aa874ae18d66394a17438053ba89ecb655be15e86bc46f21294af2921bb394933427b5ca5c3b763e284c3335b4b598ed6d5eb1bd9469868a3b50e35a13e1c8e54cf43d7688eb3cbc42a05056411a5153d262c13e7d678f200facf1e4056f58d7cb05f7c29891a2916b5caa9fe5abf7f9fc309a0a529665926cbc8249574acc609111c922782c89b0dab257a7cbd4562a228ef4d5a5a13b3227327e540f33c7904a45de78313ecd9e54f32cde298176a5de412a108b218d6990a1378c91157e24bc974bab8b3ef2522c99e57a95380e5289e29a2a6b9faf8659a3ca6fb953acdf7950190ecb61833 (by decide +kernel))
    (s 123 (k 8 8 14 0x1d616fd10dc1badd6437501bb4ba6add419a569983d08d423416accbc48e299bc47050a4c154183ea3411ba590c10af8b4264b17a0f57488c2909897e344f374620b6a4af468c56844c1e896aeabc3ba74e471e41e83bce39c320f34ca3ec44c980d96cb11b0dd227d50aa1c336415ba89623c449d347f5ee047881f043c7a0a2c86089057a3427233db6cecc81a7593183a5d65af30c5dac5f1906e2361ba5afabed5abeb5af328a0c11e2880a12d09bd62374f8c8f1d3e87ae8fcf2b66ae8184cf550ba0612321e359d1e3230ae17cf885ec08e23793c7f8f473588dbae569370674a3c7490d0ec055c69ef215a139188c185d3d5f0a27d2f068a418b5a0453655780d52c86c36ac8b (by decide +kernel))
    (s 125 (s 120 (k 8 7 12 0x490275ba385abdaf22c19e64bd946db2627cbcb24ec8a9da478e229a645bd670e6381da9e5eb6268d8147953b566f14c0b8534a518c8635c240e2dfd45ba9729aaf08b332cd4788a39cd483598c10512ed60e35bd6c319b47d378bdd7409608d7fa226075da6e6d16e06b74c28922c19668bd19cdccf56236ab1ac9354c321a13 (by decide +kernel))
    (k 8 9 15 0x18b558c7d18a142a75a1c8b05c3e86ab7418d72a87c56a454541916b5de5860f37b655745b25668a2cc6b5269901650d941779619a931d3836aeabb9b641b5ab2ce1cd6abab1078a816b22f103d930d4b84932534cf8f75aadc924c16785ae55b8b06f3dab5b011bd6e97a538aa9f0bb29523a9c40ab04180d1699c7e12665bfd2e815d9853008c66c0058bf46ab46b91b898a311683a2cd469178b451a9ad6b4270ad7d5e0354fc532e0f2499e45a0f3354c952551967903c29eb1ad1aa4486c16b9227662c52d9652d598d5222ccb3cbb11c20a6f5ad79363815fd42acbbbc90868a571af2b24da10c070366fc523c29ba6c829980087833580e90ae76e2cd683951a96f8a2775a83fa77443a2db2e9b20a68b45ad684f6bacda7eb324d8e77b654ff0a02f5bc4b849268f5125b1e14ef6a8205da06429896b58f3656a5be9546a7751a2ce8b455ad09e8dd5d6e9aac1e8b056cc5747b1339b02ebc53058a6043c3cf2795aedb1650bd1f5fb64c24860b45e168361b0015d8a4c36b534ad9307558606833986d6a6fb60e84c4b1add5098a3414b5e1f2976f012bc583c256f4205625bd66345e3f164b83c8bd6ab132de81508420c24a7668b548a659e40f7af8b01b5798348b0c3d7258d7297be579bbb14f879b99754f16bb14fc5a65db3854f94bd62ce52ede48c6c34cf378e057c441d30e36d900c328c01054c2f94c2142341d172a1588d6a3427c3 (by decide +kernel)))
    (s 127 (k 8 9 15 0x18b1e56a730a1de6943dab15324508818fc66a6a25fa91d0691d01d6c33cb11aad62bdbcd8ed5325f59061b5695f9e33412e5d95678e9932ee485e175982e2dcb30306ab0386999cf1ce92b72c95c191c9bbc8d2e1675c8a9b26820e0b2b35bee5cb2d0b31a2d922616d51d397654a15e572b42f32e168b785b0a84cb9c2e0e16b3e5d0421d66321c290abf570fd344b6cc5321e5b5609a3ea904262ac29ba1556a36aa4aeb9c803498f53659970c1006d564a473afd6c80f61c34ac198d729e38246f09a97864284b72cc6ca6de4f0a39e99ba7a6a5d66b354c5d66160bb268b86059e78e158d6a99cfd6b5b560ac74cbd1173de814c06b9e4ce2b6aecd54055a4c02c1586358337acd54f6ce149e946b15c0f657590e6691cd54b1563f96d59a8d6385a1f593bd4b54c978d54ca0e6b0ca56172b4468d5577590c54ebba811d296994af2dabcad33879a4ef52f54b28311a3575a2e1643a5455ae734a75b0c69ab32f11bcd54b24e168b2961b57c35cce5af5cd5783bc81e35fa9d0d11d09c64ef1a91b9c03b9436590d860cc8b (by decide +kernel))
    (s 131 (k 8 9 15 0x296eb09d48e8b85c2d5ed5a2d579618334aed516e86117877906684e953b8b0400de210ed54688bae0b074f6af3399e269dc597484ccbb583d96d62ba180d802b43dae064891231a13f192a57a34cae480570ba22ff5819e486638533e2993e48f44b5e34a0ae09c2b2d4ae582caad16aa87241884f26db058e3406568432f076a841491c560b460c32c950887fad1c87a3c7794acebb545aa3a0289e633ca13baf178fc38032ed6d509a3f1f0c6b65a4374717e2adf0375422d316ecad7be52f066f995ac4f4037966cba76a6cc5f47b80561833167559674eeb5a9179288c19faf5058d5fd6b9064978c5148d356ea37833bac0228ded78328be1bd7293ae650a95cdc59b7aa514ab704cae870bb4793a684f971328521d0f565283427a375abf52848a83a1be768c9098aa13a4470b0a1341e8e6b71bc2c8cf14b1dd78684cb275ccaafd563d5e232f548832d0990d533485f84a73ba1152233f665e8eeb04a1795ba7a170d5fa932a1c24a15a132192f1c5ba2bd197a3c2df691c68ebda468695278ae9d2b221d5665b566a2935427f5c2d5e29a1a66cb4e35410990e52adc52291af8b02e16af7a14d955e473a42741860cc8b (by decide +kernel))
    (k 8 8 12 0x4a4cb44ab1f2fd49d0d196ebc3bad52c78d30c1b7595baf9f4922c68cbc4c2c3e1b574b17b091b4a75f02e0d6638ca03225daf0f44ef4746f54b8a758d6631db0a60299a91516c1ab5ad15e9af0dac343d7646b31ee42a086f5c9861f0dc71905eb04e9a89559c55cce86a25197ae2bcae7244889ce816b5755ce67225c5783cc92d100dc48dc51201b881c32a94fa99bc3459adce19310a94302e1253639662948acb218d66a54fabc90ef7ad7c3c7dd7d7ebc7dd5110fcb05abf01d3101254cd6735590c6bf58c88c1235bd66a35eb64a7f910c8b61833 (by decide +kernel))))))))))
    (s 117 (s 101 (s 119 (k 8 7 12 0xca470632964080825c8c53078a7aa6f0630d4b05cf21f993c058d1e49c698968e951f27514a2991d8d8703fc8290d12a0198173dbd537c00630fcbfcb0ddbc182a042afdd20a19fe64b3270a4415b8953c8067ecc123c37da79a47a9e40333260391a84024e34dd55245e9683 (by decide +kernel))
    (s 120 (k 8 8 13 0x29b4735339f04bec81232f5f2c34333a2f47c51e57158205dea4fcad2d122433dae15152d3523ef980d470c10ef12e1f2c2f001c9e1691f15c08077a1228f8be9a6de54e9824fb84d22d2994d52e4be53e19f96fbc03e28f2b41e677204bbe438e46b840f5249985ae3cacc68957fa9cbd0139db8dcf820e907c314bd5de64db6ef32a266b504a9d3c4f9c9763153bc48e6a1083e79769f6264c981d3263351268304c87ad46c3 (by decide +kernel))
    (k 8 9 18 0x6a889bc8eb354eb487acd52c52b789087859cd35cbe92b425f19aa5884ba7342e36c314b6b0b0cf24127561bc2cbc566894c262c76e12d624d0663066febf6a011c521b449a0ec78829a4c749b1b9709df05d0f2305218131ca0d8a21a916408094315cab5aa8ac1c0e958a1bfe7f92599715bec31a64c074ab5271a66353bdd50d003cfc18d0625b648e898e76b8919648ef9c0c4059cd42d2d4bb59db23b6f7c85a036ab9db2342d32671586f6362d061b66f23eab9fe1529df2f43c76a0c4998f147078b16b563a1c1719a4f0dc8cecac7b2ad6a5e38b16b56324aede241e2b5c8deb35448e6bd5cd7948f0fd5569d18d33896858227a968c975da243a67b66acea590e06495db0721be56f70879d0c6599be0fc2c7e5acd8259b758a8aff324a93b9ea57be49416632ce81c97bec318a8882d2cc68882127630481cc6948d068f1dc9152cce835322ccb899e1d8d161ba48391bd6c315a2baa420b3a15b8405a962ac7f2cd247a191f5a874a166a9f8592a9eeb08862a65e4f1501d2e9624b1c23453f546b8240675b0d35c06592787a5c8d0645baddea792a1296178adedde738375e1d281e04a3b96eb07f20db4342f16044a560e375acb95edf391e20d6b52cc6c35490e39e3c0abe2a1622920f07b99bf841c928361ad58cd604aa96b40ac379bc0efb51a29683919f3 (by decide +kernel))))
    (s 99 (s 119 (k 8 8 13 0x7c81e8bd710ac05d6c94522c150e3df10a22ce9a2d3bd16d77d9150a22eb98e613ade9e24180b7c4a68332e625dd6835d568c98262cf12e6434ebf1d8d1751221d26eb4583a2a0f0b4c9d2d7bd912eebb1e24d587842b45c34563066a32485e25d537a2cde34fd4295b9266b81c3085eade8b4556f0cb1a0ea691f123c3792bad168b6cc37464b0ab1a31dda9a06b9e409e3f5e19242180f6b350af85b43993c28990175d160ce46ea80cbc3735d0e5a28069fe741de458b648fb5c8c2b5ad158a6bb3e795a2eeb23a2656efa2d8913e3d1e247bbc06dfc9326cf8e8b91913 (by decide +kernel))
    (s 98 (k 8 8 13 0x2ed514a6aa305488474a2eb52c13a0be801110a42fd4294bc2c143244d15c685f75fa8560f1203e1a2ad7a3ec8d745023d73670b8192c91ae85a2a97a259a27d706646cceb6492b96f4dcb8d1a62392cd47b8343717186b825d506dcf11ee8b686c2e9e2813f1d8f92eb61470d02669982610a4182bac53eb86ea8392699a66dcfd4d42bb0fe2dcca982d40143b5c09634d131ae4a5825068c09c8d16c95de89250239783351266a990a7c751e2d12e3ddea3d51baf072309a778e64bb1833 (by decide +kernel))
    (s 120 (k 8 7 11 0x3ac215d0f890278e215d86233c857c408c30675f0c5288177ae6cc26e1cebd4c9763f52385055008e969659a702875a8f14f227faf7dd08120341a25b315e275813444e290075b0f928b92337ed5d6458385140c3a2c8723 (by decide +kernel))
    (s 121 (k 8 6 10 0x1d5d64b8ea2ef52c735c504a87dc85685a96172ae4f493ce98f3551b27c64344bd7f5c5e9c978f8e06e37c29536ea1061b4e99d763 (by decide +kernel))
    (s 125 (k 8 9 17 0xa5eb9d10d3ab26295275b7ccf381405007091ccbc0c460da44f8475c1c144e83c7172c76869e1374c33f5d2c010f466944a53dc9a639a526b1da27418414c17ce27d043c56af856ddd6e23060f15e3e3c4eba2c2b3c904e35775ad4e2c1786166a830268a404f7b6e857c7a3548ae8cd9f26eff1834513a8c4bc4d98853c513e0e822b21a25b9723970952e0f0b174188d18ee943485319ab49983c5789f1d1615bd60f5fcbca27125673503057619631151486acd068a03a04490057c361ba81fce3941888c29101831bac87b5ba89c287203e1a2800503b7baf3265e2f366b45e1f8db3b583a2c89b6526b9fe11b1cde34c06e27c51eaced2a4f535c0ff3c3719a4ef61aae952cef41ba4d3a361537eba130008321a2d7a1a3a5cf3adae1287e170c5274830ac8b (by decide +kernel))
    (k 8 9 13 0x296c71a88b5ccd546885113470e8e1f8ee375350ad6b45aa138275a8f13ea15e244674a9139d28eeb52f960e8ab5b81cc66c6882a60a04c2be1a2e26eb4541834cbe42b51b8455ad0b44857e5442b51f2852d60ae352f0b064f0a526eb45cbe10a81a0c2d15d44ba910a1a68b039ad170b5ac33aa204a6b4ca227f1dd644e9337e138c860a19bbf0906e980043af131dd294415b258fa23532f066514d9e178d6b049ae0c1513668cd785e37182c9b6f89e889f8bf1913d1e388d3c58696590aea6b10ad9eeb977e225837ae6ce54cf51ea4583c7132f0cc1384860d3959521e8d2d12a7e80ae5990dbbf1c1991b33ad145c2dc8d381924474de99275bb90f3b37588e4b250a610a3b44055b6d0643479c90bd808de8e9ea506d70c2f1c57a8ad068edd190f142be4ad7e02312fc763 (by decide +kernel)))))))
    (s 119 (k 8 9 16 0x1e64e79b1ede89e22a5cb067c366f00c94a714058b14c39d22d9bf176b918560412f5686c9c26d8c06e1e896b9af172b31a0e93536cd9eb9836342bd1ed705ccd4ae4749a47d18ac9f6f84198162b67c1b27a3f06947ec735e50ae264eb5ed615b6729b6e8dae0b22c76811b215d9cd66f9535128e6d4dae463b4ef020333e7f9621a1e7a886d7437134403067c993d1e17b2486258e59325b664ea4d51e634e86b136f15a34f4b7cb0ddad9234c2b82ff2c923fa8566bd5cd60fa8f08709d60cd87eb871c80d69b244f6f75bbc1895b6418a364b0b19f352f16a858adcf36745aa2a10f6b2c901511833a5f120882b9dc922bb599392d968ed23883262b9ded360349bb49be4bfe549e2c9c4e74436baca8900cc698ad1cdb78a52c323ce4c9c4643a53a24c8f4615897f915bbed3ae7e91df6347f275c6d5221c8d5982279e7e8a8758cd7221cd62b4410f53ac19b0e968d001dfeba3879327060d312dd394159f381d2d173a0a7e76fa510493ac19d16a983fe54033219ad1ee96e2d72e3a7065434c564312cb367a5ea9adb2472ccdf873ab1c0c54461ceace2b873a5183361bae28568acb5864322d12a786dd1bacdf874a538334565a3cd858cf9f96593a9c85344f835f2e8b51b0c51d050f374b262b3a0aa2e73fc9cb9332e150850d3218978a290a63eeb3576f4ac4e9355d8cf217c8e0b2490bbcd74f350aec6290ac64347997d23cd80ad59c8c5616001ceb066c38469c94aff34abeac0064c68a92269643748076e75a2d9232faa34f4a0bd5938a776b932185645e2b25158763a9a14dbd92c2c723748333e683 (by decide +kernel))
    (s 98 (k 8 9 15 0x25b3cde35e0030169a833339a8374adb20386bb5182953aa1a8e2bcaf9327441989c8872e791297ea778940c321911b91150e730f1ec3d336e69706dceb448139ecb5e988e3a244ac725ccd73dd375c8eab45b0e1110732305054a75b61943b1cd689c23044cac146bc89bc954e894af232e66a949be858c19c578384e8a592b1ba4480cc14048c56e9d99f261e1c3c793832898ad667d58ad71b67dc8d247535980ce4bca1e74a6951a9fa01419a2f1f252b83918534c865892aa5e0ecfa0194341ce6d34333e5e8a15fcb72150543daff34ded44987dad3344a9ab31db4dd14a9ed7ea74e733e5703a1b7c71b0325f990ce2424856835ae1ba3531e5ef98a18d92ff585e246b059376d3c4c09f0ed4ef2c824c9813067eab34a9fafd62b40e2b4c625c0ff3c792e09066e782d33fd6d9eafa53f8e0b78ff9b6eb4fa819813f2e132f0857c73553cc609d0976222a976386c1265649b770270e476bc5c759b6306683849a827eb8e619b96634553d0ecb25dbbdd009c3b1a2d73c489973ce8c60ce86c3 (by decide +kernel))
    (s 97 (k 8 8 13 0xc55bc56080f52d76a511ff215d0dd5eb24d834ba4020c861348e15eafe50705ea92bd616e5c9739c3ce5e98b5a9cce42b24c16f525bd355a29c191f18253d974669a392682d1a449a0c8694dd6b305a9f8af5a290a1b978aa7a2f978af5bd30a6ab1587049a44b9538a62eb2b58a8374bd86a7d256a28550f4a61f97496087e17e41895d0cd2a50bb725608592ef752ec6f34c8071a2d09097546be93b3b190e129dd126cc0e24066833ae974f39bc4b5b2f1f8587655ad82970c2c264c68494afa590f546be9003ac521350b14b0e0b09b142a3cf48e82b41e317e215e305bd723 (by decide +kernel))
    (s 94 (k 8 9 14 0x4e8abfd79e6bc4c5c70bdb6c1683048bea4498a896b65f562659823aeac13a81a8cd6bfe27e212e1e2ca940a75972cd68264be5e385311be54fc0ebbad4bf5f5cadf3e5be4f6ea54b2bbac153d4f35c0f1265c2a13582c498cd0a0c913125d683218ae225aa940941853e515418978d299adf0d5d968e85a53960a978268ea9f281b27c90685b27c90f04a569342906a5c6d549d3528506433acc7b9ac813e5f3ea77223eae6bd4a1ee35c45320778305c5b8355d65cf52f5219d6acfd44e742a5cc1351bf89715cd703453db7de0b9c981269054178f5225fb2f5a92a44b90c473933bb7f0e371baa7cbc3342c26dae59bbcd4b49a634848433ad0699d58a013c61982d193e95cf0542fc623449bfea84ecf7287f8cebe1d8d107ab7a45e3d0f4511895a44ef5f0cd55b9aa164955b25d4878433a12c12c9f1b4e480197dc9de49026e59ed55ae58e54b7ac47031565e2cb947f656be5b1a29001b2d1eb5cb63c670983be09887952d12a7039abb75aa2d16c6435661949a20ebcc80b015a6dbbe8b88b9620be1a0e4761d71254a94720a7cb23fcdd746b897d88448a34e609e5839574004b1c649789bb1e94725c2776b970c29bad438e6ab8951fc1eb9188fd44485489e440eb2e788f2c1868f91a0c860c679690c96957c40134af548361fd52e5e4e2bd5ce6712153f5fafd566d56438182d05aa4834874a47b424ac487223f2d1207d279b73f7cdf33198d1024d073933b90928675833 (by decide +kernel))
    (s 93 (k 8 8 12 0x15bd5378ad9bc69832715a2772fb3635ca46a5c0e1c3c92230671b4bbfd656cb554868138291badc28be099688e4b04e57a58260f6553ec15365d2e3397c56c58660b8e992593c47050b45bf0627630582ff96268b17e2d92c9110504e162725c8e93fc1a454168d1a3e4e3b5c814c56c56c972e2306683c7182c86a0820504141316669d16107e60b2e6690c98f47d7b9a661f8a25c5e8b11cbd54b11c1d183a0c19bd4f82e3235cf337c0d976b4015c8d6b (by decide +kernel))
    (k 8 9 15 0xd327a00a0b68033119264eeb4170b1125e97eaa79df40d4ebb2dc2c869d257e59e5c1972023c5529cc97205690dd6a25cb93fd64623acd3041d7559cd4593b9c47378d734889be070b9e152e80ad110306715bad6a71e74a1b038e0cc2c9447a5e0eb27366b24897dac974020d57a4a5f0d8bc57ae758a2b418233ae6e593a03837eac298a62833cdc46493ae8b04ea8683c53bc0873378d715054b56fa9054b9ae076a45cf261c60a77833cae2b254581d974583d01c8d3118644e75e5925d223c53add220e80b24813aaff24902f3582dcac6be0d3a294df95039c9de8b6ef918338af076a45d8b928501386c5b26ce8ac992de9b268767010ece44f1c31415636a8868f392c338391eace48675a0f93271ae6a63053383c991b2529ce62b1a643fcc83531a0f920f8c19d7246b9aedf0341230ad6b12c13a43e2b2f35123c907155a315e0f564fcac5bbfc60f4b01ae58725a3dcc7454a8ae0eb33e56a9d50a6a7aa47ae76ba3dad6b74bad42d2e4f6cb66d9a12a62bd2cac17244c9ee462abf573c9c6bcdf89cae2bd2c1a6d20e705cf31d5cdf6aa9627a94aeaf2bda84892f6b5345d7c362f526771b25ff261f98d325a673533f56d935318d3cac556bdac8b676a24eac56b578cd73d034f6b5ad4b2c8f763c4b84dd1ba47be2688d479a964345d6090afe054eb31d29d68d5a1efc921a16790acf32348f0cd8bb1da792474cf334c9b342ec7b478572341ea8e5cf118972436a1e34c16a2b5cd643149b019af4759920a5250f4a64897419d788978cc66b4d689496270dac91220ceba4ad72507e3b1d0e0b (by decide +kernel)))))))))
    (s 99 (s 119 (k 8 9 13 0x2f2a06f3482a7f3c11ac87a3c62afb42b1a5389311b848a8347085f0f56890bc69ba4020c8645bcd93f9dcbde40fe0698ad3a08db2d3c801e2c8f188df387be6eb0848a5ce44835758897c2c868b8b0c4e8b60e2a877276940231ae46a332db36712e20eb80d9499727c51202b9e8d568ba3918d354bd77e157f1acdc9c46031c8290c546f93b93c5b3a2e8918d3159a3235b3ad62a24391c0c47e394e887af1a69e1ebc6b218adb0f327c6e1993ad640698576bdf08a343b486ecd0645ed78b0ba706efa3eca4603448d711bf788f4e8a2427d123f1ba91c191ba42fa3f19bf280f644ceef44f8d13e247a322c89ca5523479b21a7c9a2b21181db2c111014c0f29c2e89472394ce49927be6ebd3da46b218ac9e2a7434c5680d06991ee99f2e14191ce98645833 (by decide +kernel))
    (s 121 (s 118 (k 8 6 11 0x1d3c794a8e1374a594d0ae3ca4cf539aa1c2b327cf86859aa9785c2a70d887a91dfea85ea17d97aaa3e536226609508b628e343c6b31f24a6b9cc723 (by decide +kernel))
    (s 98 (k 8 7 12 0x4a5871c73c771bc742f0b11a091ac36b9f6809f3f373535db33aa72c13eb4caab29ca5d9f256b42cc6e98581a03386532e41942e87b59a8d74ca0c3234c4d16ed49ee5ba50be1d8c12e7daa2b8e1b9e758e6ab05a35c8f11ef8b971c8d39ad871fd4e868d76f54e5731933a1a64bbdd71d33859851833 (by decide +kernel))
    (k 8 9 16 0x6a29162353697147034187865893247933c58f94f5e8099cd77503415c78590d1654878ca857671da4790fc72a8734d842d4a726943916433ae138786682ad43b1f6445e387a8c8709d4aa64bf14355a4743917631acd2f7f9ff2edee6a1ecf646cc8b74a670f81ca4686a3445a0d472332cd6cee901f2ca5dbc9dc98d3c61b515150b11a43c2e14efb1d0f123e385864e90f63151bccfc7ceecc992322f6be4f24937d4f973b6d73e3375a09cd0b09be0ef15d5207593335256e65c1ace9be546d1f6b25a5a54719ab6646a3ecb9f2b15ae75ae07858ad8cf2c8fc6e5d924069c2a6d42facb87437d0d0663dcf9ec7e593b906883c5ef7293a90130533e5646396187b964a87c71859184c9ba2b789bd05995361a16134cfc62984c7712352ceb349835b19acdec1c48e368d10fe4957a1b0009e16e5bab893debf26cbc70a75f964905b237add36734b1dc48c8b0ad16ed12a2da3c0c28950685e1f8b922c2d1d068598f73470a0242d1d0763d543a5772fb943fe92ba1c8b71231af8619c48b0cd1d0f11a47a0e6bba23e24dcc644c95b2eb509c9c2854334a111635ba629f6c83aee6ed51c886b41924ebe112cd752418131cad72284c562b54ea9a1911d6c3861a19288d90b463d563cf215ae5e80d6a3c40fa94241b58adc2c8b21833 (by decide +kernel))))
    (s 123 (k 8 9 14 0x228eb30ff519c17590c1c71c3fd4d719c027bac868fa9f331f97e711a271da2793c1267c311b343dee84e65a24c8980a0f123da8568ae78288edb625e222d2e7c29334ba3b646990dd337dd057c592fad267391272c16d09aba119f3f1e8e2689e17e8063227bac19bd6085f3935fb371da65f9df3b48099baa10811b83446839ad1585d643449666f11ce528e4208fea84202be3fc7c9a622a17c911c3090c522341933d1a249be29dd124cc460cc8b45408d53d62b57407920259f069fae6459e664aeb1180d148e27a235f46ea27bd67983a086220775d3c29e80517358ae2f5ddbdd753407b588fc609f2a6a2a5366703528279ac161a252bb3744cd6c0078a215e29f381a946023a2f862902e090bc4b048a83302f5586596b9fe04b602304c37153e7560cd1a289e21eb71e2a1dd71717ab608311da7ab81f4fb48d29884e911c283d1b0218a508123b480d3118219d2d061591723 (by decide +kernel))
    (s 125 (s 120 (k 8 8 12 0x14ac746a9ead46bcc89201a6d9c02301a8dd50a6e929a239acd56b8861e250f890260b0c07299bc04204f13e78b0e8be18e4a69d6ab4684712cd4491027559aa029a2588c7221eb8c9035fa40a4ca6fd2020e4f96c84635a8f3314e95273c4b6ca1001ae5387f2fa3329c6a6d90185964809604c92473a353490eab15118e5eb61ca65337bf3f53ac2f0e69518e58f459f371c237b37dc8edeae2e6b24e67afcc8d3d1c3c7f5e3590dd6971b34475c235a666f42004341c6441a549010d124cc075b0c8b (by decide +kernel))
    (s 132 (k 8 9 13 0x78dc4f8858303f1a0b4db9215a536668e2d7a3b3264d6692af4b5e907cb888ce8f944ca3b55cd2f4dd9f264b0a649aa7a5af79eef8dd311a2e1083541916c3758aeea873e63b42b94d61c9344f961fc4d87d298d374cdfca14f958604ca6857e56eec3b2c06eb5a805d871fb97bc327415a4d6188e5204609944b97e02b12e52e41a1cd627654bd023351a350ac8b4182b660f88578b0dd9e3c5ca6e3fa24b3e745bab8caf735eb8225dde65e289ca44fafc7cc292f13e14d9af1c60e147ce8b0cb8c732a8361bb39543a28d0972972e34707ccd9e2f7911279b8df48929a1d808c1c2e00eb34a034a076724158a4422e27f4b467cc29d8fb28724ddec04b75d543b022ceba1a548ee940586e79a44111d76415e2cc71a049ac14141d1635ba40b9d09125008e32a5c76d120c6b3e6a3 (by decide +kernel))
    (k 8 9 14 0xc583e2a0e526df1d3bd717ba1a62b62cb01304603c46bd2d438d6ab468f5a2d45b67c56b766d941c47c0a623f1ba8285f0f17ba15f1a0c468b07d532e148772779ebc54cb8520c4635e249402381ac02bc58bd1e35bd6a33c824375eae6f45baa7591db29420158d3c4eba648a36a728e9314f85a4d49addf09df006eb4449b6cc0516337c81444cb75672a8f19d4d00e92677cec62366f0ae50a61ad789868b4668322c9255c6907410a37f2c28d66cc28534544b9be02355a2e8d10a7ac69c2f2b9f8a35cebb22ad88dacd88c0688ac0cc8544ef5c56c78a475add9f2f2b93e51a66cd10bf43d10d9a460664230a7e37489cefb48d7aa134cfa51a7a3046b21d0dc4d1028494f578f5a218d30af966fe532cd4542b1532e2be02b1ade6a2ed1ea6b451a32c4778fbd523851e7548635c4d3aeeb68322f6b4513cf83913f298ab9e27a3547cc69a395d568d04f29a2594c060bb7ad7e31c829d6248d570a2507c6cba93450ee4c6b4513deb5194dea9bca6cde34f554e8c2ee5368b470b0da8c0db45ab334a375a866e913cf935c0dc663 (by decide +kernel))))
    (k 8 9 15 0x8c91cd76fb1e20ce3e2c9ba0388f1e180d01a7df89fad107c1e74332cd2a5f56d96d3451660376bc9aa41670e1b0b4658244fc225707ccc7e3d1e2f82c98df1b8c32193260233e70af14196588cf2675499ec60cfcc648665c2ed11f723c319ad8fc7431ae536033c7b03b6282f13cc6e5ba78ee02fd1bae2ea231abbf86e019bd699c2c6efc4ab6c04e8992c8679bbe1bbea982d167a3e51a6a48fd5cde2bd7bd6572340fcdd122323ba592c9e662087631dba4474ce908c6b468332f52e942d063a387103e8e6bc2a9a471533fc20ec7b5c2a1f7217b0dc85e85e17cb77a0d5118415e8f866afcc1cb75a66cb4e3499a190c52897ac546a4b41a27ef8ca0118a6caaf40433a6183322c92496392539a2db3c9614118aa902a737ca9e14ceb349ad9ccb1535dae0b84f0bc9b04b39970a6b946c93970a7598fcbf19a7838df5b2e1ea96639b8df6a51dbb11c9aa53bf950cc7936095f80591a4f8e59e5c18c19b279bc9f6a39e18e419d56a9526cb447758ae1264c7e355a8a87a19a5f3edc2a8e6342c15c941150313256ee85d8f1b572f4bf423327640b4a830ac86658d6191c8372668933d829f88331182a7fa857e3d8c2bc5c8ce09b1e3881306635bd6992382a49911a3ff421190eeb0ca27c20f0bc70f44e121c4ee9bac23ad4b351ae1b55bc520cd46af24ceebc42fc2c868a35f9713f734c851b35befd5c2dba26683b1996ea14a577ea5d6eb32c2e52c1d215d8f8609d0d08da3fa882630c8f88d725f29d0d21cd586991043bac19916a3 (by decide +kernel))))))
    (s 120 (s 101 (k 8 9 18 0x39459f51903e57193a039a88cc69df433481e1e2c940f25f0de6ef0964b74fd681dbd5a70dde1fc6690bee35c9f6edc0645a0cd68eab5eb9536789003d91d304d1c9649c6631acd68f12e51672fd67423cce1eb924c97e7ad39ca8d7adc9a0d3afa022011f0c92620f09d731e5ce5cb9b730f5b8d32ec3a4c9d7f2d0116c32523ae60739a38e5ebb5be5477acae2b35b0a9595d38a4c1bac94e80e45bcd23e2b90d026077ae2f9445025d4f9645c964b091795a0c13259467b571daa93d4da9d70ae4fcb85f6e0723d06534564f4af600d56b963b6b275ea64bf5cacc6536cba184dac96409b937ac6b94fdf0a60eb8531c395a5b9cef3c74ce7722ce9ea41265b93b5bbd295234659d7e5da9a81c46336fb81c8b41a32deafd9b2c72ff5e227f0deb61a8f9452a791fcb0f0f954635c8b8b4182d40ab54ee1eb1ac16915aa9ed5c70340ab78e8347301c9a8e3359026e37ad872305207cacd668e24f595c566346bf288dd35901917abbcc25ad8aef376b23c080361af5f1653445092ca68d7252201e568395121c8940ed6d6789d546d8a53c97e5caa0e33c14e3971bd6c32266a418f29b5222914e6a2361c0dd4d58e7c518d0d3c763ea4887cc46a93ae037f274d4b248822645a0c5629f379e2f4b04a884f16e992c1576ed795a0eb2a2139798c6ba18ed2243c5a1c1506564a3584d2229d86f58937503a2345488c0fa994996a3818275dd468b91180dd48bec913abab579cdc8a3f2dd2a711a9d4f970a5e44c8b41873 (by decide +kernel))
    (s 119 (k 8 8 14 0xe5801d4684bdb3b4ea95ba9964403ba9ad12dd52b16eea0432d47238501a0750e912d87ab570e8d2b8572538d7ea3402bae8880239bb5a295993ab511301faa50b753dd2c96bc680665a8e47033cba81ecb1c8d42c331a0a34f7b8140dc21cd9a88cf8d5a8ccf75023cb001ccd3bf6b992e58e07166a34ae12eaeb65ea7028e4b75b23551912eb3cae48733616264461a5645f97298469ca6b3218623949f00b4cba8d00d46136116757a66ce99519d3cdac4b38a9f0e947e5c3090c527cc8991683 (by decide +kernel))
    (s 121 (k 8 9 15 0x548f9c9268013ca8ac948a72d592ae40b7add24a45827c027396ae4b5c91657a583398aecc508e4b55a34858915aad2243c5e508debeca57ea15a437c9d6459644f434124df04db39af8b2c936b64de4b046240e4b3e6837cd5e2192f966605be532a78ef35c6408e5fab3572085390fcb64f1e72a354f908ed59bea937e99d5da8f302d5275cc88b419640f0942ed3f4bef35a9511dd0b0043cc971f254dad0f26efd00605e8d3543f19eaed6834c8a7ef3acae076a87c005e3913135543e01536cc0419f3a1be528cdc19ad578fca1e6ab0286f58d7893be76bde4cf126f62c8e99ac1c0967e5b2c06b98c9de993e1d35796f4b4ff307b2fa05f27a0268047c335abcd5f262af1ae06737c6d842cf9e5bd14d6a34c041e475a933534b5108f9e5bd2d31c8aaa64013819a913cb3541aed7ac46a3e5aa26e836b6d5779fade6c9e4ce188e7260aba8a27162499959d6a9b53ac12c4cd516f0ca98edbdf91ffb92cd2fac6b54ea9d6234d50604e19f3a1fad911e3240eb4c883a8c906afcb9ca91dff933f08f9a0eb3191acf943c44ef5916c3 (by decide +kernel))
    (s 123 (k 8 8 12 0x2abde2711a43159c89d2f7a81b564a97911f304f80a53d7197bf2b8ad1264396a05eb918ad7a92e572bd2d16a73c9d7245e2c2b91271c8e066b52f13d0d14bc884f2b2b55e9357e5e0d13404f0e093896c9a0277ac52f4004e458271599cd367ab6cc0a2e81f341ae614c8809a2bfcdabf2d2b04b805cf03078e8391c25c30d528ac1335e097902ea588debe543e2433e464879ed5916c3 (by decide +kernel))
    (s 125 (k 8 8 13 0x1cca99f0a624bd2d7244b93e11196635cea0c7831cdb0122aa6295663992ce1900f934736cdcb1670caf37aa76c161960b5452b9eab1e18d865374f85138918dabdabb5739f3c1a645bd5e2932d555207c970971a5c71e0cc635c22de86c22cd4b84cb854e6a5377bbb2ab1e431de152635b8cc6c381c299468f53c902c3018b7aadd377a83ee991a6911699320d28f123e02c3166a5c2611ac161a654e7cce6c2eb6cda969ba503d5304e86991665ca78ec91a51d28de0598d06a9320381e0b4001305cf035c81e097004cd2224bd2c178e9951c262bc5ae44c93311a0db3081fc7c90f38572e4c53d169340f052beb55a4c026e31af26e2a770456cd322ce12290238e2bc6abe2d726a4eb668e44ce1255c4b11c270f4a1035b0deb (by decide +kernel))
    (s 127 (k 8 9 14 0xea2786c93814639d6ea7c6adf22a04f5abcea07eb4361c2832c94d418249fe09154075f133536e6a24d5d57a992d87e5a560b446a45957aa7d980dc992d4acef745d9d57595275971fa8166386c8eb980458743175aad040661d64fb2ccbd4bafb303b9593e4c695f96a933d2a8ff6e072ceb9008c68304d2fd323efdfc2f76ea54210cc140e99f618fb3610f00c2cb32ed4ef4cf0d2ba18d60a276aece1e94492608d555303cae2b55a347ae2106f36aa7297a092c46ad05b8e6ab1cfd715e2d1ca9624036337593311b0eb2054156815ecdb84dc70be26ce4b3284dba56e4dd6ef44b13726aabdf3f5baf0c998d6f59291d5557cba04a07d57838c904bc6b35c20d711a4a95cf9ce4463525bad2e09c669d64a4b14f663580de90643732d58879a97c32c4e52b56659d77993ef223153aec6a5e2a233e357e59a81d077352f8c8d67ca1bd30c8b (by decide +kernel))
    (k 8 9 16 0x4ba232276a7aea6a9e4592eaa9e45d73255cf964474cd4c64ba0f8395af000680deb353e3d65715927d6864b4df5af00d44b056afcb35a3916b916ee71cb5e250329b4325d1aad022d1ccb37eae5487aa27a1e8dd4cb329a2514dc7e5d564ba0174e0be58967c8af066a0787cbd0240c9e60f9c22715ebc0e75916ab44ef5a0e113be59bd101c0b01aedeaf84e9b8dc398dc6535cbf1c56cfc388f92030f0f574405c30e0cd38731b8fcbddaccebc804d3a51607048118d078f5ff4bee991573cc7a923fe4f98159685d2b9f0de49570fc0c70335721111f92e5d07f459404dffa4002c074391a01cbaad036719167072e637ac6b4486e78e04fd6af3a81c2833573e868c2a932b2ceb88c72747c6a5ae6ae4c86e1c47c3f5c389f7275d0f1255c843725161d24b1cdd510900ca69d3518dc7e5ea4f31c5218dce09110e0a531b8fcb8cf1f7961b7d8c654e8a8635c65cee7e278e89f236e1471bd324d5ff49dc9325a66b985046ab494d9981adeb01beb6595e648e75a673367c91d38cf1f83f2cd40e838c95288d4f98d50de88b61a6742aa24cee31af14695275ca69d292a8cb22d0719e17bfa5d2ca6fe46b32e95cfd1791ad2b85d3d01d7af32abd6559e50d74b8ba7c9694647cc8ba192b8e00b6afc6ef13f0c89870aaa041ad00e5cf138d30f8b75a6fc7cae9e35eac311baa56092241c97194bdd52fabfeae9bad5e0fd777b8fd44e45e56f5933 (by decide +kernel))))))))
    (s 123 (s 93 (k 8 8 12 0x12a678904e0e904b84c9f75d65950e25e365a4c1e831226759fbf1e1e930da97a2896e5a289ee7c9fa452cc6c92572eb6b2b337a727a23b609e883f1cac5f04874a4512c99e8d120b9635e03a58827e3f4ba1b8a34cc4ada77cec348bb67fb609a069f17691e496833cb9e6a0f2a830586a92b331c361c8cd68375c1c72741cf1f4cc72c992f2847a5b644e94c5a2a9fb235e0b5adab (by decide +kernel))
    (s 87 (k 8 8 13 0x195cf951a624d2f597cb16217ad7e3c7289991e99c532b58d3d26cbe5e7126a5d285ba507e7d509a8326645aa62836c5201a61962127a4e6b21e24df13ee45be50e0765cbe2f055adcbb205a3d19a5f8cb2b453607b703a0f49e247d67d7c759404cc8f21d660b1db2ae59f3f5a4c56e95acb3edc0faa34d07a4cd982b9e88d38bdf2071a20c1823e697e7c48e7cf3e2473e13322e9317ad067db81e5469a0f49cd7a329b27a27cf1f9e2352913e78f470b495a26624f105b449ddc6a77127192e4561905b0c24d0795d6416a1292972cb969cc59e583b4cdf95b4878900df03b449a0d8b29a8032244a7394a16092f9a6dc02c92d6bd2663 (by decide +kernel))
    (s 84 (k 8 9 14 0xea25fca72944c0e116ea25c1827c917a4dd44e1cbad4bfdb07ce453544ce72978739cc1752d2645b2b5763f979c48f983f4992745b9174d8d35c98d355a9c55a6cf187349e59e5686bc100cac8b9add566c160e5e0f97e77c93374e9055a7e681cc8bbac86534d779e2344980d00cac329be58a896cb0f0526a5e9331fed1affb4460931a5c6b8109619ebdb3a4c4e934cfa5c0b3e6d3446b26e83999689309594d0e19e243b448f99cd48c964c938234d466d4fc7497cb1fc007d9e06cdd34df36654d6c9f063d2705c4d8642b0dcbfc603d29c93214bc399cdf3fdb81f499b30ce9f84864cdd2eaea401cd739f3dad03e5e4ce72079ce962a34c39dd645e8dc6d648b45b35e31cdb76a56459caf82619663f6a50648b062be7154ac39c334db8181175c90039f9cc2248899cd6031c8e78f6187195abe972a15987491f8cc122878f0e11e6ce540fc7871c9c09ae8ba1a6256d318d665348b8f048b060e920ffda458736a699002995c01c01b53e1a07421a663467983f321c22d19ed7d9aced68b55d16f7e3903855536a62ca9b4781c2869f178bd7b28f392db20114055345002ccc30f8723 (by decide +kernel))
    (k 8 9 13 0x75bbc8e09f5da34dbadab4ada6a243b896d35a699694d58a4386494d37c67cf465374f0c9770089f26b55bae036bc1f240f448f04f3e0cd1a09dab01a289f38279f3c61cc16833583c361c8d720b0c49a2b913e2b2b05af044bd481701a25b5f55a315e0d1e481ed5873057204e12e1af3025b0f49a291e240b7cf97826cf2a7f4c3fda0872eb52dd4b227cac2606c39aeb227830761dd6433cb83efe7d234dd21160970047dc521cd21166cc168a4521cf4845cd69929b2a7df4bf194df39cdd222c39dd7a329a97c9e886d607cfc62ac7d26638414ebba870062369a05c2dc3d5ea95ad828ccf74977720e3a870d98258e1cbadd4c69594dd3d6b72b5c471c151b0c49f66c954298b153e557aa791aff47cf4be48d16b6c84d62fd595a29b7bc95307ebe1b0f161a2ecaef7cf24d9dd2561cc8bec81edc31340903d8b89b04c3b140a490eab5a06b24722c268161cc16b2d930a32a76b65f59061e936afcb (by decide +kernel)))))
    (s 93 (s 132 (k 8 9 13 0x625c685f258d2277225b9e990a6e749a96c375b2c72a7b1dc6f989a2dd8ba4be5886ba4a1e0b7231e215997cb120e0bd182b155f6b6bf05aaeefd2cf3494660c96640a274cb1117fe91805dd635b564cd52c068158fb4c158e34ece72e5d1d272972cc6082c555caa65cf7a0566911b0d4bec853124f79ba992c6b24d11d977995876e80b71ff25160a0725202725b0ec6691119bbe0ec5558e41064b31a232b81b26882b51bd78f0168b02c6b6ad470b2ab3656a6836140634cd2e911c96037ea000da3c2b3c8e7168b019e42be2c4689e09942b92d063943b2a1c9b7591cb57ebc0b8b01b2580c06a1d2a969b1d9aa88d11c9703cca668b70158d759a2e0a2792f56ddf2563b95aee99c2f69f644e9439c2dd9a4d40a40b15d498849b84ed026bb3dc8a78fa2d8983070a72c162bfd297ccd59a28015008c32e415823582a5e804b498b3248d690c6c39186499979a58b1bf53a4c97cfb976e35a4d40c3dcb1d89d8e558ef9d3d958b61a4d4b5582fda8bc5a0d178f1ac109bb9e6ec4d4959924599861c8e103dd30582e5639e2c234953074b62c730016856ab7ef2633770058d6d5893 (by decide +kernel))
    (k 8 9 15 0x12b278d7e56b950a14a09ab105e9e332916699466d59335ce93f68170f8026c35068d382d95d2c46a11c97334324494ff2c47267340e953b66b0a09a207a3d89e8e2fb2270a8292d07194a40137c623407811b0d03f802ce6cde135324cc068c82c6b74b65db85159e20b3cbb77485322d6b91ca6556bb3caa5761ae4d56e1782ec4e2d0ecaedc9835bcd72f058922d6b91b8d03c006d82dab12729a3c9e4ac3ece5f65828d12586e301ab5be58816ad78935df7a302b7ce2c5c16896ee2cabc5229a1fd6359cd0ce168a25b966912401473626a0e0bd19cd4ee993a784d593309a97ba4284b93dd214e789fe3d4865bbe22cd8bb93931ae32578498baa89ee5e9394ad02e161b52b6ad463b5b6993931bf105aecd860b5cb8291fcd81427a8e4b71be20f24b642f12d467b70f83cd38d6b91a6d2e0dfa4c5cb9306fd202ad31aadb988d11a15aadc499e2e5db98d7d3749fd62c7c854113119b1334b9d6f91d256a8fa5d4b8ca332f1bd8969ab12663 (by decide +kernel)))
    (k 8 8 13 0x1146f33ea8de8ac3c3cd3ab278d6c0c6e39ce9272279f7aac11cc97b912c1a0d1586a139586f542ba7032ae35828de55c49876394913aa2f9c6b2242c326395d3e55067df464cdd52fac91216a5879a6ff597f2324ca56378ed1bc146f72f4998e574927ca429a432ec6a31da755de52c369ba8b305439de1445eadb5f24cf69993e4e98d67c42f1023a69752f0f0c8de39f3bb186193bc46c16197223ef77d242c6b24e93caee6a1e49c2ff6a12920d8b31b276f29bd911e924f41c2d2a79ddbd2d3a496359ae174af3b8d02496c3b1893 (by decide +kernel)))))))))
    (s 104 (s 117 (s 101 (s 122 (k 8 8 14 0xea45cb190482956c322bad4b2da55cd69d0d9baea47361f5608dcb8cbde0b0d4b4281c2d43a6ed4a08dcf7552d098b31f2ede0b458e53bb5304d376a716841340f80ab918281022963bae57b474e0f459e4eb8e582b7555e775b16891270d66d2718233db47f28938382c5a733c9d331b5749906b70b98c0f2340e0a75e4c5f06382bd7758339cb5ec218bd879fe9026f58e697ab02a1cf3 (by decide +kernel))
    (k 8 9 16 0x433c1cf0cf2d3406f79295e36ee4c004e4639e50261f3cf02e5a6c802745913249034871ab95d4b5f03414054d6a92e9ab5e6a32da698399f862bc51b5624cd25b619ae60ebc5272aa5ae682572db839552d0723156a34a034a0a381314a93570a8722e460b828889ed605c659681e8b1fadeb3c9972a2cd42effb8897ee7f5b56bc0499d0a9540248989086a953913156e65fa849b5604c5260d20315c196d43c86a501ae775e6d5a8d1696d92f0fa55063f55ef458af146d591324c1cd2836bf54863c4fcc406d5af312605b164a81721b7cf9e604e140e934cf0386d33e79b561b4017714a0d798110be532e8407022d457aa7b709ab02fc902ef53cf57933cc0be0d7205f9679a8d52876bc56b5031eb2da85f25af026393da5cda7ae7980e0655ca99ec5e90660959ac783321b4de3817aacb44b88e12aceb3dbd5140ab73619c89aaa3e05cc12f95189df20c539d304c9d72a30e603b5d4b56a7222e7af054b1263340e24066c5c2e5e13ae12d78132ae060b35c0ec7837069439f0e968889b2dd3e7801f374a7833cf0655967aa6f5ccf0ab5afcbeda2704873849574904833d2cd69d3b22304873218240f44b5e58ac8026f5d266a92a7bac8e2a84c798fd32387531791c0ea319b14ec31f0cc80153a126c58335e6c3 (by decide +kernel)))
    (s 100 (s 98 (k 8 8 15 0x1ea437e8afd3e2e1d86ad6695195e15e25c15e04d4b07d443570b172a7d42ddbe4ed41c6673495f26a502986d1e7a30dafb478a58ed2af697263c11a8d9a4ae490a63cd18570321b89ea1e057692bc09a29ae72f3fa418236186d5da24ccfc922e9586d8c9d72225655b57e5aaa929c890992c29391e1aec5c3e2ad6e088e5f8fd52bfa86df1a96990a78c188f93ac16f4a9c163974be355a191bfe73063ce4743 (by decide +kernel))
    (k 8 9 17 0x92a564a07a24ef2b42860738311e148db3ca04045b7b34ab6acc54451e56bd6d434d72d43af1b58823a201ad7eb5921b8d73de804d12b587b8df3a56f59a5d295b5644df235c73232a0789a0d40ce16a0408d50334d0e4e0a0a04fd5ab227b5816f941b3490ade2a060d0040f45810982957f53e7d062e3349718c4fab0371cc958bc001ad61b5ab92a5644f6b0ac9bb7de29b54749bb547fadb340974b21be5813b481742e12efb4d3599f666b4afd953c180ed614d06b9081e7a7b4a9fea2b447b5832019d0c97a809be76fc4f8c33b403e49a4bbf8d6b5189d6f5c09ba34adeb81e24cbc2f5789dad92079aeadd9387993ea3da036b81e24323ce971295c0d5afabf2f320bd582ed74309bb7f89daadf8b680769255a6038fdac1a831ae44be35ad09856558adebf2f25ca4bc19acd050ef47913852cc0d6b9adf2aaacca53f2810933ccd2d7032e6795bf943be77fa51cd6541c103ccf398bf1205a564aa306603ec81e0f0aa02bace93d7ab52bc0642b8dbd98188dabcb04292017c7432ad87ca97f2f9cb263d502ef5e731d5cd7ca6218bdefd4911ab4af97cf8a639ac698e6fb86d9aeb235c08d961a3401bd715ae46b817b58e7479c7367f4261e701da40bb0c18e509879e6df974695957c975c39564a9de4fa96ac56b508c0e63058eea75dabf3c1a184d7ad2b066e3 (by decide +kernel)))
    (s 99 (k 8 9 15 0xf20415d137e12d6392391369a074ae434e79a192c11cf15aaf40131cbf7002b45ad3d72344a9fc9c2f57956be4b9e04c8689c253f2ad7a362c72adf8b8e7b48f779ede2c4c5785a8d69a6cd7320cd8af3335cc9143bbccdd625f3c039d17eb141c51956e7696d3263362bacdc8e1a215d137e12d6441c8e706d921c57403c62f150e74586696d1750d0f3030e6b5c8f6b355bee94fd552c2fd7c10e1355196d5af46c58568b6909ac7ef32e63890af8b42c53a77a0cf29b76ce1362db98a71215bd717f5da66b142981345c47bf56214b4e1c5a162915ba785373455a717f5b654f35d1b66839e8374b6c8502b91813c1e254fd1778e70b0628f1579d90ae830232680ed1e50c2639c1abe364dd03751853c59dbbc918336b8ac768f34e3b6478a178af543eb2502703c4f9c8856e131c92ff4f89a123e2db2d34afe14eeb34a8c2b01c2924290b0b2db0bd40f1215e8d6b2ac140bea50b96d3aae7c0c09cd64335053bf060bca5b70b81d69cb4ee6cc92079afc7a3f4c5e1b76f81ee56a860af59ad6afb7f014fcd01e1cab027232da0cdc6391c8e540e4abbad4b456c813a01b54050110b350aea5e160abc03e243807e18e7d62f0a44993a5b75f5d2dba026032ae145bad170b51a2d2f83668b85ad7a3c4b6713e31185e636d2e1c9a9e04e10a8410ae398578503bed73d99cd22429a5385c7a31cad50e464b4199f3 (by decide +kernel))
    (s 119 (k 8 9 14 0x2b7aa8b14cbda5cb21c6408392274b4792701d1250ed5293ad6f5a27a836cd6395a21aedbbfca8b6ac12cc4ae4289af1506fe42b573c3419160c9ed24276c1e8b6ae1f265a8322f6b02cd24341ed32fc4798ae46f7ce500ad7ac8b21a65a3148f0344e1796c9a24cf8caeb5c9deb21a47d01b5006d7ae4645ed615ce70f53f56efc2d1c80aec9fa0241d93270ad42d3d61b7a8166b6af3287a2e9da96b5e789d38330f8951a1e3b42be9e4456d90a69f170f230ac8b2aed337ae4540f23e196484deaa07e18a81d460cc728990159574b54bfac9e8f727a7ae4b9ccd53cd2ac9f86aaa7066038408635c9a595703852bc26e1d68afba52db243acf06ad540fc7a52ac19f96d9239e613c3918252819bd6292bc848848cdc3f0c1335950335e6c384af223a95e44bad4f45ae4a36123cc6685336f7534031c95f03c97815e8c142f8409070a1dd61364dd5cb856879856ea04d4b0cc702be2070a4a788f3d1b27421c8b91e281428304a576664b40945d99d58266b05f261b578bc7a1efc84977da02c1255e7b0c199f3 (by decide +kernel))
    (s 98 (s 120 (k 8 7 10 0x25c504a83bf47168582dae8ec7a9c73c784543849df6ba342df9a0d2da8592bf7e05b50f25b035197325b54ae43f7daed5d3b495f0718166b6a243be06991271ca912e0c7e5d2b9e6286c3 (by decide +kernel))
    (s 95 (k 8 7 13 0x16b9e3b54e75824681b5d52ba8ceb84f1d12a0ab026a5925d5e6b8dcb10aa95eb2635477495dcbaa75fa7508ceb05bc90198dda4afc97198f470381a15faad4d48895b8d54ce950b1b607c361f970fdf2a05c67140b66639eafd3e9fad06f3255298176902614d07b91af00ef418943e020d1c25cb425766e6bdcda0537005af3 (by decide +kernel))
    (k 8 9 15 0x4e5ce945b5468b0017591cf2e103d79f0fd2071c829930cafc18e489081f697004e16030f86f9e0a345fbed2e009c214c32aeeb52e72949a2da3cc15329c2251d0e1e3a9c2f80c9f2e72bcd0b0c9d0f7854f0956b414c72b54352f0b8c81f93e4220ebc3be82d6893bfcf618285e0431a6ddf903cbbdb9c5489383f92f0ebe4c1ed2a3a1b965b41839d60b05ee80bcb42e1f510a3752264b0703b8c737df01b7ad6a598cb6811281364d01da3c7a6746de9713ef370146d9814c06ab97f0e22e10d36e3ca05b55bf00a60351a6d2c850287c57999324ed41d07d60345e6fe4802bd002655a2b17e499e070851b745c2cab050a5e6b5c658b8e4ab55dbc0e89fbc080eb4638182812f371e8c3284e5017817aadfbe168168304c3f78120d92c94a66de14d778db30961b9615d2f9dc954eae14992d50e581352fd57baaa0e120a65e30ac08231da218bf08c8100e55ecd52e634ce14a5c2b5b5a5724ed0f3e481c3698dc703553201e1666142ce81e64038f341e27d4d80b44d29ccd52e8079b85e7a384e640946b7167334cf334144593c1c2a139c2459b96ab5d40eb4a58373f0729e0c7984d03ad22b6d01e0fc743457482dd1ded72026a5aa8f7648514bd0836da140392d32d1835acc82406a3a191723 (by decide +kernel))))
    (s 97 (k 8 9 16 0x2536e4b858374bc86c29b73ae4b170f0a62aa5e589a241b57c349ae7837a3b2d20c34d728365a65df8bcd464934d0cd2bcc66b312ba942e0d0723a1b4dfbe00e39cde3f0826c520e4644dae9572cdc81a429dd64a8266af351910d38b5624cb6b372159a183362c0f84a161e43496e8f6e16a321e24b6a8d6b478f1c95466df9578e5e240915c8cd2b791c36e8ce6a0257a72c95e9045723dacd287f2bd736e5b5cb2196dd1b16158cddae3d6bef15ad404dd215f4e6a835e5a409a16697a69c2b9a54fd0758e70ec9a00391c566b846a15f478ae7c315c8c2b2ad73d7fd1039a05fa5af027aa8b4015675b2d3bd3202d3a5d6449b57e59a837a1e64aa4ef5d648e99a4a5e54758331495f235e6c335ad5c720409a66396a7c5d25d78685c26b832ac72f5ceab2d5f978a0ca56ae5523a1b2d200415eaeb3158ad61bd6cb58ff4f0c869b7d06a0cd2b5e6e3 (by decide +kernel))
    (s 96 (k 8 9 15 0x4b48f402869b1e8534af120df12412b127893a32e6930d57cd9303e19ab5624e81b9ae8da8c99cdcee34123f3c4c0d464a3da1ba901a5c2c1982a5764d0c2c1a0e4609559272d56193ee62b4cb815f30db030afb287c25dd6bc6fbc00390d6a2ee759dd476a2a94a1ab227694189c2cc21e40d5ab127a3593874a6ef4370e94ddf887378ce18183302e135bee05da56b0ad8b65a292ef09d3a5714855de3cf8b42cd59387b2419c0d93034e1599764a064997e3d925cf47a34cb8568580fb3cb03cc857a7c4c1dab5acab074ff511e5d2668103f2b16a7bac868362f5bc1239172e6aa25e0ea007691389773d544e434262cc6aa2703c380ab91c2466e1f87346a65e96dd456081667c481e95e640b863b42bc810aa2b159d6a301e670f27853d44769b9b000b3ad8b050503c565583361b2de5adcba25e0de0e65c060b4dc14460a0dccec403d4e0c497b44813453ed7833a99ae049534ac0bb4c572990a9035ae9349bac1413a316e7ea5ea0e1913b1643318255234dac7f001a92ac1e2444275a560cd86e3 (by decide +kernel))
    (s 95 (k 8 9 16 0x369571c917159380c556bc262b47244eebdc812a6c8f1d3ed5e92b44813227eab5c0277f25ae8b8dbadc44b1b27b68b72cf6ed36485fed66b970da55bf55a62a03ee639e4ad724cd992da2accac3cb656b2ad80e05cfb207e075b17eba0d3c752c1215e8bcb65acdc138341985304d1703c5ecf77da05334d1683ac8280e0940ced4468a6f2315052ef45913dac1b4e8d0a745033cb9e792e7e5da429690a5117341b1605d66b2a38be5027099a1cf650614d0b8cad0e7ab0db358e56829c0cabc50679fc9f3fabf4a1749a3faf4221eac6de3950a7ab7ac0984d4aeec73f42ed52c12bb7ab1a033cb02e93496eefcf4b1fb5c009dd639ba02dbe32078334ee893a66701b2d7ee4b409da952a83301a56ab97b0ddaf92676a6ab978e406d674c73bddb8c42023a9bc12ba2cf68274629af94461735be545ed6b59cdc609c17a4e6674a1270371eaa24ab0487eb6911817ea57813b489e1200ab3acd757c8acd2d56ea5280bf4a5257d23ad5681372d1267b53ac5409faa91c9a5d56cb40f79b6b559d633786d31c604c470305050602dc669c3a18ed3693a40c18c5be55419a567344ba1fea2411a570c122962d2968140655f96c3 (by decide +kernel))
    (s 94 (k 8 9 15 0x16b3b436c57aa218f12e794ee6a74d6beae6b550a357dae415b13058f12ea3abcac33778e42a46d4e3cd6ef91c7a168b779af8aff8ae3331c811f0e1514b204ceb06b5eac7f9c405e590bc4e04d36a101001d77598d36e6417c281391956091ce68802f56d2232a3ac19b2d3a39009553bc64e99539f214b0dae7fae49900c73d9315bb906605fa4cbc55ac87181311bed1e5af8d2bb93250f87015723d2c186ef52c82a50f4ad57dbd4a588cc7e98779d24ababa481771dd67af9371c240ee0aa2b06675c0c33e98e77b63987ba4c02bee37e98ac32192bdcbb488e94af3ad76c6d0209f87734b855dd6a5aad83b9e75753443d482ade0ae792f5225fc6e5da4560619e188d5225df307e0e33acc62b1567dacd560a57e0ce6a131fc24b72fd44823b4d64aa2b84c38ceb067e5866f708c3ad15e73442539febe14b318654f13d295723b503a8e227709b25e9c39893d8ed55419d2939b960c24ab1e76a07f4e0d552bf2c19d0fd7ce57a288eefac826eb9a218ed0cb961904da606a5824862331c251295c90a4825e95c29bad722908c19b2d7382699c5da62a6f000a0c7188e16da038655c8deb (by decide +kernel))
    (k 8 9 15 0x116c9d0e694ab6f01070cd466c93b66266b8179609818562a09ed33ad700e5ad76a43442976a0972c8644c1ea04878ae543918a92f54073c89c3014fa12302c26cde64b5692260e170cf3d40e821c0c556889e5857b592ce6849629f1b9e497a60923ed08c578f7792f1e020c2f112e6903f0cc6058a9a6d9f1fa857aff2c3279e490dcb81856c5926475f03436a9fd5cd669918e8c66c37d22c80c36f17d244a8c1856a5853c74f17f25cf81d0cabd5dab4f0c53870055da76f8dbd5c3d52afcb2cf56dfc0aa878a47a5b5f2ed6874ba32523ea9d0c725daf55ae0d2fc6e5ce48ef4c933973c4983bf5125a6eefb1b1565fc863eeb4f364c57cbb4d865a998c478bb7faede9dda9a17278197319b5cb11c255c8e06e325aab50e03a2938e5fbd111374e1f69d920a52df198e42d6194afc9c3e4ff0e59a5049e147a70d17270ff5b4f957c018d6b15da0262362e0feb0ad29789cef34199143d1c5e2914b73c4a571e7d00f158f0278ab5c0cab1ccd756e09def8c8121a786accc9e2fae2f8e47c5acd34a091c560a003d149c72954444cb3e32bad7b5e2e2bd7366f354e6def68b24b72ed7c6c59a47375a9e3919a135cb5201c8db3e7903b429e8cab0af92555906679fa21fa4098ad21a431515e27a404fab1ca90db8af2646fcde9e9d1e252f038338ac568a4cf216be4830ab53088d2a8be499e42d664eb30957f5a65122752eb22087a012a9181381b8deb (by decide +kernel)))))))))))
    (s 101 (s 123 (k 8 9 16 0x257eff7813d47243a3cf35c9d380e4cf3ca1d16835b6a2d027032dbb49e1805baf23c18ad73cc4f28b255e7ac9cb6b56b99e7034ac0be57208f38e7968be4cf3a18cd02e41f56e558f6ad351ae7863983af10a554b21878ab7753890b696df1a87e66334fa98f2d0529d38285e6d5a2dda02f079e605b179943d16980260b479e62b5a80b82d1e79a578f121faa67f583b5604ed3477a83cf351ea92e177ac3d1a398e2b5acab55ab357204c47db58f02e0f2a19e19c92c12639e7960f9c112fc3b52383278a37ad96f9e2b40b84e1e0ce5c3cc173e512316435e6c36cc0e593da75469cf3f1f6d62c7234b9313cf2e933de86b903d79e0c72d78299f2b056a9e33246d7c28bd58396d7a91ba4c79f6a07af31cc1deb6add4afa0f53cc133962e93c0e9ae7cfa0f4fcf6819a57cae7a172b57cb3cc95fba5e0cd46e34da8407ae40f618ad1ae520b67bb0d55cf9e357e59a643648e0a0585a2d918d3749cd2afa21d5da4576b81cf3a1bedf3a64962f6103cea5e16199bc1f3a8c2c864ae2460b60e41abf482d0dc52546f905daf0f1512c960302afc73cdeb0cacd62d56848c103d8f6ad79a33 (by decide +kernel))
    (s 120 (k 8 8 17 0xd6d1e7bc2c5ea48f5ee0d08aec78af10ffc96da0038ac967bc0cab077367e1e64eb917e7a2888c0fc1ebd489c56cfc385f222d79b0dd4cf6abcd322df76ddf9deebb6c5a6c75e351d3eda75ec68d1d663f2cb302868c3d4d1ba64a072a8bd8226066cc268918deb71caaf3579578038ae571579a1e3340f0b638ac95ea7bc0cab2cca4ab09a4755a358a896f5f29978a03d823da9d6bcd864a75f5325a2f7dd761c6c30a9ef4add61924aa1a2f5af0c6e351c66784b17c003956090520f781d4644c386eb6fe1e9ea65283192f2403d695b8e465b7944ea22bb3ea6ce2bc3153a22c181a20715e18a89e0751bd609111e54eb5e6c3127089d445f672cc003d8c5e9465583c202f256ce55f9e1f970fe786c9238928deb61873 (by decide +kernel))
    (s 96 (k 8 8 13 0x39404207ed64340f0a4761f0e96940ba0635a75b3f1d7307d06371c3a7d56ae18bd858e17418cab5cb085eac7cb67466734d6aba1ca27d0a93aeeb254aeecc2f8afcfc663fc81fcb778f0888ec3e1daa1e4b636ac4cfa32ad467348fd3deace735091992e1204a03c26f2f29b76a69cd19ed64941b4c0e6a538cc66903d803d0fca60afe6dd2be1e3f995467a3a055c8cd30760aac5820563249de0a5016e384b148db181f5903dc62b5570f5511a9749504361f0c49fe40f89a079d389a45edf436fbd9db2479139d2123d58d87c374cae96f455873 (by decide +kernel))
    (k 8 9 15 0x1694149b0a3959ae934c6f3c243ed24d4381ec72303dc7e7401735b53a777b0d72ea235ca1ec1c73ce550f02e09130c39ca8ad51c5ae56ba9e36cd75c9931a70aa722c0687cac5424890bb19640e590398d4e1953ad31109b1140722c09a0e9613661b4c717c0d3c2e88bec70a04ebf56ea5a9f2747039e70b5ff56177ca1af3dfafacb9e6785f1638619098b52adb1149a0d1c571374f3b55bc4d2af0dc7274cb9f67ab9e70351da79207f5d004d103e958d868d34e8ce2bedb0e04670391d0cabd4d9fb6b8d56f9f13432581a26dc6ba20ae4d06bb1b26cc69f8e823344e6aad4add99cd4eee352b12366e391870975309126c5c1c144b89c1546c35cc1c164639521b77562c930312689121d71251b8cc7491cb8c55c7e4113c86a324aa54f121390c499a457c96bc2447630e6694a248731291b0f86eae7d9c15abd4813afbdb0305ac39e6894498c736373f134c1c09b5663556d9fc9f60ddfc4d56ddf55c1e79a8dd3e770498bfb6c0d801cb295965858c17cf41199b325b3bac001853054a31c8e2681c06850c847f9e1f6d32518732adeb (by decide +kernel)))))
    (s 99 (s 119 (k 8 9 15 0x3964fc1c81b4699e568475b68a4e4c50795399723646c093993022b719a04e2f87397a34bde4591c12b5a3079511191fc7c1120289688b91ed615a0dee11c29e35ef9afced993c03664ff121eb22c16caf04f4db2da27727e719a04e3c55dbcd2f2eba222c2ba5b2499f045e215f121c8d93a94043127897bf8691c8f92f13457ffc4d1493f1d6d2398d0a74523e523d10930af869923f962b06763c4a9fd4720343e2b121591777f2a9f944665a26bb9905f0c5fc94a05625a241b1f960b034930129856b5f1217a976485169a8f12078be02263bc2892530ac47a334966c6b5fb688fb6a8deb0709f217e8f142f2cbd76322fc61923e06cde19b1d540a6032c865124585615ec7232ad3367f3a26c01c28afe01951e8c72e90bc4baa41bc765aa3d1c8cf327c8e38933e62346b81c0689f27057ace8e94137957f6f9380c46b370fc4997ca55a8fd3a7d5f4e8d0659a3e4ea1e6ed62b4ab22057f95e645a33 (by decide +kernel))
    (s 121 (k 8 8 15 0x26138f8dc988d512732466fa205fbc0934d5bc272f5e1933cc5663450197560cde2f87ca67227299c88e4fce2a0009c3b551e337e111c8b62c2b9543af1b2631da05e6f1e0e473d4cb6c9e6474d010f8769f21bc4bb274835e03301afc23c46e2f7f8cc709067158646ba8e5415c3a4debc22cb6a1e24e94198db269b6f34439516f45f0c2bb1ea937a29a23a3236ce313837a1ea346f94bd674cb6896631ca1fa902f03e1b8f5640d750c902326680687e1e99438522b131cb97a91eee10bb1e28a04d2e47c334913749afcef8c8968d56a93a859bdc78f5499f978b9786c0d3f5b5477b8c6b31b26c71cd5460ccf9cab836f27a3d8a12d9a2b3c822ccb6c8ad1da53529358d3018ad66ea344e869c66322233 (by decide +kernel))
    (s 123 (k 8 8 12 0x1130e7a15242f7043f492a161689255acc7490bdc10d145a1cf3f2fce0b7023095c19d4639e382a3badc6d1fb6a8ccb29a8587ea98c36dab1617b821cf3c635c27b6a3384dd6641b5cf3386d620bdc10fd24b5c73cfc6f592dd60a2048e48f3c15bafc615867803e7c19574a09f5a1d167cd11088d6f5e725d52389623548f006bc194d83d16e3f525b44234b225b9ecce9498e78d5d3a1824a2582bd634e3467239495e8cd5c2c140d9c262c2f6cb8c864b4568b8c8126f1cf5f19a1e0cab14e1e89c6590bd0233918308b (by decide +kernel))
    (s 125 (s 118 (k 8 8 13 0xcc9f1cf257589518584da38874ab450465368ee346e34286bc1c347220571d16591604d1ae8f89a0a3250ac49668659a2d078d9d799166596414db8531234c400fd6526cfd42f9e333149670b108a25dd3f5c1ea4cd3be2957c4f0a0b31a01d0c9495cf34c561582bccb2a7c317e8d0645ca92a736af29920a128d60c4624e3daf946a53294a63b66b0a0d3452bb9e0352bc56234496d11f3054b94d2c896e58d333455ba3b5f25cf13fd7408e2b74af0c6e9d067cc0743b4ca72fc2667535c9f315d0d47abdb4d6d9781af0b3437a1a11ba68e347ce5235dd2bcc4b7198e5267b573e280e2384b22053179f346a4c26e0cae234c01d39b97198035d0f952be9e81649ba0f1317856bc22cab (by decide +kernel))
    (s 98 (k 8 8 14 0x9d3c09335cb8122f803bd35c9dd569b7c164f4ba19e6c6030a22fa392a9057c9fac4b1cc5fa547aac9209517b4f29ccf265f8c2bb573f4fa182dc39245ff7ffb5a2cbff91ed28630483146e7c27d687159e75549c743c62588fd6292bc0d0ae7911f8c103d809bfddc80e0d8d29e2228be1c2619895c2809a2d460daeb316e5933e3a5a931cf24a81915c072c140e62174bf1d0c1d242d581811c7a31da35ea688d113f8c76b371ccd607b145c3c599d58d16a3fcad029537250c1d581b8c6b (by decide +kernel))
    (k 8 9 18 0x72f0720a8d3349cdc241a3c46ba1c347ad4f0abfdb569d988c56861e54999e6828c9696d1665faa2f9fae780b34d59be5156664dd22792d8055facc23d0797ae2b31eade3cdb9ede272f867378f95a3d06252ad5f8f121eda207159e01c9b775b25059bdd08b2513f322206fd0d79be809655b2513e0980d1a3f86e5834785a0b97a08b8ad136e898de6dd7991223cf0064b7888f416bf1ed615b648f43af019bf971b811064abce2bcccde59f08314f52023d798562941aacee847f2cf3c788900f123e56eb8072e119a45c561348e13687889053f1857b5b6710a72a8721a6477e4d8dbb6689cb79a6c0a78c2be1d8c10afe7e199fbdb21402645e6d32f4b52b8538b6cca86639853e48648829a53e4fde04a1c57cae5c4257a103079294f46c0024d6192af8662ab3614fb6d0c2b01e2da447e7edae78d028500cb3e3a18e710221639a1158e59b8073e28d6f8c2b22f063995020a42baf342f12200fca15fc78af785722c53438aee6894de8923e2f952c88fc614c1a1857632ac168f848d092160b47ad06d9502fa1e939b5379a1494e0c4639a509a4cc09cdcff115897b5be472348586dd6e4a3564f96d32731196d423cb9fe22b12cc7f9e1eae24ce4cda8ae030da0250178079e1278fb59ac16b33700604f065588dd5f489456670198db5a9c72f4f2943dfbea80c86bcc51a9e783d5c398d525128ac06a3066e3 (by decide +kernel))))
    (s 127 (k 8 9 14 0xb6d9ccf253e3116db1a2e331da9f740a342815d04525f278c0a09655a0d111c6ee9931e9ee7e96e685d4d1ee090bc868b788af0605301824c68572ac09fa4469d713edb8d8c598add709f725bac2466e943c058c799960ae784f9c3847dcb6d8ccbfc91e802af1c663a5af9b8edd25366708f30a5ac03e50f06cf0c38cabf1e8cd33ceca77c6c98918ca6d9f87aa7dc19a24c4aecdea69ad26333eadd23ce93602f21dd7aa7df1678cdd198d7adb25fde9853744f0817311fe6794332d132c5fc9965344b31dacf0468c54ee6425e4d133cf319957e31ae524cc489d969539e4cc468d775822b2c1ac9865826ce17b885308ce4b05a6460147b851c157e37afd3135928aa48ba30a655dd7e90bf0b89aadd0f895e70c96a8d02be1e2410bde8cbf055d8fd25b5c60cc8b (by decide +kernel))
    (k 8 9 13 0x2145155e767649001f01a7a962f67208b3ce876b6b94f022703272980d77b4fd2e79d7a769ea63e676a6bb6664a8b8e4b51a3429bf935db328665f8fd2395ae7cf8eeb469c79cff78a2ced40c178b8f3c8f9d0ccbe4d9db23c3e6a3719ac7855ad715b38d30549b6ba5fccb3a46bb3e743a516432d549c3b5b8fc7a38503f06c85f673e78c6bce54b8d3cee329bdb4cb453e78e8635f242aced903d8d3cf0abf503ad70bf87195ada0bc57cfc90aec7db402331a7993a6a5ab9644b92ff383d1e02e8eef76accfc6e37adb287c4af306624b5799a79507b5c5767c5bbe198af34bc480d0fa575a15eebd3f29978b1c5655fa648cb950b0b1c8538feac5e38cd785b590f570b966f0a5de55e8cb6eae3741e3b59ede3ccf94f8cabb1857e971e387b0d42b196dd58a41e8e15cacf8e8f6b852ce53569d717759568cc8b (by decide +kernel)))))))
    (s 120 (s 100 (k 8 8 16 0x444bae566b0e937403da680f12a3d1c0d553237b8c898900b9639d711da4284b4ebd9c96c001b0c0b2c815adad3a689a93186aad5d8ecb2058cf39ae4f9198a2cc735230d89a215d131ca5a8e9d57ea24d4c089b8d2b040849f96eaa722628d3a8dea3221966a67a70d53ba9344d7069de49cb31a235cbd18275b7c1c08d587e9607cfcb74f9774f1143536203cf80ce7abfa54f5016c31ad2b75ba75510aa7cd1a93acf25c1560eb2e9739560f2982d3e0d75dacde07082ed605a7372e171871e6536b255f78130c6b91d0c9497eb6c84d12512006e78ae1257c0c1a3ce62b25504b6d8c471fd65981b0deb (by decide +kernel))
    (s 119 (k 8 7 11 0x52f1f416d85d1ba81e0a2dcc98e0329b99b00187c3f2d2b29a0347809320388d86bb58f0329a835e48e125509540e1fcf0d9207b047044b51b0deb55553e73364f15b3a500d338348895e96c3d4a4df2caa11ee05b26ce7cd06d9c3c011deb148159ca887a97c270b19b87e18266b9cbd58ca986bcc8b (by decide +kernel))
    (s 121 (k 8 8 13 0x16daca1d7894cb6f1cb6a8c79ce5a81f233a5285e614e86a9c8f4ca9dfbaf32196d11c119ca06ad798c06bd7803c44a7281ab055e7c31522c0b62e54d48f418283122712d7982f5089c540ea35e715ae48b13e5e2507aba43ded496d5321b8d7ee07620a6bcc0bb183ea4591c6681fd58bb0059644e25ea4cbf2633acb2278cc658b02e06a9b3ae6d2b9b1ad311c3b9b000b04931726dccf223170a742658c8bf2cb2079cc021c3248a8960751fe48e45bd66b673ae592c90b180d06da5336311f0c12a91e1978003841786c5d802cd4cbaac0c0ee374680ec6a334f1e6ac1a58b5501916bcd86eb34aa5ce522405034283cb1caea8171e7340ac7c361f96d94ae3cb3a0f53c146ad802d799f3 (by decide +kernel))
    (s 123 (k 8 8 13 0x12fd3f714a5f4751ab5f8b955af2981bf302d724781f39253a68b4974b22c0f4ad8b2cca52f6be0efcc17e41c490b15ad79112d838d7596cc5701ebfaec6e9606bd33a46179f9f09badda73606b53cba0e5a5635ae792bce465b5cf2dba591605b8c967237894a78b42c168e2b48bd4d9b5c12b718167cc132a679379cf2db6d6b81256ab9588d9047f2a8f0b3496daa6ccf2ffde9689f2dde6cf87c58266b9504ebf291695b174b39d3e72f5a57cb77937cae952f62e561bf2f16894af070dc6c3 (by decide +kernel))
    (s 125 (k 8 9 16 0x155ef55095eea58b72da65c81965b52ba214c96af72198eb355cc89bb9b78be9e574e39e25965f8bcfd7bbd2f974a8a7835f991743e5fa03caad7e3cb6ad780fcc268505b8a9962a63acd65799168d73c4ba180c0bdae549466fd3d6bc8bf950b93f5c0c0655c2be74fa1c270f952a5de47e1bd74b35aade15b6eaaf5189e64591398d5607935588a528cafd62f9481663a192c5e8997f533bf38005af3ccc095564af164319a27c0aae64a78adeb01f2c2230503e1d2a87ca35408b2ad86ea2ca550c731aa4c5a81dab84cec381e28919754a92a72be00398c0b46aa11199d86bcc96cafd62346f848b4bfd40e2581699d2010c394d540e9cdcf1a31b0e865905054e430aa2b326072536fe9b63122bf4c0feb2546d8c4faeb30304492886c37adc64b9942c146b98a3a13f341a85990566efcf6b2da0b4371816aaab037c95495674b3143619f3 (by decide +kernel))
    (s 127 (k 8 8 12 0x5cb1d03ad0d784930bdcf9e95ef6a7cccb2513ca8b6b8ed4f9a57a304eba519357acb9eab84a9c18ca68d71531a0e1639afb0ce3432e14a955c67c0573d8695d0c6b85934201562a8dde9524078afd3f7c0dc7292bfe578e23240af5c544bbacc807192199062b0182c5156036d8fdfef81cb4010dc695b0deb19ae4c7853af44324ea64d32e58d00b840ace547c41aa49919638d72926196e92a707c6095d0c96c31dc49e6a65c0f2491cd4cb816c301af315ac88a0c37ac8b (by decide +kernel))
    (s 131 (k 8 8 14 0x9503d726791f34c32533c88f9cab8f9669d7cf959acf9f291f292202d8b8cf2b0c8f2acb694d81a5424e79d0d62916117e58295ff7a6dd22261bd6e3bac120933f464b740932c6b4cba459ba997e7c2d0c8bc1ba7463406b39a24e77af9327a67cf7abac96e9ef429966993a665917639cedf3962ee8ea3474c0f05dbd88abd374d54498f9b5d619c90d674e865b682a4e9ead5e8635aad2b0e18e7a274677755eee5c97e3603f7b034d12b4ccb5675f4bf2c17efb18955b2cbad86f5b8e161579ba555c71fd54df4bf2c16ad1880f3e2ae9ee4c3a18ab1deb22d2b (by decide +kernel))
    (k 8 9 18 0x155af556194d41a65cf63a0d2ab3a65cf619f3a192b9f27d2b9e0339ab92af4b46d3618f87580d6a7a93ac489755d031af3252be171c5f4a141005a272ba8deef2681ec36aa75d5706624b72c53a992e1d20a6f4e95cfc498c46881cc1d6c355a75c8fb9b8d98373e4f01ae7c2d83a70a88158f07a9f61ae730a603a5a592d32f4f52f5c29e97f99273d328853119d18d7996d7381e09555ae55432da07b8ec6891205b4c02d867cdd25344789a4d8618170857c10e1c59e6d016b80f751eff5157170b1cf8259d3a503c48c6e36afcb9ce1cea0e4342bae4964f6a72c0fc19d2f31db39a1833a3e609b3b88a04cebdfca801c0b2da7cc4bd183c96266fd4c00b55c3d51cdaa3a6aa07556198dc6ea07f051bd7905528fe71a9860aa9ce6d4e33a76921ead407b0d3201c78315040987eb68bd2f9792fe68a7249cb3a7198fcbb566fd441060a0b60ea91a79785f5ce74cf29cf1309bb7d66a6db5305c2c073374b52e5b1605e6452600bdcb13dcee40b72d86ab63d5867ce86359cd36ff7a207252ac26fd7e209b75ce42b8960771c56e35cf746dc0ff50344891644f1181e1a1f0c4b9709a14e2ff355cd975d0dfbc121896e361bd68358e74d4aa07d2639d387498fc782d405e0ca6b37ea20831dae474d8feaa4b29b0b0ceb75ad5c0ec407c640986ea547cc6ba1b6d21a6cd8ef59ad0381e4a07c97390255fcb0c87ba1c725bd3f5f2c388e1639d6bcc8b (by decide +kernel)))))))))
    (s 96 (s 118 (k 8 9 17 0x72e24591c95e91536b13c4868445d8dd3e7150381789c4864594da1e8cd436933957abac96cba169d148b7ab1a8c922702f3e27c28c1249d645d9c49c243984d2608d51ab77c9280c0b84b66800cf9c24924c22ec72314dcfc8917bc8a6b9533e55eb958135e8c95ef22b1b57282d4522f145be299769f520058550ed214f5a736a72af7a9053008c324a0385d045a0f168e4102d72502c4b91ae713e755150ac8bb1ad72f9c8a461cf6b44e979f1daf3e8dd3e701be286734e824e37af54800dc2091d296892571e3d1a26bf11e744b56f5a8c105c6a21a6fca6ce13c4d39ae442e746092554f943d182d7af5982d51c4c59e2b328e2b0725d180f73029681d1dadeb46e372c94488fb1453c48469374b47c3749ebf1c8f163ce8ab0701da5cf918960a5ab7a48167c79b37d8fc6a9a488de947f9fc95385d5bbe570386c28cd6b574dbe75ca9e7588e112d8b7189331fe7cec91a50f3e8c974ed4f5a274faa156322c46850cfc4d0f1e9f15a9ebfc916a304a6e246988f1fe42f45b3b0c938a833e743e575be0cb22e463b59be6d7a8e4aa539af170835f4828298ad618732ad66e3e7260708b0cce584ab8fcea5ced7ef001f3a8c992bb590eebd5205dc176b25a4940dcd8b21e8ad86d3223f3f960b4173c1d6296890fc6f5be5884998c46b9eef555024dab3da1956fd5ba816fdc16bdfe73195824407a21c9a68a091017bced214c4ea6e54ad17663f321ed6f925dacab91913 (by decide +kernel))
    (s 119 (k 8 7 11 0x1d9639f353f9a211f16cf35e2d9d6829f8c57cf7a0bc8bdaca681fc90bcf937ce4c6bd617e2c83e614d5466d67f931cc2b21d8f94cbe1e692e7347b4d855de9caa3b1b0f862bb79a48e5dd867c226a366876f1687e2f9c2f453e4734a164f9397a0ac29d8c3244b5a2867cb91097af72f45045b0cab (by decide +kernel))
    (s 123 (k 8 7 13 0x696a6495fe93e71685a2a13f325154bf8bf530b5e04a91c2b7e7b7cae118d1bc1cf12ed5b163b681f35ca2d6bfcb4bc8ab323718168358f0be924729b43c2d46fa7c6a0c6d4b5fa432a5867cf121110d2c88d4bc2c32f426765c5d619e52e6c58590c46bde1905be752c808cc60b646c3 (by decide +kernel))
    (s 121 (k 8 8 13 0x753e4ac205b16d903b642bf8e125a179f02b9ed8aec3f188e175f18168a15d828c575217cd6abca158530641d30c8bb1f4d33dd6efc4b002e07cac75181cf6f53a816c5f2f9f13e71a6192ae64ebe762c46e366bba95302c55828ec6599bdb3632ae9b72f63ee402d703e535ad4fd7c1d08f958e25b16ea04277a51b8cc7993e665c6078a9970bd14490f3e60360e95d9beae2d666163cc80160391a07852a4cf5155c79c2487b99af72e3b1aaf9f49319a78f42ec69a4ef36725e14b5570434c88ac9b73ae36c53c7635503c2bd58d171c8d87c3 (by decide +kernel))
    (s 125 (k 8 9 14 0x58ef9de2b00b03d4d1ef35400e7ccc68f095862acc966b01927c66900fc518ad09ab9b8414c9341e98645d8d4685e7c01ae7ad734c0c542b02dfba2f2b9cc9e2d1e171687bcf168e644302c070f0dba3f00e059f0948a172dc6c576b5d9e30aec70c0e523fc0570c5e15473e6492c957d1437a71ad7b592c5e3341a115b0c16afc52bb08388c568128f6c954bc4d041e8c0b55abc15408e1295e868cf981c9417142b02c540f804bbdc948607e8c060a27f1416bdac576fd381c0f7c8061e289c4800282e8f6b5adc66305bc90bf56bf21c974e25a55adf2e0ae5e1605a2992d428490b0478c9a1bcf66c042f080b3e6035503d65c6c3f5a3e11d6e2b97e12992bd00d4bcf857b4543c27cd299b3456187c3347cd4bd9a8936f2589763e1ba4fb85f8a35c8b15c664cb28581e174f8f0d2a50e2b958e2539700f3e50a6c363854a18578b47068fe345d3f0cf9d8c16f2c5e45e9fca47856590bc936b6cef5c53a1b0cab (by decide +kernel))
    (k 8 9 18 0x39406a42b8884eb22e57c05e475503dcd2015d0f6b25a75c018c2691e8a7c09b81079e4485b50a408f815f36ea39e8c2990d958e68f140ba1bd559f8e0564391bb46a6dc54cb0af14f9d0c26ce50b8521b0f86eb6723c57f343dacc2d62a07c56a5ac26f9e55dd7cf7a20d50305e480f4663f1bc407b091aaa418763e1b8d1139131cd5e8144663d503ad68cd46b91229f399c217e29f38e70a134c82bc53e7439509ae5c289c890b61d8e72e1ab2ad9242cfaa03d503f0dd3a43ddaf02dd217ea40313b390a1a64cace2966e6772db23c608582b24cb21f8c97f3b592d9da8ab4afcf9c9864b82be87a459ba40916ed38e818fc65368f095695a286d1a78e96ed01f8663500f7200762b02ad5600fb58170aa9f3a1997a37536f47da7531fa6cf39856a066372d16ce35e8025c6430485fa36a7ac86bde4763a2ea8f3e521a2d57a1a2a1f35f2d7fe088ba30a7cb15db2fcd87636c8aa5e07cd68d55fbe16694a4017d8f6bcca1ec775c1ba80f878e17285fa3858bf54cfd015b0b195645933c53ee534b9a29f2b375b500d174eeaf5f2937a014457a61917634788471db85c48e94b5c81dc25759356abad46d071e3d1a227f3b53d663b503c265a569ff21792506f64464361bd6335882a1acd1cbbf088ec3850aeaa14f5c44976322f868aeae0c6a7ae52bb5b51a403e1a856659281cc6242bf1c295e8c322753d1746d4f5e292c5fca15e8057aa17b0ec645956a3 (by decide +kernel)))))))
    (s 123 (s 93 (k 8 9 16 0x649034ade75c4719024f273758aa56b5e39c817e18e679db52b15b45ad50c1f3d66864b87f8122528f83161b47bd00cb9e630c8e7cf75a961b68111e56be986d3264b66aeb16cd11f85f16436cfde046cf9f85d64a95d148f1048f35fae16618b0af33f78137303cf3cc56b512c09e695ae7ef250273c518654f6a0c81204f35acab156c9e76b2afaeb325f8e5404e734066d1f3c21ba5284424abfadb3092ac09f57db54b9b7acbd36cbf351158a829464e8f84a53f28beb44d12813957a52b027037186d79a27f389307cf75824181956163b44bf9c4e6353df27b4bbb813c0c16c6d060759b9cc9189c5f65c517c3219e55bf1f33c71522e8f9aeb255cad1f97b8e474914ad156e5f33d54350e279b0c166a8b9217d0fcef99a13f25062585e74492ca44beb34f6668ab8192da3857e372cc70bb7d14ed2a45fb961c0f1866eb450ca522f8135d152d51e7a182864ab61e160fa446b30609f9cc6a5a0d1a21c390b450a4cf730100902be605fee4839f8e6b3cacdf189d05d64a0be78288e842c771a7e38562e344045a8c2c950092cd11f9f1cbd46e0c6433c9966608a45799f75e864a57b2bdad8e78a2e4d111a3436e6eb4af0e310827761aa440cbd2fc64344e24e309a55f9394347e6f94af8a950ca64921a599645c8e92a7060f21c6d5f2499e9057c9530dc9ce59b90f48a439894d634fc71980c0af12f3c8a182e1e2454a3cc864e98938e79a33 (by decide +kernel))
    (s 87 (k 8 9 14 0x1148a127dca6d97f2df6ed7921afce534a6f9f87968a7c1ad2b0ca2a5645a3c5ca6d932252f0bacb1e17e365ccbce8cc6fac8d34ab2c7a302b22c321963c2f1ac8a6b95c2e35f491bc4d1be2691615e164384c90e54eb43b58e7c467e3052f0da53519f8fcb7584ad74419554adcb07ce8ddd3e746e54818144d0ac863598c26c9e2973c99a5ec98ae4028c6c336b9b94d827134c66bb349b731fdcd71334c94d6674a95b97e3f3c36a829b45f92b48c3666592ddae6bfd5bb4b2725937686c3065f8c3217ede8a7c6055a5635cf351a07a33c0ad82676f14cf3c6e3f4bf033e971c0ccb076b3c03cb215dacdec3dccaa90a86cfb6997c91035033e6db74f313c71d1799dbcaaaa94af1af92a4f4fa64b6b2a66cc16ca857b7bf305a192a9e67c100b46b81a5669452adc916cbf9dc0840439da25ca4ce14c37ca9736e54323e7c37ab4f25a64159162b0376b95567344879fa4f835cf346723 (by decide +kernel))
    (k 8 9 18 0x494af6ae3f50a21817349971531b0d3267422005d84281fea6009b5695aa74f1da40460957eba792d11b8c0baa8f7b511b0c72e7551e621ab918a89d8f02e0a9cf88c6ac72a0125dfb2c404c4604c3127596145e94bcced4a31db37f24a9183cc80d37589a9433f563b4ce5ccf887825422acde668ad4fc643ecba4e9f0b4d32d4485cd46d588f56466d9a6df4782586d581781db3c0454e537e2806ef2194d84a56e7d9f409945177f8f4a56858644e4331ea81042ab086e612b6ac104a56ea55ba9f391b8c6b453ae275cdd7753a605b668933fdca6b96053cc5416cf3260a79bd919b94d72013892dcb0e1a5cf348560b77ad18c4604ca69ed2a6899e39ed6dbedfc91a68cdf9b10964924e9608714f2015a64984920233188d02713cd87e305b875a466e7b69d7aac16c96b911dd6aaaa74ccb070816a3743cc68a274cdde61c643a4d9372c525994f3f18d6b92cedf3cd73d7d1015d35c89d46b5eeb3cc0b3a68923e14f3c76b5d56baab566cf86ebc026957c9e17790e53073194d6057cf35525a34e0437e1498055f6d6afb5b56e34af522705866ab5f3ceaee87402d54bb8289e6b63b64f9b648e0b1c48c73c62ed224c26fb48de24c32b467e36481ec784db4cd65c45aa4c5b0c26b1daf3e7c3127b9c25259ac707ce4c0e05643ac8d2152baf6398d36f6932cf9e96ea8c3e0936ac8bf2e54fbc24abfbc088c9593b533395fbc088c9ae52452943cc6091bc8a47992be13c5f5814a81384d248b466d5f571344f34a97a51867c8c8b1e72aa7a2829f30c9123391ce74f30243ee8c6ae8b45a3e1224d5d358941168cc8683 (by decide +kernel))))
    (s 93 (s 126 (k 8 9 17 0x51a7544066cf109a15964dbb976305acde83d0db80dae78e76d84aef40a7a3c482fde0a04dc6d5c2d03ae137eb0275f89f3e2d0e0703414074770c39e68989b7489a22d41fc66344957f3ab70cd17e23676389a291a79c4fa1b559a0a1c2badaaeaba57a045ba40ee38add3e7e10b8e26a550e072a95c2bd182417ef05027778e52b71b5713603a406d946e35fc60a0ac3a1baa5ee39e64ce5265e1d6eff083528691f198c46dd4a7c76372d06d8ba7a1b706ef0a688eff2bf8d4b21a15fc564cb8bfadde4555933d1fe50ea91a027d7a32147b85072e381b5719024a409d592fd233a9bc5ea9725dc29d081a4d13d67eb0db59fce40d873cd46eae783e805a05e570f3dae386c39e6538523c9bf16eb3ccac738fde435cb1ca97190ae4ae009e8e2bc48f276b8efba3df0975f5a251394c09e2edf3ce0659dac4993b3ee506bebc48130ac16a4da1a90dbbd2968b0cb44cf206c301825d678a42a50cdba6d759a73c81e247302865980e3d1a56b9fefe10e090278a4d71bb59b7a184da3b961354bc48d3cf890250c8b471584dd0db4c6c5fe029e53c4a97bae2c2b048171cf56137c296951c445349b4709ae5a9456c3b1c2ed5d28e2347b8284d0ac18ae860364a57722515d92eb34ee644ba04b36e0a2c32ae6db5b6809acc7e36da8ae5a0999168ce478b09b3c254b6a84cf31678ad40354f3cccb89b0750eaa5e1ed9c2d192526b9ea4accabccd51a2e8ec78bf4834440d1ba2a1873cfc6c983e242b9561e28578bc1215cab0ec6d91007466f1a2223f19123391873 (by decide +kernel))
    (s 132 (k 8 9 15 0x34da3da6813848a89302ec5b4d45c83923a3c72c58ac97be2b7da8ef6b0734df05606acf96ab38bda3262a8346690e49c00260384da46953688c9da4098add03951deec8f72ae91edc8d9ac26f89384d1ae1cf6bfa64aa2b21cc494b4869b391a93c4e25468f3756fea2cf1234e463912775d8c2b5c99d2fac99383d88dbd40a540c09b8fb307f531a24cb0f04c66913f9c498714b848715b83b922f8b710ab358bbbe9edbacc28e499e589ee4c825c385ddc09e06439c90d72f3255f21e2653759910d53e5487695a0f04725a8c0684d2a1978c6849864c69b3c9aadc4e54c5655898e7ab7a6885e7b48727ea449a8c39d8f3385448ed73282ea91252d13248043a9a25e8826c287301da74564bdf0a36d3629d8dc126c109a1cf7225f335666343bab7039ed32a5aa3e2c5526a9e4249a290627d563702ced3c7b8cacf681dc18e46c3 (by decide +kernel))
    (s 135 (k 8 9 14 0x842fdbd6916a0d6aa3f6b83b8db2156744a33051a1900f1b3ba82d13e4c968cc14145bb960b3cdc9da66f442bb3a666fc448868cc69f8ff28a33548d333c6cf74ff2a946674e928dd73a58e4b89a2ceda35997c975b1a2812be3a5e235a33f1d0d13e226e2f9d39b5309b13606c474dd225b8c99820b752248ce1834c32b46aa4e1f7b4c846acc921913d66d68d50ce0689f0356ff2cca6df313ea28db5656b99490e823741a8c940fe09759931f265cf28d0e2b3cdd7c513c07e36b0ac32f99a8380d860a0123c8d0c68cd7240c4613668adc142b6bc1a222ba180d155b7391ae25325d92f7076135484b299668fa3f1a247248950d828d19866835015408f9295e2a812dc723c42f4640fc85e8c1a607fc828d050e9c2b17662a060311fe7aa6f81f941a2b6519b93c42fb39666f85804346634fb6d82cda58bb0159260ec3c773358ab081a3311f8d171a2eccebdd39790d19be6030d46f91a3e5486cdd72f62e522597a8e5275e15a89ae4d82e40988d16a570371893 (by decide +kernel))
    (k 8 9 14 0x15a1e75ae4a03b4f9c8e8d0c2b455afb6a0d23cb303473c056acd99e5af9e1d3718a80c520e4466fd490c69f8cc6b9e43450db3c78f2888b0c9ad4bdc884f7a1c0c953245ba5fbcd784477491fa34c9b73274bf772cd234a09922c87a2c615c281cd247d18ce487637276d9bce6a012218d3f1b8db2f5cccb11b78a32e152b8d1cdd2fc7436cb650fa3c6c799c2c8b467494eeb41e44d9ac166b46d44b62f9e6e32668348f6cdd309bd4a6cb5e6bc688efd28dbdd1f8b40371b4711a9796428230184d4ee65e381b8daae2c81bf434d103d0f122e56eba26dc980372c94923411400789c6191688b8ac9247a0eddb26cd10a7e30ac144e07048fe3f1ae422c5686245bb321a2434a9a8cd7e31480c54ee640741a2cd774c568c4ba18ab242f6a78a8322cd9e2d6c8d386878a8722c99a331ce89dac481cacd308fdf42776a60a4b5d9850464b5cb9adbdaf45a66ccf33c2669590d8bc1aa6d22f1a625b8e478b844de26c8c96e825a15a29046763fcc2ad6c983c0dfa0adb3274660334c8c5b1fa56e42b6ca33b1f8c69ae56f2c85f0a8cc0fe2464b496f9c2b0ca33b188c269d193444cc3691f404d93d2bc58e136f230acd2b499f163e9a9436f2346645873 (by decide +kernel)))))
    (s 126 (s 87 (k 8 9 14 0x281e7bb0db3c33cc6bc4fbe8fb699ea34c86b85051c9f331e8fc6593e69e16c64588d9ee37c2e14f785b19abb785e274b51b6694cc76ae42517924bbcf781924ce499e67cf466b503919c1b1c66180f573cc6bf19a616c645a8c369575037ee448db881a72f112f3fae913329a6cf1263d1ce46bd5d5abd706b3668b292262665caf262f02203e7a3b19ad35b71df1b73b18931c2da42bb9ac33e1a89ef2ed481f97d9da83ee61bed41c087cf47c92aff429fa0ae170c39c9d797ae1f31ae79a56237129bf53cdad46a933668b3de06398be00e4733ccf9e8c93893309a2cf68cb759bc28634a83cb50bc6b36639613c818e47315c03e68e53b44465e0e942829f5aacc6c64a98d66cdd619e621d46b818e62fe4cf78182cf73e7a34ac468a5480681eab84583cc068d7eb17a9336609e4ab3eda6cca9c249d2ca6927f18158667999688e48b1cfcd0220c0e7cf4763b582ee5070c86609b9057eb17854317e8c4b1492708c6134a81932c2b61ee7433785c7460309a65a3c67cd176f66e5354bc31176b01a3b7f8e79e288d32c8b46723 (by decide +kernel))
    (k 8 9 15 0xb529a279e7f99e35333abf5a750f01ae44d5f66c2e679a0f9f332ca26cf3c3e71cd73d5853fcb93f2898d0f45ab867988d7245b0d06ba9d1b71cb08198e944b470c1f47de0ac36ac73b942e32c3c53e73cdc76aa5dcee966e35ae59203a5a07e19970e2b5433cf922cfb69d371a56c9d39f75af2933b374a72653639d537a33dc798d329ba7c59e6e3f1e285ff96a3a68aeac4d0acf89d194d60d5996459330499f895afa73ee0a00284ec3f190dd177f822c3980d464ed45b1c4d3e72329a1cd7209939f385d54bc0f6118631ac93a7fca8d7322b36332c8b15a2deaf14e9ccb29bc93e0d6636672b2b179640f63078111f391e2910739ad29ce4330aa3d1aa456a9623439e59162b44f6a9ca0d11a33e66b0c2b4d0919c27cc288be670929bc78546b4c469e1abe16429645a530a72a61b237e249867a822ec6091bc8a47591be442b13a54645b57d58ad0cc812f154e1c2481c5b824cb919f385a67d9ca6d67e0935f76a514999f230e44d52c22c924f981f542bb1a8c8b1e683 (by decide +kernel)))
    (k 8 8 14 0xea6973ce9d672a4d1581531afd46a72a4c8b36608d0a8de6cc2865e2073efa3c57531e2d8dc69923ed4cb9523e8c1e298a2c99bedb3990df099c6fd0959a5f6850ca5325d8c8b518e7146b9a4fbc0f16524534d1304cde7848302d86c03eec3c40f440ff50af6b608b8e542914011ea4cdb924cb7581aa8110fa33e74582e8aae252a3fac82407453e6d6e0d9a560a694181ec3330b7df24fd9e1230033e6a375de69f235c04d3e7eac392c526dd0ec311a1b7507cc072929a4584d50e584db8de30aec723 (by decide +kernel))))))))))
    (s 102 (s 117 (s 100 (s 99 (k 8 8 15 0x66796d324f8582d93c5f893cc8feb802339b0c9f0b864ee0464364b2606a91e41cf2e24fa38ac368f705c127a2dd2e311896192bd53d7d962705f3d109c4bc4c8abc780b44643618a510e40dd60691a44b47159e64fa4837e9a6c8c4b119e5ce4484bbd96a016b77a3d434d01c8c86f5aed510b85e1b82c5a7e951f582d13e0e33648569cbc4c5467c789b2c38231515c3e07898ae9a94f1d908f4779a3dc097230ad7695593e7548fb5c9dd7ce55825de459775824475b8df28abd513c8f06a97da7b5b9c8c889b410be46e3a2c56a8d538241ed7cd16d70354e962b42b5ac86c67c624c56e1c1d2a2c19fa4cff01ce0b (by decide +kernel))
    (s 119 (k 8 8 13 0x119a5b2396970c295f83c4e1e42d63cfd2b54b231185f236bfb3599e9567e26684fa4b5da749f36415957058a8aa97e9b203db2b7c1623bcad764e0feb4b619660bb26475aa1e457050305938f7bca529406188d46cd028f30ac4b1579a5de401ecb84e160b270380d0591ad7e341bf48b1c463b548bb8021c1256f592d457502c828c92a7752accb6ce16a91639464bb8021fa8861a56d5ae40f82444f05832bc157205a8c530aea0302ecb460bd5ab66eca14d7202c98695833 (by decide +kernel))
    (s 94 (k 8 8 13 0x3d64fd54af3d29794a72c29f67002dfafc65b40f0713e47d93cc8fd2e1fbaa4a968cbc4833d2d569d7abf52a45cd56fd783cbf4cb70a19f00b34c5e12dfac1981619fa3da54cb254e1f986d1240ed53bc80662588d92f7aed0cb8df98ad9ae65f6496b8ca9f644e441240fd7cf15af5a8c862aa78ad15b0312fd7cfa5c66a9844aea93a6a952c56ad15126a9c7838cd66ab52802588e0b55f21506767cf32d467378a7274f52a4230512e8b9c89e25cbbce7eb0646637cfac932ee0ad35573c4225d9a5e5fd739ec89649220941755a562a649cf5757fa802e62a0523b2dab (by decide +kernel))
    (k 8 9 14 0x51027824179e29b0e959ebd4b1282e1320f39c3afe5e824c167912dab657a5e22b4c183d7955a2f5f5b2a2c108c5409eb449e4798972359b042efd9b3f12a3aad96f289093fad569b0768f04b91e5715e2492b93a697b8c88190cc125655f2ad7aab3dc1124b54fd657a596d8e15e40469c3321ce2712fd3b58ae30afd25cda1561adcdc705aa8ad218225ce4aa41010bcf1223144aef47f86b879c8e0baae193b813f2dba49f0b4adcd1056e973f9d13e1b6801e72312e3300bbeaed727220311108a568dc70582df3c4979c560b42fc4c65cfe382c1f124aa5e7a5e0c144e0ad582c1799708a258a42a0bafe86689e8cb6f1e5b5c617e660b6e6b4dd307e9d11db0588e160fe51db1505c0fd60832f4c468e098227865eb88d1a4de3dc056b4c59ae74e0ce5ab12f5225c974d1703d22485774b57a382eab21a1911e9f144e2596466b8c3214dcc508f59b6569856990a6dfc9a271c1783460f649668b7cd16df059a449eb81aa44352f201a773544a66cc0797025c574a2505e8d92b96a60b4ba36ac2c168f04b2cd1ee04615c8d6b (by decide +kernel)))))
    (s 99 (s 120 (k 8 7 11 0x1515aa3eb3e0a9f1cb1223a5d5fa0a675d28a80e9680a2e47a3c58c81c16d16437ac8694dd18812e94494a24e2d8ffbc563b9a993b9bea64feba2e0b8c89e27074a0b3dad358f8adc10cd6e0a244e062cb3659d6c3 (by decide +kernel))
    (k 8 9 16 0x8593b5a89daeb14dd4465582d3535326c00fa993d8a8bb2d14a6c28733ad466b4869d1b3c3ed70299ad9ea039ad708906681f9327b1517d913e275b0ecb350e28d9214549930cabbad4b29b197c8d2896b0ae3217bd7889217190ae6b45a9ca9c6276f45719f16b52f0b75222cd63b16eb65ca85f197ef4505cad1ff4f59176685de3315b0e6b75c58f127c98e6254e8f69a5de2987659a871460f288f187089dd6594014f4a72cfdef7913e58ef47b8f0b21aed150a3e464af2015793e6e5853150a3e1e48052538c85e8ae0f9b97e301a45d380b4d2b58535dae297e96b5db4ae39aee816e17e311eac64f9eaa2fd785a9f558bbad75adcee995f5956e1158ba2fd74b0be3367348ae73e616b59d7a334f121e2be2f685477e521ed6696e769e2feb9533ecfbcbd27712f1b0c576f1da41878db265d8596d921b78ab6584530af1a2d9326c2cb3678b512f4c298aeded961e319ac2cb2265942fac3db2148c90f6b44a384c8814f1a28a80c9b0b2c3980c3244335d3c5a170348372d3c5fd76b717c769e3c8b01c2c3c1c2c2d1385f1c5a2795cb2292c18e4285e2dec99a6ef85f1b73c6ef3222dd9b289e398a274184dcf9203453a4391614dd3252a15e0cf6dd62f1e65f2b77a5a03f1a2e0c89d179943f1387fd68be5b3659936c85082169916f37b0d7a0a7f580cd6a2f1e81944b1666a45d162b043b62875b0d478baa1f40908cf20bf5a3b4b861b4d40459d70ef0cbf562f9d451716d9c20af45b5e2b11c6159e78f3ccd789a2dadf3e7daa271c16a35160babe4f9c29fa8538cf9ad723 (by decide +kernel)))
    (s 119 (s 120 (k 8 8 13 0x757572cb6d2d61e972ac1548f6175ba8535c996037586e5b4768861e960b1c880783359bcb8c99bd725cccbb4cd170cf04ef2263b1775ae580ab03ae4580ecbe512039ac281607b2f5597eb6137ba4b9ca80f07235cb0b3ccf51a1461759ab5612ab0b2c068b6578f7e0d3752201e257bb0d2f065596d82440852b902d29f53332daf414d55af99a079160721fac37d27a61bf52b7584d0a0171912c071995bad36816240762cd48acb61a56c99caf37a12a5f3d8eaaf5b26958625c56f903af092f58ed9203b0c874b37b0dbef1952e94d87795e7594af4a94c322ceb8cb082e3337909c9130cc6924ebcb32e570b754adab25ac92da14c0b3e6a3 (by decide +kernel))
    (k 8 9 15 0x194f9c922e1b3d99cd4aaf029c2a5ea00e54cbd46bbce28d4b9d96c3b5af7ee7066a15dd4cb0165de40f8089ba406e566b65a8d9363549691e705bd5e586b5c660fc4e24af1e67cd96e854356ee6a5cecb61dd6a5ce4082978293bdb3ca14c2b22db2bcc62f3a22d0bc4bdea5e170f2e0e5e54a7cb14c2806c5ca81ecb75f3e9245a564347bbaf974a9422d46eb87042b993a80ecb75c3802270a658aca2f2e30d4735c20e9ec59aa4d105cecb638207f66cf61af3bcbae9f5b6cb9aeab14c298ba549a75a8c8bbae3207af1558f8c8128c8bc2c87aaca15b7b719217f17f594d64ede45816c1f3642a148aa4c54291549d966cdb23c1db198adeb09a7445bd36cbd165ef3e6d7cb1dfebc703352bc13ab2cd4f99960364af089ebbae5781b2488d98a8f703af1927cccb752be0bc1a2e1f2f757532ecb8c8161761d8cf163dd86db78a7ad92f44761bab1786651a854d645a2a29d6c912cf980d460f28882dd57845094ae7cceb29a3dc28c1072a3b5eb95626e5893eea58560a6b4593590f5178b27e88c79b012d6b91d256f4da6c900385b3c06b6d72c892b55b0faafb33502826c5f28b149096da95b96134889791694d99d25d2a755b2c06aa072bd36a8ccf25a018ba26aafdc031e035b6b964495b33eacd54e635c8896b8494d03d96c51cc369ac215a8d29c36792d62fab9ae579285bf795fae540b85a5de1602842fea540b0190ef2a79cce546e3749136595665aed321484d14c936e65420736cbbac56c946c586d86fa52a5cb2e32893ac880695b0dab (by decide +kernel)))
    (s 98 (k 8 9 12 0x4257c365de42ba56c92203e0b55484b25a012bf512d8cc9c063cf2b8af561b988c856e9b5d1c171905bc5bf04b51a1402d541b95e991a5de336495469e280c79c8eab8cf1fe37880b7e3e5792701c57839da07f4b17fac103910162b74ed4cce320721ad78170a6707d62b532d5817ccd66a5f8aa76be411694c29c254fd0ab0abc05fadb69901603918f34196d0bd142f12e14bc61b8ed2a057648b5cf91a03b22da540acd9c25b52b85785e8e469a5c6a36f8e169865f3b5b80c8071d4f72e76e7f5e045d582d46c2891b30a253b5e80da8ad92a4833acc78a252a95d99a8deaf325b4077bd01bc4c4aa9e2de44b82a2647d6a3331e79900cb97e2d97b5853c52ae3c1233e5f85b9cadadc7234714cf03dcaf02b871f522d182ee7eb0ad29b33dc85f2a835491fccfd31cc1504a8572ba34a614f731912cce0a17a56e36ad6b (by decide +kernel))
    (s 120 (k 8 9 16 0x5d275c663215c4bd17058cd2a7af97d6d58ab5e45aac9c0ef7c22b40b5e78a779e6463368f82fb2f366beb3cc8debcae2b59a5b42bb5256ca7415d2f2aed75365c96797a229c91091abcaf4b35abeb69b0efb5a071ef238af33f5198bf4a8b82d322b40757c3e90005c5708572bf4b5e62a7445e0d26af714a383e54ad9449f28a60f22c1ae74f7a4ac49c5fd74a8b7092b951266b831295b73e595c1f28574ac49c5816b9b4af3320ae93de44a9d26afebbcaf722c4b572b55f2af22b5c916960580d36c9e0857126990a69707a65db8ed2cb93520a6f58a9178915022a70d572a24d2daba2d8b55d27293e32055b70797ca07e925301ae585346f205c8e97cfa59005aa53bc812d5383cf6da9405aa53bdac8c4b2a68c972cbf3fac534be5aa6401624bcc46aae2553b9d1cf92eb6e0aca5301ae58539da04e0460c8c86c90281398104c14102dcbccb842e1966652f20f82a5facfafbe67b7af028a4a60ae3627e952ec40731a495fd7aff211dab8febd59503dc256430654af6895097a93040ec48ae16b940fd295dd688c0bac90d799d6297293c5214c92249de964b85b55f414c47ab00cbfa9884d97d59e5c675c2532628b91c17a91233b15901f126256476ae3a2cd40e63889dc58ca6b40f3adcb46af3a54e97d7e5be588d749d9916959ab90a8cd721d755c64ebcb9c9d116a34dab5e122cc17af02faf321352b22c49b56c3 (by decide +kernel))
    (s 97 (k 8 9 13 0x3149207b1f5953b0c863b58f5a0acd247b48914e4772e4be5c3f4e95c76e9dcb55b5936f358494d66e87a63e12c372c862bca95dcfd185614cb385814fa9c262f156b34ea70887259270f05b8790e96d379cad4bd18537a6eaa775bbd4b2ca053f0b49b77b1ee3149a07b2bbd86a321925689234c0c4695ae2bf4e97a33ad1514ab3485f0e668bcae13bdd20347e9d3857838acf2a7e84ae334799e48614634cf3ca8ceb41e247c54e75b0d925b71c28af466984a0cebccb572ce16802b5ae477923fa64bd395e97b9ac9570ace6957d649f2aa4bc86c5c2448cc840a93cccd69929c4894c299034c815a54f93f59240ba2d078a8374ff5c2a5666f3b5853e4d1683c4ef0cb9a63347956f7264f8b1da15e8b6b7015ad70e942d164b4c92b85f499f0bbccc9be4b9ee54f8a017659ac57fa217b42699e25d59b5106c58ed4bca94f03e32a7a0f573b8aa97e5dadacdc7d5894ceb51b0dab (by decide +kernel))
    (s 96 (k 8 8 13 0x84a55254ed5d2b24afe2d0bc56a7ce054e9685bf31480dc5c1d2c5f89451e683919932ce90cdd241a160385b545de163cebc4a57c4e9de9e29d6d4a334d2aa58b41a36a2ac105a98f82644cb397c283870f19a55e0e46059a99c140f804ec35c8eb91ced33fb2444db77b8d8be522f4971c0e7277a8c86c319a5942d920b5cb3bcc709c003429f8a5118670e15e27c22d91b3a59acc4160a69a6e2555e91d7a33da6404cfd5fac1cebd42b8ae6fc4ef0a32fd48b1772428ac06899d133e578b030b71c8c668ed6663366b0a5aa538dab5af96681bac8e0ad0c6835558f166d5893 (by decide +kernel))
    (s 95 (k 8 9 16 0x1e9908b648f24006a3b259b8b04e34bca976c97193acaf4b19a076ce1517cb05fd2758178bf5aa9e5b8b4c1566c133cad31662b050b40b2e7ea45dc3ed127f59534604364438cde68b82eab34d8d4ad56330588c96957a5b166b5554624d553a97123338c809ce802d66f33c54a614f920721d27c9368b785f2d46635f2a5c0fb9b20562cfb35dc05d723ecf13111341b792a739fadbb9cdbacc093a2d069b4cbce7ababd14a9222609c35597344a51b70a4727387bcdbd4040f5173b8d9d6493a3572e185bd57fbc4877392557d98eea9d64730f79b4a3e42e370d374024acfcb51de453644b6c9bb80ccbbcc6db2d2eef50c5a2d01a4cb579d59695956db4cfb3e14060361bae8b86caaf51c8c93a42912b26634529cc5959baeab01a3ddd65c7d58d4bac4644fb229bbd8b0572d2058231d16335ca1bb2ddfa5984adc7893263ec9b2c7d7f5c95bf131ee1b9ad3061304c558f5a62cfd512208f1802a45f79b34dc0f6ed3bceca49a304c550087c56e370c5a65cd55cf5da232489797f589361bad5f22722410eb775a7546b646acd53f5899a63ca9b9ba89e72833ae40ed66f0352935c250fa5a8361ef3060f9bc19c89206820a8b65839ac841b0d59993c50a4aef9e625029acd5af190ae8bc52b857c42a0a8b2adb652b8ed0a70a77f21251664f8b31a2435b55f2897faf57e91a222d9e4c9cb0eb31b23dacf2c475c1c263c29faf92224c17a98a589b9fdfebe47598d1583775afeb55d8f538e7f96276849fd7393ad2b35aa491b8d6b (by decide +kernel))
    (s 94 (k 8 8 14 0x7af8f3d182eb28c1157d9b2c47d9b3e0fbce1fe294675ce52688ce852b79ad9705fac1faa948c539ca0e16d54162365b3cebbad4b05ae7bd46402528c5298b126aa6ae45cecbd55382742efa98ac498244e6be535ff9c06971cb2497722093134be37188d954383aeeb21f291d9305a57ec91c5305b9789f177d722d385f583b8d18382990537cc1fc624d32a7a6688489dd288644cb9aad4221f5e011a268928d6a26cefbc51460ef70559eaa508ead9315c4456b5e27c41dc67598d523c24bd70713fd22405ee4930b6f2a5a0ccb85a8427b668f2a7cb14c926741c0c47ca0a2321bed36f4a3dcaf30d5252665c3ebe0c70344907cc6a53f54479c53519d60ad383cb9659a3e4b05c18fd365c1723 (by decide +kernel))
    (k 8 9 15 0x14a270da75e23ddc1a953379a718586d13c24eb31a16790cb8debaa64fb9e8fef1b9c46a582d1e4cd4a6595a8ca530ad127354bc6f4c36a7292c98ac16ad7e311ba6af455beaa00d22b3af4603613c4eead58ba10f384b6d3007a2c51eea38af2b74aac0d0230c856e9bbc795582dd3f9cf20079c5783cca2a162fd6031eeaaaa078ace82a8b418ed9bdc62880a04cfc4d399e4599e4174ee3f1ccdb2351a78a96e746158f35ae460b6b2a3d3c25938391a2748c30db563e19e510e9792c5e8df9d2e5327a8af71778a6ef2bd468e9647c5aa72fd2a1a2cc1bf342f9254e30fd973e50ae862db992613a354c561e47c58a45377a9629125de43314905ba5e8df9fd65993d4e44a505ac5dd7b9fabbc868b65340b6ebd1a64c61913ea8924912f2816da25e0e2becf24c9952cbf66b9a0e47459a8d7d235fa0ace6d2c5725aa4eacb07ef05139d6599be976b05cbf69c685fafdf80e94b3182dd3e17282ba4d960b7368d3dcc505789b2cd9e6d35b1c6bbcc2bb29ac1fbf00a4eb31e8d36d1fc7d2952aad23c8ae6b81a15f3282a6cd0963ce8b6b7cf9df26374e56d6f96ef45b8e46b5c160349240b98afd67905500391aa977c5facf20a0391e56995aff5a5c2d03df6a511eb3a325a632a7b9161e408b9aed2390dd1fd7159e56b83f5e96c5e2c1e8c134e2cf9314e799c33a3fac931789e8ba529c5364a988e0f99c2b512e2f82d1d2d6ae49c2d944659b2f025857235adeb (by decide +kernel)))))))))))
    (s 100 (s 118 (s 121 (k 8 7 11 0xbb60f6482f5c5f95de4cfe526f21948e44f6b6504868bb3044b2b318d6f35bbd4d2199d16bd5ba20a64232e667cade6b77206771be44e67d96c311a27c5fc983d082f544b57cba035a1311b9529538a8235d9665873 (by decide +kernel))
    (s 125 (k 8 8 13 0x4a4bbe1c5957e65e6e1fc173a1a387f87acd3aa5df0684c5436d37e2d93737886b42f33e0994b97a12cb118678f0cf1f159730b64aa5e88614351bd4ba11e9861cccb54c2f5e27962bcae155343c19aa1e348adcdcdc232c8635c2bd0d7e5a195ba79606bcd6b058a94ca529b33c50a6cbf7c0a1b8d8bcd740d371a13dac946f39ba1e93992af32f01bb5d95e7298e191a5ae5284ebf7cb17b2b51e96be561bab0da1a134e6237c8add6dd4b9ed12b8f0ba52c96ddadc2d6ca21e9866b45827426342598ed2346024eb0589dd4cf30843ae5284d1ee58e7504caca233a1ae8655a2190e607156117e2a11c785a3a317144a85578305b17e648635a8d714109ed78a55913 (by decide +kernel))
    (k 8 9 15 0x755aa39658e1b582f32db6a54c3f1f965992c1a783d7d05acd50999fa30cb66ef6cf8cc6192acb259667d7ba639abd5cd74be790c560a8739a0c332c6b2533fc7a46b61c7e676feef5ce480ce688d2ed4c86b6125c2dab65c6d725a13f48337f5f418196b5bd6434869d6c7153a5e6934c45e5b56b81ab4c3f1fa56ff38ae13295665e8c97ce2a937cb9bee8d33912fc6630c956eb67b66ca16d7feeb19da48504e6858ab08bcd5085cf0b752accb1ad720b4999d7b52c99785bab88bc4b752adeb5188d6a32349569ec98be096bf1bad2a1a4c39c69e966708875b5468cc6a65c9e64aac762ba147758ad043cb3859295665e2bade3d08abab159bf5449c634f548f43f18d729aaeacc1a59e2c69a284f6f44c7a9c22abad124dcb387950d665dae9302cc12d6692a1afc6f59130daa7e0db2fe70da5435ed3034b3d5cd66b14c3526e9d3c8113c0ed9ea0aaab8488649d684ccb1ac4688d92dd480dec9d3d92432c8d765b2901a518a46f2accb44c94f0ab5b2b288c68aba1aac2cca48f74c121a65444fc6f5873 (by decide +kernel))))
    (s 119 (k 8 9 17 0x46baadeea55a96237126ac300559aad684c545bd5f8952d1277b1ea912473556e2c61a9665da4285b4ef53d860cd2bd4910d509cad53d2d97a9e2108462eaba52c9d73ac5395cafc3f56c92bc69f670224eb2cc779ac1c3f56134068a4abc1964eb61a936c8f12690d8f3db954b81bb2ca8d4d66bea20a3aafd35786d752af0644d1480b0b80c248755b647840eb4266598d33c890a77a13f18a8b2af548333585b4acdfaba52c9d6c35266bd46a43aaccb5491d81134ac6b354bca819094bca8182ceafbcadf295186401560c426c9c38df290408e86f61ae60a94ef618f35266abc356ac55568f31aeab85d56b13f64029c8e35a1332dd7015eeb0424143dea6a28f360406b0191391a6536ad794d565cb3e53b5db8aa3ce52c32accb5dbe37c9d763d5367c96f96ee0c949b721cad6193055932cdb957972cb94aa8d5136675ecab902c79b02accb15fa22fe334a2d22fe31502b2e460394c122ccfd46aabb30861401aa7930cb8cc8c2a1a4760c59135481d368b129fa85301a271a618334ac8699ed96a16ed9f1e56d90a3006707756a02cb68b701b97b970be321aa72f95b57996475481635a8d96002c1316f5983e90d5570b235adeb11b2b64fe754a9c5bb6d53da9eb4566ef484d8b46af45ebc4a9695c2d95bd5db22cfeb26795ea65284d4e4994a1353e56b4c972729b3e516eb5fe996abacc8a04acfc296c9cbf960793945990d09b1749aae8aacd080a2b735a6ca9b46baacb8f955be65c91d9665893 (by decide +kernel))
    (s 121 (s 99 (k 8 7 10 0x39687646b15a8a8a35d17ca344cd1456af2e0d69cda986432ecc884ce4ca489d2419d3365ac793369a9f173985a5deaadfb231ac5586c92388d914315a35c1685865cf456af47c972f8de992edff7933bcd1e60c8e6d1f55ce68102e6359d3d56486d7ae06a91e3abd7cb030c933cb8acf3f7856797017d025a3d8aab251e705a6da3eaf9079abfcb0a1ac4b (by decide +kernel))
    (s 94 (k 8 8 14 0x1994bd952f2eee35aecd966b5c4b7ba6eea983d2b5aa2e168b7acd65b9d2459d57ab8352b11bd4e92dcc46b10b3fae46b67cf97fbe08c069d24b6a2e6cb47ac8225bd723cad738494a5e57f367737884e94a5f66cff3c4e3474ccbc4f81382d1ad113ad311a276a167ca95fce0af35ea87397abdaaca185349bd36840fc623e5444ee249ea68f04c6b45291926b46acb9f65c49711b7ce28279c886afeb5cab7cbe8a969b0944b2e72331ddf5b894eb5a9c7ca64f324ae5327896c5aa6cb2da35416b2267b6fb88de2f32dde46f1e95d1769b2e7267d9f4519267359cdf2abe732dfeb79a602b992d373027315d5659fadb98cd8117c122d5924982423166c5833 (by decide +kernel))
    (k 8 9 15 0xa953e0f15abcd53b79104b45cf2e25f64ab44a46278550f4bc21a6d6db278512b502aa42ef65832382e3322b3398e74780dabd298f04b041abc4b060b8ad56a5c16a990bcc1c4d56237eb444e4c91bd715e56cb4131912b245d96b735a6c923b242b05ea09ad059bcd65a2cf94c65cce6b9e3c2511fd79970bb419c7b86eeb4f3245d3271413ccb85a62ce16ad1ef6a238aa0da1c165cf93d9da2ada6dc495ed28c9b8faca992d772da2414c4f89100bd7c95e643254bc944b0511c1755ee45bfd22a5e49aa11c16a90a54f96bcc155f2e2c9295bd67971949cc73e5f38833daaa7e829833223734a12e2b62f33478652b2b3cd9311967b72f458b319660819beda3c16a569962f930b76f4ace6d974aa2d76a862e598ad1e5920958a9660b62db9d576ad5f52f5ea687391af0569421e3908724ce682e22ff52181796ab45c18f5daa5772617b3ecb0e9d0e09ea6cfd4a56f341b9d188c94755973e5e583f6be50679932d176239598e4635f2cb7a3f32e12bca0cf1f34c4658644e4a3598f9681135da8a1983ed447436e6b4f9605083c86ce499daa772da14c98238268a0d0d698b3c4b2c1c6a84b3655dac5c29112bb26e7397ae493a0908c59d564bc79e78f32f9495d982bde645982c29ed679cabe382cc1650536b31c8d6b (by decide +kernel))))
    (s 123 (k 8 9 15 0x5ce1c069376a32c36a2a773e4b0da2dc99a8d50d5a561b508595a448213cc91e0969b731da5928f8f16b4542705d96296f422d3167e963d1509fd73344928034a94f7a783f1e9dd4f23c0ad92337a869e8e56ab7e5bc5f532b8c87c9b0ef12118b3c9e459dd709c2a6f0942c94ab32d5742a9b774e8f15ab9664b48e056df06f13532a6e6ab4cea12ba84e8da859a5755e2e0d45cfa3f192a103365cce56a771235da3a392c869653b92c96d43cf54ab4b32dd295e920c6a78ad5a5a5709d3dae892e56d01efe9d2ccb14b9c8257ace9264f481fabdee191ad6d84b8baccad92f6b4c8a52b71c9384e9dab52a1b8aa85dd64a879295665ae52baaf0635d674fabb7d915230515b295ee93115e8c954b8ab5e9cd945743563ceeaabc18ab5e69c0692a2512c064a438fc1458f361a2880d1a2d13aa4782c4a8556797027c3c792e1643052015e8d09f2416e2fd49eab8d718bb726236c77e256b27ce4ce2d26e16ea25a6d1a591560334f25ce25aa82dd1957836dafb432035cd3301a3bf76031a9f1799c05942785e67038de2427179650b85625d16ebc9a271c5e13740300b54ff3c32d0c86958d72395a4782f3ee7162b63d821132997a78b179a5288705e36a6e6b4e13852b58b5c8de65ae46adb95256c91a94996b91bd2b966b91a3da67aa8ded495db32a4ca136e755dafa74b64992e52b14b77f1b168b9debb0d36b9e2972267e90c896f4d09fd6690382d4ae170f2a554ac6bb503e2f348f721fa552958d6c3f48901cd3998bc4ba2d09c8deb (by decide +kernel))
    (s 125 (s 120 (k 8 8 11 0x2128a560a5095178aaba1eb44182f120b45bd795c56b9d3e2a973115a24ca14af52e3ca1d5783b8eeb04e746b69d18d305b15eca2b51af9a1c57f4d960588d13a10d22a0b1af3397950225479a892562ce52a5fd3559974b45193bd4b88cc68d66364b97a8f0ebf51e41609d010d743558bf16b90980a2588d546b7ad876b72ac80f89b213967478bd7d0ecb8c6bc1c235e524d8c915a6db9fa384feba2f15a92942d94684b51a13 (by decide +kernel))
    (s 126 (k 8 7 12 0x325c0de636a8cf94bd6c351bd7de4299ab0d09b6dbcf112b26819f5cc99958d779bcd13e26da4ccad868b67a1301b292f1f94358255cd60b61a5769d39ae882e5345e1a2e3ccc6d530ccb754db643598d93e39265ccc4ecaa5c795582c3e1a6783058d743652bfbab7334a16004e8ba3c5a0e06b42783 (by decide +kernel))
    (s 135 (k 8 8 13 0xa370f1796d4689e51a44b068d16c345c225da0504b5acb6c082dbdc32b578ac14c8ef52ef37c50d860b048b4b05a9331b17c1ed4e4695761435aec6b10d6f8f018db2e013bbcd4e0b3a2d94495be12d684c4719009df0ea5e2f0504a98c6eeec96af4219a2a573a4ee27c2e4b84ad49ad6636cbd1e6b4006b49dc4e591a61608509684f470abccbd924216168b452b11b0e144e08b7a2d42135ce9e8167c508295a2588d6b7acd56f6db444ab5cadbcd1651db25aebf62384bb791a5c32cd62b8b2f9b543c2e96ebec5f92e1d9a4d422388a1a565939bb5b1712c6b (by decide +kernel))
    (k 8 9 14 0x1295a04ef4bc8bbf57ccd52fc1c598d1aa2505cf96f528f452b16755825df98cbbdc152ee4ecc0aabdcc1764e8094635b24abfc783d5ad69360f093af72a06b6489fd9aeeac11c16c3a18ed721b04914bf1297d17165c0115ecd2a5d06b1da4c4bd56930460896c36daa2f800b305c5ad6f59e568b227a8cf6997d511d5df37db479ad5ac11a43f07c5a6d42a245465cf325912c0684e125de86b1c06ea07c4ad64dd92400f834576600a516e340eb4996aa2e99f166b788d681d46f9b2e1b3cc6d003a777503f17831e72b40e5953977c674bc58d6859aa128f2e36d2600e56d1f79be7f36e9872e78cf570e5de9498034e6192618d8da4fb23e853a2f8b11cad76f479ab1ddbad68b6bff6ce2f4c51ba81e77df33c8cdbcc4b14d6be2dd54e5cf0b32eb2f36ab3ce65c6896034a7acd52f8688d985006d5f0a53d715e56636e99355c8f4435eaf32c11e32a907955d0f06c34f2942caacf265b29374bf32ca95e0e870368f0094f58d6caec3662b28571675584dc014068b32c13a43e0028574306062d07660ba0ca0829bd6b5ea85206e50b307a164315361313bf162680960325709de0f1235b7423044b2b80d190dc6fc42487801af07892602f7713e39822deefea925facd6c0c116e3415f73b2608900e8b35d035cd4182e060a15ad684f6b (by decide +kernel)))))
    (s 127 (k 8 9 15 0x5b48053a92579aa58e14de9fa70e4ccd254c7d563a73755a24a130a65926675f646fe7587abcf6ad669a6f692acd26bf44d5685b0dab34fab1ce84bec8043fb3859972b4ef319ac2a170acabf196d353c89ed5a2bc8af2b5cd5f14b9abd18af2b2a62c06a2d7d56597075ad6a999afdfebf52610f13579d71b4bbd264beb3a35c489755b56c34afd2c7a1256965091cdb98095b841b508559961b6d509e1e4a3b4e8c6259252b9516f42157e3c49de8b57193a552e6022bcbc95722cca98b05a672a5ad2bd19ed6a6825d499fab154264ba933f5739a084e49973d4f5e84c184d6aeae542cef52132b75d4e0e8819d566aeae3d9aa606b7742c1f56d99ce8ead524342775d292a132ef6935aafca800cd5085de06f9228bbe3325038ab08ad39a16994c933cb7db5fa86fb6bf5d2133a74362fbe4d1deea57fa05cf0bc5550ad144d98ab43553bd86559968954e742172e70be485fd22ce7285cb9c13c1391266fa0cf4a5588d43ca9b38599675f8f522a7b48be15e5b0d2c85704c59929735cc9f792bd9d7552bc1894f17d825d56ea5931d52a446997e5aac5742a19d6958d7891a264a5abbdb29b26f426767ebcb92d36dd7d91bccb3af391aba0ce5662325ccaf2b6f85c6e6b465e173993c2819cad9419b9f19266992ef679d7260d7295a6ad2b65a19f3f42d2a8f2e214a61fd7158964ac00f1bf160b6a2adeb (by decide +kernel))
    (s 131 (k 8 9 14 0x539970c35aa380d44cb7167d719457105d06075e64ab0684cb304034e9b5735c2823906d6187a5d2f69d0d2b0db05c163b57d6ebc4858eb594d26d02cb0d099d61b40211288d3b8a6c680f8b256055e0c558e1b45990de2f9463b650f63a133ae1139560fc6b96386d826eaea2ce4b4beb0db6372bb0cebf4e112e103209c283369ba99e6cdd4cf6af0695f974be78a4e858633535064b32c8371678109ba697ab2a2de634d3e5c56692511a8d0055e966923853a4eb25e2277165d08d099974be7c5f6ba5c2985acf30b2cfef3cad0b3cc9560cb2eb440d33ad09f8e9459e7c6484150ec692ad4560e32744a9dfcb07a599695e8c33450be16b6c995d6737ca8257e95bcf2b5e39c83b7faf80ae8695c13acb6573ade09d5a9732d96ed76c8b375b45cd964634445665f970a0c92fb5ce6a50d9dc77c4e41688d2b8274325065d7835bc45465a13c1e2ea9a50fd58e735cadf3c87ab432cf9f418665eaa17a542e6bbb26d7b56661b4cb74a17d1f8dd4cff3f5686959d635d2509e9a4ef0c9f55a5809cb6f978a43e2e7241c62b17b1ec108b4c59d9f64acfac7a25ca14af3fa9d6459c9715964127dd9ffd48fbe7f5316496c361a2755aa4eef5cf9fd4db317ed65f59ba62e59e978b64e4d730ce96db74aebcced577d2a2c0213fadeb (by decide +kernel))
    (s 120 (k 8 8 15 0x4660f3c89769a1c512b8abe2b064a5465a3d95c742ab8a62d969687a5be4a8d54a818d3b9add7eb95cd70273bed8ede665ef34e855d5ecb97d5e5b4eb52cd6b2a773a526e543b1d9ada398fe66b6a9cd4bbe4aac7e9c72d94e93bb50b33c8b7c5205dd75cd86eabc2dae59644f5e467030c465905a0b62b619d749c157d2e96a9ebfead3f78174981b0dabf2d95538324d02a32b2b5755b17a40b4efddacc1014e2bd1e25cf01a1424b1ee5c16a953e32c74eef36affa0a62588c92c7b56f59e5c45fa902e72c36098b3449528246cc069d3aad5556865961b83aef2072a49b64072aebd99c2d3007d0c96d901d8ad20455b0dc69ac53f371e0c6b (by decide +kernel))
    (k 8 9 14 0x113cdcf6a9741a9b951a6a6cee98bf2fb2c782c37afb255e7249b88c5f2b520b1ac16a96fa34b99268796a46bd075e0dc1e574954b0d4fc027c4e5fa1d7cb3ae9363d61f9ed5d2a71aa16b1e6cc6b32e96fb92af24fca75c197331d2a7713aae774a601acd6d5e929be700dfd5b339ced755daf97e978026dd31614cd4b6e56962914b733027c19aa2a2b7311b174a8be5ea81705d56abd53ac6ba1a4decd965b6e342af2a9ed3c5b876e68a95d77931a380e9566bb57e5f671355fd3d71b4bbce75bce649e0c12afe781557aaab14ceb1ad8655e25527507aa6c825d168964eb65be6c454c34dba9122adf1f4bd5a67c6d743dc85ed42c0516aeab5ce0f1257f5219e8ac5f260675f9645d76f7df8973c4037c98b32cd6f8631db45436b45822af47a9300f95ac13167a9aadd4cbed1e5845675e6d2bf6b063582c1e4a271a82e2cdb68514f12c4ed7ccb733a755bd6b5dedaa5704aaf44b1e4b60b52f12e7f8a186441ae73c0336af5e1576afcbb3e8b2dff83707392aec4d58d62b3463bf744b16b982deb35bbef644725e0d3660c960b8823af18b2da2de16883ae46e0d6bdac26ce468a9c14a702d68cc7caa92aefdf53c58d6cbb97efe58a7478b0435e0d15bbaf18b49a85f46ad5e5bd6e46b61956e3 (by decide +kernel))))))))))
    (s 118 (s 119 (k 8 9 18 0x10aa722051f237c26c88837cd6148e66abb66f1ae35f570aa7952ae54898f329ae4ca53ce7c6cbc793e7367a832d954113c6f58367a8126eb67f8f3e154093bad4b0cbe7ef0c8d39ad83deea0445b647837aaa022d0b757bd4bc2c46b9e3c93c76d9e3dc68cb7bc12f79108be503e51959f9902e1893b4ed7cd7e0def40733ed3c3949100db9f966b37e4f5ed64ce72f78d19f692e42c5624ecbe5cbd668d2654f263d665da786a395c9a347ac89cd70ea4cacb8551864983791113bac52678de291493350e9f39137ac86937222822f0b21aa4b6a969953e123e37adb207b3f0909cad7be1cbc5653358d3c1ddf4ebc6e95a6189f31ef2b46b1553d08f5a8dd4f83dc68d4fb8f76511baa10d6a4cd4f8bc151aeab2cb05e623dcf9a963b4d8a4f5e23484ecb32f97944675cb34320d7ba0274bccd4686baf239e2e942e259d2539ad1c5b3507996d916ee903996f58f301a0c1ebc52cc918242614d52a45b4cb1da2495e2c03d643dac06a9e5347b81ca68f70a30b2ccb24d571eec1ebe4d9192132adb264079556e6561d9bcc807e3e51eec303af8cab0532212b44f74901ae6be561e16ca35298e6949bd970ee9018f3f56c8d395e3c03d643dac89c8fd24c50236724764ad6c9227b580df2e1c96f7aed16425055fe525aed26f75917caa72a2202cd0cd7a1e7ca43dae47caa7e593ed7099cbd00f6b8624dab (by decide +kernel))
    (s 121 (k 8 9 15 0x314241f3964931421381bd41993c799131ad1408c9e1475127af1c5789d722053524463f8c46cadb58ef4f4d3223bad4b753af295dba973f0d86d4e5285f66562b41c2ca5828dd4e9f2e646becc530da9dcd4e4278b1bd0b051bd808d06973688bf2b15a0e6b050ef97af15e73904bd6640a0b6ed47671065449644c6b81addc13655ce160b4b61dd64325f2f3b292db0cdc2ae85eaa77108086536150be4a1c86ecc6b257a23a02489c112dea2b39b412bb921225a1eab44e594190c6bcac54bbf0152ee2bc365a2e89fa8d3b305138644ea5f6417190f2b61a3cb079f099a8d3eefb768fb5999921635a1331c240f67babb74686f5e3c448db8528b2c8121cf947e2a7baa1394a1e9941e560147297c88d33952a84d0729aa93d087cecb32e525982c46b427991bc946909bed2241bb3258a84890614e538e3422b821a4264cf6b441125e65e8365a3bb2142208712cac6b79addc8177a2444f95b0f97960b3e14dd5418d684cc7234c83959e792431511ee5e8a3cbdca822d06090495750737c8abc07670943896566339a208ef58aa0767103b7c9644c6b7cd129fe5c7041f24182a8cbc4b319e489b0dab (by decide +kernel))
    (s 123 (s 97 (k 8 7 11 0x729942bd0a9f347e3c56bdb23c74e910e8716835ca1c5243c554ae74775e2f8e43b38593a1ed971a36af56c8d3b4f9f4b21f16358ab569e091deb61ca4f9e916457a76a5af149b92c8d124de469c478a7928fcd48e2f4035a13 (by decide +kernel))
    (s 125 (k 8 8 12 0x8982641f4346861eb0743a61bf25c41f25b240755e289f8a220b8af06a340265959699c0c18f31593d97062329b438f2da3de4bcca1e5b40783d1a0f968f85ebc7c9a2267b9c487446321be73189f28b767c92af8bd311ad971e3d19971689c6fc460a6ed382670a5df0b92c869a729030cdbeca68f168d730546592a1e401d1c17831acd327ccd32267008cf241a86b31da97779b5de8b85c2ca9eb61e28d53d0ed23ca5dcb4715e3eb43f512c06dd68c464a4b55c284237a82cd2542517a3032cc072dd337d2c1dc76b4342df6a139c6bc347a0f4635aa4944a0847aa3596507d68cf9a13 (by decide +kernel))
    (k 8 9 14 0x10ba90d9585d61b68e24c30b34c9e8bf75acc7097ae224f050b933074f40d5828926665dae0151570bccf85b4f9259a707a58a94da1c5b28f72125e0418a6e69541e7c36629a3e16ca7c66e5357bd0cc6b5f8f46aa2c33b65c36772e36ee6342f3335846b708c64305b63f34c237bdbf84b3ecc5630588db207c0630947a35560534a9c5052431541b576a0c71d3d582a079ee468e342ec7bfddc8a19469a42321c3a42354990d2cf1f244cc476a4350b64bd701a8f46a9d18bf52f8b63bb5e292c02331b54a36aeeb25c3d3698e6699e946983a590db344a5fb315042395af451e8ccb4ca64c6d974b8f09d38d97126e66342c1222cbc3898f39a65cb6535fe10c869da50fb488df6b53d2c87ea88d30490f1dcf578bd7121e6fb49843a26e3504108dbaf83cd2e10e6b04f9a780a2e1235cd327e021ee5ab8d20b71e8fc635ae53bdab656b04cfa109b9669055bdabdbf8022584631e60e111c1c223b5635ba4c0327e97691391d54835635824761dae84277582a423541893c87a0cbf51ae61132791c4fa59a4411c6b34ab013191d864b4ceb5f8deb (by decide +kernel))))
    (s 125 (s 126 (k 8 7 11 0x1892533f4457aba7651392e8e2bc576f79a1b26819755e0c9262d599cacaf33954a614e14c61c79be6957981cc3270f65d0d076acdf73141a51199d5aa696ab9963cdf2079f22beaa0e0a863588dc239e5b708c79b4b3bdf0e5cf2acb258be1680908f7235bd6c351b19d38d756e3728a6c120b2c29be40fb931d2d974371a5decf7a61a13 (by decide +kernel))
    (s 135 (k 8 9 14 0x18a0a0ad4d082bf5faa8635ba8f75cadfa35ca93423d72c5eb4d4d921b509a342d39d2be4970635ee4c8560797b0df2b592e5752f6b5cb1a1621385721306f05a00af5b0e1498b5ca4cf26213afdf2c5ecaf7ad6f93be83d30e17bdd6cbd0dd5d337971c705b0dec957818d186fd7a34269cc47093bd8ebc822daadcb699655c558eeb5ab24af381b264fc105965490988e56964c6a53a085c465b48609320b31ad5e8dd6c5ef903d951017b40b45c584c2c9042a1db6e15bb805ae1a85b2747c921d7ec6b41f2ced520d7e2968075f1ca6c372adec0546bca6e381a2d8bde836b570a876a2906bd18abd3530a531b64d569d19635a8c06a978669c76ba5c7a7a0237da4c4e39e75bed32260d684f0b9496d6389de9d2b9ce6196a635c0e969619a0c463fdde18b5865ab8d7a321efb0972fda7334eb6a1a51ca56fdbe948f7d9fa60a37c3382c95cf2c8b774cdf41cb11fa89e0bc66f74ef7818d684c4bdca9f473a5bcd27547426f9c117d2a0e14ef2da83a5a1ad63cf73048785825af1a11982db3404b426238ce5f822f4da3b7000d078e388c6fb9d8d4a157e08b9cbf09d9a93bcc335af73b98adf345f5c2b4a5d0684f470b8a87ce703509dbe542ad6a4d5743b7c7574735b535555cbe29a082a19673be29964c12426359f3 (by decide +kernel))
    (k 8 9 16 0x10d1e137c28d738786f25aa430f659a68859d56abe0dbc0b5e817851a66c9d9a65b2a7018b352e96124dfa55005c27c603c54b950dbbcdd1ca70fe14765d0cd28d1e6cd1c2bfeab7440745d7347ce8e16a37aca6a803d9e997ac2f193de8a6c9e0117acd98528b8c9f314c8348666b4a68d60306d3e51fc59a765e0d09e2e9d1de586692c91d063586d61aaeaa33bc690645e2adec31442f32cba56f62fa0eb22f3399c29af150f45b01ad49b64821ee941a244799ee292197505be6cf61eaa035b872608d79d565943e367b0d540e875e61b5850d0dbc40341916a588d99a8701be69446f941d97436575bc59240a8688bc842d2035e16795bd56a95732608debc4886b1cbf478a871a5a527aaf9d1d566b195e65fa36c8f70a3e569bbcd615168352cb3b9c0386d2db95d97433e60f283193e7a3e2273c585eb59e3a3898b30743d5d7ab8c1774a17a26b074f45de68635da4efc51aa115e268a820cd58645a1332f54021c26cdea36e90f01031ac146fc2eb5a8d1bda9722415c982ceab951236eca27ade14d947be0cb6e2a1c8b7679903a1dd227ad62cd4b1543a901aaf1711ae15bd4982a5c208d3aae0b0dabccc6e2b4a591665faa22ac4f1c580e870913b113672a4cf2a2fb5a006b051a762d6f5e31913d043438ca04ae8d1741d2e3d1c567971a712c78bbd029a2707eb1455f8ca0acd93311c66811203af7307d5d54a7358b4586d718d384950bd5a2d1a0c6bdcad39c6b92dd39db8894d745c1684f6b (by decide +kernel))))
    (s 127 (k 8 9 13 0x12e1f2b4c66aa5babaaf3218add613ae1e65bae1e55a363615d99d663f1cadb595a51fb52a7dce56b7342d724c43a1006c97a4ad43d6829c64683dd0b9d6037cb0ae899996693ef97c5e2a7c323054832536f846454616bf1e8e56f1e96cbe29b712dabae44ff2df6a1e0b6445a85e8d0998fd6e15e707394270dd4abf5a87b3792d063baf17ca81512d97f23be729942f409663f1ba7af1e364cbb6469e164a9b6c939c91af8cc78d9fabe78d321b654b9a9a499d578cdee91e684f46658d66933dad6390e0a4f15d18527bd3c52552f2fb55ac5587e3c52662348e358a8d2d356f5c22b85c9e236eb4ca2dbac0ed9bac2c97c886d0f27678a2cdebc7958ae274785396ae4f94b0425d7c3c4b0bbcab6ca665234f0b35ba749df85a97aa82e9d2f58590c942974990af85a671395ad4d7a332c8b (by decide +kernel))
    (k 8 9 14 0x22708e692d5ee73486c3f5420184b598c970f0da8431ba90dd4cf6a85ba90fc7e5d2a138f892ac1a05b4f941072489c1ce66f30bdf127ce82d769a16a2dee846893ae1fbeebd91f342665c2a1ed74f4125e08708ceb5f8f46b95cf0ce6a104f6c9e6075fb059a4e6b93e66305a2ed992e726109c32abacd22a2cf2e85e7121b029b259a56b31f8e97af25c2ef26314f1ed93125e021eab33afc6099529f54d7336a887a332c6b0da195bd1284c4704ea3527b6d93d099ed7e49785adcb33da89f52c30cee7486b61c59cd14b571488e6b65f2bacd69d0c72590e145325a12d62f825af460c9e471bd69ab7af1a0f44ab7ca50fb5ca509c3d1c2f1f0b25e2b782824fdaf964f4270f473582de3e49090bc721ca509c72ad1dd6e9d39033f8fc50f2ce8d09fa74eb5e1789d721a75fcb6ac8b (by decide +kernel)))))))
    (s 119 (s 120 (s 97 (k 8 7 11 0x1293e2f085a78f23a5f39e5219337e609421de2a7c1ad0b354220035da7559f2daf11b2b4ab65c23bd7f5d2a53f39488cdd29ce489445491199f57393aef4441e6034e8db4db9312f50f592d0044c8605aa8d1d7d48275eeb4a2da65c00b3f2f33435880591deb2da04d5ca43148d644f32473a426c3 (by decide +kernel))
    (k 8 9 15 0x5289ef275eac5082a7f4418fe904dadb2ca8061340ec567ba9564cc1e6d2e1f23be16e58616c98a36ae1325a54ac7b2d79e25e681d0b44fd707aaaf36a6da64034c94b845bdd11361a2bc0ae6b0df8667698240e2ce922b63f01996c3f2d2bbca82a426c89693342d46f5e3c2005ce488c3551afaa04c30fa5c27b25350b7e64b47857816cbd7b0ecbecc5766cf42d46f5ea9220f32005b2a97227930c0665c267eac205aa4cf667d5ea965080629852200ec80b219a950b243f3c88c34ac6b94a5148cf5da67d96b933c99b6d63f86658594962ac382ad96491eec0ab32c070b4db972c7b3414e1e193136ba9b74200e4bc2ef9eeb6010df3eef6b91eef98ee03cbaa6a5ba93332d46881c15fba265c060494d53f4220829c65d39c5e55fc3e80b218aad7a4c5ff5ca786c34adeb75c3d946aab8f7d1ac324d5766068a9f3582cd0b77ad11a4278b48e8d724a6b948b761913c2d728d56b95561a96ea2dccb94b2d736592d73c7b016644dd45bbd68fde4109f0c183c268d7892007b07ac541205c28d644c54c8c109d9603ddaa41ee21523599e88f7b9e8f7ba11de46835913c1badf395dbd50ab0c2f8716889d4faa458ef5ae5e88ec08980d2b7553d14270c1e25559266ff503f0d55af606a0782ccb1e6a933d083592448c80715fac540b2cb248634c37ad4723 (by decide +kernel)))
    (s 95 (k 8 9 15 0x5ad8cb77548842e8992d5bec81b5f91cef24dd7e28fab9ae963345ca9a4a5ead17aa3ac79c367a1ff44375a400fa42baa83a53aa6765b0d124761abf449054606e13dcf830fcb4ae724413a8d03d560914c0d9ae97aba561a930da35c1407b95165d56e9a2e899af5487ab6795761f9689abc522c1a3a9578322665c2f52a5fb957874ac90b02eef0accc86091491361a563588da49321e1a8d978e075a5501c751c97d9b3fea3205fa47b99193f584d02c06eb60326a9a9f391a3a739266a364d5ff4b5997ea3529b1be435dcd98434adeb31a9de11662b75ba49215ba9df093beaba57222cb345aaf8146a59975b4cf03c2c160c898f301aa7ba9df546354b32eb37444c46036af54e1ccb0587019644c6b659491732d2943256b7ae4729948b3abe92a358f2a7b94188d7559d384ea54f25f24aaeb04b04afcb44d65486cc2695344ee48ec12b7e708b71491d8256c591322e3245e7d6498f580d4a4de3ce521ed74905dbb2440b352c26b140d5e28fcb87efe48002debe1baf9ec94a6ea2701b5f9460c3e4f4a3aa6a5ce6ef5a4a9cf0fb3c2cb36665893 (by decide +kernel))
    (s 125 (s 99 (k 8 8 13 0xb5a45b7e650b15dbdb9c5f5b0151bdcbf285e25e276f6c853c6f9e1a266f0a59664d972f1dbb78d3f51a10d0b451227d563b7a8808f07bea2329bd7885117f5c2f678767b0c0619e3c3325740315038def465a6de2fbe14280361c351a254f0a9fc6eb95ca340353bad9665c337c640e43dac76b378cc711529cd6734bbed10c54bbb0f8624c332953cdf09e2ef20332d11da35eca6b87c053dad6b (by decide +kernel))
    (k 8 9 15 0x2ad0be0842ad1acb69f0ef1503c6b470a1295ca4e9568812f6b2a65039df55cd80b04945b44996d51897c316755fad5e21972fe3893bc892af11e9abc401fc95ad79aa4f9b07675929b37f84a51c640eb4bc3e3244bdad945729d71d52b46a911e6a3755e093e1c2558b352e94ea12c384e03a3e63deb6e1c6b0da879ae1b60b857e9bae6b65891866ac5d08f98f775c3bab10eb11d8dbcd13358e754d6e3756cb618d6a4e95c820e8d4f9af166d1781bd5359a8f355218d755bad6d92653e6bcaaf33880f92b5de60f61c2b487c60b85682b3e63ced241b2b7af3bc828936188d4b32c5510a65993cb214ea99ad7a028962cf6f09af5c485bf0c86c1156c96481f6795253649b306586c0cd7352ccbc5a470a3e407d016d64923b0e1a579903c922403758eec9aae0353ccb756a1244859a395f0d46ca15d2f010a9ea74502616599719f1bc405c2a57c4a962403dadd5a8d9602cdb395f0c498ed4552e13178970c1db2002b53ccb2da0b0525994de0a278b7321e74b52ba905fc372b89614f6b5adeb0c9ed9263e162bc7816d6cb294124cd3e026f0e99b77b480df3f299f44661563cee99a592e366bdad186e2c66f19b0fdd26bf18d3d536f25b7f2e177ae65e30582e190d55f6d71b6a93366ea891ade9aa8f77bf5480d665ca711ee64c142d84176580e52f5dd39481834342aca11a65435996e92a1ee08d60782f069b40e8a203e0ccf16f1fb79578104438417ad8695913 (by decide +kernel)))
    (s 80 (k 8 9 15 0xacd2aa413e59112b1af66f1d9365c9f391a64f90d753ecd9e9cccb0396d9251ca6b6ed729f2e19112b7adb6e0e39129795462cef2a21e1c97397ae129abc52f59134ac8b49a14f781ecf2608d11ac5e575b42a72c7a56a903d9665aaaab1773757a80a29f16a3406a11865cf8624e1397ab36a149b8def515e8d8a29f9224e7247d2d5110d7048b56b80daaf939445bd6fcca9ce57b8970c88dabf80931acd65681d063445a172b054911a44019cd8a51a2a9f92fdc0133126f5fd6191200d03a9e728412ec5d9196997bc485df870e0226c39ac52006f9ca108b63e162b2e72edc582358909c3d7aa46f2202e89aa508ccc06caa139af2becd9ec7f3ef2a0499aee5080aabd561e5a106b32e5244079a8de45ddd2bb2daeb34b543592d45dbec8a9a108b22775d646f2cbd7395ef3942f08d3d21ad0b2c8ffd4fc97e6f7fd70aa90097d53660df0aed7ee64c495c2f051bd7cb49aa11322c0b11b2aa314bd196abc3959491697597ac89b0f0b (by decide +kernel))
    (k 8 8 13 0x66654f9e5f3933ecb7cce468cb51ca489851f367890880681c6f22948939afd214e39b64cf660df29f3cd766acdc166b1beab749152d9416bc11f570aa7c495608de4444c79de61207ecc326bcfb2ccbbc913bcf8f3e1488358245956c32dab794d7214d5e656a3448bc2e5ea7f2fc7092dbc753c965b58fb28cf9f97c05199709f1bd6eaf424836aa2b46f267f06188e15afa0ac49b266b15e59ec3752bfc7e7ce488c74add4dba10cfb28551893bad4b04aabd6aa45cafa5eb4a7ca3cd9ba65ef4593c8b87c735a6529ef95a17bde4585311aa382a91fe0ab61bababaf8fcb7513a57d90ccd63c75ac31ad46aed5135850b6b0c8b42dd672c7f1a546406ad737d654e14cb6b0deb52f0b (by decide +kernel))))))
    (s 121 (s 120 (s 99 (k 8 7 12 0xac1ea91e31e86e5088e7c605368f05b9725f2ddf47a2c5a2f5c39cb1e4b7a6cb57bd32b1f4b54966af2261c64ab4571ef590d18bc831fcb549e6af219e6af82cf943266a97a75ccbd6432cca90e872344a82b151dc54a9d176a53786f97e13342c6b (by decide +kernel))
    (s 94 (k 8 9 18 0x2cd1ec564b49cce609ad0598289c146b9cc575582df7e2ccd1764135f22580e476a99263538bd56af55e1dac8c6b556ad89aa828b79115a2cdf88769666b6e75c2bfd933285e67ebde64e94d2b11a6dabd5786d9e2918d75981a94258d0135654dd681fa369339bcdb67fbd0cbd889bf7392715aaeac5623b4b27c89bf0d3302dabfaeb68b2af8db8ce5f2f596a75cbe7c5de66f8c828b3900301ac5c5759eee4df04c8b2c0f736c98b02c86336f3c3abbef592648d4be8b91a6494d0eaf87c59ed9ae0a64e532991433ca5711f56f9311580e534ce3c924c8522623ccc668b4ae3317896c5c17092c9780c5d92a5bba22cd8fddae5c315b178159623f9b17d240b21af39cea40b9cc65780588e938df97cbd71797cf8f7cd9e076202c87b903df35790c6b39bc78879aa79112b6ac8b (by decide +kernel))
    (k 8 9 13 0x17913f524dc4f7a11c0d11a4bb72a3bd10c14c947a1664018dbaa2feb82cf294d5fc95579ea81e0b11bf7971523c112315b15c5688f324cc4becd1faa0382c193a9e23486f5e5715ea44e7c0aeb9fbc8a32440354ae7eb0af45a56b9e1ca9d7223f795a2d1345c326653482f272d59cd23fa9f3114304f1ff401d345c1725f6795abeb22caf4be535b1421a4d5e6cae5c88274ad1a65cb914259ede6fe4ca2543d9a3937136ce0b5268db76a273e2feb9556f0c1595aad21cfe335c911935ce94652b228a7c5817898bc4f050582cc9b289228c1755f28945759d2feb0514a6ac56ab49bc7a5697cabc8ac0b0183478c89e3265e045625aa93723bd3124c11bd719202a0454eb3a5b5759128ee293260bcd7a4ac86897f5c1745b16734e82b474ad93178972b14239f2b357970548b7e654d94bb9f20eb9a6ebb4465dc86cbd7b2c1f52432e68c1e2b74ba609d9f8d1af05259f38e6298a25a438054e8b6c97046b24fbf0f8b5497089f9964b859e05951f160342f32018a131781d8a5992d33c10f2c55597349a934f98a78fa22e699e201e658be1ea977012399b47d51d732d4be499d0f16d171ec444c8b02c6b (by decide +kernel))))
    (s 95 (k 8 9 15 0xa4b1c56914664525288b76749166a5f65e68b0b904eb24c0417662c62d47d733406e334c937da0b26bacbb322fcbac957d2ecc81ae3223646b5bd7b97ee8255db8b14b44bb91797191617243d7b584d09ac3ecc9ec5e6648f354e572b63bad52dbe28da7ea8c36a6091656eccf2272243b289c89430c59a960a894a7552e5225ca4999b3b9ad5d78edc1bac98c5c0d5e28fcb058fac81e35bd7c39cca52994de3c8ae114aa937a7272b35202ba805d6d911e83aa6a5ca5ebead5621cf9e5f2a5394e2a4de9c98adfa84c9e45a1d4bc26298cb170affca52bf2de8532447a966cccbac9e48e2a27f2cad06f97cd1f24eb397f0de6a395c8c6b25a9c13c2837cfdfc04096c5ce49bca6cb8806469cc1ecf96838cf3766fd94efd90a6a5d4bc84729918970bb7472b4ad865369265cf8f971d6449cfb9bae7cfa99ed32e7cc4e538db9fd7c95615732ddb6ddf25338182d82e46b598cf255d2f064bacca89c56892b122a6c92027d2d8b2db444045268f2490c8b418aa03cc93d515a215a222d817c311a794ac8b1ac534939b2592e32690f365e2fa4caecf8a493267b7739b359862c462b6b24d122c07f570c6bac977ac80cc88b61e64f8ddd6be6768f9f584d4a26116b5913 (by decide +kernel))
    (s 125 (s 132 (k 8 8 11 0x4444268e13498f590d1305f268fe4d1e024b5503e56434d8534cbd5a4ad4d47ab496b9c17c5a0d150106cb825e2d0be532e4a8580c54e699344953a2e15471e240a959f00b1af944f24a0db6af395e9a38e532ef033211b6db509a45bb9a9534cb9d640be57af01c6435544953cc89254535482f590c6b853220deaf8f444e5cc9262838e0b619e4971885c65ab85fabacd5f27aad4c87c59e583d7d51ac92143445a0e3217d522bd60baa831ac4bc7e8f9a13 (by decide +kernel))
    (s 135 (k 8 8 13 0x45cff7b77e4a77e48969403e513c8ff5952745a2f97da1ee200e0894151797a0d940f0a07a2d369f74aa3dd99cda0055fd43a528d8389603e4a1e112d2a8bcac6b4da6b4c680e89c5134db75e8812ef44e376729bef8b646a9624232608d139e44b71e56c32594a90d982d05b95a2d5efb5827ca3a4d1ad59a2346cca994d039968b79629929262ff0f58644b11f2f0d5e61588d121af933b68b3e703e4b894f25c5eec8f65340ee3e993f6cffc9ca6ec52705ad64a2a9dd0f3e51db2791aea53785679614312dcb55a87f572097eae43e635bd213 (by decide +kernel))
    (k 8 9 16 0x1591be1309266278b3abd5347d7032a395658a38cc85711b0fce2ac3122e8b754a26d0a6add2b766cb47a50b352fd49b88c42b11a494beb80bb70a693499ab32a789a3f1295e6d138d13381d654fae1e52ac8298a93382f3287caa571a41bad506479896a3a1ca4001e888d11b0c46ad709aae6c12826ca3368f028ac161d66b8145ad4b8c81452a8d75910c321bd6d94129a3c570a71e4f19c7e6505168a399c6765e3957a1a6ae8912e524483a2cd9a27176fc78978f112a2d47736f90e8da2cd9c96adbe01eeb71aa1c0b326684f32edd0be672b0013509c7805af12991ef4cf168509384c4633436997c661b6072b24327770ce33e2e68020db27ce8b75c6e4963ad57e7ca9ec7c6623259bcb8db4068361a847cecb15cbd4b08847542f94028a99cad03e30b3c5a163b5c8fb4894b9555a35a1341cad3e6a332f1e51ad9227a22dd4b65f0f5a64687bd1196b58af1ed9b2e4545c2ad684e3247a1c7ca69be4bc5816f98bc952889072b55f0835b66cb91213a2c160f40d9738578b52bb93572f52d09435add9929922f1f4595c5f09120db3017be57250a32f562f5e416b58534594b395b2f1e8365da49e35d0dea325942f8f51b240351a2c21ae79092e8b4264cf6b (by decide +kernel))))
    (s 135 (k 8 9 15 0x9c98d7a118edf5acdd29cba482d6196578b588c29cad73a1f2b4284432e8403249063c4e4ac4e361d24972f71ad7e364c5fb9625bc46790140f90305dafb9f2dcb75a0765cbdc685be7aa29d5c6431ac96d2446eac782d5ac299ed63d6f7563dc7e35a60b04b7b16a4482989dd4172425ac99b655bc1e096f6205ac72dab585313bed251272425bc464ce09e2415883685311baeaad64cd698b394d1e055947c91a1857f02361a304ddf2f85f3a1385f389d86f9a62ed2a72425a6e4b6297454e098d685f2c1169e70cc17c36cfeeb67ff1e2c70a64b68bed41349ac75a62352d9458f4277505c7938a0a7490563d8e23d4dcedd5c7e335a3b4d973b857abe6e1d689c493e54efa95173bd4df37571c131ac865cd9583644be5561571562c560b11f2a51d4499bbaa56e586d62454bf939684404614e56b1307c92ddad89c2d608501d814d70b5f531da536c34531563c467b4cbc531e15d2d0a65e089316e36e749b9d15c54469b58ee32e7e375a4b9212d6274520f5f2a2e594d42c8753dcb109de9c9096fe54262cc99fd6eaa3509a6dd5a4a96420987e3440ec7a135484130c999e5814d4a759260bb5fca09b97ab7c39dbbbe407b92eee18685e3234e9be52b218d7c3 (by decide +kernel))
    (k 8 9 16 0x5dbe7ada0b4599337ca6d5e01c899928d36972cb05adde53d7a6440f371c5ca6f31c9aef237f5608d0f301829346b5dbadc16d7382d87c3d4b1fcfc4d5e197ae0097d963cd741ce7c12caa0d2992893978bd38af532a097667422496f98bd8fa5bd912ecb0a72a55d8f418af187e31180d5a2283eb8cf0c2be5f3aa42b52a90a12e0b72f96af4249053d6f94ad7afc6f4c32b4bcd562c2e6ab1fcfc311dd6a592db2bca8dee05c40394c9f47bab9e0a35a565cc158f47b8d16c51d5cfc48b4e9d33e554c061af1a9de4069113342f325c41e578b1f89d2cb4a32ed3236728496fab14d88ab6837abe2e5275c46ed7aaef2a588db4eb57ca1adeb02de6816ab1dcb51b44aa848186f4e166510edca618d65ce56d1edb78f3a35742f5f095b0dc7c364af06a5469ea50929541345c5c2cc61445ced9927412a31bda9ca8d3b4dfa932546baa7ea3c22166ead5d0a550684c89a4db0eed67378f3a5246846fccabe38e1ff59ca50793d4c7394f646f7abbdd9705b26e60910834bd4884045953a2e56a1d524dd0bf1efc0143048278b54913f38480c6b42e550b937a488e8e235ab887afeb54915cde2cf22df29089b506d1645bd4b5710807bfbce9b65cd32e7a364bc04c930ebd9715b0e6be4b72af5da5ce13c78043f5205f0df22c323a55fea214b94c911382cb3a597e644317d955e18d6f5ea8240b5e60372f94997734925cf52200b0571f0e52edcd6c9609e2c89b0d3307b073fb3c7754125a2ba8f3f27af1bd375abc86bd64cfb3abc31ad09dd643 (by decide +kernel))))))
    (s 123 (s 99 (s 97 (k 8 8 14 0x42f9db385744cf4f0e345e9e848f14afe903fdfd5b8d388f722942fd6fff9dccbcf0de68b2663b7e80f0d951723d19a50b1f3e97654311bf7d37e3fd49bc8fbf0bdcc269a2feb11bd68926fa7e3659a552237ad864307cf8ee793f588c87e911e7152ac89c21195133d18afde078ce120dcfd08e8b91856cb4e68feaae1368fb275c2668c56af1013499a3bac26d1e844709a3b499e8ccbf5a64208e099e3b499e8fc7abab83b4a1e03b4e9c6be3a721c70a945c8c6b (by decide +kernel))
    (k 8 9 18 0x228a1f85c3195ad172c9689e8598e968a32179ad82d85d6eb85c26321a6511183c72668926e65c340986bf99b6a65a53723ca577215dc28f7bda94dca324cc8f64ae7897aa80768d349cb8bf5bffe773226616438cccd349336a65479fbdcf12c2b148a4d71338c89ee59f3adb6a659cd2affdfc099ba49f0f705faa189623f1e8f32a743e95d355a1efcca699108064b732fc42fb3abc301826ab15d9e0a2eeba5b52ef82a90b3c9515235d0b21d289d468ccbb53ce8e137487973c5c5927833cf0fc635a26901a234a321a2069bba65e82068b9a2f411278d66499f0eeb34c644647d0658244689396673cfde4347be930f0f753cb77d201f588c873344f73fef20090af47e37ac54aff2923f1e85a65e9bbf291f8bfad36bdec32c951f196cdf404b51bd489f26b3264b25e36dd3b48d30cbd0860c42d523b5cb46f4e34684289a25d3e30cd9ec58d9c2f8b34ddf25fd6cb4809c55eb6180d1609dd1bac86eaa73d5bae142f188f328783f586407a3b5e243d132664490b018d78347146997c08c2bb245eb29b37b644f8c9f3ee71cd173d3be3a733850b379a0c25923965952e234635e2c413a289ee592b17721aeef64a274ee099c2859e3885635f73b265374e348c13966916e2701ba3dc8d663b234bb70cf16f5b7334c7032c34489e7ca262a1928de7146f9e6b94a0f8b01d1723 (by decide +kernel)))
    (s 97 (s 98 (k 8 7 11 0x1e52a28345cf31a9a7fac53a7a3e871e8374a1e0744b5f21b80ca2d57d772834788d1aba2dd996641e5ab06157aca842cd2e906747817c58d649112733ce68b154abd1ca652d5a8cf2040cf061984c8d9c668617a7c68f6ad6b (by decide +kernel))
    (s 95 (k 8 8 14 0xdcda40b0a74a5fa315d3c24d235e8bd521f1683c50a85d3d578a6b4cbd2db345aa4341e0e1c58b90458e789d0a9d162b41308551775c347b84add98aa00a320aa0c42b2a62a858ad57450145817c5d65fbbedd1a835b206bb24ab32f0635fae28562dcf265f64f240d9a56c5ba7ef4189505667a52d729324374da69bef4590018cd2e5240bb2cc6ddfe963d2bf4997a5b0c540b0fb9d203d8b14c728f2a11dd247868b02c6b07480f1481e406b61833 (by decide +kernel))
    (k 8 9 14 0x292b5eb74a7c2a87253f0be5161525772d1f8cd2b7e9c99e64afd3e2a0cf6953df4761c8eb2c79edd3d921374b35d9ed160a5e8d9e335d2b0c2d29d25cbf1e2a1e8053597ae6806e160c62ef3797aaaf32ace65b34b61933bc8d10e3b54f7bd872321e2b1eb5891f94d294dcb47e3a4ad0a66b098f2186dd1933cc8f2821e4615c2cdeea97e1749600cdd4abbf732bbe17d58bc2f958e040cd39c2e4d704785d1cd7750ba7c2fc749c9ba315d1c7dd78ac4b585f2f2f1ec3620664ccb34ba1074a67831872311c25abb91d3d7e978352a15d2a342f0b85f3aa5158fa1a568a6403469e39ad5699e29e664b4cb39fa8d21b80b2aaeebc5aa9a0acd1459e6700d3c2c86fb499885253451a353c5b4be4c526cc53c7933baeffb9cd2961b03693332c7699e8ba5d78d3999a46be7374d976a7e34480da51a64315b8e85749c78f6202c07458ab8d2bd196409d73294a4cd9d655bd64d9953868981e5088717991ae558332f1a3d168f7670a52ad17c5fa5a983d1c8c53d7e9c5285aafcc043a51c2a5164325b4792d1511bc3abaa64b68be2e140f83acb16058a6c9860cc6b (by decide +kernel))))
    (s 93 (k 8 9 14 0x1592eefdc568ad32603848f424e05e28ad23db34dafc31fd76352f5c95689063508c33c44bc86f9fef0223831a84725e978b4c7a8247980d723dfb2adcc396a35cab7a3ccb15d063c7d973e33e309ba3f56ae3385aa7d7eb06695b17b906350ac728f2a49344db71a11d136dc680cf72476aeab44f8ac98cab86db52854952b02d178f9232e9902c07b96db8cc244a56ecd14cbfa9538506017c5d17231ad13798a6895e62753e524ce3ddfd9e6553acdd62dc2ed9ca52f9aecdd6a92e7d616accd294834a82993d8a2988cc643b5a45d0cc736e75c6da57d1248578b01bcde9bc5ca54b322721d7385e3c0745824abbcd94c97034ae4689139015a35c2c9c56f33aa62a64e3c09c5b32ca5f99a3e46acd12271a3183361d6597c6cad799eb94aeab4da3dcc6aa5af1e665faa569b4cfe3fad6b (by decide +kernel))
    (s 125 (k 8 9 15 0x8d253e7136686160345122344e8d52cdf32e372d2b3cf11299e7982c182339a88d330abc455e8d557b8926d82c94cf868a0b25128206623448f0686136f13a6c80655e8e2b5ca97bcb2f135227365c532e2ba069b563cd730575d57833cb5f42f3c5840793d959699dac0f063cca6c9224798333e08465368f74ae4f27cc07c5b26b22cc0f25dad52f75e1d379f6daaa03a670079e0f4683e9a8bc7ae6cb70619d3831ce95de46699ecb076a95fa8d3062d7095f1685b273243c5a3dcd243a183f4aa486db499434ac0b29a534952b92dd263078a87ccd13abbcb2d961ea9d2db4c1713a6d44c79b8db29acc9a27c61be2bf6e91ee2455ba4cf6490d18338b39a2c448f04869c974b7887808d71ee25e0d0b1565bd7b2d21d536490a125b24850c1816036da27407c0513cf91cc46dedaa82cc9def6bf09e7c2a6ca535cb6da34f0bb2dc3f14f9a518c14b3e1599655be8eb26cc2bc4f965bb38db778a835cc965f1707e2cae785c550628d74064d92e7890160374965019329a94e58a2595361a400b0af8bbc9882b532c1983a2c6b44990668cd166b9bac07e9b2d162f17a660b6a03d29815b2cb38e110e08079cc1305081680c98f37db47e0acdde6492cf20c5e16d067b36583b289664c06794a64e0cc76a558733e960b06596236db64a3c13812a4b5ce7333842555d59ccc868338f9216608110b665403150651302295bcdc14598fb2278a43c80a81357658d6c3 (by decide +kernel))
    (s 89 (s 132 (k 8 8 12 0x2503d8551720cb66c9025481e2573b5cd8eda98a83059e66f205de41803a9b6504c3c1e640956d88b53d48b30190d1261a8d14a69532da2ee329bc5a165368be299329b67833121a1603dcbb30516c921458d571ef9921d1116c568aab02c17490fdcc6daa8a6d5aa95208198a7539cc86c3baf178f43c085587aa05a7c1e2d17e3848ee21a2c568557a271c5eaf1e4a059280e4b840b07b943d558bc103305b52a7146ac830d2b (by decide +kernel))
    (k 8 9 16 0xdb8ac7a8c1cce8eeb5c9972cee2b51933186d1a6790accb4ca106d73d08c7aac086793ce2ec731e487a3f1ba429158f71258ae17ca3ecb59b4003868f70c24968c695ba8050f37884ef378b472575ee61e29242d81962ba78ac96b962d2b15da755a479a76a063f72a60bb7c5f1a55164b4019fe032eceb22dcc3f70125ba54e4ae12be2d0bbce71f6e97008e29b26ad8724cb9b641985a701bcc6a35653708c70993cc6a2a3d182d52ed411dd60a738ac688e676c06ab8d365a2cd12d7957494eeb92acf86332d1247156a5a746990d1216655a3f1ae70a10670a0703c48c695b2d29b846305e6fa331aa34e2914b5314f9752623baf320f33b60b31a4d574e67c31e2de5ab2accbc544c6d495eb3cce169ce6b5653436e166384c9f09d1ead9275526296a623baf325378b88e676c448301aa634c586b613e663c56a2accb44a2486736d3a34c5855a3f1e2b522634ae49e0cd247adbb34a8a3d1d29a5460cef387a4a8e956b6ae1385442361b8016709c2da79b654597384c3792b488b2f0775e6568368d786603738b93261b469c96b9062e739ae4c9f6700d301e2d2dd745d9c181bd5ebd47659960b682ab81a6b93212eab8dcb05a34e19b2d73eeb435497aa0435c8ee3586e2817c5e2b531745d039b076bd86034aeab (by decide +kernel)))
    (k 8 9 13 0x10c175a627b74b8260437583dd798a5e2bc6043badd2fdcc90f7575826eab4b4d4b7521e16eb65c498f75bae9203f4ad745cf4275826b41677b4a8e485f5ad663ccbaa962bc604392dd5fb9921eeaa5c6578196190f0b65c3ad3a977f57e689e60b20767dfe6b744d731282e4b31b2e9e6389d9c6d587058b372c532c3badab1482dc1b2c9e9dd182166c59ad65d9a54fe75c16774c30669594d2eeb9f53eecdfb30f0c4725e96a35afa3d724341a8d509b74847aa279f2a9010dd2dabc180d1e00d1e49ef4c36e0251ef2588f73c4b78b7ba2676b4f2871674b75aa56f1e6d59970a4cdcc0b5ece97f59e5690623f5d56a2b0c696434563d690224c58fc9769fad1c59c5625e2b792dc68b5ac678ad57e74c5e83198965505ee58f8dbc01c1e96ab4a0341b2f26d599d05a7816b5e709c11796d8c8092f06968052cdfaf868bf4b775ae9973c59e0a1ad67cfc60356f6da25474546e7c9688b7ba93c4609b308fbd97f58bd0097e3ada1b4599334563cf28316ee574d5a57a3 (by decide +kernel)))))))
    (s 125 (s 99 (s 124 (k 8 8 12 0x31eab4cdfbcc6683d5ab3d50a452ada2b726a8f326d9a3c06933eaf8b45e3f568e033e6ca354bbcc6bc3014d5cf8a693600d3820ac324c7adc6eaea64fa8f85361b9971a62856797af8b35bca2ccd24a831ac66f121c8b9af5440cde2419f00665b668f839978457a3205be37672996e5346af98f742b7cb8cd9c0d4541ade3987be5c2cd2179f34614cd6e38c123e0d7891783daca6d1e3217896693e1d60351c3da371b4516264b044a25b978c109296ace96d17af812f0b11e2ddcabe3ddf1527458922d81f475a215be61ca18df77d5fa5268c333e7a3651235b040a25ab3c213bd78a1e8a01a68a5705ac5ec9b940ca6b115be168118d663 (by decide +kernel))
    (s 127 (k 8 9 14 0x3142f47c64cf574a4d867c5a17cb95c8b97cedcd15eb8bfaebfa2792cd71719d0347cc07cae9214c457a00d4f8b949120f13b9ee729966258661d1a28d67ce8b3512440f65559a9162af5b0ca6e5f85f7ba50fe5c6ff5b6482172fd795ba657ebc2f8b99a2ba74e6e9e2d0f94c648b41aad1bcf980d942a99c7e1166cb801bcb245a0df680d39f3a2f94d48b61996536c853709399de693c9f3a192850971901a034da8b64c027729a2ce8bd1c28900d0194d0512e8b1ade8c729824779997d523c648f19a2d8156c76d130327c5c2f7dedb5b759cdcbc522d269563ac6a08b9a340eb57d52bd17d7a3c543c6b3e7c374be499f0049874b17e2d0becb7132347ae2feb2c89e6434897d6935978996589a16033529a647da51f2a7159ac1669fae4335826ee008beba2d9655e886236a888eb61833 (by decide +kernel))
    (s 136 (k 8 9 17 0x4a6d7f742ba32cc083cc9f291ebfb4bc588ec6dd096d9061f32a7ea534c659d385799304c7afebe5c294cb711a34f447b12cd6abd46b3e62a0c4570ca0c4e6d4f962f2c8560ef946952f43583b25df1397c0d0568c946915eb2ce8c8f7c9bac4b6c830f9f738e7c90ab2053385597d34516e8a35cb32489ed53b8b346a3706e0c6b5276bb56408b7650a16ee580db21afe9a289c5ba28d72cc161a35a93bbd83a11622909ed6c84e7c0a45e26099d49e8d39a299626a42704ce0857a3166235131d7f7082733831398264f0a45138918c59b978c029b1cf18204cf62664c139b15b0d819531afb9d93949add0346df058ee482f39a0a259b70a3d7cb64edf28a6df37dba7eefc5a6704d665b6713657b88f689f31539820bd7a0598247f32f8a54c6bee6535382c1a5266309ad5ca6b8d1f0dd64b991e69f38bf164f30caf5fd60cdb9e304534db851f2637264ddea1ae090d068cd27c74c10971cd17327c1a60a2437a0d1327a2e570599301be38fbda2dc120c72c1375c96534c828c1332bfad538c108c55eb6180e468538f4c8abd78cde6f55e6680457736f97bf8cf73e2ccbdca28d745fada9c295e2afcbf588dd254fa41ed6d9e3db2234541f0cd7ef44bade2f08410c55860cc8b (by decide +kernel))
    (k 8 9 15 0x4695fc548b7491f8f42f150f4522e68291dd15e886096e7694da44f790f8bfae1689777a6ca97a8e795c8bbcb1cdb9d2d9273d0b354045b0e53e93e3937490d1b2d8bcf915e5317c082cb2d9dad14c1f31a625a6d43ca44fc529b3361b45d99d5a66cfc448f86cdf263ccf97cbc99cd68ba6ca89c971053326cb4549b88dacdc1394fd20984c54d81494ba4cf22c99f178a351de66bd086237abbac964b8d01825a175378b93c24b1db42eb92e57b7e2bd1178ca6e5e4019c33679912bafb7f00a7f360be1048a6df2898644fcacc71b4696929b99f2735d0cae56e8864cfeb11b05c97b2b04f0984d0a4a933e2c2685246e5e4099dd65982abdeaf3f5042312d8603451bf14af37374850df64dd214458cd44c83798e5648c92a477034f8b42c544ed92143464a1445a2b7374e291057c5fd68a235c868df2878e4de1465e3fab3270b786c1309ca99069c5892178b4735aa4fc52d24e171645fd60331b7419bce1ef5bb2892132a9715e108c66f1e07b222d8783 (by decide +kernel)))))
    (s 120 (k 8 9 13 0x8dc4f1e95a2d7ae3d46ca4282335a9c07c36ea4f8480eb20fd353cd8240a65c09c1337ae8b2da734c39e3ca1c289a2e0b558c8100c1acc37bb23dcb2ea8b7afd2979a79499a9e6694d2633139a57c5b24944b826caad0deb01da89e3360bc5eef25f14c9c07aed4f9d1795c565374e49d399609e4a8f2e3d198ef27dc8fa1ae46bd93b735a3cb3e86f92a32eab85a16b4ca154fe269dd9549dd08df2679883cd6dd1f3adb0cb552743d196d55b2c1a659ce870e773218c79c578315749f3f529b6592b9e53469f1685d644a14c7a6868580e160f591043e505c2df29589028d73e71cf469f22f44df72192983ef4df81953a2e125368b34f08afea343e7c59a70e53709b9c4a3749f7a2cb9c264fac8929f2bace0c064b87b3eb27ccab02c6bbcc2554e8c9b901c599a708e7c95932447b0c807a5b240a97ba01b962cd4b6cc9f1b7bb992f9c7c6deee642ac06095596658ad654bb9141d66a2598dcac1450a8c7982c6608ef526cb595e6a588c57a816c0f46fd339d64a9498d663f593f46cb3d2a4eabe4daaeaccada664032da77c1328f3c4faa562391b336c8958d663f4f5fe98ac0acba1be40ee20f095197b202cc68f1ca87178281f2b479292e5e25a5654d5227fd72a0114ad7988c46bade2d138588d1188d53be48baa105952d2b21aaaab137ca5e54c11da4c4ac8635bd6c3 (by decide +kernel))
    (s 98 (s 124 (k 8 8 13 0x428ae301b559e42a0992259e5c3b385c0b352cb6a08613a2a9b828fef3f50a6e68b85ccd72b242e86334f3659261925b9a25ce5615f177956e2c84ef742cac0665a2ec44d9de7d459d568c16268915c6ecd95cf0a166a5ca6a68f301a14e88cb45ae78559423b5c39699b2c142b3668d57b60b0d3958537ce0e87b5a28ed3ae66a9d089254e864a55e09409679c2be1ad66fe36b25cbe897803452b92ed51153718f345ab6f4559957dca3ecdc8327415c0cc8c6edf0588c97d478f9a22a70a0e153f1a18c6fb9f24abf2d820f38546f3414c9d89cc5945a93dcb0d421e64a25c33d1d8da3f36b12f9b2d1e03bfee77aa096d679ca718d663 (by decide +kernel))
    (k 8 9 15 0xbce2d16a0f29575b59e4c70a4a65abc7b2ae64c01a8debc285b40fa1a56d993c05164a07970a9bb92f1697dab77e251b24334343fe9925b6860580d32ddf73f535d1715e568e2bb3c553ccb3c8f7319e47bea9240b22e868976f41135b6801c7999755cabb14fc5abed344a59978a9354ed41e663c5f10b9dc799150e2bc1a2e5fb48a60932aa732f8bfae540691253853109c06798ca70c1e6144da34c51ef95fd6032499e47dab339595e67592491694c29caba459c27154aabb0da260332c1c381cc63ce973bd901c7b8652f64d378a01e8d32f9019640f659174302d540f64a7b50edcbf05ac13356ce5e030cd9352c79be4a8ab0324b51970b54a0b1184d50ecdc9b75143063235ca3b54d5994a59a46be529ed5996459ad325648bd9c9ef933cb207d0c0764db4048d92ca4acc7a3a2d06aaa1153e5e0345da65e1d16ab4479002ceab19a040774c07ce8daa8bb4c240f35be4b3a379b85daba2d49aae1ed23c9a01c3a1aa8baaccbc552ea751a95c78a3478dcc0b1dad51dc6ba4d1a60d55922584d51e56037c81f46a8d23d82fd3ce6aaf34088f66983fd36a69b40fc58ee94ecf2949d1663bcf121f0972cbec90f01be6cad614abd5aa15db530613514a9c04af16930ca14c68bc3518160a0799c2916098285fb460abc139745d0c6b (by decide +kernel)))
    (s 97 (k 8 9 15 0xacf1ca98e07824a98e7584d52eb92a63b4c69d6aad5f051a0cf3bc1aeaab50ceb325e2aac567941e2b5ed6ebc3ace02add9ea9501d8e2a2b4cf8f422aeafd2379a56b1a7b90c850f3d1abd9cbc66ab3519d63b46bd29d590798d68371a05a735f4e8e2fc19a4b3a30a5ae1b23bd86e96bd14798ed6ad1ba9ed752ad89ba5ab3ad06e984f1e55e9a27d59a476a0e6b45a6611a46ba0e8b6035a935c9003f41e70f79cae94eb4cd1701a38ac76ed757d2f0d31596469a35ae1b203fd207b23ad86ea1b66fa21a70baad59fccf36d9f6cc13a19b143a6ac69d530dbcded834566e9b235b2378b01e56ea072ad06a5996493626dc48697ab736153f5c487a37da1342954e942955c99a8c46e347ca5499b3acab7ac85e6cca98ae8f6b4561091af878a559aa1cab46ed3e4a8ebf48d7eccd46b3981dd5f285d0daaeacca4195597c9b6f55d5994872a0accba1c345b796d0be812a9669a6e944309a4354b85267a3caeb2a77c997c01247851181741862362fe49950f173265d2ddac2b5adeb (by decide +kernel))
    (s 124 (s 135 (k 8 9 14 0x3ac1ec8150773654ac2526f963c5364a4dc3d87a3595d834a4e8b3260a777ca57d5c2d1651ad4a75a3483e16a4ef30ceb39792be69bb0f0b8a715ca5a95ba6d75de66956664cd53b9ad9257d5df33da65f970b8522bc543dd4ef6a52d52de8469cf36b259235438ac10a51e2fb6da71066362865d5bca64bd1e3452f89cbe29c5785f2c10402acef37b8f6c1d47738602a84e614538ac4b9ad26dd76ce5693469bab5411a46b566d943be53bc2dca20f0b799a559993350a824efd5b2516d0d9544322825f28d432295fb0585a25e773755260b0cf9629a7305a3d4bc530b8ac064b97ca5486ccb24a270a5e72992ca5672936654f9516a9ca9cf59d646fce66abdc6ac98234f425c0e1dcc1c2901260e1480637dcf9592d5a932582eeb5a8a99ad1e6250cf46d96c89c29a8f3357bb23d9ad43a529382f6b94b25e82f5cb510b469ccb6cdfeb941af195b6d2657ed1747260b4e623251ae51ab0cd9ca6fb54bc5159c0db3414be8d46178aa30fdcaf793f6b01a035cb1aa2d2bc553f39b953deb96e99434e6b648d717f08af5c0f1325807bf8a1b260e0b95e1329578adad79896e3 (by decide +kernel))
    (k 8 9 13 0x94b262f12fd72bb2b5273f59205a34f66a9c062ceab5c85228882e76c53812cc6b96574e78767a3719020f60bc166a5c21455fe3eb28bc5f57eb648bc59242fb29af33bdfc00e2bf5922db1473d482b71d0eb279b213e652b52d56a959ecd269a67096a7237892baa76b62f7015f154a2f05a15a8c4bc4b2b9ed5a139c274e2cfd5a86b266f59e6c84e33629067932f1585a29e54bd5501ad15bba14168a5599264dab650bc946a9988d1192c57c2debe2d94b38a9cf154fc5a16db7051e4cb211eed3ab9b022915e1729560b0f68b399a2d965729720d341cd659106ae9d1e2a1621399ed2da3de8816199364d08aebf16d1ef44335869cd06d9a3f8b01996e90a1ee8a3589eec94fd78609e6cf72bdc76b86af726dd10a62ceab2dac95ee15fa8f04badb2790dabcd9c16d94ef4782e36a7c8576571af3767897cd1416835d889b3348535e62cd4b31a6cc1aae99ae0ba51ee34d5e2234556257265c79a96bcccb0c865f68b372cb304e7a365e2378566cd9355ed888b3c542c2cac29a23dee6a50d783a190d0512d56ed0b68b392fc1a5922332f162f80143b6b305ea9c9daf72894a5de6f160116c16fd6ecdd696d11e110d8195d1746258537af6b (by decide +kernel)))
    (s 94 (k 8 9 16 0x766cf4cf2dea29c062ce46a501ecab36c44c9764ecd92e4a7038b352c46a805824bd439f25c2d52ce329376551b96030c8d29ecba188d0526e0309b5c0145fa92dbf4a3e9c118d2a486adca992480d6774e40d2b2573d4a2f13d153c80d256a37adf6d1f09ccd1725d0d421ee213beaccd320f31a11c580d19b9582c2739990798cd11a0c06aa07c440d2a9707ba1f99c309005ced9d53c54fddc14e2001e57658ad37e3df2a7c2cf2237accb154be1387bcdca4acebac82a83ae0a864a750425a4d20bc2da47f525135ce56a34d6878325c2654189516f9b225b3d9799a16795e6500d463cd26905e16d23fa9289e55ad4e2971e60de6ab783b6401976bdbcbb382e8b2da55d5baae5316a5670331b05a562347a8d2c912e075951b0712f399a4152b5272370f3ca84ae8635a6dc24689a39598de1aa4ae6028b09a27a8cd6c1c09173e866b60e232490d568d695bd663249902242df29ebecf67940b11aad7fd06aa25e12a91f8b018ac132d77118cd2e0205a0f95ebc08212e8b05a67949b309a5de66c9ee381c1256f944c741173c9466b90b301be6cbaaf551d6f85d95e6031e76b406bb1a471a7ad47c3f585b2e53c529cadebe57aeaa65c132468cf23fcb2f2a4e89b8de2cb6de6c34539642dde255cf56933cac074b4cf25f2f95b24cf5e607855e18d36dad0acdae69b6578b772ef5c33c0765e0f3329351a5266cf951b3d5823551aca9dadaa343b2e0b4acab (by decide +kernel))
    (s 89 (k 8 9 14 0x74de532ae6e34cfc1a2d97cbe15bbe570d462af796793c087434ad52644ae5965c1912a16977706445cb5198fb2a733d9709748b2ab74f654e35eab32fd687c5a16097cb97d095ba7002e566712e1397d57a548c92beab32d935f90e19bdfb260f5fb12cab11eea03225e57592ac198ea68f79a7acc9c272faac586f16c92aeaf32d12a523a44f2a6a68e56635b301a9e0cc61953e5e603254e5d950d0b01826a85b8a996c920f5929a4a8c7e932f069b5f3c5da4595798d6a257ea31b33b509af5957b5d190c2688d56e234d99534db03a1a57d944c7d9e1ead452bcbc972fe17cd1339736e7ca67d0aaecccbf72ddf972b21c3e2d46f984d57e9b4a930501555665ba6bf0f10ee983a5712f9255a6d83f0caf018d9241ebaca9736ec932df34de06237132d474301817099bd160708b7aac120802fa1b6d5155cd8b9266f582d62f0a540eb308b3aaf735936e15d0c46c70008d4adebdac1745874a9059b210a51c355ee404242ba18294f5f0d154bb258b907ad3381aa99a670ba5a4b8311aaa2947e08a80445be4aa4c9f24a9d9355bef348bc5d730c99727fbe6060341996db72a1706236bf6fb5b95c92c185ee4088bf4ba36bf78564d56fbcd172b9aaaad7ecac06836da2dd569b24bece569582dee65ce647f99ad4ee62598e8b (by decide +kernel))
    (s 84 (k 8 8 13 0x1540e74bdd32794a6562dc4b74f1e2a6780c0681eca8b6adf22dd97d981eca86a95216e8b4798f32636a8cf314b35e490b01daa6459b0d32e03a2e0b61a6a17a963350b0203af355cee750d921f05c642ba18f3051e15373f5a2da8f701e4d1e197c4953a2e0bc492533cce8b20d58ed1e01ebcc46e9abd4a28550b8f74e7733cc0f7bc9042c065984799972a517058a813e492658ae03180d79d2aa4598ed52e236ab32ce69e54998dab86d7eb3cede79b2c0bdcfd08c3243850f82e87a3 (by decide +kernel))
    (k 8 9 14 0xbc8207a2ec6f2e132628ed6bde6b78894b6d93d62580c46a575916e4a2580d8e77700946dcc9eb61a2dfbbd8d16e3c9677505d17b5e281eaaa305bea3c13fb9a2f447ba2cc6aadc45b07b53d7166a400f8c9a816dcf955b9575ce8d7305f1695f6454e80be5fbc54e80b6e6ca34d5028662b59fac09ebe2d462af7b2d0f6fccf0d94af12b2d578eabcb75895975cd12d7aab9f4335a2b75bd64cc5595aaa9cd71e2b412b6c8b77aa025a8c06b982fa5d49e035afa0038cb77466b11a27052887f4eb2214984ddc933badeba2d55b8caf5c5a27b4974605aa970a9b99295756f897bf4705c5a562b345cec817d971cbf5a25c02db9a2d1c4f8cc1759fbd9205bd7c5a8d52a42dd9263d585fae0bd5025e6c98af0427d7f6490bc5fad523cbce8c0ba1faa96d713f147b993474ff596d1ee411da7150c0b7ac07ea6028ab8ae8fae06a9ea716f4154c625b644f6c8d0c9f24a98afd705a3f504ddc1129aed3a51f04abc137304abcd6a588d4bc3215c4bd19cd76254b7ba21bd745c5795b29918a0aa67a100f2670cd0e0b3ca941f40cb11ae54ba919eab4545d93f598ef242f23dfc41743d19cd5ee2467f5a759dc2a864b0192aabcccb3ca9733a96afd50e0b11924cf31a6383cf397836795779da24eea5e668f331d0f4715d0d86cb2b652aef2cad5af1d9b27d807652becba1b26cf3c8d7072b2a82cd746673285882a82dab7cb268156075e665d5783 (by decide +kernel))))))))))
    (s 127 (s 97 (s 120 (k 8 7 11 0x556cd9137218ab562355743d39cb5623715e98ab5755e0d5555a990d03eab29a05431ac4695724c9e05f2b9f27a2649e9ce6b2f593321a2d016467c26b40fc5e525675aa6839f6435badf3e4f4cf9e95d4d55f2a6709d76465b56c335ae7a6716eb2678b7475a648e35a13 (by decide +kernel))
    (k 8 9 16 0x2e6934539424d647e573d17ca2f9cb0de9aa46bc2c5502abed41a969358bcb6ae4b6cd8748ebc03d930eaf7abae937589a26ad2bc6688f4a80dbca66bd1bedd0e90155b578e33443d4a110d52c86177350f151a41b64f9e168c93a9f2dab92c86ae7cb91b85a2dc1bae2c7b0db1788a9658674d33a3cb6ce9d099a5eb26775eaa65eb96eb05b85a97aa8941babb74261643e5424de53686bcdafcbe4ecd14b6b8cd84b64804d62cf47e39ce2d23b0badd5dbe17737cfd4d56d5a5795ca6f2c7266991a61793486864ebcacd69df7590d45a343af0b52ec69d72cd9e859ed8a5e20cd69de350d9133bad32ab4434c2886bd78590df2840a22a174afe3d53e3d3d542e758d06d74e5e02c90b94a0e5319419f39adb2234877592a6707270299aa128bc2f462a2b57e0f13f794da2c9bec43c81683c6af1ad16c94cd23d100d54b965b0f1345c7e335b6406b5b5665e3344711b3794d367a3456af1bbfa17975e16d9ac8e0370e843cd0367ebc7cd7a39cf6509e16037152e06e11d7f2dab92d33c7a1e0378ffac578f02f1d48d68401c36557c93d30eebc48a8026f75e122f1e5c11a036accb5ca1c946b34be5ab61a57c305a3782df1ba937710dcb6b1ccb80cd54b11a8b87620a7cae3d1dd65b58f8a65bab8f1e178b8b0da7ea14dce5357e8bac16a57295a1aee92e13007390accb6acab (by decide +kernel)))
    (s 93 (k 8 9 15 0x4674e997a5654f0a759bbc9990f5327bd0284c82eb319a6e9443d0d59a63247f8610cd265f2dc2f063cce104d262560cd1d383032079733c991173c9805d568913eb6de7e4be31f84311b035bb92d01a5097a3faf2b8ad3695fd193fc5935ce5e5495e2f67139580de190e3247d1058ae86aeabecad0ab88dabc0bf525a43f4e8feb8ad8b5c83006972a9f98abed6af09297264c07ea6781a3c2a10dd69d7c2052095b57b906745ea5c8b91670ad797382ecb6ab9c9d7722240e4cf86058d6b94bfc0b046e9c15abaac9387864c659d1aa4cf1efe4d5fd6b5a307f253c14199a64ff06773c86d5ea596dabd173feb0671588dabf80371ae938795ff2bdad3aeeb70b8e6434b8abc33af840304c9e090a7e1cf01a4cc468d69590d86737144b9c90cd20b44b0ace6c16691293ee9cf0a62a8857a7155a3a97335dc64284f31d92adcbf1c0d0047852a20690af46fb419933b521b906635a13 (by decide +kernel))
    (s 89 (s 133 (k 8 7 12 0x8dd3830124b7cbd1e75b035f2f95ad18c13a785bc0198241b9d385a2dcb88f0cc6d4e1e3951aa7735b270d90960cc12b92ad32ea030662cd1247c5abf5a5406674c668d00f6465d560a7799dd709131a16234abde4c2176b64c3218ac3c58264bbce560cc46ea4c096d5f960985c2fb2134585c8269936fc39c9b73acc6a979b94673ad33c306743 (by decide +kernel))
    (k 8 9 15 0xb9cbcf20ce9263b523e8bcce4c60cd72b9a3f2b3c83335bdde8f60639265cf53d7b2509a2844346b39cddfca6f5684926672525e2e7343abc54278a02c8c6b3d4989260cf074ad780d34a13d3b5656eb9916faa84fa9cad35d9e6949995306755a38ce2d3b2d36e74f14598b5e74eab01a2a0c36f4b71a3be135674fcbd53ae6dc8f393ae0ce86ab448b0cc7aba703d1213e1b0de067458f1ded4d7e07b7304d2956ef260a9827cf306bb42d99dab279ba1392e1b243c0b322a05b04c80ef389b2ad84daa2704813aa41d9f9779ca37001d335dde781301bde7861f5a84cd0b2a755a2893396952ab166734e8122598d36a1fcb4280684f4775de694efa0844e724f932e071a593af9e65cd469e16ea77a90d6864a84cb3849ce48c6859e50beaa01ed65a24c0d30a219a4ef92749de4f8d4d76a4c469ad261d755a66c82b13e4d6c9baf08540ed9a2f46c316b4ef2463427a35572f84261adaae6306a5ef237f4a61dd34dec899d57a9d4e0dd6d9133f2dab5cf9e4a87a65860385bc3d207f66635584b9a1fabe79d33e597d99cc9307393afb205c7a1e55558d306665cadd398475509973b5854278a6059cad2e704c57462c132ac192e2a1334a17d39978a55e2d867da8799f14c96e16eab4e3319d7e3 (by decide +kernel)))
    (s 85 (k 8 9 15 0x165f807a2bf0abae4cff5ae4ce05c65531405c736e76b6423533c354c5211f9aa6290017dcef354ca7c8ad01aa136e68592412c5b29f22b5ca0cd50980c46ae4ef2679392a5a4c65353e795c5643498535ab861a6fc59ae65ab42e12aeab11b07a64987ce2bc1ae70be022fc657345d935cb7745b25c5a16434982345706d580d0623719bcc0b7c66f303ce0bb583d5265fa8eb5e669307cc769d133027752e6a3cfc9ab5aca68b0b39dec88f19e07cc79b252b8539ce15d1333482b172034e26d9302cc93759a4d27c966e974916ed6c77aab54cd39b6708298f33ad0999613668d70e79766434e859a9603578c9439f3f2c46b2a53cef641b6082dcb8e5d0f06bb2ff677f28c851f04b29bf7eb7cc90e6ba53abae32b585a1329b978ed52419aad7d90084f13e2179ac550f5a42f85997b98a13d8f654ae8325a537080684c940ee1896b31da857df8816ddd15bbf16ca7c43a10077b4dbe1185acabf1b2c2b56798cd0c4f11b6ffb282f769f38af2f11a6bf0ca537cb568325162ac370a2ad8b5c9922dbeee0c6a368050ab5ad2b (by decide +kernel))
    (k 8 8 15 0xa9262fc2c1849c3e16383324c5f87eab1c198537a779bbf094f200c256187a1f6ac721a927345c3c1814ceb3563ba70b86caeb08865b45755e99d30c19933ccd3742849bea7334dd08a86f67583aaf1269c2d459041f4d75a551cf2b9a4d7f79aad0b35a7401b0dd6db5129bd9529973e1d6b5b56f34d7f84879a4efdaf24a5a65cf63e38dd78484c866b97e2431552c2ccb24bae17c2cab1535fa8d34c96e5c2bb785e274b5d867a133acc7e37506e153354887e055d41993311b4754dac967c12e93f7a66aa3395b14f80de161bf04361b965b4324363e24920c313dbb7a4a05a44a1ec3e26ea47158196d63833aaceb51ba90a744c45b4eb9926799904cb151683c4d268b70b5dafdf95c9fe49e268933c968c66680cf522795385ca0755b0dab4afcf (by decide +kernel))))))
    (s 131 (s 97 (s 120 (k 8 8 13 0x36416c97855b72fd3c6a16b530ccbe523fa61bc9217cbf5f1f69e521817cbcb2595a5c28d769426fce16af4ca1e20e88796aa2721ba42721bd66a4109b0eeb74baba9971a0b3f2e814d2a7eec146dd133a5c3e2ccb8c84dccdd6c3427831542e563f4bebe3e934d856871605929d732551ae48972b05b837e7a932abcd555abf2e85ff5cf365911deb61a56536eb5295e9fa9f2949f2868492c1e5bc781565c6437ae8b (by decide +kernel))
    (k 8 9 16 0x5503a676f42f45ea705cdb23af45d3314edf9942e03c085c235da2d06a93cd0d8f45ac7997b9ccc97818b6b4ad33e1548ea37af21406b64b0cc0e537af29b435accb8502670312570a7cf6b852533f3284f065368be1e8e32c04e19cbd0b21b99427f5996180c33c7dcee6e6cc1a678875c43aa0e8b4c80df180d7a050213dae129b45f0f7287bf745a85f4032da2252835accbd1cd7a921bc058ea74fcb6cca7ab21be7b0ccbc469c6c2f1f95b0d09d4db3e1d2f2423d316434eb90d161d3cb21a274a7add6f5fcb15a13cadd55b8a5092c01f2f1e039586c5aad9665c2d5e8be5fab1e277aee6e5797ae157f8f427c321eed2da6bb29af4c59e7bd6ad5f8cd684ca68b3cf7acca13e1ce5e946f5e14426559a8d677423ad8aebd5243cfddad15f27bb539f9665e8eeb2516f29a0aaf59d30dacdcf2f5a13d4d64cbe4f121342d12c79d775bbdd4af653125665e6496c57b484c864af48425420b351a144bf8f7e72f1eb5997a3c2fd468437731b6c8f4c874941e2359d3b4ca40e9443c5872903ad4d6eab7e16ebc2eb6c853a949c646b12838487890dd2d875599699c177ed04dbbf8633468142cd126c2aea3649e99ab1674f3379d3df98a80c9685238b5a6712003d219a0565b0ccbf2dab (by decide +kernel)))
    (s 93 (k 8 9 14 0x1d745274fbbd2819ae418fdf72c7da8306b61b6b0342745fa8f7778430513a255d78e7c564019b0d180bc13b2c523c5d982372ccf6b17c168d6b3c92d65b45b168465bea2086c35a62cd73979e4199ad1a32fd7d2aac019a7309ae40dc55ab1ad2ba4994ad8ef032bbbd94c9e977e8e06e0dae7834cb4bbbc57465f29bbf431695833966897ef4455d1205be4c9864774c5e792186d82f46796acd2eb5deeb81b4915d64db2c7b015d084eb9d1749a3e5243d446c34ac198b3aaed294a46dadb68bb55ad725905860cd2b72e06bad735c89f4b4aa48375272b6387922ec71875cd5314cb58695b9775b6da3c039f0f966b7c8cb65aa44eeea0ddcb4ce979695fa99c5284218a509a3f1f537cdde897cf8f4b44a139cf84ada32d1ce52f14a105746572b5d74b62eeb0672cdd56ab22b15b1eb42ac3a4b05ab3d93ecb3dde8f4a5a92e93179082d3d25abba65d3a93d4b576511b2d12dcbaaed2c085d3edeee735e8e7d73a2f156b4262cfeb558e3ac6587179963c0bae70be5f19c7fde04c34b94b5f8b296add4088775ea48fa1a8cb01e657395bedee0b7f2d48d72582dbafc517c3 (by decide +kernel))
    (s 89 (k 8 9 14 0x13297b1e93a76a7483305a4773e1600d342ed586fced7bbe2d77bafc25516e3689c908cf6ba35af17ce94e786756eb31aad12d79ed6dd78ad49585704d7397832f3996bc06ead7ad66584d3ae64d78312b85d38a0332c57401d2b966894ad4ea619ea686a684334adcbcdb0c0da65a50d3c56aac83392c59d56ea57e1028bb5e09f9d291265b676b21fa6a9126586768a8132d09e8fd3e78237f06a9996d5e64f9837cf3ca13bac9681165866592dbc95e05b04ac19e0c06dd735d6accdc6e5e5487fadca21de419d57a256e100d31a1eaa59026190db2a5c96c2d01ad333d1e65fb8a4a9fb8174ac306665eae1faacdcc8c72b76bb32132c861b4cec3480d109e8fc64ba27247d175a2d33f0bcca1e4b0dec80b14d930c19a5675ae6d5a8cb65e3c26b5e0c32dd7c783861bdf91efb963dd2fc5160350f15c214db2c069378f01d7c29358b92218160b68bb5c25a8b3b261dd7c3 (by decide +kernel))
    (k 8 9 16 0x29a3faa13750490d0bdd72b496698216430b04b0357e66a0305ac37eb05b84faf041272423ad6b31e25c30abe15790ac3abc862a67e17a9f480ddaf7474d1265d56d5b2b6d63c3773e486955fadd3a8b3abce9b2e26f2c3aaccbf5a18334acb68389d6c314adf85c263849680426bc84c5930c86ea29e3dd6ebf47489abf4b860381ac3ea06f50eb5adb3fdd484ffaa58fdd50e7c6662ac047836adf26b2c1630dd6eb25e3c5337953f304a987830672b61355acc7a9050992b0c2e15a31a16a368e85ed6c806f072d8643f1be459ab85ba996d5d2299fb58590e1614a9c2c0e17eb85eae75ba99f83c7d5862cdab5cd0c199a262eafadb828f4a25aaaf38ad73a5fafafa6cb11de4860ae78b7c0d596dba1286f6475b0c19a57e5a2dabd46f1e94b6e9e8387b4ed6a10b3f2c14e85949d3ca6a0f8663c4d1529ad162ed49a291ffba29d62bc3064b304fa4eb667aa15e8996f56404684c1e3c0680dfaecba646885ce74be3f07199229b37ab32b65b83d59cfd684df9ae78f02e21ae05269dc137592cb09659f5ae70779e1f9603a516794e6d75a62a383b7a8c9d66e09e337b11515325d9bf59d2670859f16b59962935fbd0fbb670fb5c2861b4a6f97405994d6ae3381d6689b5fb67c9a93a5f2d12535b215929aec460c14ebda2ada7c9e02cd09e67096f32e3285dfb9a80e3255c496b31f8d7387dae29c3837a506fb4e86b9da2a548331665352bf53370a16d219a6f20ce8665a57a3 (by decide +kernel)))))
    (s 120 (s 97 (k 8 7 12 0x75623e04db2d4f1ec7be5ef61b97ea7ce4b75a6f64eae7d73169bd960d39bad24d70e8e5d9496235585d2c523340fa439b8cf5e4bb79ba575da40f45ea54fa0e7badeac0b619d74aaa418b24f9697b9f3ceb32e0863b458743253f73e5816c36afd52bfab9374a921a19d6a939b43366eb5799f43078b7386474c6b (by decide +kernel))
    (s 93 (k 8 7 12 0x682548eadc5af549cc29aa7e98e136affa92d103db957a3f585309acca0438cb1f05b96036eab879ae31e4913ec7f5c8c98d869ce72e5d53c14b92d56c2d5fc14b2dbc3e98e2585311e26cffa4ab54bd7c8d9b16d5d9f6afe0e5c06bed554a6aae4eab55e19b30498c6b (by decide +kernel))
    (k 8 9 17 0x196fba6b44ac775c3a1a892770a71983e33438af2bd49950d4c96cbf79d657a5fa5c12857c4e535270b579281c94ab7115a731660f5357a90cda3c5487e94abfeb82c540f5e6cbf7c345d5ed5c6686c5aa89657f54ae7785301a98d399241263baf52615548aa24e5e535496d3af0273d4b77abcb69d7c2ebbedae514ee6a14d4999d176e74e665f089f6cd176e742aeab15553bd799ac16a58a6c94b9ab9743b1d929d73552ed4a063fe789a4a6428496aec76e5daa73b51677935d2e4aebae6c324b1d52bcdd4865b58e6de3214cd317b86390c527cdcba5a512e92bcef3279270643d92319ad5a60b20a6c311ea9b30ec48e1d8a2b84b36798bae8817e97825b0ceb3c9d7d4b17b9fac1d5feb65a5aafad97ad95eeca99e7afa59202ed5c7f59061b57e5ae6b889d0532494dc489795c56eb4a9d6b8cd406f9357558ed0ae4a233a8af06493206864a276a2a66a88b7326aeaba501a25c660b8ad8b250ae95eaba94e7068933cc1d7a5e8d86829dd72b9b3db9355b0cb33ad568f5c81ec986e04baadd54b9de65c32cf54ae7c4e677d0f32c4d475963acb059995570ac78ab0fcb85abceb850cd9baa1386ee0a2ceaf757157f94365433ad33396a49e07c8d61f17c33a6f985a2cd568ec0d6e5675bac970cc68fa532e37ee54c53998a0192956e10bc54cb15e529ba69bd97d3ab666736a8870b4c50c0bc1a881ecb48d9964a9c09e6315f3dab61e0c6b (by decide +kernel))))
    (k 8 9 14 0x9995f262e9237997d9e184dd1d25d72bd4a70d69b0eb1a32dd5db81f877592dec95344bd416fb4dbdd316abb5eeb2bd49d3ae0fcfa51add70e13428c591665f659407c36acd5d6738a358178794d366e01f0a07b0f877cc9509fb8158f68517944a4afdd0b2502f0763d33e1487fe58d3d30cb998e54d46b0a2357aa46b2207cb61e2594e953eb7dbe5b2ae62361a97296da3b7ab06cce84a4cf7a66e63599e029d03661369214eebd1929ad1c6bb9e82ecd864ac13b89dd6821fa06bc198e9357d2b169793528838ca063d154a95d705cedf2d268d74922d86d595649a3edf89e3cd58f32c94aba492ed68a559b347326592ed785e8d06b28b34c88facd6927cbf51ac5347e8ceb3c997a52af45d5ca4abd1091f3be72345b9d51e0ad7fa16f824fa1ed78a77bad01acd42995663f9bc495cd3c79f029e64f9952b67f1311966aadcc7b5459e44986d5ad7ca2b75b6d12abd49d56a1b9570da2961c0fcb54f90d6f4d5d26ef6a149b793f02174ac5f5bf7e56a92a2c0684d46b9e174a44d5ad7b5825de4fece160e97eb35d1a47ae997efd2c6a4ba2e53279b2052973470b6593e8b61ce469ea0e8e8c17e959f31a0b14e0982e812f0b74af36b9cad7948b361ba75cbd7f5ce46b41d745ad663c5828cf162d1725b2e9fc7a1f8a1798aa65e3f4bfaf06cacbc7a174435daae4d9ce532606b7a81ca60b61f0f730df498fb982e3d8ec4a5c658f453660f46ea6325b0487b2e062fad97e986d5956e3 (by decide +kernel))))))))))))
    (s 117 (s 101 (s 100 (s 119 (k 8 7 13 0x16d91a05ae5e8ebd6d1655e8991ab3657a9ac73a9c2f02f36501440ce07671c9244f0221769a5b18cd2e61ec09709c1620bfcbd70365056aff2f5824fb6ba905387aa3a6f4bcc0b2ad96aa957d9f4e0fe8f6830aa47038481e89eb15ba7bd2f361927f307fe44b819f3 (by decide +kernel))
    (k 8 9 19 0x19408950f658196d02cab844f823e6882c16bcfafca2bcb3d57f52cc2696dabce9d9c59b2bd2f0b9aaede7ccae2bfcaa9d7abe96c8cab8cc8f3b8c16a814b9d9e33e730e392c5695f95e9639259c813e3e7249a197342d3689e5dc73638195e39b4d0caf5e38c1528027faf8a19f309ae42c553e797a9fe3d2ce542783fa8b2860b6771b945a74ea22da27f9ed157e58132571c92bc736381fa45b8f016eb3e62582d3e2a95ea58e76ace4942cbc0855c0c06d0e0b040fb3b8d9a742ad79d560a49db3c1c47f9838965360f05c207812ce3971af38acb681e5b70a076781b85037080982c7782d55799565b609c7a5e0c72bde7205c1a3c1639b4ed61fb2d5f6579f9769daa1a165596dccf56ca626f1cc1fb5a1629f22da04e2b71ce43307f24a847d354797433e6b594d627565f694283f4808ab5489c4fd2067e9a5aa3ae089088a590fd241a880becd8ec8a70f95830ab82ff30d8566a993f059e6b5db19339771279594dc3b772a14dcacabb5b00cc4b81fa40f44b4134e8135c9da489fe4eb91259de5b9d56f954a9e07ab0b55d5c02acb9aedcbe0033eb0da44cbd571b8395956f9f51055c73066f056889958255e1eee7b94d6f89716ccaff27698115e0fcbb4cdec37ab2b07b3f5204b8182c972eeab232ae731912e00337ac144e0b69e9b55aa6062302fb320820d9005bd60b1b707d9b39d7c155d295f23d2ff32c6e55e2aab4e8232e6a93af6b6e84e55e0fcb5e6c3 (by decide +kernel)))
    (s 98 (k 8 9 18 0x1578a78c81dd78e596395783c6161f1e143b2b0d3697039d96eb97ba91f830e15775a96aa1b409d2ad50d7696d8bd465b56b42e143f1d570e55c2b5a978586d3ac1c26836ed6ea4a6dd6b7196d83c4f4aa763f9639a1b96a973e1c1cbc16e5f0361f2793435e2d685c2c7b222226afc3c397d2f0d86e38494dbc138f2f404b60b6b5ad4b318e76fd52eebcd6684d91b0189de54b92d064b0474049f66b24d7ba25957b997728665b73864cda6dc160b72e4b053201ce6e7f7463aadc6b2ed6550306c31880adb60b72c960f42d79c569932e00c5ab1384c29683c1fa7d3e59add78a41497a6152060959ac4d3380cf64a5a0d864a1360988a48345a030e55dab1072e592f9216bcd6b2da8c0c72396182a8c3af3f2e130e0d890d9296830e763bcddee95e01e031da8c53c28ac925796d95a1c3331b93bc487bba61bdd755be60517052ef73b9625795a389453055185c57837ca571db831eeab43a51ef4b433a826c485540f95bed1ef09178352d07e903e3275be40ef931c0d86a57c03dceaf37901a968361f24ef249d65fb54319a078768c649b2d066abcd6b85ac44af0b706878580071ee8752d86a57c08722c72a5004b0e723d51c92c082ecf9515de61224027236d923569c093ec6839ca084826c7e78130e688ad59bc382e0f09b5b1a25402d8d89826ef51ab63027e5fa54092d6c68361833 (by decide +kernel))
    (s 96 (s 122 (k 8 7 12 0xf48e607a9c38918f02c36aa4b80b87e0f839663b534e0e920cde1b4a8c5c56046a04c3626eb27b12d2664b83559d755c2f06e5d8e956b0f7501872ae47f9127280deaeeb63d69ab058a63c0bcab1fc1874901d9f6a98f7798b1833 (by decide +kernel))
    (s 94 (k 8 8 16 0x29367de655060451aadda1d101570903a658b84c032f092e71535c2a7c5e98bbac873953a1f4b4c8865de950f8490c066ae5d942d322086c598c11e3adf6ef43de944683a51381354c315d288fcb1db80eb95f291b2afcc0b14a5771b14d076a243ad89ca813c8dbbf0b205d52c93ae45816c5d2c97aa81b9733512e5a0a4b9e24f5c3f964404c147be968592d9da65e2f577aa40b04eba07a24d9ed029a6c5c26a081e499d340f503a1b1dd088a9406a321d8c52879ad14a1e40066b816ac6830e623dceb133e0696f455c8ed7d2591cf2f73a6cdc567cb65c5b17758ed10638666cb95e1d7c53160304cde99019528f96caef324499716a922e125a648f3ae618b1491f77b1073b1826c9401d336309a136eb3169161d05362c49833 (by decide +kernel))
    (k 8 9 16 0xc26460e13222b5cf1eca46962943c86b5683657ee010f841b813870f30b5c27b5720ceae2809c0f528176f2873124a89742f0be5bbf970b21a6dc00972e125df021640c6d3568d35682ce16ad0b99d42a31127c36ac0b62c33d48754912e48f1d709a94d0725fa8af9556cba5b28f7f232fa483c1ca9560703fe7d08e68950035489c82095d2e0b62c56acd3662b6b9e3858330b584d953a68b70b9c99772652afa5e0f96c705305b161cc069a40fab05973d4917278a68e55ab3ed9ba63350f82d92f5d461e03c1ee408add16bf7d50260325a2782d8be5b495666940e4844006d982d6b6ceae16d9bae08b782f06cac58738ad52a9e1a591f4eba5106cbb902412042f1219d7870bc19aab725baa3cee9400c96c16c5d2d73e7387e125a274b04bd61ce074350a86a120d52452ba590d3a48db24a68392e46828319eaf16cb4df0cd338074e191b0cf0bc1ea6734307d991a04c1c1355a61412d02456c347983a1559a441d65914a1659219d701a75d08860d4116c5a670f624cbd0b3a5abd3364459d3a5e187302ec79b4cb8e4eba0c6af6ac19c5ae418b9060fec52fdd6ad77e7a4d03d932e9683a05cc3681d9387a50e7a5d8f5283943681d0bc2e1c3ad0a6efc01cec70e1c3923a487019c563990ca1cb1b9e0c652efb940290e76342e93f90e6d5c0f5280b287e1c0f858a40680f0e1cb18a70e1c523d438741c8c86a1e121cdab02cab (by decide +kernel))))
    (s 94 (s 93 (k 8 8 13 0xb15fe81452c5dd69963c12c7dd74962ed378688738f039ac860b72f40b4058f700b7a9b73eb0540472e788cd2e0111c4be198db267c569866e7493809a1c8278ad3166d91592f032e60a8900552fc624aee135192cc61c09a24a3e1d8d54094ce3c5283b1b8e2c4ec690c79b254b12d120bc2c806136c655824595c0382a77a2c281ce463940396eeb4e16ad2ef63d13631660b1e1450e5d4a12604bfac172ea58870d9c644e404be1de4c43c355b85d484a8b91833 (by decide +kernel))
    (s 84 (k 8 9 14 0x14965a037876315a5dd89587963c19aa956b9866b92eecb58b92cc982f023d9cd6960e934cb52e47195552dab3dbc560d7ab06639b38249307322ae469360011abfcc1c080cfd98addfe991d2540a91ea7866e3408a0ab6ac12bc0680d3afe6b708b62e468adacddd08f51a3c5c15d9f0c19993019e4f323221cd43d474b275a2219e2aa344e503301a6de00dc0f8210228cf6ad6c5aa696dd689d78d7223cbb4811193f070c9760a95c435497658b44f960fd9d8cc6b952b3cac8cf284a5676a2bd9264e07d2d9c8b9a6b93c81703b53dad59cd862b2c6c5ae696468b48e7b6f98268f81d8e0b24993a95b925a9b1f2ac7bcde180c66b1fc545c8d813902763067a5825af900795bbcab0db8dd5619d8ccffca5710d5f9fcb561ef59f9012d4d8bbaea35fbb60ae37a2d6ac4172ab9f2c56e36c9f276b0b636a6a304f1e335e6f72efeac13c580f320751aa6c699763067659e5af04833048e6705a3d7698d123f0dab2e7093382a86af568514ea9e16583301e254f21778ed4da404663ec99ed70f7ade76b72c7f4414b135668b536ac26ded09aacc16a7759ed53ce8299ed3183362ed6af816b8ceb6c931752056ad59dcd62f550ced5470d138de93030259033b1893 (by decide +kernel))
    (s 81 (k 8 8 14 0x3e7afb3db394a3a4a880c42a02e009956792aff5b9bad4b0481c137582b4de1cd64305a9c6aef9c6265c27342d32a77074e1249eae00af0c46638593c45ae71a495a7b90275735d27019d58392135c0c105c3873e1facb3d669882aec76bddcfd75f35eaa9d89a9b3fabcae3275030439c354f5e8467d804b132adabb5e18930ddceb86a48b62eef9563ecb36bf3eb2089b1fe24c7f302603953ae14e04b5c6628b353619ea93a4cb511674d32c463b1f4d23cebeae10e99cc1e3b93bcd5e75a8d06fd703cb11d722c39833 (by decide +kernel))
    (k 8 9 17 0x6e4ef5582c528b243990ceb26e90275f573598d36eaa54cc8320505eac644b896c4f559447d5e57f9f391d97196b997c6ca0588cf69b0ab8ab118b0484162598d7215021e61cf874992fa7de40fbc9d654c73aa5c41df14ef207de74b82cab2c896afd165c5882f4bf4ea882a2a7f4759640f2a02568b2c89362c1120e58c860cc133d2d3aec5c885d3e9289c198ec679b06771f658f6be42267620044e9377bcd62a2dc7eb6ae5a555dae91d722c6ace369778da75c4b070ea4c7559d0225add58d4158ad464913e467992300089cd68933a323b522689626be46a666b96d3f51198dc7958e6d35ff038a926bf649c666311c6d5200b992ea4a552cc625f0e922b706a3f307d2e1372cd4d5f225c530200d269660b92f693a53302696559258f35b39a89c49ab56699054f62e6b5cd1e2a0f5ed584d0a1114b62c92e76ee8822524cd6d565cd16bd15222a5b8feb057294c56abd23acc795aed53c4e735af5212f8624e9472b9c26e5fe64b4492430200d7362d2a523d2c39aa7ea45a8918f04810062a0403ef33274959ac7c255f73a4ef3eae12073562e9255c5708935327b1557493ad10e70ec60368f3563ec70bac72ddfe81bbcebe06390e306703 (by decide +kernel)))))
    (s 92 (k 8 9 14 0x12d19a2b43bfd7458a6efa29387702629bc87369b03bce6d41b0189d168369af5817884dd669493c72670608fb2fc43d32d5f5f65af2cea4b9833a2d3223943bb5604e0779148930e29f778a44bc040f463e4f08082f6ab1eb6ac0b62ed20ca392d9e4a54b3e19de76b1593d32c5f243983341f8dd2e48324f21da519a42dac1943ecc87af55890715da76fe0f409befb547a2ddab2d0605a355a91665c549d7d2c7689197420241a676f3af8354ab73c8126b5497019b1608ad12c73578954df645673a5e064e4b448f34b7a0e703b1ee436a0f7343021cdd3d73a7a97237696b4ac90629b3c80650d0be596634269e34129fe418238ac5361a681381be6c94fc6ef6ada6dde29c1c8c736302cab1c86d11e921f15ab1b5a91589d532b15e9723781e76b25bc0f3b5b137cb1fd595016a5d256953878cb17a5c95ad0bfcdac8c1915d0e33222f7ad53aa74d2d568f8a3ce9795a24ce993115fa74bc18251fae2b48720c43d554b14986aeab62e06e3 (by decide +kernel))
    (k 8 9 15 0x45a8b64e296ad0669d3d072c9da839f0d193e1e944fa21befadbed56b53bae4e440e6992ca1e4f835c91754c1d52837a9187302f6b09a0dc54194341bf4f5c3c9e1aa48824e063850b54aed12457cb878732180d56e65db3c3abda6ac06f0b4c500cb345d2dbbc28e5c484983381f278f07318e1f898d0be5218a50ef4d5816c5f24181b686935a916832cb54997b38541b559930da24d066a67c178534d5685e20ca1bd4562985eadae95e83bf0c3257f36e337064344b9139f6e2442d111a4d5a0c0b01ba5d344907093af84e78357a042cb243c1a6532b4c5bc25b82caad571bcd60d8b14c377a25698b314cb74c8b3aac576fc1d2a8e1d2c375edfc2461ce0763c6280b32e9c1e21ce46090ef07e50ee05929b7c2c3ad02f9ef41cec60a1de46e59658816e3bac6a7961cef6c51068b4b20403c2d561b80c3d2ad60a1cec79925abe29d283c1a21ce4685c29350fe2d0fcac5ce7d62b0456b9703450eab6af22f2d0b0e60cc86f1ec41c54991110b07480b43bd4258f44d5e2df8480e7036acabf4a2d5e4cb686c5830773f730742fd50ad5ab05cf84c217e5b2da1b1755faa103016860d96d1de98b8ae960ee7dac9e0b77b160cdab4b7490d1afb5ad6e3 (by decide +kernel)))))))
    (s 100 (s 99 (s 122 (k 8 7 10 0xfc8908983f2e7c974a17f27001359b6792de9d288dd41bea856deb58e596d8ed9479e1cab0a78a4a430a7a7a578b5db9f25782ae7bd209c3378d75e2d3167c91ae55f95a5e65cf53d78a8d3dc8102fecc16558aad773d15e9a4d11af3c1f8ff235e86b28d374c56140f57b582f452f1b7a9cbf1872ac36aed2ac1d85e6095ee7e1dd68b06723 (by decide +kernel))
    (k 8 9 16 0x23ca43823c88d1bbc01b30a2377e0e4fca8bd08cd34049e8084339bc5c782496fa4d936032319dc8d02705ad6caca85e10ac9c4b22603417ebc0936012b4d8afd5c0cacb2bce46bb7ef2534b9f6cf328423ab0dae503746220723dac2b1c8e69b76dd96ad31da881792d97af54fd3456988e6b1c8a896033cb9f54c912c5689e1c7acf205de8f23c12e2b15b85d9901ccd3430cf24798962b5eb11f2c7774d7302607718836498b7e591ab3e569bd5cd6a94ce0d1366091ed6bc218668b52241c9ae96409fb5c17036ce2c0cf6c1f6895799ed9a83ad316643513eb2588c15782712f1e0e976f255e7230aec6f983be5790712c36c1c09a4dd3d0f5904a25a16836485df048a0c964d0f1896f92ef21eb8188ea69571e2a7eb8c88a181096f8299a694e4e5e2b4a98304685e074cfebf6b9241bec83b5c93cbc090382ef22785f0dcf13796e00d47d7697ae6dc29a9c61126fa014f1e0c1d14accd1214fd687230acab474bb37b646a98cc9754f5655fe419d2ead57f9ebe46bcf4b6c8664f95c054b9f23af2af57d64756bce9419d0e13b9b1a270ff523ce55d2f82cea607635e60c12c467b4bbf289e0381aac454f7a9aec707ec9640688724bfad51d3b1af3218ad0e0adb26d9d2a0e5c397cd227cf8725919574b69b3c8d7988c2b7c830b2a725ebc1965cd64a2b5440cb9de66febcf33503a50676369b20cfecfdf216bc763b319a678dfb3958330655c16c3 (by decide +kernel)))
    (s 119 (k 8 9 16 0x2e41ba3379e4198158d7204074416b964e1f8fea82d0b022ac727ce9580e40e978e56b3e68ac2c68b674561a29f3453e22b0fab9ad956b9f26f1a74bf417c266f0a1f3cad72881ec9430f33958aa3b23e6793c816c93e60341c1b0ec60cd1406e1cf980de2e67aa5178bf832d1489d13eaf152685091f34533fc55289058f329b4ba3af3e416249b63395d905735aa9f7a502639c38565370f058534592e081f04ed20489f3fad8655a96cb5af2cd1f279aa531bd523cac2b84a52b79a2ef6993d1f340c01b0c3389cbc1895b2b5091adbad1a8cf99e648a431a2a0452c59ae68f6074c54b3459e41025df2ceab0dbddc0e47602cf06c973ca933cf5723566e36e6f8e88f32deab87c0b32e066bb85093071a2c3e417839af16efa3d19beef96f558e6af00ea958b324ddfa7122e7a96dba71264e105905cd78306763a9ab48c130d1517f27cec3654f176bb2b91a9947bdbedb3b4d499d069ae4f9a715a070af06b2549a90965370f05e57690a013249d2e806a406a96a333db68b04f04c9aee7cf06eb77c25cc1d8c199570365a2b0e10652a0998d8a5a69a2d3818132d839730cd12b783c8ec6d92206456d8e06cad405956290206f01106fd90c89f238188fb32086c37ae952f45ea0e1535aaa25af15af5c0c288767fcc1ff2058552c8d2f5596d9e062712c36f9d12ee95bd6c315af7c1c0954166b1da07853d57a13c0bb3036188f12c34886ed7c3c8d1856d455af3 (by decide +kernel))
    (s 94 (s 96 (k 8 8 15 0x72b2d15af58162b74ba573fcb2581f930078ffc4954c52054309a571482f96eb40b7270b1442abf4f85a5dfa6b92abf2ce6ad3a6b92ab02ce98295216a17e792d81b0302eb25543c1a252fac8297731a7386c29e4b25b1b4bbe081f8f568fca0c81c8c4b11fe5fbea7f334ccbeca36392e19b389ce9c2db38b72e487ae07a97a2efd98ee02c6275190c1255a71b7cfa0e7c244783a5139548c2b (by decide +kernel))
    (k 8 9 16 0xa9b3957f50bc52ca15f57358cd023e2a85313458db034a9558105417d5e57190be32178538c9b7323e5e5291972e0bf1f2d9be960f32d944aab11b2a5edc44a90cfeca5795a26cb6acab54da50b8a2c89c4bd21da535cbb488da80b066a96bd56e092e741382d5ae606ab3b255a6bb388d4b21ae4153c83744534198168973fd323c4f891b89f094e49cb52c33234b54a129f5b54f0660fb382439ff4e168b7d4a91739164e06d17a72f927f92a067d588ff2e7f66b3632aaad52a788dab82d9294f3d2d9eeb86da259a95d82e71b54f2ee59fcc1755a7354a9ec496037525cf078c4608f3f3d4c3227da725e12a06723ecc2d4a452ab81a4228542ef04236ac4b81d283720140a0a433e055a480522e5f0a559f335df8e76d2c96e08124af5015a2b8fcc963352f4cd9614fc1f372f735794db3ccf55aeddf8a39ad66e254795ea6afd4ea44b2e78953ad60e060b6449fc9d34e6890a7b932a581f8cab4da75c4aaf55a75c4bebc4e0c1988ef229ce0902ff78e11399a24449668eedebc89b73aadf2889c840e36c1cab2e60b5950559e4c0a52bfe623d7a80bfadabf2e13b95135a4dcaf06d9e4bf55a4bba97030553ef379959d59578b6f2a5ce706240cf73d7cdf0e562b4ab0aef6db12bf9e40adaac32cb6463ce960697a54b72db3d9caff30305b22af5607d03311c17699bc56a92a54fc023f2ebf2b4db25ca82b64854ebd4b2b818addcc339c88eac182f54a595608501966dcabf0480667ce86837e9191be669f325f7304cbb9e401edb1c8e064b546e6b395c0cab6dbe4e5c06a966b640960cc470b45bc0d8da1b60988cb9c88390deb (by decide +kernel)))
    (s 124 (k 8 9 17 0x2768ed6c8092e09b2b54d721b7cd113b53d259a24360b16755dc748f95445cf5208972785306cad487d288f0a9532631510f43cc2625c8cb6eb78bf0e595ef234c851f2ca37b860b5982c150e47b5857c95e01c86c9f0ad04735929a6b6d56cb47202ccd24791ab31c99e27129af5305c56f91555a67074b279b247b5c3ede2a6f5c9d7ea7a21af381828b0b684d07084a4bf1acc1569e0c94d2bce4615d8f979446298ae04f93cba302064450e0b1c9288da8536952c1a1c1685a214a9a14f1c2558f413de8bba702989a1ca94f94a9f8c474b4cbb324f2fe4d81a7c902705f666fec8536ae0769e2b1f90cef7dab1acd69830acab45b4cd6137404d316b639ac6990dd0476cc16b936ee982d0b54d2c171cd56a5f93d456637cfa1202bdad522702e40121d58e4abfe5e9c563921ba9d66395a787e0e4056bcdc68a04450af95b2d17c51cc1614ed205dc7b5b25140814cabd56e55e5c1ce56276b1c8572af07e5c2e84562ecb7dc280757958e4abe8b4a1f05ed7ea202bb2db012a7e32ae878996604cc8f6ff49776e7c9a3b2853868f24f2b7cb139315b5057672f2adaa1f268e25953819f3 (by decide +kernel))
    (s 139 (k 8 9 16 0x451bef510059bc976b71abcc2bb1e4da38921e8ed5844bbed5a6c7ccd92279938189c950f82ff3037cbe4d0d781595649a00af31c8821e982fab65a08592b67166b08ab5e615b8c113c0839ac81346a5c0dfca560e80ac112e06190ce8e66d71cb05a0c5a23d40c918f3a19f36553d49e40a05ece5575dedae41f393e65366f01abc0638ecea1b295c93d5ce549c655bd3366aacbb79173e66912653af84058e66fa07cec67930cb6c6e392e125b55746395506ebcc468b41bdd4160b39a1c14e54a72f4c40133e655853450f7381227cc183d969f7d1b244b81a27dc7bd0d7923aac1b3b2d71e9f144b61b8bd58e7403301b8b37d9f15c7e38278b37831698e7af066fa2b39f2a6b8c19d56a5dcd13b244b93edec913e08f98ad114d7ae6dd192c06f8e6b21a6dd192e46d699067638186773adc2b12f2c1129becf6b5eba26cdb20019b8d79c568b6744957993a6de45d941843441d3c2b1c96abcdc291379f82cb692d76fe5bd32bc29a2c0042f926d95a7670486c0c4e8c2b05a1059564925ead9740d3c5822af1648bcdc7e31cc13295f036dbe7a1aa880a2bd79c8f4b (by decide +kernel))
    (k 8 8 15 0x5dad7aed53e0b2da0b07ed60592c1e4ad44b05a178bd912e160b818304059562b4abd365b66eb460f424e035cce429a567cfd448a7891260416bcfa2489e493e6e117af6911d9dc326ce7ceabfa966c97a24c65eb72d52a7893d3d3d4d9d96d1f675188c5982b2db3c1e0b7a86cee1799736513b2592d4eab6f12e0e8af3440b6f055e58fc68071bd7232dacb57da9104f91f2817b59e76f5e49c2b05120582cf9e571592864ab2c8579da9c7cadcf96815e5cd6bae50f2bf55c6081755b2a1e1457d64af71fd63982a0eb7a80f7ae470b27dbc0f842b649cdada05d56aa5ce96c8ec6cb56bb2d57f4ab4892371c962b40856856b9abd160ffad76c8cabcaf4b (by decide +kernel)))))))
    (s 98 (s 99 (s 120 (k 8 7 12 0x3670b029c1299c3892426449c751f1685964efbce8ef2554344e1f6a4e85bf3adb77a89bcab091337b893fa9578344fae0e4fb59acdf87359bd4624e1813848e60a6b2a15bea55e0d19abbc16e0f86c36dad366b350ee3ccd5860b4db8325e0d940937d0daf9299bac268325e0f8763 (by decide +kernel))
    (s 125 (k 8 9 16 0x8972040e83058507a3c536ea04b3552e6ba1cb5dbb7c3c34a6ccfd3c5ccfdaf5c19240bc17a89ceb854bc8d03d92d3f5b211e8e898e76f667d58e4182d122598d0be32233acb6ecd5266a25b4c14493e521d65b7470cdd3b5c7309aa1f364bcd1c36140570912d29a240fa7d5038564b44e7505e66280e04fab9af16e2e734ce1f85959373d86a9c59dedc507471705498fef171409eb3aa775da74fadf3865e30a6a9110e8f582de66d2c35fb1164e129cff359fe2502cdcb444f4a07b2d1f8e87f9c239f247b64bc272b049501301864eac9193bdcbc7ce74230adb22754c130495396092c9b3448530546a5d96c374f9ea6817dbd136e144489f8c060e8c5ceebb6c9b96889f478f0669f182c68b5cf2da0361b97af02b5adc68bc5d4965df6811cb7dae7a577dae785675ba8b712dd30713cead21402755b651546c730a78fdf01990b7535a2429a53e4e27c6d944853b2fabd1873 (by decide +kernel))
    (k 8 9 14 0x1d5486a150cf33b582489b24428d1b3e3204b3ca807436b68e6db7c5c364b24478cabc1a6472e7882c9d614cd7d42b0e6a3c4c23cd1668b80187d36b88857dec006a902765fa8f0428dd44eeb958e706d90a325861ccabbad4b8ce25c08dce27eb3ac2b350bd6fa182d1a2f1ebe25c1d66b430274a44e4ad68b70f991279901f0f128a23d49d6a342f1121ef092a5a0a63971a9785b6d22f095ee07dda15b25b6dd76598deafb409afdde542b3c1b0c326e585339b7fdcef095eb4e139a2b8ae6e5f8d13678299ea74e709b286c94f35b6db3eebc20a74a01156ba59ad170b84af225d7e3118e70f8901f1e135a6575d974afc2db79fac08032ae94326cd170b5acd32c85c24e66b40fe90ac96d9614d46758656f510a6ce135a15cc94735a2f9caf51536682965dd61cf46c9a035c299267dd5964a17b8ae61c48090be6f1e1270ee37a66ce123dc4867c23df070933d168d3063dc86995d70943c49cb33490d125d6036cbbd306646ccebc47ba2813b225e86e5a2cde3c70f4dd6ef6543c79a2682260b72c4725a2b9fb95e05f0423d06acb7788f447347d305f0d7a20d33d911d1335d1358f36dadb4499a5cf3a1e7ea2305cfd1d0fd5323cef30788d866aab66b1af0195bbdcd1a6e953c09f0d14192e33568eb72f42f371f8e125b608d7447346ef5094e6b0c9dfa0135435a26831e6fb4e84af2871e6c30e763 (by decide +kernel))))
    (s 119 (s 96 (k 8 6 12 0x5ce0e0aa5dcaa978253666cbc7de4b9e9d46a5ed5f564b50f35d0ab50bcf3ad1d5ca91ccd41bddf8b834a7639ad14768333bd16b9e15aa4ff1da74ececbd1853 (by decide +kernel))
    (k 8 9 15 0x424886a3b654a3e15cd689de143cec63b50f720bc66c778a4afea159d68a7791689e255fc91e625c8dd68f723f5409fba3634ae759a813067ea07c0d3afd4882b865529b33f5223bfabfcc77f21de3b40f602b9adab65d10c36495817190afd5940be8a27d5c642fdc95e0cd1d2b2d9fa3d5fa0ad29fa8520d82d1f5735de473799a761b9235e25b02b4554c9c1804f473331ae477852274694fd42996d5e04c33a3eac29a2cb7b659dedbe77b55894ceb7cfb77c993039ab17eab2f46e90ac79de4ef4db64159a8500de27802764e327785011cb558cc11d6143cd86a5a2ca3cd947be736489eb9d1e5eb9cbf3980dd5af55627d61001d6aac4fac25a4799780f46e5ae5caa8ef51afb6aa6b1e09634c76e5e076c957b1ad057032cb2d8a7f91a7f4391cbd79a761f920a1c8378e614d968e78bd569c19196ae898cd03be46885ae7eb9ac9249d18e419853eac937912f4f5369bd96ad458e634ec7aa058a25630663cd720b67066eb6ce096afd7f325833627096bfeb85e00dc09b0fcb448274e45fde0744d9fa72202e57148b69a255245c1395e1d8d1207f4d97a7049770480dab66709365d0e74f8a45c8e1289fac08d581c56ad7d584dba03926cbd382586f1feb6daab54b8e658160751ab5c8c18034a866f0e57dbc12578754ef23419b4dc680ce1d13b18f3f4827d86436f740724cd709aa7a53b2f46c922aaf64ae01e15ae460c0a7591e7922b1745b252ec6c347b9d18dbc8f352e460cbc81e748aa598d53ec9913ed5552febcb6ad8683 (by decide +kernel)))
    (s 94 (s 87 (k 8 8 13 0x1c95f873db2b15a8cd6727782f508d0b054bb4cdf69cae1305c349b05b4ea5281b966304954a825cb92fd29dc132588e94b29ce06c51b33ad95cfb24449c2857e3b183adc5bb2a8cbdf387819527058e5a2d922d2b8dcb79a8b8311f8fd209da708565f65d5a4dbc953b5b282d4b84c590520c7992d2a22d91978f0519172399b27e261ba5fc36198372cd643f74cd8ff2e331d6668aad6c765e2449833 (by decide +kernel))
    (s 84 (k 8 8 12 0x31295e73678508ef371f561d7392ee004f09d6a798c164883ad66851dec4c130b05e32ce99d0699f658508e7267b20a3ad4bb1b6d1ee212b8cd3da2304eb6491704c76b9114eb3522d89a663325c66e56040198f480b16598d31a65a80ad4b91acde3d678597c7cade446b34ebb19503375a079d5e7ebd8d0ad4b31aa7d9344991126385bbecbaacb3a67b54a32689b2ed69de441262324dd111486ddf6fd01196834f6f56a385b3833f2c93e5f95266dca839b39ad90070a2aff255659966af9ebfcb51c283322dab (by decide +kernel))
    (k 8 9 14 0xbcc2caca04ecbebe6b358a2ac160b619181e758952e15b13dcc11de15d5e563900952a05d1628c37eb7da04d499b3358c8570d802665a2e5f1447eba5026a31cb9f278e6ce63ecd9705f0e1397be42bb2f8f061935f195cae0eeb842ac68902e07a24395c281c2b072331a17c5119aea3ebbcad0136acabb5ac917d3ce39e335c8c1d779ce0901e8b6c8c1d654f562ad6d58bb976405aab9e62c8eb82e66d92f227bda7595399a858315aad8222eac098332488dc831cf10d5b0dfa0db84df34dc078b5386b739ae4cbc5a9cd6eab9cdcbdcd5620c61b4499d6f993b57b093276ace607356bc13558f0418d523c5cc571189312c93954ca5066498da230da75e1365acb54b44c9711b9f25bad6ef7491aeb56f71e57236e96706663fcc8dba59c1989382e076b61f309022ad5275036ae95cf54df7707582b560cff3f935df9ff20cc3fe5320cf86e592515c18c16c97a658d537ddc0333adf2479929cc1aaa48b4ae36b7745b74ed29952f2b0670dab62609808952c13583b8cc70a8954991139a67b64fe39528fd64be56a699c0dabfaef337a6dbbd4f84b9e63d5b1f0ff255d285744c96e7825697942c46837a896f16042ceb06604fcb (by decide +kernel))))
    (s 124 (k 8 9 15 0x15baa04d1a2f5fd90a68a8ac4ed7ab71e562b478c3456f563ca2639d10414ee6da739b2812d9d555a2b1371ed6b9ea1e1a4299576b8a6773e57691e3e408e3dacd215fa87855f962b6164a17a38db8970a5c9e36ed727ec924f0ce170a5b13657399e10a91f57958e7f320cb45b14148b27caff365fe4099535dac5f54045604d1aed82f6b874e8be7b1957432cfd416dff96e67b4aae9b2b2eb7722355fd70c644f7398e49e57abf467126dfe96e67b4aae9b2a1eca14d94ce87b8f2ba66b370f25f6e4b670af6b2a34dd734a138f2b2a70315ba25448d5e2cab3247d5926cfa0149215c8c86924eb45842acb91d5323ea2b5393b331e7c953ccf09886cbd1a2f1e5cda012335a2424916a9b3c8f1273359b09d045a536ac298ada505b1c8627790a52ed6cb4743418e4d4db8570a174a00d5cf7198cd42f05a07350afb3659b3ece003e170b831e8e94c04d3bea9a6694ea94eae77e3a1fae88381086b9683bc2b71d8ed70b161ba1f6d939845ce13bdf08153b13722542d93ab0129d520d180f1aae0368763451ee8a23dcc0dc723454a33731a135f8e5f9090298e5c6d5af3 (by decide +kernel))
    (s 84 (k 8 9 13 0x72716138db561500d36a2f176ba1129b48b91caddf8a479136ac07f59ad9213e281c120953f4645c8e1d04922dab02fb377ae4072bc7121968932b6e8a6df6be2db6d57c209c9245c96caa78b2e85691783b1c30c9f4eb36122dabfad724405b3345fa5ce874d97d6033593c379e2e49ab0273953b5e0e8c0efb48a4e9b48bb5607fae46a65af01813a270ba00f2b2744e29136ac0ff5a65af026ccfabfc9dfe114048c76a9e0c05fbc080f2304e172da6ce56a98270b964d9d13b1c96aaaaa315bf7ce689b300795c3e98647f5927462c9c06458880b19a9b4a845b0515a55d93223522aa6335d30445b651a59322a2763c18f384a2c8d536584dd14aa301a2f1f8bc9e2e4b000feb24c9e5486f73da3570acd4ac4f2b23956af99a25bbd73140694eb7e94fd045a536db4a0315a458f302d32d781eb380abf4f14960e67e9e2926bfd20cfab02614c5683314882ba570593f172b0ce281c6845e0e55472302d26d9745c38f3224535127f4dd2146a24ca9de64e05d8f164e0786cbe3e564f25c260698302743 (by decide +kernel))
    (s 139 (k 8 9 14 0x8a25182e27e115cb11a2750b670ac799a4ef22db68e5cf95f2ed41a784d947264dc8d234e19a20b409c97ea3c31a97eb6ba374896d9dbece15c0ec68b77db03506d735dba3b1d8b1cb65b38d79aca1c93f61ba958cabf18653327e2cd6d646fcc1f55a6693ae458c79e24ebd6d234e1bc92a8572322e86cb47b3fad9dce74e164f0a0c9ab962b4e879ed365b3c3364b83a64fb1cb8d8206860cdee3b1c9305bd592c9e4b677063066bcc96b9e5eacb469824ab4f6006f4cdbe8dfa3a659c2f9428f7f2bdda56ae812cd99d63973830ce8c1328e419b963906ef4fd7330588f86ab4016d072de9d90582c476392c72034dbe9c07c71c92d06e05e199a40655853063b89f37a2e365aaf8b9cdcbb4d8d1252d5419a8df5b079d5eeda82573b87af062a81dd264bedd66bddeedd3f1387dbb29d586c4bca63cc183d33aceabb246b9966a878106b89775c8eab4cede0a994a735b2cde75d7b8f36573c449fea34f1d0c93d50096ce34e6f74f1e032b2562212f3518e6eb094f25ae780d196d1ee19a1d8cab34d1fce44c326ac4dc8d38a94fa94b86c40e66be479ba5101f8e148ba1b27f2c4d0895cb5e723d5cc8168d0f5939842fd50f93977da7495605bf3f544c8e6f74bf72ac0982ce53294e6b4c8f34cd0ec60ce2b (by decide +kernel))
    (k 8 7 12 0xca87fd4de546567a327cae63550482d31b73bcf16fcbadd24ac5c968d35e2178b7912feb35d398bcd773531912460580d46f5f793014f13434ad968f75ee07caf5e04ed2a78ed2209d79c082f552b8f04b6da8400bb9139ea9fc8b38596d8cb988e1b05b7bbb248a29a8e474355bca9f8b6c8310bebd205bf351b35d4ab275ee3cd568603cae2b (by decide +kernel))))))))
    (s 96 (s 99 (s 122 (k 8 7 13 0x834eb4e8c8fceeac59aed793830af32e0735d3a255232c833027095f2735e009d1572019b0f062a24d15b384c790f406646b5a2e1e6a2dd8b349a64b1c853a64b7a7ea23d488c2959666c3af07eb279d093070e09d64370fc0869d7e1871c834316724e6680d7a6243adcb3482b01e7736008c868ba3f19a44a4763 (by decide +kernel))
    (k 8 9 14 0x32bf72501928370262b6941a3819650fc3c66f510c66f568c66fcd8a7564a87c5723850fc5027995ad8b0af16c893a6174ba188f15ad383a04b47cf2ae523a190c11efa7a025ac7a05a21c8d7e50e0bc40e3962e6bafc4e886a1e558875d53359ac799ab93564f82c7b8cd3bd0f88720b22c87ea224ff5f1cac8e87159a9d70e6327b2c9f54c79fab2a1675e6bf587a9dcd16eacda7d5eb549a83ce9a021c0e94c866ad5cec86d66f17666b4a45ed7cc86439c339595eace9cd62913e844a822c87ab84e7de7ce23359045d0c2bb1e24ba788c9689f4f82c738a53070b120cdb3631e62b5032419d0e2bc51efeac9d2f1407b4ce82941c0f152bb37bde93f466d8527f98e694da6749acd399d1c80a78d0c2b2ac13a78509c13d9b2c0ec45986fd98a3a735824bbf678f64a007a940c5dd643f593e97c61c048f7d3d0f11b27112fa4c4c1ebc0901cb3acd74f73c1e391216159a914dfb5f56db825a9864384fb86699f02712950e724c334b54233a0e1d355a27224190ec769eafb4bc89dc6e1f198367a9fc2730e17344a8139a88418900d15490c28e85214fb5cb4542fd48623b18a687a88d86c571075fe6dfaa5d05d615957231cde68e240991a588cb2072cb160872c6432ceb796f49b17cd12144a620eb066c3 (by decide +kernel)))
    (s 119 (k 8 9 16 0x349a56b23eada409f2ad703c56ab4b2f1685e2b575e04d06c12d615ae418b90652a866694d36f65ab065174dba74da84c46ac18ccfabe5d383029a6de5e5c67697acadf990c0b63c16669d1712b84971164bb2c5674d8b45b8450a5dc8d459c248bc18a7cba6b903346293a35eae2b44e9eca89d2f098307c96097ae061962a4ad47321b87f1b5c13050cde929de629958b5aeac2b9afc6db76562e558f02e948af34df6222da261bd66c8b9d8ec06c8d0b9c991c8682b5eb81a6dc58678e1615d24b281890bf51a04d127ae066923f0057dce95eb4273944e2cf8b8ed3a72c142bd41885f96abd5cd34db43c288baa7495a74c132a5365c3f892e2b04c9e097ae06153590ec74aa00f5554e968e403315fba1f49bbc526342bc1a802f156b4a6ccf068334f0306bd057d9b1002a39fe6574f1503f2b415ed37ad506694e6b34f66005227092b817a325b2355022ad9efcc198532ae722911fa42be5ba45e81953a682eb62e125de2a6b21aa977470629f222ef2f54a3b5c924f36c1372c528588e57498bd260526cf60b498033bc67492e6b4e59d6fb7c8ef849173936e7b4098b72e724485857cb0785b8dd624058bd126f9669c062e7244a321d8c368a4524304e01192d73c81d65ccd54b9af5682efc08ba48bd7e3b18a428768959d170623f53acab91a670fe7893d52b900bb9e2b74bb27a11d2412456321830ddcf85bbc8b4b2c8882eaae590b2ceb066c3 (by decide +kernel))
    (s 120 (k 8 9 15 0xdd4973b3b85cd9e14bdc66a15da8abd4d9dc497a582d409b3f8b84d9497234d5a807aa43a1c43b47baadaae43a125d8f1342f207f1655a0c5513ac56c57a40a0eb69773bcb3c4950bd3053acd9ea8f7a135c782e126f3a725d8c7317e1773cd4d50789903de8456032c9a81615d960f150a05c8f4b2aed533a9b0552007098eabb51c80e2b862f810c0350af20ab02f4b71e0cb34a5dd9594abe2d0b05a0a8580c1e07b4b971bb2b9ac981e0ef2959a449dcd3582818239f818dcab07ca95b7314e1d285224eb239bc6e51d4a12597c5ea947e380935d2a66b941c0c136580c0bc4bd7107563d0af400f70039593e7214deb8a42b88d54ebc182d6ee4ae38bc4d003dc00d2b34d36c480c0f12604c1abf4932f44c88d0bf593d32f4d3223dc810eb8ac540f05b94da04dc70335351e78b656a96590e802811c605d8d8ba525e3e95cb92e94af4af4ae585305a5523fcd775489304857903ffb532d06f012754c06e2d92ecfa09aa614dc9fa8905b9d3b528ef505790e5826aa469783e5122a539c812c47235c634a75dcb92c138a53d4a539614d57d6ca4fb1b811a325800ee246435503a5e2454a919b0dd5365aa449eb3966337335962fab61bc47b403176379a07e214ef076fc56320dc265c152feaf112b54aec7acef9fe512c5c278b05ebc0f6962c26d8d06c35c8ab849836f204b4a62996482cd9e24826ab67f55c670340faaff26372c4789b0293175fae918c184df48539003719d6c3 (by decide +kernel))
    (s 122 (k 8 9 14 0x59a07800c9871a0370bb1e5457eb6745d1fe40829ab3daf5fd607f982e4b550195e969342fd3a2e9e40176a690af4f2009b640a00242bb1e2817acf56cbeded854b3c0cc6f51a9d302eab0503da90900584d9381371b07870fea60b8cf32746ae204a6bb1c562b2056e537aeaaab61b73e07f982cc685f59eaf47a5e0d728c1eafa5d2c07236db955a65749ebb4e0c5295b735cf1629ebefb9a6060302cb3fde562fd20ae94c6a945d2f470d5e6ba5b5604e4681072dcf5379f92f7c8a4333592e4ae790fa65434b9e04e2b6ce37c28e1a4a982d404e060ba9ea6293af8ce46c3302cb3a9c18a48fe97883ac882bb1b166a6df4527410d72692a78ad555813acd26f3725cc98b20569d18eb3678560b89a6d16763be604eaed4109a75c2c477b13ec8670644e5d8c86c14973210d94cf630a6f01238acd595cbb3a305dca47ca24433590d5ae752f4436513ae4e9a558e39fcd1e157ed709c8d0135633278a27c53acd361ab2a659c5902315ad581381e28b7d4eb715d0b4f07a9d49a48f695e288ceb35c027e583e8c2e46635eb0f4a22c2b5ac17958b05d4fabd6c5dd66a3983f289ce8c5b971b76b9d012f5c1d169d1e98b2198cf6c1d8a4f13d2cb0d875ee5892f3bd89866d4a9f6548543a0a3660864eb81cad288e542bd49b353e33ad8b72e104e8e9a4d13bd707b9b0c3aef4c590ec62aa436ff92a68fa88e4b82a4fd44ef5c0e46c3 (by decide +kernel))
    (s 94 (k 8 9 16 0x73ea24a4e96231dae4202b357205355180e16de429f0e58bc0849b166b3453c032e1b4b99aa9e2b9ae16002a32ee0a0a4d3ad4603d4a0f510f5b177590d163c4bad1df0da4ef12e2762dcb04f5f148b96917313a17899e5dfb3075003859a1778a0262c866395c0e44a0e48fb0d92c53214b25d9204c791615e644b94d6a0c4887885799a4c03a7a9e58190f732ac5856e5c964baa5ce36b9f83ec8a7060bc321f2d27062ac943c84530270c2bf18a448090ad0f8db4a8321dac2d167eae5c485287a2439263b56b7bf29aee09973054a0a5c9895569cef288939cf17a4a822fbb302f67d9b27af53bdfaa0fd9c0c5b96ab7009766c8e9a16eb5c8b9d9b2c8725d2ea5f8c42df049314c972ef82178685f6707021f8c464fdcaf6aecf04b006bcd026f37b934a34e69347bfecb3c486cf320467a29d7363f0c949967cf2bff4d165280d49b168a54dc6b128d8982d2dd32e4e44e75d298bd4984e76a240a4bcab8ac8d9ce448a5ca94ba503f1b968a0508a4d3a68206433aec659138922542d09c55052896891499f835023c6709f061399733520594e2160b85d2b9d112bf1aa73118a9aa9333cd4840d869de67a8d07ab8bd10e0e49d803dc8ea312c062a744a40942b42db6a8aa6e61719a7309a573ac023e52385257c02a75a0d92a703dd6015100783ad625d8eb6cd7052502b9dcb129c314e16a152b9623f5870f14c41d6134a859b0879961595723 (by decide +kernel))
    (s 126 (k 8 8 13 0x4ae9f4fa4b9e1b46992e96230da5df164a9741a3e2c1d3ec705e295cbb8576af14af08f3e50da0742f0b64d0b1c23de14143c3c8e2bc59095d9bf2e0d52e747a8e7495a870eb5b4d4bbd2539af54052409ae56b0a7ab14e97a11c10f381aa74f2026b56387919a9b7d3de54be0412366694d73234f5ca0e9287c73c7091385a344b1ed5d2c8d29853c7164657881c56e9783c562c799ad0c0b95872bd3d93a7e3f13a7900592d8c96cf0c8e2bc5f3e0d91e97835c81fc78118b19b140743ec20f57977865e578bd1b5129de45635ac2b (by decide +kernel))
    (s 130 (s 87 (k 8 7 10 0x4693e7c1e28a862d6887ebe11c0239105d2cab94966b6944a4b1184d62103afb3eb833aecfae0ceae774b35f8e170a4fc0cab5c8e2b4cf8914a1962c8674058387220772833acd4898f3582dcb04f9c330df0e2342e92a08699c0cab5c8c2b (by decide +kernel))
    (k 8 9 15 0xd5aa564bd3d736df4e2575cb935c9d7aa15c5e652bae60ee4e4b418275e4f918321b8bd9aa4e7ab2588f76d5422362e8ae5e83af13502c2bb35485b56c5b2c1f1039ab1715e369f86056b59a44b48768921e83b9a87d512c268b7e185e0e122dc26e032d326362f160e14b5d2f658f5a7ae6cc163c0f0a3ae540f060749026268a8747a903d31488d0b049105fa982de9cb92cd26587c4496b91d531e70f299781850cdd20a42e156f0ca5b2a74f4be532f070a958242d0725d0da1ba5a2d8acd4cbe90520f064b6c89b5b033f4e963903950ac96b244ba9e31103de60b86685a2d5493fce9a2d7e597572af5816c5b29977e3244ba9a2f5f443345b158ed7bd00edaa41d4cd645eefaf2c625670364c302b5aed2c7acd64e96836563e930ce1aacc0715d256ab3d5bd72f0d5ad08c88381c3a4c7ad4a9b7b241857dcc66c1c297285a2dd523f4b35b8495c15c9ea8968392fb3436599dfa9c292e460c9bb6c35fa67b40f1c818510d44e9e23ecd535685de61b93f4e9de7ab7a02d8b5cf578610d86f15d6d6259af5d4c56ab381852d754c86cb27e6596abd2c18e7163984d82d8b851afa42747410f160bc54a106ad6b65d23a07abf583f4bc8e879de64fa499169a9aa60f42e9589956b12c8715fcdba690a8120a4f3af091bfc109783b9adc56f04c5ea5abea48f04858a9d711b2896b5c0e5781d026f9f8fc3cab16999047ad6d4e564f87063de2f6562d690b148a62b0703608ef62c56ad6230ae6b (by decide +kernel)))
    (k 8 9 16 0x5688cc84c8c1c25e80c9fa9958adc1c56b921b024b15b4466657834bbce9d33278af144779d0f4cdd322b689f2b33eac28d5a0fd456e56042c56bd78127cac8cac56e0f4b5c90dd9bd465ae78f15a3de8456a342d0709c3c1507bc95e2ed6129dd048fab15b15ad615b27956fcc8975ae010bc2d964f5bf0e6341b043b7080699b3c48cb35988dbdddf985ad64365c78fbcfaf2e32f5e5c43df98ae25c42c07698a0260348e2a21f9a78a6a63eaf955b9aab7fa6478af15b2d59735ae07ca696e707c48131cbb76bcd82932c28b93180f32635061783c56a318957ed999e3f5775d960943b5f898649e9da9d6d59ced5abd8b9319cecb5cbd6a309ba706abd01490f0b0c8831827bbb3720d5913e56521758ed0ae210f21859865c4d2b4c598275fabd25766f99eac870dab12605f2e9ed2d5ee749071e0b8f42f1c7ab8a43c074a4484a9a424efbe66ef31658170357315a5d581365e3f326de6b4e6a63eae296b0ad8b (by decide +kernel)))))))))
    (s 94 (s 99 (s 120 (k 8 8 12 0x7ad1d328454e7c80e0138cde4abfd50f94abf2fd625e2dae3ad0e026cb9a6a483119ed32f153b55ba264e28070cd15bd2ef2540512b3327890e456c582c923c39d8e93c02bc87190da6acdd6f2cff34dcf6f57f956e41bc439acef9d253b892ef09a07b20a694fd62908a9ebf5a011e2666f978ac1cae1e46e33afd3c0d5cb4a4ad27378b8ab2d8bf53a119971c3466f7123a5b0c73f48abc182547eb491cb8e4bc4c8d2e8b4c88ada6c3ad332ac565873b1e2e527fe6ef3a1d624e0b (by decide +kernel))
    (s 125 (k 8 8 15 0xe513c9367ab2284fd5c250f1275bc7b2a17d9015f9397b55915c588fabcac169ab9f54859248f0465ef6a70f364dcbbda9c7ac46081e12277ac4b81f285fa59942d52caa5b8dafdc587dd671c25eaea4f4ace49867abc977daa4ee6f12976cc92f50311c6db1be14b4510f5897c384f1ec81d6eaca2cf6a95e489e887793ad336911c165ccf6a90224438c9d77b72fe06be159856036523ccf85d65c7fc98cc92402f05eb566f3514d9a8e1d8d072a67fa887a4ee25e3ecf170eef24d9e179b7bc85304288980d9728005e8b97808e6190bdf217c1787b950bfc9f66988a032b85f804e2bc1e67ceec453668b83b1956497abc9decb67857d5fe55bf2cd703153a3da033db63418ac13b384c4b8a8b328903a2e6a3868bc58f8619bbe16cf01866c655873 (by decide +kernel))
    (k 8 9 15 0x17c8718b39b14a34552430d507c7b8d2e7c349a778ed82fd5d6e962304882b2ac720b15c4f1183acb4c7384aff26b3559c51d6f9a2f57a8a7f4040afd2a169cfd21c85641d022dfd7f02ab2e0b451c8e60bf4e3732056e5e6512e78f678765c2a354867865588c14167a8bdb55e929ce54cb2ac4875a2b650596a2330a759561ceeb52c16f9df2c5c1ef207e52262d07d9444bb8f867b4f69934438a78ad8b9ed2e70f528a96097ae0735829ede1ced56f2bc378ac3271403e540a0393456fca73507bce540a310e6accc9c531619128db6de0633e3de7484ef444832e77590db6dde8a57e0f5224f328712cc9d1cb92d16c815924741bcd7ae1c962375b00cf45018315d3f55482bb2853ae24e59ded125defb706646cceb1daa785e494a4164912e75ea4aa4bad34a857704f1e74126e5928a5c8863b5ca0b09a7412e758f365aeeca8582f092e7507a96290a2188c544e5dc5410af875dd171e04312d1449bd7e3c7bb81e89f6d1311d3ec8a8f08baefd912eeb45d6f8ad74553f875cd1592f5897e38648e88dd6a30e763 (by decide +kernel))))
    (s 119 (s 93 (k 8 7 11 0x1068e5685c22b1fe55b9e66b83fe4ab91a0d16e8fd72019ea449c8120983c5302297675da248c13726da041912ef68945302297239c82409a9e240cc460973d4acfb951230ae92a2168305cb99ed466b91c0f528a94d9225d9d060bd5c0f0956e5c9ae125dc048f73ab606881d4763e1d875282992c401d8812456306643 (by decide +kernel))
    (s 84 (k 8 8 12 0x2f22b75aed82290264b4ac88629b23ae4759d255e16cfab2dab84f9e45091553c33bafb204678a60f47ab361a05c391c2a8ac8aa8d59c2619f06ad546690c668cdeaceb14b560cc068be7a2f9e45a2ca85f35f1220c990d5bdd6096ae934c80744e97394491615ab36ae9572b9ebfd99a886a32603449d34b0481d2acb066c5b2829114ba54501c8ed277c1033a4f055e0a2c806d59568c1ed4934e812d5b2d3ab3e89357ecc06cac5d73641e40cf35dfa997cf64fcb87a58a90fddb9e54fd235b26837cb3c916c4c56b9258701c30ad12a5fc9dbd9763 (by decide +kernel))
    (k 8 9 14 0xcac406c776705ab149e42bb9e852c9a29072cd453058f3c9a77b2d1f6415f5735ecd4553f173dbc4c4cf3e39af721370ea309a3de8917c705d8e15968bb02a0751c8c720716ed5f0f3217c6d6e7742a5932a6db20ae32179d396ca3ce148823baf268242f366e4b18e42f1c80e1b2e46cb64bc88c72c7ddea1cb6acabdcfd1ded429b282cd54bd8d52273440e2cec98e6b367fc60e6f98cd4a6758cd6ac13244372c76c948d3ac5365058f344a90cbaaf1dcbf56c995d76588c199ad919479fa7d3b4e4ed4238cb5e2b44605c121b0d20b9faceb55a276a050968ebc26e5b289220997722197305947be731572ec725b2d3bc7839119e41877a364d96ff77211c79e735cd9132471e639119932488025c880262aadcf6da6fe8eb72c066b0b2762ed596777be120b0cb2c9fcf45d93351fed71ab72c56c1e3cf4b81de44f2a1595e790bca9f408515f75a9659d4cdf032481cb9d99af864379b2a40e82b73d5cd62b37e1e13ae06390bfd42887c33544b9e23dc8102b2aec7b9a4c67ab9af7243ea13ae070b0a95f0e1412c4e930147d655b569999a25f5d6d9a42a792f063903c205cc99cd7229396837eb8596239532ea7b22c80e1b29ae218b99ae5652788b190fd7e8088b6f6d972ceb2adc8336428643361eaec257acef9c2334cfb2c4675d24eb991a99e95b560cfcb (by decide +kernel))))
    (s 120 (s 95 (k 8 8 12 0x267160229654e62caaf898e4d60939c22cd49d66b363b8c817549d69ce3207aa4eba1bd404c59b968d92b2e59af011893b1a75da90b5c853a6a12b550215645c22dc49a905a6ac5a5654e5e6d32fe9eae1d2b4813818ec6291ca777231b8eabacc90e4066b5c8c66a24c4703d49d19e6b039502e129795400491016c4c13a9b3c73b5b3d9354dee4ac924595318ef77967a74b24b9eb46ae20498bfae1564a99354e77b24c893b1dab8c87e5acd4bf86252fb2c5224a2ef3d784db218d91ebcf1f94a4cd6cb4b018ed36e75650a14a2cd40f6495ce7af2482a587bd666badecb857566136c9a989362ef260ebe6d01a442476604658a588076395b3c66d9424cbd9293d20195683 (by decide +kernel))
    (s 92 (k 8 8 12 0x55e3e76b8554a614eb37902c1204db6b5792eb25414dcbb5b204c0debeab72e93604988e9709e9110cdcf06cee0c7036cba4d66c624cebbc822535b82a918a42be26964828a582d0afa5b9633752e5c9f897398c9224e36c624c4759c239feba5fe5c18e468863c499d68952347b8e470319b478a449c3049aa57659ed4ae15e94cbf508e468832e0f5675b16298164eb7a8460a671242d9675d8ca90709e22774ce1f13877da15ceb9163b35909cdcb05b63da2ec281e609a24ce65bb9d05362d336312743 (by decide +kernel))
    (s 83 (k 8 8 14 0x16b2638b41dae08b42df6f50104779120e6c76aa57ccdf36260391b894a6218b552a58f1681cc38d2b45a02f254fea9380099564975a978a4ab126260354b892c9c8d7cddf2358bd6e94c7bbac71b97aab34a9fe5c10eaba481e94c6242a08e0689501ec95367eb7967437a89fb67bb527fe5315a6eab7bbdd35ba162555df3dce6d2a02719eaf73f5159ad2a20d0276311ea4290df1203d49b0286371f968fb7bdb658938f9cf97560aa10f2a80facefbaa55be90255bb1694c9223326f36cf91a21db8a6fbb1301bad03eb7bee7b5298862c103957d5acdd604d9625387cbc2d9facd597cc9223b1a0f1297aa4c58ed5297c2634e6e7e37dc45ab8c79fa65959be7f911d29871f97ea02c88b853b99d868105312743 (by decide +kernel))
    (k 8 9 13 0x1cd42254a71902586c068cdc1b8c953b92f17a9c3b972582daad4fd72de738314d04a7ca2dc952bc2e32bf06e58531cc0f505a3ce8799b512ca9eb91fe7f94ce5125d3a562db6bd5dea5cb778978f91d3b2ed7961304c59926cfb56e62c5a60a27926f2259532481324a0eab1db8bd393e512feb4e659b5aa767daa3930499d42969b45874c068dedef89978005bf30725ee58f12fca09310441d539cfde2c9cd9ee72db7c9ebaa6e4d36d24afee4fafcf85a833a6992c997b4b9603d2c1f2be5cba58ac96cb414b17826cb026a5853b4b8a2236da894cc96abb930293960ac9a1dabd715aad2c81752c4acb9188e96ce9419b59b1df3d4d252b71f2a7735b67419ad953a6e5c978965c796f4497a4a7a94a72c29926aacf67ea70316a9e5167f49cea6d2d33d4b96a9b3d972582466ab302e5a6e2972dc614c4659555544637dcd339575e900d183bd38e4643 (by decide +kernel)))))
    (s 95 (s 84 (k 8 9 14 0x2b0db007b93b5bc4d5fa0525352c1315ecfac61b614a02b33acd5c8a4adc128972ea523ae7a58ede227785b3ad1274939a9319a79120ac59b0dd285621d624ec998d4ee7b5a975d2649f25403327f9e3dde8925d990c67b6b89dd4bea55baad52ae775e970c2a4d11edac45a9c2c11934ab9dd765d56db5cb9d14a1229b1a935499c9265f4b898cdd25269ce1265c59c28ff6aba70c87b659d326b315a65e14efd2d59c2b53e1aa7d570a573baef304a7e6d3ad954177017b5a8c59131262324d6dba556ae44f56c6a96a4cd9f66c153fcc9732777fce3379a0567be6aa0901aad8e14a2aecb32eb262d70f7adc2697114eb567e96efc0db8cd2e609b2da9b17636ab7297ad1a83558f6ee37234d4c992f4c8630a8449ab351f974932ea99db60094b49a04f67499ca8cc980ff2a99aedb549996c505a58ad260b4bd5f2c66f538da2b19d615b2957f1bfe6eb9539148ebd57d9b1bdc08a8cbd5205dd36817c37da650aa5e9227cb22765d8d5a10554a61358fb1f4d86d931dbf5e2d52226969933f82d0829f0a44fcbac85141d624c8b (by decide +kernel))
    (s 81 (k 8 8 13 0xfcd9ec4fc9cdb2ca99ed5384d2ae137ebeae6b444b84d71c2a57d902b2f55b254d46b36584b5b9fde1b44865dc1d70a9c8b627199553ce946493a126a35885414fd644fabcaed64ba90169d3fcea6ab54cd72a102e6f3773559d74946d4e9b8feb567b9fad490e6b05a8893448ba224cc6b8cc76912ec5aed4ad33a9eaaad4795c0ce6f1e0b50b85c256aa25d7f44f0b2aa3e2ec3a959ae77b2ac89312ca9de64bc6dda779eae928c97a4a5fd71b7680c33a4d9e464b52c87c325b64e35c5b3a90bb481629ec80e0609bbcc952a74af55b974849b4d02b2b1fd824cae7609220a6c4df2c7e17014923f4bd5b35d8acbfacab (by decide +kernel))
    (k 8 9 15 0x1cb1e6bb9f502705d8d96af3ab2f328ab7e29a66a64f332a85fa911d3c9b0788fab9afb2e12ab22a0351e64b965e666bca89732604e25416ca8b6ec37b4e2951263fbd54a4a7590a6c4c83a07856e4eb5559a7585417d5e5767dbcd56271286c32b8d2b54c92f36ce128982f89b6dbbe0f32b5daa449899e596cb02f8bb9a081fc5894968a2ddb20236b8eebd54a22c53e5c769b3464b12795ea8812b480c11251d9f6c6a50d9e66cb911b792c49b17c34526856881fd42bcae331449b74d26fa917d795946e96c30efd49125709c334b19ae785724db6ddeaa47fd609e3d8856b14678795dde89224ae0bb2eb363554ba8b4c17c5b2f5ec58cdb0b58132acd7d277a4d12c0689aa7344efbacc6493a13c49eadc75595c2af4b55bf7c2de1f4058254bccdfa72604cc68e50f2ad52ac269982ff474f39da7d324d29fa64bfa7eb52e0bf4bb09297c3addd6ab32ad299ad1269675b96cb634c8e525a4d20778a8138c89603e1b594ef458f76e3b1cd59a9ae775e96894549f57af522a4fa9a25c92f1252dc69d331d56891c80e9345243901993b1a9de13aa9a038775827d9b29244fabc88e0b99d1ad9199331c6daa53d5275b96bb7544b52fd40983f8bc929624c4703 (by decide +kernel))))
    (s 125 (s 93 (k 8 7 12 0x1997cb0d5281897f972fca9655fe4abaedcbca9f98247363c52bf8e068a8ef68941ee3eab4889360e25ab38263b632e4dcbb1a2795eaef1cbc89f14f8681352c460a0a3dd83f0fa6a5829131382911068352b82a0e1fce06ad1ae52d26c1c462590fd61b0a436679b3953c71e025a8c2b (by decide +kernel))
    (k 8 9 16 0x8b6743d9225a2e650bc9b0788fabd5656dab5f4c56c98508c1e2e3c12d161217a16c912d89a2a1f9983c47d5e56934088b05c242f82e3d0bb4d17cafcb8c663984c17c588c153a2d941625f0c730a05c470a07b23af3219e167d3200ec36706a5cd98e6fb631f207c064ccb0ac33c1f383b0178278fcabbecb82cab91a779260f6573ceb42d940025c36dda64973c96390199331b094e7e197595ddb265fb331bd4fb7698654b3266301b7569fafccb25eaabbd30c6a96b324d93c669992fd4a4aa44fd3aad6c9a969cdcb11864322354daa2406e046334798315c801c322a3ccc7d4cd43223652c997118f3da724d975bd8d00640c98c46a5897f9a5c26e782d3a05b05e96391c88e94eb019570319ba4adc170bd736db8322424a901cb912e3eac8276be7e1b6433d4596a58a66b9915b8a4c97dc14460aa319caaed11a73648965ccf6f0b2d2b190c1656298819a5dec257112b14103dbb8dca906447b453f262a6403c263d256675d2f0b23533d4516634153e6bbe4cb985a52665e67cbab146038579be73a5666bc3b184d52e5424ebe6c80e64ccb2ac2b3cf0b2bca9e25b364b6da7429226a4232e67b517876345dcd9655c168324f565f02d2a455b2593e9f180c33edcc619b2f48338772c4709058551c5701c247bf831ca99ea2cb3ad924487fc953dc8f7d522ccb472f47872a83518568d508160289ca8f29cc58e5a29ae3a05ae5bed0bec9f69dee588fc68c9704ababf4a0dd6e6b84b52fd379b1a0c79c1743 (by decide +kernel)))
    (s 130 (s 83 (k 8 8 13 0x32d5eb34892f32f57544757358644eb34c604af87598a414972a010abafe913b73da4465a28a8788eae6b44329595751c3dc8125823540b85655f9749508a54ee3aac82c19ac32212b87ea0028aba1d655bd2957aa416b09d64a9cf42d2dd6a4d92f35c08603d562034de8a2990d4a77360a7c6acd111358678663ecab26b81ed9a62cf6d3720b5893818edf3953112685216a48ac5d154b208ac5d150b20ecd954716cbd932d6b07ce549342989a295e28ca15a17390a52c7b771ba504951966dd16f02af18652bde5d9de41224cd9a271bf031e1ec33797664964c50478cc7cb71bc3381b3b8deb31cfb79cfb764c53106315d2e562b8812739dcf1d0b520afc992f4ce3b7ce24c76df01629e9f4996e24d26f5e15b134552c524356683 (by decide +kernel))
    (k 8 9 14 0x7307b0ec50ab049edde7072192e1cafe5bbc012e0f8615d2d66f9b804856a79268705b6602ad083f8fc584db23da9cc26d905775da250054e779e2e0b41f2c1c1217b260b418970982d4d2544aa9e6815c175735aa4ebea66b81c260b8fe1b972592b2a9e15ce54f9bf5242b267a9683b2f53c352830542f52872189365426552d966becbd76449e27f78ca25eaf56639c4ff5414d703b572eab4e9b2aad96a5d2d4aee45221a0e36c10bb8a6ab2ad39eab2a96cb35acdabf52ac8ae2f693a3b37a9ae07ab5a8ac853af8219de5584bcddc90cd4b3daf34cf8664341aad6552d948f5f906aaf5c5b2897c392c474b39a1a99afabf5f58265cc10305c39568f93d4e5eb8749856235dd25ef4a683464f7bd17bd29e6d72e064324a577201bd537a2d158aeadd26d94336e63b459a0d69b6500e54b950ab36f8b1783f55225c601318ae498af24c08a4cd9f2c570215324e34129997c30ac12543dc547bc97b2418a4794301bf5c294f04a9e0953e8764c16c90e3cd2982417849304ad353c26a57f4a978286e5c164a844aa592c1f358df7b38379a274162b3a48b3525cf04d70305323af8015668550d4b05e5566f34ab4062d14cb21a0f9616990b3852e6cb832aed54f24c978a012d54f24896acca9f2a224c6ffd503328da0481b92125c09032b60505f0c47e3 (by decide +kernel)))
    (s 135 (k 8 9 15 0x4e576bd647e5d540243cd950e9414d150f40a7b2a1d4fb260a80798248ef5f8d29d67afece081eaf1d8f4ca8f52018892e3e5fe6e48190df359e1856294cf86ae94a5eaa550e0b72d6681fd60ee31db0740b4a4f1702aadb9e3f5b289754c52094feaf5482b269f244df2e3157672b160b72b12703b1a04bb44b90d065cc1785e6d68ac7342519ad2265cd15bd153973c14aa386c5be60fc1c725f2a57722ada1010be53a62e4c86cb97b10972ef599cb1f75f0d4b0a60b60e81698fd70b849bd5636e6b1f9524c76bb209c0d00932e67b4571b97345c68b162b8ded68965dd12c592449c624f87e311eadebe290f65ebcb2859654b11895e593aa2741d49ce469b351a6d4daa590c689aadf70554a968423cac4997385c4c0f66e0ebe296b24a29b33291b97ad40c49f67b29cc56d324dfacd9a8c06b3710a7e37264a48da50785b8a60a80cbe3d5815f3050542df301006786a588ed364f24243e2a5856c5b2ea589b8d2e1e559a2793a725d48a595c0c14a12e1b8ceb (by decide +kernel))
    (s 80 (k 8 8 13 0x9cbd02d9cbd316c4fb20b448c586d0a0118f56603701d39fcea18b2b818650928327425f0c333b559829939db9b55864d8b1da15c669d65cd0783411252dea72f475f944b626334b95f84fca25f0cd51927b5c369104874d1f51208d4b04fd7f213a4d13896f5c0e6b65a3dce193a35f2de989e5e0b1f8dd28eab2e384c373570a5f968b1ee3b2a79268b137af86335c84808538fe30bc97da70890e9d65cf59a2352cf6c170c89c4fe1bd703359a29d5bc260193bda09976a66a65e151ab362e93c739acb6cd590319a2d4e7494acb9a0eeb (by decide +kernel))
    (k 8 9 16 0xb344f8448273ae17d34cc0905ced7057aed5db04e32047271912c47e902e15fa7af052bfaf711cf06c973a09f5dbd575787ba4da4a9da60771b8a3afcbc484d62f1e2593e382e57325cd67d9e3d95e60f2aee3675a0c33e9a3a5339b89f055b96634db993179f13e12984df4b161b546e585619f4857f094ce6e2517c655b9705fa7879eb37afa1824a84b2c967e9f551fd3004b8a74b179ede2e1d2c5e55813f504857650588f56c521f6981c04708561fcbc2ace56296454f1a6c0271595675fa7c2aa5305c4f82adcba536ea5c12c5f9ef26dd8bcf88f37a4a709a4e331cad0c9b9615b263355d2e9223cfc7991ee4519aa6da3cc8829a2e224db689079f8d29fa48ff4d9ed54b20433bc66990a5560a5cdcb82cb2f7aad77e3f17cae9484d5765a0daa6efe9405cd39f67002da4e33e5e2f8725827cf8a7a409a0b48541614d06b774c9172e781b6ab0abf2892074ac5d244995f0282f87e311d244bb2eb71e703569e59121f698019e188c17321451c34af325c451ed71f4556664d07094af0d9557094af55958ed0205eabf7d96c58e42f45ac40a8e715832acebbad4b (by decide +kernel))))))))))
    (s 92 (s 122 (s 99 (k 8 7 12 0xe70eb43905f3b13f3e4ad64b56a6b21a2d09b258725be39ad11278e1d8d32441c9b3d5f192df4f1ee972a0fcd0be48a428ab02783044a0e09cd19a2372d482ba2d1b1eaeaede158225035ae4633456997e2d3287c5013a24ca1f87b1833 (by decide +kernel))
    (k 8 9 16 0x6cade2b74e75c944c91806755e1fd3c7a2643f3b1a5be4e6d7346d6b5a170b47355aed138644b91cde5515ea8e7478b278af93f7be768eb5ac2bb5aac3da957fcd56c5d2752226b5aed6ab0e39ce49ff931aa449b163b64525abd2dd394f9ea99a34f6b5ad0b8dbf990fcc36ed7336c9a59cd2190d9395ed18ad1afaac5b5aa58f0665404e2bd52a8ad2cbd32a98a31e960d52b378644b6fe925bb5b13ac914a953d51155f56c5817c91cc930f435cb0f238ad86e973376f74cd6b5856a59e7a8ab47a9719026f71af248931e0ff2a9464604c66d1f95fe486c8102404f07159cd423a6a68fcaf5294392af07a592419f49b40ba5b24247e7456026883ad50235649102525fe4c76a24eab85b5439c1c56095cd56a93dad472feb3c830ebd2d8b1ce1fd479e7cbd33b5fae1e6b2182756bfc1aeccd7c6631ccd58c929ddaba15cdc39d08c323c12e47193a73d133d56a911b56b5c0dd262ab0ea9b51215362f3294b5f0d225561ff34dc803294eb8153ccb9f55b17c90669769f0632fb48a469ed6b5a1769d573e4ba5ce7539e14e16971b6e0dcff1daba6c60c118644f9bd08aa4715fe50ffa040bc57eba58ed721e6a81046b5c0cf2495acce6bc2c62924ad7230ae870b45b9159c1244059cd35a233ce578bf79131715ca9e72f62818169743529498ae542bd4f64eb8f00823e4a57035adeb (by decide +kernel)))
    (s 126 (k 8 9 16 0x2cb1e8b97fde8b17813c1c6408a3149a85789c2ef90af06c4b5be74f54e26e36d4c1b6d39afcc081cc530335b1f8d70ad20241d2d0619b9e0e978957b48130ad09de58f421aaaf8e7680d42c39d507992d43e76f57d76902735b6d8ab3fb23dae3f1c21b15e0dd6e17c6faa04e66c6659a5721a230ab2d8b45b641cc29a9775de52bcede54a761bbca1e057cf123c5bd49e82bb48f232a5ba7afa1e1c96a1ff404519242fc3b12d735a2bf0521c05f9a168bf581193344370e1c45b3d8b0a6a5a07c8e42f62debbaf46e905ba72b4efa50e7cb618ab8d2e944fabf55a91a1cc6b84d0e553451af74a263cec3a35c16e98126b35a2735a75ba6e804f1d0ec77933f6b32876ce56d921be7b2e3c29a130cb326917ce8b658530e775aad87e6bda63334c6bc640b4b9668b49469aae96232543fe80b8fb48130af0639a240dea9add38771a1cc79d0b1c8d140b32c5f90e7f9a27d5da5154b7afcb140e6b44e569e8980f4c5a074c00a5ac29b568b49282cbe4e0dd3a56495a8bc8a6c90be58af8ffaf952f63c768f29b629b240c97af8b02f97192b6cb63c52c7a56a01c181309b8735426599bf6b0073b1833 (by decide +kernel))
    (s 130 (s 86 (k 8 8 13 0xb23962f7347dc9928b62e79faea59e5ab41b4d7bd09ab4395a878d364de686838677913d1de8f265cf37ce56cb427f3426d0cf21ddeb1c8beb1fb0de666c427d5cadf769ab565810699e4f31ccf264c5681381cd7d36894072b41660b37c5f278713375c0924d698381b7b63987b56683ad32845a367ad0c1b668839c8c7365fc323a56b22f6b47d6860ba5823cdcf50f289ee6863379254e8b41b65124a0e8bd5a1a13b48f073b5f266ff1b6d9592e8b0e7c3 (by decide +kernel))
    (s 82 (k 8 7 10 0xa48701b3f1419a0dd6b77a4a1ecb14a093e94398331e7b9e4f250ec503067ca1dc720c62fab0506e3ce89a0dc38718ad23906744da6bd64341bc0720cc137df9364b4d96b1683c45439ad7627ad334d9137ce8b87762d9b7caee836ab4b41c0e8b (by decide +kernel))
    (k 8 9 16 0x3143bd254b354266ba106cb43ba9e6a84f9241f748b30620cd741aa966a84dd241f748b3350e03341d531e61b413c91a62dfb20cebfa4181234120b306773afe90664f246989059832a9a0c12e9166e549067b962049120fb986d1ae434890754d0990da6957c9a6c5add241f2bc29afd8b052c783352e92b54d9335f9cbaf067331502e6cd09cd6a94239ec7d2a10ab8d3b4ee56869cd7b923ecb7d25ac6bed7591ae55f9235f4be48d7427c3350cd9f2341838a10eb0674379b410f79124b7c71a6df9c3894d122d475491ec768d1d1219b31dbcb548d0f6b1541d36e4b5a769a0d349b68f80e2d326ea2b4d96fd3320204d101b790661cc5f763bdc8e686e589ed68cd1282069d36e76a50951027259b39aef3b42a83ecf579a06685de6f255f1cf1763d4cd9e6ce6bead16d112d96831db7b5e98a5392eb223066c5c5629a3d6908560b9d483cdd239b8d212b4388744b174dae9459932525f3dd30cdd7a671b6d5e906435acb28416e2b45558135660d26d56b4e64b6bf48d93de8c39674f52a5279812e943234d32347a219ad7fe8b0e73580d9005f4b5507a94ac18a64f3ae3912d098a5d375f1a2cc9e285f291e8809873d51af88cd1cfa1606ec310cb28423d0c2e4a258135af6b14927684f42679020e48b745dd23368bf661cc534dc851e797dac4a3c8664d0907c35c9974204ebe90ed32e848392cd448193ce9a560d53d98aeb3a59ab51973542d06c5b2552c9ce68932725c8d1cfb38a1a6091efa5bd07306703 (by decide +kernel))))
    (s 134 (k 8 9 14 0x176a25e9e3e5d383039de76f0da83a5fa69b458330dba05744d789f1678903975b4dfac48728b0672cd29e225ab476cdd031e984d727a78f59b661224bacc4668819a5392f16d2a7e8bac72b4633c83311bad0203178173c813e9a11e40975a963959ab5f241c2ee59e752e7ad72586d023d73592d43e88097590cd6fbc65692b9cd4272e4bd5026ad290d6b1198c36b7236b77fbdf995d8d4ee245bc87d97ccd1062064e8b3db35d5b404dab59bd7dcd12c3890b9d66d25c6e7f5f289353bce468cd1adf563362be5b8432ff45ce8b14870f38cf7bf50a439b5831581306703549e48e6ac4d76bf7a2eaf2bf1afc23b13548757b5a3c42bc41cc1de5739cf32e5a8c73c424f87c9b9a04b8d84d23852cbb505cbd2c18a49b0128bbca56593602d414cc09306659dde29e29ca0218da8f22464eb38e56689a9dac0d12755a65ab4b0e033818a54f44d9fa34da630489c8af3a36aed6c886e96594ae2952c484983341acd7c8773668f16eb044b98ed3dddbb82589906af1295c41242bd16135492b5c893066f581779e3d097344a8f055ad540849f3512021cf859ef92058cd9225dd6a5f8d6e1256b319e58bd9f4c2d757590e3d7a3e4d977280734f2ac6a5932241827e9eb6ac2b (by decide +kernel))
    (k 8 9 16 0xa9b94d364f834a256665faa45df323fadf98a98b57a9da1df4b91d2870198a64f45049f0794c98be4f938733279b66bcd0a4380cfeba2cf327d245193c57a583e5a6d8132fcd1a2e4e84d3357887a0e604fd70bc90205dd2e972c2f24f581ba221cd7b37ef3ac063c4384b6c36c9c2ef52ce6b8f7468296af154db2ccd7258e7db990682391f2c17c2e2a25b64827712516d5ad64b4564e0ca2e9438471c9149c1945d36ef96de9438b4d6685742cf2a7e07ce96290e703c48f29bfabc582ef76220d800ce8b41be4e6d334b7ca0cf2941cdeb02df3874a025db804959a06d36c098e78ed99543a1624b2e56877d511d8ff2bc058391f176bb90293daae40a4791b626b92cc9f23de7e378856a13329ae8bb4d9e6a34e166f1afa305d5ea78314eb31c66f6e83af122dabc50af35ed3ef9de65943a16e9b3cdb84dc3fb5109ba6019735c8d6b0af6f (by decide +kernel))))))
    (s 88 (s 122 (s 99 (k 8 8 13 0x1e9abd0ad3a59e44ace791291c0f14d779cf2196a6842df13e30644e5eaa961e0b63063d3460f37a207a2c1b5c26903e960cab3ce0067238af5259938ad4ee74eaf6be0097bdebf2c8cd359fd5827cab4dc9ab854372e0643428599183321e29aef3e2e1e48d214fd387349570fc6e582866c6840952c12f444437a68346bc09bc32b7ed7c0868e6e3ca825872ae4615bad3ae597485785eadd034dae12a0cd0b2c81f13639cff1085117832aceb (by decide +kernel))
    (k 8 9 14 0x7141b9d78a35cefc2649f265a23448725e0f4ef31a0d3ae3e9ce6e9e07aa43479615caa10100dc10b515a783b6a09d668b7e0d5c0d969011f931ea90d01582893f2ed4490765a433aa1b16e915a035553e4bf506e14f59188d55cf22dd5ca843c5de0d70060eb5cd317285da40bf49af57eb27803531833f2c1b5121d74375a2be5893d7ddb241411dab570362eab7492f512d938d3dac069e5f9b7c8e07098b04991833351207681855a37492dea1a6d64b40f8a15956037d37583352c56a9734832382315b03447a30c89703bdb55f1739c262b98950f07e35f9d5b7951acd5ad560cf9255ea0ce87c92a01bf40cdebfce376c833a5b742de17e12db135e0c3373b5694bf4cc9b5c0d8b8ac33c7ebc33638150d3e1b8ad4b4ca819da4688b039cb903392c97afb4c569c69a0d9117e285703b1eb9e436ebf20678325e0b92ae7315ca4b15c93067e9e495493e04a0cfab8c85ee7b2d7a7ead5c0d8bd2f33ca74c26bf30fb936fa0c74a62c634e16d15ae26d7237b5cd56b9d2c962b34cb2affc8b3fa566b9fa33a2f5c460d1b06b448c785239ae06a9d5a490e2bd5f2e9287d2512a715d0db2673ae95d592c5e5436e83509f99e74634c56d2470a72e168961ef4e944719963567350a9447841912e4703dad6b (by decide +kernel)))
    (s 126 (k 8 9 16 0x2b656e1f17f287742057a334c5e0cc36a13142f2326ededbe7140e75b6964f635c839c538aff20c42ecb7592cfd48883facbe78d9f1419c533ac936724a1791fa8778542e75e8c2b5da0704a8b17914f0b2de6b401f1687c6ef50c5e64080f609357a8c39b566a152b4efa5bbc39e8e1c3c8da6c5033667d586d53cd509ae607cb78f359085cc982a175ab18568b67f5d102b699297159658b3596450170b8be92a79658b4615a138e66a14d4597ae493acdb967c629528123c192d3af779ae0cd5a946c59aad62949b15ded96f8b8daf9e2c81efd2419c533ad76c9d094a669df0c8f4615a13eae6b4532f8eb78a1ded5aa55f6c9930af8b6c832584b4045344a803e1708578a85dc6e1e0c0e6acd13083396365b3a742bae4032299242be2e2bc4ef49a7788e2cd27788dac16adbe06895619744c842fc59a76b0ad175ba1fab2345c2cd419e1cd20c62c0be66aa1575dc392d62e2f9aeebb178122b174354b445e84d5642a6eff252d16562bd1873c2da6bf795a032cc0cd6298a72e4a41cc0b0671ccb315c2aefd3b5432315ad489d3e31415236ab4d946f1bbf5b9de899015b5216b9f272e8d8fc55ae29588b7234361bb2e2e6badb7cc629a4d8afd6597cd6f79acc33e3df8a901c533ada819f5614d96857f02b659e26439feba7f1c5399ae7857f12b6478586da4ad7ad27c7838ae92b50311faa91a76fb0858644e4515811d743 (by decide +kernel))
    (s 130 (k 8 9 16 0x3144a8818a493e293275405e3adc08eb74a1e921c81e21c69a2dbc4397fb02daba4877960adb0d2c9a6d340ec514c56c21ce4b8af93c0e89484f361b82ed7c03985689501dd56a1f15e839b575b71901cbe6290ef259d5674f55a83950e6d58175b43322c34b269c325c56735e6827cb0e68b4176b550efc34ac2ba261b54f42221b4461b5ab818a77235d181ad6840ae9227839cda488c2b8e62b62f0a49a35dd2d4c1283469c1a9857c5b2d24bd713956a7097aed50395956a6159d3356a0a42fab9ad321405e4f48a1dd09a29d79ad161514a9a34c3645fea15a13b672b50f0aeaf6ba1a85c0b943ba102be1a650ba65e93284e2ba4c2b1f44de80b0668bd2a7162bc1b654f5790d8ad8b41b0e06cb385c4a49ad7ea888cf6953aae58ae92b505d068964b4a9d57270f8afb9e8d963155385a4b6eb19a25faa2ad3b66092a7eb55d130e6b36af69ba324a2f4deb4270321cad8fe99697274db15a6497a93c93834509cd68341bb16294220f18c8c132039b4d9a060ad0c8738e6e364fde757159269ba1e921cc32f4a4d334387399e274b21cde71cc4683559c0869943b122439b57030481d32da6d8a9d5f3b6e0ed48063521d69b4d41887046d5035cab724b520ec7b44066c58160b99bc9d36ae8a171a68358f81cd629c3a101439ed60e9e8a136db2b64b0e7c30ae8b0da1b5040fd51b6e545bf1509c0c5681643047bf71fd661011d76993dd68908fd440b76dba742c1f8e54ebe5438a6999cde3f1507d58644b91c5743 (by decide +kernel))
    (s 134 (k 8 9 14 0x156af378ac2ad75bc4943153498a1db3adb3492eaf6b85a2eab5a1a0c95b3f58275acd20793c9d62db5674b59fa2a0848e64bcb45ad33c89267ebd9a75d8f503d2a5098b3cc8960c060ccf2846354bb4da76b06708b7c0e7c0d06ef4cd21ce2b0cda6d214ef9ea9d24be4e16e7c317f2a137a70bd4d78506bd78587321e268886f0f24159997a5a3c570342833487436b119ed6c83379037d439459056664d53a4135067b7803039f564b7af69a43dadab81f8d7e3d11e82a48fe46b43e1ae573b5f0eac1148738ed5c0c153f9488292b45b568345b85a1ee6a98a0e137c95ebe9ab315dad73146b458357c3c321f920d227aed98ad5e45e543ab24d5fa421aa06797ae20f2d5a0c198161b48f6df9285c8f39154276cf878b8ba4d95af16e839f96d35ebe4cd213eae1048edc15d0d42cd69fd72707e376fe1c0c2b (by decide +kernel))
    (k 8 9 15 0xcc83725c38378ac5683754c892c56837c1e97090651e4f390aecb68b7a67911e65e88b068534cd16d5a0fd48a4f2ad5f1d46f5e6a598e7d414e13c24517ca430661ce72f48414ce5e96b15ad5f8f3a212139aed3a85856923e2f5bcb32b23ab427358d38c8a456a13b4c52d735c0e7300f344e20523e15b39ce961ccf6f1213e18561b456ad05365b1cce6c724e0ca2f943bc9c19d5f2e034a1393872b68ad9a7087793c97d5f2c9e871586d8e0df63814c36a2439f3769b1ce8b34adf4311a0d0127c14b22d3e5992655f2cda7c94486368c935a68e1d1faf2301ad60973de9ea8bd723426990065c172c1237dea91bd61cc862b2de42de89a3f94861cdab2c886a438ad054f1fd647a596441e5ab41c962ab4e38372ca1c48978b91e0e964e993a6aeaf36cd24ed40954c9f230674582077a2187302c1414d982996b7926dbc04260ab7c2c9d0b0839d2c9d690985395a1459ba582193a139ae39b4d6be56c8e6b3682a12698ad42f35f3315bbde6a39d178ad47378f3a0ad0e769b3c877de62b56826b53e3ce935cad42fabe5ebf72b5e440d6f21a0db72a40fca86951eb0e61b54b48e6e8ed301eb22426430af6b (by decide +kernel))))))
    (s 99 (s 122 (k 8 7 12 0x56fa74624c5dc95f23e3c4885d2dc5f3c9c4bccc511219937cc5069c78921603349ad13e15ffc06db6d86e14560344e75e6459e391d162a8e1f46d9cadac2c26edf45ea45834dbd4348197ed78e46b5a6dba0ad56e0f0e8b6ca2de1953b4cded981f021c6dc6401a763 (by decide +kernel))
    (s 126 (k 8 7 12 0x5a4f6b652864febc4c9db2e3429a163b66f0a7d69b64e41f2aeb4e183b4e9d47c5da62a2889bce54534789b3cabe8c53c4a0e4664dc692e5685b8d6cd0caf14964765fd60334b8dcacced153d1ad633648dddb342e9a2689d7c8d6e5d26ba054ea6f5f410763 (by decide +kernel))
    (s 130 (k 8 8 13 0x69aec84cb9476e98ad22a2f1606b733a0db2322b2e6ba4ab792ed915aace8b8192732dcc4865e8fe192fae8819ac0d918ad8e757eba20735d0dea81b5b0d8137a345f2687c32a72bd57935d2a6b929e64cb39d5cd72b37ed40d2a70e8b050f7db2772e8634f72a5ab44eadc6ab7dcf0d8b9a99752e8b95956268543418a5ab9d714ddff0b0e3a50bd512d5f3a3e76e6d3459ad34cb67c783e4ee507c38576f83cf09b2c869a44b0e72311f2719840a2712fce1b64609901cf468f9d16e81247cf77f5a62cf728a0f860c0d5a2a7a04a46f5eaeabd3c64bc646ab512f4c3991643 (by decide +kernel))
    (k 8 9 16 0xc4a9c66826cb2af825c9ea298d276de4c9fd60354fc2eb52cf319e3e2869ba50b3ca9785ca827ef9a2b34797ef2262fcb039ac12277a22bacc9eaad75643b48d26fca35a77a6d9bc29a2439a8da6913ccf54deb5b4d56fc5c3d19ede29ae79fa207941993e59bc972b4115ba5068d925f202b0968b8b9a78d1e7b48664c76cdebb68ba1158eec36c6559a1f06ecdda2977962f791a6f5cd6a349335b4d22517958a997fa56e79e2f8655b048d73db0ce083acd829a7871dfeb5746afd2d156f8b0db94c5f80aab7419937cd1ea03b997cca9d6beadd394d9b2fa6d1715c53918ad222327c1ee713f5a248691727c18938bc5202b65e291345142c66db7ca21dd74b285a0c66b30872897f5c8c062ba394888fa2eb81bf588907318e2240a9fd08ef1f6fb748887b64dd7afbcaf723a2f15d3a2f2b5fe8888735e644b0b05fa45bd4f98190cc6fdfaba0eb348708b1a64a23b1ff75907235af6b0db143cfd789a28cb97888deaeb53c3686d8a6f9a2fad09f215e894bc2f53a4a465fab6a956f868aeb44877c2c46886dfadebc4bd08687322c8779039243b9df45b656b0da0b45c537cd971cf303fafd5efeada21e8d8b (by decide +kernel)))))
    (s 97 (k 8 9 14 0x7c9ae8c1c5fa36d314eca6fd4e57635a86dce6b5f20cbdaf9363d1b7cda2ad6b8db14b29bc86a9f2bcca1ff405c384f38cc830dc61ad9ac886dd6bdaf16d249ba1a43c55aec7698bf4ea0ab0e749c58af156b1592c5740537afaa759e5920742c26ccd7af6cca84315e3d171501e1c89a30e769d52a4534bf48d16b5dbd7c345900e6d5f9679350e0531385d842c523b4298a556f96c78732184d52e7932d442e3feeb6d66b55e88cf5163c499e55c8f922a6dddbd8f125599f6923b16bb54b99ec5a591f4eb9e489f97c966ff9eae925414ff30ac5d1675b5683a4a8c4b9524eb42fd64fc66b082990c26b949f093aec7886d2a7886ddaf1b1d295665e38ad7614723a186df487369a934681ddcbb1e256f34b1f4951630e64321a1463d6ab295c881cf4669ca1541ad2642989a25adaca826d8c39c8deb (by decide +kernel))
    (s 95 (k 8 8 14 0xc5cbe0ef9e3f971973e32e79e7470304bd7eba01275e5d65eb2a7eb07f2d2d8bdca8ebc2949853becb88d55bb1763a2cc6eeda2ff9239b33a1662b991dcc7d83667409b2c49d93dca92c9d7d11dff9dc8d3af2085f0fcb3c8ade163fa7ad078ff76e728a5cbc415cb7a127f5acd52c58198d41f91d66a636cb91ad7193ca9db37cb2ceb3cd9343d48db235c80b7d502f2f87595aea0db35c2b443ace9e7265d17b5c65cf0dae519d1c0cf2036c9a0d36ee68f3af8797194bc5546f5b16991ae831a2fd5ba66b15b77d1649e2ef7827cb21d8e13d519cbeca86a5069cd655873 (by decide +kernel))
    (k 8 9 14 0x6a1ff971b5a3c58ac86b24d9964a947f97055e2b46b598dcbf8430269e4abc568f6b64e9f140f232ad926dd92a3b7eef347630e6f9a27127a4f9edbc52d60910075a8ef7b479be786d5862a2d936dc861cd4b3c90e4e8ecf8a55d8b7499092642a5160e1ec715b664f979003c654f62daa2c579247326792159d1953b187374d13643bc9c87b78ad8c5773f5a371ad70315ab78ad1e7c92aec78ad62f1586707d31ea16b11d0f5486d9d4a8ba4ed527cf632384db39ae4a79c3323a1d9325e4d8e4b33e3912821749901c52c66b16d34de3d8c863cd063340f440ac792a2d21a0d3682430e763553cf9eca2982b770cd9c5990fd254f7208b3b391d06d94054dddd2a790b38b30e6b4c57462c562bc92a78b15ad68286b26dba9f85902ce8c39fd6aaa7121573cd9c132e074cd8c868324e1e6934a53400721c3a3c43344e68332545d8c39f0f936341bad89f240ee5aac5068a5fa66f8cf1e3bbf48945303e568c96501d8b904182e87cc5ea3bce536b6db63460fa1c6b59253849ae6c912d7691e925b349aaa34c82534506f96ce55161b66fb2e2bc4d9e428b14164ff194d6bdadb2142ac14d3b554c7bf27bbf26a990c3684ddad1f1cd619aef45d8c39c8deb (by decide +kernel))))))))))))
    (s 101 (s 96 (s 119 (k 8 9 15 0xd481f04abcbe45dd46c33e525560acbd4e051a33a54659e9519672482bd72302c52f407d2a3006f955e8c02ec76474cc6a9e64f42b40f01a8cd59f2d9ee980d03eafc0e35f88cece74e0bc45b9cd3afe515d9c06d9eaff202d5274f246645ed6cb59812a6a2ceb36f2a048c5e3f5e736cefbae79759c8f552aae076302f1b65f79ac40f81d9cf99a54f6ccae16439049157293fcb249d1ebb1b0d3307b04cbd6caf59961cd64785d1f28a85006ed739c1c960354f21b424ec73993d322cf9449b568cf872be78248b5207f9f84dcbd4ddeb5b7f0c546f095a027bcf93e7e131a69b736e1306454b5fbd9d19dde75f5357a95de09f2ccbd2e14e977e654f3aed5230649d177b54846765e245bd9c06a8326ad96ceca8ce46f58e44e89b0635491371fb2aaf06059d7857a51cf32afd3e902dad893387d24a9ab559e6ca4523c1ba9f12b5ac56593f6f6562d33c36af93239e233227e924d8d53673a6eaea7cb1f0e168b744d57c2cf05b8df3d1255ea75367f2c88c322d12542b67245b0ef3e79f351833 (by decide +kernel))
    (s 121 (k 8 8 13 0x368a569f9be6060354fa127eaad76724c8e0b6da9de7bcd72dd60b70b62f129b432c82e363d69be56826a931755a254f039a4438d8f8472e35ac599289d570b40c79a4d8e72aec4b59d6abb7b07571e5e53595c6b5c8cc7134a6c1ecaa7d092c151be57a59a76ac01e7c4182db55cf168394c61605ae7af108cd8b1499dcfc52a460ac5caa3218648f521b7b53bd0153551103c5db9a4c6c5a96c3e1c4d01aebc3556045e1683458eac7f0cc78f1d8f03d18d5d25193cc89e20a8725abe2b92ece294cd9d067ce18bc73c781b166b673af698ab00335bcf1eb4f326bd5d811f0cd4d446a3fcf1cebd270b8480c8b61833 (by decide +kernel))
    (s 123 (k 8 9 14 0x76600ad3005828179e5a816e33498907cfd27c93a331c95028179e38c320e100d733cc285c7031e0f15ab39653c5181799f5119b1aa788cc725de16ad1af300582da81655a64c4f1333c4ad438f5207a65b99b1af9e2332a6c5b2d3efd94bd438fb305c88d297c8f2ba5a00af85c18d932aa581e041db4391f255408e39e78395c610c3e12b5c585c05b83318e45ba5e0cc06c2d5a01f839e6c5c576ac79574dae1f303ca69501334c9e61e80f4c987a02695e2b501e7c1c99de8ab5194db5b23215e85964af074e7cc098ed24e0e4e0b775af6bd5de50bd1dad52e2c04d375a3d742f2dab02c0683c45b81f0f01b80c73ccced2e4b99293653e94c71595699366169e94c67cc32c4e9f3eaa532a1b3d3b2b578bab439e68cd6b8783d4a997c6090916a58240888cbbd10f0b9c828582a70407cac590e7227856bc6a598ed6a971678c654863cf1c655e91455816a5c8e923950e3b4a1c19cc1384a1604f3309223271443018338491cb2e7f2dd6ad7248f3cb07200b9e6c3 (by decide +kernel))
    (s 125 (k 8 8 14 0x3576f2a4a6e01e3b4e809aad04ae4aaa5340fa1a53366634fb81f414b29a75fa65ba6dc2dc01f3c8aed6d75bd51159fd4be4bf749a03f4ed2333676a75e963b7152b9b35203c0e83cac16cac4d766a5cae5f4305a0b54bb67c64b40f22e26f9dc3b352d9713bcb29e3b3a1957e98bcd69501ec9066347b81e07ada37f82d4557e91ee0781cc6cb782e46cb0015e45a96637d245d0ccb2573d3bb2d5e9dd9ba81e663c182458637c12dc391629b27662c2bc18a5d64326c2485303dc1560b419bd74a3cbccf0eb35b3e78a7aae12bc0f9da0c4afa7e25565916a5c2452a405bd665c269638b47182d7665327060598d87d9539131c7681cf9eab29f3466cb2b15d67af21b0515b8c1680d82f433e7aa735950b4e68cf6b41a9c6af8494e7e4801cb8cf998d6b (by decide +kernel))
    (s 127 (k 8 9 15 0x2e50f2a75d049f936abdb21f2f076395c3ec8122bae5c2c8699c167bd58cd65be003d8d4bdf891fde5be6abc8eb2e73cd878a7cfb6d5f87a1b55a2729de79ad60e57b5b1cd6a7bb0d19d25693bdd04dc231eb4e929deeaab7c94d41828782439ccf361ae40e0b50f3f2d4c978e295ea9dd7e18b2e6f358eeb95ae4bbce599ea505d78f8d8b05ab59d78a6b55c343b9ec9e8b71457f7bbd490ef689cd739c4a1d277aac7994d35d19cd16d9d3b9d2abbad16a0aa54de53bdd08caf66b6cff89d3f9e73753e3307375991d7e5e0cc70ac7d48846e82547b8828fa240ea922eb360a54736190e94fba1f46436c21d880fd4b1e8cdabe186d755a3af1c1e20774864078582a1f0e6342e13187e561d8ed58a269f16b44e1cce83d1c2630ec557dac021a05a0e1518b5b56ab392ef0118e026b52974ef834e9e5dd55783052af3966f7555b16b40d5e07aac130f548c7aeab447e582c9779a67a93ac9d33ad873ccab65abcb8e0f80b27e64ab9c8173e68355af784d96f55ce4c4e4c5d6953996e659d6399ac60be6486034cd8f86a93ae6ad4aa32c26dd1d73af2c8b61833 (by decide +kernel))
    (k 8 9 16 0x12bca83610b173986fa7cf246f53b6c3301e0e7387d4c9e47e0d2e738741ed6034b84b04ca74fd40f01e0cc76a07f2c138dd6e4405e29f393e540f3e60f4b0553e4fb4bd00f21a7cf06839514f162272292db6e0d4b448110d87c3a498b381e7c400930c3b2e57f3b5985ae933de2fd205058ac17cfd2f0e134153e06c365b184b598f16cf0793f069f6b2b635536f014b61f0dc61b7940fd2cd8d78a5abea7cb7523df287600375d27ad550ec2cb52f1d1aaa1dabbacd4922770ec61ea8b7dc9240bf2f06b463958bc0b4fe5e3d878d67c080e6307cab5d8e926a07e96b50f821a05aab8d873ccab41b08b39592d2f33f9249f392d06595a226080b569c5e80598a5ce75913166b77a2678075af09d6231cad1133c3adc7b9b4d81cb8eeb0758395a6434ebe2f87b979bea47dba1529674f8b14b57c7494bf2bac8b61833 (by decide +kernel)))))))
    (s 120 (s 100 (k 8 8 14 0x42b1cef13a2c798d16f7477b0dc6037ea0b220227c10934453a20b0e6b343875c4ebb510e63475443988c0688775499e098e336a75c812d86a31494d8ad2cad768918b54fd486180dadbf916755fd480e705c0cd58e2735319dd7275cc31371eaeb770779f79229b958df198505a279475b0d46e9512960e3227e58add3c158b8cb9eb2e742e73093acd754aa4634cf98d743fcca589c717fa72ff48736281c6510e6071382d5f5b40ff5c851aed4bfef71b0deb (by decide +kernel))
    (s 98 (k 8 9 14 0x1ab07e9e6a55e574f82d866ac791913143982d1bed54e3782d1bdf9a162b60f4c8de1c8e70994b8ca9d16991bc5307873b182d84b86266ae72a7f971c77cb9e4705b0e06291a1cddf44c33543f578a48098df2a9930c4ed3c722026c351baa5eeaa322699a3c7363e3bae777228e66d5702201721a05d8645873f2eb247a64cf2228d26977daa6fdadf3804fd0a62547057de124ff9acc9d654e8346be93644991654e8b9c9893c1822293d46d93afc7c9093d4c1e293afe445873b19e6fbcd0d7113b609a169f1e526798f221ad9e1c89a76a44827a146e9b2124e669ce48904f411604d6690d12fc7cd585a6c93bd68a35da099bec093355188c92b5ea906d9f864991c1739538724fd2b2148812645b0d076addd6bd52ed12173d5cae2f04a8de3d0f22f57288f91ea75325893d2eb32a25de6ad78054e8b41a25ce689792ec70912712cd92c09a0ed7d295bf7acba48faca8c49c5ca890d489476b237e68582d169953da893b18d743 (by decide +kernel))
    (s 94 (s 93 (k 8 8 11 0x1e44bef1cc8c891924890934439a6d2260711acd63d06cd0c80759ac5ab304ab8e569c2ab44256249a78ad77234d2208cc9f176a240e58f86894bf8f848bacd12d1224b3aacb205cf6c51665980eb204ac809a7147b669152cf8bfac733b47264c06adcf6cd0550010c9f168d8f86ab52f020e66b3db8ad1c9c5c8d9af1595c287301c8d472962feb27acc9d89c0d136e61151a3239c8d113faea69b730ab7ef51d64ab0a470e1113026e3 (by decide +kernel))
    (s 84 (k 8 8 14 0x2e43b98b24476e13d3249d6d424e92addc6c82256473e49326736cb127c58e6c6b4cd756b50cb4a9007304340fe46a5976a44127f935f26a935f2d59ce5a9ad351ea7eb16e66c1d352e1ae4eb35518254f04a9e2cc12c7d8319240e99b19d312609fa3af7952c398cdea59a4fd01f1644c4603493a4b4d76c2c56049d5769564249224f8bb1c3852218d53e112cc6a9f61b9a7694759a334e59aed14cd752dab91c1649361d23375d101d134467f96976499d49d19f81de2e55e580ff365a8c9267c8ed6997a4f576347264de759767c581e136591314b573ae4423ee70eb913cb0e6a93af5916e7452c9349bcf162322624c8b (by decide +kernel))
    (k 8 9 15 0x7dad35c9a146d8ac86f1e0995c7d625cacacaf56e3ebd5fab0e22a0bd2e54abfd02d2291ca8933ad522dda6c86da2dc4603bcf1f6366b93fc89711f0f32b378f9a6998ada6d8e0bbc917d489c498cd56ec7c6772e49a7434c9f1689b1a564590d522787ef90a38cc80395416f3438072a59bc762d52742715aa354c882f799938481d8a120704b1655dccd6429e33220bde7d58ad538ad82c0ecac5c24ab8ac182aa849d709120738763353aea782572ece48c66ba93531d56a301aa7be4c723b56be32259e4068f00705c3098c6b226e38182d05b7bb21d193ae02953ed34466356459d7e2e54280b74f41a03b23a60b4c7758cd8a03d2648eb82c9e6371d172b0a47e1339a66cfc721a2bcc2bda25ebb567322ce9de7efe07404996e4ed6f2743175a54cd3a717cae09aac68cb3ad46036d3bdc5b99116c7f0b203c281cc5170f1f4495de5336535824892f01aa7e889c6a32276902e2dfea18c9d311c65464340e39216393cca1b095f0d56ae64fccde66b88b1dd674c122dd28899161cfcb (by decide +kernel))))
    (k 8 9 15 0x12e244254389392ea6f1c6b8d6bb4b235e46079cd1fc30e7ca734896a24e86bb44888b70e6592e08fb34303dcf7a85412fc381b178d0258ac13744a24f151c9ec5a91007ecd10970d407381d8d069d1101d0e4a457942e290fc5cab170dd11430a1715c59678f1ad472bc7c8e738bd1660634c1446079c917f932518732af9495e9cfba51913947fbf782f0e4b91a5ce61d2a1ecdb06ddeb952a4525e44d8b8c99d4f21d2ede498889aed43d76c0fcb7a1adc6d364ed34c9a11cdae077fac0eb36af90d34c9ecdcafae8b79b2437a2688398131cb30000d221289392c95e84719b4c50f7121cd169444ed3140716fc0399e409b34b2a580c73c31270362e16d546034c093953ae1cd0f6a25e878d054971eb8aed54e03449c9f6a25d8b39b0e7012d5ea8c9bd0b30e703b192a5ea056c1c3bca82a8f936487ca91e2edf00b3b7a0c39a160369b41e809a243bd8cab86564fd2c922dc8b4a3315b17ca35be62fec99eb3437a1ad46798bf4b2f4683d0d72305a3f2f8bd3344594ad8b3cd07a1ac89b8e0b (by decide +kernel)))))
    (s 123 (s 100 (k 8 9 14 0x1146fc9f6fd42483e2b2b46d28813dbd13e705d5e89f7464578344f305fb78489f0424d168b17355f260f02c181362d1f0635c827a8c09f2b3486f9a2e0b61a23403fa40b7cfb7ea52f491e70587394b08c86d466c7f1ca4a6a306f018e6268d7e31a729f4b0e0987e48dec3eb85038dec2ab02fd3e99630eaf6cb1db23782b0cf9fd7e9dee7c752a52634a49501783b4f37721bf26c1186d48cd4659c3b15a66f6c8d3b5dafd4c61cab1af72c371f964b76f2ad546679461f37c9f746665c124f99573943c08aff4b8c56a1e8ce7267c11f3aaf07e903cb3a24a5027032a7a40faad8b8cb9fd28ce72ca34dcef9c0e9fafcb924346685f24aa976f43e14abaaed6cd7526dff5d2c8c0ba5dcc148e9519c250ff2e16af85918167cc6b7492793e5a1619dbd0fea4670a87c129faa04f2cf9ad74375f4b1e1c60ddd69a21c83b1f0961b8552add5c0e40285a33cab9660ac7b0710a55b73aacd23781fb7b0d0280c5b87cc061fd7e903c6f84af0e7e903fc3861c8dd395179a46b5adbf934dc36ede59caf0b7512fc7c962c170f74c012d46cac201568cdeb (by decide +kernel))
    (s 98 (k 8 9 16 0x85d60b8cba40b421be153c4bc2c9227aa7e80f73d086b31be5568b83e66d561d552ba21aed653b5d09480625c8fd62ab2a752f194aee4058d61cd180d924a1bdd3c78106f6085a961faa37be54e87a930cc72b97aa9160cb2b5d6439e8fcb9c8d52c36545c289c26d57d0164585c339e1f831a97992e2d780398670ca01aa81ec8ab0cb2910fed948ba9a9257ef0295027eccc807366792a4365f5a0d117922c09cd69955ac91603c2c368b12681fe58e54eb5e355821acc7a35552e07654bd4bf0e14bfc709b7328222d4f749885828003620d759bcd17195a414648b49a0580f472341c4d84e1d548f460d6b50b90d04885ee5cfdc8d352f0b0da3983d461c6a72b5b970b2903ad416f951a163b70e8ad6a598ed6cbd72ff531838acb3a07316483f536f854a635af46aa073ca3254db950cb8b1aef29b50607e23407a579b4a98cd702e8b46657eb073295d1d6d7105e0e4743 (by decide +kernel))
    (s 94 (k 8 9 14 0x91bc4872b372f0218d0b0412af85826313e159a27cbe88c705a96cb840c14de0e1664c6689e539c324166334982ee278212643948921106520a581cc48c16a2073c98e0bb5abd3bf13f48cd866a345b80e129dd468b331a936503c3ecf54540664c79be60f50ca5dc0b8624dab952aff40b40437849d38cb114bc2d569161e0c1e18670cc9d910c16a8dc38e4b9a9dc2160830cc860a9663f48a8ffe9b4260e5464e19826669914725be7e8800d578267fbe7146e0c699f499765b57e5c2450464048b8b9da642e69348f59adb4471902d268822d4bc2e565449cac032ef9e2ef2242e735acd87cf32e2422f0b21824809fab54c9d40783f79b2d666864e3a960c110cb998d11c7f0a78166351be28acf21aa4b4e380df0f5cd23ccd2f5e09a0d7a29605c2a9116c9b0fcd7b4814b382c0723ecd2569a8856203d278669f3c48a311ce61847b771b061f2fc992566bd3c2c0b856b58d452f6be901eb785498b3858849c177915a203d90914b45a59d01d9090468b6b2640385b2fcb22dab418258f700a4d13c640bc2d66f9cc6a5ee58b8f399cad351d0dcbf73030c97783c2f574e20f0b9daadcc98a9f81733188d86aa589c302c8729851ee3405be472948c2adcbc4d96f85dde8b2f89a55817e37cd77316b45864546b4af87e971c8deb (by decide +kernel))
    (k 8 9 16 0x1d93c894560d3381078a35c6b87807345b6b21a9730cd060a1dd070c570fa531f29a507236adac0be4bd42634e8319b546b708c685091249e226f04c74bc30b2182506a8ce688e72e79a4c743d1c2b3787eb889351b57030541879a60e0a810b2063c5e9ab02d8b0516e034cbc79f0a0c36d0d0ba4ad52b1634b435ad0b31b4dc04352b43cad1de9cb85c3a521c969961e8685c8db235e2bcac53090b7483c7a801c5687c5690fa4ba4c2d715d0e92a7a095ed44709c2e07a384b15287321b2a85c021a2702d06f4d59578b8a57ae6ab8af2b52bea856988ae8783b5d1477a8499d0813a3d9b842a553570362e3267429063469a3b5e49842fcbb5f591bd635b8e268251b8e466b16d3519cd643a5e02744ab0e3943d488317559e40915fac66a90b203598c16c57a44a2b073b7928c84ab967aa279538c6bf481ec3f35fd28ce4cd701cb30e7238ce5f4443409eafd1ad33b9c66b9233c18ad100d13d401362eab854b9e40e641a0f30e6d5eabe4db98d3ced9183aba36acb3d36d407a3dac0b3c86d92ed447ab0384cf6ad5816c5be6cad3a840702d720392635acab41c2b48ddb24305a8c2c9b3f4c662f71a326bd1c6532a37409047190240d8ba49645be05acaba48d21f03152a2b7198cf2e7cbc7257a32130e3c1c8e86082f240b4602a326b21e2c7c1fb3b782818b02dc1518fd32ddc65fe91aec3b35c932cc39c8da69546408c5c1d921dc0b70990ee8cdab7ae0b (by decide +kernel)))))
    (s 93 (s 100 (k 8 7 13 0x840f461a62fcacd385cd835c4d5ae4e0ac7aaa306b5a127d9b3b8449d754f812d46eb2365028a1a5a5535b843912e06c5be55204a206c312663d49816eb9f224f8f4f1a3ae8374f0a660b9aab12a40f1adf25dc1519b0e728c60b5a8c940fca89af902cc0d779f007b861c8e140e393ae23fcea548cf018162b615a4619705ca5558b949d732d461ccab (by decide +kernel))
    (k 8 9 17 0x2a877c5a1dc0f29f181ee246b91231f074ce22462c0b74ed2e606e331e2b962e12b5c4077b1e643ba069b0b23dad7225d8b051be721cec605ca5c7c315b0963d6806d8901cdcba4ad2a8736acab89b136c3f34f103d192cf103d18d5d65c72789b67c569ab55aa4edc29231262b6ceb993d1f035c9266961f24cb324b572302ff22a2dcca468cc39e225d8fa4d8e0ef924e5e25f6bb1889762c0bd4c8044986d4adc6631cb10cd02077b1e27b459b5dab509762c146f31a2dc39d8c0b0512ee394897adb35d93259b723ea6c60a04d5873467c3fc86d6ad72a35533daf0e743468806b8fca9dad41ce4655c171973c809af981aab862c49c65abce6a8af66dfb274fb3204b51aac91bb82dd32a2ac072d541629a0d2a6a5a2270221d97e414c6e782a96e35562f03a69d71273cc6c3472e58e6eb32b1a0d022bcaa3ffbbc60e9c6d6239e3c87d52bbac4b21a8e92e3528d1355e2d8bd8c1688dc816a5daad754a9e0a2588d52c402c8624e12741252c3fb2b5c0819ad570b2184d0a2ace54675c4a4b348b74ac06893b1873ac82a0eb2e4df28006984ae522456e2c0e66cc140f4bd5439a978b93f205bd203248ea312e47c30c87156f159d4e036c07372d268714b1c927c6390afc372e6904c774a2a6f98275408a63b40e3de088302c72e391956c3 (by decide +kernel)))
    (s 126 (s 87 (k 8 9 13 0xcce3fdd287cf0e2914c167c367aba30eb5ea05f0eb505ca6f2dc03c09835a3e663f5d2c3ad5874abdd00905ee40987b55acf9d8ed6da8f6b8dce56a7235f93553e47329ba7e8f54f8c435aa09f35ae09de774fc38a58b29ab5ad3a4ad7250f1aceb9e61b50fa566e954ac4b48598e96c799b562d6ad414576e93045bc1e8db35973fc0d18c7387b1c174a07ad3919e96c61b5001c3698f467cc57a4584fe8b4e841be604d309deabc38e5559bd57d98395362ca6f9e754adde9b8d3280b1aebfaacebe727cd6b9e6a3c54bec71e879573de6991842f1acfc12178b2a68f0788d59f70f0a1f2946761b9a6e9b2a5d6729d3c3365cd39663971c16aa6789aecc6fac81e8ccae1d3c10e429bc5546433b2766652931e0cf98672b4f0cfad5619d2f074a87aad3e7691af047df4b3afcbf73202c6b9e723 (by decide +kernel))
    (k 8 9 15 0x6a99e53875ab1ee70fa395dca9649706306c6aaaac4dab61d299e96c607be6eb3e619d4b1c46eb04d5a37b0c18174a37bad022a30dc73cfa69d74d3a15deae822da24cee79a50baaf14e94a63d5aad8bb543d6bf5bdad484c616858d7ea6a639543cd5abba6b9cad16aad86a72cc313fc982a76ae79cd45b85a1604d8729757572cc6eb63d07cc15880beed22ed0dfe77cdf81462051bc7587626aeab1c9f16b3531b873a32cc6ad2813357e69474c6bd580ab4ce06a52a6c3654fb27c02cad873cd46ab701cdc0c436e7674f53779921f8580d83b9e0a2dd0bb1e83480db1ca81357eba4c4e54bb95334d8026c3d4dd3a81059d9cf98739c98b087daa57b5c1e8f52d5cc357a96af0815deaad5d852e9568c705b29129faaca0911a9663b54271aa5d8cd6ef0224c17498222dab61ba86d755a52cc6eab4a7d8e1557cba503cc7a33e74a8b404385d8ecc383625a31a174a07f284c7a30da67d26afbae133c8b6af5264620b19b0dff2a923ccf7cf96d580dc6810c6c3fcd2f901e94c7a33e6a385e3cd48f33cc60d5556c3f34c92878085038176259d281e153c0bb0d5c16496ef600e679803ef361a6b8a616cb96689b3dab82c9267916c37524b1c076a95d879aa7ca997290398f067ce46891a33dabcaa1e0ad5d57f943f4796e9b2840b14dd7b1c281f496b82d16c2e1058ddc0699f74c080385c20534b870596c314d919fa7d4dd422cec6aaa5a0cf03d8919f30e683 (by decide +kernel)))
    (k 8 6 9 0x22a30f6762fc909005acd90e314a01a83c1799b3892172a47a7e6d93d8878f872b938178a04d06e354092cf23404003e46359f3 (by decide +kernel)))))))
    (s 100 (s 99 (s 121 (k 8 8 14 0x6b6b07b1fe519f2982dac089c658f0bec393b7e9320f671a7e315bb7f941f936392e5fe7cb839a60e848cfb36186758d029a7efe2211d62bb7911cbf57da6475f97c91ac2ba1f4dcafa3639a11718ed983af0c4a489b165b70f300cb1b4d63cd6d2359972934c8cc644466a34754d6439615edecb473c94e6241c818531688720e1563fcc1cd68e0cd868b6002d309469e3705ba7b5a3382f53d78e45691ed9f51a8d410d342ed2345e4570b4e846a332da4de4615ea6d335a0d467e4bbe1433351a9ac69ea851e485b394a1e8c5634f53d5ed6193be461e24bccc6e3 (by decide +kernel))
    (s 125 (s 118 (k 8 8 13 0x3b3872dac732cb6c9f29c1933af01a14f6be58c8d72994a53ea66e141a73b62926f6529b3394e894bd51394b33eaed4a82988c06eaeb44d4bda973b2a5da2a72f9254e79d629bc88c2b71a010f0a1ae87c9f50a6e376f45b61ac8aba1fe5fb970af61c164a07c2072b8d177c1a28d052d237d0c957b89de98665ca7af66766864b57b89de9866351a296699e3794c5e1574c1ebe86951690bf51a8ac69a2af334c371af29c6e35f6b01a275e66374a395d15398d6d6bc226e3 (by decide +kernel))
    (k 8 9 16 0x42b5744b056fb34b28979cd123f81af421f14047ca2bd788e0b4e68d5f07a25996b6e98011e0c16d488bcc19af4725b658b04e29d583030579e562ae349680fc08ec7d82a20721dd6f548e35d1c95aba1094174b454765652acecd94cb0cd0fab15304c2afbb195cb070325b89acd81f13e30db435e623dac2b45a513c270b81a207451ce7820729a3c10292af311857b5d8e5214a34288bd588f946baf05ebbb72200c0ccd1743d39117af80230a7e345dbeef014b61580d9e0c0190dc389e89a2d288d99f560da72bb96a910f57582f5e30a7059ed83fd46999ca6090a00a440d0560394e2a2e575da9cdcb1a6678b8aa4d172ba2a7372c6806bb7aff1e0c16c7432afb2880c96f2179320b2afd20ccd277a9e768295f2ce4a0baae1b4d8d7bd8df1d781d7b98e16801e181da40ebcf2b2daf357817f540f19edebe87b9cab4d9705956cb411abd794006540cc47e90609c0e095fe350f5b0c1948094b57c19ad0aa1034b5a17ab295e5b10b074368b46af5e00e2bdca2356cf549447d586d5e61586d41aa75a49a9340ea35a86634c97153b8d60d144e2545ea852d7b5a3a0d68b036f8c46bccc79903c371ae8a025227e0e8b6ba55e644c728abcc0ea342f82d3ce994eaab1ad199aa3724bbab7299a214c0c8f42a68abcc47832ae5287ca50fdbc99bafa44b2999c066b4c6b2a731196746f348809d15688255e530539b97d982139d21fd9b6fa1e022b1af070c5e0b0e8b94c5e75aa672eeeb45965800c46a3066e3 (by decide +kernel)))
    (s 119 (k 8 7 11 0x56399f19752eff425c10ed0bc158675956cb40e27f48314779002744a8ccb85220282759254e21bb85655f8f46bb7f20ced337b28f32ac10385e0be6cbef82faf2ad92e9ea4326f53f568cccb8cf5e57f8c6b1cb04649ecb072bd8032951b260b46665fe5960157e961f8deb (by decide +kernel))
    (k 8 9 16 0xbda57991ae019f9ae0e67b4e1639aed77b70e55b966b95826f6057dd7e9702cfa0da7598e1f4b0dd57989c541581d60fe4eb0ae87696057e1dd4eb139ab3012bf0743b9b872bdc7e3f2e1b4a3735a3cba0189e81976a27da0bed6c66a891385655fa5c7e3d1c642fa3edf4ae7066cb75ea4009c9ba6cb20be870465b2b2a1657b88cc66874ae30afc635a6db5060b35ae0a57b0fae105dbfd28932ce9c280c47c971ca5d30382d19bd74b07355e6c7ecb1ed2c7c2b19965b52b8ed5a62dcb696d63c934569973fab9aea9cdd4cb3acc74b5bbfd6005a1c670416eb77ed7a5866a42596d53e0f71f6cb1f5988dbaceb2ad157ba6726da5c9a94b3248536189c942fdda232671b54a26c37921d1493982a785374d9c999d65b71827c2044b63c25c63d832fb26b8b6c90bbfd08cb6e313827c23acc689c3bafd7b942639d69b708143bc2b2afc7e5fa418e37365a54030208d3ab1a2c86eb1199669120bdd2bc7199e960e74395a3bdf2b43af2611b9e270615957e3d1d242f4603d7cde0b51834f28c6734445f4a85b9c19a67cf123383146cd75e55dd60f9e24678cc644e8585157e3b4cdf94d90ab1ce59466977fac47d79568b41c6ed94e7d92afab466658d619265a90c14af82dd4af33e726785344933858c80d86ec5748cfcf318324b052ee67852ee55f8c4719708c05af9467158d6f5a8e160b8b7faf5acde4b07e74506b9c8615e7d19285e8ede0cc3b8f15ce35d19c26eb8cd1c2f658cf5f432ac26c151d19997e99261f14affafc635c270f12ba9495f079970987eb41bf4dcfc6f5913 (by decide +kernel)))))
    (s 120 (s 96 (k 8 8 14 0x2a70ec7d097c803da6ce586a37514e8de92f7591b8c568907bde58ac006181f3963a8e9548c340b41b54f58e646e38ad574816d5e0b62bd24be17392807055c8f064a9b40bc5e3902dc697aa6809362e120354ef592ad705b245a60c954f55b5d6783dc85712eab4ad068b0922555893f4b891b0dc69d3d2a30e6237553e833c16aab0c978bb931d558f95b14d965ce0b14c3b0dd24b30187e5e84ad57015386387247a902a0a18e24ceb84c1dc566469e1c02dab (by decide +kernel))
    (s 93 (k 8 8 14 0x11297c892621cd1e3c83d525cb1ba40bad79a8c8b3692f01c9e341342957fd132b244d8b71c56a94bc48ab2f848b7849561cf93149780d4bd99c1e018b8182d4cb9d69aede3d2a4f3cc9f2bc48e68b0e60369b590ee03c4b9e4c4bdc6c5bad59ae4cb21c52e33209988df317be74b75a95c8824263177964d16eb52ba5ec5d82a0e70582ad74bd9327d2d926b68b0e6d5be416db35da4a6dc889587006a961bf5b17194be451dc156358160aa7715962fcdd3bc80c0f86c28e724b58ba5e05b8e2b59a2b6a982c9dc9aaaa606a592fdf2099c2628b3038da4b5455bfac4b119282d93c5709ccd0dc7d779abd52c4fae32fdeca46058d6c3 (by decide +kernel))
    (s 87 (k 8 9 15 0x296142738130ecc573e6a384fdf6b83226eb7b5a8359cd66e37e0ec1ab1f403cde09a93aafd9a98c6b51d2b1cf83791332f1267932926ac34e74b2dc988cb726653a49cddaea5e931b0d39a9341a8d56dddb689257d4c96142660df69d6e5da604102a91cb4f3e7a346affa63ba9d7e9d2a53a619f3f2cf6fde57b2907f8f39bb5dc77c9396a78771a170b6948b7c4a3473f54cac0e937e8abea98afb564c4d8b49ae3cbea559aa70ed4cab02c5229926aa39faaf0fab59559fd7ab6bf59d6c31da742255eebab4abc1ce50f3acf98d695fa5b6a1ee73a05a3c3e66361887c1e57b2d771271b259bb25c67ceabc182d8107bedca39f4a3ccf9e964b40ea36f2032ad934ddc9c7ea0b4799d70c255b882cd44297721e1f361c3f7d660ba566e010b4c829555c998343dc60b50fcca500e952a170e032ac0b7cd67cbab006e0969ed01956c3acc13a9561d9992d71f65c28cf98d723dcc1c098fa481ed92ce951d925c4859f31aef334c56156d6c675b658ac0d74935b1c1799b29a35b19f361893 (by decide +kernel))
    (k 8 9 15 0xa565501cc88d34a6c5e1c51996a954c736ae5a6565dd5ab3e1d70a80af45497181305a59abd8625aa95e8557d262b0e52c0daafaf3542e29870590d93c3963659a92931787046a34695966a80f63ff2079e6c9558b35b1c16c3126d354ea98a0e29ccb35ad51597e26afb4edf622bc1c2d4248d5f1505b16cac780d83ec61cd9649878da4344a39c1f55c298b22a44b3ad86aa08100d468d2b54982bee879cbf045ec9d2f6fb566e55c165354629339132fc0f9d20e0165509325531911860391b2b2c5797aa6891abd99c1ec5c2408b204cdd8f71a2dec705b0c49c0d76c317a8f52e18bcd766a9269d330a3b573e1c89dab9d8ba2e79ac18dbf4279aff275cc556a354913bac6b753a09e96e87402e93a90181e44cb387b495eab242ef80e8f98d6535a96344e7c8ef15cded96cd66e3b8158ca9326006c3519960a7df125580056149abe28681692d7d56c33a769b532cb303fe31c062301a37ea48955ca532d7aa7a86b61fd70ca7ab0a7a6e8745c90fef361b01b0f0605aad5eabf59d492672b6381df2c72ad477bdd4e9787a492d3a60d72c7d2c66c3e7c3ad8763b94b0c679ccb3a7a535d498c1dd6f18359ac6638595265340bc1b0d5676fde04c36ad899ad96f141aa56182c7e1c59ca6532583756ace9bae031d563960f5fd5562bfbf00d6eb1902dab226e34ae527dca6b054c0639d311bad5f59fac0b35921bcfbea89e6f81a273e657b1b0d4624fcb (by decide +kernel)))))
    (s 96 (s 123 (k 8 7 13 0x551ef275563a552baa33f1f96e946e05a374c046ef59240f023ab803c08dcdef5af81d7695408e391c57c9a503d8b557bc0fcac5b0e9317e972b0dc6290ce87a5ac380b5868cc8759f3e1dd7ce8cfcf848a5c605a3a48b74609325a5603cf448c2be593e9e1c03d452b138dab (by decide +kernel))
    (s 126 (k 8 8 16 0x16c3a0cb2514ad6a587e5e8f1bd527b2b5929aa314b6198d5bc929c0a1771385229d6c3a492ad66a15ab25f554bc0d182361f8fcba49906df1e8c36b660ea902d86276a7ad470352815c16ce04c353f12ecf3e254e65e8c468b783a9dd54e64835d519f8c46d4f587354b77304954c730a7d9301543a4e938ed75be1ff2e7dd057aac95493b98dc1d91d6c3050a02550a66a17d0c5217b8d520aa902c46148a75b0fcb148a429d054e961d158b71e8dd4164b977442bd56c711b53d695c30e960b4940ee2abb5e485f43d2f07ca9354bb254b8574385c76a0b6ab31b43554ae24ab44f29eb11b0c3923 (by decide +kernel))
    (k 8 9 20 0x14b146b64fa58add3d682b250381eb509330c89359be70e6c5d2454070f851038642859ac58ac570932469605d2d24468916b3ae40576301b801a075f9ef4f9248b32c864296bf7ae744a45a88232e66a9dce8033da0457fcafd98e7a901d8fcb34bd786c1271984742e6237ad46492eea77bc39de538d3538a4c586b438a7de4eb265d70811ad0f120147e5c0d53c98277ad2b3513bd29c14ee0301aac13d8e477953cde1962cd68ea2c624d870adec38fb1e792e9fa3157afb3e7e87a5bc1cae8a278e68ab5f9f734e8277ad86a305d44f8cc46851d084e7233513b1c49de4e8270daa7bd78c569a893d0ea2720f5a8c39a332504d44fe3a0b5d2e285eb5820414c5b8c1695763e94ea2b25d1394ace8328cf4b266a985eb11ba5aaa33962be5d2f2b05ae9abc0e658a68783e513f8850be86a9a0f4e35ae462b4172b8bc13aabd159bd0fc1aaa40b0a71b166b0713f8a08aac6271ad624f6b3505ad5d2b1ec96b15c6232584d519e3f2f40ab52377ac99c291f5283b709ba91fc4ba5a75a97b9eae2e9463d0c16a56ea77c9352502a5242ee8c79a49e2675f8fcba4ad68c922509774631fc6276a7ad46a97a13e2b8c17a51b0d02251192e8deb14168281dc3d62345b57a8f89a73e563f281d6b1664af4c7c57a5afc60b4ab9644e1b7c70345ab7e8c79c8c56a3057962b0a739644ee71667b792a55fb4e09d1409cf85891d7c913bd7e5c09ca9d523362e26a2d3bd18ecb1fe4aba871b6d3be1b8644e77a971344ef5b16c32515be3c1ecd1586c2af234116649affe1091d6c5b8d6b12663 (by decide +kernel))))
    (s 123 (s 93 (k 8 8 14 0xdc817a56b0e30052a63c38c0955619a5e24c7c1ca9b9ad3bc81d43a8de65ae72ba73d4c01e35a56ea3789364ae46b5c8de65ae46f4ac492ceb2250763e52c370b92adb9d57c903d8f94b51570961a2529c7c9e480d4525815197295141c256ea24fa9ae5d64baa7ca5e57c53adc254a57b795017e9618d6ea192ac39cb3b4bae57498192b8bc816894a618ded455b73fae16b947877cbd952f12cbdf317bad4ad2eb235817b5be40ec3250255618ded407556037f8d572f0e41655f279327e970a5e55140435b071c8e3302d2e5d43861b646b81c15cbb4d9bc69f8c32a3c593c6bb8e2b05b43928e5717e923e75adf28cd7e70e634c862a4af90e7d643ab6cc2486e06bc5719a0a0af618d7e9a4829578c39c16cad5a33 (by decide +kernel))
    (k 8 9 16 0x8b668a869e702a4a5e55e7726a51e9d928e81a6c9d1e35c816ea25e94635757a3b7f2519b4dcbcab1e705c8fd44a12b4d5b2b1e3cc49aa4cf1be530416f29faed2f5d8f0a35a33f1fa4f2379f3460a52f1a3ef2946603f49e7ef1bcf996448a6a93ab6a6f1ad19f8c6986458c73cb08260dd64f7aeea35d57c9a3c6f29ac5faa05a6527cda8ab61fd605acd93dd3a76127bd345128bc551bad7eb69518f4d87e385554ac48d590d5214d46393ebe6f6c9f70ccde8cc69da554b204c4eb3d5b1c0769fbcf9b13a4a6f568cf2b85ebe6facb0cab1ad474b4ae79854c95d635bac105bf24abeb29bd7e28d3c52af06537af1be6fda467e3948d2d237fdf6b83dad73874562d72c374fdf806b2ad2b71f974902a593b8d1d3f9c494b23467eb874679fcf1ce95ed442d3f574ff4b0c79c8dd4498562905ba7da4af618f3b495ec7aae4e24b4e8e0bf5bd7a131fcfeb279312f14b9eb7f8f461b449d2a8d006b7c795e9fea57e9e0555fad2f8f4fd1c8cf982d29a8c5ac169f0a6a30cf7dbe31275735b650809ce8c45b4a8c9acf98d3ccb1e6b812a9f38cb12ab10573b40986a9023e6c4c68d984c100d8e2b74f54f967cf54f88cfabcac169f2593b548e2b2856c62057f5d2608cad52bc1c28642ba571da5d3a5811f391acd6532f332343f57af0ad19ed6134c60b5caff5b2a338cda768cf467e3dcf9fea05d5f734db98fad2b8cab20fa9b95ccfebf6a6baa4c2938201c2f8d946bb8e46558d743 (by decide +kernel)))
    (s 93 (s 126 (k 8 8 14 0x1495ce54660f253afc5e50d6f92ef07ad7d58a4958b251c97782d6b81ae56bd56569eb962e154baa60bebc26c64e9d0dc0d6059ad83c972efd90af55fd09c26de4e98d6c3655be030a4ad375d3f33950b400b55a0c31afebb48d30e3d69199335565aae67a57574189972bafa4e551dc01635ce6c3a55ed6dbfe6b2b11ee7286b61f660f465a558b9eaabcb9c0c1586b5a8d73d7b2816db40e4a07f1a5e57b9fbe0af35c26716cb95f5f0a35c46f1794058d60b5f3640755a25e3702349bf4040709be37035b0e47f90ae4cec85010163263128e53d781e5275c47a9751be53441e3560302c468b71a51d6dabe1fac59d7c1665ba666a928c06ee4b9c1c0bb3f4c375ca1a1520e8cc46340a042dd1905f8c102a5a25e38291873 (by decide +kernel))
    (k 8 9 14 0x1546f16f57ea60fabe0eb5ca56a93158138e1f54ac0fa4b9e2b05bae427237f22c34dd317c093f4bccda64b1ad89199338593d680e1b68686d01c56e36585aaed403c395c56cb6dc04267c1496f372bd2e86df0549b80c6b02d9749c6c5fa595b2bb028b5c0e1d2b48d6b599c27660b4d9a646f2668ce471362f5481ec4150240d8ba4c5ecac40588debd198d6cb14ca3b4a904cbbd506647035ac49c3291665cb3f25c6eab5c5b82d01bb5fd68b7f2e24f5a9adb6e90d49ec5b5a3326649f3ceb82897697117b64bba320ec313f8db2691a60a37cadcb8d7295a6ad460ab700881f2b63ba5c6e93dac75a8182011f1a8cad19aaa332f1a0cb8462d7b5c8cb2040ba62b466aac4cbf69b6fd7f2e1a9cf08112e06c58ad03dd315d48cc6bfcc1dc2d7b9b3da66bdc9774609fafcaf52e34e814e41778ab495fc76d0cbbc8a4e5233f189e06c312663 (by decide +kernel)))
    (s 87 (k 8 9 16 0x1a9002929ba780f47a9e3f9bf27736573b82673709186ccc0d6eacb71b14b0d66ebb980b5f965356fd1b2990d7e311ba2bfa62d6d84e64c1aca6a50a8b79a72f61a2dea5bed22761f974929ab5e8df36f8182eea75c333dbd58d7e351e4d822929796f4a6b69aad4b4e70b88261ce9cf2674a2c14b03a771ff198d96f4a9cfd499bcd161d2e3fe36e6ea9dc2863c9a55f0e195ad858f56af055aed586f98261c2b549f3b580154a5c62ea9e6e770ce0d6bdcc37a5b23a6c33afcb0db07b4c160ba7e1c32b59f3d1c2ce5cb09a63b4a16e42f7da85f965344704f93e7a50db94db23a7b9f3e7205e0eabe49d2e3426668f6fc998d2bc9436f334e9ab3b57ce06c595cfebd4b6ddaf55bbe50d2c80b45b793a6c33e1d635a571359b8005f0e079a1e6a5fe786ec9dac83619ecbf1c627e66c9c582667c91265aa6c9319aa97351e66580c7307de6ebd1dadc755e0de69908d33f2be49f764c29801f87179b45e49f3e6783d2d14fbbe703e6c80f7c856293e76fb29b79d3c2b7c817d4d49be54b94d2a65360b866e97c8df7e869bf374e501fc19735df27b6cb5260b6bf2b0a9de7e8412d3e0d382fab452ae735198706e378c1a64b60b2bb2dac6b6573d146b851e60b45f2bf2e3066b5ddf26cc323c10f34c86bc1dbed55bbd37ca352a765d4d4994d6ef4dd36953afee56ca31d83ef375facbead8723 (by decide +kernel))
    (k 8 8 12 0xa3440df4a0811d394ad3001996298546fd7b81ad1599d78f16b858580230270c3f18e6d355d2c30bb88c6fd1b2c35a4c52745cd6b1c4e6b46b750a6ead59736c8537394c33accb01a8ac594d0aeb588debc06b3710e31ad122756230d34ce06c0d42b0d953454adf147f4680c2464d6a34460f2b61f8d460aad57a587625a5cea46f1190d1bc0b50ab8726333eac52b435c401053b8edd3e6c80749c6225d9d2c0fc69b69bead6a656f9fbecb02fb34c81a4b6c3654e66b5656a361ae4ebb0d0bd732dca6c53aaf4b06b90251aa411a415b168aa5c437779a20a9ae496ed731831a6a90c9d3b302635924c6fd614ddca6fde04dde99ca54bc6d1195361b8d2b (by decide +kernel))))))))
    (s 98 (s 99 (s 121 (s 120 (k 8 7 13 0x1d93ac4d500137544cdff9618135a67993de835e78171ccde837263964d8d3337d1634f87391a71dcf3a5dbaa74f54c635c8b5ca28dae1d38b3cc964ce864ae7ce499c815a759a9acd7601321c98e50b8f8c8c69ead0c6b518278fa23c9773ced604cf3c7b0ea68f7a2d4937f51a92e867935abeeb61d8e0b (by decide +kernel))
    (k 8 9 14 0x7248b96de3e73c9e6725990ff6e7e6574aaf86a9ccb331ca2a336125f1cf299a19132daa7da85a1ac329ba432bcf8bf5d49b31c973ccb0f1c97c31c88d1aa1b022685e173935fc4d36f559dea3626b37f2c94eaab41b57e535a2670ad337aafa6eea93af80d6d93571c67ce347935719aef698643344d6b53c71a04f8f998678e8c4509be1c6759aed9992e0d05b94a22d3333664a9df68c34d8ccc6baadcb0c9306bd7ce4c89a35b3304cde097196da2ee3699a8f013e726796091ad999aeed3a6c3bf06e0d66273360d6e9ca2d133aae53e0cb42cc65b65274d120351e1b235e02f10b01b2781d68d5cb6c80d853ae8685ed60b416ed335f84d1bed6ad133aacc8c6fb6aa531dd841c2a72348392c1698a992f4c6e699639d74174cd46f27fa9069b137db54297576e0a2cc174ba9c930cc33e1b0cd23a6891af036b92dcb0c98b2556cd92e69f10ccb6df716230e9b651a1ed725baa2d4c9d3da1e665a17c3b19aa9e8ecb558292a0db34189b650b1acf237c1e6ae3b4d141ee1521972c6a86ecf568e4b05c16a17558d133ada791a7e0f305873dad961217b64038cebe5b1b54854c96cd05743454af47348122bfa12d14636599c102d013ed68d75e23301c4d9bc038eab51a27a306bf8dcd0e09b28146a340ee31acc66a3b4986aa3a1865e69b3303b4c69b78015b83ad16c1851438c896e5d4d6029ea7aba79d29314ea9d70cc94981cdaeab1cf5792e6b0cc72e9faf6b74c1188831af8723 (by decide +kernel)))
    (s 125 (s 89 (k 8 9 15 0x6140e136c7c331b0a830628c73c703b280daf103f1fb2a34a6ccc13da3901c17899e0c51e234ec88fc02a09af254a804705be7aba033d4744f1686d83f39b2edf64c98ccfab8cc6547d9b2f0230607d41688d75da278d7f1d4d03d8e1828320b04ecde3a931c83351c73446b884502e237922580ec70d26a9232830628d29a246b8885f1824cd5025d6a37c60e1680e0bd5eca67a98e50665c298c18a3eae6b1c8d7fbe86cde020f11a30374ee60f11a0e32e4e3e2a3c6041704d976b82599b5b960952ea7b4ed02614068311e8e46ba66b53c1033a2d163bd1ee9b1f256b7daa2d20c7e69b59598a2c9d17611602d654f7235e29c9dab90d0290ba1b2d0cdffd123d9163cc9373f568634dd3e1d20c11ac4e06a170588cf2798e7f942e36eaf5654e07ea878d076937f5b27033adc7aa35d022e7a10d711ba10663f5421ae8089c2a770fb4039e4ae10b1a6832bc68f0455a33 (by decide +kernel))
    (s 85 (k 8 9 14 0x55ef444911aa4cb6b96635caeb4a779bc99f63be5b14cacf303eaf131909a04d6bab2db3785288c6eb77ca731cef17f5bacccbeac47e32da89a2f358500f6072236c6a90d9016996d1180c1b1a534481e3325c2bc44745f0cb682f576931f0d59bc19a2d922407898e334519424a7c324a10335265b6029f69418edea9bcc6636c7f012bf0f54080cd698241944635c85bfadd694e1baf089f067c0fab11a8ebfa8dcce4c03a8b5fef6a235da078531eb3166a35408dd3e146e63ca7099e1266a139da8b35267930cded488540350fb4499becd35d6007c329a8df5a6701a84e76aa3ab9501363166e5c2e9f2dd173fd4c7a514df3030b39bac35aa4d172c47e3a1b65f34dca9d5c2419ead37e4867ab522a7037c83d7c02a61598d31bfdcd98a699ded0516f64c49cbbdbe94e60b63f12fc714f72b5b7f0dce1cab2573f0f44a019813f1bb7a80522e8a64c0803b08bb48b748c6b592f5e67222335e6e3 (by decide +kernel))
    (s 77 (k 8 9 18 0x1f3680962c314d1e142b55a25a3c3489a49cc953b8959ee144a59e2a47205314dbaa1d46e9f4312fe7e3754381f818d4e5d28f330c2559b517935f8ecb8cdb26f74ef3e6f8c0700aad74a38f96cd9787b054171b19ba4acd86d95a5e705a3f781cb6d8e33616aeb7cb79685e64c0e54f4a1c4af215fd619e05563b55adb9b289556c4f26bb72a05b89c278c2fa029e6f420bbcd0a5fef05d53d661950778a6860bd4ebf5af20b39a8927db2ff315d92bad0b3d82d83ff9eb34e7e90af83d363ff4ed3ca74a9cc124416764cb699c8854c34a81255d4df255b4e49ba47b7e56a49c3354defee88855fa522566cb9b5896e592d656380f2f7cba47b771be4957844f1a71cf9315c64efdcfad93a1865d2758564b5cf55a43895cbf189785e27cff34a8a286191aee425aa5cf84d1c6992e9705af342f72345e0cd7dac303ad20cb6eab0f1eab03ac66b0b2c2b7575f3b8c4b442bd16af57b94271fa98d31da62acb61c16a5faf5f400e6b5cf71e1ec68b2e9470e2bc560082f26e53af174e6f916774a332fd7d599daf4b6bf7ca6796670596d13dcfcafaa5b5b84b55b134e68917dc82cc06635f227b9795db29cd568b35196d13dcf3a2db05b8cc68a25eb43bcaf20b2ad4680a3fab8d33820b2268cf328792a1efcd96dbdf26a8b25414b44a20b61833 (by decide +kernel))
    (k 8 9 15 0x265c5ab1cd680ed56b0db64c2b04eb765ae4df68d3b4b9e0b0260b60b9b82d0a65b40bb073eed2da6cdcf05a737573bacd792057638e0bb27a5c24326b4cea3cef85ba54e94c33f9cef64e19ad33f0518579943f3b8a59ba8b26e33ad56937dd85429aa6b3cce1d4233ab96d2a65b5268d30acc6b37eaea3758158eec52592dba58aecd769ce953bc245ba730760ae5c4fb6b79b9215ff310b84c1ce98794e06ad02b93c5a9c4da54c290b3561b33ce68ae2286b49b31089d7f772a329c2459a7207c3619073af3395d386b7f9b934bb27436553f7362d544961257dcc37064538ae860992f08121982df1ab0dc8943dadd2a5856cae9926d323edd1106bed793586b0d4bfac4bb4ede5405f540b8289634df6d1eb46a8ce9457e9dc49cf666e9d60b7d5d23a5266b7f295e2f12dcb01d0db25405d87aaadcca9345cbca688b31c895d60379a2dde6dd7459a928d346066aa404ec7c32480e10ddeea44e0f4112cc052a01f0d2ec3f34ec6a90c6e9f34cd70a66bb114b59cb301b5b43975a2299a6cdc534372e4bb1a55a7cd7621e40943d335d0b4bfe6c3508eb26705a2e7fac1ea5c0655224a77e27aacc5265b60fb5b434eee5e964916ee475b8eab (by decide +kernel)))))
    (s 89 (k 8 8 12 0x7e41d19e6c0333543eaf1af8b6788c1287d81c83382eeb44b2cdf42c6cb6b4342f41961b5b2e0ce859ad8c144f13e8fc78b8d9f470f153ba4df2f16487412cc7c35d32cfb314c19b654bf50274f15076b640ceebb4a03543d8e36daf567442ed3099731136cb4189f4665a3a7326cfde7463b5b1a0abf1a8f56128c31de44fa31c8e5460ced5954517eaf5413a30609f16494735b2da2eeb8499d0f85409f4665a650b0f8cb90250b3198d4447a3f191384c162997f9f1873 (by decide +kernel))
    (k 8 9 15 0x6b244404a372664a02369d1d506a3b19a8d711136868951da89c9844c3885bacb70a09f26fad1a620eb55aa7ba0e6a59a81d68d4cf63448ef628c0c685a3879270fc1a84a56332fd6ceea0752cab01a8fd6c933ceb4582a11b4a857a738ca9712dcb6ce52f10b41a47f3a52cc6a37544950bc2e32075a45cb85694216632268dd1a51ba31a1783648d4ce54c4d126742ec69924dd61b5490b0b35c2adb6353ccb51a20d374a596d139958cab61b6972fb2493ac636037682766293ecfd453ec9d5d66351f2649d4460a250bc2c0681d6912e582656dfc203ad5a5468598c89ba78f27d9c39f97e3bc80223e715a779118ed13c9e4c227c3b483046b2d0e6a4c768f238ddd08b6f1ca806045a78c71bba26742c469244b0188d46a34268737cd9e891e00f811047bb6990a731671789a8735f881e6c92da8cfcb9c913a1c6d35da6c93bfabc4ed2d7abed3ab649ded9ba0e6a5ce506b4c141789da6cbeb735e262cdb207b231759af5e807988ef23dc4f792674351997eb4d69d6cdc13c7c9609ad6bb259bee6d6eb8e3e6075688f39ae8846598a5ad95ae97fced5bbad7c1c0d7659db5d2c4743359ab1e9da62c30e384c6b8cd49b8908cd3432dab5ce916c87371b4b6cd756a5acccbec82b971927fa908ff8690a707598db31ddbbb65bbd8de6e00276ab5a2e247b6e37c9b700655a8cb2644203ad2d714d0e1a27140d713399a3982fa42b895c11efcb05a59a1896e586d52e8378beb0cb8c81e89689982b8b5b272a189623226d95db75fa6c6b5e10a2bd461cfc7a3 (by decide +kernel)))))
    (s 120 (s 119 (k 8 8 11 0x154ebbaed5170cb3bc49b25ba9de9b4b9d96a32db078cdecd96a333f472368fccd861f1f32a341a05c7505b60bd1a562940aaa3cb74e92a9d7e0a3cb4065baf1d479e958d6bb65283524ae3ca65361b9ae8e81a966291e6892e0b64e853d4723548d764b66cf45b092cd458a93a644bacf23961a56a951b291efa4d4ea8e9bad9cebea6eb4a748b3f2dd5b2aba1ab4ba2c89a0c8b (by decide +kernel))
    (s 121 (k 8 9 14 0x9caf7e4ce7a9a1f0015c935d0f06937914711a74aa4dd0fe1af3956bfcf0446c8d56911cba1aa812c71e42f392f4be482ae4a935d162b66f9a35013042bae56bcd05129b668ba163549e48b55b079a6ddb3952ae044a55c0a09f65ab74d1ec12817d4ff20547dc8111f45d36d69cacadb3955a655c1265c136cd69639af8bc4e24736286b4d524a45cadb3952608a3ad3a6d9e476db136d1251699972a58e7220132f6269b50139af7367040b81c96836cb2fb2e3b6cca91545c29124b91bc79ae21ab540b8becaad570366fea05a2f8725f972abb68fa6fdb3dccacd1a809cd701072366bb2dddf9610b1db6ae4ecfb2c3a6ecd5505f26b26d57dcc51a9da469f9217c5e2057c9a85ae45de06737c9bbba586f0e0aa6817c5bf1525cb1a1725d0c6b3cc1fc79a8530a9e0ecd5325d8ff2a73c9166aa722856ef347b5080b8b4cd8f86c4d33c7048a4f9ac1b6e8563027e59ab2a5ea91045d16cb638f69b34ae1a6de3dd052cb54ad75009b3c46a91045cd7a90235e18e546a931059158d06c353345c2b77021e60be1b0d2ae8106f5f59222a6eb4e9070545aa8de820b8765c58ade61a68959a668f6a639f2e6b3cb5761a04f2cc58e86c3 (by decide +kernel))
    (s 125 (k 8 9 17 0xc56ce56a78be14bbcd7654f0932db205e5844c8b04888bb8ed5cf55c560d76b9dd3a08b1ca0da2e0bd2fd3eae3b53acd7d73b8939c0b2a60a8d571fade4cb2211604c06990a66b2a54b100f4271c16c365e00971ca6d46f42c069250b71bf3e49533751e92aea597f073b73e4952870fcc0b65851be39a2672ef871a470ebb46b71953e4be6dbee302e8bb5538a60f9aca8522c548b14b2242772f9def05d166371b0e076a796044dd5d52b6db7dcce2dee869db8a78b949b7052e725d17c3c527c65cf205de6af14d1f359530e0b6cd1e2961f270f4479967c0cb6cd1e35d46f0d2ec8899169923d322cd4f75a5a34ce6caa9725d9196392ee6351a0cb2056ac379be931b3394b022dc4a714113d544b29aedb1d549cdcbc9af9da6607988de49501ed4c40d6ccef27366bda45ba455bad9fbb4abcd7b4292ae0455cb339b55d572b2a666458e580d1e69134b6592cd3946371e0df35cc12bbc1a6392273ca48a59caf07114e4b7cb9f0a35ba56bbe50ec322f4b41ac096ed333e0c9a51cb0d398d38cc745da8835b97e8c52c31689333708b37e0eae3ca6eacc709cdcb7556f336c84c667c132e31add7d2e3d2e2fb649b14ff37481fa4ccc8b4ace6a395ca77915c69ba6531514e4bd1aa463a4dc3c5e8068b9be5c663ecc2f09aecb51d0c724b6b3a5a092c7204ab05b24ce5dd47c9f1a55f0fdcd37f6b026e3c1af3 (by decide +kernel))
    (s 133 (k 8 9 16 0x1a9828ab4851173ce8d699eab71e0ed277de6af12c13b942718132cb9e62ca0b61f24aa2b2f440aafc1fa9adc06782d870344a659863429a53ea65bef458a7f2546354e5f61539795765b0d0629ea24d93a5ebd39dadd3d49fa58e9dc12ebd5d924b75b2eea2585372e860992d3c950603406fe6039cc654e5e0d79ea817e50f2aa3a3bc1ae1364b5531b8f064b878ad06a155fc13692d579b409cf7a3570e4bcaf5a3ae578e303f07a5e2689066a13499d1d47e600138e94c8e50de1209b0e00b92d3274d463627f92a03ef3c7d8e1a84190de3b8ba4cf1f458264f5181361f964b044bf942e07a72b8ad5685d7b571e240f8218e99dc7eb43aad962bc1ce56be2df242d53c24bca9ce0f4b1caedce66404c169789c488da8c76483d1aa82d319ad33a9374ba619ea64b853c89663aacf2c1ce44f92e9e3e1204faba25550c5c08c3a51ae091af44dd4ceaa34c09fce9694ce9cc7345e4b72ed4eb71f976aaa04667d56b45a0d469811a44967a5b9d57392a30eb24e7304fd239fd5b8dd5783f586f646b6726ccc675ba4d3e5f1e87c06561f0e8635da5c5a5c557875ce9799e0e781e434a9c5e4eb2a779d282d336404d86b9d3f540989e9b3c09b0fcb27ec2d8d99d429da14df3a2ff33b54b334404d5e97a9b05565b0d06a974d5ee5c9f8fad930cebd5bca0ef2c31db25e504dd183266ab7c14b8ca1a216f961aa95635d0c8b (by decide +kernel))
    (k 8 9 13 0x292561be6eb71bc9e1e0d3363b5fcb2f0c1997a354b2f1e8b54d8c97076a3941aaf071e5dd66af9bad966fda2ac1ea6c6658d679abcebd2bad8ccb74b64cbc3a657274d93a1a8cbd2cf283d5a67a2d9262629b241a660ba66c90b026c3f2f338316ab9d24bd5b6587d39974322f568ebc1cad73a41d2c92e4c764c32ca005a0bc9ceb7ca9cd0c1c574a05d6ba0ccbd1dadac57f2c12fb79bf91738af4344cf6a83bc8892f2eeb259cd0b38e4bbd82af666325f29261f56070f54eb1a7f9b2ccb1ae14bbd01a8544c9e39b2fcba0c324b5e67c29e4cfc2634c72c09295dab39ba99334cde34e4b9cdded9b399765a0c8b519e5d547aa04047c9335ca9ccbd1bab2b9c0be3ce7593992787550230e1a8e954e65aa8a5cf45b0b4b8e3d0f05a05811879682eb1ad7388b252658d785d2e8b74de5af32d46ea4dfcfcc9371a41dd645913 (by decide +kernel))))))
    (s 96 (s 121 (k 8 7 12 0xf5825559d534247b7910128c43da856ede449c992ac0c56c17c392f4bfc832305ab9cb5fc58264f396ae4b4192d9d942be26af3aa1d9da876bb7445b85391ed7f904982cd8682c1396d475f25947bb28960365dbdc72331ae489ad61954c17b78ad6ae1873 (by decide +kernel))
    (s 125 (k 8 9 15 0x7ce0739173a5da25b2d8fc3687149e2436b8fc6a5c6df04971be70456bb72b0696292a41185ae86d9a007c481c0f51a0287bb4d72b1994b279300705c26b016b71ed7b9a3c1337f5c3ad00df3eb83654606b5b8cc64a07719792c17a80c72e3c1870ab44b2c9e832503c0f95fe439f0eab25dbc94cfd2ed54f43d6c1683d503c0e8c558ac26a9ed467b281d1863d2d8681e074620f2b0c95fe9a19240fc686ab03252542d4a0b03e2a332d940ee315198f066340f47c6801d16823351a654f82c5327c1ee3560fa1ed60ae725a4a8cdc28f92e782cc6b58f365dbcc111948be96498ab28241c9e2925a2901a17898689a571e3802c528119e56c903da54fa0a36481ccf64d0f6b6481ccf25a651360ba1956cb880f11eea314b8cc64ae20f2278389a15c934339b9589c2090b3dac1609401cd6e244bdac53e7519564ca034668c1d402c16e331ad623d50392d61a0302c16a33852550e0c61922627d9203d1ed40f05dab8eabc1fab5730894665619a392a1f05b8c1e97f914a3301ad486c6d637d16ec96a7c301a44cc4964a0781e1a3c205a33caed309303cd93e2878341b25929440a303d8c4d046688b732a56afab95d0f6b05b8c4d53b818df736481fc51d15c70cc328df4b31ad649b4cd050cbb49130e7a3 (by decide +kernel))
    (k 8 9 16 0x42a2ce59a5d2d689b8710bc48f14bc4aaf1f4f503cdab05b6714cde85fa6150e495acc6a305b8792b831913d564a9e875a5182d227f90ae1cfcbf1e3e79518b5038110ea36571a7a8dea419130e128a507244b556af01e5629439a8f703eb6b320baafcb103e95950f064b0c16b592d9c0925d5408b4c12601d19a1cd26272d5ad6a31dacde1305d588da191304a27c82fb251d8d4eea4ba82c399976ba792b85ad933541061b6d4af41a8ed56f4029ebd99e3eb6a235ae871374f719139c994df39320a61cfc7a385311c0ae1b4ced5d5da92d32e4a1e00aa0bb1d0ff267aa5ce97f933ad6e35cfe4ab10e71d721b6c655f338e05385b3d0c14140fc3e96b4e3f2c3687195420dc568470544d726c22e6199f573924f9156646029fa49b9ae0dba4e586d14a0c4743b5abf3387d2ed56b71e8d2b (by decide +kernel))))
    (s 123 (s 87 (k 8 9 16 0x3160440aa3ca12295af2d2b05b2fe5e70da95d52306b94c27c645a656849a28df2a6ce522481c4df3996637cf97ca786a342d1e2f5b6c9d6deca534ac3245a9785a654ef9466b54adb44a4b4ac14bdd56bc7e5ba8240ba54bdcb8499f137c7094ad0b1ac368933180d13932726ce4e1661cf93c40a499a5629ca5a26e45daa66cbc74b14ad16748d764cd18bc73e7e977b629c9c2d6b72e149829b270932eac48b282d3a5cd7eba5859811f8f47881f8a87027c7aa8df25a329414dc28480bcacc69b732e3c084986aae773c69548b5573c6a06ab5b55406459961939aab95aa95645e8c3205e52c382f0769e009da7b52b35ccb420f8f65412a37bf1bde546ffe0a99274f0a61e251fe4a09a605e56f9dac1d160e8c5cbc161a93f02993cd6da44a2b3ca77ae69795b2ff7c54a78372cf22340b60eadb49805b1355b2571cb058242c6b7c957cc9b3d045a578f1ec197078a9736e0b452675676a6cca98644e344465a4db56262941e8f2b46723 (by decide +kernel))
    (s 84 (k 8 9 17 0x252278222d3c289f17ef0270c26991cdca2ad19172384c64a3e73744d339ba3ef62645b5689bcd5e1dc8bd3caaa8a54b917a391e2c66ab4e45b56cccb3a60a92b2aa1b9f14248fd3b0dbc9572301fd609169e546f6ac09ee41395e9d19cd709f3e15a1ac46a5f2a6ccc4a8de4cbad53c72a6522366391c80d1975ca4418e89c27ce441922366392295d2eeb0c930c6cce954713e41b2c07f7ca813dcee58be568ce6bd1a6d2bc0ff78120908de44c4c72b4844704f9fbc0fe9d2c8bd1c8dd38a47fa48f5180e55b3c5b0d8491edce1235eca6b01fd6e95491604c111a45a336afab956523c44a9b79532e182c6b82024442c1127cb845a972369a736472b97c9c6a5439fb394e7395d2e5263b26522849be572bb5936c568ad0398166636ebbc81ea982c6b8cf0daf6ef9d2ec88b4a6d3540e569de7db8a6c9499811ee60b31becce0ed11a5917d5e8cd235e5205c2c674acb46a08b1cf1f803847c240b723422f2b85d047ed60aa3864dbc58c81e35d64e6e119719b2d2d1e2a8c8b4a7091a5e44635d2ae6539d3f46a08beadaba2ed616e776a95c252847b0a22e77e3f2cd22722d4ff4f1c93a5b2c11954b118a41cbd94ab52c8b91aaa885505dc4e95c89cde44624c6bb947cd922786a4ca86def22b70f6b39ca9296c9c355f93a56a784659244f69f2d4645b56c3 (by decide +kernel))
    (k 8 9 14 0x16b07a9ec77553f09d5d64b31b525608165e8b5f830e424cb1dacdfaa89c256795bc4e1cf1e8cf2c34f6a0487016b5625d5ecb1597b2d5f15833cc1e676188e95bbbe4074a1ca2f4723f5b3e9734b1a2a7ef73865ce85e170a94d410aaa94afadcb04b77dcad5d3b4cd307195a166305a796ca8dc2933cfb703988ae5411f2432e302f468e5e077c81dce3bbb7fba4084914af168bce6eaf9bbdd22580e8a6b5503a3e38dbd5b4e3c1c8e95691e6ea3ec89c12a5f460b7b223aaeeb04081519962972100b73982e971d56959e44013a40f45c374d2f93feee926fee7f9d1371c8dab1ad3384eab4634cf1c6f6ac49ded85f268c2cc739bf93c9a270aa26b1bfab848dee37ca9212f9b7df56eb41204e19be5f2c4c17eb021d3618e58fe72285a3c3b8e58775a96b368ab3e71bdc7091ae206f8e0e58619806c50e342c72c752f0b7555b0cd6e1368272b618d72994a90d9aa8df0394a8dcb55522a890df036c9b06f2601fc196f994b1fa9ba8d29339ae41bd8756a342dd7cea598ed3451790debe8886f5eb5f8639f3b9ef480e311a45e976accebe89408d22d6b9571bc053e722e6b954bd13e3a2c39e8c36ca7ef465e46945e39cd6e9e3e52291ae2feb95bbf4f0486a8c6b049107301caa33eac1315e53d7c0fae172b069f0a1ceb275f686b1a745d2a5fa7820aa12b1adc60aaa55bad75adcd148fcad89caced32d86f528e07d6c36afcb (by decide +kernel))))
    (s 126 (s 87 (k 8 8 15 0x129f3ade1b58bd8e1b233f0f2ab5e8e53a0d360d54f63ad18ff3e583671ac36b9e6347e3c5f06445a8e95689b86d366ea9dc29e5b9506b616f036605aabaa733639635e2746639535a2eedc6bf55261864abb2dc7cb361b1a6cba009e0f728a62e9a204d6bb1a5639b3caa336dae903a501e8c3198deae4a501619e163463b31adb244cc710a255c2601c96c0d0958170f846795ca536a1c098a87466ccd5519a71c99f160af3f15e939788a50196e9318f30503d183580f9207811c76973c5283478a07a31d9f8c920455763f355d1c26591783458250d72d15898e689946b5ddf26cedf6ab6b04d569d5b772ed42989f535272a220695e42a09a2b1331b0209cbeaeb361924583648101e09a2b1341e39454a502639a582ecb52d8723 (by decide +kernel))
    (k 8 9 15 0x6dd3f57e70eb414d73a5196bc6b7192472ecf2986fd016aab9fac4b61ca86706b4c5ecf0ba52b15e1d6b460b6148b55d3c6a32c3cadd48f33f06b4d5933c50c9160f53d4b9718d619221ee145ac1409af854a52f7575eb2a7d65abcad89865db8d5d7ba33fd6d9f3a539e89eafa52c09b0d46635435eb923f45d6eb77c27460951441ef099ad5586d5996d9d3c27458fc61cd55af95c38d58e53a766753599a76aead72e352963fc90d6afcb2224f1f296b068c299ad0a19ec2ad02f2c894fd489c8aef9502dab61b8d62f6751a67caf978751a145af46d90a2a48f61b564cd73a3c62b51172b85c69c2a579e693bc8b61a091ea5d8e726419ce7394a320da9ce52a4cc9e8d1294d99561996d580e72eb639c91ed5857296a33c36b0f1baa566351baddfe256c6ea3444d58649382dbe4f8c9a4cb65997a30e6f90e3aa278704d340e2ceab0582c387192208986d90c910539561bb37c87115862cd4b758279b9445baed170932cc8fc1baf1c89bb812c78b04f922d19da5128c9ad26e5e93589a2554bc1c6406d87f80178a8cc398f305b691665cb8ab55b0c0665aa81d18ec0586e91ee3407c198e4683 (by decide +kernel)))
    (k 8 8 14 0x5d1296398dcf8a0b78fd2e55060b75c08c371aaa34c6bb1da8674f89be08907a32678a6b6323fb327d9c8f61fac5743e14c78c9f631ad46ea87bcd1bdc6865cb71a0442d866361a879572d57211c9ecbe361ba50fd4b09281a8b582c6bb189355657619326148b12496ab4595e972bbdfb327d1ff5ec70c943958f76481f4699da1901c8b02f178f920268384c9e8aeded3b525d178ba639d8e17aba9f8fb4c1f8189bec949aa3de7096260374d8d0b55a4c05ce66376815074cdd21581635a6dacc2a3cae36b77acfaa8f2b95b5f81173f9e21301cba2e299ed23c26996134c949c06491ea341c28244a30269994b1006621b2c468909382d8723 (by decide +kernel)))))))
    (s 96 (s 118 (s 119 (k 8 9 16 0x272a7aff8b2e94fbcf9e492629deb124df7443bca8affda6683243267a3bcc1fe093809275a8e46c3456ef342d4916ad13eaf181a9442e04edeaeceb419822291cd62b656b3e0dd3b185359bcae99ac296724bd48fc7cbc5c49635ef566746cbdfe382f53f9f2f3282ce13646f591643dad97cef789006aad5ea7be5eb126aba97ac8b9ca6597c6f5c27cf757ac8b057ca8c49cd643e5f388d32e14d9f2c9e47f2f8e6bd1b290dbe4fc4f259541d392c8be565ea80f7cd7390a64914c021b0fc70963ed3af8c49d8c54ebce67207e57b525a6672f4a3cbc46ed624dabe1f2f9e4fcba79095d99ae796c969ce44f0485ce54be963bcf08f50319a192e762398a50f8184b2057ad29cd6290ab3f9fcf85d1fe48b8591853e5ba95248a42bcb2224bd7e3b1f2f9f940b2291b0cab44f9f4f205684dbad3b503e791a536678a270a6aa2e8ba790d4ccfaba9accf3ca9b3d4933148a8bcab33f1dd6d573d2efe795dae4643e5f3f2f9cb9c9d8644c920993ee8496304cfb49d5a51214c2b22f4688267a8f1305b65c6853dbc8b91a13 (by decide +kernel))
    (s 121 (k 8 9 16 0x312674647cb0902c878933a3233ad14ebf9f94cacfb58ac2bb229d58ad083d0b057344dc057c344b5113d4d9d96cf236b9c9908e23a70c89258367ed0a82d5f0f54d4e9c292da6c54c4663caf4b24bd117e5e3995d763978faa44dab476f73c78cdcc846c375251be7dac46c9f39304e24f598d72fb5e8ce9cd73c582488d7ead8c4925c68b0524c3343afdf2ab7222733188ca9b2b8dbf85df6046a3059d46da015f73609988cc755a2d32142f6a6993242d72aac9afde33953998c47a5b162aab97c8f122addc2bf8f8f650a92d8ac68bc7c959c92cb25e548f6be4ae6c60d002cad154f6a5cab7eaf6ac0307b2b5605b16636543c13a52ca3b09acdda6c37321a8d7bfaf6521b57c30c93056eb11a63b4906ac89a0d56cf23c8549df7342b9cf9c4e044922c87630680217817b980a1c797ea50087658c168522758654f202362cc609ab958c7699fcff9f38561341f19d6a5e64cf80c4a087c355e391c89b0f336a236c674c9283352619cd499639591856a926e6725b571d8c1699e4705a13 (by decide +kernel))
    (s 125 (s 123 (k 8 6 9 0x6513864aba9a0b8f2f6573a772ac1e962340f27b28884ab478395dbc0eb902f2b419edea040b152e7cbe7cad868ba026ede4c8222c0699ea6b2c964cdc6c1384ef758311a13 (by decide +kernel))
    (k 8 9 16 0x2d2a0296782d4ee25837582208b04295a0a95b05a736a68b058dc942a56c169cd0b75422d08d7bd8eb50923eb32d256cb4275fb0daadfafbca175397395b63c669903e1d949986dec92dead09a8d3988ff27b60b554e131956fb2c06493af1c30f5eacc0926c97288cb9bed42b1a8d152ba9129d64ceca9d94458d099168332c169b70a03474ee2557e0e54435715821a64a9dc6983257acaf4bc57a39a45ead67c8e3c83c8a4b85abe0e94542b000f2b41f2caae426e082d39b532535b05a16490a601192e4da6567f1905e3f6eb1168325428025ad60bd4e34f40144b138289d01d78a1e4782e59d057aa25aa255592c00a11b6428e08b82d09ed78ae754a1199f85029656a5ae94338aa35ad39b5365c61281fc284e685de68819cad8f0b4416e84dd5ceb5de7298e6a4c5ac06a13afdb280d51a66d7e4c9db94dcf1e0b1c6295bfc78ce9498b7ee4caab75a188d7ad86e8d6f8ae7e26d973ef115cfc4d88e5a134e62354b372501c22cf97b2230253f136566e4a6b706cab580d9409463cd572f60b5e341927052a0c9307054e433a61bacd15b8650a06d6c9f10771ad6035cbd60b4262598e579375c0692aa0f2b2551b0583b5d4f09a65c298a1a5f240906036cbb28fe3c1fe795cf0552fc6e34153debc6059262ba03a55b015d0cd7942b22d86234002a5f92e5d0e06d011b55a242bc72808e0bbced22d8c2b8a49991684cab (by decide +kernel)))
    (s 123 (k 8 8 15 0xc5811d368a486c7752561d5a6d63a9629dac5506c5925d669ab7ea51afde4b6b5acc6234ce2a99c486ea802b31f8fcb074f8782640ea341a10109a0d330db0593332f32072a4cdd2d46b290e820c52b5e64a9a42ab5e841517f495199ad6ca83366a35948687bad12609c560b0db44a1ee412a2d6ca83666e0c7e3d1e2ca6cd1a26b44663074f5a9ca0dabc511a6332dd5f283c48f046cd1a8d725247928321e254158aa1e0b31f8d336bdcad72ca434182a7a0d1390d8775bd6eb509079e15e89986dd2404782f3b2933c42a0bcf8933367a37c82cc208361e7c5803a109933bac8b (by decide +kernel))
    (k 8 9 15 0x4a47e49558c14831d68c779ba23ea903183e5ceac8ebd8c52c75a33e22993cce54c3b1f8fcb0732a34420f860a172ac15d6c00388e92058ad0f56d30e9926ce92cdeebc58f31f0f19239aa36aba1835564856c5e656b82ccb8531a7c2ce4c8c4978106b5e3d1da6d742a90e7263835725c291d9746d42983c8eab07e8c578ed5c968325b241562d4164fe190d86db5173d734a4bd4fac108eeb33ae64f15d18b5775f0d57488e8a8b05e8ccb62fd3a9921532e1f198d6b7ae92ca3df8f427c795a55f2c3258ad735f2b1f75b676bd4d0c5eb759ae92c105d7c321bad51a6ced2875be6bbac656cd7b5a2a17e3c560907c3c5691509957a3c4e25078bca8392d52c5f9486c33da7462d14eba0c55b84d3a6c4d94290b45d1a13d533d06325ea99e84f6b758542655d8c8bc68f4b4488fe943a52cce6b792188dbacc2a5924107796188d3bd09d8ff22b75889d8b31baa9e55f8fcb01a675c99f142147dd3c72a3054fb9a2f1cc37342e92092a41a1006236afc380dc2e0a960e0e9499a0ed69bda802e76509d7890ad09a2b2c365cd6616b32c46ad124a80a0d68c76a875a2afc7a344864997443d0eb6324897ad2488fc689f243b5663d4ae4123ddec5d562348fa113d7906ad062348ec3e182a7b1cab7af1497269ae56ea0a05ac86837a96f4268e6b11b75a6795868a273a4276332c571d1d893ff265aa58f054f20c305098ed107483baf87cb77a9ed9d1baa12c655916a3 (by decide +kernel))))))
    (s 119 (s 94 (k 8 8 14 0x92ab48737a9fcf15aa77ac154f79bae1385a9f09bbf0887092e48c461912f4995538926b21f29712f45127992e21759f3de9542f551189352d26e666b2e3110f0b45ef01af7a8cbbc8c928414c1c09e5a205e7a57201070b07c624e12040a2dfcb2bb6502b350237acc685e6df95e9f2a8f54821322ec7c3148e42b24a2e1e290ab1f8fcb34a9f09e3927c7637ac14542ef40e170a42f0be545baf954213c76322e56866cef589ff285c8b91956494523e72f4a5e172b879a4b9d648fc3d8b21f29172911572322629b262b009f4a8d56c71d4257e5fa647f971a05f09cc28b351bd7abaa04fcf9c817a9f222210d2f588cd359b2f872a126b62bcbd5e6ef4276321de7cf421d645833 (by decide +kernel))
    (s 126 (k 8 8 13 0x6795ab06485523d14d975a3950674b23e542c3c19ca14a5ee8cff045a3a591a536678b79d02423fcc17cb6781e2b56aad4d33258f5ebcf630afb363f303fc8571ce545365a3e5228af96ceb5038504a13d38ad52e810b916f415a539ad1509d24404d164fcaa3e5e3c9c69f2c16590a22ec72ab5e28a6c8477982e96e90ad7ae07f9e1040a1722c2be67f914bd40e469d4172d9c182302db21991630ae39c2e9ff205e3848d13202f42e458248bc1642a47675a7ad29853 (by decide +kernel))
    (k 8 9 15 0x6432e3440920b42ed214026b3446264fe3e5124171282d6b15b75817224c96ecd43e03f7a27d5f8d938970a7cab35fbf1127432fdda9f5301b596a74db5a6a97491e44d0b21816896a15b2b74d544fabd57e32912d735acd0cad614c1245942b7ce44fcc92f52a94f480b0cf29110845ad6430af6f1da410f020ae12d7aa4b409aed5ae078ad4fc95dbd72404bf0f9305f1fa9f1b7911f9a16099dbc766695f15abab0a0135cc1e19dacd244d6b0ad732a0ce174ed40c0491018ccd29c2e9c12d58328baed6be5419b33eacd20c0a6090637196e37b8e946daecb8b0cbe48f226fcc8605b1608973ae089752fb986705b2a1e39e3c082b22d113b54ac172a4d86bc132f5715ea7c72c1703c57a83d978fba22c2b9ac164e0a05a2dd20b6516e09d625ce9cad93f8d13378100d42c06f9fa97ad1284c2b22c29f2880293f9f57960705b2f9225964f1271684d0f74a05a42e1591643248225ce9e659507b34a83b7a90703c58afd42cdaf3f1e3b7a90615cd62974e908e0b152a44ed13c13d7031498dd2119d00d82c0b6cd67277f395c5ebb3de2c822248b7f27acc985614d16d354c2985ba96dd36a1e935bb856b350f0aaa6190be6be2e5604a8568321f0c12a20e04ab25bdf8c1f37ce466b949e84c860445f2f1c2bca90d2b06763 (by decide +kernel))))
    (s 121 (s 122 (k 8 9 14 0x6a49be131c46ad647449badf2395a64a48160ac48b2742604f122dc88e8b22dc88e94b95a43c3da8068294ecc29235af6b45ac4b7fa886185704999ed63d8ed963d6b5a6134f689c29e0d6639e4099d567370b12d44c11e244e4c61fa8573daca14c464c5ad082cd168931f677ca2c5b0db20a55733a2d749421244e94c354a55266f653a6235aed778912b392409b1e847cc042230dd498b619a416735fb5608d2b5225ad6dce56a8db3e8572608d8b05296b16675a205d0b9a5b68053deb2b61a2cd04e8b749599b0aba2eb0b448637dccf6df019afe9a2890e19ba74b81f260b45c3c4909ad72331ea64fcad3d5492296ac09b168a05cd217d8d09dad873c32a582c8c320937f063b16a8491b9e1990a59d69370fb0e7d2508a5856f96ef1c110724bd31689d10990d87c3 (by decide +kernel))
    (s 94 (k 8 9 14 0x256816a6b3edc22f8e8b5df48524342e3dd70a13508190bd0b553bd4b49a43e1926124322785c8d26ea246fad67c86834cb811d7c39535e19aad7aefc7bae7214ecb0662b70f5a0db6599e0d015b9585ad18cd2147b4c98a9242f20b5e5691c8b327c5c24e82babe1e67aa284e0a9cd24590ef3c32bd1388eb06735924ef36e442c8111157870315baaa4aa43e18244d468923864c60924e9072332e5779c5634ebe1129120ceb85b74a3882b25228ad098ad5392f5f598115bad838ade16581623bcca993e3e2877b678164328ec731ff5980f120456ab51a1156cf09aa3554af8b3ac1980cd2479a48f01e14f5504e88b21997aa8b0a75a969b66b8110f86234b2272661644ed2147b62ba388d11acce8e080d40b32483d58315811d73b54fc7ab1502f866311adde8e9b4922cc0e992670cd6917261162304aa9164355a00722b48205f0ceb066c59248f23ca85695f10be46c9aa5a62f5952c81d659b2c2257953a77952ce846a954d0c944688c599244e1950c592ad67598e96a579e12270295a4590c3249d212349a04f3bb30cf161364b0ae46c1d2909c475f0c46d5f4705dda3c82e2cedbae7828122bb2aaf86a4984588c1227022489c984590c9237f16ea9b67e50a2731a1026c2a57c5820762ceb06763 (by decide +kernel))
    (s 130 (k 8 9 15 0x254aee4d4cdf64a5e248f92d2d161801b27b6082b0afc5aa6825709ad4e4c06d5482252e4b419aaa60b2256e13406aa47f8d8bd4d1c9486d5047b58f7491e026b8ac330c1703cc8095c67a923e6b0ad6b65abc56845e1445f8050a3acd357c2d36ea08b91a139cce609c30d09660b042ceab656a034069c8d948b4503c8f15aaa45c97a5b8daa221da4aa5c8f55948f0af8b0cd919f0116e90c16f05c968365abe46ab280e2b040fe2132f59f157e705c0e7277c879b59fe233e088b0ad6b0ccac882c560f81da66f1e6a91f044354aa48b93cca450e2b11b59f6cf164785684f6b45a75d6f2cd56b9624202075ac59865b2a363f7219c4c170387c056b59d6635c85f34ca47aaecb439a92f9327f0334805fc58641560b20b92d079941891e8417891e078ca90fd64f91430ad09f0c46a17404704031e2350705e341964f820b371a4b491180f560baacea2b5cb2e932a0e4b444230581d8b81c357eacac97a5aa42bf112c96833db7901b1605833 (by decide +kernel))
    (k 8 9 15 0x12093180d900df2a2b3522bcef765be7c31583f8f25ea52b79036f9f1f2bd2d96de41b88c56de64f06705da5ef6ad06ab2733e5ecbc765e3c96ab1ddb9c7caf4bb5e0b9226ca59e251a168364c9cce445ac56a2454cbf1f8b72e06cdf43578f21f963348f208b42615cadc64f4265193c50b03927aa2f93d0804cd4436516a1ae208603c4c9fc7aa4b4872782d6b25a024fe356bf8d42c032a1e032b8ae46f1c890f012bab00070e4b864e4595e96cb506a0d06e03802315a9906705da428f7b568302e193e5e0922864114972b95e96ca878aa100d06b941a2ced5a8eb22a5a95d4ad4eb91ad62b412746991b96234ebcb15a45a130af6bb57ee0348a576fb6ff1f6a45df9ad365bc7dabf382e56492b14d76bf3b201a16490612a1eb4e12030262b2b87ed644845b9d18d6b658583f79f5faafcd12a20f43c07c913faf1dab0266a6783d6b818a48b9aedecacaa590e1dd72bb791192233ae504ed643c2f122eb416e75cb8d36026db74b8be534e968007c36ad52fdc9bb37500b040316e0a046501f0cc60b533734f0e5573c325a6d81335221cd8dcd38da56e37b583547445c2cbe2d156fa36066ad404e5785960306605ce509c7f1c36826eb52d578e0973e290b35e3a9785da7690f9dba405ad10e150b46550081d44130498b4c599244e80eb878663350007e22dcea0b50299ca1fc5aa9b73ac2d070dab0ad8b (by decide +kernel)))))
    (s 123 (s 97 (k 8 8 13 0x14903eb2e3349095ba30aeb387de58e0ce728452bcb1c862a4961d65c785ba8334e623e4c2b417b174961b85573eaa505e6cf468acdc161ba89d4b05ba305ac0877592a2a9424361cad52d12b58e4371e17e395a17b003a2b1cabe5e5f0297bccb01ad0a52b858ee2eb21a29b7bad1d65082a8f990bd874987162d8643c2d12f5655962704363833266a35c01e4b6b20780f4bf48101d07979a529f29dd2b6b65dbc2b14a519ba2c10f38525a15d0cab1481e0471e0c73881f6b252adc21355e511cad21d6493a44355a3856cb5082301c34702bcbd08c9681e2f0acab0480538d8723 (by decide +kernel))
    (s 125 (k 8 8 14 0x16be7e02704bd64a3c4392d576621f2bc5b407b890ad0c2f152bc1e2294195d67060a130af103e83250f52ebc548bfd45cc931582e56002c468a07d01513d13449a479c975912cadeb6180d950fd501c20b334afd404df2c9a3c5687e28780c081582f43c64917f4b850727ecdd2d54181f2b71a071ee244b75dc68f36511a7314b9e95e0c0bdae15513e1f4f0509d2a104f8a104fa34a6ccd5546e96aa8303aaa8d83f4b554181f063cd552f558bc06caaa15b28f1944715e0c7387440684e868a07d0257ac33c2940f04cb285ded9279d4b11b0cab450bbe7069210c9c394f9d2d95941823d1140e978302d110f559d2cb2cb44629d1e0d1d08ba30684c09fa40e0a0cc1be70b0e094ad9680c460913a3e300890d21a23bad2b7ad86e3 (by decide +kernel))
    (k 8 9 14 0x724a99bb041ac752c52c7219292412144361baa9e41c785d24a9c7a56f0da030da8b1eb4035a62cc524763badd524062aa39274903a85a65cf818d158ea7ba90c9506a9e41862961e771e174aeae792cc62973b56abb7aab1749a58af49c76ba4c30669589e165b259adb592c462a0785bbad31613364906ae12b5f8265eb886382c705c6a5ba90eeb25a5039502072ab9db0d338714b052c838f0bc7124a05a62cfd636ad14f6388c13231c865cf818fc6cb51487c90bf0f300ca1b2d63f7349c005c574aabc3d2dc62944c962be3261a42f302361a57e5a2952281771f1f4f64ce78fb581e54834542749656a03c17255a68303c06e00ad72559968bc943c405e5544d0681f490ad174f42328242b4a6aa87420f32ad99d01cee58ba5d2c556b81d09b8fc6b903f3204dce4a07a2e393c298b5a0db598abf161d14a9140bb8f87a58659b81e42820d2bd186d1cc1eb205b160b0d735903c09858318f15c3c14bc19b0f184e29581eb9026c582a782d622183186dcd69c2609c41c5587e970193389c830e49e2b489139061c13c49681e0462cd2270c90d86b4cb9e2c1d546abe94182434862a2019b0eeb0c900609d8e95f0deb (by decide +kernel))))
    (s 125 (s 99 (k 8 9 15 0x12ede17b84eed5ff2c28e85827f28bb7985adc7c360959f2a50f0b15fcc56e76025a2ad38e881e1c1d88bcea875370b8952d0bccba295714a975a508ac0984d03a6d0195971878371fe60b2ad1e08c166965daf858c16cf079566aa7f53aa1b0cd6bad6a617eac7c3957ea25b8eab452be142f652ad0b7ee29122c85e89568580d1f3c178dacfe136f0ad16d3005215ed6ca14ca1454f4848c6e35adb2a7d51662b07dd789d3fc61b7568f15e30314f378db4db8015ed6d980d94015f0e961d214dde15853a055d8ed3145c00290ac3b8fb360540665eaa9cbbc27d76b9654b12c07ebb5c36a96e331c2a0d2a7ee50763e1fe63682ed314eb7526e5a285965005165cf12d4b2acb200b255c25c60cd862304c0b38a601561b60ee3841302c7c95bdc64305be9819d76904ea81d6847b5826c60e138f73b94a62785c655857a3c5950fb5b2a1f86d90089a6d89b3dae2b05019fc01c234d1e19f56ad1c420f1e1d8d13800bbe5021e0401967269b10763c7c6d67f08235af6b0ad94d24cf502e94e1a1c578cde3944d8c298a686159568a57a81c80ec7256b71964b801c0a71b2cbbf650e03b4a909f0b5549076332cd2692eea3b203b083e1967176f95758670bbe6eb01a2bb7b1a2fd11497ff4c268a54f152acfdd7832aed254e30e0019b0c8b (by decide +kernel))
    (s 94 (s 120 (k 8 7 10 0x52f2a8cd2495512c4659bcbf00b218ed253185964520588ceb1da5952e4b35a67b24c7830192db28bcebd4787543553a22e18bf96059016232aeb2c933e0ee7b8433c9324cf8301dabd3b24814eee78f0cf83c2d1b54af86e3 (by decide +kernel))
    (k 8 9 14 0x1093a5bec84e830a948ff00d57cab3de9465cc56d92a9dd0bbc9abe54b5193396bf603456d9e52731198d23ccbeaadfd59ad2e6048301f2a9127c78f802f959203f143bcc23cd1726badb676588de946092bd732a992bd5b325d3c29e959917630db4764964468bd6a306ebf8054fe5e54e0c74598f047dcf959337f811c535197349a27e259021195e32c92f43c2c897eaa4493ac0b81928f701a3ceef1411a2f5a8c073351aaf6b82a5be52992275adeb83924923cc32a788d9227bd6a37198edba871279a2745efafda670b2e7cb878938d1ee3e69b68b9e4032ede494b71a56337a912473a01a67b245eb11973519a90d56193d543a5757aa42138597344552b0532eb4c2c0b55aff89d56db57e41894252ba26490489eb7afd902819ed1628e4b19a894551f56059580f26a28b353cc893a17d0c922716ef5d0d5669e4a159ed0459bd6ecc937ff453678b4585ce4bb1f0f1022a40b057bdc6ab4a544202645c2fdec992a91e29352f5527ae864a3caa7a71c2810114f24bd70b8752ef44b4c94ba19171582e10b2a79654ff660ae580c974b25b4a65d96f36eb8282d1301a2958281dc60cc7f98252d72d2bfa897b9a6c94599be06a582b9ea4074aa262372b7ac4779a398956276b41cb05b6b64ecef3959ad2203f809ae3c1a9675924cf3063549050e16dab964aa5bd64a4a5952c4644ecf36b8cae54cf312a2096f5352ea48287830acab (by decide +kernel)))
    (s 124 (k 8 8 12 0x35bbdfaf64d08af11ee07c4f8e566f35a21000e2bc60f819ad9bc0fe386d67e18263c22c2bb1829dd075f8c1f888e2b01a9c05648b319924989cc4649e5e5fa70c8ad930312d17730313ee60e25e56f90ce2a8da9b2a8aff88c560e2580e13b5c722783e850a5bd616e331a3ea4711a2471a74db1b8a53a6623f1f2e17d5203cc4a0b25acb400789f1b6509332a94c400e2b07c4140ec64b713a724bd6b91e64acce0b070b829dd00f301dab319343050053f1b65abee686f4458564a7440d7144604d0689d2bab09ab444dbc14d68c1e038ad19bed70b4514af551ccc84381b64827781a04baf95e11d8779729e169415b8f6b (by decide +kernel))
    (s 139 (k 8 9 14 0x3f307b806328a408e32acd6892501c895408e32c814b08f5523c2b82e3058f301b67c6aa13409b8cab55fcdd20b2271899611fe072e32ac5205dce540cdd9a96f34492aa8d5e5469c29407e564b72b736ff9bd86f57cad49a051bea6cf6b65aa6aba7ca85764eccab39b0cda2c817840b7184ddbef354c5364eccab067432c91f6764d025de607ca81dabed75b48f31a3c5522c06a2c78c418281052d5c690cce6833ca7c856078654b2800607b532c81c69ed64a4bdcfb354ec69cff2d9248f345a19cd521ef42599160914d6aa2b53052874d46552f4becd579524ff11a9a920d560faac79e2aaa4cb3a4aa831e68a45d0c06559960a8dcd5ee3c503b2a357a908f1d1816b973e9d4425c29e23e269cdc680f481e8813718a40eaaa9a004dc794dc6a6d7181e59738132caae96034e6e58a546a83270a57a1607c41807da709df106e07718582d2ac0b1e663 (by decide +kernel))
    (k 8 9 14 0x1aa945407aaa515013c4ca90c2685f439543e04a857b58a418281928166a47857c3454a05745a1957634511a9df0ac6394bd1754280b7e68bd7157007c1700064a8c162de156328b324d8ac1e4541a9aa81394888b70917531a763daeb3b7b8319a52a103f6b2481703b8c1982419ab02e80256d607ae495a998dbc2b11a97810038c46a77c26cd06afb3469ed649c3d2b8763d2f171446d4c982f8e0a140660aca6cc524cd9685303ed6078504d4aec9224e612964c64d1c8af3b9ba705ed64a6dc069735513e0be1d8d0725d676f254bcab84b9db981faba417a8d458aea6b334b02d54899855bf3f48cd83b8c13e910d44dc637d12a1dd8adb7508aa0b826235425605a6d252a42c96d95aed673499b7f536e01715fa477f14baf4c295e3bb4a02f4b950bca994882f2a42ca3adc6626da2ecceac1821e7400b4180f2b (by decide +kernel))))))
    (s 127 (s 97 (k 8 8 13 0x29217b8048f77e130d1247d017e4d4ce5699b1f9ed019590cd54f352610eeb157ccd62a65de8b9e16c311a59c1e293793c13ac1a0c11af799bc045659bcf917ec705684d13ccb1d0d953361d8ccbc6c5e6ef62c0f1593f1485d6c78aa162509d8c2b042bb38584d09a17a17635509a04c4624eb52db3397ae65c0760a3f63d249b393cc92699066c5079de50bbaeb360cdfa9b1c7321b0f8708cd0ad1514cbf185c2f2f8c668100e0bd775f29952df1e16a5b2a1e6902c36a102bd1a2bd21d15099a88850ade987632ae173d5e8016a13bc81e9911be581324a2db127bd354bd3947993321c28926ef5e6409d6d8ecb118cd86f0a9465c92430190db2ceb61833 (by decide +kernel))
    (k 8 9 15 0x1d70bb2756333c16d2d53c49083b5698b375a22124bad14f7490cb9c2bb71db84d08a79d6634543dd60eeb07027b31a01d069773a318e42b52cab5cade840bc069375492c5783a51ee41064b0de4fada14c962f042b26684ec6493bd3bb536610a1e74099a28532ac542854126bb2674b0dc9214f13a4cde9b2d95bec01982c857d9a5b1d962345b261a6921a92730a32d26675b0cd7f3cdcd6cea5997497008b315521397395b0dd029103acc6ea77d9fb2b4070685bed32e60efdae934cb7511a9655f8fcb049529e4309a8d78ba77160ab1eeb31de58e0cdd41c234a97d921b1f86541b648e9a8c78de4155e2e480654a93a71b0c19f9695a6df4a17e90260b4aaabc38255ea8cfd79a99d4b62d96d9ed4ab41fe4a8d42b4263350e6addd0b857ab5782a0d1509d8dd26b8ad35703c40bcdac9e2d6f354261595665c2fe692e1698b795a5cf72b40e12133acc68ac5495aed507893bc2f42655f8c3692b11520d2bd1a2aa446c9e83b1ce44f75840dd6110c12ef6361924bb80d24973f1f65ab31aaaab1f558e6c625af02c55aace15a0c14c850bba26cb13a96890393749bfdcb8ab77d962321b0f878963bad53d744b1d5214fc08d4b45d186d6acab1cb9f124a07d8d54ab41d649b91e722c01b55e66c70de9a26af44982cf808d860cdeb (by decide +kernel)))
    (s 131 (s 97 (k 8 9 16 0x75454562e7284619974921bc7b0f872b47bde78f619d7654195609e516e742add50982298af53e7d03251a20c90985685e160c931c52f7dd0cd9bee82b0da15ca05b168b65e790de3d28dbdd3d6c9ba03b16a504d684d866592de503c070cd785b5b6526b16e18e6963e0f142e842902f3204c301f0c87899fca67b170e16d6f942f0ac5e650ba1e952b50f1135e16d615825c6ca87a27080bd542ef415957a37491d52c9d3d09c170a13678f1e11ee5fafca3ccd9dd10e93495ad526dd09c138ae94d6861402f15e875e5c769d2736ce214fcb4cbd6c9d24a1d1b7a192f510d3a7aa8342615de6af455af9493f54c95ad89a122f9ec374f0a4263b5eb21b0db267eaea8568345d5ea68a2ce73d5f4b6541c964a6583cca0d533cdbc561342b427b5c2f2a0c9714cbc1e647817ad68a67f84268b35de8290a62e8465a299e84d8655d8d13f41e69f6579b1079574a87ead8c5365872ae95bb8e7072a57c5d862c0b254275f4a035e98b02dc6aa335c010110bcb85fcd9fe5e284d12eb6caef9a6e4f588f5265578cdb2f2cd265c7c9313d799c38367bad0990e14eb61833 (by decide +kernel))
    (k 8 9 16 0x3505b6301bc1d50b9d66725a84c0756372c941284d0b756af4106e0e084c871b500b0e992c112b585c22ce06342d1792c4d15562f1155bab173ace9aa8f7a0c1568ec189a100ec69b468eb6c84607ccb1f8740860c3c364816d5b8d3a01f43803335753bec6ea89319ad8dcbf4e1e616b8257e0f8217f9706a67e0c321f8fcb4c8d2af149ad960deaf3a7f9063517375a7d955665f27d4abb3dad4e39e0ce86b963e1b1ae6c6d6eb676a2acb2218e07d262f04e9874301b824fd271833f2d2bc6a813e5b2d63e93496a62331e257f1d09c2c54a336c907b459d62c0b0da0a13da878ea34dbe535782d8b0acf6c1e0a9de950603b1d281f33c304c0e92800bbbea9795accc52a5da88411856559968a2dcafb5d2e94af41fa56bf4b8200a758a9acd6e02b427e3c1b4754a01664a55a67ca803304d6af4005e2695a9aad5705fa40a8665a57a34c86d650dae362cc6cab7e86a2ae928973b0c19d27d20c03fd20c026c7b2d61b73751dac7dd6994ac59ad32cd9c19635989df15a879997eacb5cfd0d49cd2b4499fa1120ce59b2d878bd7fd989df15a879996b92a062774add4c32b0700ccaaeb6e74960eaaac008c5dd7e975738334ac73a0736bb4a93d8ac60b4cf8a55ad62ceaba481eb96e7131e04d14ce401200cd86c9f29ad0d56aea43d0d57591f4c79666ebd0296accb01f0deb (by decide +kernel)))
    (s 97 (k 8 8 12 0xc49ad0a08cb2c0eb3563ecf6592c32ce17b05ad964f2cba74b4043a04b670bd6b44e138f6b75d0134c98f758207e6732158ad00a017a58a85e8379b27dde04f5cc98763fc8169f6fdc06dd86e3e182d79a87e3d8b526a214b61b8bae9568d686435f864c3b1956497bd8e296125c102dc3f2b9d8be5b2e3e73a575fa81ec80b61da4801e297191f6e9a903f06c392de98a81fca49c381f65b0c9379c1a731503e95c7a924e0d872588fd748547265f8f62bac968160355b2d8e75833 (by decide +kernel))
    (s 93 (k 8 7 11 0x2bd9a4b05a6990a5561b596b0c86090acb2c4b505b974965ae76182de00b419c96a97383775e18531495e2ac7e1f8de9e26cf8973ce66bb930c19ce4cf390a7e2ce74cb36ab5dac972eeb435b2414aaf53c361a9659f49adf50a757f0066c312c460b5cb8ab83a6295a52dab (by decide +kernel))
    (k 8 9 15 0x352ab87018aea8550f6bd4c9ef375325b0d94ebb280f06632505c481755aad2857a5aa8a9502b41dad32c2e946e17068187c3ec9d31f82cf0ac76ae198b2d96cff9dac069d7b398d6b5cced7556699c3ad1a903daa5b0e07f9c0b50598ff3548ba5daab0abc00552c830f86e386cf63a9f0a9ec74eeeab414cc70371317d28574314a285daa96c3b1b51570a9ee73592d2c9327d9ca90789202a07ed6aa35a691563252ad103a64c757dac9456aba5b8f065954b9f259675ca29000cd74b35c007d96c5a274f31aa9e175d96a9c40f1203e0d39ea7d6c94b25a04e7e0e4b04dad2957558532573d4853e4ae7a9586ceb61833f4b552b103374fe40bf4c00716ac0b14857ccc103eaf5a65aaad5856971cc2986d8a80144384d6a9852cf17815ad2c5fa54a75e16bb18574384a3a2731e17712759cd102c18aa0f862a07bbf8e62cb5a048681ec94b55eef74146306942bb1956836aa839e415299c181ff9e1bd3253af33158973cc590178930e37800c1d8c460cd86696a45bb443d63ab33615779a04e7b540cc637db3dad56b9d2ff2a44187c3b56a2ad574a4f05460e04033157926c1500a2b5ce9783dc81266ea6af72f480b62c66c9051cf2043d93e9429bd34c85046881cc1d6c3066e3f2c96cf89a05582f1e4f0a1cd831b8fd217b168c1ef405a75dab9dabc392c13862eabccd512dab8ca9ad6493a25717db25b3e1d6ab3655c54a90f04857c584d523abaf4b1583e8154065acad5ccfa82bd002d07a3 (by decide +kernel)))))))))))
    (s 94 (s 99 (s 121 (s 120 (k 8 7 12 0x333624638f176169c6446f9719f202645aa49bc82593a8e2b11b22c08d01604696646b4d4633492f4bcf1c9bc89a749f9a03327c590d93c996322c8683446d5e89abe46a3f526f57c8a1bed90459d6a9a197b6dbbf8745ab2a831201aa4ef7c933d54125b16437192d5275a264899d8e0b (by decide +kernel))
    (k 8 9 17 0x92c973cd5d10e5612e3c2e5732e326e19daf87926a9e84b51c8dd6f1e8527eacd32056c7373d024b1f77c882e06cbd923b2c249875c8c8b41e3cbca875a6a315b43c64ff9ca8155e2d36eb3db0c43d8c79c16397ae75934d86b62475735b67ab2b25f3f648e4936f633ac5215048a6dc93c5d4675c8d0645996ca87ea68ea094290feae6b2cd1e0b54d4e9e138d150fa3eac17d5e562b4ea72479c9d62aa9f3ceb8e6e3d535a4cb2f6991b96fb7cb3be87a945b4973e5685894170349bd7d862e843c3be8ec34ef11a3ce0b4198c46a2e1e610b84f650e3de0bc49b91643227d9c3ec72f8f10e7197bd0f231cdb18839fcf968c9deb41ad324c9fe1336390e31c917f98da8236b7786cb248f7f214bd734e36a0327c5926dba02e63910ff2f9c390ce3681007635a68d5791a5eb24895523e5865eb8e68b64b8654b7a5a6e315b858d95e66bc224c8e69dede593f93ae193e3c56a02e6e3d6a90ac64590c928038a990fb508d9ad715a6cca22f8b26e8ade27e0b9c247223649a05a6d923e32322cc9e6488cf906de058c569d056a16a364616e33ae32a469401c9a62b4c9e3f57920b4c569171940a3482d3a04348fcb2322e69f2c9f950eb4f966f9045993e2c56548f6cf26a0d2236625f21aa534d89924938cc928cd076314a9283d1118da0f4443bbb7f9a6b36191ce16b4dc615eadc6b9ea89202e6e086a1e4f321efab55dd6192ee8b8cc6435145cbc5e9c979980679d7a91ee45279978d321cec788715b9244f72d1aacd54f438708b91c17c3 (by decide +kernel)))
    (s 125 (s 97 (k 8 9 15 0xd3aaa427eaf3249f20b46b045cd17cbe159d198cfb202e6df2c68c5677b4d7c9c8d8a2b3c2464d68325eaa576764cbc65e75bf93091935a0c898ab9f969bf16292cb80ad0b05b858a69bf1f0361f2685b2cde84a423eae1461973da0119d5ea85f642a07327abd5f16e3608b9a0f2bc717af8fd5f22b3090e5cd12adcb8c350ef5c580f9492239dbc79ed2e683ec873a2c15224bd4d3e5327c7a4dce7d21cb9a8dc68110f054fd541fabd643b1f0d171b970cf457a2670a142611115d9e2f5c588d22656190e7758670baedf3be4084cf8b1c8e65da05e09f165072eb01e24a041ce1372d13bcece1537c6edcc27a5be409c780d36a272b02057eaa565e0d3692dba799bbc09d8ef215d15db92429910cb71a17bd6913346655a65cfb23c91deb04ddf813345cd3321e7abb4f11e706b3a58e74be4c13cb45ab33da399a71785cd74a778e506d96436699938f218a50f2de484416033582c395669c39df054a00d2c4d4846bd64371833 (by decide +kernel))
    (s 93 (k 8 8 13 0x1e94da57b96a40cf4a315e254159e60e25ea0cfaef20c41b2dc41924f68431180f1bdc25eaa515c360af120adcb8a99e60ab2baedbac47e3455b950a4c6813e2c574f02173472bdd628c9321aad9ae3c2b4499130544b1180e1d256e27a2d06a1c7221f0043150ae06a08db008623b1f0d56c1c08590162a9a6a96cb6a9496990cc6e5fc1c80952c2b6cf172ae405bf8f544868957faada432bde5349a43bbfcda6d94ec232398a99e4c0491c4b01864cf30b588d46bb4542853b745281e5688ad8f86543901ae443066e3 (by decide +kernel))
    (k 8 9 14 0xcce146484976552c4bead5a87e140d1ea2489fd5959aa1e49c2e06630ca3f95194fc757926a4848ff9701589ff945461cd4be1a2a24076216cd8fcfc1c99a9aa9311a140a75f574349a04039263b8a4e94998da1e0dc60a299a633dc6e19e0cce2698c92258568ff1994099a280cbc098771c16558a77204a3c5609454629622938c866b498a7a075ced92264387508d16e382c198a5cf097005c72e7d0e2b24e6419a9cd26981e5fc35496f2d027858337190cd2a45a29fd686037d269ca62c72dc675824194ce3c526b8e852e5a17083781404b148a6c3f34e331567cb3b481cc133b5c3807195705d56ab509954b8606036e886f13c70de4296b52c86c1ea3b335e321a0ee6c4d4ef80d6ab3b4b29052e6b81c347a82eea5d921a0cc62b37c1c3202121a0c89b28662be9614cbd5c3374db215b964b63885f6407141ea5fac9eca03a5ca39ebb539f831c0cd337970042b4a5e64b84341e5619a102f6ab0bbb8fce51cff1d4e49b2ded72e06e1216a4df689452121de60b52c86e9e29a2d410d01ee6c64340ea5e1f75bc3a4acda6e164341f0ec6a7789aa4f32248bd0d36cf068b63f1b2a9714f570a4dd2d077582686d0c130126d5fd4e49a2a325eab81b4d16dba7789b95c5375eb35264bc351914fe896fd417d5b9659b4dd68a54c3225a16fb44913e04f8a682130f90aed2f98aecb82d4b2afd64ff5bad2cb387e1658a4d325d94d7cb6e81c2490e1367a0f36bd20b01d2b280cab25928498cabaa549cf218ac16e306623 (by decide +kernel))))
    (s 97 (k 8 9 16 0x1a27ebd065f3b4668f6eb9c7f0c96d562658cd457e6232afd2c5d0b0b3db0f1687d4e166507959a55b9a473e5c0f6575f8dbbe1be591b39a74bca274175993e2dc70c86399a64d911d06391c997e0abb1eadc3d122d3491dcf7ac598279f5c190e936782e4bc44ef7b1e54add16c962279da6421bd73b4c965f162b8c96a911bd58eeb066092a35850a72539f1e567b50f97f02183d7a0cbfb3c385844655e278e6bb9a6d9575b44e193af2b52f1cbf13cbc7933e190eeb2cb8cbc13a33d07d9bbccb86493224f8cabc2c7334ca20e9070a15f52473da45b15b1dc97c3e50ae3926664e379409f8cabb1c2f42735dda277bc99dd66b5cf35be42305a4cc8e7360b92c19a8c4689c1c2d12874eef99cf0e9265f966864e2f94b9a0fc669cbf3385c344f1e832664344c12249b88c1991301a6992e88d2a3238abdfab1b4084392d15ebc763043287e160bd79ec655f650fc08e44c46aed50071675b40f25fe5eb92fe4f9c81f1b3d9623bac19873 (by decide +kernel))
    (k 8 9 16 0x151511c367a191012895220230e62a6bf26e2a1ccd262c5ad8fe98b4ff3433aed514a9fd2ad40a582506a0c862351da4d60740cf0bd79ac0ed686859cde3c0048b3f365a0c866b77e10ae1636332ee6a71f285be54bebed68035b24cbbc29d703406305b1193a31c651275a174b0a75a9655a8c5215853b4cbe8c68b5a9c7854e43732f0344984190c898a9aa9112eb4572c2d1636c02aec61cc13f98ca178f02188ff343718e24304efbaf08d24986e273ab19968a9972f57564b322eff42385d552119d663858dbeb83fa11855ab3732b1b77a1ea4233acab51a289d1217e17191398d0f049ad819970a86f6a274190c898ac65484e44bad170b4504abb1873f2fc62bc7f1ff20949b0331e399e190d53c01988ed418cb64bf0e344ce0c0a7af8d969330c930058710c9189c7348330a78262d321827d42980df1825cf26615fa6c74d7279e2489f3c4bc66334c7228a5c324f399cbbc1d06a0e731cb593c2994ed407c3218ac774c80c1988d470934f9dc60a82d68bcfc31191c13778332270bd5c8f63d3a0a854968be3b1a316bf1d96a641bad721fe42b518248e2b85924564b45b25e011fc655639cc9e0cc461cdeb (by decide +kernel)))))
    (s 120 (s 93 (s 89 (k 8 7 12 0x11aa755a1c8262dc9448a0dbee588e5097043266aac5c8113aacf2448447591250cf6d66b32cc5959accb3164d3e2c73355b458032a8ad47bb496b134bd52e401f2d80c5bad8a2ac0b61b17a5ee3fac569334c06fde095701be5f5909a7c5ee402cd62c0b59a941cb1d65c7c33da2ce3d6408a304b4d51cd60e110d12256037fb900e6032aacfac57d7ea43158004dc723 (by decide +kernel))
    (s 80 (k 8 9 15 0xbb4392dc583378f91d6d1625e7b58b25bf7cb1a68b325b65b425b6515c8c0605c203456872698e64ba0327c5d8a499756e392aff534f50e193e2ec08c9bac34031193b202f8669cae2b4122301b74e405a57391004d10e0e5698cd8ee0411cd71904382cc268715bf11e4cbd9017c3f518dddd53c416e249676b44f1ffdd7230183890e70ec6a33cd893c737580d5191046ad716feb2c11a2ceaba493701ae5fd6895a1b7e1a5763d21b2ce96a8e1387893cd924ae39bade3f0852a495ad3a1a65df805bad4498e588e46e34c8ed52ae7435cfbcbd33675993deb88519ad2275935a231260356bab381a6cb84d30499314e1128fdec80b19a1366864e2e6bc558a2c609bbcf3258395b8f32229bddf6fd221b37cb96c5933a1b79aa64b5599a784d30499319af97e764059a55b9ed9a1938b9af3395999263b489b4c06c9a6f59366f972dc7231da8352f5185d14d5862a5a4b4d9910061cc8b (by decide +kernel))
    (k 8 9 16 0x276fde44918fd2cd63fd66b9938b69b635a73922f9903d84adc9f0f33e4d9325881cede3ec01d29060a65e33343271609b181351ce63204c8b15ac434a5e552ba5897d7395a7d4e52f2a8181371aa40692926cc01c93a61c6ab40ab2a02d0272355a0aa2b68655b55b24feb85fbacd26ef93381e474381b37ce5ebc64399a44f9180ec28c26a8223d739a89e2c06f92564cd76e1f6a95c8dc6c4c06d512e5e624654f4fd33925e0013454e8b8e12aa495156c96b1302feb72c5681ea7a02b54e54c16d0abc16c8c09a971592c9e1de197f4c57eb57b2646e381de6dbc093aed22c0b01aa7454f94c12dcc951e1824af75ce12ac9af150926f6354c82ae39aad5f0991f0bc89ff4c9529b1026c64a24e7a955f20ab4ac66ce58a14ab02c8b2a73b5c944875ae759a04ab7cba134dc899d0df2a1a05aa68735ef207c13227990271592aee42cd955734e08a92aca90e49372c4bfaf16b9066828176099d6428d36f9c0ccd8b2c9baabadb2e2c89cd39522f04d06437d54167ef91b93aca9ef245957802b7ebc56a5caff7a2f15641cf4cafd3faf272c9982d9cad7fe5178a55b6587269de43904cb2a591302623 (by decide +kernel))))
    (s 87 (s 89 (k 8 8 13 0x139d2824e5cbf4f77d5bc5f5f610b8616a13f3d9a5487d9715da616c566b6381964abe235cfeac56c0c0bd4950f775b241e697eb44a12ff2ed4d7af35b189364e9685d67bb937ef68adaa724e1529b3237e715c252f04893b52a91c0cb33b69839bc6e2364677acc872d93d447e96fcc56cd056d3381816c4df6a12822114248865a2df592ff375f821f65fa532e331a560b64f4cb9cc7652339b857dec816ca6b0491316a9e16a75d8c49953bdea9c2698226457953910cbb522c2931fcd46d56700e79d2c1698d89a12567b4f3a7d96574a69cbe49c66325a67b205c380cab91aaf37ca61bd5e5ea889acd4e8992260317ee131624feb45aa7225ad929c886584d72e3e168b04a8d2bd511a4411a56645708c3a5157233ce55a628ce038562ed6c624e0b (by decide +kernel))
    (k 8 9 14 0x11b4a5473fd499a576ae415eb379025564cc49a2541cb9cc7b9021576b64a5dcad449d57e982211a40e54e2f7f8b66b627aa54fd3f58f39188db5226294e5e729aaa56b94c29dad92735268e1d1abca9826c804dcb4c850cf6535ed6d6cbb0c85aa487e55c08e5f9695dafa6cb2cfb733e96e7d29cecb5260b5326329da952732ae0472cc6ee500dec524ced70e258a4898f391badf58cd57cab2f8b8c81fd40312b3bc957bcfd6838b9a7eb39cab2fab79bf7c09cfdf65d2409c560a9b569c2a216cb31cd9373aaf858c4988c46a9c89d6b9f61de3e8952a3f2cd6a9ee402c88b4adb691ea5ecff5407a552f0956fb72bb9e63479b8cc63b4b223b2e4769139112552c5eb2a5926d59e249bf967856d5795c2fe6d7ec40a7e5fe412c598c499d75b49214d1ca659d4e6a5c128d5674e583793029b211a937c98452f2aed4ab2982d33c255a7372c136454f9305583a22c81d463ce460cede6755d59236cb2b8c89e42b38a6bbe4c7576b1580e33c44924cadf28c7576adde2b62c46e4daa659c493730a3774567892618ec624e0b (by decide +kernel)))
    (s 84 (s 97 (k 8 8 14 0x1a6d57934d3af0aa048892675588df2e1b3e9ba51139a7392259f7912704e148967a973b55be8d00c464ef32367365cd30493e9c91329993e2e46ce6cbb190f33d56052a4ccf19b614b3c8384a30e01ec846893f2ceb69a08b7aada6b4d6a75474e126a24e4297091209c9225ceb5493335522aa972332da681d8889c17391ce73a4e50c9c9f4902a285abd5267fa7cb966a4518a99f239c8736553c87b61bdb88c8980d5335cf3d5d8befc3408c9e9633552979d7224d765327c59252f2a01762cb1491706f3f5f9633668668cd02c070a4462ec29624dab (by decide +kernel))
    (k 8 9 14 0x52d8040e44d72400e1cd56e302d4f09466a67932af52b5b5abf89a73b5a3374a69aafb0c967a96a4ed6b11976502a2fe00d7263167196ae234eaab316b54bc9d32611269de7ebbd14b0490eebb49240b0ae09b1908531bd5600fc33481d4675fe540cd51a67eb714ad3c1f0b5dcd97f5816d5eed039811a743157aa9970f0ecb11f96958a6caf307cd66a0b9cd7264c5b80d5582caccb2218dcac06301c307b283cab0491784866903a9ed5c99d6bb546a88522586e69b6d92c99058f3bcde66b24924cb653acac063650e0b7151e77444c06e360ad4065588e474962ea477b510d3bed4efaac869d35796b4d52149199c3ceb6ab53bc72f5ce9abcb5a6a3fcc1cdbbe6cb51a07d21e759f2e1fbe1e1b5605b658ac02d33fca9e49f26acebd49127699173d5cd7a92271e040304b17396e2d73a9cd5763b2c46a932f47aa473f8dd5264f8649b2d0681fa425693aeaf7cc90f39db0719bd56588c068378b335dc0698567579936488ead522dc52038605b176b75e922de926301c1ecac705893 (by decide +kernel)))
    (s 81 (s 121 (k 8 7 11 0x1b24def33499b19d3b1e82913f980d72392074694a6ad69daf473c4de823e1d6416cbef0180d01a038cf0d8b54f0b1817aaf946b374dbd549eaad3d1b1dc86a160411cd60990265c5e5224892580c1044a89f16a64bb1a8fd6aa74bf325931e9a661693311d8d32fd560eb09a69045993305460378be91136ac8b (by decide +kernel))
    (s 97 (k 8 7 11 0x836c8ea15ab4c883a55a26ace98275b9fa6af8f0452d58178306ef9261a958cd86f242cc66c92e74bb23a689c4cf5ef223bc9d759b0d59964cc66c3745b7545d726ce4b0696db5373635759323ac0799cc99302150258ecb51bad016427070f08b332a503da69be9695b5644e1ccd823c361ab92fd6c911f069d6d92208eeb09bf9da708b385af22695873 (by decide +kernel))
    (k 8 9 14 0x14a7471a7402f86a4101913553aeaac4cc89c0990018a81f861cc66c379219b0dda6c97653582594ee75b50e48073018a9379200b931aa4eb569b80c1d9763b52ad4608122d51d2ae4c28c89a675224e471de4469b7480b84eb9851aa64bd69504644c10e775aa912f38dc8073fcfb733d2d9ecb5199635ca4970a993ea949d5d68368b1241b00abd9c46982ad7682d8e160157198bf132deafb2c8779932f600bd86ce99e44886ddf442443b3c817b0d9e5181b4d227fcc06235c95189ea2068abd57ea43f03eb75cad3c5a1cbdb5435c3add68d5b13d4953c1ea6cf62d4d9e55ca7d44f6ac87e0b6561b01fd6059a455a9c8200a4b551bdab4b1cf976a1d7b2d115b48137afc5c640b01ca487a672a7b921e66e809d8f86335ca1baed92eb6f0b2e66d910d5a623126bf1a92c2bddaa7ea5ba64382ce3204e190ef54d548b48ac0a46d97d6d355b90f36bd009d86c06b91aada6b5a859d57f4b93acab5196412432c8d72952e75ca638e414dca653f5f021dca484372ce97893bc0761bcee99b5b521dd86aaed487586fad398327982ae40d48493f5b55c96dd717c65cf219d3133525a43b66b4d52a410834449643d3198d11a40a9f25b0dc1b5591007c596632238cb9e35817a90384d318978355ee315874d264ef7a55dcb866335cbd4877a9fbc8586c06aa44d2cd344148a7c8701fa348825e0cc6d5b8d2b (by decide +kernel))))
    (s 78 (k 8 9 14 0x3295027bbb71c66a235aaab54ae79982d3270cdcbf5b3d24cb80dabdcb71c97e93caed20a92219782c4bb1da3673ae44fe603449ad6ab1dd2ff335a99c180d5572dabb1b8d0a15699b7c9b45957a734ce0d969787d335a6624d5b8cc76b6b57a8cd244d5608419fd6af44c6a30e02e722775ccd2cea9cc7a465c2613d5c51cd8ce1605c2078a60b62cb307da816559a81e6beb55c16996af0a63e1d8fd45bd5e735739ddcaab3a70340a66d2f934e2936a1ad5c8975598e1d28459ae6af6a6090063226e34ac6b654ca8d11a53c2910c416c35e808e54688e7e9905ef33276acbe4eb9d5b28de072b25b9509c198e2b6499d9244d9237b13356ad5b8435fd759120e4160580ed6eb8003ed40f0595699d24c801668973d320059a96f9c26e1a52b34a8d1cbd36dd3060354ca54af7e47b1c89f092be9838494a4f4a8b31ae52f122ce1e243cc068f0ce2314981ac89b8e4729520a81046a7351a4549a9cb227900208d1338224a34ad5b5cdee64ed7b80a56f3eaed62b82d869ab51a46bfac76bb792ca82c0b01c29002466320302cd207f0e46ef3af8a840b16f0a032b01a03407c0c705b17435738953c462ce131c2d16ecb5584de1bb385a2df82ac1557259a8100d300782d8bb1893 (by decide +kernel))
    (k 8 9 16 0x5a487e943ab504d9643fb504d97f4c4b01afb64b0a39e1ca5e16590fd6ca95cfc3e99af0b26f40268810b7ba4498e1306a85c57b38da04415263ab72fd70eaa75f0b2e0b849de65e12433532f0921890b301a978939ca8c60b64f65d2fd365fad770485321a978928c0e2cf5594ab32c52546b5322cdc66301b7407b516f74e322755c307b2a931503b93d556191803a8c79fa5c1d095afa81c39c36590cf365de9c145ac5e74e302709801a0b4c6e5be6680155970588e46b936e2a3340f02356e58cd7286e3b4067590db1fb13d8078cbd2af20e5e9416b9a58674b25aab17018b371b824f7af799211c8d10758a6cabbdcf5e9b5674c1bc9d63340fa203b2e9764d5996993562e074af564f4cd1711a64e680d2b1664364f21a072a4ace9ae4eba173133959ad03a5665a8fd649974b7ccde2a037c95665c8c123c149e145295c86ac899166a3348f6bc0b95b203e14eb2a6aa779a91ed5fd60f1d450daae2ce3916435ca5f45a95cdb7952154c5865f0eca0b355ae238f034e8481026a3f5b23a22e6bcce51de6a8b57f59cd8a5aea711199a1938f22c86997a1b658164304894013a1b195671921c5c6db27c9d604eac06c88aef205c160344b223b1ea92d305b6d118b701d8f572a4d7223e1d64580936e659108b62c93a2dcc32b5f63bd5b24d7f338585be70ad5ea64b3668d5f07c2e26abe0235522d2bb1893 (by decide +kernel)))))))
    (s 123 (s 93 (k 8 9 17 0x23446857596eff7f01ae7327b85a7a52bf9d06bd30e4566913d29e77a0702b6db1c2295f3dd60b5cc2c326304d550b52ef072a12e299a55b982ef540bc32a0262352f32a0d24dc3845a3e78e39c66f9d42b700e046a902c468822d134df0a38e78ca300bacee499916c4f2b94c3548c45a8b72b0b64a9cc6a902eb4a79acb988e93d98670b72b34c332a39be5528cc2d926311b8e0633513c5fcd5a002e6279cf9c26933e3c321c2e645a0f66b859b35ca897c2fb28c12f8fe0571dd689abe480c0c7fae2ef4db85926db38425dc8f8fe0571dd7ccd59b671c2e5409c5d7958644937a0dc8f897c7f02b8eeb1fef51c617e5a24dc68f6c1d89408cc7c32182a299e47b82ad17c9570c122c12e3baf194fde8249a2414798115f4cdbba3c489abccf2af2bf48314f3257cdff590d41d9609026030540f931c3468be3c5e515695fa72a54af2a61971f5a3344f1dc7a656eb21a2571d5619603b8eab30a8b1da1cf3b82246623b4e5e79e1a247203461572a830ae09be5cbf9df3c37019a3929166971e5f15be7cef5cb3430adb201c0d6c4c958be5f990e0172ae2f0c9112894530208e15e9e71e056a5f67ce04435c6441973ee48b62797f67cf03446538e068907c70a45a0c86c08db0086c024d90d05b03e66acc86c0cacc70c8723 (by decide +kernel))
    (s 87 (k 8 8 12 0x1143224c4f2900f9d2c144e091ac498522f9c4ea5e16ca25c9b98dc3d291695635c2b5d951f9d283224c4e0b64bf50f70cd9ea31ad0bb1b0a94e4bce2752cc64bd33d93e58b81fd9aba58f37c9569f6445dedc6088a966bb3cd971f83568131731a5442f2b22c2b35a2c01a2781e13165ecdd6e978fdbac158f382fd2294eea4ed42859c3ec0a27ee963cef34a15b29927766697e384324ba97d998ecaf30415c137c953f70c9978369549f54168580d52567c6a588d17abd67abcbeb303b7ea5fc3457ca9314980aeacab854be1e94abd5d4bc3d5956c4c73a548dadb7ab1e6858d723 (by decide +kernel))
    (s 84 (k 8 9 13 0xb585b9ddae1253a4d25d6b5783f7999384e5f7585c5da997d22e6435cae40b3afe96bc4eb902c06696bd46aaa7daf668bdcec476a878cde3d4b0ad568832f9b4cbaad11c585643f1f97085611845c3cc10ea6c3732e605bc375b560be50f520aed44e43844e695afc2d7eb02dabf2d2b8455ab86a37822407058a9a40fe3b523f0dcb9a60805be4380719bd45c03eb3548101eb9a320b1e619c3faadb6ed593e006190e01ec370321a034abd6f5cbdb448cf1997d9b49735bd7006548c82c472341b0487aac9787ae6993ed6e7ef93094fc62352c46c349de19344f170ac4a0b988ed47b882ef0590d978eaaa3bdb848c526096a6a4275536f1358be3f670f4628fcb6ac49b2866eb084ea5925f254678560c28cb670e56f9b22ae0b91d0d859bc0fe5ce40314305bccc9a2d909219cf0e69be41f2fce4c9064f8b654ef39f1be6461c2e643b4b299399af902193019cdbbfb265d96abd93270dfd3946780c2699f22cbac89352ce6a92ad260b867b34f204f6603a533ecbdcf5351484988d9617560bb670f09260cad94abd2e11ad9451aa4ca86dd53aaa4aad2cd6e0ccb84dbd64d959c3deb3556e4d2a4386cda9e108d466c5aa9730f4628fcb6ac8b (by decide +kernel))
    (s 81 (k 8 9 14 0x4685264c9286b05a0b619c27ab11ae0e9fa62b854c967c6a31188dcbc16927d9854c13692ac098567354fd782a5e13d5dbee12e3843307d2e2e760b8e6674c6bdc82955bed1449d4f720485c0f6f72045270cc66c5029737074f0bf4d9ee2eec34c97e71382692e3acb504826b93518d66342cf21c0a3cc24cf4a2a6047a61992e8c229bfafa4a8e1cac37b23055ca952f2148595e04c46a5aad94a8c8a528aadfcea0937460062394b8f724dc8b0ca894b8f724dc8b62795da82a79ae172b05bd4e12ee65c49e713aad852ef80cb89046a30cb8e19a244e65c4874e060a01425590902816b1289270de12d5d185c45719d30c89c38a5f0c86336cad3f44007081699c05ded365a8c8682a9f808ed20582d92aad58c80c4775c20443546658d6437b2b451c24cbc9e2a03302304dafd605aa61b84de1bad2adc69582c205a672f0606a35536e136c9b25cca9927eb21c3127b93c9b70e6e7ab9af73f5b909aa32193755699900a6262975a24c2babcaf722aa42a1b36251c34db0942ed205c2a862779facab22dab (by decide +kernel))
    (k 8 9 13 0x4299c72643480df2fb40998d4b44d9388235169d1a9a919321a25af5c99792c1377b5e031505b2580d46eb6acc695ae5122581d72635ce962ae70219b25d484f0e154163ccc6a96d152a465e4b2cc1e04f4fb331bd54bb4d48c980cf6b9d3ba65af16633479f83188e462af5c9957aaea57225c163cfb305d9026cb256b25e085df8233c6a59278fbc32ed9161a72b0c98cb990dd682532a32e6897ae8505b5623127b96ee09cae17145ee5bb8a44995c24cb890098e77809731cb8f0b04a22751b8cbc14a3500998d0b1cf8021cf0c72e384c55f05aac1386260913c17a5c685c8df6e70ce6419b334c8638e6e73da5c0cb8d143c78d43276a5dc4988d13235738633c89fc71eed4327d9abc49c164354997a5aa90038cc803816b34bb89c0b8639abd480439a62a4cbeed31890b988d4639ec88c1a2e5c4af56ff7a217246e36ac6b (by decide +kernel))))))
    (s 126 (s 93 (k 8 9 19 0x8571c8d7e28839e2c26857508a2a0599d3c61cc36865460be70e639bbd8f5a47cea3c4aad1af73f544d692b31a2510efe354a57596eed360f74e29a27c29f89683804ec6e590d6db14a4813118263049629e6409d8c32e7fa8568944853abc89e9d4dc4f88a68a4fb2bd501311a8cd363cf0a0b67f188c0839a962955a054258a64b24eafae2becf8b22a204aeaae4c48471995418576a358a4960153ea2b05a95dc84c2a5a7eb402311a5409b6a4cfeb1ae89da7e905d1c6fde8249dad6ef74a6759222a7885e6decbe2ef31781d1809ae614250203f0704cf2b444e934768f302c883982a021a47a5795850a661c9c644b1184d1dbe3b209bc5e272b0439856f933cc0706b8260340685330e4054aee40ae62a98e44e1495fd6b93c276a17b83676a9795712f72e349bb8fae89ee7ea562f25a239260bd2d998d7a757c5824135cc280afc267958240f220e6e5aac5f5b51fa68f1655d623dce507013004b13a2d0e29fd43c3c09e8116e5e9c587009a9723 (by decide +kernel))
    (s 87 (k 8 9 14 0x1f9dcd9c6b05825bccfea27b1f8f56c1176b6a35c28de69b0e36327404cc623f1fe48b51c253ba214fcbd508d6fb7ea059ad518d6a9dc9d68a17b93bd4b3573d142fcb049d6e4ef72d086b8522ec695b0d8bef335df9953b329d2f7215966cb32c720706cb042b61a67e97058e4cedb68698e89e53e6a86463063b4eabbbe4d9a2cae9e15bcd5407cb556d9d9783b7da4d82b0ef88af04cb2858e608ab69355609aaeb73502ae6e58285db31485146cbf1229e2e9995189f535264b59303a6e546efea04d92cae58250bb2f7379a27956b6583bcd298e098e54bc0a582dcb651ee85e06e97282f75a3ddd68160307546bb2edf74a237276678e696cbc9fc160952efc1cc1779b55a743ddd6cd72a410d75fb71ae3699951598e40fb90ac8bea7d5c2dd328a3e9b6e8672a70bc781cc0130cbf2d60b649119765a96634a8644417fe5183de0b2488d0723 (by decide +kernel))
    (k 8 9 16 0x134169d30a18d7a7d012f254d4bc4a285a905028a7c8738cc73b453349674ae788f73b902615d8d132a0590d23d89a20b4880a69c0fadabd4aa52bbc8d63932c4e0a2c3a38d169910de3f2988e9916034e9e7cdb1485e17aa6786df198c336a55c0823028522ec6e360e04e215eb81e45c291ec4c16a5f4922feb6ac99dab9702abfb287b508d72b901be4a8040ad726332e94ef24dde59c3a12961760d768b70ee7bb30f30ccfd51335c044e1587662c6cc005da6cc3188ff2634c665f8df27340981c2a10a52c2698d5605d7ca54c0d7181313b5fadab4ad72b924aad376acc9c3319afcbaeb9cac134a1e75813019ae1587cb5615916a30543da84e0b5ed943da84f759171b61827054bbbc144e0aa10b1cdb76229785e0d05b2639001423b1f8cd2ab6efc252d86fd35665873040872073014a355aa7aab561ced486c281c2839a964340845a9deab44056a306ef350ac2d4fb01cfcbf1a292fc153b850c789338558ed7889ded459c277932afd4a9775b568a214f311b40963556afcb4ad72b97270ef205c2e9e637365c168a8a6781dc981127b2659882c799aae4d54998e16d282c11d64c6aeabb50a55b2c668e6c6040352c472315b0be50a9d4b3ae170ac480ad13621647058e6c989f365058e6c8cf266ab54bbe54b33e47390e759324377cda40980c2946d591683 (by decide +kernel))))
    (s 93 (s 132 (s 80 (k 8 8 16 0x7b4d21cb1d261207854ec5ab3c8e897e733522ef7d4e2c73635a70900c50b12b344e148e2c736311aa456a96ade122453c59ee7cb22c66a9ef254e06f4d326a701ee7197cb1dadd29cd26049b160584d72f0f5d89c7390eee1921dc8b09a95f92bda9264d31191197a9b5138930e316334e6c9f142e6d36c759025644fc8d897fb299124d76006c8eef68c9f20c6b4ce6937b5a9427896d26fe5a98fed11a46466311a4d7cb9645a8e49c4da6cadec52669199afc5c26c6b4d06c0d7a6c4e309b0972c4bf7dc56c10c99e629acd449987119816d93a424ab7130b99a95e4d56e2cf20e645b1319a5dda6d8eb2248c7371c2c43fd3065d599a4c4e7c0d0930e23343c91973dc8dfd19631dedbfeb30f1c62381a4d11b558a70bfe4e98643979e2c9988c46b2799a289c598cdcad93e591683 (by decide +kernel))
    (k 8 9 14 0x2f670f70b4b481722d4b28edd72a394aa9639bbc29eaa405e4b51bcd62ea4adc58c35495bf978c49e374a29ca9146399cb1106b4c7245873b1a38e3cdca35d32a6345ab33cc1da681385ab5dc8831668a0cae47a90a6224e7395caf1d7120e60a8a9f5377b1e4ccc60a0a1cc7327a8ec6e582f9ecf535468b6e98849fe439b660f14db307026a5da5c83972613260289f04ed2a76da4c81b964a0a2582c53b5026a5c8c46c347693711aa1cb31d27ce25c3879022b734f1604a352c86da5cb1ca96434449feb27853519e58b84d4390d6264354bf189309ac4722aeb368bb48130e76309a634c9bbdd24ba33795379a1ce6f45ab344dba3cddcbccf8f72040e62cdb36902a2f8f7195c2e0c7230ad868e607ea630502e9344987015cb49b742a51313b1da41629be4c7d60c016e60099a43904ed52f0e396ab84ab4d89587189c8c6b (by decide +kernel)))
    (k 8 8 14 0x2b2c5dcab31413a96193cc5e25e8699f08a25231a519ad451a3a64911f5735ee4682926852970b15fe8a815591ae469354e5ddc09d52640590c46fde8c2513e460b5920590c46fde8c8c56a330ad66b779035b13250a15a3588d7293a4d52c47d5e56c975b14c09135934791b13acb968c9d4b35aa11357a3099b9ea950a90a45fe049a97ea548a2b7ca4ee89507992618a6049ae4623c48972624d9181c568ed127e34512ee8cf1a3235189e269373af8494236447354ff73da9de461b47988dc64315138974a4ae0e90ada19331ae061912f0b6461903a324e15a4d51a93db609988c8683 (by decide +kernel)))
    (k 8 8 13 0xc8971c82d6263981ca66825cbb82891c6859a89752f0b84ca4029fd64f0a790d38d2b05bc5f069af931af06b32cb991a892142a9623f1b2b139e844cc4998d9428037c68a16a48be59a9571acc69b73222d3247a8cd6d594ebcb31ad95cf848deb5ff650011b6c17c4d95d988c6a4b04f6953351a81ea4cb82f1893b1acd1bd6bfbcd57ecd9296ecd1f1fe40955c18eca178f8531931554624cebc7152e6cff2ac9536654ff265c2c37a80b8bb0a30af33848784d99ac4d15cb23d0942d2b11a231af33790c9d64c119a865cf1229695ee54f13e64b96079a0d33677025c1723 (by decide +kernel)))))))
    (s 92 (s 99 (s 121 (k 8 9 14 0x92228da231bcd0e4b72661fcf335d59c548c321c96257448324bb50613385e189131cf773ca966a2ccbf6873c321dd773de4a1e257cc5499b3731c0d8b94dc7e8ec921e4f93493a0338e609aa853af521cc27c9a3d5289c5f26ebae77943e26355bd5c969b6858b51a2603daf550090338ad1691e890e609688eb9e5072912cb247a20e7b59e4940bf533cfb3d541f0e076344ce4a3bf3cd082797f0919a99ed3454247b5da5166740cec5dada68bd687b5f250f47d0e1d8c2b64f045b19e541ad43c144b2668ed7abc3918298d05a6674c46ca6462b978116b19aa642737da29aace9a170a2d2e62598dc7294aecdf33c7da1e67952cd69b0ef2570878d78c53845cb4226663eca1cc32686345ed75347be33483e215d174115e9279d1d771f0ec77350f4015018f1def628fc44a868b8f6b91a33 (by decide +kernel))
    (s 125 (s 118 (k 8 8 13 0x2f2878e62478530595622920e8bc7560637d0fa6ab1c02b9c16d33c672b29a1dcd718d345a39eda38d32581dd3c619bc16946c10e090d34115fe50056eb71b8d37bcd79496639d09adc6d8e0745ed60ae78d21e8b68ed9718d7a1a34daef68b7e573b9635031180de4b960a35897294198db38ba76f4115857263bc0e8b54d4df5c188c6a86e96cc0cb235e8b6b7191371b348a47d874aba2dd3b2e66a9b3dd7b28e614fd468abd950cab (by decide +kernel))
    (s 122 (k 8 8 14 0x6d13cde2bc4d5e06b50460384abf522960d72db64ae0e960d0f6ee36391ef9aa92d23d9cbaac55f69d6359ae9117e4cd4d6ab22c1ecd0462a7435c7314c106853559135342c729df8a5387500dd0b87e8cb6c9c3d588c96f88463ae5901ac6bc3871bc19896293005f0e4b41805c0655c566b5aba1154244aab19b47ad277159af46913062355a272a7acf3b7a15288ca952d43c812098e50b0486258d7031cb5774a1609b1e8c625b431a6258e70e00ab4da88bebffdadfe4ee47b2cd972512c299176484b64b01b79ff9b6db0a64cc6ba291ad6db26e75b9619c1dc485c0d3cb93f512d094b11fa89cf2272a726047ac1e0442a62e296ae392af73c9a2c46e5c272f2a0110b22c2b (by decide +kernel))
    (k 8 9 15 0x5296406b41b6d763925b831525c3bf94c9f04c07cb35c42d784df2e42cd360261902efcd3305c07758299c2e208e3589608e62f006014ef778d6f39a7cb7400a7da4c9fd2204e6b84cbad5cde004c8745ea9244b24a05db59b11da66f0a025bb997a2debb4de4094591629a0d5d09b36de3bd012c951347ef3dcf3772409ac3255f0cd66db2ecdcb3cad2968423c4a268b24cb7f11973d484735bd79b453935c8239ac86c13b4b5781bd42372ed2d5e290b22f6b0ac95d337d7e11a2cdfd78e66f1a7c5a2828d62af5a291683446ba06af69449b8d341159e50f2912c17a0c881ac39c0d1c66f328140460a270e207ac3691615ed64a3df9491e8353e5afc8794897891c39c0dc6a1f9b857c4cb895160d0c2be1d8e9792fce168300673473031cd9c2b3da079ae4b59680e2b1cd8e39cd6236ef7ac50f0bc8becd81ed71ff21ed818e5f80073630af99c2ac8bf69c6812c71cc29c65e6d67d178b02719bc85567d178b027831ccde8a85bf3d511bf5d6d85a15ea93302603dcdd7a50a4d013b1f56636d6a71cbd51ac46d50d5661cf16240345f5aae320047aa35e0f73c9ba604b1d0cab (by decide +kernel))))
    (k 8 9 17 0x9242ef8cc29d6a78cf022663a5d53ad422a2a97c70e763b545b49abd1863b1830b20decf692aed519dd76b6b0763c864a0ac4e142f530721d8ccb05b4a7563f1fe776c5e59b2e256371aa8ccc659427383345a8dccec9218951779678d7fe0b9892c66d5102676332ed7c60a5904c0ec76a55e28ceeb51b251ba25b30762dc10fd5929b51bcd741c216c963dc10cc60c226e92009558c46d5e222f0662a65fe7c61cc6b2ca3770eb4eba2478232a72d528cc4c7e972ec78d9d920481b821fa6ef8bc198374401f03463050a464df898f10a4670c3255d8c169545e0cd460a04489ca9cbc7162e0ee0860c2260a144013278e42b8fe3b183039bd749ccf1d19e242f8600e3c7315956d97390f54db8d4de35f551834b22083e594a326f92db3e31532f6b0c957634c95380662b13472070a2af94af4629642eb94ea817eac69379651937a0ce6a302b861902e55d8d32540c921ee3066a31c95e8c066f7390c1844e1042b2bc80e42918a91ae0442dd28790d33e11815c31cf9cabb1c377e2424b2a0661cc8b (by decide +kernel))))
    (s 93 (s 120 (k 8 9 15 0x20daa32f47e2fd67952d00352f0e10c09dab649b8063c724dd698b385121cd30dce119a2a04c03162ceab054e5cec70b4d02760ab8cdde99519129357f2d63feb4ac193f280f2371c5e0b4558f7064fd2dcf487007f5965f21c327f40372bb2ccc019762e9297b8e8b05a543790d12f43458959531679622a0e604fb3c1a6c73c4121ccc98243b813b1c0fd39de86c0faeb2d41007068f7127039565715ae4982ae2dbb1247089306552b92c169549fd245e57a58ad1ef99920a60b4582937a3cf3272243c7e5093ce6ab4794cf6b3cf108d5125d8ef39455a0dd6850b327964db851c6e5caa9e238cb5633666d3129965cb9511aa4885bd17192ac64a922d2bb04ce329791354cb74ae3b53bc642988d92c454e910c998274f40d589362dd6a5e244aecdfd20079d0d6201d66c652b62c860b63339524035dac5d17337e9c635c291e1786a0b36dda9956591f55327ee63340915d162a144cc9e8b1db4cfaa3c8257b58a99f4479fa5312bcad33e88695b17092ae574f93d2ac61cc0b (by decide +kernel))
    (s 123 (k 8 9 16 0x1db244c9a23be7466056d140d93be439459936cfd76ab58a8deb42b4398133da05c668126b23e2631eedc7df29789359fcda24bd59b56c5c0d723525298aaff9d04e947941e561374ed4f991873b5848e35a8d8487258ad1f6ddb6c0e56400f2b5c8a81d2a8a461cf6be4f0d01355be86ac544e80c6c58161b5062b563230e62b72902d62b25ab852866d17230e7b5b4dd3825ab30c58571993b65fbb67ef0201e56c4b9551ef2303873b56ca505356b59560bb49782816971980042b44e5515aae97958a7cf8ad495b168913a511c152f2a918d6e3749823ea516c50108f4f749823a0e4bf593a644ec94190c6bc742cd6ac12274da41066362f123e89bf12c9964b7c663056ad6b05f3c29ed32e437eb6b8a9ac86134b335e8d92d5b67cf08f721b59ed451a745c8c39a33 (by decide +kernel))
    (s 126 (k 8 8 12 0x3699c26e8f12e1ab94f1f2ab5d8e92d9f0b5d86ce5ed962e54c4ad8e28296bd1aae5ec4b4d593306afbbd8f5a53e66a9057f1636937790d22eab267a305fbd8902d356a309ad9b04ce084a4ddcbc58bc0846a0c26aab91331af8b55e3f329582d7e6db676cd133fbc16cd702c0795c8e2699fe226914dfa309a15d4296a4128c52f478ec6c953b6426cd0f332dab64a3785ad584f121795e366c925fcb711e14b91873 (by decide +kernel))
    (s 132 (k 8 8 15 0x54d02f1969a04d8b14fb10077a9a1dc550664ea6813b18cdb294dad0a073eae062be68b8f70a02d1723b4b568315a871a01ad7c80e7b5da48fa901ae439dedce62dde4cd46c96bc809362cf2871a24ee24599e5a9873b18176a3378b39aa79125d9d0e396bd7294d01e64e796af6b62b48f268c6853a2b18730ad56af1231fa40a35b8d7327a2f248eaba36a92d0799238d70bc7a0d3ee5c3578e36d4a0b9d90d8b25abd56c20c4691c6b51ae573c5a1ed48e35ae6d446b941b1624cf6f15cff23e7346977bea02e6501939ac8f0a4de6a11ee679b3d18aedf452789353c37494bf1d8cc68b7e48936ac39a33 (by decide +kernel))
    (s 135 (k 8 8 13 0x2516fa993e1992ed767e4adee3a4d256ace1b5c78d9d89698b335a3464896e61b58859d560376f71f5e24739bea23074b048e35e2b520e4b1513ed0a89d06c5ae60f14e16b4664cef6d924f1a6a3af7b6a84932c4694191a41a8c46e347a56de05e2b7e2b5b585679504901a4cd6b13a538f92ab606b789d72e5c988346723a48106d71a30e80b62b49e6e50d6b9e492c0f199255b8ab51934e6c5a2aa6440d6b11ca792e75ad2b45451180da4a3362623647f9802358f466430749ab41893 (by decide +kernel))
    (k 8 9 18 0x188d6245ad2e5c60aa96275016e0f279c6d9678fb9da33c78f95ee20d8ad2e4b46f35e355da94319af47135abc78f14a2d16757c2927c6917917a35c6c330506968ce4bb193339a2b29627d5c5d6d2293cf2b5a0c06e77c5e9a6616b52d665b9314e6442d6a59cd418e133cd0716dc9457ef4321a66b6cf61b6c75f13588e4d545d00dae3aa78b5e86584dc9d672a2f7cf1697637c380beb3035ad4b7667378f4aca8beb327e96348ac35c9a0cd9a2d321548461b7099dcb2e4d0614eb30b5922418d71788d1cd39a31b1aee759867834cb4b92d540f91d2145a56564ce47496dac790c328a8ce2d0e352ab5d8e9313506b4d586da9ac35aa8ba0e1cb86d52dd9aad8a43853c46b8f01a14cac99c8c49da40f8526e8cce681e1447a5fa3855bdf6bd3e9691b90e26e8e6b748971c81050a81169aa8ac0eab1662a23747695af880c0bc50ac8b95eef0c95d2e4f7daf423f8c5449a33b1d6d1600d64893eb02e3215fe56a4f122336ae1516d7ed9394eb68f0498acac961415f1e13956aef40be575bd574e3d0af66cec68f1c689345a6c0a58d166240e24c97763b01a6b459c4d15184bb9668b44b88eefa0897b3df8d4b91873 (by decide +kernel)))))))
    (s 120 (s 87 (k 8 8 12 0x4a65345a17d01232ddf0681a4be1cbcc093acc2671270362dd237a9ccf2cc046d70f15e8f3315006b4aef6dc7eb98d531a524c6e93115ba64f6281893b1c64e94bb96884b3042ca17f5d81ad2f1cca6abbb3e808ccc7295da70f2cd5cabceca50687e0e69de75061c46039195709220a54b8a6962b72c5287d2c57a32cfdff942c6b4af5748c6dcfcab21e35f250f8dbb5f58a54bdabb0a9cbc38138ae46e3 (by decide +kernel))
    (s 84 (k 8 8 15 0x59b0c9cb224e8b4259b449903a16c933c4bd12140d8bbcd6de4d87e59279a7894bd2980cabe4d945f29ecf01262a0730b9926212664e07090e2a54e6580de17789257a774d9181ac5652a36c99e4cdb275c399172aa433db69a8b31a556a4234c624d0bb1ae713e39f19a51b21a24dcd2fc5bcc01ac897239fbcb73667d5832750679113379fa77942e768e7db92781d53bcb331e69912e14e66be449da85712326eb652c4e0745a8d1e2cdb243f8bc4b253389f666141cda65087b850a360351a83688cceae1803ce193853acdf8d955a70336a643961bacd9403a2f6b848b870cf1a3c91701a1cc8b059532607d2b24ac9265c7e26d3f940395acdd648a8b126c5ca8f014176ba26db62aaf12e14c168bb1ccd30c9d2f6f86cb2ac0b (by decide +kernel))
    (k 8 9 14 0x1cd168040e24c521cc4a5fa7a48938aec62b43baa7483885e2740e6471595639abd53a485d2e84bf56193f001391c56e3f55c91e44c548f4bf12231264ddc5938936bb295f54ae6699e443123c1aed0449b17558ed71a01d19c05ae5c8e1ca04031624e2b5c9108fc4b5093f4c8f4b1533c893340fa565b59549c398166be905a27be40bc1a64010fd1207724a6c5d563368866e1ec749c004e2b1516e0732e340e679b114a93167549871a8c89e933ea4c59eaf5180d03d5e1cd1abc439c89dd7f97498b39528e9244d46ba6ab20070e6658a4cfa531daa6609e1e9786d4c16dbeb572210b9c77759b01a646139c640905fd40b12c1d574bb78a58b448ffee7e559c644d2b1ac52350a440e74a954df24991103bd0d0ef19cada9c500d32206b96e11998069bc3a2f6b1cdae1e143980cab3ca9f6b0913c1be4c8998ee64a2c1c38138af49534b68f31d7f44e249444c6b71c8c523499d480a3f2bdadd357a949f63c48b73222564cf01b9444d3698d99ea96572a7d7ec92674e6233ca57298a12c0773440970d8b12703 (by decide +kernel))))
    (s 123 (s 87 (k 8 8 10 0x16343237cde43f4a31f2e1186c45ce8c2a9afc60b4d895e8c76e94264b4af4f9f47592386416a56858d7889c992913c0d8f0aa4a331266384afdcb8c1519c217a3b780f5dc8d695b8e4bd5fa64c5ec91488f6b0ad9224072ac33b9266025254faa2dc795a3e94407137c66b6af25a9dc4634e3b3dc3089cab2c89d1983e94eee59ad1e634e3fe79b62f2bd162f466c91adae1abc69c72cf0723 (by decide +kernel))
    (k 8 9 16 0x590e1089a1deeb2cad18c16c9e670da1c6ad2b24ede4903956aa84a7b8d46dd1920347abda956c152dc783047827b24c80745cf45e56397389c79838ae95ce89cbc16e0eaba54ef0be40f832ac79e971345975197ef4561de1738e6c541301edee37280e55d874f3ecf5486a2996038268cc7986611e7b78e4681455b2482331187391f2716b318b5a33b274fe4ad6d589375a0b469da5c01359ac7a31132f13596729cfc94677590c12797097b96a94af4dc09c91e7c91ef44c73358e5c6858224c79e408e3d5124664331b2689b241fbdcf529abc500eb224c348073a2f6b87af7c81fe808799574362ba84b4ab74ad5c4fc26e305c9081dbc868ce4635ca48f47a12d2e6ebbd4d1d2e5f4cb24daccfab7cc9f15f21c91d53c590ccc7982b1723eb77a6797d16437aa76c56893a140038f38606f7a50e65313a2f6b02e1a2959bd6b5c9974281da5abe53e5a86ccc1e74ed5816c58ad10b922c0e15ca9736a2af3d5be6c879e2f5423cc0bb4e28f35acabe4e9da8cbc526d2a5334eccf73a732f2b15cd6e952748de2431c3870e48c12e6d3a50bb592456eb40bd18f3956249c56a96c9e4ad374988aed40bd1acd226ae8b458f9af5ba0470c7bb75ad865c52649acb9acd19ac7e33949cd1bcc98d26b8ac52d5cc0a513271535d2cdf33448cb86d8ac0761b9574a171451f15a60cbd66f19caad78a8145ed64346683 (by decide +kernel)))
    (k 8 9 16 0x14f246b8d682938d8e07f94bc4e1943d9c49e3230ae952ffcc812687ca60749d20adc619051bece24d19fe5a6d9cc79d720376fbaf634af1653a0c6ccff31535a53d58ad3aa5488bb1a8a2311a87d640bd19248be66e36ce9798df1a32491694c29ba75365a1ee9b201ea816e9e4dd3b1dae9d6beae54c4ad8ef23433f461984cbd3da8d70aa577d822d472b2a74ef3a732c39a2aa548599cdc9fff7554601ecaab2e19662463cef3341b4c7634e23469460d9ed747f91a74ba66bb06346a3f1da506d539e85d2c561b7422d4e0ed366878d663748130e237c2d74a87c568c15c6da4ab8d342c6bb1a564976e65f9bca33e3d06a96608d71e287f1efc4ae16d72149980f2bc564b25c90b0a20db25cbaf8c95e52b3d4bc4d66e0219a17558e516cbb4d9e8b67e4ec4f6c91cd900c17678c72e3bcdc578ae4c96499e6007e072e3bcde9779fe1d21e02c3a4b365a3341e0d86bf7b055e16fd6e9b3c2d7246715c2dfbd19031495e96f5b5c3933abc865c0def9257b3ac1ba6e90f16e9c1c39593342c6b91d0cab (by decide +kernel))))))
    (s 88 (s 99 (s 122 (k 8 9 18 0x79927bd32342af5824ab47e3f49168d5f278de837c707b5eccd68fce559cd03c5ee942de88819a8f5708544b94a9deb1593c69123bd63b515cb1ad1f8d968b7cced75e55a7f191644d1440e8ad635d103ca56b81cd74b08d386073791315a55a008ae52d4c2b9b2798a6fe1c0456859cd22e15a2904eed5f150bead153bca50bc22c850d09634d1154eed5d0b0849f9ca62f13c062a9ddab895178af4470a1a5ae07b5ca44f0bf542a058f86592ced2d827a89715e5311bc581cc6d031b422f0aca64a149cd14daf4fc629f531159d5560ae7e91d20d52057a3f5cc80c8685645a2a974522c6bc1956737e84721a75eadd129e3da98a70fc7957d5ba406e5cf23ca9d78a35e0e52a342f96f68b3f4e9de949a8d16357dca16636811e42cae9cc39564a3474e538539896e5ba70e85b3576e1301950d71583391b6d43c928b9ea485358d394ab056cd703150562d4ad7859a98c330735ad5f7285bb334ba6009663d5a2faa252593391ed7ea4373499263442c56b3e2ab4e4beaa90d30ae5329c2f878931703e1893 (by decide +kernel))
    (s 86 (k 8 9 15 0x159555a34d5d0947358ad662d4de34e04edea8a9bc6b9a44a0663cca1f379670f129bc69964483903226335592a47a274d110748c6c56db39a679925b0c9f17c36cc26060aac05561931515b67c5f0d8b1585ad5d0a6bb4b57421a673607aa246385a9a8b6e9cb92d06cd48d0691e8919ac49d0d8047a20e7c3b1da44b967aa049e06d1f293cc9deb4449a5394f5634c074371f466dbd36f9489ca3da466cda6e9dea0659eae581b93c4f2a5355a35d58d3f1e664f25ed93992f6c80b4e86f2c0dc9e26891126a8d6f494c69f0f5708dbfe7086bb491cb2ab539fe5d259eae6be2da9da50b74e1723b49043f0889fe4d3aaecc9923127f9ea0a7e68ba1abb7ab2187322f6b2cc9c8f9593c248b472b270ca9c8b4694e96ef539169d7691f23ead9991746b4e47caa1f2ba322659e255be3e1cbc7da62b22e46190c8d11253c57abbcca9244f1f56a39af148fe52285bcc45ffcd8ee068d4739d391e1cc15ea1746e4f3f0b4cdfc10ad3a322e4614cab (by decide +kernel))
    (k 8 9 15 0x6912f8f1e47ca241da346ca57ea7bfc78e9e87238af9742cd01c39cb9315a25fcbd64fa3a190f552bd10d76b352bb5cae9d06b36803315e38aad751b4df3c8e25dc9d081b17392544917b7d0de1b4d23c480cc878da4699a4aba812f4344e3c018a322cebc7a876caa8eae6bb491e431ae55abcde3495a01923de9461974ad1460246491268394ca546244398cd7ce34f48350b8fa222f55068d7ba1164a2780d14af85e39186681109374a0d4045bb7bc91f55873dae529953bd64a2354624c19c56e9dbf193893878a19938936b3115f24c2cd0e70e72e4c56ff74a18dcf0d478b4321d29e4698d703b18264faa4588d52e6519f1a9f4f2232e7e4d019162b732e7c9e863361b92b962b4384c01916859d72b2a95e6b818b37f8d57266a6b0cc56b309bb3580c8beac6be5962578a6270b9388d9bc29a77ac48d3d393f188db4ad311b1ccc9b214f18d62c702be2f56f5a8f96d3ca94d998ad4afeb8af5f57359a64e690e78a4cc299176ae4a7f3c315f08990b9f55e640fe3472315a2b5cf01d9117438acab (by decide +kernel))))
    (s 120 (s 122 (k 8 9 15 0x6c1c952fd1e2a244e08b7d182b96a59adfafd4e7d0e46e921a21335f25410d91910076b037af956bf295697f2bb72248fd6ebc92fe5bbe4725e970922164c6912062952edb499641272e8659821520e59a1d67f8b462ae79d1a9acb384aa298244eabd2f2d2bf5f5319654b9644644c522952cd6a91f6b96632c89f43a4c55644e062952e8d5693a44f8af669ae8bdf689153ca70da4c717a7372e87232501aa089e542ab22f062954fd45777bdfca45ca913845b9108f4c80d01e881bed1273f41150fd64f0505cf92c0557a5e58282d560ba5fe56ba249f16350aaabfa8adeb4ad8b5498539a489daea4c28ee3b4454c56d92a644eeb04ae46b955270e4c16755d2b555e74e1abdab92d1a644f76fe7db9e6c1e78654e89d4d99becdf695372e960bd5456634ac46d5226379b24f370f4ac191391eab9e608b937532e59d2a6028c14ab913bae9254e9c3a17f9feee972e070b7cbeaff305e105f731caadcb02d2bf2e9254e790f4d249b9112b81927469000b7ac6b (by decide +kernel))
    (s 126 (k 8 7 10 0x9505571eac6b66749f23af9943ce706030a68c5e27c48f3ae864a3589a097a0c94948bc1cae09535a1a56c593374ca80deb8fb543da78b1acb30dcc5a8d64a5c7493332c948bc1a8e96af43e3872ce1c474394c2d041da98d2cb9743c180d72871a22e4708dfd7a1de99bc2bdf2029873 (by decide +kernel))
    (s 130 (k 8 8 11 0xc4ca7ab0490fcf3504f5eb366b1ad066a97d5ec48286b353225ce9a28893e50e603c4cf1a9489354cde0168f5a8e2b41b406888903803470e358c9e24d14bc39f0c1406b5019fa7c1f28730496d5fc069cde4166f1e8b1ad470395a2fca43c7c9e8299ad0e5275e524ac59164cf123cf235a8d32f7aa7c9e88bc48a853862a45a561cc16aace9e59abc89072582d1e35c247b1624c0b (by decide +kernel))
    (k 8 9 15 0x99064f8394d644823a074c06a5e442cc8e4fc0bb419187301e382966ba295ea6a5e25458d3ec88c6b15b47c2479c8d51695873e1ca9e44ed424cb2f7d8f68f418d7ca44e59182d5ca44a35c913462842e5eb2291a0fb2ccebe890ef435f164a2b5eb24f1c8859127234be51acb3433347d05192913ecd9f5dc49dad801491a0e4b2523e5489e3888f2c546b251a4045a578943965cf22a1c8f07cb00f2430be7921d4ed99e7cf1523ff71ebe2c56af90f7c572b2994b33eac2939ddb2209a935516830e7cb2703f2c9fb2b95ae4386834871e4725e97897a2572cd1627956ac16ae58af8b21a95cb34589e55ab92d07394bd322b55a025a6f9332211608203c48b91e0ed2790ed8282916f7982a8d4a7eb07a2e69c550d0390c6bc4f290f964f4581e5347f2ad385ef21f0e6691def22c39ed6058ed7bcf280f2f581c467352ff56af098c49d0fd52f44d10909769a65cb8798ac4603844f43a522072968a993eadefb44b4df005cc49f0e0769f3c55eb95c1f291517ca4a679172b83e523e8b227399cd96919637bd729161cc06a01be944528d7e5c28b172875a6035cfaadeb66f8f962359d305414a23cb3ca1c6b255ae2b17d0aadeb0192ce5ead992f56b9419169582a0a6ff668b5af3910344ae5ca69b21642ab66fd95ae136285659c29e54b1665caac94eb01a24d35cc1a9a8312c2acdf66c90e95d9b90a14db06bff8403e192d50d4e5ead9ce68756496bd064589302d8b (by decide +kernel)))))
    (s 123 (s 93 (k 8 8 14 0xb59ada41d990b9d2d049ee95c88c6b349775cfd6b5ba44073e4f26b37098c906d598ad1d42d334c9756e5923c3301acde1b170395810c418f0e53c7928240e4392e123d1073daf1c3c54c60956f84d5b16058243be65afe3b4d918d6b9e3d6646378a912d679552221873dacd3f444b3786c58572bbde921c6e68ba766729ebd896a6b068655daf6793231a6b92bfaf1a12741092f4b0c8295256c5da8290d72e460a43ccfa9712b90d58d6e3 (by decide +kernel))
    (k 8 9 18 0xd585dcb5321dad2f0b7dc2d30c787379a978b689c61e99318ab86ad2b5ce1c380a832da69069a15d7f4a98f5a0e08fc619e1b7c258b2ac0eb1ee34af470edee734a56970b9e6f3c815d701591271ed6d9f38a4a914e32af062b45b79507391c654e7b786179edd4c7129378268b1a7d9f11c4a4deb9a2c668510c4605b5e2b52914e79d3b50cd0a2188c098b848142469d94a08e6b2ac57472694aba5dbfdbd138db6b55d4d2e70ca9e2c5775ea903cf0f17ebf192da2fae9b688c98357fd6d69b69285956696e51157e1a57089eb9c1b5f0f52af15872ae46e31ad54522a35c96195af6fb5424553d12970356937a9d1e190c11a6ad8b1272955a69302321dae80cad7721a4c08c86c59268f02c56db877ac8738fa58af1c6bb5c38a8dfc3c50ee45ed729d02a840a55c123591c47358ac1f0b0498d8b0ad17af94c019a15c7253d5cd65590d100a51131749aac1217e968b01329798eb3d7f279be1749506342c13498190c6b71f973b50b160ec5ae76972c5c317e9cab66608cd8a62c17162b2ae6bb55ced016b962f5611be4ed5ae784a546e96bc8bd1e2c5ecce546fd3cab5735957d583350cd317070645248f6ac0ba2d069925b8385aaed58f73c49fa86499d2b9e47a311b208b0db8b674e4b70b0c890c70362d52c4b5599115965896a0655d274ad74457c993f0f309582e1e46e311aa8294e783846049c1d8bac9131ee7e938c8743 (by decide +kernel)))
    (s 93 (k 8 9 17 0x2a49506342dd550116b4896a1a6a606e3a4e896f8b17e52a4f62aafe859e2c445933056c85f62000e17a8684592740d771867a86807a264bd2d7207a0d55324dc07e015c635caa67c38e5415c6ecd1f1070ac5718535ae46b9156a766379a512436a62c168670fb1214b0521b52d624c5742d701673c8d75cae77807f12311c0c5682c9c460715be315a3b64fd5dcd5a1a645856b9ebc16ce14ff3458648ba6953ab218161cd736705b3a0daa56f3507718addaf49736741c960b55205c642b11b031dbead4e4dd982d92c6b0540ddf52e0598225075ca0d460f2506c0c86d424d8b050573c1011a83d562cc16fd7c90be12699ada81b8e46b598dd3271bf668d040735cc921dd221dbea54f258d679eaf39448b744c5254d0073b18a997ea001c8711a92c9375a8c948e2ad589362ea6f102b33af0a5135e835c8d6d69940b90e6791aec6d348eb981a062c0b857224ca82aa73cc8f8f3cc9f6b1562eb234dcc0ec635aad13168847a23ca531ae2c542945b5c2a815126c5ee516d132385126d17630e615d6640293244972b57e92e449b167b42f7af01886b71f0d72b926659d3b548c76c9ed32b57d0c99c5fa731b57a9c09ab41b65c35e35825ce6795d1ca5ced5dde9b74e0b5ab4ad52a7aa7472994f5ee2eb4a6ad46c5e26859ff22dc89148fd1b5133c56a51ad62b71599c2c8c3fd54817878d15ae8247630a61ccab (by decide +kernel))
    (k 8 9 14 0xf51a2139d669518f410354e96e409c09762c86ab49719d72953ea98f475f495ab27d75e691be047116a952c5ad5ad81afab51cd7ab6206a2f564cc06d5315a56b51a4d1015e7c523eeb0e614ed744ab1550d28ed74256e315a606f2243d5317e8ed4128523864ed58dfaad445a0d1a29e146f6a22f4729316a852354c5ee9221af46ccfabc58be5287c291ed5cae8fab19b62062c0b11494e5509a8b36ab4d7234d7245e8fab51c267f5fc7cae0e4735e65725ce04274e4922e2b953bc1819244ed405f3315be14f139656b88d182d5578ad52c8b4a7395c916596ad1f5614d060349b86d35b8751f8c32198a6e292ddc99a570ba741c7ee6042d57eb04e203fab8fc68f0723fcf853c2e9c99e2b9f8791917090dae930a3f1da82d8d2b052cf10900c15cf71e2e2bb3f1e1e4623d5f3ff245c2e1e4675d0cab (by decide +kernel))))))
    (s 99 (s 119 (k 8 9 16 0x166bd6df298cbd623248949e7224e15b2134cfa2c848c6b11a2b6cbbc9978b37dd588555b8b74f2ce6b91ed7137d4546b919131a68935465dfa3448d68bd62a2b75b152bdede5455ff48a99644acdc8c46038da57b774da54e922b69b0ad81ed7cba08990f92a42527f26cd16243938d6e4eb6c9cc8b337d149c89eabf701378524fb59a60e35631a739dbc88476e12459ad715f4e8febc4edfb92aceb052afd6622f631375d44af643dacaa4623f182e7f949ef79946d3dae94a641998a8b79ad19a1936829c8f93459ed01b6447e2d8856ed624d186342ba2df3e4b45a8b48f73f724ca96236cd77f21276fa3f52ae2463746f5f8cc6857c4dffe4843a291f291d36d1624ec7c344d6d9bfc495d48cf68062ed214467cb05e72f4a5da6cfd1cded9baf1691c96d94b79ae8a46a34288cccb46691dc5699356e2b45c5b1231326342bc8d327412763e18edeab4c93e5d399fe0a99a7cf7595956a36cdd11ed234d1e2db1d23c58b44e9ed31547c8d199a48f8fe48679939e48655b15b9cf19da7f214e8b151227d0f443bce59f1289966acf12321bb381b5c23e291fabccd9d088eb434c550735ed62a65d5b9e7969922b90f8b62461e448479bf0a46d67924e8d34c8908ff4350567e3945f4d36c3321d8f878b19d3cd7790a7779a436957fad1d8f1be6c82bc8cab348670ae84ef4436c9379cc4d2a267759a7c7a389a6b6eb848fb79578e4644c8b (by decide +kernel))
    (s 121 (k 8 9 16 0x464f3032c99c88ac418ae2a79180dfbce8b22b94ed2b5c8cc6037efc48e459139ac93196c91643252cb73eb3a31e347d90d0f2459e5d3404b31a668e444cc978b3283e512d4723cadf37de002b573263344f5662a65c56b98485d0d8ae2b6cbfaf8be1c64e6c9ef5c3c70f5708b238add62bc77e21f2a45dfbfd72be16bc2df6bd7de746304c29162a2bc7b530dbe742c3344b48376619f51aa198c122b434c91729a3c57abaae59d64ce47b5a254f3cfde84a585a6d35e10fd79598f92cdf93c792e1287f96091adeb1c66bc70b22c86c59a58bcf4922d0fc371b9910eacf52d5dd285caca9938177d3ab2d073588d5ae2c74a1e80eb319a803591e311a2dce846c8e861b4d2844315aab7cf6443cca168322f6b74a6dba1571a4d699329143951aed5c4a54c85441d168a1790d1149f88de65cac8dd244f590f876301a453447c2468f36e69519ad6af6942c4899c8dd2b7e1e23647b5da76d397c01ad682c9c9a6c99d6d95bf0f74ba46b7a12e4663456934d9e2d0fb54647459e4a80a34f3243b1f0dc6494cb9f8e4ae10b52c2d1e4a84ee6cb2e75f2a2e5a1133e48928d7da654370858d6633da60948b6bc64fa3e838e1d8c26a82532f125719598f732b478ad469373af6b91a33 (by decide +kernel))
    (s 123 (k 8 9 14 0x94da44e45e0f6ebc93235bd227c117191be148b7da37c2917430c9138d0bc2c46f8f3c36f97621ae26bd689f2446b89af5b9719e1e489bae094665635a16638c9a7074be7f2f07b94ba1ae36ddfc77ad12276cdd20f1f3e1645827c81235825eb0c89d04def91a3603e3baf088bdae550f297ab489d011735cae16a34c6c5f291026942dfba26474a1603a2f1b8c87ca098d11c394a8eeb94a9ccb6ce120d62702cdd30189d3b5957d75b707c3c799420cf1e2b95c7a1619ebc68230c9573583e7dbd18d926e55dd70be30b22f4659c3cf6b66845625e397d94df8890821993c73234ca3bc789656437c71e4342f944f56fcbc5c57d6199bf871f9911d95e3ff328e5657ba2c13abf445f1f2bc7e0e560689fe3159573df3e31a685b6487d6fcdb227be50b44cba110c56eb0648f42d064a8d9f3590fac0799e523e2ac8477923a0e5225d17b5b6704668efced6f142d43feb8fba12cae3337d0b2c0655eafac523e3b8eb91d3e721a16fccd2552915f1896891cc9ba4821603cce152c510df188e1f389745b8c1682dc498879166ce56568b053c8d3a1b0ddce50d371b9679039e48b8440d1150cd397ed38e2b46723 (by decide +kernel))
    (s 125 (s 118 (k 8 8 13 0xbce215e2f9553b8f0bc4d170b9e1346ba3e26534351b0d52fa7c4a38594f06a7372c69c783b5eba5011e14e568b85a8437ca46b96588848322e8665ba48f1ed8a4df1af75b05fa79a478528a83e406c1168b5b8c69b960b4afff4a348fc3d4688c95cf1a12c69caa0e2b35b7427c5421aef98a8542d06459d7b5ba428e91145828fa88c468d6ccdd2279a88cd2806b01d0df28fa88c6a86a3c51adc8d228e846e9cbf73cb159d40f6b0b55af4e7a646b1ae25b8cc66b6415f120313b0d4015c8bdcc53d44719d5418d7b926e45d0cab (by decide +kernel))
    (s 126 (k 8 7 11 0x271245caa1789faf8f957cb8c97eb9495723e5569b0da1d5f6855dc7c5e0fd46a8e4a49f6611623493ecc1271cab88a2259847b82a68592e26845e45fd6fcd134c53c4d9f940b58914df389b2d0664d1324c72bf15d385bc78961d12244cf2b42f3375c972b25b2feb01a6dccdd36cd87ee815fcfc2815319a2575d0763 (by decide +kernel))
    (s 122 (k 8 8 14 0x21daea58735be701a4cd6be3cd6f13571145d7f44f8370fc5e128c368ab53849508216f3447d58648e87bf7d501c345dcd348945311be08befcd6b1a6880468b0708496b81a8d12a25ad5d513c0745ebe013ad6b1a708a68b44db8516b73d15bfc643dadd23789e647ca160735ac362b3ac2e4b9e25d172981ba046f974ed785fa8d457da1af004b5acc799102499a2f1ca14ec7c3 (by decide +kernel))
    (k 8 9 15 0x1b75f6e26da2f324a25d964be5ef887fd71e4a25e0cf2593a11ca687aa2101164ced25941e325755fb0ce06ca0167c5e648e19a2c1a1896a3950dbb365539b53e2c972f9a42e1397957eb308c66ad157eb3424682280d7197ac93a64d521eadb25ac8b41996f9d9a1913f2b8eff4f9fbe69ab37cc03da833270913a0eadc68d742a26c89e35f29e0e513f2b8acc6134c9eb6427c774ce57d6699a68993566a36f335c668be2f8679252211dcae1c95f9da89516b43db95c3bf25785172ab595ec970e8792caf526a8216fccb33789e737421603952a164e84e25bce54b31ce54a9cd745faa2d4d003f0d96ae23088b5ac699e5a82739a45cad0e4ba30452b67ab84894a7348c712814d1a2e80d34607f5928def5b92542c8b74cdf0036b370143e0697ca16e97a11916e5ea9b730fddf3c40325ea1a23035afc67361a2955ac46256590cf32a7564b5ba436d0c4706d7ac570faa03a2155acf2b423b22f1f74a2a5923d0bc4d0fac07893ab25aeeb683dae46cb3c11f9923c025522191f2cd95dece906acf546fc7b845d1e19dcd13ca48adb631072aa38b9af1343ce19c48345e375a22cb38dd684a8634e1ccad116d90a71e4bd50068b5f8c87c350a522388fc7d9ade75bb50c9a15d6d07b58389c2c3274830cee4eb138a957c2e547742f8ce906ecdb38d17c5ddf50afff75d6e1b392f8763 (by decide +kernel)))))
    (s 127 (k 8 8 14 0x3322599eae04a8949f9912f1b10648e1922d1b8e6b0ce1769c59af54862a0762d1975f286656cb218aa1e2a23bafda60373d1cdf6911b3588d21dd669839290418ad08678d9e34befff7bc951019395a2f99f1cad96439aec78a961f69d1a2db1a3332c1500b3ea14eb4c80d3af1f966b44e646b44f851912fc7a30406f8deb34fe5078c171660355b9ed62feb4ce0c1502331acc60a6481a2bf5cd2bfa64d59a64caeb8b8db7781c668cd6ee8901ab315e2feb62c66daab325e2d19faa2d73deb9491727e2485d79993c2945ce8cbb1f0ed287b379a0a69ed2f5dde5926f69926ab46ac3f298a3a6e654d56e2c0c950fd035dd334a92248f26fa3caccba5b15e494b675ab0fa27cbe11b9953a5a14ba669856b4795f8cab (by decide +kernel))
    (k 8 9 13 0x1e93531d9c3699cd4ce556372ff262e90be4fcd5af82c6e087134d20d031a1709aa30e9b17a3d8c26a1e431505b630501559ca9e90ad67ed6d9ca9dad667177485f8fcb844e8b786a350f8447c9e1997c951b3455ad7b5da35dbcc58c69daed1a99ccac74b77f09bcab11fe79255b4c122cc3698dc7e3d1ea46b88b5b1432ce2d9627bac1223f37921d0ccb85b82d76894abfaf878c6ba4b805a27467136c61905b251913dd7e0c761cb456b9e7860fd64341be741a34e1c4d71e8debdce0622be4a5265ea7a847e966ef5e98bdc6f13133746fb5a178582f5779ed32e3315ef965c7f0df30f0ffbb93160971d2f1f4503796b9cd785b590ed2e7b489d8918658235e6fc2daf5446676b0be1be6ef34a2db2e3df88cbaca9f2fd655e8c961b86d9ac6bba588e942cd24341ba4c885c791e162f4274a110d07b5b8d4055d8c8b (by decide +kernel)))))))
    (s 93 (s 123 (k 8 8 15 0xd2472a1e5a90709a7c61cc54ebc258b5c956e39247d13782d6ad736df28ab0b61ae7e88bd6906ed7251dc88350d663ea6f934db7dac8fa19237b572cfeb3c91e72d5a1cd374950912607239e5c25ed58d6e91ee83c25073e1c2e97182d1392edf8ae312e32072af2b7c9974cfd60741d9f70a4a3287cae1154af6b04962bc256e3f56a19a07cacab1adb31dd28ab832669541926438da4712a2c061ce465934950f283c70f5adb3b9dbd892fc2c3990cd3e734a561df478b0a0f148e97ede541ce464582472a7a5abd3e7c2ca8b5a2ddaf4924cf20462b44bcadf26762cf21931ad715be68a558923d9a647cf9d2b8325f56134161cafc7b590da90619c3e45aff725be313b244f4106436a1ae5741e7cf85b50205e03245c8c39a33 (by decide +kernel))
    (s 126 (k 8 7 12 0x172c7ad4656ac350d61b43698ec5256b46e91eee06f6ac99d8dd3b12e5078ad4b5fe5cf44990f770d58d6a38cb8db1e0d3236f04da9b3ead55ccb2e44cc6b0c864dbb96a4aa44e3470c11a9063340e09ae7ea4cc6bcae46497485750e972d4ac6c953b562dc13a7840fe0c951b56659a7402c4d72f4157048d3b1f8d548a56148aa98f38c81ec4d688d7b385391873 (by decide +kernel))
    (s 132 (k 8 9 16 0x6b9e8dc8ff35b84746e24c970f46e4a57f6ef642251a2476a12654cf6e26804d519e6818de2fce24e1279a1c5e7126c4ec71936f65b599923c8eed56f178ec723f9ac9a2f76f8139119325b395321b6a0b75c96c423546f34afe75c4b86a53f393049a3321ce4abfd227f26dec849b936ad06137af2189b7a1d9f52e38503e67091991f1fbc0f49bbe4919b564cf524c23aab57190293ee98b11a476a4670a135c8034db9d392ec6a305bb93cc17627631da3b40f3669361247b4495ece9d249990c269a5290393bc9336ac49c640a48f395e640e95b592d11e78b92b182b8e46359e7abd13295bc777cc50819334c81ae47f02df24732f0ba08fe05a5319bf48309a47556ac26c8c6b155512761db22e57364c876403c509a249ac55ab39a88d391d17b5ae4cf50d9c223aab5624d8b4db37da429957e4cd6a64296e7ab0a634c768d36409bbf160a54c669510643956af2a34d26f960a8e8fc67b5a888d3918928bb1cedcca0bdc47be4b558fa619124b35ce1316991268b0991235744cf6d66826111d570fd1b5333c59cc9f636aa2d19873 (by decide +kernel))
    (k 8 9 12 0xa8deb422955ae9234b4e3a4ae46ffaf16222f1fc91da86b9536e4762d19933bcca953fa89a4434c9685096933956af08966cf2b4ce525264cfc7fdd622d0669819434e5239e64061349ba563582df392913876619b20ce53320a6b5c8c46c9c56b55ad561971794835cb16b911b235ca331ad73f7fe48bccbf3cf65235ac49c65190356846db40b41a5991a33eb1eee8c572711e2b55899a59626652302c071349bad11f0f155ae835f9e8d74fd323a33b1e2476a9f8912c8723f1bcd4bdb6cd6e9418591e1c24bf461b46bd6426a537afa08763c49ed4ad2b8652be133da00d9c8c8b0e78d9dc4e5cb8dea3c569b3671ac49fe4a8875a6d97099b3a0c698836aad1bd46248269909a25d8b5a62cd86ae506ab612dcc4b8d6b4236524b56b127b59292a8df2a5472024d8bf5d1178d38feb05e4a005a35c97891d8b74c3740b5ba61ba3e78bc32b58d656c3483520d46495ce5e83c7ce95c98476a1aed26912818676b2562e43ce8362c49a3305b8b59b6dc3b59e5c709708cf2b25caff781c940f97a3341aad9209a95e1448e4c99958d76973df3e33c8d22b2ce2e51f9e3dacb24be3508cc336185729e84546e35ae4663 (by decide +kernel)))))
    (s 123 (k 8 9 18 0xc6b9c16c64ab6d41a74bc1d2e598cf27344ee30679e1b4d0c8730f0c98c468cc860b54bccd6a0d30c8711bb5711e8c1235c57c700ee238cc64074469466e3918266f84b8c128c73ee468e742f0ba5e15972ea6cd3842cc7089d438c3c240f45c3076fe4e160f5fb46346643f2cf3199bfa8e68f342c1623a50b91c3e7e0a11bc2469ce4ce65d680f99f3a331190d06097da9dd0a1507e7467c9fbf01e7873582518e372a4b952320b7ce2446634d0bd5bbb4d9b94679204e119f8c8785d66c3fb4ac88f9224c59f7e0e009463974bc1f28cd0ba5e04b7ce244664331c4d24f866cf78cdc9910e192cf254e21467b67b3c90cf26301fa82d42f11dfc50868cf2b25b00cb0723a1d2772b59244ec95213e8e2b64f0f127138a89fcfa30e6c364e734168f3104364b9d4859b2e196a63c1a663447a31ad9283b54a070f3024fd5d255c794afdc4715a091d0c4b84b8d3a3f7ede35cc6a8eb321c635d65896a103f807305a978938fa5c25c61c16a5fc34ca331afcbd51afe78af1fd45409dac6b8d6836ac521c05b85b4debcab90e962b93a5930e6f84a0e7a305b7962d92545acf29787351a87870abc534b6ae129464c9c2e15b384b7b17495bfabd2542160385bae4e168cc878b438c943f2b52e07dca3336e79cac065c8e1b6f49cacaa26d1529afcd28cb2643f2e6691da9535f69b3b24a635b56831db8e96fb50f8b1e958d629851ad0f3c931f68d6839ac12344bc3224b2f491bccb11b491ad2b42f1f3ee49984d72c7c63590f0bf56ae84550a830c990d789b752f134cb51a40a9e570b8391d0c8b (by decide +kernel))
    (k 8 9 14 0x226e255c68858649ba884d2449cd619c2c8749462652fa48937198f73b942c54ab916e737dffe182afc9dcb57ead010e09fa9928f1c2e95e15c9864e9893b1aac95a40b2b11bb5aad3658f7301c723c44b05a541a21f893750b3544d78e1643c5486dcc8486a34a3b1c2c676ac20d576826d8dc0d72322c1235c47e439ee556e0666a098670da55c693563eacd3098dc6d90ee67a5356235461e97524cf4b5ac5cbe6fbc8530e623694c89be8ca9c256f0da1cc699176950e404e1181a687b4df3a575e3c71b35d8dd220132e3c9a32cc48c4856cde37b5709fcb5425a99d35c93750d932f23849275b21432723526d993b5332e149b871461426c7696afcb22d07136cf4a8cb3f8ff3f9f1a8e32e54a9ca5e1f46cd0bdc8b785b83dcf0ec69584d4ab10ae5cd88cc9699397ae1b21499f16aa074a6da6c4679582be41469d900db6bb7f182b8f072364e1e4e25c25d297d8f726b70f29c0ecdf9e34b8df6c9378c32e4645d0cab (by decide +kernel)))))))))))))))))

end OMA.W315Endpoint116Case2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 :=
  OMA.W315Endpoint116Case2.closed_to_case OMA.W315Endpoint116Case2.closed_root
