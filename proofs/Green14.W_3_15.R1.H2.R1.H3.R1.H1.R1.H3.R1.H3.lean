import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-!
# W(3,15), extending the case with red sites 97, 108, 111 and blue sites 85, 109, 110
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
namespace OMA.W315Endpoint111Case3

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



def initR : Nat := 0x9002000000000000000000000000
def initB : Nat := 0x2000000000000000000000000006000002000000000000000000000

def palCh0 : Nat := 0x2bb12f392cafa7302a2834a8acadaa3631a165a933a5a673a470352e673237a3a09fa23c38769c3b9d9e9799423e7a3a3d3f664384759b6279984440649a93944796498f465778417c638a45489290514c605f817f915e5d5a7e5c8c8595875b887b4e8e4f5882808b524d8d504a894b86595483
def palNc0 : Nat := 0x3973282725342b30b62cacaaaf2e31a9a4ad373697a133a8a04366a3769935a2497542323b3fa6843c62a59d38799864443e8f3d9f7a93609e9c638a944c9651473a9b4840575d92789a7c5b457b907e887f5f4685414d5e5c589180528c818e4e4f8d875a89954b8b83504a82598654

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
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro r h108 h111 hgap noRed noBlue h85 h97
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
        i.val = 97 ∨ i.val = 108 ∨ i.val = 111 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl
    · rw [hc_lt 97 (by decide)]; exact h97
    · simp only [c, dif_pos (by decide : 108 < 217)]; exact h108
    · rw [hc_lt 111 (by decide)]; exact h111
  · intro x hx hbx
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        i.val = 85 ∨ i.val = 109 ∨ i.val = 110 ∨ i.val = 217 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl
    · rw [hc_lt 85 (by decide)]; exact h85
    · simp only [c, dif_pos (by decide : 109 < 217)]
      exact hgap ⟨109, by decide⟩ (by decide) (by decide)
    · simp only [c, dif_pos (by decide : 110 < 217)]
      exact hgap ⟨110, by decide⟩ (by decide) (by decide)
    · simp [c]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 107 (s 112 (s 101 (k 7 7 11 0x936ef05a38110417b943e1e12c7baca981dd2a2e89217b1ea940c95e556635563dd654e3865d2b1eefc6afc48b95333a0c11399fb2a733dd4172a17c1f163dd654fc649610725d5b3cc79982e8f59f177d1cc30d479932e3990c155ba9c021f16878709beb82161c17aa275a7758327e3e658e4384b178bbc471cceb (by decide +kernel))
    (s 118 (k 7 9 16 0x4254e77c27ef32849d6d5a28977ab182e1e0a54cceabd7e8b1c5687064e8b62bb38367939d7c33c9df84f7d24ef93e86c03365fa9f72a84d9cb205dab61c8c46c56039cc054c0622af835486586546ac0ed924b0ceb11b0d55b3e066a033a11bc500554f8b560332e5539d674f16bcc271b264d073953ccf2b474a4de3b52b81a2d95bfd47ee65b608bb9a6cbb4d84d314755818ad1784cd275a8fc64a543da27a9d03d4968aa731f288d2e721876321c3c704101a9f83e53bcf6c9eb4558e78fca433212c940164cbc1c0e1f3a7072247a41d8f950e79a4c0c864976e397658419650f0332cb30701b568583273bf8e21b2aac76be47147c0c9a64f87b0d474993e8ec2c81564148ceb54cd754e1f4314e1e57e0c52f454c31180e578a008d01ce4cb05c3c4875caf8f565547ca75d8c8775a299c1416225f3c0f078dd60306ef05fb8104b952a7aa9de3274c4f05c3953fac8064736f873033a0e589f998d06658e60fe1884f04c8140783a563a52eb3ac97818d018e4ef32e0e858b31563a4d11f658e2de28420c1c3f560b51e2872daa3cca0504ac71180dab1c890c21ec7aa27acd70cfc30145a13 (by decide +kernel))
    (s 120 (k 7 9 15 0x5e5a908d915155396edaa985cef33580ed205c1019d689dec5c1e59d279e293bc6681f4701bb30dae7c165acd238a8d723b0d4f6a9539d3824fbd0c862331c34753aac8a02345db9d705f8ed38791dd8c4d97cb8e095383948777054c36cb64bfea4e3824546e55838489caf34b8d86ecc13e282fff2a96c580e5275d8e42b387948f0ebd64bfec5b0c59996eb47e38bb3e553c2998d82c072ae7926043f195394c258e54eb2c477a577bcc229d78be55c6c3e1865178fea95b0c170eaac351dad970cb03a675864ef02d1406edf192ad8654c062a5494bdf2582a55a9d75024c46f2e9d4b45461654d86aa9370f51be4cb95e54cc643b19651699f2fec831ab51b6409cdee715b479bc54ebf3d240988e55d4ab829d7c2d868a94a2e12224852f7b0cebe1ad3 (by decide +kernel))
    (s 121 (k 7 8 12 0x45a2a8dcfba16ea17da9d2d3848fb3fcf0780df0e7824522ca9ad019a8e92473283a1f4b0725aa3222a76aa7b53ad0969896abd7bde490bcb864cb207257bd0b8503ca815c0f730bc34245420669912c498289f27f2e1e0cb512debacc66782454c2b45a8b5c62857a359a17957f1b244f3ac8b21aaaada603d39ea9d313ed44875a281092112ca9913b1d666f0a5af59438500b1a13 (by decide +kernel))
    (s 122 (k 7 9 14 0x2af51517703b5fab4789d53445c6c90ebaf5cf18a36643d5238b331910a7298fa4977d3ad1ab5db9515eb3d7e8c8b82d506e4b512ad035755ca612adb22c2a8add2792194e1b2e125bee65c799570f851c28bd198dc66a23568f9add4cf54b9ec683c4d7c68dca807881cc91327674a8304f8eab05aaca054382a8f730df291323d1f59962cf071923de629a228ab843bc579e43a72adab8cde4a9ab03d8bcf645999783c4af6cdd785a6cf466361c24c8f6c0e133e0e25d645b99e8a9c84f5759419574a25a8e166ba074fdfe10e03b3f7a805418b332e8b06a9d3d524db6ee98055aa5f9a0c96d93a7ef7e62cccfc48bba9972bcd83cd0e43748f7f3a28121f1a8e8b31aa61b99213b7c261bfd6235564bfd643bc5c5ce62455b2e7592aebc46b37ebf15398735e6335548625098eb3d59aa1e888157a331b8a6304f0dc68f7304384ed6ea57912a4c683f1fe52baf7512022531f8f17a848ab9265cc7a3227630ad52622f853532fe733957ab6799cf245e8c867b60f4b0712c92a374a1ccf548f7f390cc60340b6f354ae0a921e8d5784ed1ee436da1df6b54a0fc7630ae4b (by decide +kernel))
    (k 7 9 15 0x2cf9d172e77a169913ad629b3e8eb5e751824722dd990789b2119b0acd9f470bc1b5db78af814a0ecb166a33ac53e7d5b26a71541e7818ab0c078309ae5c7bb0a3f9f2a894e6307ef43b9c8020b9762e10aee5e6f4189c07090536b1680067582b97dc9d6410b6af558e8b1ed5ead1684db244fcb5f8913fc99663460b4382c158d539285e3ce126e578f761c265d68464463f18e4afa5c18e44f8b02192996d5a17558e7a9d247d1a1c9265f40511fc6597bc888eaa42c87277c56f791616398bcef038ac2d94568c862348b89e8a4722ed618a5ed746b47585605b26d579ccc9265f40511fc663b1b6756cb03906cd57058e78e0789e59251cbd1d655964b3d591cc85903c2f9ae5277ad625c0c148e27d8d170f4391c92fdcb30332cb2598180dab42cf277c5e8b0a63c76b6703ceb0ac144f2c89f07e1a16b4e4b (by decide +kernel)))))))
    (s 113 (s 116 (k 7 8 15 0xf491ccf33c200ea0ba4a9c96cdf89e1e9f72b54941a291e0951f0c49b8c2681386043338d78912d52c291038c7829505311b96cba704a975a54e8dc7c75541c13b9108e141822d54b84dd1b8d55864331d8d1729215a2b60946bdf05d8603078e018b12c720c12b511b9f6345ef93dab6532a4f1c19c2fb4cace14d527dc82779e42f5f0c6b46ca420b31a16693cba4c989b8f1d3b2d57a5b2f4ee331a2279814b8e56ce2372ca9b284d9bc4b91f8d8ca8e37adc8de8a37a2d8f86e755074fc311e2b9d80def9118b8d858c8663bad328b5c6f469cbcb6bf781e37eb63ccb34b1cc90b318b3 (by decide +kernel))
    (s 100 (k 7 8 15 0x5e4fbbaaf7a02df96ab22e1515cee4eb5582937da894c798edae6871da2de8624c6f0592e51fff136d7aeab05ae2af22dd6af23ef375f8d155aef41cb6cdd6396beaba2c4639e22da0deaf818b0cfb499f8f0a2fc70a1366f23dabad38dd5abf258e95c2837122d7558e52bdd0297fa56b22c598d663b5a0abc22f31ba47315a0c4e498bf8e6792d283983be52bacb0e1808bc73a38f6b45b8c947239ba703451989155d50644c4645aa82ed62775b3f548be54e6aa74f860a75c400eebb18cd95660522b13d9d57576b139e62f31c3a2d541b8e52a33c31180f1b3b2c5087bc0725825ce0129caf2f0c170638f639ca2b8ccfc7a2d170ec052cdc46cb87aa4468ac371daf2c0c695586f5a500775ad3 (by decide +kernel))
    (s 99 (k 7 8 14 0x33a0cfe705c3b04bed72b852bbad6671acb29912c146f3bf070a4b23c3bd64a07149d64b678dea325839de99438d7835ac153e50abde87f4a1e8fc943d01e6a31ac950b31c16ca54a0123f9cd26dc9b5f7ea53910d68463aadc68de020f251582d476ac7a1e258e48f1ca8d9493a3219932e9d6b8e8598d2984dc2f14c4339a91cd6cf1accfa36584cb09a37b1e6a471a4acc783fc8dec7e1e94c789fbf2f63e112ef20351b8cb6bae8066a7a512d949247d198d299532c8ed3bd8b83e96133f0654cb384c38ed852a412f3ae6597aa4a5383e8665793215beea35522f720dd5559832a6631aeeb (by decide +kernel))
    (s 120 (k 7 8 14 0x3642bf2b5057dac164fe1d9c4f8e1d948f92c87290042cecacb35b2b2e16035a643448c345da5901f6722df2d7d9ed9b381623a498d01a243d3e5226b8f9d3b562345aef14d445953719a794efe3d25fbf0c58753c44fdaf946b01ad37ad152fb384d2aec7ad06f9acd4d64bc4ad7baf37e256be8dc7b95aea5e1ba568b1b2c508c4e9dc745f0d55d4abb99a42681304af09aa70ec026a51ed2ef45e8c79f9d16b8b2e2b4d6c9df3850a19282af658d6736cf09a37d8dc1b04aec6433182d2127c1025cf2923b0cc7e7e5c3eb2a31aeabf5c3ce8884837c3e78523d50d663150390aa82f148f552398ec6cba733c871c73480d69a53 (by decide +kernel))
    (s 121 (k 7 8 11 0x14a55fd781295007c95aaac6b856215755804a44ef22b071ae0b75abc946b322a7f92a410deb4c19a8ed40264fb89088c5d295781ee4c8aba2b4d4625d648fe256546cb45c502c129cca88d26dd6baad94166fe5b07a93367195eeabd78f751e8c87ebf4644b4771266bd3ad70f56bb8ad3668abcc868598c541b89392cd53c571d952f362cdd190d72cbc339bc0868598d540f26eaa07e8e1b2e133c5759ea12719171923ba9168c5ee1cb2a763 (by decide +kernel))
    (s 122 (k 7 8 14 0x278057456bdd325ed76713b6695c9d2d34853c3df3a5b650585a2c9e4590e535439a4791e8d51b7cecff63bf30cd754f467350ecb3401e568b1f6066e9dab11eaa9c39496bd4ec5864d5ab0a7abb941ea90ccb626e3505678f636aebf144b65cbf0645b8d536743aa64fb3f0e2f85d38decad5e9512cdc6b62d068b478d70dc6a905a269dd5315d9c4679beea98ac32e06832e2c6458662f7047a8cd68f808b47f8ccb2198e96c152a1e2b14d1fc30cc9d53871bfe90f95b8f9556889dd531598ece2301a654b978378a71f287711b2829978301b9609100953b531304826a9a2714af0995024ca2b04f9d8998fd20744d160931a2a5dab71d2a25582448a372eab (by decide +kernel))
    (s 123 (k 7 8 14 0x23247b391e9982ed6142ba560aaddab12b388f12a8389526019527421c288790dab7ad1516c74aaaaba387638aed74f6de16cb11c2971abbbe1292d7f1ed922d40f3f38d02dac3356e6439b3ddb264f46ca95d8c87c95af64bc7e5824bf732d14af4561a29f740bcd14aff561b1763872945aa6d5e0ad44b24d113bc558c9255a76ac868598d33c786eadcc89924caf575cc93439ae338ab7ae6798a695b96ca54a132d5b2b575533e52359b3e48de97ca60b6198eab (by decide +kernel))
    (k 7 9 14 0x7512e37fa81f15aff188df2bddaa284506159cbecf09a05b8dd227b3ed40b5aec6eb47e9e728bacf0647f3866c88e09ebf4feac7d1093fcfb1010c1b8c6bc50e3961c3b552fa1ce8b77f1225f83656190ec663ac8640fe0474a1350f97b9c6b31baba9176a63c5f251dd2e9c3857b2d06ab0b9785741f03188ec6391aa5c3bd68b1e8943d8c46492bcca1bab7c46a6b65cacc685baa1466001f0ef5a240f8704b164b0325b188d12c4d56cfe91be3363cad0e0d9d2fe1e272f42cc6b4dcb6c91d970ed485b668e598a01d0912077c8f06f5e287a0073a50ca87e0e935c21a87cdf8303a66c9ead2646291181e06246ad6b1503a275a855a99a1896591bc6682c8c0621950bc1b96f926fc8df18d5f77c8d5f76220d4e6b65835daa7052e6c323c26ddc68dfc7e1687122525e3ef9af3d54b1bd69a166382f54946b652ac7307a8d94c9978f321e6874c9a4e9b2aac1ccb41e1620d209d5251ae0bbe64b078f35196daae8952dabd138e52450a37d164b8799684b5ca41b8de97c2837f4e1e65a12d739c3d94dba8e0b6198e556a0fa4b8f4ad7040332f4825ceb46395350147ad705f8f9337e1ee7a49d30f10b592997490a78149377190d0b6aeab (by decide +kernel)))))))))
    (s 116 (s 101 (k 7 8 14 0x7499e8733ee40e7505ee48bade8ae590c4fde39d1ba58fd104e5b8d5792a782d682b338d7cb2aec624afd5d804c17325585365fbe059eb494cab789212e788dd48baae8cc6dcc2b1cbe44ee5e2b4e525ae4f8aa23949f1282b31a0cb3278ad02ee5e65efc2c16cf0aef423019242fc64b7bf1c6878b8c28c643b1c3a2ef03c149f89249255e80acc6e933a217d8dc6f9e5766a962c0fbbc0f2b746592e287a50185256ca04ec6e595341aa745b8dec68b5cacf15a1c1472a7919dfc3253a11ca926bb99e86695380da3d8e4b21c73 (by decide +kernel))
    (s 118 (k 7 9 15 0x6a543cd9e47878e3485dad9c466324a1f0733e151e35dfa88e0a678d216632cc17434c986a3ca1f4903b5fb5cafd704eb2ca55678af468bc7b0d567a660e5b78657b548ceb55e1676c88d66ed7c0e327942d19560311ad7ea0dcef053bc1b951e786693bc072315b5f96549aed9553f465cd1b3b548c868b5e69318e7ef3abe68a6746c6d45ccf28b572342fd5afdc9d7ea859644914c69dc7224f3499bd76311b0cd2798ad0e7980793af3d1439c8c73678af8649a3b2d8919e62b3ce77c66496668b44f1cd1d28a907b2f144a47e91283a2a8ec457e580d18ae9dd5345d12072e715d9c465b56f2be944b838299e631cc1d17cf41c344ad7d76342dcb2cd1cf6c678eb595707c52a1d106bb35c9d207ebb4c59952c5182162582d9e075c81e2b2db67c579e1c21a8ed47317b9e740301af4c0876ba723a170a7745ead112c476395b8a5715e32c46055820713ad6d5c972b4b00af4c8968a8463618a60e57ee4c9084b30e58b3 (by decide +kernel))
    (s 99 (k 7 7 11 0x46042426fd68aa333cb683744d1db9b033f72ea4dd82510c89a0cc79973fa5cb039d4179903c0f9973e65cb842f31996442a6e973d840c4bb712c958e54e90ace6e8cc689e0b9f512d8b14c0c060a1dd2fdd8b33ae64f0332d0b (by decide +kernel))
    (s 120 (k 7 8 15 0x36699340781ce9172023bd8b83c06c1ee5098f73056784d72e10af0b8e4a09f2edd52a7b16e58160384b9e00819654f9455cb03e72041532f459a6c31f1862fd2883ca9ca7aa47b9d1824cf290282e8735b8c969579bdce541340fd1826972e47c3157bdd48b5555cacbb8a68f358cdd1a2c96e58a4b937b9d54bbcd01ee5c171915bd7816e795301a2d73caa2d73b33b270ae280abdeab17917258165bd52e2b2373c16431ad54f8c42a14def4531e2b92e7252a3dc2695303388f47c345aaaea1411bd74ae580dd685713bde6a14603dc56a28531198c8763 (by decide +kernel))
    (s 122 (k 7 7 12 0x8a64d7b1e944b72895ec34688968f72af722585704a354b1e018e0956e1df40576334d9eedf14070bb700658242f0ae65636adc6e9b389d5556c6808b90f4e09b2e093a70962d4e4a75c958b32c123dcf2232261598f1b39254eea87b1c8f26b9d156f0cf1326096af23a5b381f2b2ae944f312bc70163d1ee7af13d4e8a379299663c52a94064b44b74d17630adcb (by decide +kernel))
    (s 94 (k 7 9 14 0x7abb3d406b9227c7a507cb7a41a073293b96b9c53bccf62c020d03c439e1378f25e215ad655c0c72edc56c17adc53e705d860374fdee9f3dd9c315a0362d36fab9f05cfbb9711ae7f96031c997caf44381897493ee9dc56bf01e273cd76aa746f5fe58bf349ead38a47cc182ec44191305fbdf217d922499bd67378fa7725afd6c35820c898d6cba77ca7375b2756ae4cc49eb2da7dd821c8990c122e8774bf762c730332cc6392bc49ef13a227bde8b87a4de045c46b58578b291f478ad72582fd207a1245b2016a2582f7343e72b7ac19ee48bf0fc8a9f7e1f5dce46e92bc4a0ee9e1ad639019588dcb048324cbad40c57f24cd52428ba93461414d76e4dc49176a7a35ae1fe49bbde39767de44c6b31d8e10bff2ecc525b7efe53ad6be521fa89d6fb1c0c14d3350087cb8fd18ec614e93a73a03cb2f788c19be03de59c210b5857040b2580dab (by decide +kernel))
    (k 7 9 16 0x2301b2b9e3913156ee65c2935882b33c12da0dfcb23ee4cb2268331ae4cec48172033a82c73ca0383acd7a5a63c4995ff95bf123df4ee5ae712d5f156bd1a2b9e0a9e35feb418239aae7354b51ccfeb4f735abe9dcbe1b8dd5ab9cd72605a721bacde6a3dc54a9c987359ba315e01df73a31cc1cd2a3c2feb09a5faeb84dd3df3ea45a1b961598c6bc7f25dc89a0cf04824ab12615b2916ea4c12126e4af1180d13cbb890925ddf3a3118578f5e0c22e3259c2d144f453a62c282392deb551bc48a8eb911664b2485e24cb245dd21cd8f048722f220a6a3428af127ac46b5aa8578bdd5ef938215dc68f870aeaf580e14896a45c39b1f0b67c643985364e504d06624f588dcb65620622ad649d3b968a7c5cb1eb4c35cdcdb0c734798e587a3e1b8c724df405774ad256092650027eae962fd74e14d07f9d3ee48bad7c3118257295a9d568f7ad725cd065aa9136504956dce77a2566945cd72bcd5489b67ef4ad1b731c9f17295a0c120921dd6469798e6e895a3d5b291ac89f0c2b35fee73419e9ce6e9e83a42b1190cc763 (by decide +kernel))))))))
    (s 101 (s 118 (k 7 8 10 0x1a9af0d1699e2b1ca9eabd54bc36bb78acc6bb719bc5a1d0bd5665a2d45b8cf9478b9466b92a715aac2539b106d4eec702fb5ca8efc153beb34188ec66953d824adee59963e65cb91f0c7307d512c10270bac960e0ede8009d8c467596d3536e498ac418f326b658833caea977bae0ba1cad9c54b988d552f77d1cc416c339a6dc113e0a299ac508d1926094e4924f9f07ce61cb180d13eeba1c9643 (by decide +kernel))
    (s 120 (k 7 8 14 0xa82c9607ae68f0582e82293f7205e49cb2a78b1c18bc0924cdc2683256cd26ed40e3275d09a93f4b1c39bd709da0ee0bd60f1d5419c121372d6999529577c991a516e1ecb05a2331f8c87eb07c658ee5c700f7ad33af97952b0222b6df664414c5613cb0302f960e047af6b1579aa515e83d727d2bdee527a56b9158cc1deb7292c0980f97c0ab778014f95b689c29bd66a0b42998c8763 (by decide +kernel))
    (k 7 9 14 0xb933c2a91d92bc3426e71573f92635ca130ac72a0140bae68625eaa1e860c7395e0f476502684c06caa773bd328341fba9fc66321a3475bd46e40f7a12e11eebdd050c19d7397a03a17c48b91dd26598e090ec992ea47085d7297ad0931c8e48bfbcc72a87fc99d47058d755c2882cc2b979e00e0b45ef5a5a7795a28f7207ae480882fd7d4eb5a625aaaaf56240a27ad64b42f02397aa47844889e2142c8d68cd92c37222d927dd13ac0fc503ad3557c89dc990d9e6e5d596415005711d2a5e0a04c060b42b90c19c2c964b33dc87301896f5d8d728154db85754379aba42baa32d7297e9c26c52036617d8c924c39b00d9e24404de6eac53f09d7346490ac8663950bea86f32050209f5497c8cb89e078ed2002615d8cd2379a6abd51107bf321bc5e011cff108e064b6001301a1392e14c80ec7c22781828136fa54bc08037c81c86a924f824a314e4b0e7a1162442988c2bb1d2895290d00a36984352d13262f06f925f190d0ae35f5d2b779a15e3404c858dc74a25d9256201a2c79978321a4b24c95a9d2a1e962fd3d2c8c06e9fc926f005695b26df7376a49013b1b974a4a0752d181e1eab8563f952b4523dcf19e1852d31bc3245dab8910c95db937489c2bcd88cb5570210e43573a1c3734015924876331953 (by decide +kernel))))
    (s 118 (s 100 (k 7 8 14 0xa8ad1331b42eb63d51d704eb896836ef4e5e53bf84aef305fcf14edfc51463633e5dd7859d311de6898f17798ad06937cee5075593b0d7355a8cb6e374a0e6077b52865d2bfcbb0720c6ef038ac1f3e1e8701eaa973aeab9dca8ebb0f0f1ca8d576f1fca5c73f7e339a20eabd54e09e397ee0bf712ce9ca9edfae558efccf6c0d062cccbfc8f1728ce2f4392f2b1c0709822361bdac9519a3caccc9469c5709dbf800bac4763d59bc4f59ae19d6ab27c72f8603193865dbc9dcb5aaae8b55f38918ec41cfde67c568711a87a211aaa1e4a89576ffa8381253e35192dfcc0d0e3943f8ccbaad268924d51ede4b49bca56a3f18275eeb14c50ae1e75eeb1180dab (by decide +kernel))
    (s 99 (k 7 8 15 0x13bfd40e634eb119a54bb9726950e8cfd50f85ca5189c04cbb29075ad63347385951298a5cf2dbfc43fa558678a6b99d6b5957034c8f78a040e8b41faccbac9d6c5a35dcef32a561b8d325bdcb34c9dca964eb5a5381896aa37fe4cb253bfce892a25d180d4b44132cb280c86b62c7307a521c6f2525f180cc69a452b5a0ceb45a8ad20c5243dca67fbc9d6b3accb81e0e73c92ad03dd8f39c2d0eaa54c6b54ade3c638e632bcceba282b5c041e17193ae25b2e9e113d2995332d268e58e83e3ca50e3582fde27a032d0b31aae1d86d61e9370f1da1c6255a2170534cdd9896ab44a6301180c105c8eb89665b2a274446b02fb932d86892be1237b33ca46e592499eb2383c92e5a533aeeb (by decide +kernel))
    (s 120 (k 7 9 16 0x136b5e19924bcf929518d65984d824f9ee7d64ebc1e94ceb91f2a5e7c9576f44a31bf954f638af86b913c569de4972d966f92cb365f82e86791580d57fb1582d8764d92ac3aa5cbf56ce16c3356ce5078758b6c14ab0e4972c337bf6bcebe1e8370f51b0c8f6591273d598eda0046a838d0a80d6af0f61c172354e9f0e934af13dcb8ac06634c6f8f0f15b8c0669b64e87c666ecc56f1e2ad447f54ab391f9607550272817dac14efc36ca7213273e603b18af9e049bc56cd7600e9e4be1aa5879e4fd9163019d6239583c552be1e039c9960b479232c3c4875cadaa7311a958668b6ce31b324ccdb2c752649a3a53019a996ecc12ef658788158a0ac9ce9e1e2a61472a235506af6d9c3c3b987e77fbee78d9f8b97c2f1326a76662d374aaac76acebe1f29638387d0cd26351f281ecc453188f0982a5d28643b64bc3cebf1a3e5d14bccbc3e566a8a09460cdea5d2949f266524758d7abeb278774a273d552f876bcf989eaa0146d9c39f7118eda3a2c9675d8c86036fba9db207119a6cfe3c3ae0b6094787c24ca29e34b056ca581d2a20360bf1b5785c8ca9860370ec14ee5d2a5e011c3deb6383394bc0e238a68b1cab92eab (by decide +kernel))
    (s 121 (k 7 8 12 0x89d7c3e97eff1cb4772d068891cf2a76aab444362f6ab93ae5401a296df190c19a8cb2eca583a16b96601d08d68ec421d974b7dc816519a64ef12707a523a8e46b93e21f074454e9c3a7e572dd9a8e2b12d157255c6b328bd566fe253e9cd26b65f8c8708f7a3a1d94ebacd41e17aa4712d0b31ae47260d9fe47ba1d1d6e34a3f503903ae8759457a93f54c64312d148e4993ca8de97f1c92038adcb2a763 (by decide +kernel))
    (s 122 (k 7 8 13 0x15335ece4953b1304d9e644744aad10d664abc0858e2b258bece23318274e241beb3598ad06a9ea65d1f801aa40ea9b188ce6aad6af1235e33590796ae6c8af471903a2c5f631190e33d5b7d2fd74a07f8eb267904bc0453a5c6064b54723c4abaaf067943b64cfaad8833c0964e4345b388f193e1cd4c9abaad2b6ca9fce0dc5255de7ce230603619e43384f825f8d9f001f2bc496977460966b4b078ca8eabc1c8cf6c2647895007cacab451b8fa9fcf0e188af46e5aad9f161b945746548655b2aa5bb90c9261cb8bcc6c64c76711e8e4b (by decide +kernel))
    (s 123 (k 7 8 16 0x1562b9ed8572039ae8699f3b91d2d6bb4c979ae03c35acab83ce61defd4c40b3a08df1a2e37f276603471f19d6081d8bd503a5e54b92efd4079be86b903991d2d70312cb6a3178a87721ae56faac19c2c402f2ddcc6f0d6b2ae3207456259f15e7a2f8b3d84107321896a33da498a53e8c8ecba724e9f8e55a2b1c68c979e2b7c0d0b31ae633c32cc3724d963973c4f8ac060a2a9c3bd0c868a5f0f5e88964a65cc7a301bd5431546e8c1d8096616b1182f043e3aa2590d0bb192da7e6f450b350efe2ab63c261be2889ecf77b60eedc8695c538408021ba643b9932acd7a6c0c8ea401a20c9964170977b3561a5de0ec0075b5420d01ea92d961c42c879cd1b6735d0cd387d5fe74caaa8d81d8c46889ceb5adab (by decide +kernel))
    (s 95 (k 7 8 12 0x1330a119301b0d1742e47080d519d214d7aa246211fd48e648598d320bd9eee01410e6bf3a64eb82c5257ea954337d0cc70d1eb32382cd4c6cde544b23539b31155e0ef2a7bc8292c1c699966b04feb54c9c0e2933d0b05a8dcc6a9e0f2661755f8ef3270542c0e292bc0e237c76311aa60f2703d27ca4e4bab6592e3791c1ccb0501a17aa233ad6b3cb97c27de837c70972e75828114bcd16463f02524cf3a565902723018adafc46f8526bb4b9ca609b79e54e1ccd337f266f4af0bf8e4643f5b3954a4ab048c53347bce853635ac460a679a492b563a4cf0d3494e68cceb24ad197e3f5c3c63f69a6f3cc0c06859acde4c8652a3324af54068b120b550e6951cf394c1706789b743e0e468957e932c406b5d56c3 (by decide +kernel))
    (s 127 (k 7 8 13 0xb38783cd6c2378ad0e79123cf9e2515924f275f9e794eea0ef11f9e5b987391f0c06a9c7b8aab70282939d69b4d6059689b254c8c56c576312c060b8703d660f0912f01d6f34562be0a269dc9205f6b254660a4aedd3944d1207a22e715d8c46334069563993b05192d2d2df301a3cd46230755a34a8a978325e3cd28da5ee735232cd2929d48dc6a0e19578115e19096b5c0d13a296866315a27caa011d8d0b (by decide +kernel))
    (k 7 9 15 0x355884f8cb3713d47c9e3d4f6791e140a06f8ae14ee85e1f0d9e6b158976a87daa0b188cc69913e151a2a2897aaa7a2cbbea95f62cb10473cfde3dd0ecba7c2c46a8968598cb395e151a64ef12cc417434c9f7814a87422ac9347f3aa8a4cb8180d5190c12a7a06b15a7c2c8f2942e1b388cc65912003512558a74056cb1553c8c864924d6647073ad0b82c96957699f7cc068f351d28f10f4baa67df31e28cd9ea954011d5783bca14a8d699aa32ef25b6c6d779fad4f04ef321335561bbca9e09f8eb2a913e2bd18281d084f300a2b501568c5e25aad8bcc76311b2a952b8de055e01281ca448930701a3e932e0e85d96992bf8f42b28de0e65dad2d84cff3dce09ae060b94c33f5a0e476b004856950958c4675ad6893bd12778332ce812cb289f3d47601b9520dfbf9303c19e7864a7795608392e1ea335849d76301c8c56d7fd9b1d9a39918b16ce97c1d40d49ca96740965ce94d340c9462b639190e5277e1cc52a961e97efa5f198cd3aaa9a3fa4cb3ad6b8192d8ef98ac1c4f4531a289f632e74a54b7c141ec48d0bf5038f7459ae0412c970679d3ad18c46034a87387d2e1f04c3854a32da3c4380d5188c1d56c3 (by decide +kernel))))))))))
    (s 120 (s 100 (k 7 8 14 0x3cde6aba50906fb08ccfbeac1e3b52fbaf17d519d1aa82c6b05c3bab0c0f633af85aade5ab72f293a60715ba76be8bf3aab1e49f2a79f2122b4298170971ed7abca9cc126e74f860a8aa5a500ec62315a27a3c079c26b973e39d15ce7ce1bac100e9295c598d75975e1804546e8ae33023b19162a9415aa4e286f9bdcf4902fe28f11b63118ad8bc1d399c08e39514b8c52e5e325c64ebe1e44c3b1ce4ce2b5c6e545f0fb387c5868a27c71b268cc544e559a46b84c37d0c371e271c2ec3e0e1411d7da6a9e581e2c34e6f5c6452d5d48198664f420b72f95280837a5301ad3 (by decide +kernel))
    (s 98 (k 7 8 15 0x1ca0dc6f3db27c2b3745b278331bf4663dcc3754993a3e14d39787351b8d1af7275b96a33a8c569d7e6819dab0260ca8119bc115384c8fd317c64abb031e8cd2ade86941ae6b71c25ef3023e545a63901374e67718ad3ae6a0ce2b05620e6e71dadeb04a8173c49a34a18ec7899cd30dd76c5395a55a2d33e8dc6792ae67d3b96cb4971a53a2d7302cf84a2b97094a635e335e498f046b7acebe1829a5822d86e0472d2889638ab9694dac399a68f4934b93027aa2a05c19c24a98ac16e58aa531ae1335c56c177e78957ce82b4ebe1e2455ce272ad55af916a0ddc6a911b0fa99a4f86912f6b14f2e1eccf95268130670435bd603 (by decide +kernel))
    (s 122 (k 7 8 14 0x85af03aaa9ed563226cd290e18ad52796c80f4623a5ebe96298b3c192d4be1d191497591a8c8df35aa468078b17f670f32d15ab21a288d62ce1840767a2d7e9c0b11a240b9931f4acbe5e9646ccf13c765b19507301b0c268573c8171944f9f404c6b6db45c186fe38a68ed7855981fa322f140b8dff441454d4618a4f2a29b281791c16e3353e0decbc316024870a37b9f1486ca2cf07252970c3a5b3e888e559aef732037021bc568dee3113784da2e1b2b57e54add5bb8dfe28b21e8cc71903f001e1714062cd2f8cd37a563d546b16795c259b81ff4eaa30539dd233871bdd4cbbe76aeacdc0b9900fab91dcd56f47f0c4ab786f0991d28132b01956091bc2699c6f9bdc7caa7912a4cf45f2d8f86ca64ca3354f2a8ae4b01e8dcb (by decide +kernel))
    (s 90 (k 7 8 12 0xaca4d5383e3c2e574e97825cec24809bad9e558b642b499bd68b4585315a09f1812001f097af6b118a4ebb29d6f79652bc264e77b96ea8dc8b02d73a049eaa775187f282e7d1a508b318a6558725593125a311f0cc69d70eec72259ac75592deb851bd29925d51be9f062a5dc4f84c9f2b41d6e5be51b916ab0b65c2c572581713456460bcb5dbc1b5a6d62e153814c0f54f97c50aee4e12e791bd62301be5af5563c9091d76856eb3abc102988deb057bc4894e15afc64bf3f0dbd146fca9cc8bd5af3e614e164f1ac0b55553afe139a8c3d16808cd72b8d36d523e05322cc643 (by decide +kernel))
    (k 7 9 15 0xb4e5e652b2b5545b53661b8ed4ad5545aa974abcda7d5996ed55ab15ce29355332e7eb476a23c26ab9ac068a3d4def3ac1038ed12ed4e382033ad8b82e172ed415cb2c5d9e592cd911b954001a6daed800f44436b2c966cb6edd5365b1609239d0f8ede16cb0a605baab709a424f4adb32331a042aeab555067d14d55fc1558ea7c5bcd9fc99aa4e9d29d38947858265c123df9499e8c324df15cbb55174311ba827460913d0d284590cc70b87bcb0dd5ca1bae52b8a6135cee52305039003cc50cb22a037595a190d29c17e38ce1df2e5be5cfaaef264d5d280107f0be515b8346cb4941f6a3372ceb1db642dd7209aa68d9bc56f93eee322ef2d426e3b49bbde95e1e0960941572ea946ea471661d85a8a8b372cebb4b9e13632ccd2982cddc795f088b127796ae953b69fed5ef2f5ec4ad79da5aba51973b58e3b4392565ef274d2ff4d1785a8d16abe00413a3a0e37504b9f466b17a53e184d8a219cd4ae2cc8b31a207d51875c5739d322e5379c1bad73a1790e31e82530f31a8f0681e895e5735cd2789e12981344b779007bd50ceb82c6b (by decide +kernel))))))
    (s 121 (s 100 (k 7 7 12 0x1b964b972922167693522b276962f49ae695abb12d21c15462cc19b2e1e47ae50e24ec70a7923d06ca75fc61e2415b2aae1111b7f1d5639c3c4bce679cd5a1cd0d15abfa56b22c6b166635c8a8b353fe540b722cd7cf07aa1a01de68b82d72f7c25efb1c2cdf5943d8eb3099ae8b71a2f84a61a04ec564cf45857e95c916b982c6f01ad3 (by decide +kernel))
    (s 90 (k 7 8 13 0x494c964d9d29d712c2b724ce1e87dc81e75d6569aab26478784d3e2d3eac9682d705bfcebc7287fd78583344fbae40e5966703e521ae50f4ae044c4b7ae11ad3a64814fe9f74ba77a1e6cbc3eff095aa877cdb67a0c2f35e6fa72522e6b85f8c86846ce5287d0dd3aa43b542c4b31924cf7422eb922e24c00add3cf593ac8767e29278e40c715e2c33cd17ab1271b29664f22016245a05645a291e133c5f8ae322e12ea837539a959cd22e97c8f860b4a3580dcb450398da2f1569e2d2ae739a57453cd970f8adef9ceaf15d2e0019625aad1eb440aba38640c615953 (by decide +kernel))
    (k 7 9 15 0x1794bc8fa516e87b491624c6f7ce2d9e47f9ed28301ae6823089ef438d7058aa373ee7b66ad235ea65ad68342d46da55bb9e6c22e948824e969646c4ca9a291eb34d8137468ae30aed267c268b62655c556f80b922749a3ade2cef242897379818e457cb16635c160360f51aa35c62472d148b86ebd66460971b132a6eb44016983351a648fe7753eee7a1e438699461001d2a2d3e6993e71c499118bf53be0f4510bdc8cb2a64b48e74ac9f3840fa55be4aabb13159282cb699e24ceb42e07b99485e65957dcad3518966ab922ca88b66fe039fad152f552a6e5c57391ce9d47aa6cc86a9c8854c2bf49b70536ea72a0731cfd60b56f23fc755a29308ffa1541b5705b0fa9e8e0addc8b5ac598de6b87952af848b31bed2e5996b91bf548f2a1138ae3d27af36e434484412dd2e91ad958b456efc14654c2b45a1dc6f853ee94bc51e3aae8bf4fae1e3587016ca6970f72635f241bf31d2e4ca9e8ce693782439cd1ac59aaf2687242fbfdc29b09343b4df73e5a9587aa91654c274909ba36af0b616c0d2b3582d542faa5eea28b1e72985525165a2b571670b55933f190ef2e912f556bc0f51ee87f5fa5a7439ce1635997aa1f0f1205b878968c93e321a1663 (by decide +kernel))))
    (s 122 (s 124 (k 7 8 15 0xf481e5265f28afa2d12a7a3caf31a2092adabec99f2b37a50d6d955c2fd5ed78b85dc19ff5b28f76ae009681e95f8d952f002cd1207c6d26ce95cb81769aa0934ae2992d4bf181a8debd472365704309e7444655e0e972ad387b4d50dbe1e29e2a31c1c8d2b14bf2d235a82ab48f783da54783d51ae54d580d87aa078893a255aa837900912302ad47694bed29780cae969606a372947237c825c655e0dcb1481e952f014b45eae1e65e8f2ad474a97aa90d54bccbd501c0d185a2d47836533e18606a2cba50c8d71ad2b65748f7f1ea9974a51d166389a074507096af678086e6a07852e0728b9ac3207ca8d0d9a57e36ac2b (by decide +kernel))
    (s 127 (k 7 9 13 0x54db4a8b4e0f144f634ae136703baaae0c59e56a340f114ad5e0e259283773a27af12d468983d0ea766fe91e21d199a913c1a2081e649cee9090173baba541d8e47caddcb9735c609308a951eace198244e64c1381abc8c954f7e1e40981f2b2ac106e04671be96e1c1b9e52f8ad062b46f33cdf2a79c3fd7948371ba48681f15aa5c667c499e8b01b8a638bc1257b8ec7c3356541aa9964954c572580fd6c51572ba512d972fc1aa9932e5663167a3a5e525f3cc9c8819ed33e960625d6494cbc8d055ee4cbaf12d47498ca5687654380e8ad2f9708332f066ac7cedea4acd5698def926fdf74e2a629068a2cccba56af4afced5474598f124fa5f448b22e85fb01b4a8cc0689e5dc89bce32546798ba69cc93078482b3069dce464993c0e95f5719cee978041d8c2b (by decide +kernel))
    (s 130 (k 7 9 16 0x748b22f7506ec3d573ba7eff0e741c28f7219a8df0c63d952b1678392c4cbb9ecf43f004ba5c9e3828f326432ad9426a0dce7922e2365166ab741bd56b772268765a56ae37a0dc621941bb0dc27337c9171190e95546b1666a37811a8decaddc89a0d959506e3106a378b3351bd012ff35516604208639bde6e35480a2fb4916cab4e1866b165a72b51da50e65c355dc428f710838503c6b226ebc0583790d61b2af7d551bab574aca52c89e0ee186abd2a0c8990d6221aa3b63a486f33fa52ed34ff92567cb70635ef3f26cb0a83104a134cba51ee8704b13c644c866a47b3e146b166e4cd46f40d9baeb36cf41b8c96ce230cb2b8c7bb573ca5e24b368b366aa252590e94268d62ccc9e8e17ee4a3599f4a5781529299e35d1362d969539c267b5365bee1433d8bb2cf34425b9cc96e77a5a264b73bd9f59db3a57e679c2ee9b2e04a4c339ce76815131ae334b7cdd237d936c853b2d2b74ee48764599966bc0815f6312e122e3dfce8b4ae91e7e31ae958b753669c08445521e3519aa563a1b9aaf0ec7aa6791daba2f10ef67a2277c6ce57e28d715a29b2eba70f2aad535f0ead46b4c2b (by decide +kernel))
    (k 7 9 14 0x1190af1901b5e44a98a03b640fa711ca7c2ed6af14d1be5afd388c870a26f98adae7568a91952ba5cae29a26515d972bd18b3c1da644664b831af44e0f464344e55b0e96960627da4cf04995f762e522de0783449325f1d05fbbe6899fb932de6e962550a6e932ef9a7345befb400cfc2d148bb1aab1fe96691d82a5558784fc72956f1436027b3445cd82930e620c6b57fcf372e6c346d58568b048a459e7af4bdf2076bf462319a44075a4f0a84acebb709e755054987310a9d1b5615c9709dbd9679a250e65d2ab0af63c4bd51ee8aadea9da48f05ad06f84cb440f450e35e9d4b46b265fe48f439299635b1783dcd7297468b3415a242b90d1ac8be9ac744e722bda50f3dd892382c19ee496d16b44568c3e4e1f47ad0cb82487f24d18565590d02ec799096890afd916f07d146729698d70a24599978351b2a97fbd968b5499e8331ba7019cd21c262b8774502c474a340dd10219e4347990d8acab61be4333c1ad126de2be802c8b21bab47ad0af326037561dacaa19ca7cf0873326acc86ede550dc86993526436d7ab21a55e8c2bb1c3d9ecc335678ab7c55b9932af57a8b6bedf1957aa4786eacc1f3f56a91d59cd615ead27eb5268f97321ab1e092014ecb6495e1cc86d9e1f19e40605928025fad1a2ce690ccbd1b56e3 (by decide +kernel)))))
    (s 123 (s 100 (k 7 7 11 0x5e5154bbc9f323c940e4902d9207917634572aa7cad77923fc60745457adc9f3e7b9e0927f86b5d8c468b88136bcca97c70a35e2490aec663bcc3765a3cd6b40782e542fd50bc40176ae557317f0c103c8f3015a0d73d6f838101472c3e188ec74964e8c72e5a2bdee40ad6237c8dec317adc88b1c89e0b01ad3 (by decide +kernel))
    (s 98 (k 7 8 14 0xbb7d17460cdeac66f5ed5893101b382076ac8b6cb650b82f7259a39654b95659b5f8970345b3c0f8bb477c56b361255890568a2788ec6c913be50b6856e8c1418242301a281d142b4511d8dab7acf277b1e2f24856c93bd89c10cdb0d7a6419a2f7a11de2588d6b2485e27b3be54f6386044cb26ce64c9217a5669a0244911ad70372f1389e6737b945e140a17e2178136ac15a13ae62f4513bd615d8d520b17495a81ae60e35a1663 (by decide +kernel))
    (k 7 9 16 0x17923caa0feb5474d78e5d2078971348f5aaa6afc623a5456be174e44d53a7c3ccb41d269355811af05a830fabccb9c924c99ab559fa39489e3dc2b21f8f72c0942fd5aad80f3bcaf733d92c9d1a0c721dd93a351e16443598e32390ee393af0b8c81d148649a3e10e5db9d6158168a4745949d64409a8cc92c30ac0f22e52e5d882897d0853dac785089ab70add3a5e82b7b5be757a324a5f409215be5cbbe4c9e8deb15b6e078511b8285fc08982f946eacdabf5066a358e4412d6bb54be81278193d7af4ac2b74f001a0c1281ad6e588f5448897315f1dd265fcfaaa7b3d5315e8c8639f3e1eb9e1ea433aed425856f91cdbdfd50e4af790cc9ba56b09b14f5b34898562331d8ef28dc8bce07253afd6c80f54358e6af518918a4e1fe73a01b87f9eafbcab7e3de846035bdab82ed4ef13cb2a5def72a39670f5cf1c008d6b1c96589ca6ab2ae95c8c90faab02b9ae970f62e20ef5ac4b81a2c060278288d17af54b9eadd3989e49ebc2f5a119f31c89d1586831a1c89efdc170f41997aa492befb9262bd1ea89e15c02198c06e1f6a25ba56f64b9e64649f102d703e09348bab7d08af590c47aab9818287e1eab5739bc3d390cc76394bdec7c70faac0faab7e1e24fce52f7d54de134d277e16b581e547385a1d9387adef4759962ab789ec7038c89e93a1eb39a87c21569cc754436ad0b (by decide +kernel))))
    (s 124 (k 7 9 14 0x5a4ceb9a3d4e84d06cd01bc1c32542906eb5b5644f522f554bde55b2e70a0cc32b53581d09b2419fcebc10a5afac1691c8bad08cc6b914b9ff7e0cc65e39fbdaba4ad35ee40382d060b392af4fa68b5adab8503b65c9658545a1305b8016f650895b0e7381843704e06064cab75400b58e2cf0f33d55aa15af9bf877326516b58e54e091e6396c8f00945e161598c970e8441ae10f87948518c872b7dcdba31555badf85a9e8b84d121097061b587d99a406a0335a2d6b25eccdfc9e4e134ad694615b5705f8c32c9b4da719a93a491ee3426b34aa526783353acd539b1723dd0f1445e0d730a2cd09893b4adf82d2c7c03cd4ecb47bc9dcfc3a0e0b64a1d547bd25c81cc152859a8ed2a761aa57baaa1333c73f7a0c7307b25c98771cfd60b07b1ca829f6d8fca98e0dfb3340c82d6b166a3c2d57d335e1d87deabe3e483716fe9eeeaa2dc99f8d6b22cc6358a60856a093b962b57267a0d6b1481f1328a5acab850e892bd694b1cc121c440f06e976fc71c9d3a5fbc72c7f1a0f0f854f26eb42331ea9d30f94c02a94ad623d53a61e0b5690665ca7b3802aa8d4c53e726704436ad0b (by decide +kernel))
    (s 100 (k 7 7 13 0xaa9c8948ec35c3c89cfc3955afe1c82ba4fa7096b72a3834765b37d1c79a6dc2cc6a775a3ade458b3f55ae6b47f3d266949caf2712a181169c0e12b5c6b5cad72df90e21a0cc0b8e5ca86c301d27ce17e225e6f0270ab7f9e0f0be710c301b5629106ab4d5541702f3273953b1f89912f5c85ea35a624e8b (by decide +kernel))
    (k 7 9 14 0x522ac35dadcc479d777ac523790d9af8d0f14180d3243786435000e16cf90359d6b5965e906204e4e4ab5a0dc73990d0a60721a37bde85d0dcb058f21a14c545b8d6f92ce539d56d016635ad6cb654772d4709de2cb4d1d8609666b813b343818566a5c35cbd8641c60a07a3a6d5a41c2b7ac14ef05ae60a04fd50a862b070adcb12cb22dc928c0acb28dd5bcd3ae264ef12b4a9761d0c12a714d771268943e15a50e3dc8b1ae5217a90b347c8d4997b2bcc52835190dc64aca778b71e769b9fd73758a76975423ad0f23b4c275a97703dc2b7ad3300b217aa8b31ad555934d3233558e4d33233bc164e942cd065916ebcb4a0e0f27251bc5ba575cd6b4ca372ccde178b17b8f319b27bee0a75d73b4ade145983a64ef1ae9237c1d423391a64468359a15d091b90db4fe2a12331ad1237893a1b978324b2a9c5be0c32fdfce47dcf9f8f42df6f672894170b1ad462cd864346f413924ab732f34a3219248e85a25ef438de0ae4798385cdfd90a0235cde4361afdc48c32b518b3a1fe7c39c153aaaadd30561a9f0b6563a9f2b1664350b5af578f7516e37a8ed243540f7f38b2f9870d9e29b211efe75da4716785d0d3225856638678f9450b466abe75a05e45eac3756f0920adccb9a964c9b0c48735d0cd482b79bc2b07143c8f65c345c8dc7096707277593837139d50e920783893143c8615bd6b360b9ae1323f9e1f39b701a6dee9cde941598eb3f7f80bc86b9709b87b23269327b4db140dd587e3f4c1d808c078d97125163350f50994cf9e06996180ceb5adab (by decide +kernel)))))))))))))
    (s 106 (s 113 (s 102 (k 7 9 16 0x317039e16b8735fa43a13718d72aa78bc46963926ee0176b13aaf0ec629ebf12672b8351a678a6192487e49da6d9626e321a3398381ec08c8893a7d8fae146f051380f12a83d27cf859bd698625e9683b573d4d12b51198c0ef931a5eed4e0e42bb813ed7c0058d46e582c9c0688d4e6a40960f6a5dc42e646a301a10970c34cd32bcd898385325dc4b318acd2013829a88c950bd2cd64f8721b5705c2a1d400b0d4e755b551c8d5398fd415828d0981db3a5a2a715b00190a634ae1769abb188d11081a90b92e157380c310cd40950331a65d72a7d03e7ab035180ed40ea76a2bed5cf9be07a582c2b5ee75581f8c32037523d46432a6cac5ca9095018a38c957039042c1ae6280f0b54e4342319aa3846355e382d458a4ac8645d8e166f73d80084d29c65c125eb1cd9fd44b840fc188cd53224f59aa108dfbdd5476311b978b6d42e27c4d11a8ed54e27b1a2888d0b44112c86633513f5706a95398cd5cf87353190ca9bd3 (by decide +kernel))
    (s 117 (k 7 9 15 0x6b0c035badaf30ccd7a51786d13c7bb9c36c56f59e7d7d479c50967903f06234cd70d4d74b8ac120016a0e4f1519719650b7add54ef9d3e894f935137cd69c56199bc0e49d2d062372cb3272134f55c896ea0dc9221cf65e0d09ea558109acc15cff20a49c4105668324b1e77f1c956be96422b62643492c761b45a8ed581ab02e6435cad75cf5e816bb0d1c2e9689715eaa175af8dcb9608681f2b213b536896a73501da90e8b71c3899a4049e1905cdd712e3d16a3dcc04390cda036eba0e2d4603b5a2e9dd7227f1d4763078f51399ad1283d3c32a701905a62345111e3546aec5c71ce96830cd517bb5721c38b940c2da669ce2f4b5a68598c94691439568e1e8f1e2331d895c3cfbba917548d657abab8580d0684e14e1372574f9353d080dcdbcad811ad7ab2a2301dada89ccf6a4dbbe6ea1b4c7d5caf1e5509a73a2d47559abaa9d12872ae322588cb3179662f2be0624c4cd515af17daa8f466bc7caa3dc66331a4b072ae102d1106309ac5c48e6f1c84f7460f36562515cd162b30e3c1953 (by decide +kernel))
    (s 100 (k 7 9 15 0x19413838727078f15eaa8659af723dc6f4192d8a22da87caf86e375cbcd68b74ed70b188e172bd59814e192ad7b12b45c562b2721b1490434ab255af83e3e56e3056b8aaaf031d8cf2a0d76b7515b9798f874588d12b5dceeb07150541a5749606480a37cc5e5ddd419ad311822724fa88d064971e7258388d47ea0cc114b4cc60372dc691706e879cc37f4f83673986fe9f06cf0bf511a1e72c71ef2b394188d4603052f23ccf6395f3ba632636b868d6a32e5a56eb35d26c57881cc6a3a2f13ee73506353986e6cf4e17391180d36b1dc9d2870664a604695e570aea9de8986c1c46df7f1ad6a36aeabb5a3ce6d5f7922d94c726ab1ef391180d06082273182607bd26eba011d5607c780299d16ab01d16a3f4b9d72ac7506623758cd3e721198c0e8bc7a2d6990dbcbf3a499d6bc0e89ab92c17d9d447cdee7f4b777581a1e4aab25abf2b95f391f57d8c1628d6ab01a53 (by decide +kernel))
    (s 98 (k 7 8 15 0x898bf8e840a0ae3427ad1257c6500960a07c188dd58fe3a2632c0aa06258106c4d320218adcc8949926dd7a063f8eea03cacc64931071530a365abcddc99a9c6fe5030543b9fc341b07055180e46d903d802e0c862b80c6b03182d5be8597400b56ff1906ad0b1c9274f208383ce4174bb5a2d47092a8dab11c178ac5e0b13c1ebb562f0455c1f5304a354e9ed58289e8f15baddca73035ca8c073963f8e8598e4b35d3c325b57bc9729d637cd6e335d3c472aa7cedcbe2f2c888bec995e893e634c5ea547cb37c0f862aeb0ddcfc198959592e060a2b6189cf1f28f6051efa96a9a188d5265e009e0b5180e55ce5fa55cf7cce88654eb28c4789d676bacb162a0ddcf822aea384abd9f09571ef5c71e0e19cdf3e5b6ee45cd0f31a53 (by decide +kernel))
    (s 121 (k 7 8 14 0xb6a1cb6953bc82d71408bac8cd5aeafd4977223a5cba3953066a34513ad144abb9c95999f3124ad41e34889b170b17917200211ef3444d24341acd8aceb8182929133bc8f44849e0b5c92b92ad82e848e2a32e32a6a312cb2418bacd55aa746677c16ca6acdcef01902a7679ac2c4dd254e2b44b1232ab59924d1e515371e0e15380424ca9284ca940454794f59c2a7b587ab9242ed99240f17d650b72cc64973d138324807db0087ca8598c17a849d7af1bdd449f0ce6ba89342f31ee4b69bb8ae6f926e3dc0a2b304322e56bbe75e57c647d5763 (by decide +kernel))
    (s 122 (k 7 8 14 0xe54396d1a00758a5cf8b96eabddd5065b64b2ae0689f722456a80a1a289d6c5c2a2e7ab343bab9f15c0c4b04b932b9c8b74d0c534751a07874bf3f812e9028a4a7644a2d4b1183375d2a293d1cd327119576aa4ea83222593aad11c16692bc89438cea447e7b872c4b5198d25839570c50802e334c92f19eacb28781b96a91ef141360ee3615063ceb9238c81e154e7590d1ee511e71595b8f06b963f4883a91e47f1de485e606971c8516a3dcc5e2b433e3c4f9eec8ce1c5b61962c46a30198f144f541982218667bede1922c8fe3349a7cf1a64a4306ea47aa22d470ae73adab (by decide +kernel))
    (s 123 (k 7 8 13 0x2d6d6499decb8a9e9780cd2759a70b48021ed66f3acab8183578cda2d2c60b6575d124d1469a9eeb8e8f87558335db07c9763d5e55a8e72f789cfbce506a952f8b97c779ac504b911f16a3bca28863d528f4b8553e254e03a2c950b31e2daa8d1e0959aba81d4b92fc0199855c7103c9352f14bd4fc3aad55cfda3027051547b9739d7c304eabe49b9811a560951d5645d8ef265ef247853bcf8ecf49f21af2a2725aaf8b04d5e45a8d33891e4de0aabd2dab (by decide +kernel))
    (s 124 (k 7 8 15 0x2b597e8429fc106ea872add2ea25c7baf38a45066943a30479e4b881e0b92ade296bd2e88694b5563bab97c3066e905798f7c55b9a479a0c11ef15956a3855bc96a3753ae7af3ae45c57632daadf53445b749f1609cad14699fa50a1609b11b9f5e795145e8cd48f6251ee394ca749f1e8b4ff138d38c916b5a3a94749f17d9ecd8ed1d27c354e56796645e45b0cc65b64b825a8550cd5ba931269d3cc88391c3a50a4df4f4e6d485854745e8e148e4de154f45b8e150787cb7781badf70a4d66b45c2f8a4a8e0f0a0c2a267a5ca46689d4b4513917635adab (by decide +kernel))
    (k 7 9 15 0x32b79e7070e4fa96cade6146e9d3d060f0e2b358be86aa86ad966b65418263345f41dfd7d8e32c712c26b13066386e3153cab76acf27971e0cf2cc3ee198198c476b22297b81f6705b45aa05bd3578a25e2baf319cd5ef5c2dabdc16fd6d584db3825abeadb3347b549fe7ced7c8c4b30e30556ff926ec473c8dd7478324c5733e299e2b70c321c2a9f4f2cb170c9170a45f4f8ad060a34add99590a6f943b1724e022e472a27d129c14bc8fb19e4f2ccfc8eb8af8749159184d1a8c9d6c7d8e3e56e344b2d518f048ce031c9114f95a9d4ed60bc37553913a2e5752c589e281a0c152b1514b73a232f2a7ce5606a3018268f0a97f0350198ec6232ccdf95c7d2470ef5a3a5809406931760468913a278e004e7cf528331a16e5b2b2d1eaf6ddd974899ea46a06897255a0a8373e47c324a1e800db8c3df8f5398fd3873bd459619f53670715324051928268675c8c0649f3e4e5902c164f83952e30c86d90555a43152bc4a8bd4d1c566b4041ab518280d46fc4a30188db6daa77405cdb29de141c8c4f1ce9ed788c33c731ac780ceb42e0b (by decide +kernel))))))))))
    (s 98 (s 112 (k 7 8 14 0x132149902f44d7d0d32c3649165904e92a68ec0d5ab9adc689d38274b6b0cea5468e6b11e27de030e1eac061aa3558380d1213a8ceb0ac5592bde076a0a14e16f9e9b27e331e30ac206d590ca9964958b92916434cb30fb8918bac89e77a8d33834a6d9c3b674f43d6b84b9e6fac81742c850ed6d7890bd3e578e4361ea4d7c4d6e707862b6a67f190ca9dd70b17e4b9c2b54ce4312f52420f0c1d4057098c472b1943eebd3f324361bd3 (by decide +kernel))
    (s 117 (k 7 8 13 0x5287ff73e4278f522ae0f8108c5e121792ea90d89a3f440c7aa475a72bac4bd4b1e4a0481c260e291202e54b4a30af52870544a972325021de4a27e97f5b970b40fa5f4090e61d18ac866311e2b90dae4c4d06b95ca9c469972bac799a9add7d798666b24e96195388c3686dd2c960e4362699d3c006d73a65cbeac36e1775c568913e292e5685e9e1b487f1942f35f698ad428a0c88ed980c93197ef832198d871944c66ac4548578c5ea5c8d95ce15d7e21523facd44e148cd713a96c9facd9e64091317b8d131b0e32a7829d787ba0cdde6321953 (by decide +kernel))
    (s 120 (k 7 9 15 0x3b51bc287a33ab8c9330bc38ed6c97ed3305ef98a60ba322f6a52d6b44badbe6a58213277094e0b84937d3317a9727aca1ff58cd86e0403a56e5ea54e3b46b0db27c27485235b8e6b15b35e494f15be4a6e3b50934d2bd4c8f941bc56a986e3b7cea982d4b7180c923b46b754ae0383f010c324dc76b8fd225c09a258809caa5e68cbf17398529f8f4b54a9e0342e860a1b4bf6dc0db47b531c9256421f5f5ead538580d79a9f521d0daa46891bd97864166fa83301c56b9fca395a12861b683918e16adc7cbc7cadd782273e3aa6d5eb4497edd619f2dd74ef492fcfceadb980d125f953bc6cef78268c5f25396aee9a736caed5da2dbb0db67698a6d9f5689a1e9685b0f952f60c7b37acb0d3f12bde486b6c82b5a501d56ad49eaa511983439adc60c2647c36ca50c0aa506b219168906ea06b7247a9f4fe5b3c6bd5856a518672a32458d735b8d15962b71d7c2415cf52d2f2a4629d3e3244c7e56c3e1dac5f2780d66765db6aa587960936c1aecddec983314b1e54534352fc709a12724b8e0b01820d02ad5245476a718a8a97771e3006321953 (by decide +kernel))
    (s 121 (k 7 7 11 0x7546228a33e27599e51f6b252391629e389762d94abb2a2e5d1e0f152a60ceb3a79a518243ac4b518ab10560b86171c215953c1a648324d729eb3553ee6de810fce5e6de821708576cd32e598f5397b9d542bc4d02ee65d960b01a13 (by decide +kernel))
    (s 122 (k 7 8 14 0x8d73cf76da749bc1e18337f0066f99388e2b0556c538c812470f9f0f0f954b2ae068824874711a5dc469f38c956c5c262bc264ec4c46c165922e140b856e355409b970312f52c763d1f1c264a0ec0468b9f275c8a4470407f2d173d4b05ce596388f860cc06c5fa9dbcd203f2d129f8a81e09a965963f0cab8573cdfc352e763f6fe145d24bbda95669720a819d719da0e09cb3420b01896a3866829624546bc9a0f32c96579c1eb983d7910291d81d7158246f60428783c7c5aa8ed539e0f8a28bb563c2995820a9408ac327dc32235180e148663c74fc466f17da229ad26a9789a57854d7032385354d1e17e2b0c13df6f64b822c87e3d523dcfb7b2415860f56cf7391735a8dab (by decide +kernel))
    (k 7 9 18 0x1524a437204c2a1fc11dc7434ca375bc52b788c958709f3c978b52205b4192711b02ae13f7ea50e04c452cdbe2af7b552ec44190d82ad2a72cb23c85418102b12e0629a38ac9d864a7788cb2a44bc7a91b365b4325e3f850619562ae79ee2d80f05d732042331573edf0a83caff10eb12d46ca0b8054b8572086ca415bc2271e609a1a9708f2b8bde68391c9b3fa614921a0e060a077149a205939d623156015a8f06a973e28570b9e10ac4b478959e2d12eaa5bd68a8e866a4016872725cd0b70c331c2adfd9058261582fdc2f4da8dc4735a0d1c88d1b82f1683855bc142b9a3db237cf81a0c944a7223a08581341ab782a0728371ce66f5388c1a4d0c19bc15ad060adfe342f4bd55017d1749f5c39127354af343820db742df98a47af3f1c2bf7c51b95614c86d582634692fa3b0d154ad8709a123018ad1ecb47149173583c365a38ab0c06e315a3cf6c02ad2c28a99ae1c7a8f56e0df2e2c062355a0423e84ad0018ad160b3782cd01335a2dab0ad09a65af450986d0bd8996dc3de933a4f8f4c816c9426634cc178a05dd4afd2daf15ad4e741090ae32e0bfe3dc0684d92d7a176278942f499ee341e2176a71a1417431c99c36cd1898a0731c56d9f530d45cd14cfc78ad0bb5ebf080ad4af52e84f5856c35573f12391a7c14e0cc174fc55145f50aa375bc6b8336ae52b9be6f40f0fd6892f79ad58d31ee8285f1e0598c56d5862a3961e9709a3d163983a9c66ade04c578f0547a5b5684c460d119f538a3395739ed73a1e298242b81b06ad86a93a88d2e88d44e8dd930360d5a1322e4b (by decide +kernel)))))))
    (s 95 (s 112 (k 7 8 16 0x4c9a90d326a4361823940e375150a62aa3219164a4ab7e97a921c2adfe95bc735ce6b852e4e66bd24190518e58f40048543a8ceba491d0e14ec8e7c288720a39673921a48588c97ef2582e4b9b24f83524ba7a8f464bc792f9f27e20263350fa5ad6199bdc6a9fc487aa54f9668734a8f4b25d3a9e5b64b9a54fa5aa50f2ce464335b1b0f1d3c86a74e2751d81c937d1a7a290d0f625991755a64f357a130cd60231d7455645c96995bcf3044742a1bad9beaf20a7359391d0ac6c3bae149714abe4e8f4b85f3f122b5dc0b7268176b081c2e9f4b21e28080d2922b3788eab0609628273d5116a3850239d176f03e9387518104675953 (by decide +kernel))
    (s 118 (k 7 8 12 0x29239660f14875ac36a9c1686d8ad0749c242ea712e15b27af64a770c9f3514590e8709f3d6f49a15c9f04276f72fca8dde8f98ac9f028ec7ca07edfea958cdf3c09865467588d439281055bbadfa58cd9ad4684c466b626836adea7d24189cd275602ba486d5bf4bb155a0d52c54be084bc6aa0be7a5e8360b919a706a3649f703d2fb190d861923866af7dbb790fc7089ec54587519a9a85675953 (by decide +kernel))
    (s 120 (k 7 7 14 0x49c39d753821951836313f576bd66cb22c1f3c2a8ca9a2dd20ae493ee2b68bf1be4d247d970bb5a8e6b71c29a4a9c2a2cf709b2323dc629738cd3045aed4571953c18a70feea25b0f14bbfac8e92e3a1f8c93878571c298d46ebe70c99e87aae722dd44f4a61d8c870d894bad9ac828eab3cb1dd70e47f388db3c1c14099d312d0b (by decide +kernel))
    (s 122 (k 7 8 12 0x3a91f7923f4b24a973268c3de48b21b2408d2459a469e79a6bb8166922f4b154a2523e0b21853d482cdea90ae16aba2c934455c2f3cf6f555ee2449555e6145511dd5edf26116abf26aaa370bed6149e64590fc789ed418243bceac105f3cc54c9aab264bbcf8ef21781334e97e58d375aabcf5500a309add4cbe824c16d3f2419a487836491cc43b4698390b2e89c68a97d179eab22d460a08c88e160ec02ba4c2c0d46c98391e04ceb (by decide +kernel))
    (s 123 (k 7 8 14 0x132992e67dd3255a3189052a6df44e4f9aa8506d53e2b93e2a9a07a16b5a642f8c8121eb5b3381e2c1d6f0dbd4e73016f02e835503cfbaaad40c2b2e78a6a0ccd509ade8ab41b7a9c25a9cd63941a33d4d14a4d50fe78d3059259d4b3543f164aa7426b5d5623bcc91071e8464a83ae92b789c7227e3c090ba4c1fe992f37ad755e969903ec6c3151382b0054bbd6158254e096667dd9303459e217466e355d4c37506c266ab67759aa2f467945a2c2baac8b (by decide +kernel))
    (k 7 9 14 0x1b4af4cc172562657a66060921c8f00a4bfe24950db04d3205c0e76a9d010c2b753512e159650b754efe713c32e106eb2704e0d4643a1be4e96f46e7b600172583adfa5f161b4e9eb1c86d5bef98e78f3ac66d0c737c1ca30eba1359ed808315f3e4e2b8321a8c46a90bc44ace56b418e5d506a73ae72b789c66adf23439244217a5aacad3615f2321b0c720996312eb9ac93a0b5eac483b041b8c722983adf358cd4188dd412c3d70723750a2af8e92e14743219ad25cf74cd5998a66f126c3d40f5ee14f39ad70a3218564592c1f27e492957833ca5f45a325e3e5282066be7a12f98549418133514f9ea5c483d2e88468ad7ad4fb1ad61b70ff39a53bf1f826bf493273c5c98b58e51bc168354a77906a84e93a7149561b4c7894386d518335acb6c97421aa664bbf106559a9a88d6b82f4bb1ba74bd4bd24c35a4b037ab0678d2b82919a706438c904bd3325d4f4cd8fc1bc8d6bb1b0c3693705b8335204dd861b689d68fc1acd26ec391c2e370b30734472c26f2a4dcf2233ccb323a56eb34ea43f3d17a37526e6b05cd70bd1a10c02db3cc60fce7995267a047c98a26696ad172b63966b5acd45c2ea1afd71639b14fb45070b526eba209f8c7242c6ad172cc2b22eab (by decide +kernel)))))))
    (s 92 (s 122 (k 7 9 13 0x3191ac1ca70f80d732714d3303d5615eeb941c8de8a5ae44ec729ac087c3c5e920d8a7e2c314ccd61da856432ae06137ef73a5008a69a07a1c6dc59ff17f0c03169b48f3415a695e647ae7c906088ae18a2269a474a65348fc34194dfbc76a5604e0625ccd066f00c5da80d1cdbcc56bb8a87371238db271af14e588d10ef1cf199b4791c2ab218607227964b01a6b120019114b44882751ae7c7187c30670d1c422b1e49a3471a6a7b0d021a487440a9b4874ce13e5c644ec236d0d4b91e264e4232c3e19568b1e5364e05d4680fcf99a878a52e1aef15c311a6d62f4e575e20f2becb6e309f89c162910e51cc4b519cd5260698a34af334a0e064ae1f5222ff7e25a6fd6c3258390f870c5ee14f80eaeac4f6f8ac1a45b17442bb79141635cad1a8cf0e66a0e320b86d8b800329bf7a004a9e438dbccc7af8eea5b4d61cd64ac01243a492fd733587ccdb6d171381c654fb5fee54f21a4c1247a1c100c944e27a6d23d1644d4783 (by decide +kernel))
    (k 7 9 15 0x26681f120770f8d75195f081d89d64ea4a312d199b270a51e0e0f3cc968b13ac1ea313c9317e0e170fd8d299ab77353ca852d559ff659e636c338daa39180cf295c87590e61f967b81f82c615c731c82a9fc1470a1c090784ccd4661c5195689438124ee7850960a47a4c046ee1807495cd7266a0e848d478383c55cf067a81c0fe097ee649c019b252f73fabb1c97090536e792185689e79964450ea5c8c1692a9c09d5ee629029c0923fadcb7a62a1dc66b976bbdf89ca4b84c1c72a32ad568116f84c1eb2a372c4b84d42b1572f066a8902fb58a407ea63681130ac54bb81772ed5396a44d2fb54bf7bb975725d8e3988ed66ba0b551ccd1ee87a055d278f943de8096c9038f26ba0c5a1e0e0ff5b6252a856885f87648f39a7889ec9c1e387d678d761483324c163cd066a015207b0058086190ae871ced44f0ced3be2100d13a9ed546012ca6190cf0c6942f38ad1227b4dc1a0de9e2da9570764c7792ec98efc351aa81d4f99bd40c03a5e05e2c7a5fc3b1c96c335026dfea8373b2ddbdcf0c1deb0ac125838ab09ad47f90bdc0d60af4297190f0707e2b9702bd4238dae1f0aec725ccda491762c948bb25548bf0d8b15a17a5e694390e070ee59f6a35c9c340c957bc1c4804c9489a8c4b051ae5ea4bf682b45059182d67fc37cafadd295f0e669d71ee4970c940590ec694c8b (by decide +kernel)))
    (s 122 (s 89 (k 7 9 16 0x559ffe769b179ad11c100ed3c5d0f15337cf432263b452c404d564b05b8c94532dc0704c3148a65bc138661ccd5ee802b2ae66917e2e8745e92cc4b81ccd25b4a1e79c9e0b99ba4d39a5c62394a061bab87e4fc9702c4a743156065d4f158be46c9a9b43a2c143d082c546b8add7822052d9349a1c8dc3655c2d778a75966d340f47aad702ce870ae1f43a34780d1660971d0d92e259da6dd65b928566b60b349a529916099a7e50e178f6982da6fb03803468f45e56da6bac17474659da6f898edd2baea58469961166b6e8a993a508a19c2bf3a1b7335aabe316f47d5a4956c55c3615b3ec4b51da785254be8aaee76a64bb7b3ffce25da68f69b4ed6839eecb2773917058a9a7ce005bab30495e091eee3758a66c67d23a4db7639281c599ada2f460bd352ca6f9ce69135ee7348bba400f3418264e235e9f9f54072ce0769c4c9369b14f559f62acff2adda68e038c91fd9a1d1769a256f6943da68644a4e161bc51cf2382d47830cc0a3c28f9f629e65c0f15da4333cdc6a9193f3917692afb77b4b3ec106d9bf12bec8b7f2e64107b4fbcb301ea8a856f4eee8b7385ceea43ce8b51f647b82d53041b670b58efcd2bc6d3f8b7312ed7680a7cc56c0f1de45419a6d11acdf1a8e8b22769a3850d79db65fcf6960a5000605a2b1fcbb2679f0e52c78af7953e8c8b70d98e53272bd8e6a691adce47865879d40f35e72963914570b07e2b9770d82415e60a97e30c95ee1470a95496af45e2c163582a9712359ad5c480bc003a1824bbb8f3ead1f6ae1b519cd03ed3830198eeb (by decide +kernel))
    (s 80 (s 91 (k 7 7 10 0x95d3c279be9066294b918a40e2c856e6134af95dc81cc9c8d1a966cc5215a913856d789148a4b99f30cc886fb98c8d39180c995603ccc372e0d624898b3a1daca91e75c59b245bb2645015de73e552ee92b (by decide +kernel))
    (s 87 (k 7 8 13 0x12a0dce91b504b38bf5476cb3718a496b1f86234574d50331495775658a632236bc4b3fe6bc4cdf2af4d071b506b3eaa6c7e1b171b5cf5cd035a9c6241c57c2159ffb7f0f4cb139c6d73c8a36d0d8b71c6d35aa5c9fe852d376bc4a0cd988c4b957201ae04eea277252e467b7cf53c4e60d9f28d2415f4329bc7b0fb4ddc8772aeeb69dabd75cc8e89f254f5cf5fc3aa6c301ba8ed102b75c0664f13479ac768cd2ad526b606258a81dc5d72382d14768ed52e47f5aaa7b8924a1b3e53174292ad86e1b (by decide +kernel))
    (k 7 9 19 0x6262f76f8906737928b3bcdd1d764c5f790671cd7bb264b4aed433c02a1616e7f7447b6271cd70ae723fa1e062bf9c18add62ce0b1bfb22bcac3a26b7e5d2124b98701a1c57e5825dc1a1a0ca6c836624925c3e799e572c1b9574315bbdd41974631515e261cdd4383dd16892b54c19c56c362fb30ca3cab948362a686a5f2c9753c164779c1b0c932ba3a0a78ac8cc6a534afc6234a6835caedde60033f2f12f5dd9aa8d75c81791f9f8380b6c0695600ce73a2647d72558019acc06b9457e7de453ea9aedbb3e553cbbd0418f6e565469caeb22b14fe268157e320cf89b162319bca1dcab152bd198384d032e4b0312c1a175c160d01da83b592ef2c7067cb422a121deab2ac18ac5aa7b0aaf063b4a6e0ca688c57dba0d4a6d6e58971ccc6bf0a6ed6234f9864f6ed2537260f5e7b6330ccf8fc52c32fdc094362c3253529a0d569bc9c06b1dc8c2972aa7caa9ec349d0c18a458a7caa5694fc72cfb22a2b87d67e5aa68e2a1cd9698d8b19a7dd8b6bdb95679a8de54198a873f2fc76b791506655231506e8cc188c55969562a8cc18342eb82dc3603 (by decide +kernel))))
    (k 7 7 12 0xed1a490de296380e884699735a7cc0ec4b903d140c4bc7b2a7c04ef15f274e1542dbe39df163a96fcdc3607472bd522f4598c173f8fe006d1d80b71ae132773f943bb918d3b0e56c9d725dc0b046b2ba180eeb (by decide +kernel))))
    (s 128 (k 7 9 16 0x1d7d50f03f3a4da273a8c531b54ba8d91b8dd7ce34f5e0dd47baf7651ef15820b86d068be7f267c135498a47b933d526e3dc492cd94884a8ce58a592cb2060a77a251e0d16bb3270ff1aac56234f82b596b87fabc024c5688e59d8fb20a97b1e299ad3535b66fca2d596616cf9ead1e959ad99b6cf557bbf361e8cc7558a53beaeaaf38db9def92cd2b0555f1b86c95c0f1923de07aa4b03226698db47d5867bcc469a499bad0ce9d24c8e34e9acdf1b86d46259abe5f2a326e6a4df29eb3bcf9f524dd476ccc72aab5db3aee34f97deb365b2b2f5715e5193b4aef92da6f019769df305b25e2b3a63cd92136d31137c93767d8900bd4b85db63f39bcc70acc99e2af7a0e2ab460a3dc2bf1fe547026e0ae1b99aa79e7194beaf1acf3b570fc8fab5531cb3b1a53b49e62f1675747349376502f162b0481e6b443505d0dc6496502f549beaaf31e6cba9b1c57aaa424e8ebc0b349a46b71d0d29aa9d7f0a78cb8b198eeb (by decide +kernel))
    (k 7 9 16 0x1116f870ca1067690f41cb2062b272bc524dc284b54d149f06a35596f6a6335a61c6e974a8dd54e2981a0d14c64b011b1a3796783aad269502706a715b185f1cc150e6b638a7b015baa9c170e8346cf2ceab0cd1380cd3fc33d5864737bcfc98a6b47e0dc982d42cc6f4c94af2525967424e57a8f144bb53649caf02c18654e63558bd4f60d681e49a752c97cf4bca95333538a4bcc175bf9f3354b41fa62b51d891aa57b9a5c320d562b53d88dba731f0c523dd14466b8c8c99e251880951ba8d1446030543a9719b2de4705e0eab0c8ad75a57a8e4649f3e6d24957540364f54e1b51a12f345b3e1e75c3257b8f4f5f8555a8e2b94ccd51a2c52999a756b86d4b93e0a1ccd7efd967de9f8f29c198eebb55253a29563249275802068a0d82d46833cdd1a80f3305c9c936702e16c10560e868a5df02af815a8007033495f2734f0f028cd514bb897639671ce54d6c7395cce33ccbdea374ba1e0580c69cc99a8db6efc35b6769a3dcc4b2c778b4dbe785a4f86e933cb00bf50bf0625e664bcdf190c98df99adb381edce54332cfcf0395f3e544ea5e9603f51ee878a9671c084f4caf78abae330b5fb817ea0b8ff94c508f2df9f0cc6e1b7a6c3 (by decide +kernel))))))))
    (s 112 (s 101 (s 117 (k 7 8 13 0x50395ef417be5cbb5e44149560e4b56a3aac26cd1930750830278c4ec960450a07b97039104619fbd66e8c368f764b162586d73e9d860b546b0f83640f8311a0d938a43440fc0e5cc823c5701921fbb046c3848bf198c92c730e784f1f19daf33c7e678f2251cd72a8311ba913250f0313c18385785f198e72c7bac86190c89c32258570922f1baceb5a6d93bf1206dd89ba63225883186d9511857096bf84ab529c88d93ac474a608614c38e60f1f4e0be3c3c2a8d6388cc66a27997aa44a358f0313da689e1444a346d7cea0c84b44478bc186091663219289d8e05fd44e191398c14e8804f5582d802722c06d5cb3 (by decide +kernel))
    (s 118 (k 7 7 11 0x86d66b9d654844f627890e3a10c68b64e872c88f3323320590e861b6d547a7c25af84f1eeb3ac4eb5965afe14993a114ed7ce7829c886a84f4b24a1ed6ef02749f3c0bb567588f54926b4ab52c0b81adb513d474be2eb2e79991ca88c86c3b5239d424b303adb378124fc4a32acc2102b (by decide +kernel))
    (s 120 (k 7 7 13 0x320713b656fa1796cb66985cde6e09ac06c384c17123d4256b13b1705c30b0e0f550db8de819ce9c6d51ca90fd6f61a5826721aa403b73ac47e3d53bc9698c96c9e184a80605d0ed4ef25ad98180f072a192acd32a237670962d5327039032ce8548e23c6c32a60f1ed60eb7aa6d56b6188f7204064e2b839bc47aa275be12c3e19d72b42578fc4c321ad3 (by decide +kernel))
    (k 7 9 15 0x1496bc4e073532e970f4903b5675fab5ee5d0681e26b5fa5a132295326a4da2701a8db2e5e0b8a44eeccd66fe18712675b172973fdfb9f2e275c188daf359bf4b06a5ab01b67ef32cd54fb583956a2f6abcc146071b54b9af06eac14b72a70065b5d4b06d59d6831515519291f1275c1d66acd11928f76192d0d4655b260f47468e0bc106759a99783054e63558147306ba5a13f19ae1f29538739c91d4e23c0631d3e15d6082340a394b9749ae4f2d06a0c4e036ae599a99ed9220a5cec21255e09ce06ad468a6c456186446630cf909dafd4b5e033282d06699bf489486c72bc113c032c19825222513ad64ac311aa78534b4523e4680d82c8a55a874f5307a0c46036ae59d570903a2e5fc1968cde75c34c3bc0f22a39291e1354c7a1e78d334a6d61a97093bc2f02cab81daf83bd8fc58ae45aa47a1ea91ed4548b3ac2b81897aa818f2581a2c7996c94bf83aab743a315a976ae721ac362ed57ba31b76954feab22341c0cebc192d8af0ae3d52bf430f4f158571cf783e3c7f044c142b82f8d6990d968adaac26d0d1bab13e607e34dafc2a03c176e0a14f062301a275f4ec962c96af152c5e0ccb3188d0a021dc440d15aba560b973137a5011d9be438272bdcbed316a9c389d07796383a70383558168e9f0665c240027b4af9ae001d8bc40e6587419d6d5953 (by decide +kernel)))))
    (s 98 (s 115 (k 7 9 17 0x35281ce09caa023041f3c537cf57def952e2f18d7c40ba190c94ef4be3260878a979deab4586dd3897b1e2f9c3be29d643a1fac3740979de2b4582cacad33f181e4a638b2188e7287c5a191f540f10758a81e2a24ec6c30acf6ea5e84bb0f52d7897d4b5e25d87a99af5506e36c89704d0c472b67c531fa43be5ab91eaea9935636549e2146bf141c8dc78ad7b861fa7aab27406757d7e9c2e294aeafc78a75b64474321e2af7f14409d629aefaa24108324d93ce240211432185645c3098e569294470ac4b451ae84f491c6ba11eb549648605d0cf6b6687aa041591c8b92e17bfd297fa646e08ef7d0e173e085ea4b75f391c7bc9056259ed71590ac94f214c57eb3af4fa81e25f2c80a4afc64322d2986476837c293c8e8543d48979a73caf1e43426183a963902af5652d9dae694609ab56d99ad0b4bd19aa670684a188eeb84ceeb07f0470ac4f75c029238570f9e5546a971a5dd62364d9db227ecb9f17884735e3c7a0f560217a5be7c86be6646c9eac202f52d7f164361967cf2a23d5fcc9c490ed46cd85650e94c878d704b91d0e15916f4f941d2c76a00ab1d652fa385f45cb3 (by decide +kernel))
    (s 117 (k 7 8 13 0x844b85ed943a2b5e85e9e0b25ed8d790d8992f25c7aa8a6321f27160e430ac4b75d3f02a44fd3d8be49081f24af25d1273638d466b803bc215c0b0c8134a88ab6ad140b035eea0790cc7c92015cac254a4689fac72d5caf1e43bac478a1c0bd678fbbd0b0ca1d4e043af1589045e4b49606e3ecc938f912a0588c96e375a17a5e289e17d8f14d6d8cb6873930702dab9cdd7297ee0798c87aa6773d9d0e1484d86137c1a9ded9d2d99cb1b20dc08d41bb5eb59a9379a40d798c472b2adce7225e29b77ce8dab1dbf96bcd9d966b50f6735a87fc81e14dab91b649b99c46430c9df8abdfc58f56ce430ac8b (by decide +kernel))
    (s 120 (k 7 8 14 0x861b3db2e392d3225f076a7de0167845ed942c49ad75963cef024256f6ca112925e1364c6e39bc927406fe7d5e3c6b98fd476833c292c863b41b8900ba174304e522f9a1254eabd7d737a6ae1e1948431b64aa16ad19a8976be46e3fc966bb984ae92a76af07ea4c84b8e769518c1d254e04caf568f9bd09d0fd2945902f2344d0c52049ca9fa5b56b588e32472cb1e59f1f1db6893664ef5f1685ba8abdf15e16598bf8f6a75e32c5b8c578fe043d4f042c49bace517864331a2b5e1b52f25a05daa46f5ea74e6384cd21b5d95719424ef09e39d6b588d869b4ef0269064339535b8e12a7849d66b0971e5609dacd408edcef93827062aa7cae6b11820c532cb1f47190248f862be7912be752cb3c321953 (by decide +kernel))
    (k 7 9 15 0x6d846bc235f8b026bd08f5c3fcebe1f1b130491d09a7c523f8cc68ba7a91b72c85e95a656fdbfab4356d92a6ce9ecb71aac4d14c6599bd2a0f6b630ac8625ea91f578b2cba89ed56589066f58d3f4a132ccde84d92c924ef9ad2a064302e862375363478b673ae2f1cc541c4fd4b56859644f83d87be588a85c0b0ad8649a381e635756876591c5518d9d390dc70f9c93679660d9d0b816159169b688b204e54162f4bd553d1e7b4292b54bc7aaa3b1d648fd2ff3978281136a8ceb6cd172a8ac5a248947a5cd6e384a9f53a702c96a9e554ee3caf14b383a3c52c0d747a5ed61904abd4b1e89519ab57a3acd1f8735cae873588e5517efebe438e570724198bfb2e3b3b0f863348f07680791373e583ed6abcaa3030f868b673637784a57458280d61890d4abb5b5d522e078a8c4b8c8343c182aa5b9ed08de1d8ceb0af94eff3d257947926481f37956abe73bc4b81e20a14c5682853f198ff38ba3118c0dab65a97f03af6bb5c2d975ef0b65cebb1bb5f8f17d3b7f8c29d8c8654f56d7cf45a48cdcfa942e1479ca74d090fc2b6a28efe4b907b55bcd38fc64364a641b95192cccf98918b64957063a85096a304a654b508dc5449e0d9265c53c70a126abca4a3dfabd506743d591aae312defb556ee713c2bd5f4e2da6ee824919ed91b79d79c4b752a7f9a61664b4ac8b21d8eb3599ad039c2909a53 (by decide +kernel)))))
    (s 95 (s 115 (k 7 8 13 0x35a6784cf0c285a6659c97432db87f1f89e201c2713e780d0bc481ec3f9429a57e970605396757c240f759281d1aa7a4b331c2873abcb8c3699794cd63364b964d9c8cab82c46a3749c79ad1a66b40b4c8770292e8493e337ea65bc8cab82f192e5507e2d8cd247d243813101a178946e87958203a2e962396755cad9e7205d0bbac94cf0d8d3681e2703d264bf10101342f144f8a1605e5494c08c072cde9b0eb32783cb6d1d136ef4ca68031e200ea4f05a0eb2c7aca0dce5901e2edeab27a0f4fac878b21e955d8c8b (by decide +kernel))
    (s 102 (k 7 8 14 0x6a4763c2a70e60a640bfaa1c8785e87f5d656f75a382ad6accd6b2a79ac101a1394c979be528246c784e1f13506b586da19568e0c4629c123429a3349d2ff200392e96b5aa47bc121c732ba592a1e439534a0c062361c25c6e9e8a4341e3a007e90035e42d2aa0d1d8c8baad171768d439c3a3a180d45da2e10e9223606859a50f55b0ea6dd723e9dce7955b380d1d5645c96035324b76b0db2787384c4305fd7438480c5c552e5cc94019735dad57ab352ae46430ce1fb782813eb42d871cdf249c0a38c81f80069902f234064a0254fbd1614eab13fac51288d080bfaa158c46e80ce2db77a3188c07eaa0076d3640c86c344f3b5d11a91c048e526753ca5e9694698c0623454391c094913e801d5645bd3 (by decide +kernel))
    (s 118 (k 7 8 15 0xf317a1c8529d02dd6b7c9216994cb17049df7505c8cf25df94ab3bc0e05964af4c893c1e640e84e861b4c427407a12eb059bd4f49ba01e0c970f0942cc1ae0bade9d240927c5f2ea99180ee6a969e859ae1ea40b6472902cebd4ea70f51aa40684d6b11d24c9cbe17fbfaa12759640f35426aa7c517792fad8d5409eacf83b3ae4603c529a343c8165cf3207b1232194d12f09918a66fc1ea62b930a6c57926a794d94dd72302148a689d3714cd78301d27cf02e4a033acb681743ca4397515c724cf000d0988f3337a9724ad6f42ef995bf32f4c468ca4b225f08b2b5bd0b9f9634ff287d3c05f729ba78ad41a7809262352de681791a38342d8689509f161c92259c5dbe100c0b444f83a1953 (by decide +kernel))
    (s 122 (k 7 8 14 0x2ac1f486949159bc47558315ecd931eec504e7aa439160e1f578d3e78d395a3c92f234d4b39b278297e8f1ba34ed3e554b53be74302cd2e7aa456ae2b5cc4783c41926a7e642b8385d2b41a04c0b1513e9ed3e0e13c1bb354f9754993e495e65c462ae1f21c1195ee4ce6d24c849b766d6c58aa830e4d3a295f8711a0c060c152732037631017997083320339a82abc19978b37b9cd4466a578658603154bdc0806dbed20d756a665cab01b16692488d4e648a5780f0e6973916833af7387040fc009168afdc7b91e83718207835781521ae0817c9c19938ac320922dc6031563cacac56e14b0516af4302c5794cbe8d147b8138c8b21d8dc3864ab0cb3775c382578c3487d645833452f85a814c0bd1d5763 (by decide +kernel))
    (k 7 9 14 0x659be5714a2df189c5a2a308bc2e1429c2dbfd869d16cfc180e167335c9b7a9f2eaf89aa782de2d6ff55a22c32f92afe9697e67890aee4eab019a91e75bd3f585f26a34c9fab930389deba2b371e114e74e8a031186dea0dac7bc917a392c36c5ec7bc91639d482dd2fc5e005ba08b0188de9a0cc6592cb0cd4e8bbddf4953dde74c3018ac9e68e952b4aac355a6e5cc5305eb6c9f05739ac06232cbaf7742eb7e9f0ba942759539d73588e15d8a960e4c4f4913bb73ac06c58a58f08f0af93997d9822de4542725de6a9384e7339826b7b0ccbfafb2b782d7147855ad5983e52741b54c4e2cab14cd60d368e586e5e6fd20188c558295244f83c51bbac0d5ba38322ceb41c170354f39ac0ef039248605c2e722c925903c32a7f53acc30c078912186390eeb45f207973d646c795fc9b2cb25fa91916437a68bd4ba203afca34c202cc4a569e809d38571c8570195c33d7be74764dc9c3f945a67e567b80a30668851cb81645d5763c5624e70f025acb225d6f92bafd69384c8e87a481ceb9cc24ef2bc801725d64eb89e0a073aeeba1c0d2bf4f9c90d2dcc072e740382c974f9ca1c86a9839d0e6e1e7cc0755d240bd65c979e2f4bbcb9ce8535db9d7c4041572e74f3e0603bac46290e4e642d7d6a9d1ca40b0523e94a4062311bc792612758172596453b5f8b4f2cadf05c0623bae520796501640bc8e960e048ac49ce7aae8b6c1c8739eabad2f160b80c46f4c72874772077270a0c4729039d705b0d0b (by decide +kernel))))))
    (s 92 (s 122 (k 7 9 17 0x7242f03e0e27da60b6f52809780c1c6d93892b22a25c39957821225917dd44faed89e09478a6b07b9c26a80208e6bc583c400c1297e1d802714460b05d0c59dd63b45be377872d324cd33789ed9d271aae4445b13c171459e0f6b4aed2e7bbf9649f286646c2d98676be1aa85fcaea57c33329af1caf1b6fb425d8226d9b4cfb166a334b9cafcbe1b8209972ae6982b9792c06c5a2c6d866cb54ea7957cb0ac58812c145b9948d16ecdec9d2d62c92a776e4411ba956a2e6b84245e66aedfea6b82f0683c4cdee9b3e880f22a3e24ab81da50690e8ec54bf7ba4873782459470485695c0c4b1489c88534722066890f3cd2214b2ad96a1c957b90e368b3aefcf04b518acdf694ac54abc561da68e2a2dd040c89da55bd053f1587694ad9f783cdaecc582c55d81982c460f0f168f0780f1580d71582c8775f8f9265d401214a98fb98ad523dd8bc38d060c6dc3b08ac52c36f71f0e138adcc154b2bc54afc191664d4ab6180dd64e2340b054a747c5b5fdb79212c02af56eb618235c1c2c92e322c878b0916abc762251ae47e53d666352ffcf1d7bc97738729c938cdab161902f6b05dae07e02ac2bb1a38744a8c928b941a38d16f85e0d06c91618d162b74686a5e1c132e0ba48735b24c68b3c3a570345381dc49b688d47e30ca7713e2c72bc569b8065a24f1447830ae944bb05567de1c59b163b6451c94a986471dbaae99ee1cb7d8002dd224c2bb1c73 (by decide +kernel))
    (s 128 (k 7 7 12 0x534d6899ad9e83c7f5c4eab07a2f693225fc179cd21c269aa0fc787460bc27d6d264d2f20045e7248386cff54aea483f1fd382fd42f753ae0447456489624d29f248f09216a830bf4f1c948624e4614f4c545646477523e16eb1b5ef0ac0bfa763 (by decide +kernel))
    (k 7 9 17 0xd57a67f913d62f29fc6d70d4c0fea159003e4b840f12253052bc0f2175d9e103e4facadf2583e894d52edc0f125d685a66cb0941281ed3aaa78d31cb7702e068944a33d553d0e34d4655a2c7d25476950a901a9759fae9225c2facb3ff6fa216695e0d3384241da5dccb81f144885d6544de399be062cdd9dd7058ed3ce50adbbd298ed6e764a967d2301ca4f323bbc17c5df059e40f3ca53a4a572e72590eb377a57c085a33c03ecee9fbeb245d2bc18571cc535912eb38755c3c0ed4a9b6e0d476b009546f4c32aa2be52341a058ae0fc70a17f4c2bb4d1e48135bbd1d181c53c8c55dba9f2b2bc5456473b68f5dd2bc18650e8920844b232ac954f4cc015fd382d5556d0c56d1c06edd570f5962c5201dbf8e0b84a949e13f5b0d76e07a19042cc6d65e804fd68bdf0ebe1e24a1c73bac47098125d9f425dba170976e87a0118e62f0390550ac0f1c81e27a1725a2fde75c80a80c4967f562e3a3178104685dd709424584dde85893a1af4b48711bd32503cdf8b0325a12751b24cf12f599495683c1ca72bdae0b67292ac5325ca9c76ab5dd7290ca0fe9c176a2ac920000b125640a8ec992fabb1e285f27a0c54617ca17d8cab3c9e629f2d9cb9a10e50fc71664a2312d542f12f299e28d7af1f552ff3c3d66834cd0d9225ccbc1e207b488e5a0033a787d2d01270d8eeb8e6c3 (by decide +kernel))))
    (s 122 (s 89 (k 7 9 16 0x54ed3f39445add70355a3b438e2b94311a0de8e25dd4298c5988d22ff951e494f8993d4e55824cb88551666314ca40bbac072aa9a3d3734d1c0bbaccb052272994e96449501d28ed81ca579801a8ce9c73c54f1eecf94eea3db2b991131c60645f89ea54ecfb12f954fc48bf0c572b8b7004598d06e967ce9e572fdce468f3a3d2f77abfc4d3e7771e4f32add225cdf4b3ca38a89695c0f1c54b2209a35ee80a95eb9c72864bd67c82879e7b4dbc1236991062b1cd4b2ad96da68ecfb12d46e9a3aac5761c93ae295614e916e07a8d22e86a985ba7caacd2aff6ebca65cab65b43b4df7385b4cd5a6af32fa352e154784d148f3532e34e154a005315aa79131e6cb68054d2533ecc68a5de8e2b23548f1ab89537a3816cb5a824a5f0bafc72b87aa686c7050e940d1e99c8c564808d3f4a073d5ec246a5fe5d34ca3a9613c649c3c39aaaa699ea91752f46058a58faa870ac1825aafdcc7c3150afbc54c0d753853c64ae792e506624f906af32663d1916c9a64975581ea8532bc919229aa06625b5b8d29e2a528e6094a8c30d102e0940ae39aa65315c931c1521af236468890174345e38118eebe57cc2c9f0cd59e2d4dc2e1ca185193b5867e48f326a4dd58021cba866eac0c9c8d9f763 (by decide +kernel))
    (s 80 (s 103 (k 7 7 10 0x31327922593b0e934df5593f781316fe5c9ed38332c1e1aa0c0cc3711a64d0629e1b8c3244158a706ac57c0c3d5439105755d8ef327ac9b3f4f65d9d99511b162ce87991570618a92ecc59e0f2b (by decide +kernel))
    (k 7 9 18 0xadb5ca08310268a17c968a22db8a977aadac56b16cb5d68417e306609971ae08d0cba960d1c09232af7335cd28306878355068fa34564d0c6bf8c3219a262331fe452c347cb849f34507cf522af112d14c68395044426abdac53a1062953f1257986180fc7a58257d3715c1de529cdfb9c39272ba5341996237801014dbe30dc14d9c950c068acdcebaa85ec37462314e082dd9c2c300f47bcede95f8e8b54d1e4e074503b8c06d1c926311a4d8201b4761ba7c06311bb39513da8a973851262a276ee55b8d8bcac1d483c315b2e234e980e47aa0c7cbf723d283de16ebe9cf1a0ff2091e60cb2e09d3e1fa6cba2ed1d301b8c768ed438f3fca2caf57f941b33ece9e57eb1e764c959b8ed1e674c769276b1da83f18568bb5a961ba341b0dfbd0e8a6366f64c06e9ff9b4cdce9d2e9f6914cf64d16ab94fce983325f1d57630cd2e54d60f0dcf29a3d94a68f2394e5f4734b0dc6034db89a105a2aa587e34b15f145ca8ab9d8bcac4775aada081e68137505a1b102d1fc60cc96860d560e8afdd87ab5598c10cd0d569bbb314c3763b177583f78204e4fd986e1344f150ad07d7832581a41bfbe825332f126dd929582c2449d0cd303699e3a37660b0ca3b273ba0db2695f8e8b1da7de9554394312649a5c1987662a7dc5449b17958b3ac812cfc011db80c5960358f23018a68fcad3a2706231498c144138a950731da65e0d4be8b01bc30252c615c73 (by decide +kernel)))
    (k 7 8 16 0x18d9283dd72eacd74103078f8e5b4911b792c6f95a3a0a5e36dc322de39c0cc60b29060bb66ab4f9b5867951807b93959252dd9e2d1e0ff1dd603b4d0f067e576fcbe381d1e44c142f13f72c9fae4f505fe381e0f57f38b57f8f0779cacc77465eac53a70ec22f14dd7c39590e4d3f66eb01b4d476807a5039c2b77010b0bd589393d1b8d8ee44d3529b7012261f87f582466e0c88c6a531da83f18578a67870f699ccb14cf727a3ecd9776051d387911d3fadd275e56c9a0f1d5763 (by decide +kernel))))
    (s 128 (k 7 8 13 0x2d32761079ed0a14d29dda47bda4e9897696198e86a29f39989c586701aada06a83fae6a0f92ad93a5597f95ee0a8d07f4e0b049be9d5412a7d1c960b7b33dc1e2e1bba8304c5864e29aadb4c53550667b499d0fe9a2d0d13937d1c5bd331f8d5504a415180b6ff97e7a7319ed3556f3df1264fd52bf182399fb82bde83f79e7db4b7e5bd567c952cc9e8e4bf4fa6478bd78964aab43fac53540dd540bd18ac9ea80bc694c924dfb2bdc79b8ddbeb9d65068ac731bd3f4c10a6bf7eaf6f551e2064d0ca698feb14d728e09d00b51ac731f8fe9d8e520712b4c930f4ae3b419f66b8f5c4b5182a2f8d14fb80d57ce6ba392e73ab55de74649e0c37a66364c8df4801a7a33db8932fa392ed6d646294afaed479212b4694c96edfeb03b24dd870febb5938a6abd1bd3b1cb3 (by decide +kernel))
    (k 7 9 18 0x9c82d34b8eabd4d5f6a637a62953f8be9e2656d3f4f8b01913138972ff5e09d0d5165fac3782ae78b058a4b5a9bdf75d0e7307a9ef30de4e6952ed3c5fd34194d75bbfe8537ebe93e2f8664a6fd302cc7e361bc799ed7afa2e3e01d329b0741cadd00c882aa70abab531f8e398ab4d2be6b7a41c56ebc4d72879ca6c8bca9649e2d07f4d0b9ca9e72a7e9ccf55a26bc599de9cb329a07faff91ee8a23b5d3c9788d14fe2c7888bf0de9e2f5fd78bfa663c458a7b498e964ff4e0ba1b05e86d0dabc79a0d52fc538f7a1a2594d86f4350623e053494a688f8be1a4e86c1740a7121a65344e4429a25816639553e0b8529c44e54f6a3dcc78f1ff4d0705f8f94ebd5f43519d5d44104aebe52afa61090166a2b75daa1de9893a1bf97eef4f4ca6e6579f4fcdeb860463b1e357c94de25caf4b1e3758ad9be95e9c1f1f1ea7cf939a64f57bd14bd4f1683fa685f2a172b979bc95e8566f42cc84b81f2c00075fc14d9e4e549a0e7320abd5e3f81771025a8d46cd3d0a689c5969d27c5d2a1c5b8d394bd7e198f12537efe1a1f944824614763c78fe530039c997e052a7b1e285dd71cc46887af595256439c733512ef5e396369a999ae736991c1e298e6a305b1956a92e0516d3c97316473c5b6e4b677ae38f4c4b9c8b703c7794a8d14bbce459c7712d17d51b66f4c4663966c3 (by decide +kernel))))))))
    (s 113 (s 102 (s 116 (k 7 7 13 0xa9912d3241ab45680df12ac498ecbd79170c9f81534c89e27858991496e346140e89570346009ed5c0892c4b448f27b56f59e40841e4950b12d8fead79166b3781d0b13e7ad02b8cd42c0ed5c16b5baf1c6f01ea29d2c86c9c0e55c0c958f03a649589876ac7c0f4b12c56b1e14d3c69468b1f6b179a95e1c118531a1cc5e85d8dcb (by decide +kernel))
    (s 117 (k 7 8 13 0x435ce79c381e23b5238813f03d6435cf61083224f5865083235c39b7a8b188dcb462fbe31c170bbab7303e2b9f010e161ad3d500471c86d019d31cc64067ce73ab8303c670ecbc590d69e166ae733f82e5bbb0b2b5bc7424561b71b971c6035dafdde9cf19b5d6dde9864312c1816b72ba8c15ab03ce60e9df098e43b5a1453d8c46630468ced923bde8b972345454260721158660e6711916f984cbc3da92dd1b831ba7f007218331953 (by decide +kernel))
    (s 121 (k 7 8 14 0x85f523ca803466f5ad2cc919bd28864a37d911150668dee569b0fa306fb48de65b13228438c42a65953066a335e1f42dc86c1150060aa716e65a11a60ec5e180b7bf4ac86a8d190f060a8d96f4478c91de8e9c6468f9c3179b282294feb86ca17cd4688b722e957203445b90ca9b2d9ea00fabd7ce64f5e6435a663852f5ac3a3cb85c2b4cc78a608b058bf8e0a0321e993e871953b18e60f0a0cea9bdc66a6b03756aec5f58b33532ec4aa4d83a8054ac8b01a13 (by decide +kernel))
    (s 122 (k 7 7 11 0x1597f87b3c38070c8708619e3857b182f931793c30e8d9760ccb3503da4cbda68689092c69e2a7a9e4fe1ee60f1903956aa2dc8783757ef0755c3c910c8b319ab1f67b0d62538730cc5e456ac4a331be54e0358f12e154f37b2e31e968996eb0b03bae65e95d7b9bad0839939190d03bf7d265dd8dcb (by decide +kernel))
    (s 123 (k 7 8 14 0xb62556b8d7290dacb692a35a3962599db2b5e08d78eb5cc76580c9337a5586a7a4dafce06afdccb54a854897395a65cec8c643b583b52131692d7a136276a3402c3ed68966384b7ed52a07b042d6c1daaef643b45b5a25b281c818f69b108b7186d301b5d5a9080dc86896f586d72ed686d366e20e1b5866301fa89ed4634b7c82ed7c092e3b5ae5c280078663b1ce55beded781eead7bd6aaa216c70ba76acc64311a33912c419cf28334e93801095821cacaf9c87c7a291e1d2c0b6ad0b (by decide +kernel))
    (k 7 9 15 0x6db4d0ed2c33c81f0ddeeab3fe4c9a1165de0c6bac92b1ecdf086bb48850d40305fbec684dc60d9c0f0cb81ad9433071a600355b1a135aeb2cab7b33523640e4ad790dc623f285c03ac1c862cdeb24b1c11ae4691d4e08243b19abf01426038ae17a425648e6a07459ee43bbd90ed1840ef5a284f69b8c3374839011aab29262bb0d0b8285d460355ae302ac576190c5998d18ccde8599c7307b3ea54fb08588cf371d9e19c0645d650f13dd48b3c88feb1c96d221af18380ed71bf91541d3225e96f9d4d92de85c650989c8ac683a4b1ee79553c89042adfc39511e96658a7712c56bb1dacde4909b43839933380d476a2901ac5e4fc3f55be0ea0c08f4b11a1dc0a4f195ac4f631ce1e0e790ae1dde846193180d6992d93f1d86f1d8fb551b8d52679523d8b95e3a8c06644b8e2037e7638553a0353591caad763e92a38af86a98bcce03ac9e4c30c47a5b2edcbf5d3c6886a56f03b2ef52072127d4bde235a707a5b4a335a08148872d46993221b27104364f437ac8681d09cb12e958f51082c4a2c774ccd45b9932871ef21c28742d799a8b73220c4f060b47d3c83de0b4412a17a7be6cba3705a55c296e81a5ca67378a45234f725cf4b8180d6b6ad10c996745ccf0c80e0a7742cbbd28b312c268a8b30c9b7be6b99e10b516625a8d72278acf350416998e0b (by decide +kernel)))))))
    (s 116 (s 101 (k 7 7 11 0x2d3cb7373cf2a7c5687353394d2be472a0a67ba5acd5cbd2d7337c03521b75c8c156bc5675f0c8690d1be6b45b2a34c14abc8d064360e67353af86e395439134f850e31e621429caa9e83b188e1732a7ad77ae96ef83d6b45a27b1ea196152bb1b96535cb3257d5edbbf50e4d903a53ae35d148b71ba88cc603 (by decide +kernel))
    (s 117 (k 7 8 14 0x1ea096a139942a9e15ab01c289f253b100d1265a0cc6ea57ba90bac4bc2d9e87039094827af66e3c1a60f0c1205b8cc635e2c7ace642b88d6b01a5415c4ee5e3e7a2a5e257a9eeb128315190b1dc2ea214634f878916089f2b31d8ed5d287b1b9f8f1d3b8e4bbb875e273cdebd78f9483078e436a31bab004c674390aed5dd6858a4af79a25e2dd6e704a952c1df6a8e46cbc3627892dd1acd2ee57e26058ec09c6632a70b9e7204e761e244977ad6a96eec2c9c01e723dfafc571e2e2b8d864344f127ba26eb42cc719b3cc21e540684e5ad3 (by decide +kernel))
    (s 99 (k 7 6 10 0x19963cef74953427483702cc88e958f62655dc6f42a542463e8f45a832b058f854e54cd215e07a7d3a3f3d46c48301a2d44a0ccb34b1cc9021663 (by decide +kernel))
    (s 120 (k 7 8 12 0x99a3e325f2c28788f161e2d26cb12ecb6322dc70b07c91f849687bace53305d49c392d69bd68ad5dce29c59ac52a7824ebe1893d4a9e74d983d9e15c4763653a6a656a3a02c16b1c4685b2d259bd93b562d950b0497770a7ee4ebe38935a64354f22d2c51bceb9384d0188b51ab53ada919ee8dd9439ad342e0b5af150f2ef0f1f2acbebfd3979e44685434caa6ce84235acd237c2d8cb8471c8e4b990b52eeb4d0b54d3ff4e236192d2a12d5252418cba32a763be392d4ca934cd0c69824cf02f720437c30a93a16322dc663 (by decide +kernel))
    (s 98 (k 7 8 14 0xe5e2e59ae23ae3337b97ac9685f1e72e71af16d5cf927af6fd4b1749a214b9c6b34857348d6f40341b3790cab81daa64fbe969901a2d1230d3d8b5cc9e696b6fb562f4fb5a2fd4870312d72696ee937abb25cf1feb65c0c07396390ff2c1070e3dead6cb9d07303018e68b20e3949f721c74eef903d13a2086b4789cf344bd68598d55cfe3b1e8b4788b78ec585345e3a77478bcf331d8f164f238574ce969983fd78f3180dab (by decide +kernel))
    (k 7 9 14 0x8b9f6798d83c2b16f5ea6684fc0ca1614196a45a351c2b56031cb1c4f944217cf83a26e6837f2d46c403449968331d280d72d4f8a25b54263c4b20362e9697cf0a15e24e5d2f1f6407206341c166b6792c1e470795e8aa7a5854ab2c0688175e69c52e6c3218282b37b26c43953c69ee589a745b1d9a8d3e18e788c80ba4897c5d1916e3318d789142c96b429122263cc926a9f86ad0e3160a4a5585311b974a073521e3e5a2a5e2a749a24dd47224f171a3b1db6d49a34a31a7c3acb647ba97d1b9dd60e404645d2c8d519ad96075c9151e23cacc76325e39df493eec0012c1396976bf7ae74f41b1625f2a241bdae5e0dc4b7cba7eb74adf948311b9763a495e075bdf207c96d5b2b2f113834d4f348df0850cb02d969f7209dc185f9bae9c6b757e1f7e273cdd74ef5f0fd7ea95079598d0b348805c2f233c1b8151c525784d0649c4b1182a91260ecaa7a8e46591ae1b1371a2344268a954d9607eaf4fe9cbf7365a254e23a1c3a7b1f8138cc78a779658fa541baa1dd4eb2ae06292506f430495e2351ee40111d4cb12e96838116335a389d18a78b8e560ccc6e5953 (by decide +kernel)))))))
    (s 101 (s 117 (k 7 8 14 0x3ad73728312e37ea5cf056beab03b65ef0382f7b9697e311d2824911c3044f83048b01dae9e0e234d4f6ce0d26a130192668021732d064942e67b9c103e908fc6eb5781c6b3186d33b9d72676a24ddfb5caa0c460a03250501d5763c7125ba3b583e0cc68e2076bf47558a4c0863c32678972bc701b8ca992cac1cb6c1ceb0da6743d8dc66ae79895b188d72ea35d4fc1ab074266301ad3 (by decide +kernel))
    (s 100 (k 7 8 13 0x4a9abac1372abd732582bde4ae582d9e4af5b9496d95beebf183279ad57cb0ae385ba11f8cc60cad974db17b0f872b0792c170ec01583d78c5f416bd58a1063bad6980d1abfc1972bc749b447380e578ee772d192cd4cf9491667aac6baca1dcfbaaa45133c972aa789e544eb4c0f75a355bf375a3b281cc6e9438e48f31d562b4dc0e67bad940e67c40f55c9703042867044e83c4ce089ccf75822772c070a044a6763e1f2a459d31155a5763 (by decide +kernel))
    (s 120 (k 7 7 10 0x4377317adeb5c869a58f02e32b5deb3af860f0f382f7985a7a7b6d0ae0798548e5af928181fb5d8c476a0f53c44fdad6b82b5f6055ef5a6d982d6b54e1e0e193c91715f2b01198c074a09f30f510356f6bf164b11d8eab (by decide +kernel))
    (k 7 9 15 0xece2f581fd40f076bc55ce0731f8ff3e75bf8e9368b80dce671ae57684ecb67ade08d18c0763ac9af9cd7c69623f5d23ac4e98b13c94401dd58b8e75e0f53c7620851ad30cb1eb473b2aa78eb5e2b11a58666f739976ae7c0eb8762c1e00e96a30198c3314e018bd2b3381cd409d686082940331caa9eeb834188ec6e582dc6f591a80b582d72c946f0c9d60a8791f0c15af3572c322a65b983b56b59ab966a63b2c95afc1429415ab5ac16b97230198d7bfceb4d3fd4062382e550e43486cd681c7eacae71aeeaa5dc88b3180d722792c1def6acc01d17bdc84f6a31a5c2caa5e147482ab1ab12dac0bb188e4ba5e0d90574c97b7d8c464b8763f94aa0f81698678ec7f2c0c154fc044d580c15a918676ac7dacdf036aaa65b60f19e3e0d699d6a9c3b5e65a2e9c3a1feb2563d6801f9b658fe55a7b7a001a0381d8dc7ca4781e2a959bd28df14f4464abc3ca46f03916e33cd172a4ef142331ba966d6abad0ef3262c4ba521a77a96a973b178354c2b17a46419738d66365fbdf3cbb588e554fc08361b2b17884ac076372ca9b6694af53a0d1c80c7265b5705e2a469e198d0ed90399153b543c91a50e55aa60f51a2de39a46ba9e69e1a8cc872008b318d64bcb01a9b0dd3b94ae7255b9caa0d86e9302703d8691725a57293ae21d5aff2c6bfa62f6a92366cbca4e9ca88c69a97882d8fe97f983391e2d7ba83a331916b582d2a5723960e95e5a2d66e8b4e98cd2a5973a03319aa046a5f29d11419f288c8b01d8eab (by decide +kernel)))))
    (s 117 (s 100 (k 7 7 13 0x42fae3735718f3ae21c4b8deead5d465f39aae49519a8f345b26f3728e980d11ee24659250f5467d142bad1e24a325b3d16ab6ac07e31cb9dd5abad5570a75c063598e578f55f7c2e1f5789014cf2231a0ec72933cde89b083739af0d3af15ca5c305ac1b193a729f198eeb01ad3 (by decide +kernel))
    (s 98 (k 7 8 15 0x3648ec5e1d4cd78a7cb56232a759462b10cacb37906af34ae78b15e647935c4654cf2211317dd6c387d2a7b241b1371ea50f1260d9d3d0f11ddeb5a274f43ca73394c1579b0c1bc7d865cad06e3d4d1e6b6771ea58649d3e6b0ce95854a9f2b4188cd59b888ce85ac469a978f168acbb5dc6a91198db1a7f165e0de6e9656039c8f78cd776e7d796d2e08e3e8b05cc8d304ed762016e37cf932f164902d865b53bdd59e082f5ebdfe9c6fcdd46bc190e7337ce5cf95b779ca95d39da98de199cbf7da764db6eb09b35f0ed580cc6d876cbafd1ad565b681e5cc45b7e3f2987a5b678f040b07064342cc69962225ce890192a9fd7b0d3d0b31a6510c8661987751c56793cedf65a120c326ac28b2b3188dcb (by decide +kernel))
    (s 122 (k 7 8 12 0x431922db3608823846fc5a2ec5fe50e7442cb12653201a23c9ae80478c347824ab818a4efa3d474a258a45344d8f59b27661658fd1d962583626e344d1f6407049978ac412d8503c4d21d17a3452a249e44f9e763b3cb2fd60921817995007454e6483cadc70c2d4c6f32b3f173a1c150e45c362eafad7d9f35e02a7438c0783319ad1e0a87c56ac46d96a593668b6269b54e64076cd16633cb509d12d4aaec4cd9d2d1f611d5a2dab85b5a3cb99ab976efd598f469b54f8e732bcc01e57a94f45b8eab (by decide +kernel))
    (k 7 9 16 0x10a6b0baaf3ae7eaa01b82d738f3ae20c498ded963d129c26ed95aeab6c8576cbd60b55bbe4ab6beab019ae9e4089c20e9f4534e183bdf548324d14290c16e2dd6b582d05b75bd609049b16ad36a0d4ab1491e0ce5375d56d5f8c468923f8ee21668185a2f2b862332c536a9e44a3c70e8a45b560385a84a14111e9e0e56c582088ea815ab5ad06a29d02989f5397bdeb9f59a6c08b62c330b04d72ade16cbd2e07d9c5b34e002cd18b4b51a2e1c26ad7ebc5391a780ab6ac0649e3ff2e71ef8331a27a8caccb41928289f45b9c1e1a7d108e95b345d56089d73c309badce983bc916039cb65ea8b04f025abde051e05b8f160feb6401c78385b5f8f77a13c030c87e3a560cb4cf45cef58f343de78fbefd547a8c1377d5e8ddf94ef2bccfbacd470ee77ad0785830d9754458d6635ceae860472500216b7c8090f911b9645be5af13b8c513ad775a249536b041a25a8dcfc3c4f1d5395d95ae5ea77180cd68f3571b035022272cd48906ea15fb2c28bc9c2c2a0e168f51b97c3cc8289a2cabf44f325ccf6e8c06230cef74ef678225a291e032198dd28713916291e2215affbc8633266d90513a1daa49ca82b5634d4f3513a1f86d952e630f05ba322d6bccb9cce0ad589c070a678533a8daa8baaec6335ef118774ea46989ec6e792a2f782d03e1eb598d5be4bc24cc46d5d570b57c4adec30cfa9e78e9cecb9cdf149a9b10f34384d4efaad5bad51956b6c80cf9866cf4eeead4d690785a335cf2e3462f7a1ca0c830c4663bc8e5ab9505a62a816bd60753dab11dab05bcebbad0b (by decide +kernel)))))
    (s 100 (s 98 (k 7 9 15 0x8943fa5892aaa3bbebe554ba3cd42bd642bc3331d78283cae2b149cd2acb6e0f2f71f0c66cab302915aaa83cc5f436b8c98e1d17bb54e8256b24dfbe69c0507c3cac4719750664a0c04af1317f0ed72b1180d7bc4fea0cf0124111c566301b28efc0f1549652a12b20600c9345b8c12c4cf28773a2c5f67a2e1bac53cd8be9f60f250f03e0a4dc806634524bd719a7c637203d83dae7f0a2c4725ae595eb6239d95e698c0694f54768df35b9cf223e501bcae35a94c5fe0c7639cb833ad6325d16635ef4661e32c39ce1ea5cc795f0e53876139ce4d7c4b3311821375b82df3a5b61f05b65a3311b8c26931804d92e72a96134c17188debb506ed9ceed97188d6b9dacdc26a7345c294f9ecb49b1583340b638b988e9f68973f5feae7c2d8293f4fa5c60a23a198fd4cbcacab531ad2980eeb (by decide +kernel))
    (k 7 9 15 0x25379c23e62a2defbd57d5e6825645b8daef0b43751ef578647b9b722e3951a53dc8f7aae7358beb74b1ea322d0624c6fbcde6f2a3cadd60ee7fab9497534ab8bb301ab16cd351b6d7ad7275fd3a2099175580ef37923c95cf25aad2b5cb2daad460b7792c9f37c09a556d580ed305c56efc2d735439aa16695de4140f7916645a8f33990198db3f0aab6ae8bf188c164815bbadf55ba89f54b95ee45a8cad26b1e93e79920ee5d271d265c8cc1d4982b9725b0d8bc585c32f49b2729d385067034a73975b8f8f710a349aa5e0845d560344b9e76894960b17828b34a7e9f4b1079d5665e2252905ebbcd3ebc8b711a56d445fa9904f0ad5dd6d9bc89dd48bc272360e9b669bf079a8c0f79b48963b51c261e88f3aad0769519976b57a55a52681ef22cc79a8c147355b5745f8ef2979f30f59b69c27ad11ef8465a0d47e5ab8656be51ee0373a2dd6cae0e9f0baaef34ffe097ad7dea0599163598f9472145cc9fb588d96aba5cc857da11e2cac08b95baf86ea676af1932eefaa7cf0f108b8799c8b5aeabfae322799dd2e912d10ae0c2245623a533c96e983984a78956d6f590522704e54769ed31dd3603b60e44ce9916e906f4ae945999d3a5220331c99e39227e3c2c43a4ebfa7c76b9ddc181191755a0e55cf1cdd63b48b91f2b0774b0dcf11a0c133ad42b1c4397899eebe1e66162b3ae6704cf77c64bb9298066e588c060d298cf987ba70f41caa0c3c94899168b7799c4755a5763 (by decide +kernel)))
    (s 99 (s 120 (k 7 8 13 0x31257e5ec753ca8aa57a2c76d8e018eda0a732e94eb054f8af475b1705d2c1ccf099f074b2a073a327672a7c1229d13873ad8b719530cad22d53c29660b2a2f3ae70a393ac768714e74b7893351da75c17f93571953a18e4ef1db61fc23be0b2ce1dc15332d11ca4d4ac8116aa47c3953153a06513d4c334f17a529e550ef9953d245a8cc635e29dc68c876af700cabdd26b160a97c33ad0b (by decide +kernel))
    (s 122 (k 7 8 13 0x1d2a5e8e2b2752e0e334cdee2825325e3b1ecb45b1722a5d3825c7558274fb914d16e362ee953e8694d1ce0ad6608c7a974596d85d1b8aad141354e3056523d82d17434a60cd474b07d074d1f6f1562cc9c7aa2b0351b7d663277d93138262f72c5c168a4f0599694c4b6522f879d6779a291660f4a81d2b3712317b99ee67d5771bf467d9f59b20035c8d12da37b17a3a51acadc64983917fcc3356f03494caa9d2daee26d296e9e6ace6bdc99f0ee46bb2f46cac7fe59786a3cad29e0dc691f44194bf8bcf7555ee458d7b98bd560e4580c14698f0512d972928831da4332df6d1e0981dad040ab52b85a2c6b0c91e434788eb5b9e9c12e3aad4663 (by decide +kernel))
    (k 7 9 15 0x2c17a00733aac1e8915158f04d140b2199fc70c2bcd55556beb81fa56f49b45a8cce35964560e779574ac01a18976a356a3544f6f463299677e0d1472fc268c8cefc4c0d112d338436f00ef2bc16409743842b89329174b03d8a99a74a37873e4cde859d7837ad550701522c95190295870a35a8ed601de336bbd051956592a7ca1c6b62a5e4d2b1341c0e95941bf8266c451e0d6ba54ee89a1d92a61897d91bc061c49ef44996832da57b03622793436561df354b1c13a32fd19797d0d5347c18f354b1c4b5198e0b060f1a2a34a8cd68fc5048b21f9d124dfbefd4a735d39ab8c8b1ad08c7558e50ea715c18971be966fa0b54a8c8035475182d1d163ef98299f0a1deba2918970af7a513e6bac9dec596d4192d24cfca3ac6b44d668689c2f09be501658b19a77a81aef9ca50e894622686a315b8fd73d50675d978382ed4560b34b17f924b176aa5bdeca873a82f0685b29d7122205039923a5ce839fac6b418268e398192e5e24ea833d5f98143221ad46ca8f804af75035e8cd287c3f064331a53 (by decide +kernel))))
    (s 120 (s 98 (k 7 9 15 0x5af50d499a254c4e083b5873acf289ecbb50e6c5dad0921acb24c12309214e5197600711a17081daf458ac524ce143db2e354d0c478e082f11e4d7a0a99bd2b8f83d277f1d8fcae2b61b648fe7c711a38d4b05d22124151a627e2d6682a908d56a5f04e33d7b0527c392deb35d3eb2cb35b8cb30c9a6a41bea54f3a12715f0c936466fe053eb35f860cdb32782c0663415ab6215d3e8a6bbd62304c6b1fc3151ac3335dc8634af8be8296d4039c897151aed6830f4b42d6b4593d3237da90d3237e5e89d1b8ed48fa792fab79b61f06f64e709ae792c46db5d539c7f055cafab61a64123e938b9c91d950b1a719d2ebf1a2d6a52c3e18e496d9e23a9aa70f76b097ef152ee36aaacd0d4f074fbf5b97baf1e43074834e3d1cad0b6545d2795d7a367c2f86a4d1227f4b9c465e03fc8de0e1f28060e5fa5a1743846be2cdc0e4306cb3780cad96bed1ddf5e194e6cbe5dd679a97c32a663e51bd966bacf28d72395c7c3b5464a96fd48c99f055abe9397d49924f52c6b01f2b2824b9d9603190e56488fe7ac90e1809546487592a18d685a53 (by decide +kernel))
    (s 121 (k 7 7 11 0x2f27c553e617cae722f978fca433ac4837a30b67d578ef27dd4110d66385abfd1029df239553b29d603a5a5266cb6583219ad5705c3872285fa65e190aa02e33c7215424cd6162b850184d93f010ea8c76365215925bca9cfcfea9df864312e56d370034419449c33ad0b (by decide +kernel))
    (s 124 (k 7 7 13 0x3656f83cf8a982f38267921ad565407633ae0a9008ce37b67164bb19f3c2cf23356f82d4639d3cd68b9ae8b87a528a3e72a2010e4b456af87b566ba71aecb69f72902cc7e7c573b081b037f3a3718a59b828d30a29eb5b568b25d4f45e1a2a9f8405c9763d4cd71c98cf24de4f21ced1ca96d5a1623 (by decide +kernel))
    (k 7 9 15 0x25af7cd8d09b2478a3c88c8b6cd1e09ae0276bb189d0a86634ef7c90e930f01a3becb42cf255e2b05b388f070cad56f0e8df295d8d084f0d81391725f2b559e050edf64478906be566597043b9d3a5f1c28170a24db367eab5fa3280b11d8c113d16cf12222461c91d68b5e2342e92d99a02c0681f2ba3dcd2bed4ca471919a400bd1a2c5e6595e0f130857f3d969b6ce0588c268573cd1fb4b202ed57bd05db14c5d1c963591654dc69368ad486ede1b2d566bb8c2c68330584de54ee471184dc4cde35a4d9bc0759e51af8675a16f5fa84dd2cd68b059af501b56350bc71242d005dbdab03c47632cd9366460735dcb67c765bd08e0bc5044b0447a91210d58335c26d9746ed58d127120ccc6c1603062fe19d685ad68ce5480443f3a36386291719d304b9d11af148f633e787b2b2da8062e83ad73f00069321a21b0ef99e401e4863cd462b9780cdb87038653bdae0a7d8110fc61923830dc7331e14de78a54c0879355e54bc0bca75ca018648664ec63963b562c9e9dc868588c1d3c19bc1e1e56012681dd54b8110fc68b644744d6cb718d60e295822451f1d95800cd4065775a0414f146b21d8c8b448aa5e07e558f72a932f72379938d12a711cd6cb62164b03ad5ed97c9a8f8689722244e64fdb92da0cb838592d2bc5dba260940898b51825ab01866c691ea5d1471021adda6e15b9e8dc76aea45c96432a663 (by decide +kernel)))))
    (s 121 (s 90 (k 7 8 13 0x4297e53e50fa98bf864a85ad71912a197b97a983ae64b055a271947ba8eb315f0c869ad96498ac06b35147bd374af84009ba792c86cad5d974fc323c9e8598eb2e9b3cc20dd46f04b8127c395838d00eb2141a7c9171201660864588dca33dd548898379542e546f06f7dd46aa4c8bd54cb8c9f34c937e526fb5ca99683c2df24dc0f418a0de2b870f70094a5526e4302e4bb53aea0849fa75a31917558ad1f2b17c1e95c683acb90244bc56ca47b938f86cb2acccebd2980665962c06eaca459821827419c13a722e941b81e89c755953 (by decide +kernel))
    (k 7 9 15 0x1d50e25c6f448fe4d5fe96affef24c54d925a0e0b3da2aaca5fbc8236ff8a41c8e6bbc8aa1c69a27cd2b2a60972bcacdd3b8c8b09a448be8629d3d0454591b8d899571ca1e872a1d8bd2ad7420b87ce2a1cf6f44d9566681cd8b052065c2e06b8571559532563c698bc12254d698335190d21a1cc09173ad77add3a9a3c8ed5c6f78ac9e0b42e94022d66e7cc86a10932231688a92e119735c9e0fd5d53becf62c3804eac5e0a32e599654e064348690d0e7b5a2d3e1123224d8b7583902ae65a8c4b05aa2002e50d0a8d330d7ce8ce0f65356668c2a60305b6aa38043b2dd367813a4cb8ad1225d972f1ef5c5a6592fffd41eabc367ad1954b6219aa3d1dadacd18b65e3a8f2b2a6e344b9cb23dd059e0b48f15fe72f71c6502974b4b4cd8b7ad124de0b42f066a2481cbd5d6bbdf5922eb2a31ac86f1ec48b6060936e0b47d0d468b54e6b35c3335eaf7245c32635c9e54ad440ecb01a25cf2a71c7225f2906646bca5c32e7ce536f8dd9bca4b9c0d06b9806ac7830b995301c57cbcb07e54ad568f5266ccb68f702dafd7c28deaab4e8b8cc96bde93d78f76e28f464aade6f4a83e0c86495cad3c4a1d6957b6ef6b6a7ccbb90d6ee35b2f80cdab71eb46bcc87d5b2a1fd57837ad38ce9c8725a166a0a8c5654cd64fb5fa570b5715b078cc96835266368b2b36e0993c8f1bd09964fa225f644b46f23e8b5e68c9f4587fa60beb0086f22c1254d4bd52ae539028f466b8444b5d5663 (by decide +kernel)))
    (s 122 (s 124 (k 7 8 12 0x794a44d164aa725539560b636a11a268f53b531331aa9a2f2f31c2c648f06789564a47d8cd64b9101f122722b3d16d5e2e77aae6a23364d2d6998ae5db9f576b4b69b45d8358a5dccbd8f89e2884dae5fab36373a2cc7a39533db2d945ca6e7636ca265746d912763aa6d4db28a55a24c6d936224cb066034499c842e9e41e72b51c2e9daba2dc74b8a0ca8940f442410a3f489c48870481f159958dcb (by decide +kernel))
    (s 127 (k 7 8 14 0x14a0b43c14aedf52a7350ee75b16f924d9cc6838ae56546bcbc332324aad1609b2e7ccac5347d66992a9ca2d8f5195ad3aca5ea904893caec6034eb8af87b925c3997cb07dca8ceb85ba737b2910a90e6587919a867ef418a69375cb823fabc55aa447f57b07c3cadc643618ade681646293e69e4453e295f8ac7897b5aaf0e8b04e560963e849077551293c0b44a1f818ec62365c3e25dd12b5cab8bc88c7ca87853ad8b21a6214ce83259be546b91257259940c55ce0932ec59ed86f249376b54b161cf5536ea8d3f2e172f66f89766c598d47ca1dccb14bed5cf459598ec603 (by decide +kernel))
    (k 7 9 18 0x3a70e67b29662bc3c970dd2d9ca6cd16b4d53179138057e5a2170a889b5d8c46ab07c3c97a2549776a83d148b92c864b70f4ac5c4f6c97fdd38cb55e7f54a35c0f0754e852d2af3a51af0e55b2a9ec5cb3c32491774e6f249128e400fe0d97ee5b60759867d7e289645a931513e9440331210d538de644368e578955eea8c4e10af6a37af3878f5cd10ae88f73a9a1ad06ca6b67d5efef44cb92f9fadf0a6b8199783918a5a9b245830aa13a623523853b3f72d5d0e35b290db0d44302dd2e94ef65b2b16d90199783d1a3142197831315a0763c4bb552b54669b1783b541642b0dc39b1e4bc70a76ab4a21acc946caa7b2b5303b2f5e47be46b07c3b1e56e3054593c6b856bd5395a9d5265c2b5f9464a9b1a0d53c38ae146f65d3e1ccb24a9ce68d795b2b2e8f723cb2e379174a7346bcad06435d975e6f85d1a2d8d168b21a7de1486a8c6bcaf86e3b505b6f4544ece9dd53a94ee7cb50a6b4e2bb544cd7052de6d1f97a266ba1ee506a311827a88932f019682413a37195973f4fa441932ae2b8cf8c4b2da188f176e0adb68aaf7cb85f56cff278b7332634fcbc495eedd8b51c6728cb0cc502d1e34e322c073b64f718addecf3b569c56a136df724c9f85e032d15ceeb8324e70f35ccf315a3659bf438e4b22c8663 (by decide +kernel))))
    (s 123 (s 98 (k 7 8 13 0x19b0f1ed589630763b13552eed48505b6596cfa6497ba737a918bb8d3227dab134cc16e58244f6a0f1e2b700913896c5e2782eda2e37b9cab45c3ac5711897037c91e101828d70ae0752f1e2d33a7e2addf3a321816d5bd6cacb4fb03ae44e074255a3e03510d94bb91e1a64264d0bd27c5eacf732216317a8f2c96e1716aa0752de6c5eab5eb659bc868e9f6a41a60cde946ba5c6b460a939ce9770c4d52cba44adcbe1c38eb7e1aad0a6ca476542d950fe273ce7691c1223a4f1f4b52bcd89a90be2d52ddc8e8a23611581663 (by decide +kernel))
    (k 7 9 17 0x2f28d5ea3f512e17bea80ed5babdfea97d56a21862981eeb077ac4bbc8ab89ae1710a477ae920caaf46d5f8c4f6a650b0aa30552e47b5603bcda8f74ee43bc91ed5c2e90b9ebc782b5116a4df2a78d70566e45b960349bc465a0c1227a56cf77551e745d566badcd5a8d7cb49aa58d3e1796cf533a1160394d3fd89a4e08a45c28f7a3c0b47d52b819eda3f8f221eea39c95f37824a9c42bd7a36ac87e3bcce413c7518f3bc9f7a541e170aed0496fd4b46e355018b9de2bd17a74689c7559163598dd3c12f7c90da846bf1a9b314c4b718a64b51512e005a56e5e305dc97363bb58c90c0b31ca44eb9063509c1c2f488e49a964aa11447c3049f7749f30b04ba52b20d4604605d576a97b509f1f3c2843718a5ee5aed5da97806182d71e1e097c9112b05ae94ac8609d3b5605aae3726fa1a81823aac136b75f19031a618e9dc04d4eeaa14e098110f17d3bde78bb4c9e8df201860971d566322ec66a37ca54bb2d1dcb3533d960354a579da9eaa6b571ea3cf6bc78d192ac0f92d5925465cec8c6436cd25af01b908d9485aa0cab105a3dd18c72ad474b87a1d418f92a9949b26bf1b5755c164a7427cad5e3171c4fdc88c15e3129749ac5b9527a3e3a0cd34ffe04902c8663c74e0792d508ec8eef4fc323d8d96e2f7e355a291d13ee7b507a4f534a431a663e2ef2539148e9ccc9fb8521d39248e7535f8c0b6ad0b (by decide +kernel)))
    (s 124 (k 7 9 18 0x2148904ea4743e36a8382fc72983d0e35a22741b4b34e0b43956ea8112b40268e0c6a2e344a770aeacd129dc00f32ad0e2341a34834dba0f132655ee4afcd8e3ccab82d47c98229f163f176e2dfc982cd243caec84d2a81a248fcae691045e5a8c06a9e3f28cb41e2ea45c3c068058782446ea09d1917dcd173aa6298b87c16c3c2609025dae3c523a5f050a03618f3f1ca58f07f1e64871c8e688e99a6f9a25c301e6a347174f9545b9d156b9480f4e9d6b6191635a24788734e16bdd1139f734a0d4b42cc7297274fa49be1ee926e05e8c16e1eb59170a0dd32741ae4411ba71be2e34235e19ae5645acfd30b85ade396e2248a1446e5e4455bd1c2f8e18ec2677b606235668315aa11b829782433e02eb046e6e926683c2f15d207f56e9f3d480cc8b8ac94946ba8ccb44a9e970b7532fc1d60be56a711a34ddb9d7c66c3f55c02254516e345a7fa2b8d6b8ce87ef291ad9406bb56b6191663b1eed5bcd78ff582eb791603855be16cf2a019918c174bcdeadcb6c8e73ea2701992d7058274f0ba54569f05aa35ae7339b4da82acd48819a2a2b9d68698240b4522cc62905b39d499674d061e6a540c11ad705f8c5227306b037ef22e1b61376a70a47019a89e548ba2f4789162d5354933c49100eb3e9b1deaff393e248b4745b8c14fbf9e35e33878cd11a978defdf2a7d8ee472926e0ddd418eba32608c8b5aec7297bcc1a5ef119e5a82726f880f472a64d439be72399133c480dc62926ee30f05ba788d6b42dab (by decide +kernel))
    (s 126 (k 7 9 14 0x290dc0d591c19bc554b62c3865ab42e94441e960ea92608c4b54cd2b1153cb6a0d13ae46d58295e9912e920732e0b50f2af181b57436ca37361de3340e408bb3cb6d5fe0e43499c8f06f5aa78f05a21a74794bf721a35b0c3287516581f17012502975505b4d29c26a4cb9b0c860ea78f061b18f4ac7c2d07396392bf76397312cc6bedb5e3cb9af186b4d0b31b0d65266d9c6eca65e5c0e1556c8f862aa0a88698e730736e091af436acb257b67ce8df54ebb274985d2d0fea75e381f250e193ac6bb2c566f838268e55d2e0f1365d1b95625d6c979ae06d5c8c068a801aa72ae142ba9df24360ef580dab1190d31a75a93161c8698c86d9746e0b4ab21a4dc49b5685ad6ca4de002aad3be8b93f0d534acb4c625864efb2fd4ef63c9606492bd8f51c8c060aa72bc48554eb4a2c9703e4cbd961c355a79590dae50f54180c462a0b1627a249be0c15ae6342dcb (by decide +kernel))
    (s 127 (k 7 9 16 0xea2474c2851e807ebe95bf4b35a2fc62375b669022b585f359a2b49b7d58245f0f2f3244fac3324a9e09cbe8644a301c289f11283a5609eee3cc02a45a8c0fe344aaf568912e45c2cdee30035a2512e71ac928971996cb3791ecac4d4c1d2c87ba464c70eca45cd78a570301a0cc6f925056f54e5715f0c972f71ba897acaf7062be381645fa48f71598a7523f2be1a251395d46246b97b9c8b0198d54f6ed28d540bc504f93a1bae1f5512e37562e1429d9683049299304dcd8a0d70261a570aa961d16566311d8c56ba58bd3c4f1ce5165486bc192e5f63075245c98c592da9d71940a5ba58bc1bd7a943a383b512fa40c5daadf6b95a1ec6234497763a24475954f1e2b472f73a2586233e749072b4198d0b7cb82570593c9aaa6c795973d28af861942dd49827d650ecac5b2a1e07837ac94f20cf5317c0b00783a7ea5464b63cacab8ca65062582877254bec6859583119a82c7a27299ae5f0ce2be3fae5fe993a247bb8c6b41b130c824125dcf99543356e8a3c7dd33260d9e2fe386688460b8701a564b46ffa73837c05ef49a944dbead031f8df1949bec7f5681460f50283b1f0dd6d546737858c064b5031fc7074b42f2b31ad3 (by decide +kernel))
    (k 7 8 13 0x259392f0caf0ee712e37a26cf5a7a1cc2ac02d1414174b20acc18f5b5fe311be57bb5488a2388a0c066e509ecf04f5fa7daf59b2c0b71ba44f67da816b5d8c19bc1d3dd42825d8657c3f489def44b3751ce541f203560359a474eeb48962cd5a81485962afcc56187420e77511bd603418a81c5681e8b738278f66e7dc13743240c468aa37db8f712d8e097ad39911547e5abe2dc643f1acdebf022c31cd96137d8c276fd02547c3003921fd91a8e4e983a762e0982a9366e19a2e8e8c79a0d15aba2d16a086e31afd20bf7718317b2f6506cb45f40f751b8f87b94552741ce0310b368bf66199914ba3a373aae0d154b8145386190ec663 (by decide +kernel)))))))))))))))
    (s 103 (s 116 (s 115 (k 7 7 12 0x10b2569a3a9f1cbf4ee923e868331c289439974a8b1680eb82d54ef03e66692fcc80c86ea0b647408f127098c15501e666f2bc87058d78a691ac5265d258fa7a9e6963e568365652be0f9ad974b219a46f0075a168b411939250bd4950169c46c344e9d578a86634628c02691cab82c54b695f408725c734c9250e87ce54629580d873943a5416ab25cb3 (by decide +kernel))
    (s 120 (k 7 8 13 0x2d405a4cbc573d97f6b4cb3ab5b679dec5c172b97ae45b9966b8bc363ceb2a6294a3bc112609530412a28c15ac593a9e69619d63993b0fae6b71964488a7781e459524e6973b0f862923cc410e5c92a08eb01cab092e59545ac39266764c2691ee745c22292c0b5dac20b218d76a67d3b90281085bc9685008678d39723954da04c68c9876a4dccf8b07b298dc669c4cd6cba5b0ed64b21fe5abb9eb40783058de536d586033ad0b (by decide +kernel))
    (k 7 9 16 0x205e97cb52050fe182079bc528b4b7f34c3e19d78b0d1ae59e1b8e0fa5b53aca9b2ee14d6c169ea5d2a91d69933feb2c8b793c934d22439df0a03a1a5689decbbb5348dea594dc3d19ad16cde05c46cc73431cc9ca6a656b821ad4b3acd2378029a691ad940675b2ecab81da63ba1c8f2dc46e572221f4f1ca1f8685d2a2d45a67f96e952d33c341a552911976c58e50fd3d4f1cc121e67fd6b98ee07324ad9740c4b35ab9b3ed499e5f1cd3bda9578596f6a54dc7a953cabcb1cbb58bed74b9cdacd675c7362ed7284f1dc076b5cf2573f694fe1a7a51532573f4f63c292ced614ac04730678dae26cb9bc08c7953058fb55ac6f967cb8b9ec4b2d12272676bc4443bd8b25721380e399576a648313a7b1655d73a7cb304964ee5dae97cba796e43451689ce9a2d41e571cc4b5183016f22e878df6932ca68df4ba77a7d6ea45946ce958a071290d7f51381c8b6543f52a5e57438563d4840e78f9485a2642cd8683b4e2b98180d2b5caae9da6d1dcbb2c0e391bfefd1e9438d72272dc70a0785723931fa58e58e8f96540414ad52c701c73cac468a0732a5472b41a268e54c59a8e17afc5870a0796d7bf8e85af369aa3d3b4d1ad4a16d378bc4e234a31a6cbc46405b291743219af5e4cd3f1ecfdce9d13552e08374dab1ea31ac69d29100b45146b22dc6b963e38d34870a80076a808988d97663 (by decide +kernel))))
    (s 101 (s 117 (k 7 8 13 0x85dc8931bfd5cf0cd5709f188d1ccc1d401fc688d74ab901daa0f17c625dab1e4a44fc69eeaa7416a3dc4bc60311e662f05a230382d8bc6b22cc60b6f302540980cd88b9f2a15897eb54a7e043de6f3e58101325ae79240bc06311c240e497bc2baa22ec629ebc4f8a27b8f326792c1ec60b8b8cebc1eac1e88c7966461e94c765864cf54d8c4b0aca9ba74f1abcae4a8494f4381094c623b1b26bbb250675c73 (by decide +kernel))
    (s 118 (k 7 7 13 0xc4ede2794877828ae624fba21e2c7f289e859faa5b7ce9cc4b21a8d16c050c9318d64924c9e2307553b89fcb1a7792a729252d96063b781335404391ee4abc29cef27cc0bb1a2de1cb03c585c9564b5c61b15f449625f2dd62324a9f1327d8ee8878f1d96074963d46836cfb185675b26544ec7e976b001e3a8ceb35b3c2faab1913 (by decide +kernel))
    (k 7 9 15 0x18ade4a07153ac8ff8ab5b8c13bc43a8d1280d669b71140eb819565983f9c940e744ae70a32d8b12fd4954b8540358280c930a378f35ef8b108d1ade9078b433ae105298b32f0608f7c243e2b9f142bf3896634418a7c104e9453630a7ddab1e0998d0e19022289e1245b53959581fa54fe7fa48b027899c86038c8d17323148108b06f831c18916635aec755967ce272ce29100e0b5039862ba9f24c68c902fcf0bac0fceb9aaee710c5c1625de74f358ae435c9902f8c69d50f05c4f5ca9c47e5ea90756035a9634c93aa2302d145c69c6b22cc78d5e39139248e278af24d4b05a604d2185124c62a24e93188f1aac0b31b0b5f9e9c540807aa72d103cebbc98119176392d9221d5cfaa6eb65964ca0b25a3e277c966925a19a42b2ae07aab993b240b33e97c1d6c58976abddcfe75572f13e721c20a53166582b0a505a4f0d8b71b2a53976ac781675e0ff2e5179131e9437aab258b759bdcfc1997f94ad2322266325868f8c3830cd5ee5c95536a6198bc331788c324415c2fd080ca0e8988d138650754d8ba5dbc32839521897632a76a657b44e03c4c8eb103b1705c307aa81e675503e4b09a4df13c3e501e97ca75aa49be1d862c964311f8f948e195e79c8e65e2e524079d654c732415f948feab64b4b5becfc4bd7b5c64fbcaa8c72079149f03064f881e452581301be587ab1e2bc49be1d818df3a00f2292c878a67c592c4f55d8eeb (by decide +kernel))))
    (s 92 (s 122 (k 7 8 16 0xd415420cd44f670e69b76f2a7392db0977bb336b4a79916e97f84db0de49028dcbc64e4916f434a78cca721599c9dcf0b8129f0ff314a48a957f2b52ee9ce89a3a072e1529a8ecbd58c95f1992daf87694ef97bb21beacd3d576496a30e6c5ae6efccf8f322dd2fccf8d560b2925e16eacb2ae1b16058a5e97479fbc84365c387b10dd754da9f2a9f3783c76eea595e27e9e9b17caa232445ee29a02ddcb4a60d7375a57692a15dbc8b0775058d6aa378337aa896ab8362d940f4a12a5713feb4a81aaf9f5739ab14c3349cad86c5a8d36b1e0b8e92e7c3f9ce6e1c6b2182e7721bc59dd6659266bf1fc5ae22b83f1d8a269de520b6389cf355a2df0eaa37c0d9433c3b1ed65344e9c13f953bf81513e56c598dc3a7713a56a335c6a8d4ec92889c73 (by decide +kernel))
    (k 7 9 16 0x65b3a101ec493d1200567625a50ac0934a6ca35d4f4c8d0168da72bc4c0cabd57bd0a97cf4a85c0e950f62c4bb48de344af692aecf42b48178382c76977ca1db942981b7334c84ac0e790ca57eafe9244309b8a03b396d2db44d8f352165c203fa615a307442f92fa685c73a1af7e67954e4476e1cd8fe5bbd36ddec58174344f86ebccf537afc7081de90c976a2962c0f85ebbaec74350ef7c162aa7e67ebfcf0e86f9c862a0342e86e0a3c35de1c1fe68e4a65c0e43fa6158cdfca8d0e89ebe86e5dad9debcd2b97596d23ae7cf4ee444ae4b8e62315a59bf2879884cd658b12e9712426fca2ad968e6405e0f144ec789ea2c49689b088559c7bcd324e0f55187d66797be52a31e6835500424e84154364a9ec4971cd14479a1f35d143e2b8cc12119639c639c9775e3f440951265c178b2a1775a23de6b8a7c995ebc7e56b3448f341a2c902d1b6e47c1d0e39fd36194d06ff5def459205d0da1ac5c2abd4e8691f6b7ad07058e405d7f9736c56ccf0aef44a50b791a2b5eb01fd30cbd7ba127eb87ba64fd382c6bc476f1c031767a24463c0b47d283e53ae240623f5c47b5bd70c9e3df7224e1fae0cd1ebee91fa68b2581635d8c8b (by decide +kernel)))
    (s 122 (k 7 9 17 0x64e944199e1c648947a4c9f1686e5ba639af7c3830a34a198e132773eeb16637ba76bd9692dcb9f17a0f9245fcf07c398aaccb69ac42ded2635cdd77932d94ce44f2b29a67d3f10a1829bc78e763078f1df2b3cda47b9d3fcf8ed32cccb1489fc624af0a18967a79ad32ef3641ef7911a1c331cf2bb2c3355f32dcd4a6f29b89b3a0ddca6872809eeb9501f36bf0a58a71257d5361e965369255dd6a699da7cb93e0648a8b34a6658a99f2bc3215bba94d72ae4a7e9eb9e20501bd97027d68361a9461d7dd70ed6168136e12fd64b473a2962cf2b62cf395d13e599d7317fe7868911c730c850ae520d13f78b332f166f67dbc76e9f632bf918cc6d1f5659f599655b3c87725fbfcf2c32ed4d9434fb06463b522f8a5e9b589ed506571cd39d24d941bbe679501f36bf0a5fe7534332f52e743f061a2bf5ca9d14b16795b1625f2c77ccf0c557bb9ecb68e63166378666bcf579978d531fb2354733d53297e72c59e5695a8f336956eab57b8569433dd1edb1dab2ddf35d53a5338654a6f1beebb2da9caa33954fdaeebcfcba7f2997f1d27ce1cdbe92632ada8f33e75065f28118350ee2239d8c4be533d7b99e158f2419166a3e5bad2b7507c74ae1282cd4b0f4b75c1643 (by decide +kernel))
    (k 7 9 15 0x14baa1e5927c186453c7b1a32cc3345ed54663d1d5f79bcf9ea5e39629c96a1fc7d3d8e4be54253c33d7da891892d464b6d74f25d8e39b4dc3c5f6ba731dae9e4bbacd62aef2bc33e74bccf8b25d0cf6cd129979a03c8c2bfa78aa58755319ad35bc343a928c38652f468b89edba28751e8cc64afdc0f63aad32804948cf6ba733a8db6f1f4f6392d170e699be4297ca273025aa95ce7b26b6d9e0c06a34512c74efdc07638e699abc32078ef2314956995e68b67428acd4cb0ca5e548d3fef24cf466394c77abf8f9525b55937e1e9e4bbada6c324ed354b8964b2732f2b1c9ac074925527058ab7297eb4afe9b0c9267ece9ccea701f2a3f4e86893c573ddf4286dd02dd38b34a663250ab4f29d34094febc1635e292c8fb2c733e8f184dc53c76a72a03ec8e6c59e664d3c969341b9edfaed64f3db2714d564cf4694f95952863baf1a3a50fbc8c67e539937cc9977e00fe9d8fb2346753e363f5a18549ecb67b498d29a2a1d4bb2940398fd76f43a2c9d870c9b80b1d572cc8b (by decide +kernel))))))
    (s 115 (s 116 (s 102 (k 7 8 15 0x725045e43486cd681c64911e2d44b56981e4376f10f580c9287c502f8be7c12c00dab42d558eca997a01be486f52ae8c6b00ab45d333caad17e5c8f17bc0eaa25ec87c6be8b21a25de9bbfd0d7c5856991bd950fd2d33634cf949fd402674b52f89068b6991b2a97c4a33cc5e2983e900ff215ad372d57cfe236eca810f61a2d7a1f14c13071208c6cf1a71e2c97d3f173835b0d1460627a6446e5c8c869aad14f3669950b461e2d5956d9e3d17cb5f45c8c2b82f11aea764ad3a382d8a213a567951a48a2006d5c97a94c8d68f9267d407a4a5a3c5a0d92696003dbfe85895a28a97c4a3040e84d5c73 (by decide +kernel))
    (s 118 (k 7 9 17 0x52e7c90de5983e2906d9b109506bb5e2789067588cd3cba3c5d3b2dd398e48462941b2751820e8e8256e5bed7ae511c11d60301a25d8907d0c52e08c40ea360b91b0cb695eca07d0e4b21aa89c8e6912fa1868d2b170b01ae33880d16c789d7e58d36cd9cf297c032cd349a2cb347c1616fdb9a4e98d6691003353533dd99a8062d14e9c972cccb2a4c6ba66735bb8de74096e7b1aac6cb4f31589e0807e5c8cd2034411e8bfc901ae113aab97b40334a0254ac9690ccbc69b91d2f01293a60b67b178a33090675f16159a46ffbc148708de691bc079634e928e8d1649a28de34d4b860e691ac048d0b353562e882f956a1371bd0b41b226a0e5b4c28d3bd9e590be494f4590c899ae9cc1a95ee5e2a773e46945955c56e723039250b2c81d2b4e2361e572aa782a578f9f45e981790c17ef2065a111116095480560a97b96758b3 (by decide +kernel))
    (s 98 (k 7 9 16 0x3d40e8597a2c812f3c66c5f9583375a85a72ce891a2b8d1f3cab41de8afdd3242cb61ca1c5605d27176fd2ec39c5282810c49e2fdee77561a27af0e45304398a4742fae878b640b8c0eca85e8cc7089eab75e0f2a0395f2c69acd4209bf9667197a1e72942e99f948e57f2ccd13a6cac5f1615b259337b1c0eca17ff3eafd44b833d4e80de102e09bae9ec71a040f21f57b5ee42fc59add74b7c8558fd20443fad958fc2f50670816759167906e2bb9d2b00ce2b41b97c9c534353e16f80df162fa18a456817a34ac06290ae3203f28952f4b42dcb2c902c81e5dd0b63b29dee33da40142e1fbceb5bb8e2980d651a6e72ad733c1a0e42d573a72039648605aa5ce4a74c342e469903bab1c6b4cc176daddf8f0e674430ae0b64b2b2e1e15c12287854179634fd40e4116498d14b34f16aa47ead0aa758ac5ef5c12aa139605b6512114e14be87b9f5c2c2b22e4b41a378a5948bd3c558429a78bd2e6b71e260f0eef53931ea6159bf57e566f67f1764e72e782c6b21e276f3a1aee783c6f42d94d337832781a170a0e9f2b3180eeb (by decide +kernel))
    (s 94 (k 7 8 12 0x1a64e6253e7c9ccbdcc9ec67902520a66902638137522e675c9376a72993c16358283a59a4cff2e4e6945921a647a5a96e98236fa913f182d8795a0cd2a78315e6a4f07c0cd2079a54b0a72b8bb7dd4163590e9415abbaddf2783c163582078305f281f0435c1c07f907cb52e078133acd204a408363f1a6a932ec00b02629a603d7f96a40ede8a65b16a953c29964cbb003c0980dab (by decide +kernel))
    (k 7 9 15 0x10aa1d4ea14ef62ecb859aee2158b44853dc9d6f5fab97d38832225a62969366d96eefcdb217ba459e93e3dd22aa5acd172a2f2523a6089f8b1a68916a34572cdecbd29d311a4e2d4681c8845ae6c84564db8b3cad06637cc9e10a186ae9257877166578b234c6036c90baf8529f2e4fc594659a87789abc02f6f4499675b65b374ccfb4ed0812f2a74e92270ee898f8b6228f15dbaaaa977327696c80cab81659d6c58a6548769cae54070cd215c70ac59d61371bb809a0de6bcb938224638bca32d0705e64ebb125e0cd1d38f320a9fa78cf9e14a1b968a44835cb5592ceb01827af3a23cb325bad23eeb21baa531c55045e0b64ee30490c8bfcd9ec7fe453a34ac96d1615893dca04545b3d2b01e646b8151c86ebe50f161598c1d4ddf273daa3149d73429fbce906e3ccc9c0f4bde6c91d60359aa5d46c8c5225dc30e4852f9827b79d3add65590fb3378973a23d658615c1635a38b1c28878a5fa73381f1a399c878ba71d1b730bf13380f13390fcb1a70d17c27bf161fa81c4ee5e2d912e03447e5857232c8506b173e214deb8618a70d6d061374bc8e23a198c8bc50eca6c33e9d2ff5108a20c6c301e5763 (by decide +kernel))))))
    (s 98 (s 102 (k 7 8 13 0x794a391e43b8151cf2c30af53270406eb25a2ea37d0d29925280f618e15bd68a08dfa4e3d565d1a2b5e5354b12d95c50f162b55c6c301e2be40b050c2b3180d03ea555cbb900c4b648dfa4b901b0e0b959c9ac1fb5fa42987724ed0500b759cc8df1ecc1814deb6da0d005e98d38c81653706630180d93c14918d2d103f170173174615e2e931ca6857fadcb920c98ec65340f9094ddfd2f9b1ed78b278a94d02cc735d1623 (by decide +kernel))
    (s 117 (k 7 9 15 0x1922786d538f7a48de4b3790e53f4e5a5c56c953a674b6ad868fd2217b57abc790d122792d02f5486b9e3f14b9a1619ca8ad1361f7ee89b0feaed31adc6c331ea51317ce74f9adc7193380e72d78d064c6436506e249ce0ca31a16c7bad123c9ae298ae06f5f84d58778ca2499bfabc26ac0b9ca25cc1805947346b8135fa371811243b5be2e2f576ce1ebe115dc39cdf9b0cc609fa604a4b4c643c590d5857a92ef97a650ea7c8cf3f59ac9e2f4498d86e5b64a9c21e8b74e3c6bea58f95f648f8331dd623dcd9f59060d7591bd9bf255837d806684c144b37e4fdf37ca850198d7a4838ae554f6ab3c07c96ee24d5c96ef2a25b5596191db5cd9506f9ea03dab91e2857046b2cc0f4b32038ac87c99afa962ecf6c8173923833c137c06311825959647f5b01da14d51af102c87aac567a1373e702dab0ac8b (by decide +kernel))
    (s 100 (k 7 8 13 0x2a47c2c9679ac8deccdf2378cdb183323d720c1bec11f15a0cd245a78247eadd76334e51a45245c2d0c6b85d2e6b657bd2bea9168371d675225dc6ab832572db305ea6eb07d60bd4dd655b6753a9267a99aeebd1ea6bb897d5a3c53a5b9724eba7dd60b47fad1f25ce68aeb9af96ce83a188c5514dbbad0e4b4a2aa1c12ad56868b2588d97cfaa2a2b15b960cc1f3aa8578bdcb02c15d5ef5581d0c4645e26df11e30e6bc903e710d5c17ea0de728ddafd3b6647eb43118aaab56c3348822eeb019e60f45aabdc144e07f522b1a0d2b3cc1e8a188d8a24ae868a4a07b10325b3a56c37cc2c33927ccdefce9295e2549403a4d27c6a12a8b6ac2b (by decide +kernel))
    (s 120 (k 7 8 13 0xdc9a439f2b501c76c9e437af94d3c7e97ca77f8db20342e546f1dba5b9e6f1da0dcc00fd2ca0ddc695def3043d4b9f254923b2b97a7f8f1aaf9b831a174315158262489bbfbb273a7e54d6e3f5753180d969bc9e578b14c5f8321d661be571fa7ce49243349d7e385a671ac15125fb44b73a4b560342d862a379a46fdce9e296035cd6e3348df193180c93e715921add498a44a503190c8b6cb9dd499e9c52c5964a9b24cd1b3744cd365b9521c6f59ab1f2f264e701111e8663148a76f056ccde43e2f4b45912b47218a742a68675f8d12c7078b0cf8c530301a1623 (by decide +kernel))
    (s 128 (k 7 9 15 0xe56a55956af04ae0b2c872be7e54df0fde75836cc97158207edf0f2b57658235b8f52cdd723799c19b644bb660986d932eac6ca9304eb2b41b8d7317b64cbe538c0679926cab375dbfea0bf8753acc9cab0fcb56a4c8714cd2e7c047a4b9f136e430c91d79c30ceb9ae6166e35965c80b8aeb20a2462c29f912e1956450332c86679c1635ae5738782d66e719b33a485334b8deb41e28c3512679c2f043c88c87a912e134f2f590dc78b597ad86d5c8dd5d64f7aeeb8904f8ac197eb046fd27182d1e239af96d806f15aa61c67980f79811a0dd7ab851ef5c8a54b4a818a54f957a0a25635bab0c0793714ef8a7899c6be214e55eb4afd7d7abc53ac4b51b14e187ebebd581f8bf5f2cdfea95f8dd5ef553188dab21d0d56bbd1eeb07fe7c3331add48e243c89762dd58f75f18d7658209f1d923b5f63bd5a2a262a4792e09b66191d01183cb85c11d605ea8085af6668956a2fe15689e4bc5b2e5c074cd1e2c298a9979a6cab371bd6159a46ff54bc6f659180cb289b32ca3312725bb9654f231adc7ca97856c35289753624b8278bd5d250eab4331f5b2db10b549ef12cf320292bf1f2bdec99202ceb21a53 (by decide +kernel))
    (s 134 (k 7 8 13 0x132a40f1635d54d587959af11b753d2b2f2660817490cc0f147baa8d7eca5f83e2e72f590e860a9751a803ae2f7cd177bc1d3d0b41c654f93a262f619569993d652bc3d0dcb255387095cf7adb285b643bb651927ca7ad56ce5ab42cab82f164b9b1afc4aa9339cb2d26604cccf9e2b5e8cd154b73c5bde3dd9cb5f69f8264702e872582990e10db22b37daee548f2bd5d0ba659f3b65f89403d1a66cf0e18f2c69aafb700d4097cd1fecdb347b1624f951d3325b2150e685e5c8d33098e192e1ea5541b5699864b926d9212b85829cf97946f70ca1f29d634cd68ed523e2c1dbd2f553eed7d16f9d5daec72a8537d260e14fd7d699f178df36c2cb7386f242aade43569590c5533c59647f7197ada6d90e60302e9273647d90ee60b30ce550695e0c2b (by decide +kernel))
    (k 7 9 13 0x10c21dd784b76fc5fac39359ae8e87191bf1533470e643c5b1b0c3217a151d83962a1494c5204476bc66d92cda6f23e219bc785702e8629c019c2d6691ec0931582e7405b0d938a17d0c540ec372d15d610ac4b75f3d9e0c1aec902e8725eae16b211e6877592d923de10be4b12f93ab2591fd2001690e47e993d19e91af974f21b8e8694debacc3a4c13c78170e0f2b5629c640e19fbc6f42f468addd96cbd54bee93952643d1b0cf342d29a67d7a9b25ef3a7b987c6b9d3c698485f168f127bca78b02c4b5ca1ec90ee35eebc0d55c7afadd3ebf54ac2b9cce6e9a1635a6449fae2f16c99beef62424e9e1401ea07e27261cf9337f266f4aeafd4296039fd699c2048531eef99e749c185dd499f161346ba51ebf190e86ca7dec25fa720cba7e3d73c797342d73a78ad146ba281794e36198c7698900795e3e5629caa531daf7982e7eb2321a2406bd413520a76f02dc6595295fac6f6c80db3c7f832e29148aee6b21a168b5e3b57847dad13be192f6f02cb207c481d02275997ea70ae4ef93d7392dadeb648777231f2d77d48dbb501e72d7e96d932fc79664fdac86858968973ea78fca42dd67b8de5946ec912d0bd620d1289438d63cdd5d62998c529ddcbff03b8a48ff5ce50f82e9902fc6d5b0e0b (by decide +kernel))))))))
    (s 95 (s 128 (k 7 8 13 0x319bc003270a82e17088910bd0e1b3e17ac2b05a74f7d53d329a6a2006632c997f5919642b82d07e936feb430a23d558d901364e6cc29e9f264a6fe4db7abd2b8a6666f4a23d0e160f4cc6ea17be48705f8ef3aa4361252903f6f86cb71c3095270ccc91f15c664e29de6f24cb8de5a92f38d13ac8826614fd5478bce97ea4dc010dc7ea97b0e47ea610fea15d1bfa58603fca77cc8832f2099e64cb80df29590e878abdfd408478fd4b2058892c2bc68bc0d0ae040670bde23c6bb6cfd5fbc8e4ccd9b004af704f8c2b7a763 (by decide +kernel))
    (s 131 (k 7 9 15 0x6a673c91e1285d5473c6068109de9f64c78a17c73bda278ee6a279af1283a264b0913a16f5ea9b17ea17f9c4f79f398f146e0557a0f593b240b21d8f16afa1034d92335baf0de4e15c734af142ff503de9f9c4feaf5c8fe7319a9911e39a2cd79d93e7f129702685896034bbbd725a07bd7b7df3745ba257a724cf204f4f5cd989f1716d778a9fc5acedb94d1aef598f19bf14acf2059e556467902e9994d13f32f5c46c94bd54099d7e5aa965048e54bb9f7e488de9a971cc0699bae65f16f28c0292729359bc488ccb205c7391de7ce226f81a6c460148caba4a52ac7791857059a43bc724fc499121188d311b6dca69b79afd44f624af1f164952e497a605813c6af6489fcb4ca84c88f1f2e09b4d90d35e94be241faf9c4f106301e2e355de6399ac17a592a5fc913a5e0401d8e598a5f89785f1df6f69b2c4be0aab29aaaf40266483c65be32df18e7e5bb34be32de388301a13 (by decide +kernel))
    (s 134 (k 7 9 17 0x1ea873aacef7349a89341d570f26abba719266f2c86d36eacccbca66b19b25cb26ce470586dc3f142bce50b0da6c56664e06f51a50fb5dab26b19b07c973648eab2afd4126df8b1a01177ecf9f9363d26a251ad39b679625fa5d5f250fe4cb352c66a17b7ffaa17d268301be4c7a81f639596745d564b25cd92bea4cc08f9e2a284e5ba335556fe9926097ee9554d19bfab4ccb0986ceab92e53b78026e7340babce6c9c527dce6d57d7e11d0176346af42eebd1d650baa98c132dd0bab7c5d1a678f1a231dc0b21c96d34368933cbde61a681643bae862a9499a1a34c9a6198aab79ae1562572ba3f2fd61b8cdaef839a9c8e5275a5e426449966554764d54bb99d08f9be5eff3a110f8b46c88dc5329e27a2e6494667cc525cae156882448e98268e7cc8605aa8a61b9a428fce4a6b553ee04d5203a495fe7358e6f946e034ab124b3a2d09856f3533c7f560378f023661378f02d1826abb5725a076afa33182755a939438d0066cc94e684d366a581cd6d17a314e0fc52d4c526cf13890edca7d9c24bbc27c71ce49933aafd64f0992629f3b5304edf358901826c7aad5c0e85e8eeb25ba5c08af9015bd3 (by decide +kernel))
    (k 7 8 12 0x4cf5e7457bd006e842ea745ebbd75942ec4e5b8578a14c5d1624b38e497ca07d3c3fde143feb29a9dfc7cbe72384d42c12a5e29a02bd27c5a67a993f5b248fe329b2dc0f5942f4634ca68774ef0bd38b02cc6eb75ccba22401a43712375be73a93956592c8a4bf65580d127ab05d33270e6430ae0b4cf1eab6108698111ccf2b1c0db1dd198a57bf666b620a7a8d6b9e8c49a6556c210d3c9b148ef2369a1dfc016430add4c854c496e891c0f01b141484e39c9743 (by decide +kernel)))))
    (s 92 (k 7 9 15 0x72ae45bdd7081257840fbaec69b6cbf8495d95cf46fca5581f75a16990491762eab458580d7ac2fe2c152fa2baf87bd3243b8939723e5b4c47466a8d1130bc0b4ca65cb4cdd6e9852fc2c1245c0b0af071ccd2a743d89caa60f519e6eb62ed36ce3f95542b51da58b94a9c5364edd8b82c53e7e04481772e4ac61cf339962e12e7ae52f92eea12e7c96d6ab27a375b176302d7325ca27dd752d2c5f8f172ac6ea8714cd1c21cdb902ac5215c16f5fe6ef01f90266983f2bb7bbfc64342f7255fb3c0681755826aa2565f974b6abd2d7a68329a8793fde7946e958cda19280d03d150c86158a817dc957c57cbb2d3395e7227a86668315b1b970a5e078aa5e15aa9f7d1c978b092bde904e1365f9f09f3c80b30b35054bc07ca43b1dd71cc46cb77a1fe9257bfc68902f197202d5403d7634513c02162345db8f26bbaa120f172809ca4794cc1dc839093b252bca32e0bbdb07a250e049003f503fd14dc6ea4818a6873932c87eb27d67a8f343f278fca7ae04c464bf7d17a593c912b847bbde7902c9446030c81529af8f0b82c2b9489e01930984993527220b42e39b0e320addd86537a03fa81c86aabde4f41282ce11db75b04e16f4440af73e97af72f7f8c46ca47b3d552bbdf8594d627bc46ab8791157cf446b467ea0761817631da47450eeacc81b16050f9c523b452cce07e9eae8cc820debf543fb24ecdc964f0903c2b526e348e4b2332e0d176221f2b71c2eaaa05f13b4f290fc79494c6b82c8b (by decide +kernel))
    (s 128 (k 7 9 15 0xf4a824aabd05803fc9245991331c17ae2a80ade82a6a8391f661b83474a4d7eb79948f32afa0d660c13248173cc12191e64c751609ec229be47bc8d1a5962b5c6ab6db9b0fbd4d4ac4743e51655253327eaab45de428f4bcc93479257987ff176ab64c155bfde115499a8f8b318ed4bf97976b02de82905f8d922dd7bc925ef9a38edb66a403a5b85e7e2429f2a53a2ed3991625799e2151674589329b69de7435458958ad29aa5f29f2eb1600d66d1ec9c6d57e78cdd63b459d1663148b755f38ed1678a17a505b9d35516ea35e7f91da2cd063b64b82c6b11a15cc08d43a0d61bb5a73b2f32fc657e28dbb8ad32f2af4feb5da643eecb74aa91e97f9253e05315bf7f8f198adf3ca8534e64cd92f95e63b4c78a7c51578d78fd42bd1c2847ca37dd695f2815e768942988df221f263bac0763 (by decide +kernel))
    (k 7 9 15 0x4cc37aee997a41bad53f9e73eae309a6df0683aaee956faf250b41c1fabaa74d33079ce9683aadf207e04cc577595603542161fb2adfcfc7937a4d24c9aaab7553a4d7c5d89ca1634d19be72a3c6adf92add2bc198d321c7ae3c26cde8434cf31dc0b92e52f7e4dea18f16c72b1cc326726e85dd7435515327e7d542c57ce852395f3cad8d0a41e50a87ebe742a6605f2da7faf01aadfaf4cd0c69c0d8bd56877a1c8e532066d0c0bf2cb6b728f8efcbe7a0da1647701f2d1f7ffeef2ae5debf182a17c5da5fbab755baafdd59d0e460c2bf504d5f2342f3a663bc56eb390ac3327708419e2566994ca9f831e755a0f578f1a0104debdc614097ee4caa60cc6f4e961927c4c7e639bd3d5a27d066af819b73cdd724cf8e72369b6c6e4377e50cf30ddf989299473ce64b2932e3bd130ad2bc57ae67f3b266f951e29342d332be3a57ae5cc447312ef28713aed714705c6df7cdf1314d86f5f849cc537e6f4cc7ea2033200685743320ce64b98643b88cc71cc06cb875eebb4db82e1f59b4d7ca3793a97f9c18f341e661bce4d9c50c62953ef033793a77951e17f914c0d0665c16c3 (by decide +kernel)))))))
    (s 116 (s 102 (s 95 (k 7 8 14 0x1088d93a1e99d2d17c92a17cf8270ab4c07881d1dad0886c305a87c27af5ae03210b74e0722de9a28803c2952ab1f464392d32c782e51a723cf458219b258164343b815642b359bc3b8882ed68909e4be2d15ae07916e3864f86192f8b05a0c2a63a28d3329a0721c58572314f5ec721a074c90e4b02cf24376f6201916f5a66142b3ca1f0943dc9b276b0e6c9b099d2d9365850a0580f46881fb7dad0a71942d3387c9e5c7a2b3b5a55a3eb25a9ecb84b11ad6c955920a23d8d16b1c2806798388d638130085c73 (by decide +kernel))
    (k 7 9 14 0xcbea03e553f1345ad37573f8e8a0b5c3960365dae57325d4b02f522e2bfac718e8b1d0e8ad372e46998ee3405cf4cc7391c2b5e4f02c8a870bd34c8de014f348dec3b5a2e573c06a7b05a60364f21b2346e8fc4c81f25cd643c4a80745b4721b2ecab81fe78bf9f1dd0e47d9a2de3b80c123a176ab5e8fb5425cf1d69e968b5cf65f80d8bc597f2791da69041ee569ae486bd6c51c01f29f723a170312ed43969b3ed6f1c8b4b62c281344bdab1f04558d6c90ee00496b04f8c78534f8cd93f763f13c1896afc82cab1adcb65f6e476523c324e16607246a5a3095625c59a48e1df871cd470b1d3299f2c69c86524f5e430bc868774261f0ea6e14f71bc8b29b881c84964341854a4152329a537efba6297a4937cfdff95e70f5f0a0f46159279847d38892f868fe58b1a22debd4b2439b25c897b25976c346aa55ea87896235aca6f1df2f7fae8d0b8573b1e537eff5e18537cc9def53c17bf8685a0ed469476ac7a3270787192a614d183dab0deb5a6f953d0fcb42146b850260365db96996490d32b9f2c69a64123fab1dc90b9268a771a6a5c2a4f7b1e1458654d32e5c66b3e58572301aedd0237e2e4b42f728ae14541bd603547c38e763 (by decide +kernel)))
    (s 101 (s 117 (k 7 7 12 0x79bd792dd1dde442ae0b6086b133cad71ae15b8df2a78542008bb3bd66a27ecb1f0a14df2a7913d627b19e6e969b970a41948bf0ecf5c9e5fba2b97f7da90deaf086b1a6e902dc6d9c5726e57480a80722667cfdca968b9117631190d1bf1f2d7257b8e185663 (by decide +kernel))
    (s 118 (k 7 7 11 0x1d2795224f17e46b6753e2b41ca98d907789185acd64f14e5f0f72d444555562d16a9e83b1ae58f02282bcd54f43d8da8eb11ca9ad8938150cd2a7b12590ed58f31ae54b6454f7244659a328733ae060358816d669ad6b982d4655ba46ff2057a5522637f0cc72ab7e2b7fb3c64edcc879f63a551276ac2b (by decide +kernel))
    (k 7 9 16 0x3a54ee7d9fb93a7af122e65ea57b904f4a57b970a27bac068ae4cbc5d234d4be08331d6d2efb57781e600e6bb79d79945ab32d924c14b8caf73c169be92dea972eeb03e29d2ef03fe5c82b32d1e057a2e74512ad6b6ad15bdcaeb3ad8ba55c99ea5c0c68382ed76f7e424cb2dae782070ea065b4380bc0eb64ad76ae772d470795f0a43f2b7a2b97c3b3d723df4e6932225ab1f04a31a68991100b05b84a480d1a2b9645b8e977244fc9d51eaff385f0c2b318d6b9039074b1f880dd6cb882199e113dd626703b97b91015f9634df2804ee78e64f72926b913cad26ee4e3338d352d06adef901a91205a5cccb9511046e5fa89eeb91ba473caf7ad3730ae56e907460d00d9510a6f7e2e73190c8bb1c27577aa60e8dd743ccc13cda39d5de2392d183b500d13a305a9659ecc0c499307927c33484d2db0455c0f112ec48cd2d7816e374f1c475f41d20cd007b8d97c9d3f5c30acc78bc193d5b8a563c4becd5e6ee49e385fd5b831d2d324ef940014bb1f2aa58acb548578ac0f15bd7c8c0f75b9654d728b468eb2cc11521a3c96f4292aee359a034e86f82c52e72a655c0c469a76f81ae4abb17a79a797680f7a8190c4b5c81e161598378934b8573e000dc6140bf7e2a9fa3738510cc72aa7c2856b97a3003857bcc10ec6b9f53af8fe9dbdef30032175ad3 (by decide +kernel))))
    (s 117 (k 7 9 16 0x5b3de892b9719240e2363a9e16682b12450ae4c4e036ae72276ee7c1203ba4cbeb45f58afc09201cf1a6e3b5ca9ce500c92c5a791311b0e141ba0d0a01ed48988c868331c377baa9e578e58f75893c5d3ade01cec7756eec013c783c306ef66764e1514688bc322ca67354f22b263cc16977ccb8c0b2198c6bc58e14885723b502d126e446c30489d7815bed7c83322deb648976c8718fccc2b5f6587029b65eb11ad6f9700f0f5315df28991a970a15df323fafd5862372cd713ee4324a9c2806243f2d140e0e5785b6564c86a5a4d05a83502763836fa189dc87c3457c91c72d593313917ea2763e5663b1e2e7983cf1dcf3cb9ea5c8cd88bc7ca33b0ed572550314daade2761dd675be5cec2ef6505ba760ca34d4b6526e05820c337e27715ad4f866321964cfb0c7e2b97305932f33a5635af520cd63962e640b4874cc0f05b2b6352c29e235fcf9563c19a0a62358fda62358fe581604f12b7e23431e2609689eeb02c06d5a17b9d3b5f744461b9b3c12a70e6041350e6c21c092099eea391b130aecfde4b27c6efe1d1300c371baa9d93f5e2b9c28868a14d5e2977cc88df835a703b0cc654d15af8a43e06f5ed7b0d172b85723b5e45fe4aa0e245962e256116dd6c39c856e33c9b76109cc80c06857990269f9901a16d5ad69340fa942feb328f5e806b8138d1285b0f33648f1e15e281d0b6adf2000f4e5d3ab311479e646fd2634b2e05c59110cc6f340f2a85e664b8138f3205d3345f4ba241aa5c8d930b67837438548feb9503a26ef42d86e5ad3 (by decide +kernel))
    (s 118 (s 99 (k 7 6 10 0x2d4efa563c1e878275902be064b0188c9084b4499f3945cad8e8464830522257896385191108663 (by decide +kernel))
    (s 95 (k 7 8 13 0x4a4e8ec0396d36f850742e961325e7b9883c1343feb050503a1675cadf753d538581d1b1c660bc1d0bacab0169567588c7320f320ebf526e2303e207359399eecd55191d8c860a05c72031f2c698e60e014b2c817c4072342d869983ca4070943cb203f2cf2793bd2b3c9de03dc99e94a2527780e99a4d838100026ebf558d10221709052b3afcb9185609652f2cad6235545a038c89f1039d65903a17e58d31c883bc0ea5e265ea20eb02e4b (by decide +kernel))
    (s 90 (k 7 8 14 0xaa594bc06ca85a289e4910ac86aac79652f01a10ad03b1c86996da95a21790d13afcb1a6637c94e8106b100c4e2aadf449e432520c77242d54b3e5e277cd30380dd390c7285c9354b9f091733b962c3d1e26df161ad634d4b74c1e11ac95c8e7829d7199e62495e2035550594bc078fb703b1c86ca410ba678e2c3352ef9b44e036542dcb45b3e8a2a12bc499a88c2bf2d173cd48073352c80c87970a16a5c8d32e913b9609564b48e2793d571ebc8663652249dcb01b279511b0f46aaaa44c842094a12deb304aaa0df9aa80c2bc4b354d2f74a9e75e7a148d32a911b0d6be1caf67d9d656f61e5a9d16c5e6348be2341b2a5eb7b91a89d87c3a52ae940f37453388f1294e5a8fd44e7580e96958e8342f2b (by decide +kernel))
    (k 7 9 16 0xa5e5a6e6403cde8358fc33ac192ea7811a5ca46994cc8d102e8669f3df6f9ee780cc8173e0f42c5641a66b21b2a91065f63330669b287314d95aad6004699416859d655c0c173f6b17eeec21a0622573e066503683023d2daf5ee40dd07ca4381a162582c923f9f65ba499e2a4f264dae976a17cde7587362d7317c345e2bcf1180d1200ab8ab96291a2385745a268ec00e2a080c8843948a953039d304ab81c1d3f0d8b8572079198d52f81a7cfcad060ccb691cb688ed41487085f2715ebf2b7668b50765a258e272660346f32b5b5e2c1e39133ad8b64b301cbc4f8d1d8673b5667e5e3e7890ef9a6b5c217e1ec9d02972e2b9cbb7068bc579734ada5440ccc460386cf5cc1cb21c6230e470b00ae0b2ad5403b72573e2facf97cbd8e4c2572c4674d121e7dc7f14da27a27ecd7335c317610c39f170d2a53b3b562f7289dacc906c4d13e7cd1139dd48c4d10e6893a395d0f13c24ba5b27a2caf3c38e595312d466a0713e3d7827aa868ac321ba46f42fd40e4413aa900ad16c88f0802208d11aa3b0d5390c2bd27c5e284c764e250f61fd78852568371d3a97018ee9f3d56061590c69a2c784b9c365c30a9687c2a311e9dd235c9b89d8eb58291c2be182a7b2054f64e581c550124062a396193325aa961e8d4e23a54085e5663 (by decide +kernel)))))
    (s 99 (k 7 8 15 0xe973c29b93a7af103e8e9782413a4f8f04eb8278b1a7c1460b729168e47e522c2833f2d268536201ae78b28cb85f232239134198cb28972d4f4a25bcd84e9c65972eeb352ee073231caa54a9d76228ce6b9e578a81f759d6c58a54f89a581d254655893e68e8933d8657893960e5ea754b1c1caccb31a0e0bacb1e77ddf4a8793e264e0b1fc3a59383351a2443212cb264ede954e884d93f0ceb62eeb71d2a1c163d46e94bc4b7593d053bac9e831e75dd6e5a251345c6827f3d158ec5a9c18ae89a1dd603322218ca9ee5d3a36399cd307cc99d1227bd6edd898604f328931997f97489ee933dd3619a60e6009a24cb41dadaca4102d4b815703156109a3b072eeb3ad0b (by decide +kernel))
    (s 98 (s 120 (k 7 8 14 0x42c0e2c4e9f3583c363f06b1f854b44991f24095314b3712f61f15c214873567058d68351e1b1cb2070e0902ede74378d382d0b8cc814f1f2819c335271270c9775e2c12bf470e4b7ad94157935276a66f64e159b9324fc762cb3071a93a2d5a16cb978a46fdbdc7b93bf8624eb33c0e0055bb78701126e31bff3b79d0de2a079ee8cd9439a1705ad6ab413e710de34c11bc8b8563f0dcf8b78f0787e9a3b0caec9b3c1948b7180cd235cbbd1ed5862b546c2a9766764c19391be0b7190c1cbf82f06fec9d32f01a166314b1e548204e963970c7f5f5c66cdfe68737003426bd6691ae899a7cb91f0d55e9559bd972a410d70ae73180e128c1c6a898283702fe5c9f28b3f4cb45d17cb52e4fb9ea053ad87c342dcb (by decide +kernel))
    (k 7 9 16 0x267132361c7050f0278af7ed6278b1ae1322e52b75af56a7795116c16e3f9af7f951397237c81df243e542c66c9dc70af5aa81d080f2204c8dcba18e593c7810df39dbe727580cd9b7704b9f27e396d7395072bdd3327626e5bac9635ae4732580d4b1c97e14ad373619664f64c97918305eb92781f3590cab81c367b87be4f2a6a446a100dcbc4f1e8fc53ef256a54f162896b8d87a5b16997a5ae59ee2350f5ad92f5c137564ed720164b8f95eb9afab4cb278b0e60813d4728580c53475ad2ed68b72e0625a24bbe290d1285b05db0b479adc70f1e15aed2385ffce142878f0ac39faa1ec74cb1e29e4d9bfa8384744a17434c8716bb50afeb85d28521e2d901c26f5e4c21bed44bd685c2cd710de8b407a5d7c28110dc6a5b246f4ce96c5e8f14554bc5818ad96e00e897bd0bb50adcb31b2616cf853bd6915cf641c72f870a1c0ad8b89b6a55c8beb5a59a3358819912254dcb0a64b5cf92c212337b572dc9dfc792f7277c9e158f35cc9728a58677f1d8b09ac414c19bd70a77f5454ee8b41e273cc97abb24e9bd763b1a70f2972c77391663b1be48e4782ddbd57460765b05c4baf2221b0d152fd7e892e140fa58922649e48f9e60cc27f5c2857b3e140b42d485116d62963e291c8b850afebeac533982c2839c2cdfc56215fbe96097007a371d669bf10a7af02f723dd0a4e15a285723c97e2454bf5e99d181725fa58f2723b80a22deb040e99d3d3304feb75b049939a5cbed7174585e1cc142b08e97a35ad930ac9866a4d9335ff1330a97e3c2b0e70b9e28b5390afeb9cd80ae47878b4bc52ee03d198dab (by decide +kernel)))
    (s 120 (s 94 (k 7 8 13 0x172cb07b9df367a9e37bada67a53e06b5a6d33ec41cd235b972334c9f14cfb1072e669466691ae86ea27829e769bb16f11a28826ecab598d94c3ad1dcb659393196948f79cd4806ea647035ae0b61f2e2bb713be46f82dc6f96049e125bd68a3453dd40b656afa7e198c870f05481eedd0699604c7387f5ce1305e0a5c9c15189b4ab03e86c007496ae2a0373d36d1d6b03c55d453400be6639a0d4e0b1aceb457be4f34a942548699e6470d9f04600b71a2ea05c0017056446e5993e24d32382629824674aec3bc0b818a4f2cdde89998ecc16c35adab (by decide +kernel))
    (k 7 9 15 0x5ac280d4e0e25aa299ab513355e0d903d540fe063a665cc106c7705f14b9cd607a48044bbd1c0f21996740378f53bab9f679d6c5c172a2ad407e289f5b850c60344cbada47dbdb214c0f875b81e6303a34dc8e079968991d6ece964e2953f86611054fe1b96a795a5dc1807a3c90a81e070786e3752ad1c7750651c0f01b9675b1654c132497dedf23af168912c35bc49825cf2a62b40fd4c1727d4c1f433499ec3852a22d83d2e9705a8ea6c1e7374bbbbd2963981c2dd7ae28c2691e5409a47c17cb896a75c02ceb9adc64b473079d1a692d5ceb52cd2e734b97893ae25e096bfac16a57232cc10ebcf038b7c1e595bca9159660f71b0f863926f242b8c31cae4ec9aada3c52ad919d303e922ab7e2f96645ce0b1caad72ed64ea5baa9f434592b2e958363f15e617349b35c16697255a381654ceb0182672a39ed4abbd0a98c133da95373b33b26f98a23c969cd56f6445b8c130470ea45952868b84454b37a551f4392c0b0482609c830c316c33772a51d5b82545266aa4734ab91b8e0b218d6594bd6f85b3d6f0a6f9ae387ca9727ca7ac556f75be58aa96446be7e56636533e9c725dc48352395d3ca89d6b618e64f2ab7b0d46caeaf5c9fd58675e2b7ae6472a2761a57c3072f2ee67953a70a6711a8f53afd7131b5603c7068d76b27bad0ae237ad95954b7c89f4fc375a15c4e4598c8763 (by decide +kernel)))
    (s 122 (k 7 9 15 0x23193bd8f31a779570312864a0b974e54c303b57e9d3a9d8e42940ed5fcd01b079b7566579972db641cd1a965934d6699a91de55c1f112f52c78d4269b8dbb309b4706e034460344f05f9613426b137c83334fa5899560344b52d468b1c458e468bf7f5fa963c00314e8d8cd28a8ce8ab61a290eb359619260b74a1c28c5678d31391f0c928e9dab02dc68b109d8fa73cc4d63d4e0306ce43650ade6d1c0ea713f964b71a1e2c352c69c2679100b06df5d117e6a7c5739e44644f4f0857c304d1d829c8827cacc6e933dad8e96959780323f3dc15703a512d152e19463a54498ec68345d225b268ec0c60b4527456180d93e550ec695b243b8a85e63a5ba27751bd5fa62bd0e460ba454ce031a64a1789e20134a25c17094383391f967913c92568e271a7a98631e14251ae46a5cab1f4e14aaaa08bee49b2d9fccc130ce47c307490f89568e18a89fcf01e56a3451a2c1e1d2d300fe083134751ac32ae07883052096e12a97434710ef05b0cab51d83adcb (by decide +kernel))
    (s 94 (k 7 9 16 0xd3a79952f976a0463d73ddc57cf5ac72e7ae64fb7c17a5e2b13b0723972fcb32e06258e44e0be79b75bc2bd491713c93ddc57460b5ef044bcac19925d345fcbb9ad6508dcbb1b2f678e44f4fb92ef49227c70acd8ca35d948b816e9cae876ba7c4e9c54b988267a970204b4499f05d2a93f71a5ad8663040b9916d83de852e58e5f6b1793c16379903c32ae06e91c89e09cb4b74a9fa7993a786c5ae4f8a7e9e643922fc381896397bc4e1524e913de81cbc19ba54b849c124ff1d6b072b11b976365a8b75dd2b5b1f86e971a7c22fa7a96099f63cacc683452573c162a0789f27c108d62ee783e47cbca07c1735c0f95974f27bd76365c68be113794937a1b0748d352c927dc28640a44c0b5da17a6d22efdcf2ebcdc97f996eda9e8f866321e276f9bc0e0f0d7327025272e80f6e299ec5f281ee5f940f1ac074a29dbcc9c62972e0b05958e0ed302f8292d655c0ceb3482e1f0911c9f04b5ca99585bf1c4c60345e6f64c3c2f82056005e5389d6035afcb1a7ea2782f5d381d11a66352fd44e8d375a0ad52b7c17238514af32cb2b7c174903a265c2406dea91cedf3cde9132dc9c132c81711b05c07e5f64f949ebf6f474689d655fa88dd9f65526598d868ac76275e89d68a748ac72cad7b5cf31cb1fcf8ac730c0d3c00e409ed324c003d337ac73b40a002cadf0332e4b02dab (by decide +kernel))
    (s 90 (k 7 9 14 0x62140b67b8f7120de45c2c9719704c12122249b95e2324af34057e912e208b84469e4bbe4469c8fc3c48b92debb522b592db21789364c2b2439b160b0b0aacdab2a0a60f1ed4ea4f2262c155b950537ac46b5ee789270a387bc8b29f2eaf5953a5868f870b0a9474f580d9235c92152353b77057616547c385856a1de44c736a95dac5e0f1c899d61cd8b8ce8d53915966a1cc2983c7b52ce338e1cfd265e4ee362d575ba24bfe874a82614deb11b97b94bd7297b500cd468870c29df3697760ddc5798aae580c828c47e5ba4d5008cd4072348b90d4b8595463dc469e14ee15ba74ff78e44ec3044e95aa85e0b6cf0aec83311a321d8ef163e2b7852e6a9b04ad948634f8608334eb9b2e1fbd152e4c1efa34572dc639f4dd383f649be9dd69f7ece9c9ba5743219104645aad939e07854bd56881e18051aa799f40f0d53cc1572c06a7f2c974e55a0b85311e5663 (by decide +kernel))
    (k 7 9 16 0x350a16488c5b9f67c2c1e158b3a7ae92f35c9a385f522726234429af32e934773c4f47a5e44e15d2d50a7df4b1ce9ed53588db3c785739d10ae4118a8d72272c0609e1a8c173dcfb980396188f524dc87d92a63ade27cae728906fa3046bfa9179439d85bcdf8fd67e5c2b170a14c46091f94e580d720bc5e519608d7e3c4f6ac5e9e8b391196d06fe590d12659134198df264f9325ac06b1dcb539a99e25a26a6598e5407e4cb3a6adb267e0dc449ca9d344cee7f178b1351ae68e9b439a9cc8af45cf8b004813602b344ab5adab3ad8ba509aa7f051ee4c8ef2ac48b2b5d28a97760a346cf7532e8f4ac32ac49cb84cbb267fd74ba9e3c6be500dcb31a0e0bd9a081fd8cde0677c224c12679de29f3c26b8dcf09ae775b0dedeea659d7037da1cc4f03ad92b5baa9f4292e761b96a382caf55f573d72ddecba5b273d2b018e60701cb32cbc102996e4898d30786b966e45a0f72e91a6450a830786a371ba4bfec7c151fc8d47305f5f17c02b04bb853d524bb81e659162f1ffc3487385b242817a35e7392203e0a8e0b72b9cdb268f111017a352f06d1f04a32198c6b (by decide +kernel))))))))))))
    (s 101 (s 102 (s 117 (k 7 8 14 0x139da0a09c299222ce79c58b6806d59167902138656b8576a7932c1953719e7ab89c4f0ca1f0f10a358e2585679666aa9310490ac8b7afd5539403a2b4d470a2ea431a6c902f80976b85f4f17e2b8d86495391f15162bc4e5146f4030cd8c47191afc110521d2d96f0654c11a458acf2d580464598ed4ce65d9b1a2dab8ccec3f533a9ea117efd903c09d8c476a0b4cf15ca88c0e45b974ad9a5aa6d4d14f223a52a765ce5ea553980d72ed7d83074db3e7b6429a0c4ed96e4022dd43b9e76b0c88cf2d5a32a603aae10a3ca1ea8d9c2e425da93701baa5cc8614c3a524d8ca9c73 (by decide +kernel))
    (s 118 (k 7 7 10 0x12b4295cb25b076a45b8c52b19e4f38de68a5c568335639acaad39457a5f0e5654cbc5b19e409ab0acf347aa357352a5968b406ea973619a87792c1b29115a312c926a6382c86796bd0ed943b0cf254eab (by decide +kernel))
    (k 7 9 15 0xeb045aeeab5c3992bde238380dc3c462b5e21dd8ee5a8c069a87710e321af582c7f9205a6e5469664e58960b24c9768771043c40f0b128266c2c774ce10eee4bcc7327e3b832c486c4f070a932706b913d870d4ec91bc02d33192e900d739851806ac33f7b268bad2333eecbc7867ef1e669fbf4233419e673a746e7ccd2b91e62906fa7466836182090cc0257e0f3d01803c0e7287f4adf0414d2e73040275a60e9be506036ad144433b02944f6f44288cdf2a7bd76311caade37b2c0c3ba89cc68a21ab0183a71097faedeaa37e8dc842d6aa234f980ec645d56ab57d9cf357b5627bc8941d43ac225b035ea01c4663bce26303b57899f1c74b6afcb1a7899cf3a71388d038d617367558e44ef7ae6ced961d5724c9367906cbdf098c464a2703b5f558d352c15ef2064279a6f2e5c477972e27dac0ed5f16c96490f57a9c93989ed92498ea8f9cafab936bc0feae5df29cec623844f30c9312a15c47635a605faf674ee53cd19eed58932a2b900d14866373ca88c66a501daf03db2f58568a076bd574ee4200f63aac8b92c46ee74b210711b07d26ac46825789696420f62462954c9711b23d2c841f8644f9fc99783863234d18bf868d290d12165b8a60c18bd123ab77eee322cc60358f21a57b08bc88c7cac789e098f4b0c9972ab5c0efdc084ba5d8dcbc5caabb576c850cacbc580512c9761afcf47674ad720de16f1763e8c334961a8db6ec752cc753552c3c1035cc85563a96b906fa306456354b1c6bf9ea963a96448b836ac0755953 (by decide +kernel))))
    (s 117 (s 118 (k 7 8 14 0x1099cb3641592d43b643b9d617d51b325aa7ba5cd8f3277966a9b53ccc97d5eacb30984f8ec69ccb2d4ecb6cb64efa2679b2c2f2ccae8eeb95ebdcb62ed6136772db3b7d9ceaeb266233cb2439dd09e56e84f44ed656ced423266c325ae51487e12a5c6390ed50fa790b56220d4a32553e8bf90d790d9dbc801763040b8a5ab3ac4625cac25af6a6c555e94cf65964c0812cf24b4c7a3618c55118f6cd961595364b24d9da987212d8213 (by decide +kernel))
    (s 98 (k 7 8 13 0x2da8b436e96f9dab388c36d80ad150b91f092a6038c90c0b8cf5e491186d2ac015b281604231384c9d936702e33f7c2bde07832a6e355a19608345a81c78b179570ac36a00da81c6088f4b0da4a230ab1a4d10dddd6f7131bbb0debf5499b537e6ea55a8be21b62b0a9ac09f65d62be00af1c0c1c4816aa1371e9603057ef81cf1368b8668b89d869cdf255c0fc115f670f75be5bb89137604590cc72a87008a204d1d2d861b40f30459a810ea15bb817b1c243b9e40b31a588dcb (by decide +kernel))
    (k 7 9 16 0xb51ca717b0d02685c8f8526e24c6f3574b1f65b9ed913db215b93d60b8735f3c28d581eab84be6ef05a4581dab24b1dc66ae5c258f8027c26eb04974b3a7c80dab7afc62374b25cb9ab96036199ccb93cc9d3750cf061a8c0e441182e7ea6eb03c5e0b40e2322cd7fbba7eb74e8c368f7454fe0c58976a4921b52e46ba9ed9c180ed48e44c461b449d7e84572e2f0dae324864064411b0d060b48ed5c36a9ee8068a9d0bb9e1e39aa130ac4b24a11cec344811708162dde0721832272fa93260b171c0e4b419a5b9623f192e309bfa80d728703b0f72b9019163598e544f79361d43e7c5027c97beaf53f020c46e972e15eaf0a22d73097abacc09df2f798239169cecb0dae76cedf2a8311f64cedcc4cff590c99b2416cf7cb73dac4a0c46c5e2e640ff3d59817ccbd35627dbe554f5ce0e5509a0f56ed3df0a63218970b1fb2e7f65cf1a605db9b0dbc8d7026d5c289dbbee44ed5e2479bbf9302f0b1c944f0a277ee04c83737c8208d3260136acab744f1252188136e60de409b565cfb3a301d8c9692d03b5fa322056bc0e42cfccc560a076bc4783c68ba2db7ea6bf1c180d86a35af24d9da83982d781d1b188c2b0cc5f8d9e89d2e1ecb63cf203dcc802ecf6689e0c4b71d2d51abb261bd2a73a56a765b262bbabf31bd92830e65b26c6c5c2995291325216312c33d5fc946bf18e278ac1074f8332c89170638bf361dd60331b64cf6aecb6592c0c3867af7552e018c15170e836ad86d10b9d9d1d8c0755953 (by decide +kernel))))
    (s 118 (s 100 (k 7 7 11 0x49bb78e50707550bfc7c905e4cd30ad9325cd7aa0fd7811aa04683026d7a0d3aec7f874b1ea3139aca608e9d57a5ee54e0a971cb0c667b4f6bb33db35c5683959551eacd7467aa45d2f507b50785856695ac3ceb8e592b46cd820eab32d923c1ca338cd0ef2c3124382a7702ec5e01b3f8cd24dd520c4763 (by decide +kernel))
    (k 7 9 15 0x1168de654a17f9c6a6fc66bf0ceb3491d06a1ca835c244c960f239d6694391c960f1ae12270b5793c260f61c26d669c24398576a636b9d05aceb2ae07397a93f95ef8191ccb56d41bf9e060bcbe3e02762ceb12d66d9e47d562e20eb044b80d3bc46c5ae57bc9729d66495c325d4f861f66cbec66ea5c3e5c8ef2b7acd61f0c19ae49689ecbb52660b176b35e2a82d7390bcdb9280d0acef1eec3a1059576ab4c4273205e0835008ceb41b2780d812780d2ee21869ccb30590c4b519aa2c9e43649074f96e993c8ea58d3dc89cd24353824722669a7f85ec0a835f0cc6b90ae513d560a2793c868b6af24c276f11f9634c95d3279d6234a9a2d13b093c86396020a955de516d5f8cc193c8724d7367fa221c4e4096e379a21eab1a6a582d1245bedfab804a4a6555a57734870d335c8714b550bc851c176f0ac6ab027e5c8dd2979658b84d32a9b92aefcf6bcda1584de512c862b52f2af55817632ca5ec72cade5961f97ab614b93a1c7327538a60f09726a394a9edf2ac79253d0763ac95092deab27122a6183bdc1f27259d623c540678e6c755aa66ff3997266f6dbe3e502677e363f2c1414aece79dbc3b9d603754eb04cba6709dbd029cd44f6355ebd81d7e5c8d16d9cf297d2d2957e5a660f9735f8f97cf0267581615b56937869f8b028f297a13e4b219a4e80b17c724cab1e0b21b528c14be7305d5e24a0cb054ee07b10298d83811c9c2539a8dac2689f944b219a89eabb182bdc102727849aca7c73598d84ad6c3862334f2f8cd6c6433aeeb (by decide +kernel)))
    (s 120 (s 98 (k 7 8 13 0x1b408c7a83a1cb1c0bc9cd572b4c5c560bde75f0ed7685506ad684cc6bd76be1418d558fd50542eb5e25ebdaec7cacded669b1ef79d623e572848aed70915dadcb0e7b360ea5f8fcbca64f12ae722761f53e513f6b7ad16a2db2e091f94e2b45b87221198c170eab5406e0b05aac1e47e98ae86b922d734792050248d36ca6c9038e74e2b618af9e0b33e526ef5fa7cfceeb5824ca06311a13018ad63c5f24cdc32a4f97a98339a1c96d70a54462b10891f94d111d4cc643 (by decide +kernel))
    (k 7 9 16 0x56b37611791fca65c7bb01181db2a76cb658ed9a665ce56af63cd603bca832ce87285ce84e2b654b23f51180d8b82e140f64471561640b8b9cdc8c8e6aded5c8c0e2926f2b03c3b021c16d941bd7d0c55a9b3e79d6430649d08d0e4b03c26e9fc015af19b2581e840593c15abb2c06b5e2a12c8566be16f582aa6d6c73f099b0c0ea926f25619cbc4d321378187921e6c0866311f8d13a22855357fead58180e86a90390a552e149bf44560a073a11e0c9242288a1868e033a11c97082e1ecf058f8af940fd583b0c188c070e1ccb319678fca07d2c8d56d99de2b06cfe75d5354df28cdd98ad8662c88a3a6a9aa6c5d2b534b954b95ac5f8c06e595395052f426ece54bd8bf54bdcbf2f97eefca07a134e614c57960e2a55816f96be4f0760b5b6d7af6b49af7ae44fe53ee1b4e895c0a18cd13c8acb49ab7b948cb245158170b1798fb25df0117298e132719b15b9654d26b370a12da3aa7063368f25816736cbc003c142ba135af153b8577ac11bd6bfc6503188c0649a38ac961415927af57aba9012394b28a15f3f570a08f068e5709a14c8b3190d2681cc31d5375fe502dcb8a60e045bc33d5d0895cac1c36a56033a68340ea311d5763 (by decide +kernel)))
    (s 122 (s 124 (k 7 7 11 0x36488b9b1be6ce4ad799ef981c5ec78384d9dcbaa6d5f12606fb2d26af70541e1c1318ded932e57af05c1a2a281ff5e770ae26e9dd2236192995331640575edcd8397634ac94330e9c430e154b31b2b298f141c0ff6b936b153f1c1a0dab6c99763b94884b9e8a158cd3e53302c4688d8ad4ba5756cdfefb9ae41bd28377cc57a3e2783457222ec603 (by decide +kernel))
    (s 127 (k 7 8 11 0x3b2379d4f721b159cd0232f140f8a75e207e54bf81d7f92a12196c589669e3aa8de7599128f72501c0d1bceb52e95fbfd16786e762f06083a38bc42a6afedddd374ead940a4b0ad94869960c8979c674b538f332be2f2201a96091e073221be38e43fbaf0ae77e719d38549635b1663c58a63c4b52b4f7214c487784c9017b588e554f24b9f06835555da607baa560c2b19ab403e556bc56c35c62a23856a0578593c6b8c98df20799695b287792dae07be4c11604c0763 (by decide +kernel))
    (k 7 9 15 0x62f98bf06c9a50be4bbf187ca25d67afa6e8a2029878362c540e0f281c2f12c39a217f28978046abcb345a76b35e498be52ac0359d703068b831592489ede8a67b01591be58fb7b29d71582c5310504603a513d26d280f69829d60cc69de458560d1f564b64ad70a7ca3590ec649dbecf090576f44e28eb138ab1c66d2b16336cbc0f1d970bcac38ac1463e4cbc562301c266957f2cc0d808d2ef9de0ec24b0adab31aa7966b324f866991f2870091440f2e67c14956c5897aa67fdecbc3652521fdeca7795688bf86a5d2bf7fa250089d7c362f07cb47565901e5b696ede44b2e466953e12b5e7b892b324f86336e92491957aa594e60313bd69da9df67b16290e7d9e52c973e521ad7dacb2c58162590d321df1790d1bcef5e7f93bc6f41e0e060b28700eb463c8c92447488d86de490af14da145a64324bf7c5fbb73800302e1acb1e24b4fac960783a9a07917632533d521de0e033c88d8387701a96492eec36fb3c24eb3219b67e25dd86d60302c140f5903ec64afdccbc19660ec3ce881f6322dab71a227d3b1e18ae890d1c96c98cb1e18af259937da440bfcb458ee923c57474725a9634c16571c6406e911a3179911086a37c421ce11be4fd1aad93c46158168e9dd315ddb816e7c5d3e361b2f5ebc80cbf5ba7c615f0e183dcd71a3fc64b371bc268f7227f5f56c9a51e6138e17399ec922761b74f57e374d178af0fdf0f003ad06b7e6e7d1c319552276311e0d95156b8dee321a37b9fcfc36573f9c06cb14cb673cad3de7a74593ec886991c7e32191663 (by decide +kernel))))
    (s 123 (s 98 (k 7 8 12 0x108a8df078871e2b58aa90205913d78adf0ae583751ee71c76b83b101639621573c0deb12dd44f92ef923816ab0f56235dbbd0960788c9367b90205e2da10760f921bd645d8d948ecb8f978a9634e3205ae4401d974e4322cc70b01868130bf1326a8d6ca64f38264e211c0d7204c078f8c6078e2835c80c09d8f54c1102c560ae303b0da105071cb0c47a5a13 (by decide +kernel))
    (k 7 9 16 0x5e48fdcae40647a136ca9eafbc8d345ef13da94bbcb5fc5bade409c271b971b24cfd686e4034270af7c29dfcf0eea306f0f943a7ed6e962fd615a442b02e06b90eea312c669a9a971c9c0c9217bdfeb03d52b03ad6c36ac1568080e970aa015abb3fd50603427e311b24172ee403c60bc2a7222e40e34d4b05c409ae4400c9265a1341ba44f42e870da8711d28560360ec0061354f1ae040b15f411643f1de4d757cb456a9fe4c52c698161eb959ac7b8c56b9fcee403d521e2b9703e9eab22c6b3180d5a64b9633612a313d568ab7e1f57faae4abe74aac470b0c2aa5cade39c66035c6035eaa88623926a5ae5769d76514f9219242b41addc025e0b97326dfeaacdab74e874927fca87d5ba415ac2b6f2cb162588c92e91198c56e1ee94bf408eab02c920702aa2513cc7b9442bb930545ef7eee4d4b84c04e7ab00e98225099a407ad1b0fb0aad0623426b96503e8eaf757beab0b2ca376007551bcb28cc883358615a2829d64346088e8dcaab02dd2078ae28f6d482bbd6a36abbcb56f97bd16ab06779720f1f34780f922754dcd0988ef2cbccdd7c6e4b9bcdaef724da29e81198c8bb1929d62f7acd7181fd487e3c5b2e4b8c96ab1ad941eca1c69f96eab7a9644a3c523b9e2bae4842e3a189708004698118c146ba1fd416cb71e7f5707580f55ef11d5356cb3782244403aa074f008f8c4684e0b (by decide +kernel)))
    (s 124 (k 7 9 14 0x12a1b40860061b4c69b386dbcd186a732e72046bd6fd4f9ea79cb566a8c72c180c89bb56f02ed7ce4d79bb94e719b3335f2fb301a9c60342639fbc36837d196d33fefd085cd9bed66e0cd3b0c72a7b5d3b1dd285dc704c466341a54631218671f2daba4e979ee4030ca9da8cb82d070b25c136637526e10bc2a5e1b56b1278bd7b8442b455ac72020e6cd14022ad6c31cfde1b4ebf25c981d8fa322cc74b87864c20f5267bad526b4ea15cae13efa5301ccd9c2e4835265bade387731b0d47058d7298492d93e9d06236cb970ae45e291e8a237ce38372aa7295c88df245d96d4e521c952585b264a74c19c2816d9124a4881981393d18291ff5b93664ec77261aadc36a0ff3bdcc66a81abd188d2b4573c098e8ddd4bb83039e93561856d66ad963e13256e7a3c2db2c9826d9d1b91161b43683773c09c298fd387d0d588c061994a8e52e564d14a9082485319d314df14ef98bdcf466c76549bb586d73fd7a30bf56e48d0290239645833f5f5d3d08832294b5ea38542e05c5373419953566209fa40bb549d198205dcb11ad763 (by decide +kernel))
    (s 98 (k 7 7 12 0x211e3942d1defdbc54556f91faa1ed409b8c6b1489c576b7bc72178a8ab93718d65588d7bc4b81ae67ba1dce2a558dea3f543d0c18a8de19b0d8b84fc62ae5b9d734700402b31e0dfbf839e729405cc0576ae706d98ea88ca703a18227720266006b9a3c803b2cdeb907c7c39501b8c19a1a81314d0c47a5a13 (by decide +kernel))
    (k 7 9 15 0x6c9aed0777242ed9a665cc36b97da0ee20369872e6b03ae40e8e1e74e1227d650bcd62342b20a332f1482812c1b7991d60cde23842d03137b56081713d244e14d5a138489f09dafd499eb4372e2307894e27c2446e580cca92d9729bc39a9eb3c385066f80e4dd8d780cd42f32ceb62f72b931fa9873c0619622db076a24f5305daed58b7aceb2ce1d8f0ca8c330432097fbe7275b5665a0c550457d3fd486758d9f27a5a3ad7a963b96a3b53bd46e9fea43257bceb8180da5a38d3d4c8d69d58fa7b96a32ac10bd8f80f508f0b2edc558f04d8b54c9ccf5196479eb4381b8dd4af60c7b24cf51b96258afa90c558f3ae162550bfe94665e0e5207948f7602407719ac1cc82b94b244b05be7990d7c0a32198e94133c17f967b1e6475967f81c63de8460b67924ce5582bd615cd72b3973b0ccf41929835052bd6b8502cc7966a44c5aa58f378295996036acd454472a75f866a17997b92bc086537b578b648b0582e234e9a8c0684fc6c9c3a285ccfc2ff2e72a7572c1ca7ef7231a0d924bf78f7718a4368f373fdee54395b573b9e3cd18c311a1b568c7d7099ec931873c2d476ab7f276f7a71da91fdcf0751d28f380cd7a818aad41d4655fa8f775418265d0c19d61361f3bd63dcefa187468e04f3a1322c6b (by decide +kernel))))))))))
    (s 98 (s 117 (s 102 (k 7 7 11 0x2e43bc205b1f142fd501b5e09e3c870b78f5cc578ae303b2c5e436198d72795a7cd11ad8dcb0e70b5f63af0a3cb9605a2d7f6487195064451cc3361c58d305f3c5a315817196bc0e0378f8a21e0cc6231da37a29df0acf881e5247f380dad89ab02d11a6520022bc5b601daf0c90c466322c530e0e186cb7872231e240e4129953 (by decide +kernel))
    (s 122 (k 7 7 12 0xc88d6be29b2c33c9160345608a4590f12d7edf45df28ce2846196cf25afde69cdb37cc882b8cc670f95f5c258ba259bfd01711c8d1204c4c9e6f626146cf330dcb2cb23c3af321e2a25120cd47611375b0dc78b971e4300ec9ebfeb44cd464176bc66d9bf31a01b0df2199bc46190ac33679500dab0ce384c481edce2b8ce1eeb51ac722c86639503f242b3c9821a53 (by decide +kernel))
    (s 128 (k 7 8 14 0x8a07d5ae10ece8b1781c10ad09ce7af139e42bd542e1565916c620068a3237dbe319be178f6b7db95c43ad53feac614c86d5eab5ed96039fdeed961e4c36837f2e830115e66cfd4816d788c36fd2adc60744d5856b5eab5e6ad7925860b37046f067f7e841d2d63b55de038ac16b5f87b3df2022b21fe480661d114a2e09a7d9336ac466324866cf3ce52130672bf78377ce521791cab0e2b055203e4ec006795293caed4aa0feb11b961b79b86d6e7099380c9249b2f3323219e50815a53 (by decide +kernel))
    (k 7 9 14 0x595eeea949ac2fd5e3d0f03d52a9426e315a81c2242ba1699c2c096b626c963d9284e7367ee40bd4cde8109b134593d7fd7aa070dbd78702b6af562813c590cc7aac4b90e775897a98bfaf8c8314f61150e1484dc61b436b8d6b4cb96c96c90e32d7a178a25e951a11c69972d89ae5b3b4cf21dfc395b39c90f55cb8f5cf8e3cb9a170cf29224c39080d2d186dca4386487f586d03a139715fe402170db3c0db1598d03a17bbd90eff2fdc6b8b28f284ec37abaa35c640e84d46c1dcbda6e33186dc21245eca011225d0b0268943cb2e7126b5ea62fac81343dcb0db6c0da75e2b94b8c0e1921b2de3f0767afcad0b31dd6c37cd17e3f5315c0d6bc4a06b5f83619e40b8241214efbe135615c243ba1586d0894206e24c3ba71e2b5f8943dafbadb377b0d6b4ca1c974f3c81322f9a817b1da653363b43a97230cc25075709b1fc8feb24b0dcbc5adb0df8b5cd8ca9cb9dcac65757f5ca6296dd73a5a102db6fc7eb7d4f94a439c5bf31a649ea265b702fb207b1830cbf7fcf5ee5e56c3ecc66e90b88698ad8bc0b9cd9e0b45eafdefcf06434586157701b679904c9a102568730ce536dd87c58d3d48d7c2b6ef98ac0b9cd9e550d17836acc623 (by decide +kernel)))))
    (s 120 (s 100 (k 7 8 13 0x153a7faad7a4fb9a647a96adc735e8d7bcce3dd55aaa80cd55aa6bb6499aa607058ed26e8352f81c8fd41bc57db60ed7b8c07a944ca409c52ed33f5f84e3e18aad3930d6a155ab66794acc6aa0405d2a1b548d268cd06784abb5ceb98e2b44ef7c23380dc282dc60361ea8a46f9adcf199398958bdcb6529fcaf5363b8f866972154a727a5ae7a4d31c56296a838a8d66961b8c064598da3c262986892a0516af462b6b3f5b002e8b572354e9fa99ac050dc6d926ec79266e0ea80a1cd31571bd60a249f1582f35e73c6e0c29e76b15b35dc6c46d9c5488079cfcb0456d0f574f0406d5b8d6b15dee0adfa7cd70e2c56b5f47f0f1aae9c19a06eb973a7d8e4bb9339cc1c14aba180cc623 (by decide +kernel))
    (s 121 (k 7 7 11 0x2162ac900e70bd67b51b893948685fa8decb358ad53cc6a56676591b2a9ee301e4d9205b236506f04e37bc125dcc643879bc30c14b5365d25ac99fac81224c16e3841bc9685d0e16285bbc2646e766f8993f2d9362c4f8c48b5658d6608b (by decide +kernel))
    (s 127 (k 7 7 10 0x45a8963c57255374f22caa182c9c524592d01b178124654fd40b82e52298dc72b67bd3e5caa8e2b61f0e54ab957a91329535291facab3722d964e54d2bf5314384ed4246b148e78f940cdeb858bd12e331b0c06290593e065f5e66e32ba1dae9d6ad7ca476bf595b0d0b (by decide +kernel))
    (s 130 (k 7 9 14 0x329f76aca49b05c7aacd7cadc00c125dc6b8fd5b391ac69825abe0c86ca35cd30b5e34f8b861be783ca42d53c211a795a75a9c8d76cad7250937feb074fb84730cecfc287870ad6b787869d6b8b1a78099c3c7827085447c1aa72ba188d1287d1f1d3f5f8499a1f530cf1e19de69ddd4469fab44a1f43ece9d3235d6b0cef34ee19ca43e8653b151ee5c43dc0e7789dfa847d4f0f6eb47b8da671d201e12a5e690be2e123463d0f554554933520eee9287a73eadd74807b185f0f1ebf4e97dad51cea4e865774d86082bcd40dfaad7a97a0e31cb863f0d962f05c603d4c971f0711baf289c99e314ea444e4cf47aad7b9f0305268b5f4321916a963e5e8ad98c916cb95b8d12239adf6f5efb7af2261f0db3679d10688d9b8641ea78f969cc07237cf0b678d6eacdc8f1bd7986646fb752df68d7a19f38566e0321953 (by decide +kernel))
    (k 7 9 14 0x39788cdecbf823f96b2dc261534ed588e3257bf18fc7ecb1c5255e0b018a60f2ae2a8b9577b34bb361ed61ccb2c78cb1c498225ca9a27a8411f5dc0927b2d1255d8e1cd8b440bd0440bd86d8f099382a5d9b84df1e170966e24eb3059162b3c566a926b0d8205e49998a95fc0382482ca98d6d952424ce0f6ceb27835e0fa1a2741550dcd1c0927874f21abd6629210e9dab666d9261542d7e8db323b2c468921ccbc7cab0dc24bf751d093cda05c96b56235dbadc0bb52268705b0d0b6cca5af23e0dd64b6c970b3b5e0f2343c92a991e538d320c1af25d0e143db3a76cc8db25504e153daf266e37575850b52e143f8b54b9d52410b918a5ce8595d0e165a95c179cb8422393365ae2d50b23e8e1f3baa9699e2e872588db25de5205da9c6eaa5ed44e95c672b8a659c78e05daa89ba91fd2aebb67a9cd619aca1e04e5299126d5a934cdb76bc99c8e3289067856b6bfd4b158cac4655c8d039044a169963f2f06689c2e86c37ad328ce2be264eb83b660bc1d180cdb28789365f592651aee39ad120344a16891ad243c49b6713077be4687c17431593b2d4cc8fcb84c91dfc3658bcef4cdde21fa550f2b2cb9d134742c49965c3eda1f65ab43e0b618a6320cdf6b882c6f22c52eadde0ed5d66a897c862f94ef63b53376cd24ef61cd37adb255a91270993d09ce9e2a036ae068954bd69dfd64f3ad868588d6b (by decide +kernel))))))
    (s 121 (k 7 9 15 0x11e521aa91fabc1674509bdec9c3b281c2909c168ba952cc6a56ab892ee64c6acbc54e32a2a97c58253809e2c16e9d4fe5b1bd65cf13a793ecb21c2cbca43e2e9201468b7ccf21cc2b6561a7dc87d784d9ef0a24b9d93d64ce490b31c2436c1727e503c87060b25b9936cd4a0b3661b42f0db2736193467c97386d4bc2b62183e72ba7a1f2a1589311a97fe5ce87f310feb25a97ea63253bfd3e3a9ed3df6321897f9e61370dac5d1bcde1b5954e84627048371fa50bae494fba968a4de9bcd12b2ee630daaa85cc9a31546b82c078a4b446c8f96ebab771bd6cb648b64a5e0d56ef4e479d91711556cb266abe196cf0e6aaa5a3a2cc7cb6520947b892b790e37bec643f523b9d8b03cdf3f3723ee7efd393331a17430db27e503a9e6ce5285d1986de127701424c53ade5be1e0c5500637555f3b900c29098d7cbb781e2b271571bd6cabc52f3d9e63d5d5dbc4805bd56429c9f178f8bb7f8c4b7ca5763219172a379ad53d891827494e6b44b857b1b2f26b98929e6b35aa7b127e1b8e5655472a5dccb9f2c603453cc8fef0499cf3f59b345907996f479b34ac2b75d3a9f8731aa07e2ede4414dcf6321953 (by decide +kernel))
    (s 122 (s 127 (k 7 8 13 0x1556fa0159b951a6860374fa2967237ccac5e05966cf35addcd3a5c9c399268fe5b1817b588e570f19ebcf345c9db9867af4bc3343dac2b0495ff47935bdce1809d4dafe29a22b09b47cb352c568d7d7234489c2baf90959e7afcbcab41ad539adb1c8d87c344953e6cef996ea5c8c33a3144e190afab84c8d2b05c045950c35b0734e97a973e56a5f2c04ae866b8b63449118d8603 (by decide +kernel))
    (s 130 (k 7 7 13 0x62d90af16d4546b9733e67b66a078b0e89a77b5738af80e10e79b26798bfdc2f0e6caea0752d8916aea681e79967cce10afe5e1327fcf460be487f582081f834e1508e6f79c215c079364ced02f28c988e2b24e9f2f0a64b25abc3e375c4b2b9ad13e403fcd5e9e75fc351f2d0d0e7551be32e761f0d1406f975c2fe37cb778bf7bba993d190c8b (by decide +kernel))
    (k 7 9 17 0x728d2782a5961c57094f5862a77c960f5f1911c64eb2ae078aa76b93cd27791e8efb4c925edf0364b1625965811f1a38a94fd955214da9c56a5b285ecb17b2db39acb2c78bf86c5820c3bd4b9242a6b8519a695c0f062a200e7b6440eb3a7e18235fc7abb785028662f0a61f0d8b8641572a378a13b538c91573152ac1c02b0a7638cb2d9ee478557c6136e00d76c1e11afe3b1ed7a945b388cf215b16236984537c244ace8ea48c89da9d662fc3d73acc5f47458559916158536ad86d1f0ad5a9f544fd55180c524783c2d9710a33adb2749b44f8982d46d9521591c6787b58736c9f30e45ab95d12a7767358a614e987c36cb64b864d12a7e165cc855fe615ab81d96c9e0a9d3d8e9ded76bb506e2a77c379a156d4a3d667963f1ed72b2e6040e6c5e27913a332275b17a0d8a34893dae79864a9b264e9387d522daf81f29538dc1c2b5643b2cd2d7d24afd0a59e6466a8b63e19e72b0e614c1415a806750e02cc1fca692e629218970e0e06d55b64807076e0a5ff20d6b94ce8ccec7b59e5d82464d9da9876bb79133362d56c383451b891ab8ac290eb98558d92475204d64c5645a36ac29816e376f8ab59219b27078655c0d56f00acaebcb50676a1455a8e92d5d7b91f06359a9e64e79e1ede1ce176f15a3daacbb50e6c59e7ca4f801e1853966e3 (by decide +kernel))))
    (s 123 (s 102 (k 7 7 13 0x1260f8ad5f9dcbd7cee4638224ae44f31d960734bd7a95fe7d06321a291e93a76add6c2f8dca86e33c8ab56d96278bc04f31c2d7e13df0b5e0591615ae473070a6f97cf575dd23ede149cf9e14eadab1202df225071cc1f86df6a14ec70b15fd3456029b86adeb8615670993f5f20a2564960d791f46d9e3c496bc50acc623 (by decide +kernel))
    (s 100 (k 7 8 12 0x89108c7131a752cd9ae5ce09118242ba4c1e9fe8ae4ea23c60b1e6b912c0709f513812c749a2dd4afd2e1988d7382cdf6014fbcd51623753afe1d6f823c60b1eeb912c06a5d0f55162b0519b6395d2d6f11c240f0ad86a933be5c67b4cf8ad70315a17f9c72239bc7227418131cede2b3589f4b1c89f6f15b4722f38126ba2c12204c7b47b4c62917a354a9eea47954d703c74907462360ec16b1180dab (by decide +kernel))
    (k 7 9 16 0x7583d875b21ae8a878d38b5da87816d5ce617552c1bc1f5756cb7553c19b5634d32423255c1e1b18e515268b248614f54af42dab02e86c9c50bcaf81b278f631c97743e28280f6ad8659da03d98793be6990b51cb1c840e93e76ad0b5cb32683983a17658ab8d723dc08f38ad5b336cb8ed58f0c0f15ab42c2b12e18395e99f3b5607d064b5ec92be0ec903dab7ad86b9b3d92edd8f02db2edf0b8f42c4b6270e17d3aaf9c26826f9bd68d9412a4d443d3b291d0bc7a4f8b850b8ff3816d9e3d0f64f56092393346e425da90f3d27cfa073e72e685e2e9e2b6198c554fe1e71583bde75b94aaac1da8560ed4f5982e6436ce29b3f56c9002e86e30412acf6cd0960b918e1e3fced5a1705ee50846b1407ac4f6af5d3d3e55d0f79337231a65af5bdc9b25c827bd4b860f0d8e52def13c72d5f1724e72d7a1eb7828e54b13c968290befa2ad17ed4b4cd1e1eac944be2dab7adb36bf94f1eb5a285709729f70c36bb04b9933318d315a979e5ef30431c9861f0e119b4315d1d5bcda2e8c89ac5c5be4550b7ad568e090d1f56d59648eadfd7af3a4adb2b5a660f60ef0ac4b0412055f87c60db7a21af71b9485f44f8b8584566302c46bb59225a285746ec2c6c956ea483b046f6ce7cbdaf5598c20b8505321b578a475dbe7d13cdaf844b718a88758385e25c2e3142b87a8541988ec7ab072109a6798938e569915bc295c3a37523d0c474925aa5e06c1d48615b56f59e7425f8a1c14074372db2044713b2a5ee5c5704b5eaae06b6561c6443644e4cd5681643d198c8b (by decide +kernel))))
    (s 100 (k 7 8 14 0x2158e05db20a97b56173524bd704fcf431c87735f1b0c558ee5821dc168e0db01429b57e31572e460315ca54d1e8bd4c2b2d0f0b88d827f5b2f8db2241ce6b85d3d7395b1f862b04549b7601cc186ecb3582d5afc60b4744b0dcb01b8cc683c18804f2f054be8b05725a84b5587db21dd89bd1578912f4ba483c7cae168b0a789e1a7aad17e3057396d72e4eb509939b0576be14596d02f432b9cadef95be6b6ad460cd017da0472d7e9f61be2c734de69b3072a12d2f8f51912a789ab04c93c5bd6031182ddd729582ddf8f9a02e6014a83d0c0709353672a6dd2ba145be66f059a0260b37d16089fd7c6036ac2b (by decide +kernel))
    (k 7 9 16 0x84e9e854af4c95f8a993ae86adc564643719ad32f274cd0dcb2da0c53848ffe46e77285c5b0db7a6519911b3654202ec35add6cb42bd0a5cba7de2bafd70a235c8f7e13f1fab9c6f423ac69be50847432cade17b82dab4a590e490119ada7c3c3daade6a46a78a487432514b8c286fb543a165f87205db99061956599a57346911df43dbc0f252e533c1de5943ba9d3950f6b7ac669df8a473bf6f5daa991f16e3725ca1c086c218a74e5437ad0b12e065b58f3ddcefb4ab1bcd6b1caf12c5920cb32ad6b35a57b1c46896e587351aab29d7c90be8b06f8878242b7043b512e991ac54ab04bac339a35af7c8c86a58242947068f7c42d96a64eba38562923b8d927789e6b64e1445bd62a97b969943cb0b245ad703759e0deb90e6a3c1b24498324142f7521a150d32c3c278a1789265861cd93a4e3e1e3c0b64e0c49934ff751af8079e246b81197866b852bc27439ca66d6065cc15c6c3f1e2d702f42a3a6586e598c53a903a141d6b64badd14f2adc9ff1926a17ff312c723995de72b74d3bb93fe30c3bca9282f1e85813f51ca0d0fd2d32e0c0aa1ef590febf5a3b0f522c0e15f148389c89500acc6a9710bd727f5038215c87358282c17a1ce5532370c35ad0bf1a66726a1dc29a3c485ad70bedd330720e4caa168e0ab585706624f588dab (by decide +kernel))))))))
    (s 95 (s 102 (s 117 (k 7 8 14 0x1aa07206775a1c7bf574805aa84cc615826abb578a1274bf1e0b6280b2ac1315f47295ae32410b072af567f9afd429eac1458563911bc57cc6681c6b824127cc29f56737cf63d4c6c03a67c01a97397c80d06a110f1382c683aac46335cb88d3e6071388d024213ad639c44b4706f586d13f6b9adb38a3535e2b66f42303fa89fc91b6643f513a16633cd27cf2983f9e460305f381c86390085eacd0100e15c73618242f02faa23698908030485eb5eaa1d99aaa4c4224952f34c3fc615bd619449989cc60923fa81e4de8b92b5813a489f93a341a1b5060b4c7e301d56458235d151b2de0c88f22348bcef9b1d168a614f19be7c1eae9c8b01d560a9ec9ebdf6a8f1e0e39953 (by decide +kernel))
    (s 118 (k 7 8 15 0x59381fd50b5bc7364410bcf2588d9bc8e6942c13e704f511e98a4c4eb3d7ead1615c148d93279f702cd44baad62f07a221e0cd60fe7039a89704a330ad09d0f550b817b04b426f5af3ca7cf2301d6d52faa0752e5ccd76f4bcd7ce033582e464324f9f6bf2db7c68cc73277ad0b34810af0234e0f540ba130acf28dcfbfafde3dcd3f7f846683aad87ca35e1a3a9609e7ebbce173ca5e15f57793521a5fe3c1953 (by decide +kernel))
    (s 122 (k 7 7 11 0x968883e4bfe1dc06f9c19a48b45e6c528039a90c699a91f06891c8b31ead8d501e1e92a781d8f8e0cab7cd9d2fd5a2fd2c7952ff8d3f3f92631e2fb7b0d4b81a6cc1e2d22c07a3e4a5e798c80c8b0aeab (by decide +kernel))
    (s 123 (k 7 8 15 0x10c1d43ac25585755d7fe6c933e8d32740da83623ed03a17a90cc7e3248104d46e8703a13624150d5436bdf43f572eea07a2e2e7387a042d6bc54bfd686142b64507dfd50feb4381ad65cc5681ef58a39e67e02992bdeadf40278f5ad09a33d1bb788d423e6e315eb557a51a73190e73612fc4a001e268b3cf92540f61c9f129ef9d2b0835aeab11c4de213d52df790e6889a23da4c8d702f1cd78e2e77924d78ad703c6afb6fb52af5a560779a07a522b789f1aad4bb1d256f42a495fa16aabd2f14afa04903ed7f35b252b5499d113d57a321b0c120070be10bdeb310d1f6f04cdfe382e2255c6dd3d1b8f540faba7c0d23a57ab4586dd2e03d18cd03c2baac8b (by decide +kernel))
    (k 7 9 13 0xd4c9c8836a9e6f848b0ad806d53ca54ec30e61b4c4e50f638132543f4b2543c87f586da3952b74cc2a1391b9f5287be438a722426b5c3f537929730da55893d6232593ba8a4abc1ea673eb634afd64bf254b19b043ae7ceadf36ffd220c06f953fd7aba2f47eba7a1faa0b40ee4ca7bd4b8cd43a7a97c94eea350077fb11b67de6a5ba94fc29a56046f9fc4ea84c09a0d6b75be7d8453304dd6f968d8d1b9f3f4c3f7faf8c79fac9caa4b9a4d986d06fe16b4668334f254b47ab450bbd20c528703ce64e8782cab81a6c03e8fd6574b55b3a96a919a235e94b4203341ad62361a3aa07c1f2793c921d84add6edf2be301b0c138933120277b82499e0c948f612f3cdafc06c391e2874e69febe715a49f23d8d2bd5a2e54dbfa48e209b74942fa4c07a33cc3705a8de0b98f1ea76b98d36e0cf9263d1f255b981ae4b9c261b01988d6b3cc5e4a3cd1a2f44058902b22eab (by decide +kernel))))))
    (s 117 (s 122 (k 7 8 12 0x485f0ac9fef3df6b0a10f57566f4e617996a913f6f20090aec6a9b3e2981100d0ae32f97ce0eeb1180f16168fd1d281e440761928854f9e2a56e65a988c067368f21e0d1f3c0b540f45830acc60aa7a298c2896e0c0e7370e67e20341f242f03e26e9c8ba499ed4aae4a42cb7c80ef6d1783f1a29853f011324170745d8eab07144ebf3c699e4016d3678b0d4b06893b8270b0bfcfab57f0bc0605833799e5933ec40ef29cda95bee158b55997e324d128cb337f271bcdfc981d5ffc603c1c73 (by decide +kernel))
    (s 128 (k 7 8 11 0x6ae41381cb2f7be5cba803d577905b8ad76cd14982701a284cc68394937367240f5af924c56f1342b8337ac96d3f2951825cbc806755ce48fea87bda03878b118256fc26308137849be8eab31f8df3b7a280c1653e7dac269f02990e13b790f3856f97c81627c50ad6bc43323c4d9b2698a4d9334f148f270a05ba95663341988c29bd6191c9331398fd287f543e0f542b95b8eb008d9e26df19933fc957f1815e7f49b795266235ac3227c52af89e89c227d180df2078e60b9f7118ad35dafc745d5763 (by decide +kernel))
    (s 131 (k 7 8 15 0x3349344dbc4f638c81c4e85a225e71392429010016331a040c81324537588c0685bd749e3c0bce59418901977b189f120dc4e9b76f13dd60b54fbbc4ef5a16b5c250ba1e16a9ec21c466b6ddeb5509c506759991a29fc4056cde846039cc574714b9e25c9c423f1fad8c870926f991380edbe2077ad0b3182d2c8d702f3cb235f72ec9ee643e7614b94c27298d109aed022cbd679539d0739180cd4d4f3b5864cbc52e625e666f800321c3b9518e7a8bf2920216384c266b4075e676be1cb2a794dd7e5cabdfab75a960311e30df1689ca640179f49c1c270f426030ae124dfd26de4bf9d4f5af1f3f1f3a9659f3e0c0685c73 (by decide +kernel))
    (k 7 9 17 0x1b50e1b62b99a7f003d5d390c96ff73cfd7b9d20112bde84fc61599c36a9c36f545e8339ab460064239ee50f04824bbbd699e3c096b0ae122fc2d5f4649a22183c4e8d5c1ede14b182d39b24d4f470e4cead0b2ca1e59b085a37ae73e99ac03e76f00a79d58fd5d81405d5a67a582d8d4f05b3901810eb42d6bbaf16be5c9a803ca78f25a2fec938278b05a54f5da6c184b95c5385a8f524b5c9d9f8575f8fd70129b725a2fb7bd1b7c664cf324a55fa27892e70e8c079979b99d2724c168d353d6b0590f902f0517630525e4e53aa647d523ce5001326739c4c97d2fd54fb1ad7890af99f19e5a99982674ce69f301a1755fadd01de6aa74e15d58266f4043cef9ebe524cd0bd27c5ce40e872526e64b1a3a75a53d161267c5a1634f555285a27dd0f8ac13e704e73afd1ad5d6058279bc3133e703b53c198c16dd52d43e2dc2c1275ad7590aba3bc730725026859297e8bc07e78d31cbde0b56fbad1abcaf361650ff3805ae49a2b78d352d5357d66eb0a9198d3efaae4d5021f3b1e65069d3cc9f3018160b6288eaeff3c6536dd737a4d3e637bbfc603461a2d47838e623 (by decide +kernel)))))
    (s 118 (s 122 (k 7 8 11 0x5e614bd8497aa03542bd592e1638242b11a5f98fab57f0ac06aa5f98e240bcebf2c69e28956035284f2a55c96db40f4352d5207217952ec38c95e07d521c2c355a02392d53cb07e58660376ba275e5cd6accb30c09b35a93e563cf752e0923d52b34ac2b02f1a3de68bb11530ccb689ce8c9ab306c8042097e60daec13345674355a0b0d16acc2b9ae544f8f9fc99be6998a1cacac579a7c9a2c1a2c2759ae615a56c931a65d6db1e13efbc85756c9aa81b4ce1f2e6fb1a47c5aad2bf1aa428eb52783 (by decide +kernel))
    (s 131 (k 7 9 16 0x498a2d10cc81e28495acbba163344ba12de233495f295aeab1cd9f72659e52bbca9786ab79de6799a66f15b60c96b42fc74a55b0fc4c6ab6301e217ca6abd264a5e4311a2420078d8c92a5f3227c6ab5ad0b44b8878894cf74bc2b3afcb1a6695a208792eb784ab639138e64b3a6034c93724d0cabe8cb1e4d9bcaf473315c4f04eb227a1ea90919ad724ef375cafa49710f471bca9372e6999ac4679aad6b1a6a5a24a4a658023d967ce5b598a43487351fd679a4ad74b058081e265cf3f5965d9f53cff303ab3cd5f75a57aa97a1c960f46ec45190cb2695a51c2039bf13abcee439a8feb44d6b275c174b37ad7035da597bc459fc7f7b9ce6a3649e640eb7db34ae99de5921cc484a39a1a33253490d084680d3af7580e129475d4785a2a7c3d554fd5955d08c94940697a67b98e50f02ee4cebf2e536cf243fce77ea89fcf1ca1763c499431b6e9587a66c631be4d8fcb314f1c3c99d0c1dca446304e810c06a5c8ef687046f97a5ea49dacf843f51fff9c39878801d65152e75e9be1624658cd121cd177200f53e623b1c276fc6ce03e4a5e03966f2ac2b3ac0b1564dafe6b2dbc5cf23cc4f014c2da65c9314a677dd0b0a35aad49e647ff24a6297107953d576354815a57c951a8d5208d9e3ec7fe69e6723c1ea8171cc1ccb351ca9d0623349281325f399615d28e7cfb5e1e39f399e2371bea88f2c09a0eab05b45cebe1fb7aa9d753f8eeb322301a13 (by decide +kernel))
    (k 7 9 15 0x864414367d262b8629d664775d2a1e0a87f8d5361a4e0744140297810b3ad1d5124042eeb5acd30c2accc85962f3595699bbd6b92d06c9f37fa9deb5966cbe5e501d82182d5bd0b55a4ca201aa73a42a61654b6260a5912fd5ea9d12da67aa75e5d1615c20b416d1673c66336af41c990a9e8bf3f96592cd17f2abdc1c9885c17232cc1e5941a74cd9259772cc9e5581e968806ab74a92c87ca47006587aad5fd564b34a37566334493cceb0ac0b55a2f3417964c411569914cde1589325b49ccf925e3fbbbff6439b5637c75ce074b1577caa812f1d1643c1d2fd29ff317a0f3375cd7cf745ce0e6be72ac06034b6d66f9e129f6bb1aa783f2cdea72e609467e30ad09d0d32d5e4e6be102133089842e8f5eab4581775aad214784ab359a4a319a9ae1344abaad1a625f0d13852ff182d91d2448428775e0c32474c81f168b2e6c425b0cd19a40a22c9640b05a2c1a34484d59cd68c084481deb855d5f27bba26c9ae8b9186d86f7722b367a6996d2cd6da270f8e29c654591b381eacd10a2d2b0afb3a7826078923c33e499356e334964bf17f3c8695faf4d56e940580d9bd09d0d57cff556e059aab79bd0985725e2d43d461ef354e0109079912f0942ceb4c97ebef8529aa77956e87e1e8a0d32243afcb1a7a376f7a05b75965c979b3ef31202e9e79a6eec01a1724f935782d9f798911fce96858d352fd4bb892a8a952091265983d123312e1389a6493152e570b367b2cc9381b0d3bc99dd7230572e2a7cecea901fad9f33e59d605ca7ce4ba57903e73c6799cc8d09356729dc6c974b3203d4e1ea3ce7e5e64bb9518d09ad623 (by decide +kernel))))
    (s 122 (s 124 (k 7 8 12 0x15688327b6698f80ab350c88dc1df937262977c4b1cc073327a3c50ac068b9d82ad1292034f54c0b64f5f8332fd3a735d388c0fc358e0dd17cf06f8332d078b3780c54ad8ff99bf152bc18661b8666b2acd41f26eaa7de70807274b49f261994e0edc9c2996f3b4dca52f85c1d99ac14ac6b784cd5ce0961e4e97c89dc1bbaa8f79d27933780dc9f73d1f252f00a7f3e5267af704956600b25aa5ef6fd4d6958375849b7713cd15c757808b0afc6197390d3d57c52ef0a83ecd318e43d3852575b432558542aa429a831bdc92f136d9a57a3019ac2b971205750dcf5546d6034e8a15d1763 (by decide +kernel))
    (k 7 9 14 0xab4e85552acdf3a3dbecf09dbceb11aa68f5583ede6963926073599709acb09bd2f62c18562c132e6ff19d6094bc28dc04ed7630ae173363679ed70b5dc2829d87cbb79da2370b11b878520a87e332c8799e5bbdd9c282dd625f34ddfacfc6db70a12ecfc58dacb3b7c5e44c58af2d332254c566446d4f32454066e0eb9eaf955fe76a3089c985614f330354ab7c90df3e754d97158382458bd8603740566580d144ea9d387703b0e08d26dd5ba21de6b2bd163877d1a974b493663259732490e8e2a470ac102f673cb16db4f2ccccb04f55d23e0ebf2d49a37789c2910630f46059a4d354e968bf82385152b3dc9e6688197b5cb355cd7abf2d7bd27eb526891f15cb91ea9f568f0659354199735aeebb4d9cd764c79a67b8cdb2d94ccc9765853e4ff2192fce8b6302c8b71e265f4f17a2dd60764ee710390b1993cc8285faa4351eac56265f73ab57bc4c997ed935cd4603f2e1b38052c699e41c62b04dd60305c0502492ac168b01ca5d929f190ccb02dd74f9903e217b3381d2cde234156a94446c304a5eb34cff3dd2937533c7bd1fa321e0c143b9c101aad1e7bf9df3632191663 (by decide +kernel)))
    (s 120 (k 7 9 17 0xd72bd1e469972ef47956180e968e4310f905c24260b67a175ac14369f7a3cea6b2c851096446e7c80034dae704853218160905a3cea6b0406f9949d3949f321bd70b9751a79dab5d9ff96afa7c2eab0db8786d700375c3d410ef28dd7c2e1ba28d8609c5c27380f14abf3dc26f164322ef2072075d45e56f847355e0efc9c2e06eaf2926f0d0ce9c35405b93bcd1f37aa90f8b1198d36d928f0761ea23c6c8b7a37f54be8f8ad703956180d55d6472ad412a190eaa0bf18e488480916174af439e50a237a184d862770ae8dc8b02c123cc6030ce1ef7be48f02c32c1b6e57c50a64598c86290398aae56f6b51e6adf59d1d1614d16cf5a14ade39939f76662b8dc1682d60b4597302cf6c83eef5ed70b40903686685303df364a7813d609c04463019ad9e15f971ba6d718500b1593be40b75dbc28a5bd619a0978265f466321c0d75c1bad03b0f94825e031371833d4e8b86d7ef9d26f9fada9e8e56c8298182d907cd4f5aeab11d8c72f4779a56f3bd868ade6446ec3940f76f60f3a590f96ce0788d7e0933a619715992e0b65ad6135eb3ac4b07ebcf25ab633cadf07bcf1679f1e9739056e60be14b01867ce39b3c1c09b58ae3726f895ac66c1614f151bbac9c556b81b0f553eab01b93e5a3ade40556f41b8cd06b530268b8c12c4d6686b5e960c9f475ef980a5fa8e5ef81a3286033a63980c1d506ad604c73e7fa99760ecc067588d0b (by decide +kernel))
    (s 123 (s 134 (k 7 9 13 0x315f2849923b8cf2a7c1c83d6ea8cc57390e19c2a1383c9e619bb1eb326acc4689f6316d7f08770a4937ac940feb45e715a47d8c86634ae14cbab74ab3a106dcee745c4c811110d5bb8e185b3a12b73269943c371b19a3cd5bcd76bd4adeba1c2a10cda3cdf621e3d0b56694798612479d499a1ab79ae152b7af14d894630ac66c24583a5e858e142dc42baa23bb524a3e68c7cce7c70a65ec684437acf27932fc47cd33aa84f44569b04cd2579ec3332192d849be73a4b1e0309b0cc78b40eea478540aa471bddaec36913ae06d56d764dbf1fa48fb5faaf9fa4ec70b50021755e8cd77bd5e598bd0b35de79d09554fabbcc1dbe290bf2c69fab90eb81e32f5633a2cfab93f5de724f577834d4b07cfd984fb36242c56a66064b55ab32cc1e0887897abd942d32edc970bd278909a831a663e2c668ad0aef5f9fd40e0b97daec7397a660a97383bcd76ec342c0b057572fc404c66a0de2c068725dee8ddf2f592ef71ae2b05a8c5505b7b2e2fc684d6b (by decide +kernel))
    (k 7 8 13 0x5490d3a1c14150617e280f178f0a9bf14292b64f1fa321f8e1fe75fe9abf46871ca2970870c234c0b0faafc6c39c804269d0e8cd7252babe28ea4b6bf3526d937aaf47e322dd709849753c9277d9450215be48662a80b7ce9eafd5d009f385757e168bb791d9387f9e8a14d19aed0bd86eb76f55f19cd5efa309aadc2baac0bd5abed7fa731917630dac0af0439fa92b8ceb19b05ee8340263fad910860bbb014eb71d0e6f0491e82561b6c3e74072581b87d56c35afc705ea99fc86b964af73c1f0ff7a491fc663e2cb217cdec9566b405fedd27bc14ef83c69f1e3920392acb305817432cf9c04dfaa6781d29d7abfcb1af7982a4f9cc7c5a23982e1585b25684b849d605b0d0b (by decide +kernel)))
    (s 124 (s 128 (k 7 8 13 0x11d3a2e974556e3341980dd40e84d6b0c8f7062227d1e2b598cd708830f0fb705b05d07f9c2f46cb54e84fcc826e0cd6b05ac787068f77846ff6bf849b64ba443eb267a3e4f700809b3fb8266b598fc68fa707eb0a5601878937123a89f078ac3919cd44a7ed42adf8d826882db268ce146ff9c2cc78df201cbbe47b76609be5a99f302fd47ff802b9ed31daff17afd26abf588f460e57fbf403714e846f0411b05f461663c7c991a9fbcc13375d1fe6cff209b83311ad6eab7aa8204dea79827abf3a284d5660585763 (by decide +kernel))
    (k 7 9 14 0x1ac1704d8d0a1b9286de3deb076d4cf3ddcb6dee26626e53610bd9c93253672704dbe25367c953c16a0f099cd719e5ab9e54ba4a0cabc186d2ef6fff542fa4c0fd94ad2eccacd3539526e9590fd49be63723550b980fd7af3526c5cc2e8bf1f67126cfd7b9e76a7eb25e9b91d2b35f526d93764bfaf57a4d54b980df3ab44f6f7a75aa3a2ec7eb39f0476a7c9d2f536ea5e100d0bd198dd271f09e3c060a4c752afcd013357a01a1334a9cd4d255f1f24e7369f9ca8cd77b83325e3cc634c97cf539548e524de079f2971ca54e63427e3148cd057ad4bb1d4de2e0dd1becde498f8b9cca4974bb0a5bd685ad61935e2c0e3902e8b848dc0684c726a2701864cb451549e20726684cc6835532732c723932feb41ab79a80c47059afa609ce472a319a7cea63982785fa86de2c72a3418647be12255f640773922099e8f11af8a135acc64b6cc41bc93423ad412714e1f05e94d5c99041cd655928a4afc2c2b05aa98278792a9c46b5c17e314e1e231d38555098fdd063d7a041b8590d2b948875be7a961fb5bae9c6688d4f41ad6334d5525fbcb2552f0b54d8ff14bf727c4a568c66a9eb588c07631cfde04790246e7cf924de100e5d132f2e09d26082ba55bd140674f540e7cf0b4536e4dd52a48bc5e1eb58e696966ba55afc705a0cd287e2e0dec0e4cfc582d5bdeb11a16c3 (by decide +kernel)))
    (k 7 9 17 0x1080739afd1aff72a0e74a758574b4a75d0e96921580fc90d86390ae597ac461354e77ea56f538aad7aa83ae56a139ac466aaa7582618b4dcc269907047aa5ea0eb9ac2b54a1754bd6e5c4feac089cb9abb33ac06c58a4c31ccf9575824aad50c5261698665fd6a95ab2c491713de0311ce5ce67d2dc6f4903cd3a571bd675a0c54ca8a94eb4db893ae8e5922e0f2b641cdf3619678fa01b6c8a0af612373824af81477aeb6c1e8f3a5ac4609108c2aa549a394ae8b8563cc8eb81964dbb86185735829875b2e836074705b3dc2a7337ad38d8665a0d5440a8268e090adeb0491eb5e2b7d934672926165d4bf737857c92fd378256ba1fa88cabf5c129719cd0afbb8a866498ae376db8dd489366ce6bf5a3fa85695e2b979e48359388fd4d6799a83302124645ad70354b9cc4de94cb69257a12461b5c6216b6180c924414249d732fb2addf264ade6b7c9952956f99be8b91b8e142b993d60e17c5827479bdf6e10979e65474acc643f1d2c2e7f1caad02cde0ab5f8d06636cb95f897be06ea65f8f0278b66f36ef7fa51980e7359fae72838399675d2fdf4aa982615e31cce40badfe3418e4eb61facaf8e55592019afcf04e526039cace66ff19ede3def3104d06a9c295bc79b0af71b2608ede72837aceb12c5227f1fe946e0bc5ad659a649c52eb43460eb5a964a0a75f16f588d0b (by decide +kernel)))))))))
    (s 92 (s 122 (s 118 (k 7 8 14 0x46997271588c3ce4344ab818a81f948f55f6907e0768ed33fc703c68ba77476b3262c4b15d0279e38da0c992c39d644ee993f04a056c4c56cf0684f189230676b97b1fcac5cbe3019563b4cb90623959e8b11ca46036e32e68988c4b51a217d28b3048074d1c874a2cfc6aa17d1cc86ba544e1e24f649c5835b33a583a8f3e8d16091883596ddae6df287f6e9f3d28d7ecd4988d45468744298e8b128a2e87e5aa40e5b54e4411ba68e8a8d36256c30add297b2648a43662ce69aa94d018290ecfe4c1e102c4815ee597abfbc80b34a78324b9301da3b786495380e464bc5e7bf2e536b552265c74d1e46430c89eb905e81cd3bd13e5baf8774eea3b56a1aa5644c46234d489adcd4322a24c4113ce6958ed4eea70185763 (by decide +kernel))
    (s 121 (k 7 7 11 0x65b2fe2330dd0528d7f962e44f4d8b6481f4b05c2994120e97c7c93e7e5d60f223670335a6e2916f54ccf12629d5b3c8be4856f4d8b12cd282d3b52b5eba8f12f5ecb62f56b2c5816c9f3c1cd3e146aa25de93deb205b1665c6404668ba582ed2ccca6c5e896265b54f05d97c9ca02c6bc1ea85e47aa85e1cd8f44176f44b96c58176a9509018d763 (by decide +kernel))
    (s 127 (k 7 8 13 0x326ae741eaa9c5227b3ed61cc52978b785e02c667cacdf8e9b7cbc4650656a371e64938cd9baa7cb34a1e4e89a1b8ecb55b3d024d254e028e55c33d5558ca73fae1af31592c39b17990200ccf8c53c01a2e04c059f6bacd1c2f8c8add62cd2f05a3c9f378b3c7cacde321cf95c7c304a949e84379201b1605aad9c06d1f845e2c55c3d8da7a4f954fb4a568ae7cc8b323da367da754dd5d706c9b1dadd7f5b8d924bf968b01a03789e5416a31aed2edfcf3563cd42b16073348a7eb44d0d12c7e660b61b8ccb (by decide +kernel))
    (k 7 9 14 0xb481005de1923c1f6b01b0d3387060432ff22df92c7c385e09a3edf1409c3dd62cd2b0c8b7fbeb295f2b0f87192234d1eeb01b17998546eb62cd2bddd90734dd647070e2cccbf1d2fb7b494f488c39264fb72ae07694bd895606a5d560f4ac58b7f674b52f52f2f0769aaf69faf96e3f6952fec15c66d4c87758d7ca470a13c93c324813e5e0081301aa85f0b414af86cb5d80362dc6c925e4701bf9e521e734bc2bccbb7cca5f475592ec9b100c6bb19a54e47c3e2f5e0ea107092a1213f2c8f1a9e9689ecfb587385ccf8cb6e5704b33e192e5e8924fd86d12cccb68662b766a3cc94d93f0f128936170c9dad9732156a325939b2168603b2f954f155e48c5263587c3b52be1ba9f2b0e6c5e67ce49e049027192eec00767dac1f392d90c3866901b1605c64d90903ce6f853cd98a4d855c0ed6d59ba1f2b01a896262e55c160aa40df94aba2d466943fde536ca4550e6c16bdc878385172aa9dab1689aaec372f366400763e553c0e2c048f709facd2a334c562d0e4887758d65354f74692beea9240af539a46ffccd642074cc96c255a9eebcb91f289f0734dd605d27fbd666f7a75769fef67c8c92f5e92d5cafaa60982fee552321e0cd237d25a8137ef51a0cd7ef16795996e3 (by decide +kernel)))))
    (s 128 (k 7 8 12 0x7af9c4f594aec7a2c04facdd6c78166356a490ec914b3343c1dd606d10c4b75e4cd343e0deb82c76bd71daf5d8bb3c1c3c89b56a45d8b476fc3c8e4412253ba02f124ed11c084894f10cb0938529324ed09129bd37aec68dcde1bace2b66e1340617778ed7af7424ed2f4b4a2152eb47364ebdc8ee3c1e2c9d6f847207c8c5607d0b34a709a0e3bae0b6481f2903eeb854bad393d3e5238143e00bab55018a43bad29d8c6b (by decide +kernel))
    (s 131 (k 7 9 16 0x62e12015b5bef61b89edf8bc5d19990d6035462b4ae43cc416d43e532732e5235c0b59d2b2b963cc734381d6d93e519ea32ae9608edf0814cf0505b3fc9333f1687b59538f168ee589689a3a651bb12ac0c2f32f06a962ea982d3227e2a0aa0b5af16489f8ad70742f1e3e2b7817637ae4b4440ac1705c4887d2c1e35a259bc5e25e086f32b54da2782b58bc49c93c4abb4892086b42d6bb48de8425e946f82dcb8c8847948624c4f0e562c4763aca16f5dd70984e1774cb7783742c16ad581cdde85893ccbdf9942c46f4ed4285822964e042b2783d32b5a9629e5824664387cb078aadec982f0bc56f19a87c168374f2de6f869941e8cc726cc6b2ae078b1f4b6a17c9695ca4064a40d2029487c2460cc068f7a107c9c44a40f291ef0585655a8ca689397c680554f42cd51375b85aa7c2ed50f0206a8c862abb70f1240d0b2e699438b354bd52d6250893a6897a765b438904625a660f31a84f5d2fad10cba576912d12a5e688505dd6cd3c7b4a5699e3de90ea993d0d4b4cd1e4ef481aa64e20543b856a3c2d12e94be0aeb7856952792120e521de2be550e1661a47ba9332c6b550bcd5e906992143b4df7901465893c1a266baa44e1535c79e207f3c73f7f0f1cad920c3529be788c4bb3d98dcbc7981331b97c803900aa1e38a968ab5c3648802e4bb1b2f90171592350248c06a3701a4cb9221fa8f73ccd78026795be4b11c244fe7c1784c278b32127f9e3817921ad0bc6b274d1235ce50b02e891bccb16775c73 (by decide +kernel))
    (s 134 (k 7 9 16 0x195387714b9d8857e055b340e6c5a2c78a95eb78668ee5c0d0b159ca1e0657c260eede730741896f5fa5d742d29e877bd084b5573d7325f83d6b946fb42ac5ae7ab1c89605d8e4b1cf2a9e9b58b85a9781c178e9b406c5d8c0b85db8a7a9858a56f14b8ddbc1789e16a2a0362ec6f58a95fe78a810010766a9b9fc2646a912dc60a41dbbd7099382d0d6b42eeb3cb1070944fc4b9c096373ee9eb05c10dd685bd3ac87715448f25f976bea03aca081a25bbc8f3cb6b1600556b51956235e8b4aa7dce80096f93d372d0f0a1e4b29bc7bd317397ae871240f96ebe9decbcf1214d00cdd06a312f768af9767a09c910960729159af7ce52440e6a30aeb34735f3d0906e5e0d86d04a2a41a7de03d04b65bc26bdac0c5507570956aa1dc8be0c2b11b8ddd343552a5512c09b97637cbba52f72c56f9e39b7bb252f72fab85e92fd0b425c9763acb2db194db5b6f5962fc5aa771a58f39e33acc395f0ff1c264ac6ccf556f4beb297bd009c92254e0484cd60287e5d66cfa7b55aeb354d2f84cd7ad9c07439a65364f6dd4bcf1221775c73 (by decide +kernel))
    (k 7 9 16 0x13207b10148eeb278158d890944a160ec0934a7692ee41dbbd0ed9e3b7467cb85e290c54ae2cc498de8b14e15697303fd487636590cae7a9639a7fc90f048bb9526d46605d2b9f4ff0c956edc49a1775ae7d64699a60d0169943a664010d6a5bad9ea3451026e6997bc0e34a5ca40f43d3237a9699a48a50b7adc10e074a87c3c6bb11cf67a8cab11ba35d8c7816899720a34a98b86bbfb4edc76a0e06f5c28b17f9d552f978be54a70342c4b868f55166a5eb217d28b39a649abfc1c5885b932d9e4742861be50b34a783b4a374aeca95d97598b732c76da6cb80c2c6f02d368d01d94870bb71a166f5fa808262d767081049e2bb71ad0b931ad0bbae0b2493173e7a51b9ce548794a70384e6476d8e698ed1db7cf15295cdb9a0d9be4ff55acf39df1bf90e669816635cb2bf5c3eef4a6a59e6e897c1ecb49a343b606091da3b6f982605736e68356f3ce37f272f3294d4b2e64b4ab9180cf32781f99c1a34983a0c68164ac694fd492a982c1245a4be2d76ddf2405e2c9f8b05dde94cb982552c4c76f882ecb24dde95c1412a36260a19a2e0b9190dd28cf303ece6912e44fbcd225c12078736a6889a564a0951d821e0c2b31be7006354fc19a788b6e2481570f1097234529b2fd52c1e43c1c0cd359e52e7c582d80e40b5530382e4780160834f7b2c1e24d29dd685c73 (by decide +kernel))))))
    (s 122 (s 89 (s 118 (k 7 8 12 0x1da078bed2658387c3c89ea807488a3e3207167831dbec03c5faa44cc6a588df38a4064a94820ed438b34dae5d078ccba54bed26587d531d1644e07cba7e5118662bdd35438358582e1d29434af96558f252452e32578948d144f0a3094c168f8301f2e9d4f650e616e9908a94d16544783a1d16a3ac96ff4f55d369acb7d1864cee4118adfacf6d1c8bf8d2b150efcba395d12788c4b3dafc5392f33d39a88f129b686a7dac0763 (by decide +kernel))
    (s 121 (k 7 8 13 0x2950e5b456d0fc7c9abe469972cc16f20345a3eac3332a2c55c416a374ea81117d54065c0c576813a704c1c59996a312c120b84facd6aa0f44e2f307a27161b75c27e304e8ef2a7a921ba209a7dd52498b3c1a2fd04d09a97cf3f3c0f926ae5f47c99ef07eee0aa079f8e8b04a9f473586f47d1cb9a3aa2402ebd967346bae60952437c18b331de6f387a6725d57cf2b2dc39c0c92736000dc763 (by decide +kernel))
    (s 124 (k 7 8 15 0x4b9e16a0ddacd680d86f90e4df2703d11564a0745a2c96968b2ad470a8b55dc6d5e16abba501adf045b0dd22cd2b756af698a41699660335b45a962922fe733d196769e274b1348bdf7402922e96c37e374cb046aa178b31e7034689478345e48f305aa769b2dabf6629d9d1b1d2bb499627c0b08bd55180cd6a9ecaa36efa7e4856197a74598f86b9eb2e72dde9eab829ad0cbf71a31b0d2bc4ce4ba711b52cc0763 (by decide +kernel))
    (s 130 (k 7 9 16 0x1cb0b4356eeaa4e979489e8dc6cde37e360896ca525226fcc946b1e679451adcecba792d76e8738f3a4d1dd46f9bf46dcea9ead22e643decb6a6a9e5c66d422f69f3576f61b98976b4028f33de8f4a15db781a8dc68b9b3b6e34e9d3e77b6f0b4df4f837e6c3c5d6dd6cb9de1615a9ab3d1da85725f654e440c8d06b16695e2a116ebd593ccbf9ea71a6f9bee64b35abdd605e65cbb8ecacdd3db380c3a5ba167833c8dfcdcd4cbf8df275c6fbad96b2e8e80b322c071345ba9cc8d74ee9a1a267da489817c1147bd1e9ff693678376619b65df01d207ba70645d94abfdd2dd40b4d866ff51c2bee68e1f8344113ccc2a8e1489e530a26da3e1ccb1e7e3e4e033d4966e9c58a3c5ee52e280ed378b476e7758d745a217c1e16e00aa2f3387f047077471a6da5a2671f9e65bbe90d6c37a7199da02c1160db7b4bf34bc3203b4957dbbe5351aaaf7808b85da67bb128665cb3 (by decide +kernel))
    (k 7 8 14 0x94b260986aa17f9d93078d62cd95a825aa44d4bc3f29552e0dd254aaf4c1d2852a913bfdf73e50a064381916665da6c268b0cfc38f3f3c0df24903d1ddb9974bcb84326a62a25f8e964ae3f69a38a91785c33471522f89f2b736a635dd68b55c543b897cb00079972e070a6e359325a5e0d1d932580c6bb1e281c88497afd916ea5f455334e1195abe8c59236543c9d4bc19294d9ee099bde923f1dacb304f034cdf232af5438e902f14cb12f55ebd52d323c1c0c5439b784de1ab290e6c34abec4f8156a364f8382f122b23e1891532f23e5c2e1957828b1593ed025041ea9a1c9f019625a8c3207f2e9c6baaf8810969b6001f8a14c68076324b29167345837c178a47c57891bc9205e291743c513a2917259a7cf29a107d331502f5717cf4cc2f0665dd6e3 (by decide +kernel))))))
    (s 80 (s 118 (k 7 9 16 0x8ce1eaf33cc6ba78627b192bf2f26583c3caed5d22bd795781d9b0d41e5f65ae7849cd694dd3f292bb770220ff3c38aed6c6508ed62f9511d9c9786569cc4bc74f15fac3a502f32e328725fbf86490ee537af606311e56c5ba46fb2291ad93867ef7499d2bc872e2be1dad9ed72b11daaf7921bf94cb656e70cef630add2656a0ce9706896efc2c755a56c9d399c320bd34619a3f8f0b25b18017a68c478d0067289e814d92967560cb1c244f4192c32af1cbca6a5331873151dadddcf819e52bd1c769b0c65cd13472af92277a7158af9fcdfc0ed15b3e4087fcb72c53a7f4c9e29cb95a2f1423f663b700a44719f3d28e5ed60ae7d9f2394461cc4b54e8e4bd313da8560a6dfa94f31a95e0e52870230eab019264f2b47cac291355b7795aa52795d3b9257c384a949c52dc95d389d4b366b93265e948bd1225977a180e8b (by decide +kernel))
    (s 121 (k 7 9 16 0x15366af32bbcf4779ae01e8916eb9a4d39cdcf14c19ee412e4658960341355c5ffb752dce020d4b91de5c83397b8d1364cac582897d5ba92c504bd3cd20dc964bb909665d891fd609f1b0795b548089027d5b73460f7401b2331b45a352f7227c16e44f0cc1647bacc5e87715554feb36719d5c1b932805ce5eb944af3dcb9e63e1ca80e2baac9b15c3377b5bb9126e9a9219857d5c26f26582493d5c33918ad9501c246bb2a298cf9d80ae54e9893cc0e8bc7559b34ac96c07498d63e944b41c567986eadcbb9266b24d841b8fd235cbb99c074345a3e940ba948e5690624c5333f7387dcf5795fd6cadcb222dbee6759224336543897d0132ba18b304f5f7952e4ec9915463c46897f5b26a8c780a512cd9bd30529a0c0e6c5ab45edbb92e58b31d658f44bb98f4b44cf6334cd39ca68566916665cb3 (by decide +kernel))
    (s 124 (k 7 8 12 0x25c399e083743e57834320cdd223fbd0e19fbccff1d96e95eec9f216e631bd94cf63a512e17b2646c986ec385da1622b9754ce9cad9c46199a33fc69598db26258e0e77327343a72be7c6c7ece544eb9b20376da2341e3275cb0f3bae6a9e21cce9aae1733f8fcb49b17bcd3ae4404f6b01d2ba882bdd98d3e40b9958e32a5c9d12ddcc694eba4ae9dbb8b089a966cdf3ab04e5489e9f542b4ae8b (by decide +kernel))
    (s 127 (k 7 9 16 0x89d4f1d96ebcd72a07cacab3dba7d2cd669738b2dffccdf22704dd71dda022867a94606e71645375a145e0f7650a20c06c56f9966a5c8dd2c4e7d3f53a6cf6562f720a6589789250ecddc705c8feb01b7413da746e93389e9613e78d3e14b830afab3cdd69d1da623212d138304a721bbe539d404c47234ac122745167b9648d6c90a66b58ac9d223c42b1618c16cf03ba7cf0415a2d977ee62e859ca88fcb9503ca88e568859a9634d52fb60f73d115e448668971c0b229c8e9596d265f96690be7b826cb0a7891731e0ed33ddd365ba45b98c8b25bf971a0c4af3380c06897954bc6b16795d0e951369cbfd2e711239553f476906f2a83a1d1351ba79955362f1e9b978b34ae13998266b5bb8136b35aa7a2686c59ad52e195aa891ae83f2e172a0ba246ba0d8b3180d134785a35f121ddc620ab750ef75c16c3 (by decide +kernel))
    (k 7 9 16 0x5a8b2d33404c0c0609138260b767cb23c62be25909d2d86f8a2ec6a9e6b60fb02b09f2d480709a2e462935a0761f0c39ed64b25f1204961f7c4f8f6b14d572af93428b25ebffbd6583f7e1f58ad53c59e5689cce64466c2e193d4dd60e4d0b26642aecbe5828cb0d4fa06b64f89e1e962a0493d16a963d1c56198132b0e6c5a265967c2b77fa09ba487e195b162a57c9ff287cae0be491377c4d9f6be145853859244d0ed33dd988976794d1394b4da72b6668307e85999b2c380345459956015bac8f7cb6941b1705da48fcaa3d1635aa44fba83c12ffd0d4dd7d4c530dd88d83ee3ea983f69cd62ca67f9863d3528395a2cfcb93d250e5344feae96a32cf91e0c930457b77fa3daf4fbca6e96830459e5665aae1e4b56d659ca6ef3afe3cb44b93c5d317aa2a64152ad8bb2c066b5bb83fdee98bd3925e9c2892241bb1683fca542e5f2c63d2987c3dcf334fb9bac071592fd75ecbb912418022c182e248b235fbfd70ba58920e1745d00f2b44f5664a98f00c3e1b8f7304120392e9e00948bbd3c8a5aad2ef4732634c958fe5f86ab556a0f2c558bb14583151cdbdd566805b7727d794d29a0346eb1271f25d2e0aa87c1534701d1789d392bd325aa69401879588d14bbd1ccba297ba7ce2287e5f05536f430615da8ad1799a3e56ab47c0d46d9f47154ad568b1af1f0354791344e9fb23597d13654ad15574fb9a26fcc06c316663 (by decide +kernel))))))
    (s 118 (k 7 8 14 0x235cf9248b12e40e89970312f542faa63ba70f6233774a93166e9abccbb48de6595de46f35bb7c500d4b4da37b17db506acb701d15e6f3f7deec8ff658cb81e0e33c9160df69ba0df15f13040e9cd9247f9232f976b85e2c1bc8998c136ff7e05e190e1ad32d1d572a45f6b8cd4e67c9541c6407793e20726230ca51b817b6de18658f7dcd6f5755fd6e9a240e9aafc68ba519f51583099180da188c3219a2918668615c2496e73c6f09667090e755b9763 (by decide +kernel))
    (s 121 (k 7 7 12 0x10bd7b949f934703d50d344f9b24cfd501c1c4b05a55262a5a6744c981f5609abc13071a68d155e7ccd9d2cde25c9489c5f43c1ae572095e31433a5d3e97aa3535c81ccaf21435c53dcb9f17e57d5ba42f65a2aad96f3459f336740c60ae781dd2e981d13a60f452365400048d9856190e024db9ad727a375a14cb64f87d6e9227499ec9a0f1d5763 (by decide +kernel))
    (s 124 (k 7 8 12 0x39327c6a914f193b9608b14b8509685e4432d972b44a1c888963c8dd20dd0e4aaced41bc572cd1a966b5132e266b40f45137ce45ccb1e703c1c28032b6ee2e4db9f5f89b304bed8afd5a29f7106cf061936057d9448d74ae91afb23545c07548a7c9b53265c3e56bcfb207ca52f46c33192de49178a60991eae1f1c507c00065fbba46baa714d120de4bbe46b91b0e3287021975ec1f20dc0f1009c1c8dcb0cbf79aec3783f715a6595d170368a4619a3cd992dacb3eccb7a674b69b956e7d59ad4499f2c067d9e2f8491c306caca39bdefd93266361e8f546f3235a47d2c1e476b25c69879ced74e0335b20d94585763 (by decide +kernel))
    (k 7 9 15 0x6a81c56b01674a6ca1070bc564b12d92e9c3d9b8aa931679464637a912c3d3da4050d4b5da2de6865035db475ee379931783850a0d3e68ec19769913730bd97efe1b243bd2a4d33dc9e8c400ec788b2d2a5ed237af332eaf0f25691a55a9df5b81c585cc4943badd397f5f69367259965166c37489c59d913dae1c6f166c3858beef03e640f604725c5365cef34a2c125691bed244d13ef991aed244f946fb49131cdef37489dd22cdc9f5788b22f03da48be0c88f2237be2e4f2b36689bbcd6b2a9607fa46eb8af3327e65f9e51ed7ef6311b28b361e8d97cfe0e98ac19b02b3c81e79caeefb205a2e9dfb207bac882365f3d14bb9e4898167922f830ac12211ff3237b2d16e5d968fabdba6798d37488c59d0cc61916e0a07e5b188e540f09b189fab8595a272a038bf3224d8769449778a45e8916667ba61e8c9267f3c6b9e7874a25f0615e34ad5e0e25ba69944ca2ce960783a5848df8ce12641cc1b5072bb3dd1600a76365ea80c00e198480c59dd723ccf29964406cfe79b3fc5683cc81f23162b3af2a75ecf8b178323baecf72b40fb2aa6037499f168b910cf6311b2f9ee902ccfcb44e933ed303ec60b45830af33e7b28737491ff3275ecf32e931a6e91198c59d0dcb (by decide +kernel)))))))
    (s 128 (s 102 (k 7 8 11 0x8db381e4973d9deb3da7dcf3e49589f92e0f223d198e4f6db67b1ba0433148f5a2e1d80235a2a22b356ee7c26f8046637a64a4de4fb7bde2b456fd635d9d94d49bb7316e634a7ea8765650664bd7edff424d15069377a6a5d65141c0f06098382dc49373e7cabde02570b587e365a7dd78a435b29f7054b04c0c06631db5465bf9dbc689579c3c67f96a64cfd447d257ebea0ccc12f33dad38801d8eab (by decide +kernel))
    (s 90 (k 7 9 15 0x18ead0f10ac1f3c1ce614d1ea8856fa1c67b7a818270aee1eb3dbea236505fb8e6e7989327a331be7afa3c96347c5d3c96e3458f95c568d6aa3575f182614cc775927ce3c0524ed60b27f1d73c5dbc6a4e4b2029498a714e64dc00537ad163d902d1198de9b27ceaaf4066e9749d33e0160b8dc292760297a2b35da0dfc6f956e2341a2f509176e9c19aa9d722e05c57ab87ecf67ce958061eaa5ec78a7d91cd3ce499315b8cc56b5326e080fb24dfb2c34af466b8c00ddeb27cc9bbd331e282a5fe33da236506e39a57cf3cd54b72b148c9e8c2a4baac9494f994d91fa49205c1324d53d00feac564eea64d929582d7a7f5cacafde3cf924dc924ca12583325ad5e480bd192c171ab3ea995ef5593eabc2c16a2b8df369889d538d7a6059edc54beab31f8f940f0a628d60b4c775a53 (by decide +kernel))
    (k 7 9 16 0xa54f57c13e5396926ec39c8f73a097795251cdca688c5803248b74ae49f2fc44dd83d3f494d11d5644cc66b82e81bbd564bb4a5306ef92554a783b29b6792bd6136a901292f53aed9cd3e757352ada01e7acef2878276902e7982bb6db93763c53c4937d1e274497694a6eaeb436175993e58aef491b67f2d1647fce7693dba7c96acd16a6e84a7748b25de5e9f56b36eb323ddabbd3c1da72b82fcc10a6a5aabf7d2161ed4be8b51f16631db6913ee80b0cede877ae0bf182dfa160f7abed3275ef695eef5c1787b4f551d562f92c168056e2c3ee2482718ad576ae2b64bc593d01270494eeb3559aab83d54bd8714c152e0b58e0cce6af7054b02fc68f54fbb9f17f9e2ab04ed7738355a96a34f25ce76b8ad5eea555f9ce68b34a6083d79cdd1ff3fa15b95d797952f8bc6f4df2f98bd2fe5019d33da248bcf9825477598c6b (by decide +kernel))))
    (s 131 (s 118 (k 7 9 15 0x25b3dd765b92bc351f292d1325ce4b7c1c2d8ae6383c2d8144c3c534335a9cc176b950e4eda1e1ed903c6a335a8dd036da1e1476b279811d8d46c9e8f898ccad64bbad2b5515b5d9e7e8f23de078735a791e787a66a4e97c767ab35a1cee9e99ad31cbb7d8f94caeb35ba77a18814a8575e3395d3e2cae737a66b4c8141719bd6a4d399730552e5dccf5db079662cd33674543d066ba73cbd331c908c4b3dbe569c1a29ad7a66b4d6e9cd6bd3b662cc1da78fd3e2f4cc6a59adf2c3fd442a8b341da52f7a18e06299511f2f1fe7a0d6e0a6d9e8e5447cccd6ed6a9c3f3819b4d9adc3c4613f1a8c93cdf4fb5ca23b1f2da4c7243c80dc3d450cca472a6adc163b31ae2e94c5298b672b031660eeb018a4afc1075da63ba35b079c9918d133864cbbace9e1e995da5cc582596d93a9f4be7e48b381a0d5387e966749f1fc0d6d302aaadbe66692a06a5f07c92be521c15f1e0e96eb91a8e0b (by decide +kernel))
    (k 7 9 14 0xa59609f699a514bfdedff0dcd8a72be46e315ecd1e6b4a1582ea7e4acd827d9c27e71620fb24dcbbb812d4998d929507b0797ad52aa5bf527ef4a072aefb9e5bbc57897ee23d198e4b2499e49b3e1fca237ad974e53f446ac41353a674e2331dd76b6796e2771994ef29eae652dc4bc41704b301bd7292ef14a36c6e1293a506fcc46a3719eaa6759bd11fff33942e1a0d3993751b6badbe315deb254e3f312c32fdd46a9789e296edcc33e781ce44fe06b4b0198de9cadd21e0b2ce550e3de570b52fc9cceb78678dde64e472a6cccedefc13c97a34533a66ebc668bca27d3f8ccf899ee90b96273266197efe70cc5794e8c6b33b2e1e20cf99e3c9763252541a8781e0cc6363966958a60e87139a89c33859911f8c68c68b87c5e619207c9763258392d8d1b92c1cc12d8c472cc0799649d7c2e9257a66eb79f074be731a0d5307ba1188d11aa4c9c2cab14c170af1b270f1ad94c156d20d31034bc62106a382eab (by decide +kernel)))
    (s 120 (k 7 7 11 0x12edccf69c399f959bda70e63766038ef297be39473da94abc7a8c5aa5e8da681f4392ca6f90328b5702dc9f2d3fc32e28a8664e929dd29149b865e9d96a4d368f51f1663f1babdf1ca394d26ee1f3bcca6f933218da6d1c0fe125d8f57138dc9bc1053e595e2f48f38de2814dd68eb3715cb933706392f1a736db67e38ac1745c669cd2c9bf289674d0b (by decide +kernel))
    (k 7 9 15 0x2932783864381451baa9f471495625077ac16a6416ab34ca649bab3e1d8c46e7742966994c937a26a7824d82ca7ff1769a7fa9e44d96dd7361375198cd2a795b2756fc2c687f503d9e59aa456e8cc6e335f39e5abb9e4fa0f24ddc5278bc0d599a8a6063cd060b7a88b92a577355b956e9b4d84d198e5406ed60bc592b97060a47bc0c16d8d19cb3c1d578aeaf5ab7d009049939ccb7567a9e3fcf39967a3319250f9a048519d2b81dae8f00deafb5b3df9d9d2a2e3fc76b95e5998d468b57a3a7abe48a592d13e18add282893d7a1fa3e1f255bc4debd2b74f550d156f2a9585699ebe868c0bb1c96f94243b9c29324789bb851c981e1c332770856a4dc02b3b1a1c168cdf3c0f0e8d8e59d5699b6e9922dbf38bf2995251a4f864b9c1a64dd46f071ba73bbb2d54619b1937a2a7d9ae535bd1137aa61974b933596fc5f66a8d5e7365f654fb04cd0beacc6f4dd34df0fea9dc01128b166ad561fd64859ab6925a27c5c55a748347ac07eba9e2d0bb4f9c8998d4b4c9d70ca1e449a7a6533388d95019250b41aa85e6792e06ab6d947bb76672a5f79018a85f45950916d26fd0c1f96ab52f0017d143704e1c13870ae876a97894961cc9275c1652c9f2ec992cc9a327ba68b7e7a4f8b01bc7f0d569bc059b45e0cc6a32543e002b53f2dcebe025619018560a0aadf8755aa8568452afc914b554ee7c02d542b470e4bb1c73 (by decide +kernel)))))))))))))))))

end OMA.W315Endpoint111Case3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 :=
  OMA.W315Endpoint111Case3.closed_to_case OMA.W315Endpoint111Case3.closed_root
