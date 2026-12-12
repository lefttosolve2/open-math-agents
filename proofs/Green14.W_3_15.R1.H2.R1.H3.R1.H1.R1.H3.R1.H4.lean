import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-!
# W(3,15), extending the case with red sites 108, 111 and blue sites 85, 97, 109, 110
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
namespace OMA.W315Endpoint111Case4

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



def initR : Nat := 0x9000000000000000000000000000
def initB : Nat := 0x2000000000000000000000000006002002000000000000000000000

def palCh0 : Nat := 0xab2c2864a6acadaf2ab02e2ba7a42faa34a833a9663676a2a03237319ca599633a35a1754238a3393f798f9f3b779e9d3e3c977a9b947b47989a44406296784c927d885f3d81807e9384605e7c957f904543838d87415b8a485a8b4b5d85465c578e498c50584e54598251534d914a5289864f56
def palNc0 : Nat := 0xacafa62f2aa73365a42b3499aa367432a942a8a09ca2a53735a13a313b8f64383f9e39a3669f9b984494473e9d974c76969a403c92753d9388957962607b6348438d904e77458a414b5f588e7a808b53838454495c875e5b46508c7e815d4a51784d57857d7f5a527c914f5956898286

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
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
        i.val = 108 ∨ i.val = 111 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl
    · simp only [c, dif_pos (by decide : 108 < 217)]; exact h108
    · rw [hc_lt 111 (by decide)]; exact h111
  · intro x hx hbx
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        i.val = 85 ∨ i.val = 97 ∨ i.val = 109 ∨ i.val = 110 ∨ i.val = 217 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl
    · rw [hc_lt 85 (by decide)]; exact h85
    · rw [hc_lt 97 (by decide)]; exact h97
    · simp only [c, dif_pos (by decide : 109 < 217)]
      exact hgap ⟨109, by decide⟩ (by decide) (by decide)
    · simp only [c, dif_pos (by decide : 110 < 217)]
      exact hgap ⟨110, by decide⟩ (by decide) (by decide)
    · simp [c]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 107 (s 112 (s 101 (s 100 (k 7 7 11 0x45af7bfcf444af4aaf7d8c97c649dac07a9fbc93044385057bd460591649d22481def0ac55ef51ed213478f80621da3a478b3084f46892c0b18af8e16c81ec70f8ed3f7ed66345101a3e305ebf6bd189395802a63fc8519c0f63748519c0fb5873 (by decide +kernel))
    (s 118 (k 7 7 11 0x1207060a76b95d50199d698f75825b2678ccd037aad12b59d7aa675abacabc4d04506d1f3d523bd21f69865b7c9cf7aa05599689918d8be068dd1658f50659670f3281a0dd41865350712fd62fb551a0c59a321d033aac468c22304fde2a675a6181c87aac9e9b4bfc52635dc9a8c1207d5abc19b0deb44120ce87e3 (by decide +kernel))
    (s 119 (k 7 7 11 0x94cf0cd5f8752e0e8b56f0e23a705a830cad7c580e73675cf8c93e28b2599a04bae721ca2e753340975d8f570b8118fe30198e9745646f63dd60871d58e35c91564b4a27c56a59282c701f8e6b24fdf08162980aaa3d1924c80bd4eb80a16b14aab1625ee7e98f778a54b45c9101d8c39893 (by decide +kernel))
    (k 7 9 16 0xb5cca978a2a77a96035506f9434072555018df5906e7cd14081be56779570e14275a97035c82683792c141bad096566589381b034eb81a65c0d7a33caaabccc1c144983712c7225c3988c33471551aac2a01cc1c1990cf999e090bc82962a5c83965421e068966588c8b248976a6535bdb44e15aa6e94624fab65aa71ad1e3c4917bd6bf50bf88398a5ef63c95e83944d54a33de2a1cceb74b128bacc60c104d63fae0e81d60c12334530c5aa6b2759e6eb5189301d8e9438eb5508730ac4e395cb56459299ea41936eacb592066235c8a4bb88c8b81fa688896bd05c8a6eb44bba8d61fe4f9eaa318ee5a958c066371c640f5582aac49a27225ee7e86fbac3686daa3aee8ab248374a6a81d874b0b85d2b1e2475c568a2555842b5475d0d4bd501aa343b259265d9385a0e3225c0c149bf0344949ce54bf119355f21a06e75d57a9258bf46f90609624d92eac3a54035a3a7850617d4d8182893327a953ccdf3c6a2b7561e17741cc46392652897d6c741b591203b0d8b0cd2b934e2a81d29a8eb3590ad43575e1b410e7d7a900dc50ec735e209300723824c01ec7f5fac2984675439d08caa26739067d6c375b1895204bbb9c184941bd7613986d7a655e41b88e963b8314b06aa544f2b35a0deb84ce24b1b0d8b65a940388ecca7c9c9ce4180a0d39bd6d9ebc4b9132d554a603b1a8d95720906e4322c145a81955cd60953ee4ef5a55823bd884b06624e87e3 (by decide +kernel)))))
    (s 100 (k 7 9 14 0x999ef29d270b50320b040e0b560c22e1429e262fe4a100c19e3156a1591a16aa159684c0f06cfc54bc29ed0a8512f156a0662b4c68c14bf4f65a1387920706117c944f570b74e030621385bd7856d7c3c1e2d260f94a5e85c2a118e1820580cd240008c56f1e87eaa56aa6322e92c50469102402c2986d2014a3c36a1e9926fa5818b078603dac6bd489c4927b9acb701734ad26d27eb510d0e0b6ca9f0fa305525c4ae9349218291feb65a37a8c54450e0b54a9f068c5365e960c2178512ba489010387382c36f5e8b436f5664e112ea71185346290bc0e946714a5fa3b2d8b454bd64c719b2e2150ee6301ea4008f9245faea646d45e408429eb127c315af467039a6c846d9d16445ea74a160c5402b6c82a57d1c85189302ec7593392438d40a1cdae460ba7853519d1217b548c0b7c91dc90bc2ed48c39b9803599dac49d0d36eacc5e2f16cf8586daae6dfd24159e2f1723687a596d62d2b82e126402d3e2f6a04bbfd786d3278a14d2bccbd7eadaf46aa35e12434ff2cb6e12f70e5674fda77cf53b5a94adab2dd66f9eb3a4e5ebc0e59342f32840e3e589aad2344df1d2e0b4ac198b3 (by decide +kernel))
    (s 118 (k 7 8 14 0x3e6055216262f2c852ab25be4a3424196506d15ea9024123446bc53a8f029d0158be52a3556af183a120c8bf18b3c496eb908784901dabddd58709da2aeebc5918b34af550a94b3a34bd5bc2d30038787835573e9245c5ecb3453748e4f594d620a6c325a4c5659d3ee98b4221a0ecb85e4a972efc92af9215d57c30e5954c5e27f2e962f13c2da2eab499b13d6c341926927409a54aeeb2ac146badf43f2b7917e31660cc1c533d6912ca1348f23f8e07a5c56090182079a51a34f2709a3cdf94d8e099a81b57b92562c8eca0507aae4d531c831715a0d73212be49371aec0954b04b1e86b9a511f960a5dca812758885abecbc183314b919e89a59a81a960b3523dac4b (by decide +kernel))
    (s 99 (k 7 8 15 0x3a4b3e7da62e16a96a86474480bcbde17d9e45b4d2e4938e952fdaf92d7f0f06734c6873a553e9bd1e7992c5133c532a59be9481d68b759929709a29beaf11a73c11983c3bb570c969568ab2ccdf5788c0b1af72c7159beafdc8d4de272521e381c560b768176b9676a736bd14564590ed7962a6f118d6c5a0df36ab47591faa196ae3234f2aae6bb59cf8c76d1cfba911ccf04c5ee95be8647f19176b17d053fc4d6ab755eb9154db0ff8c8667da91dc497342381e2e25c6d29695a281d14ef2ad154b052388c14e8cb94f94d6190381f00954b31ac0694355828043f18a76b12625e3b58915a95cd5258775c4df2455a12e8b54959d68360faa4beb335dd655ca48ee47c23d56afc541cd6f95a1266584d6bd13aecba90e06b591e19a0b7893f18b3 (by decide +kernel))
    (s 98 (k 7 9 15 0xb3e7d5f3826861583e7720a6d607c67af0afc7c1a0d9ee4c83f7285c2a7a3d7956992bc47c3440b34a73032d0f8f1902c29a65f2a20f4262d967869a39938c853e19a50f4c88d2cd2a302e6b4ca9ec7a658e05ed6359243927cdb592ad78b5cadd2578a8cd705a387d1a2bb7200b65f5a57f5b3f06493205ba9a493ac9adbadd9e132d84a731ad47a58aa5ef9c408c380934e69d7759240e4a071ac39c1749da4ef496af0ed6c385a0784a57b583d1d24cf49d1d96c5da7a82fdcc025a34eb387c67c48fab51a21dcc42dc3e8c062354e35f0e11e237800a17ed30c120903b0f6ffad26b1d8b948f75bc12d9f1a7324c84a6a3842f6cc9e15ad474302ec699f3faf9d92637c7a5c57aa0c5e8535fa964c7e34545d163f5f19b314cd1650bc7a580c14581634ac16c5e6b7a8860e19af3a17b589603605ad8dce5072475378bc66b42b1683905344c9c0b1a6a315d3a12a40a4f19f1a8e2b5553aaa168a647ae8a8b45853023acc8af55462162a8e4635a260fd07795e8b69d1d8d2bb4c91f76067aac8c26faf975972e4ac7b58b3 (by decide +kernel))
    (s 96 (k 7 9 14 0x1b3ea037385210a42e35ca2647b5f0f0e8b77ed4d465094b454211c644615d41e84c598d863335a9699a3c1ebf2aa6957439be472a142bc010d53e2d0c170a42173588f8635f25e868958f34a8c29c34ac4f58518e99b3d1680e29023f2f669a44fe5b280c6b9ad1bbe46d683a4d24eb100b8e92a7ed6b910b9f2b2e6b12c56981ccb79055a5e8b9e8bd14dc1b8e46a85e6116282c5229d2da6b17a305318712d2b2e7abc75a4452c5e8f88558f155198fb3a4db4cb85316f954dd317058a7485217b17a30c99c4b4ac07a9706bc5aa17e8c4806239ca779513b9c6893ae006c363db25494848de2370a384b1f0dd31f05eaf5ee354c00f873912e8735d8e92bdcc4d3cd43b0eef39af5fa8825f35493acb6f1504be6aeb2afd65bc09ab1fafa54e9505b4d5215eb499b135e166368ea7dae1ea54f2a57a5683918b3 (by decide +kernel))
    (s 95 (k 7 8 12 0x59420a267c647baee9d2f052f0a7099557e558134066371e2787837ca1e954971f88be92f794d7380dcbd73594d620a6c305a6364e636ab4a26685e5a64ce94070a1a62f42f190d06534019f540f23c70b0a7580d43b88bf018c8b758586a44a0349bc2fd715f9735896aaf3646e97e1c2b812feb7489ec3bcd25eb9cd2a569cfd52f15206701b0d8b04a5e62684310201ec681f455256c59a7870fe4cee312f0763 (by decide +kernel))
    (s 94 (k 7 9 15 0x5681c1a381dc62783a102258baf7d54063166b3526ce58b04cf71668361dd7aa37891cd7ae8bd5901672af5c86d68a37a4d12d122ccebd4a004a0dd3e0b955ad1a0dd2418b3bacab8cc658b54b121637aa4e888103b8f684b52d10a091ed0a3db87caa0cab1672395b3df032d8141e865ed2c98ce0e99bd3eb59b83ab15af575c2bc2e133ddb6c041aa5d68b999306269d16bfadd68d053d2e12db40ef415bd599339bc415fe455cb7155f6452e59105362fb32ae5e2f46db0179acd6055e170b90ed1eeecc14878fd7a951d0d3a4e6067df101d0ed24059e978b840973c53003228c9cd3ab6dc265ceaf9e96a9c2e19ba702eb05ab62e0b39a44bdd68522a2cf0b54a9f022e0167a5b65b29ccb6b57876b61c4d03f5e14c1ca8b362f46082c174ac582fdf4ac5b0e725dc122fd4c00f078a60fb8ad6a3003a189763 (by decide +kernel))
    (k 7 9 14 0x9953db3808fd499d4e07ddbd981a9c8bd2ec72929c892ae4f05a0a7a892af5305a254fa393916170a998ac8ff3e962cdf389f3c0ea90ad640d60a9cbbc9e54c29c070a9c8bb1e2a97314595e994c578c8b16605a648fe3f942be67b345e50b391fe49bc5e47dca816647f9e440d0739aab5855a3ac8bb549aa5be6838f182d8bd03811b2b2ba56ff191f4b2cadfe76ad97c45e837045c0d26b80391624cbb4b9ea6a2fdee3d5465139c9d60322b1d2b1dcf628a66d57fdabddc672a92cc958aa6b842cb980e536015010c8bf198fd3e1af419905c1a16d7232dab401e22f058bd72e3a1a6673431a70c2e35284c949cf4361c2a063aa7ef6bf6804902e9f4b074188e2b5480926bf690b84d8d3afaea9afa1f970ae18f0ba6a94803570b8e87639ac4b (by decide +kernel))))))))))
    (s 113 (s 104 (s 121 (k 7 8 16 0x333e7e531f2a172c0d46d1fe391f65cf3bed78e832547c68997548b75c09e7b27c70342d92d4604dfd375a2df3d07935692443542082f2c2819e1e3818a6080a330387559ab575ee8b0e021723118241ba9c16ce4eb3085917e90248639a606272270c9bafa427dcc8e0b7ce291193908305c4dd305220268c8c4e85a560a040cf4b2429e12899d2579c051dab9e445b57bb08023c581178d0b1274ac2efa506f6304b1ed6c556e582c96459945079eea14e072755b638f82ab4a11b73 (by decide +kernel))
    (k 7 9 17 0xda1b5466ab46935cac39c160fa419dab2f8d55003315cbc39c0dc75b68ee0722b035301c7cac972cefc660cf528e0a16335020a6197a1f3cf521ac67235514e8c19677582e75ce99360ab35bc30a6dcc4755e2e24cb8490cbf1a3c0723a3daf871e315ccf1caf705ac37039c709ab9335e02dc630d56b8ccbd4b9eab3add4e8b2cdf0bf3e828d1bdc6aa37e3309acc2e4520d26e432cdd009a3cbf1c0f1c0a95e23959ac0fcb35b1e997356a7959aad76ae35d0cd5aba347c0f2c14ca2b553221f8cb36a43cafc9971afc633918281240962bded72b22d469a54190120796ab022bf58043f189311a162b4543406e7c48e60fa1a3047595619d3e8e803354628e25a968b5fbee6e9b2409b274b12d57cf905751e8f171ba245a0d093397a9df22505fe5ef53a260bd08a120c8bd4b67d629916e3c522c52282f55468c97cf53a0c29aedf3c894e4b05e8454620f199934c8922e822c52e37cbf3cf225392c082f4633c2d32f928cbc7bdc28f72bc6aec1c4167588d52cb078964b0793740270a65414a281e869983c15e9079ea311e33918ad4afa7be71204c4741c62a27064464d94c9e4c9c7fe97c585ca93e76691d6d9802791d289dc111ad1389363c544b9930bd6bde1b579c011b851b0dd26234a8f07a3068e25d8d2b (by decide +kernel)))
    (s 100 (s 102 (k 7 7 14 0x2309018aa872f5257b96a4475592d03c240e23859235e1c58db5961559f02cd96442932c856a321ef71abc27cc0b8cc1725c8f1452038429951f30903c2fdec43cc450b1c23dc29c1695eac5fa963c0b6a6544b160ec61425c054ecb35c3c2d964b82c79924d97c0e798ff2e788aad2859833 (by decide +kernel))
    (s 117 (k 7 7 13 0x1ad65b141bdc60d1685e272cb9e73e28b258bee9a5759598cb2342791f6452a5da6bf02b2ee233dabcfc85661c695a8ed317c2b1ff91bd46e333d532a9e4605e28dff9927189cb344db72b7398f5323649771382e34af97009c6f12685ba5d2c30707394a42ecb (by decide +kernel))
    (s 99 (k 7 7 13 0x6565e2cf6e507781d24429c67a97d96e70946c3041068993159f05183b1c288e3e94390341b17ced96e9c9db15e0cb345c2516996290e795d640663e4b5f595265de14068bb0b28e0f4b31a56e3a573dcf6b3b4eacfe971be70663cac5223055bb10a8f7718a2382d2b1660af920a4f544eb781132b356a2200cc7e3 (by decide +kernel))
    (s 95 (k 7 7 12 0x4a81c4529ad11b0d63d860e9ec583b18a40aa84e178a50f4c88f8b7cb96ae9f83c9a35d15a8a74fd50ac39e57590198e16bf574f6a31a56e3d5638534c88e3cb329d22ef9517b8cc6c94ae071e08127e3 (by decide +kernel))
    (k 7 9 16 0x16a25ce1cdb6d65e9fe7ab9cb4da1ce459fe7ebd2d86d71cfa905a1c71e5719018562900e76acc7393382ca85623aace688a38d46458290dbd7d0c063415acd6ae464b553c1b3630a00c968f7f19646ac34d2e317ea01926c051cb1dbd509a2ed72b00e36cce62bf198e73e273e28b338a7805e23aac540e6a2384e039b4303ca9edeac6846b27ab0188ec78a2426f8a24c2c4e14c06c5367afc180debe28050ebbaa5cf945d7a262b2480c4725b668b33158cde02411f8e46f902fd58a134498f30da4b830186d0da9ce7be908c53400ec97ae940dba4d5d58f37cc8c51231fcbece578b2a24c6b11d8e123425db20385b255b667b931e693009f169093118537cb2be669bf3153ac16acd6fe7ab84478371a56a309be1b20359ac56345865e039febd50573f9f2f1661582d05a0771b570d1d12742cbf33a6a71a8cc6cb5596496a0db188d4ed93622c4f15146093eac0f0912e232c8092e866bd7c505ed42ce4605ce6891ebd66b9fc7958edea9cf8c06cb55b2f9c2f63b24689bd9c4ea3d489e14a8074311b55d7b50b39184d0bdcf97c1c172f7398e4128afd0aa86030e7b34876289e99e9e690e01e842870799a4af11d8e12a1385384d9f14b83cff25423167190a065aac7591e08166e34ae0b1488e3cb223048c5681f2789b8407893acc97168a0527951266cc0fb9c2848700f27551024e3986d13a8d93890066cc6b9530aa0711952334f5e05b9e023126a36a4452ecc5385a5743fc8a447c7a2d463fc808531a56e39ca28f770212b1679953b56e48e1950d5e580dc78d0b (by decide +kernel))))))
    (s 121 (k 7 9 15 0x75a3fc08d3acae4fd9b3f67c645a2416916a7c4f9d0703aac4a16893bcaf90a3680f1c114272f151afe5a7b50f382ef3d78f112e322d1d8fd26982c069159f468032f4c2f4cc131dc1cd908314a129345d0802b2e6795ee74ea45d195ca992420cab11a56591533d87a85f6371a165f3983ce6cf55a14d77984e8ece3c44e9ecee34ac39fa4972992dd6fe168998ed2a85ad4a163cad53d9f075fa9970305beab5633bc9699689918d353a301ab04c853a14564b61f3c427c2c5689ceb15b38ad64d861eae140d56b50e99588f460a04d0f35a9829d313a1695893048f1218d1235f6bfdcb344e73673a6c0c60b7b36323c326424d6b51d67d3e0ce2b67c48ff1ad7e90e7a5d658b05f247f9d6b02f122765f1a0e060b688cf8b8ae5d298311e2de6c6e7889aeabc51545ca2ac33004988c1a556619656a68347b88666a339a758505d8d2b0660c885d1bcd25bac1277a30cbb54388d9669964b91a8c36fa5afd1da89d065993e4703f4dafe6c6e5da88fd2e7889aeab0562cda3cc8819679543a904695b73 (by decide +kernel))
    (s 94 (s 116 (k 7 8 15 0x34c295edcc54085278562e82cb2e635ae513a52b21af9214c799a7426456952cb1ae56bb1174cd33b229317b3c8bc1a34df009264eb2bdf224a5aa6112e47434ce2b575e6a94dbe79335e29cb7a4c82d8659521a4180d75d2f89d655470523d054e0b8282993d4c1fcb035e60b22d845bb48b098adaa68cd46af74743d61974892332a661bb27cbc78660bc4a140f524475ca91602d305f514c0f0bb2ae761b45d1c941aa60764cd9a29de147de1053a7e5a92660e8a0ca8358f34506e77fac148fd51beaf1765d5623 (by decide +kernel))
    (s 124 (k 7 8 11 0x2b2f5f282facbd7cbcc66b51264c727c452a795f5d642b018e6af3bdeb85f4beb8587425267923c2b2e6992ce0b6705c080311b2e5354272b0b060f6408033ace691254eb6a82ef2c7c2a8f55460f470bf7b1e1686258e58f09ded4a374ab75183067637dabde978f21b85a4d5be5af5265cc53eb55a2d2e20c2b75d005ff2d78ac9762c3e8c7980cb6ea96dce72cc2a53a4035706991acb99cdebc3371f4c8b65a5930279598ecb (by decide +kernel))
    (k 7 9 18 0x52791e1d657c323c563bd1e788c8749ce7bc3a588d068d032a7e2e11d08f4b82c3257a0d11aa64685e2c1e6032a78f345ac9f3ca2a0cb51852e14560b9180c06aa44bc0f1404162312e12dcf5b2e128b1fa384e55960a80660345bd41982c3225c24a33df2ba4bcc32e96e156d505821982c4b01d0f15f224c5264ce6e9427e9abc2c56bd1d64a1c326115ed44b9475c16f963db225cc87509c2d47a30574b0e16aa8625fad968ac70da64c7e8d61674a3a556ea3060cc79f24b9f9010c133a68b42f6480cebfc80c1ea51f261bd22e565582a246b08f275a8d12c7a24ef51e8c4988ec6f912e643a0cc16f912e643a53e8ece4b658f7253a15364f3c4c31264b347eed92acc98adecbd675e293791e2e2993253ac96470586d32487629d898fa344af2525f3d472341d908c298a40e884d827f35101a2b59d7c96250d5d9c79f260b9d77e60ecbf7a51ee75bd30bcd36df8f14a051cac882d1d1870534a8d0b527ea6dfd4ebc13758be68747e7c9c18565cdd5845e884d1e653713db05b0ed99d6535d686a8ed9c170cb1e28d98f0e99a756dbc17eac2d4e4aa762d1e0ca6fe547aba309abcc33220b41648580cb2fdc06fd6278e44681393bcec9c58e60685be64be1d0a569d24be9317a3126232a7aa2a940a28ece99b2f560e746b6b6e8df34ddb80cec7d9ecfb35efababa7a532202a5c6d63ccf2ab582d5ec5a093ca64c0dbf7af362699d195d97834608ef549d69e24a5d0c14f914450feaf7a011a43409c0c2b2e6ea897a4104dd446db7b235345ca4035af32ad16ce8c73bc060d58321e47985c0c4988c8b (by decide +kernel))))
    (k 7 9 16 0x55c4fa70bd2348df05c2c8b005ad61cd4825470a22c01624fb2cba5b36d4e9fd05715ba5ab12ed7c1cd14e56026ac66705af5e9fbd29b2932169f7fad861913865abc715d01561778acd1968342fcbe6ac61cc16a381e89432609287312fac1f381789121183381b8ff2dddcf2a6303217c5e59418a4562b71a35e2a0ecb4526e24c751b972ef583b53bfc6335a9759b60677ba95735bcd9572266d9d561db3b4cd1d33be5668abc660cc968a41b851d4a99564b714a99966aa724833452e15ff9e1a0e6b6e6230cf00bda84f159bc39a2eedc0d4a36e743f487761b87b3f8067a9d5c1d9649f1a9b2e8b33864ca55a69d73ad5c1857659ed8187149960cc47e91179b38cd2a6c755a3358f63118d6e4112e2bb2ed2356787361a7decf11178d0339adc755e2705ad0f944f27c1c334527d091a29b755a1c9c076aa991d1daba59bc94cba53bd56aa4cf8ae0623b583ba62f31f8dc625c28d61c16e3146b09acd20371a35b24a9c7a0c470a74ca44c7e1c522268a9f16035d92a83fa95c3b166371d97f973d9f00b3d5f52b65b9e6b11a379a9b00e3543918734da752be39aa079f3fc28d8a2a627c510ab23a1b8d13f0e24da55c4fa3366038c8f2d607108d54afb2c48ad8135950471ce326b2a459a5abc09af72c5c0a988cd98d6ca37aa40fb9f3e2b64f01ae6b31bd4004ec913c57e3c51077b2996aa6a2391d0d4624d0b (by decide +kernel))))))
    (s 104 (s 121 (s 102 (k 7 8 14 0x1aa0487c28371ae407bd25cb92e1ad78f70cb96c3baf54fbb02ef579112d01aabe6b32cc6b1e0dc9223629cd70cd6ef2532c0bb5bcf05db859a9970335ba3532eab41babe781af9740c980dccc0f0b555580439264b1e6b3ad0b05367921c948ea1530342d2b119256f2e5525211ac1e92836665b486973207cdd509860bc7abd29b692d366a342758a64046494054ec8881aac042e4b655513a17b913d5735c8cb6925c413daabc36c1ed222ab02ef22703eaf06763 (by decide +kernel))
    (s 117 (k 7 6 11 0x9a5dc7bd64efc52e1b3a3c7925c9d4e0b794f927f8cccd72381a2c9e8f9aaac96ef64c8d2b (by decide +kernel))
    (s 99 (k 7 6 10 0x1050647b2893acb52d2a98d46490ee0ad7a613e4230e7a5c298d1387362cc6985a02ef264cbe341c0c12520ab630af4c0c477913d89aeab (by decide +kernel))
    (k 7 9 17 0xb4c7111ecb35b2a09bc39f287713c1e24e54c728f7f4f9e236a164af61937c5dcd8c2c0aebecc9fca6dfc08d072305b2547c9c16916b58668f93e4eeb63325ee70fe1639388cd3358738563cd205dab278828f3428d4d958723266bcb530cb999ac2e33c391873126a37cdabf75a66ba56afcd76e13f2cf6d11b313e668f55a41fbaade188fc76abb4eb9d417091488f3214f56853cf82f0b7485332ade8667c623e190d3efcb258809bc535f802d966b944fe341c8f3319f1d1eb5f2cd6668e23658ccd6a334c6447058738c89c3bfa4407751811e438f9021d62731a65fe44fe382c49c0e52e044d19eb46a046a5ce5207a8de1d178b07926070c46ab00b1182f1c146f02e6b91d57e904dd723f2e4e0c8f5d16b911380afa886d64ab64cf7c16311e16c92a13b267be0b1e9649ecd9d99ab0f2e7f178b6286c5b2494ebc52511c8c138bb451be64a9f3baeb374bbcafac9d02b80e497265d623d2c46b3285dec5e24a208a99933486695ee78297711f9785c172ae7914ab089a091a6e792d22cabbadf38d577cb333660b792a327792395617e588d9646834af54c681749ac8933a2ac3686d03d9bd022e94f929f261cd6659a9ae13cdd2e0759b3d4e9fa9e3bb37ce28dfc3366ccf1b59c9d735baea74b3640c1710e624d69e20451a1ceb307986c46d3389aa2083b86607a58288d0e7c3a5a59ad14ad07e58643b9092470ff3e6ba188de6e20b25cd2223f2f032b28777668b43e196d94cd0861c002e46691249f8e9e624092864a47923255a3d4388182f1c0a464b004988e73393af95c18c4845f8d0b (by decide +kernel)))))
    (s 94 (k 7 9 15 0x4c9510d010e168d08472a02171ce64be9053fc88c67a725b8caaecb74b6d52c451ec806b2c17c971b2c1f8cd0b8c95f8b8dff24588d950b25b8cabecb62c6b7da4b6dc4633d8659d0cd3d7cb7c1c2dc141168861b8d9686024cd392e499aeece32279e60c2f4b2576eac010e11d60da6853b75616dc20188d128982e742300e365ebc36b978b05f00932ba1b168e1d5387d2d11511808b470f0997c211b88262971b5bcd2521852a706795ae790188c49b17a335a2771820b8a88c024ca68f7705344755b1f65d8e56cfe491c6879be5d8cdcb249aa6f96666cc6847c9dc9a54fe58d08c29e28d117242b8f32ca376da034c9fe70b90a3f3cb20350bb49b700c590f5406a163588f19a66e94f4cd968348bae50b61e25086b71a0c32a7bae011a281d320786868b858a9d6a58a446e334ed719c253dd51be3834e9923c1664fd4960bc2c471983e478cd13234e846c7d5fab87d1c25b4801e870b8cc76312d732117bc6ac23aaa209a275d9ce991353ea2563dac79a4dd0252795f5c3f49eb1ab2f063925badd4494b8740958dd6cb71953 (by decide +kernel))
    (k 7 9 16 0x748524f37e338e3786d65e0b41cac893518a443708fc019d8cb681ece0ddc687325be7600b4a9a0fd35b78e040cc9699eca14f1a0d959786cbc71ad1227b195039c0dc68905e3f2b19d924d6e7c704ed632409669cbca990d15b2d9305d98dcf8e8ad76e0300bd5c017c812c86d9c0fb2d4f1db9a00a66a4b17897e7baf01ad923961d8e6bd4f1f5205a014c9c4bc6623f4b4dc64de35f1d46830f6c8c3223c642d626135897432498d32c414da06729aaca077cd6258a89cd46f44f012b1929539aecbf481e817360ce2583324baba95352f522344b1f838e5b58f02ec6dcdc755ea54f94a0239a8d765c2c86ef8cf1224551be47b580d5ab3d12b5c0116330da67ad73512f2d6b6bc1e2390c8d6ccc7279b553d55d37ce11940db9cb87a8d8a61897e5b0d36337258081699af2d520fcbdcb040b5c0635cd7cb072532b591da89312fcf44fa937d28180da3e0e8315a656b23fc9109312c87e37cd6569801bcefd4ad7f1031cc8f1988d72218997876a2763d73f7d570e6b65a53bc4ec5b2f0f198deca67b2517cf0e30e6b04d4ca46191024fc669c6625d0c979313468c352c94ef05a348cb0cc625b2d6d36eb5c050e1865726312f06f9b1bc7766cdf93547cf24470d999b3b53be6f80619406d96dcd69ae68635b8d0b (by decide +kernel))))
    (s 102 (s 116 (k 7 7 13 0x197b27b5a0a5df28c9a9ee36460903d18ea546aecb1bf92b906cb62e576f53e45970f92a524b93be46d654f0669c04ac79a40b1ae8685e2a95942d9e192bd320c52ec98b1ad193d96e540dfc90a63cd07c963a90f71bf68a9a56694223a66c8d365c3c1a2844b576857da51c04a61d27cbc4850d30334a56844341e292d33d064a67ad6936048f89a13 (by decide +kernel))
    (s 101 (k 7 7 11 0x21419670a7ad0630bbc46674e83d26381b8c120c72dbc520dc29aa872bca9ea5403254cba0e6b11a28370a225ea6ba1fa4ce8949a893ad4b39a742385d5a27d7e558e6b71d56cb6b039dbb4f3d94d9f128e56ef25a4465924c9470106d914b1eeb0c95619cbcb215996b5a4d81238cbd0372bc970ea74169daccb31a5933d478a67a0c3305caf9a066239155a13 (by decide +kernel))
    (s 117 (k 7 9 17 0xd77ba259419568aa745073589c66ade579de7b646b9b2d7237c970f240eb91ae4bc5923bcd647b5e0e540e47c49be9701ae76f1f0106c920d5f162b952bc6b4449734788cd14507c580cc986d5ae8f1657e2cd6379d6aa0751a641ae46aa077cf1fc176816359e78f41d962342c138775dbe4e69348d5978301f258e0952c6fd5b2b18f39583d1549bab4d3a68a2b54644d52a7c1a2791e1934591d92160311a568d9126c19fd2eaa5ae7a84735d570dd7810e5674a7ca810cbc93a9d4d6231da5b4070b25b2b1c6a554b9aecb42e5515d8cdf8989af72dbc415ae5a6810469358f63b201a56e3a4b0bbcc894bbad0f735a3d02646b92c36c5eb5f2a4a6b91ba86d42d2a924335e283a121e4b25f29ac462cc12d5c9eac1367a5714297593c56f5a2a5e8a97a93322ee9953a02ac462ac471c2a045eb34a129d328311d2a129ee39acd23df0524bbcd08c59a139ca4daac522c9193777bed55e0a4d92e462b6542b4ad47a9738355de7bbdb72dab427f9868521df71a99f24605d2d444e55c2c962340f6da238b5e7f9d49572b224be19842df294fbd84298c1ea5c21765c33 (by decide +kernel))
    (s 100 (k 7 9 15 0x10a0c2cb521303d1242491203651db4dc189581d3325b8e1d3d9053a48ad31a32570858336bb5360a997174a0cd09c3c9067c364baa74f2cc401f93a10a4b71c2dbbdc893024b85c7b58a9931741a20b995213e1e0d1773295e60e5685a66cb81bcabdf290b06cb62f9285c3e4f27934cb7ed5330d81393dcda98ad43ecb4b02e32c5037871902cce99b3e4b71f26924b058365b1614df29c63f851e9963b94960f6b1ae06aaaafd694d13a5d390a5362e92abf5a57d4faa56c588dd295d129de1ea1e25362dc62b52fc55e25ff5e88596d9e0cc106ff5816c359bc2a5e0383c4fad5f6b472b8a03b2d8b61c3552126a51b388d526b1603d1caeae9c0765824ce3833c1d274f74d528d91816f98502c19d0ec629cbe55c76a62ab64b552ddae46d35882f73f52d445cab8c1aac55aa4605a270ec92dfd134f8ac164f0522d08d58324adc192e2dc7f94ac668ed33c9bdd17321a477222dc212555363cb92f6bd1ce58baf73da5ce557be54ab8e4bd5e06342d06e063f320582e1d1374e5ced01b00cb22dc3a6001663b563c102eab156a4ac198b3 (by decide +kernel))
    (s 118 (k 7 8 12 0x9e4e961517a664f476af680fe4d50db9676b8be48332ee49b0d401855f258bb2d91734cedfc7830abe1e0e924de2f2c99f2146850bb4499526e65d57b94af7367a9053698bc57be52fde5255853da51b0d142c3d26a9ccba4c8fcb258a2cd57b963ee62b4acb247ccd5a7f93664b78b62f928590d0609ece9d07652baa19bd96af69877582a823d0e0b5569419f3f55dae7a0d8665d2a552e6d4ad499aa1ccb2ef0369509073588ed5d7696b9a918b3 (by decide +kernel))
    (s 121 (k 7 9 16 0x153385a666f62c36d2cd60598d9551c0555531833413933cd557d90bd2b75751a6835d46996ed5692839e63376899b0eeb01b55240a45d2cd60b699aaacf9d2d0fcd5ee5c66af9ad8665bad2d283321dcd1bd0f12749a4a17974922e0ce9287a54a5274a65892950f495274a65e13a54392549d2996248e761b9543d2a521d49890f68930b7581b55997d4d3237d2a97a532d07c32e72b6bc7e20640d0f2a877085c972a87759c9d774ea37830cbaadd406e17a955ae33ad0b9ac46c9dbe5264f2618df4292ea7c60a4e92159772dac0bbad62ab44b945cd4e8424c79dada94ffa9a283865dc4823d48f711f9a3c782206898085c96535190911a9d1e00485d54d723d5f2cbf6fabc1397edf578170bb5d971e644955f5559f97140d556fcbf6faac1209c3e1609c3e9693486d53e262d2bd182aa6781926d48bb512433dcdcb2fdac0baad5209c2baf492b06763 (by decide +kernel))
    (k 7 9 14 0xaa25c184a87bbdd4472b670419ea708420e06e3b4edfc7252e15030178e37b24690614f1646f0f2cd4089bfe608afe0831aec4d623f4ee616fd60dece05d0c9229e38158cce4a734e84e35eaf1d1277dd017639adc755ba91d73641952a194da05794da024c4635b29ad9783952279e7954b57266bc614a831ac0689f15831eca059d7206fa1cd6b963cd3c3dacd6c52e6cbdcd37e48d353d879965b2e1e0c53c72ce120d4f7501b8594d3ac463b6558a55066392b1a534a3fd515e9fc26bb2c6b71a17c93c89ec80ee3f5b20a70ddec754956a5b5a644f396becb5c88b271c90a7b4c58d7399cfd78b25e87b9c1a345c5da4920fa183361a43e92be3678330709c479c8d83c19d0f4bc584af118abd76dae4bcdc709550d152bb0952bc008dc08d01a7c3b5e0f464a21c60b2d8bb1924694fb21ee21193d9324684614f69337499b2c56852676806c31a71a0d2b (by decide +kernel))))))))
    (s 116 (s 118 (k 7 8 14 0x1a40f4ce1ff9da63e8bae1f556e59abf8b4c80d2bb2e17878334f9e69619a6076b55daa178be78ad2a7a2192a9e59f3d324311e17aaa2eb258a6c88f3d47234ac1e2abd2b72c5b1ecb2546f2be7dd595560cd06296bd2fa499e1295b4479840c520b430542f0b52e97550feb00c98a7bb8a6499b7251e785a562301b4a4dc158bab0adab738b1683c4ae707b5996637af00d4836926c0d26d5684d9562046ed90ad2b91eaeab1deb6ca3703e0ecb12e5448cf2573c409e6798d62ec098bc0bd06d48d19aa4cfb541daad6a3c4b0eca08bc46936470349a57964187423f55392d41ed1969364755f13 (by decide +kernel))
    (s 94 (k 7 9 15 0x49a5cbbca8935903bd113722211a4d05e522223d61c11e8d970f653ad0b25a234ff90ae22abb2c931982c3285e250f52c86c6706168b26b255d0e0bdcaf1abf66061c42c46ab6effbf0e8565fe489069777c80c79c257ae50ba5b2f06490392452031da45956a543fcd6fd160b9b111e7234f6ad3aad86990602e15d4161cc46c58d72b4df5384a5b646a472b65f271508b9801bd193d9053d4f96d63ce5402920d7af1576de4a899b0c14e844848b9338ada682bf35da45ca8c9fe70becb6d0a0e72351f978af36567bbf20899b0c668063b160bc52a0099e2d37c3d8b8ae5654c9be70b42c878a4de549915ee6c8bb6ab62da6f65f99128ff2b4b2fa7ca9930899a163588d069370ed782d1f87dbc150fa3d3203a1e270f0b028785a97792243a377581c6717cbc54221fae0cc9c2f540168796ea4a8582d0c875936f07d183c2c473b497cf1e75427ec95528f73e68a03a511d0e4625ae6b3b781e466915b05a131c12a7d9396f4b9b22ee1950c7018d63cc12e7ddea4c9ea6de5dc048c66bd2e7486bb2f06eb0dcee3b865d647d4ef35ca1a073e6bceca0bb0d66ec354fe594d45f2cc3764d158feb8315b6485bac168aee293a78b4861412d3b0da657bc1265076564cd9e2f4b5fc9324df76a2d526759076abb6d2cfa935180c79a2146982cb2fdee9072b65d5639d069e3d52a35e7aba7120ad33849991c172b7962db305df8a3424187311953 (by decide +kernel))
    (k 7 8 14 0x561234222db47cd7e76ac4f659a0e639d489c39c8e272a37ed0771249bc4d72628b5c8e6c8c69364795eab8d1bf578f41d96ebc995f3ec9078bc7a1ca9c5619e20c8ae1f8be1caa0c956854c6b0e63350e29d01c5541ba30a3adf6816875e2ccb9115baa8c53a8aea6877e3a8c18d7c4f1d481759b6fa93168be2613638f415e2813248b9520f89c592438806f9ac1988f97521deb317a2f5cd6061c1af89e205ca1ce2677833118e5960e778ab548e158fe3e2735d0eab05b978924d13e46b92aeb931204b71b270e7892ca90d654b2f066abdcd507f96054f8f4db231becf99b95cd805c6f5ae6a03b52af17f25c69d60375324db65da92ec26573ac6be2ca68df03846fdcf08e0dea0a9c8c3988cd44f34378778406809a93b5625d0d0b (by decide +kernel))))
    (s 101 (s 100 (k 7 9 16 0x186f873c25c3a6ebd1fc745ea5c324a9c25d6b8fc79592466b8e32337038c28c4c976fead26fe68b49ae3f180c92335c76c82fa9a3ef76ab27881050cb45cf43c64582d862b4b861827d5e02b15a2a051401ebba2a28d14940ba3fe5eff1b8e1bbf6b4264a0a6006984274b689c564b488f284db285cd981da886807192ddaf06ca7485cf6977cc88f8bfc82dcacc6c9e281a8f473949be233e1c745ea416b8d1ba688179599ed395d488dd3e20bc478a8bd514158a6468d38cf576b95de8a915a8c525dff26dd4197536e83b4098560b4c6e38481344e706eb589cbdad09d56aa49c3d00a7e213e10992c6429ccd8221325f19b30392df119c084faf558ad142884f0030adc68d7ca4b407476acb22b77f0fafd64b82f0baa2783dae468910340fac8c06436841e1a398dc62a6714d09181c29fe64f93fafed5199cb22bc7a2f839180f6b0641ac1e408ca9873d4ea617a68801a2aec7a9a385345d2202bf192d21bb5b64284b75b580c96ede5492c15e88ed97db0302c2845c2a054098f6ca8c79a27dc8a87e36ae120725a54da72da6d911a180cb22f55436d6be87e3319282ed151c6d138ae16adac1b292e10158c95ef551ef63f1c276b51e8e1a3c1fa3d70eaa3b60ba185385abc6592a62974dd7a36b91893 (by decide +kernel))
    (s 118 (k 7 9 16 0x96efc57e116d3abaed29349a75aed56056259976b526956935024d4055dd64b4ab4f4065b8d0a6381d0365c7e331a6d63c0fb48714a01573c5446f36cbd309be1dbe80bd8989665ba8e5d6eb3261de58e079cbd743c6638c947e28a8e36abd14179a3660714b176039266bcebe28b2540185680940f836b91a33844e6dc09e19369c3cd9f832d96e992ca6cfc1968324954e76f7a7573debcba065e29118e072af2903d0397d561bd789a1f8cc68b528e963dd66b4ef2ace6fd3a9f76015996c945ac32af8a0740e5c26b0deb94d0fc6b5a8cc689e7931ad24d63dd73922a0936e96f14e8ce690d50ac4b3e69358665dabd72e4d45ec9a017c5ff99a06625a317a0c46ea09c3ed72381ce4ce395ae6853b7a268ef40ccab25ae280e62f70a101f38cde703f1cb8cb8d868a0b4ed655996292a46ebc09add7f374c53a3148330ae069931c85e634199d78a145951e2a0ccb11ee7af71a25a22b0bf170fb5c8ef3c1ef53b2851fb9520c9412be860cfb340d5eb71f8eab (by decide +kernel))
    (k 7 9 14 0x393a037239f7e523a961b41b91c4f11b24ebc2aa8333e625c36c9609444bf56334efc1881093067958e44b83711d8f33271014e06d644964ccba9f0344f35121903988e068976ab1aa851af91cd7035af842f138acd61cf940e1ddc6b1c1975c6418658ed0e01c52026a86aa74c197809a067633da55d8fb7e5e4b6701dcd6381c89ebf198ed58fd541870c6b291196ea67fa44f9aed43863c26b4fd2292211e2507ca442596d9bc399b315cbe6b3334230eeacfd264241ca1aafa7a8098932cc76a8304c9484466c625f2c27eb2b9acccd08c3983381b8d13a993b905321aa7826c639f25a0618e465fb5c24954e358e58f6aa3c540960c19ea429c0d7aed9439730be55fba1c1865f8c336de2f7ab0f5cb2597aec197a945d6e98738b905595347afd571a059a42b39aa38aeb20517ca997518d78b8a64f5543f7f1a0eb2814f7af20cc5e35d80673588c52390c8166306f97da950371185112679023c60bc00ab26cc6facb0621a0afd38be351e2d63b6d81bd3575913d86cf8c19cd743f485e39061979794d14833b3f805b45a4d49a77a965368030cbfcad714d0d26e0067638ccd745b71f5a31f6bf1e566311a0c09a5df0f0333c16bdf62a6a90b98562399ab5cd940d76a3387f448d6ca875a966a6a64f52a47588e154b8ac03e6134c1d76aa260eacd730fccc9c672f3aec735b8eab (by decide +kernel))))
    (s 117 (s 100 (k 7 9 15 0x3f2734083925d2e5707d4e0151a166c37937df0eacc8699e1ce2dc6b3555afda4271f8d11a84d56d759be71e59666e35cb9fc745f28dee7ab3550999967cbf516f14b05c73f8f2b318aab72eff94cb576bd1e3c6b35bb5d17259ed1ef142c49b27d17e346286b2b919ad9f57fadaa1605e2fa52cc77b502caf42c6bb55dac7b1ae64b71f1629aa21bc527a9f407381e65522a05c57592ef2aa5e557995635c8c475920fc702fb498d6859c187ed71530ecfcb9c85fc5b270ed5b4a5d7863470a3b579da599e46342fd508c59695a66c96b8de5b62f1669e07a50a6cb04bb45ec93cf1695ed68c06acd66f49da5a6ecfc936a5fb5c5a16e5e3a7e9df285c5fcab5d578b43d33658d6236d9d5c902e437a51ba4c7d8f4faba723a169588f5526a16990a6aebe546bdac18a88c5925b28b3c624f92b34bb9535e437f3e5f578b16969e550b8ad12c9e22e695e0c1e4857d7ca5474a19d1ca99d421715b24ce95b9688d0d28c9c0b85d1c57eb6495bd629d3a145fea5dd2b11da657069953d3207c5634c143e2f21bc5832e6b98af3c5371a13 (by decide +kernel))
    (s 118 (k 7 8 16 0xab2a07b97f25561c4d0bcd205c560315c1aa8d700c77db9455b968b4168565902deb5553bdf0305aa759a83aad66a9193aa9eaa4007e342cb26a8331ae315b6e2be76a7a1abb52c81dc78cc7b97562c55018c52070bd048d7263647e1ab4673356bda977366b4cae032d517bd7e381826d64788bc2b05ad5a02c8d79a71d560b5af7085896d904e8f0ebb5aa1c1c12a70fa361da5c21f08978574a5b642f4529a0aa3cb52709f3cfbf10565cdd4e84442448be0c50b3268a274d12268e8c1e1629bac0623154c89c94460c07234add295f7239fad877342f939803e0dd33961e0aaf72c704b1c85df2ba0768f24607955af0b04933eb4bc1a566b50e942723b0d206b506a5e38342ecb (by decide +kernel))
    (s 121 (k 7 7 12 0x45a3de049ff31492f3980591e572beac3bbe428d0a4da87824566e8f96a4d16c11f875c89802b2e6234aed7164a6a47498494de3c6b2ae1281c4963350fcbd596d63b8e546b9ac461cd1597c40c32cdcafe59ac4e37a17eac9d3a110c4e95893 (by decide +kernel))
    (s 94 (k 7 9 19 0x85cf4c890d06d3a43dd44b72d4b4cd6638a3dbc0f23e4bde4b214b6b34c2d72e6cc3ecb34d90d78c9f6b018274faba7bbd86a4ab4861627c52d2ecb72f068ab7a9ff95ab2cd2a429b2deb34a656f52c5285658d7ea84f5e8690c0e291abad8e8e045470b6181e46a5b5b2402d6aca54704ee6b1c0e8ad675824bbc254e036ac56b1fef51ac762f57462453476f96c901ad28f6bb18f32c9dec9e242de83363e48a5ebe49d7b186655872b15bd7a8773bec6f4c2b754cd97c79077fbeb3abc17eb87bca133314a12d3053cad751f96a4fd7d6bb774906b58f66679de397168912f304d12dfbf3e4e0fcb0acb9ba917d534a0c8ba2db9abcc8bb9351a30488ab1e25a3ecc176dcebdcba5151b8e64777b3ad42305657cedbad0e9a2a2a8c89b0c66c6d1e113d53ac4b66f95707877e8d13a2244d07158cd25628e613579bd29f55687c3a68f07aaa3548fa334be48f8ef3e2d46a91f46bcd1a2ec9d68901a91c168a2d1e595199341d92160329b07e4f2db7ea01f259243e5b6e6c0200f8b808592fdec48b48003a42e0b2cf2707c9f2cf2f5e36af3b221cab1ef592b57d263ec7f9b6f05d926cd933c7a0262b42bab01e8c4988d12202f750bcb9eaa16a8285bb36667b4bbad31dabdeb25c1015f162b4df668776da143cde9a2d82d175b1cb28932e85a963985aa38561b05a36b7aec3b1ca91701ba5cbc5e8b6705c06db7027eb0481122f802b0e6238554e0dd50bb2c06e3 (by decide +kernel))
    (k 7 9 14 0x1cd965e199be2f0bd07a668690596d9b12b05cab753ef448a0e2e6b0e62304e5f0f9e4b53241cf5365c8cb38a006b0db25ae4ef0512f979963991ed783c54536e03555536f23039a812edc1a5f1eab231aca6f8c2f6b2564df233b07f65d19d6bb4e01364a90d71f35a0ecbb5b5b2f528ea78764033ae76a1cd4eb4da80cb19a010e6a806bb2f8b808aa114801e11ac99f0918730cf1fe18fc74b8bd57f2c3ccdcfcb3c7e88261f24866cc533dc8fa580c4695e778a6b205e88ab2134b4d169d12cdf1ccd9c9d2f8bd5e01982d46b1e39a2f0367c96aeccd2c063589311a16cb85e6f5ae2a648931f8f572ff399ca6ab26baae13be6f29be207aa5de2f52f398d0b1cb1e6fa585aa3ae6f99a75cb821723535f17a9d3f528331a176598db38af1684023b592139655bf14d70321b2acc3208ec0e58f65cdf55bad9e07cc88d94bbfc799eb91ae3ecb9ad0b0e6e3 (by decide +kernel))))))
    (s 100 (s 121 (s 99 (k 7 8 13 0x3a58f022491e84c52e724e1e14cb0e86b6e933fc5b6f2b2c9972cfd68b808645a25ca81121305bc95657392eff40b6abb91d7008bb4a1302cc629c511c660f4260bc440a84eca84d8ba5a6702eab7cb105e64191afe8dde5b6cc74af96293e06230e62ba78ab16d42901bb4f1926334a88a8998ff36b70baf02b79a20abfcfe7cf955e58cabc2d9768c92db408724c546bf9133d2f533dc558e4cf498b82d2b (by decide +kernel))
    (k 7 9 17 0x1943bd97455d9dde0b6061c24b9f6922fa6c0cadc663b4b9e7267cae55ce234255649acd9e4e173ab1a6acca136b91ded4a11f0715a47c5e35a7d2d0ada8b6b9e340b95b0dca722ef1422dc6639c99eab249de2b5199af5e344cc2f24c06ae4605ce7520ae3cac169162ad5b484d12670511c2ed213aaf73c7ebdab144e35ed48c1cbf32178d5ac938c461cfd2c45ee5c20edadc2675e468d0898edec973dac2b11aacaae2b78bf4f9655ce588bdcb9f9f3e46ed58cabc2c144f5dff1fa619a188d3a8a628d7b4ed3a64f48d3b366e6cc559fa769e9727e5e2eb73aa1c9323edd1adb1933d2c938a6cd5955fd3a78d33362d2bb4f8ca6a94f00be140b0a2ad44956231ad522370b8b6a0564e57a5a56c97ae41524ddcb9583c960a45ed624e0b65c3980509ea81625136f849a248f427a5c561b4148e1422d08d5de4cf979ac011831404b9916e364a972bc32bcc8681765f4917c589384a296706431495e0aadf884988f0b051905e92bc4955cd9b28530e419429878a217cc9691ea9ab32ded1195094ce46d130bb1e5e96ca640a2a44052a9f131695ce4bba12c6ad036b9fc5f93d3a5bd590df24be5224c36b97cb75768d4c8b1db2ddcf51a45a1321d56d7a3b589a8de79c2ed2286d46695f96034cb068bac54ed746fc4d4d88bde9387c1f95ca60f6a65e2dc68a57a5e1cf4b05b8b02cd339e60b4b7e9ccb6b9eb2cdc86ca35e971356b96ff0b06c5d646fda6545a208b71f0df317e257b8d6d52ae302d0b (by decide +kernel)))
    (s 125 (k 7 9 16 0x12b85d7949127d7394bc194383d152f25bb5a6dd5b448ef1348fb5933c1e8c96b370dbd7e9387cb6cfaf962345a690a669fca5623fca5ee3727089255284f6cd9235fddc84e5cc3689ccb454bdc6c315b49be11099d24030e926989a5ddc256037af07b903c9f1fb1c19fb84ae86a3d4b291d29fdf0884be878dae14ad35a4cc8783d1bad2187b2f192e67c3b2877453095d0c19ba4282b4489788c534056a5e238cb5269c93651da1cbe689650e74971cd3767eb19f2f06178a2b4a6b934e0934bc4ee06b51e9759fca2506e0e46b8c2b0a18d132a23aac522a14d26355956f0a032dd928a87724dee5a68732e69b4c38dd98224d2d2b41b25da688dc25e0bc349b88c49a2d2a12e04c16ae0763d25c6d58245ca839c178ed229788dc277a489210dad5c389588e1488e34a70b4913cd4ff2ca25e09e128f103ed6c31dee2da2697495afc401470ed783d1ce6b207852b07085e0b4b9b8cc6f903b814df735ac1a9cadd2d2bd1b2d5765b170b46929f79ad62eb20793b0df024c8947a963d146818a5db21c9380c89462345ef81a9dccf9582a0163d2980c1754bbf162371c0d7399cbbe54a88e5449a71531d6493eca5cd4f23019160e16722a0cf4b99f2b06475f7dc16c87247a4c062287c384164ea381aa74e63b40e94e193a9e564ea74e78b575e01d2988ff20e568933a8d12213982071094dc6690da51b0c9a407fce10bc4bd973985ab65a5dcce0cfeb86f7fc903c7306144981da9c2606b62c56857e5c65e632db6c4e6e60173126a361828b4cee3c5eefa4e46706797e2b1747ab33866552986d51c8c066911d0c0b (by decide +kernel))
    (k 7 9 16 0x174f8c80c15e9ab06c819c2ca407470a70bd784d6bc174b8add2c50a246192c5713499a48580f568033f1965326cd201eac8b20acd347bbcb2347adab426079cd8512f495a103086d911c3a73097832cb0654ce0c576bc788f92adf881895973fcd26bb9f0bb88ff245bd61378f92ff27c8bff2940af5b2d2baca5e2301b8db22a9780c14a03e8df3a703d9614c14ab491ea829a3c6a90ba4833dacb222af951da04b5f80d2b8559090201d4980d03af384cf08e1431e8e57d70f01a17437d559b65ce95c5c24ce3b7ab4603b2c568535365c2972ee434ab0aaac19a13449912b8881b65a0de3c19940cb701f248b0555aa93cb165cf8b11b8d9213788bbd149727349a4c9a57ea3485603dac06a640e9990c4d79c35b9f6cadfa69c62775c2793f5e4bcb0060ccac579203063d7098e490daafe9c971533e8f5b2e59c66694b25f49c6d2eff97af698b4e6e3427c3c1b28297d1e0b4526ea348e2179e521689c12abdf290bb2cb34dfef2c90f948e548788c1d3f021f65b1699fa15b948788ecb870a25ed62fb5a198ec836b5795f6ee9326a6bcc3224cad0b02e93050910858317e09542ecbe4bb19b9b13365c59ed320665ddea498b81b190619e8bca952ee23e499ee931917c3a506e67a3f2bf223b53045816e305a6a571982e56d96cb490192c160d96c5ca68e07844605853070ea714a17caf94e0f34c83306c5d2d28f334f50501f07c3dac6b (by decide +kernel))))
    (s 118 (s 93 (k 7 9 20 0x2bb90bdf98a9d7179ed5af89b341aed3a63fe5eb06e309aa79d0a996d5ead238119e4aeaf44443c16598cb3a7b668e4ae78a7ab61b159332cb16158a63344250226634c76b93d62b35b8cd4b245a0c32a7d935709739d1929e435d58ec5fa8076598e174e5799b65344ccb201eb0ae1337b1fb207fbdeb6ad048d19c2b82cd1e3209a165bea1f38cb83ac0c332c57af8a702ab5199af0b3ac4b2e0c9ea8249985665a976ba7b268057179a9120c46eab7cd48e06d9652e6556a77c05acc6d1d76eae0cc6c8ecbab5c88c5584dd769d31665c804d971585669b26acb2334a89988d62ccf6566e6cb2d060c658e6590d85ac26a86a58a55bd96e3aac1d3c15ab31a014f71a170b4b040af4e0c78b3901e16a5a64a802295e00142b32679822bd1407ea802bc2c460340e290ae4695aed3a63865ef8bd010ed4eb10adabb5b6c6a465870a808663e485e07e49d76a8bc0f2345b890bd899964af48055c663466ead4d93522626e92562cb9857b98be6875c0b24722ccb15404a347198dd24791f1215c5e2a47a0da96b81e2e3347bdfb824eb8bc2b156ac9792f7888ad076b1931971e9c755c2f9f0a4342fc64be714d9e4be333a336c9a91f58177c19d297f99a11ca5d69d3530fc703d504bdfab37a96092aceb64e01192a96ac5ef580d25fad598a2a5cd8bc1d96d91a464e6824eb7ad87e3aaf170f84a7d288d2b0678a5f4b979d6c9c3c014b167b5dba167de959285956659cd3e42d1a7e517d2e57e42fd5aae06e3068980e10b52f19a43d3397c0c1c8f6b (by decide +kernel))
    (k 7 9 17 0xa923e2ff3d502d42c96b66d214d870857f2df267c8159a356245f8e078af7850cf2cbf72af1d57b92391e67e260e47f1a1683b4dab0ed275cb99455ba956d48d12592ae8ef975021a645f8fb3278503c6baa48f03e2b5523d07e381a24afdbc090556197532caf8c965a90117e342c59c2274ce162b4c31c5698d1dd78a992af2c97131580d42c86594223e2a5ee773f972f2ac351c532d8a42fcb2cee50b2188f0b5dbb4c4a2eb65c5266c7656526715c2c90ad472341c2517420218ad0a85da61aa68eb529dad282d12b7e8ff394b7a0cabbaf145a470add4b6c27cb5272a441597319a89eacab11f67b2f5c2bbda55c8c59a5733499178063e150b7cd5733fd4bbd52ab2cd5f742ca5fa3567336c93b4b98385ec8f5b9db6b1742a52ac292be2cb223649a5fa744c252b3180ed6a9aae7567aae7e2c06a100f8783dcd5e9517ca9104d71ca91e8971a9685c2ee6abdca574afdc9bb16c32cee62faacb295b296fd3bd2bf7d04cd96d78f23d29aeddcf9c8b8af4b62ed49b80d33caa56d5a5a164341d964983a5ed44b67b28a760965a932ee19565260bd9655866c82baac1e1e1f73e78bfc8165682db22675596f53b8cd2ada266c5b0d07d94beaa5341c98777c252f8c82e7d5f959d60953ca68f82ab3ca57ea9eff93275495dd6558aa5e19baabd158f949595649abe6b11c2adf0a5cca845295f43c56bd55018d16525c81ad645f8c59833 (by decide +kernel)))
    (s 121 (s 99 (k 7 9 16 0x2550e592080c647b2b1c3907b518126196532e54498786d32c39ea81356c368bdaf54f3e8e9a2d0e72d37c1d60598c14495f63b3e322dd21587e902d02c49ad6a339a7589b3a2f8d6bf4c1e4b6045d61cce69d59fc32a832f1263452e333cf998d71634490f198c572f65b8722ece8be35ac5397cd5b76b8249a32cfba2d12e1b64b0db3588c5444d627dfc849d8c39e964a0b5abb5153293e68461cd8b41a343efe7b17b72fb3f831be7ceb5817894aee006e648b911933211e668fca11b9c68b7045f8d070305a17ad65f07bce02ef2a5588c9227c5460889d8e6b41ac7f197c1c5229218a7f237f165588f14e84e648b75cd6c582f284d72cacc72a5788f14cb1447692ab1cd605e2cdef36ebc513b2cd665b2f8d0755cad5f67c5b0a349aca44d96b276b22193b38270857af0eb82c26c1ea494f670be7df09c702b3da578a6c6b5dd653d04af3b3c2df3ec156a7dcfe4affc88fcb04891e8bcb3e9289ed9970abb1c1785e25133e0d14ea469320fac98eeb2af17181d64afac90e0b1196da13df029c5303b6edf1cf22706391a477220d92ea199a0da1c1763d2eb26444d5677c2af7bacaf15051261b4861b4329de0b3db559562362d2b (by decide +kernel))
    (s 98 (k 7 9 15 0x429a40bd4ed31c3905bcd04b5796cb636562e520b644f365b1816195a0835938f3623cd2decf3cbb0f3466ed58d8b61e536533d94cfd1dad8f0b588d5a1ef298af1aacf70a35329e954d30e464cfb3ca632ced68f123de896b5e62a9436fe9f38aff77a48c799adf502cd6e535e1d669b38d08f2bf4a4dd1e95af0b29be5a7f4e92d675da4ef460832d14af9ae58a1a2be6b0b61ba9a1f0e461cd4663496a9f68fbb032d17cf9bed77314ed66b0e0d6230c8f7f55a551a6a3c48f76aca69122e8021e7d992f6bb1f67d56bb234d468e8551a6746ac17cad607ca48fd1c57e381ead9d970ba9abc3aed38f64eb2ae572a008c172ac705864af05566e707164a75a4298a617e588cf2479511e22911e16c95ad2d8ac7a34af54148ff3e965905348d334f88ac0b052a92acf9ec26b11a8df2695181f2acce5c114d136966f041ccab056077d116da1e7a8e6b118d789d15fd9f3e80adca81a5cad062c4695aa99eab23dad0b (by decide +kernel))
    (s 96 (k 7 8 15 0x199453057b9e690a1562789578a77e2cc76fc542eb15b1b968b4c38cf9a564b7792dbbdcf4bcab04e2e1eb7a9d049723a2c9454f6f56e046f9eb5b5d8c32e3d303aa31c64efe3a0815485231495e6983f1d1d8cd98b23d6c7e5d04af2b0520996ae3497ce5d52f21d80ad3242c196f4e54c94e2360ba56db6ef825a579a5fd5a267d13921e9926fa2d02f44b4f8be591b4d3cd1392f34ac6b2ae32695384d0afab19bc7a0cb6babd28fe2dc72588cd5cfb50788df2d19a89fcfe24180d34d1623789c76ba046f120e12352311a8ef2f983df9ed464fbd809b45d788f870339b6775e3f5343bacd64755bab260616276532d97cf476b872342e6b (by decide +kernel))
    (k 7 9 15 0x61235ca9e8eb94f17dbbd1498f7551ae54eb25f8a2c87b8bd7d8e6a19354a0f2c540b4795c8d1257f66c7d9f19179985f1c9dd7f32761b259bc961925a07a06afc745be6080aceeb25c8b9d78f2b45ec8176745851aef98ac0b552083f19170355b3f83197d5799f3e541cc764af2caab578c1d07e322d0b14997b3826eb1591fe5c110ad049937a62b56bab14d9e3baf02b15fcd8d76b1f28ab11e160865e68528eb5759578a23b7e8cda183fc5b7dcf3c163d2c54c0367667e966ed4acc578b41ad374b2bd972ac74362c9776f16ede232763c5ba711d72aa445be91a6158646b95f8b635aeeb69a5dca87bfe5125588e4649a6e4a429b93365b6eca5cfcb04bd272bcd1367fb6170abb1e160c97262251275a270925c124ceeb2aff22b72f2ac462be4e5f1eaabfa7199865cf4a78e3fd3943b1e96490cccdbacaf366acaae49d3df2a2c6ccd06cf741a57ddfa58cdeab1d0d8b82c76af7455217324a29b724ab3aa7c4cbe5956492bc3357e5f8abc23917635ae2693755b0427f2f12be46288f062ba5e0936ed28c1d8f0b30eab01377956c92eec9cbcab11a2ee7a894c1d8f4bc44f4bb7d8c5377ead0c8576354dd15e6cd26d9d59d5315e2d8bd1c4d9ee892bfb323c511f96cb83449d1ed2ee8a5588f4b39a7795f8a2362d0bec991ebf52290ed3c5d971b7b0c46f116f5cf1af25f6b954116b595775a6485e5eba2d21856c98ef4a6c4cf96a4c170b8565cc92cc36fc48bd43465c56c1fc585f965588f94d98be58f7c5fc95797c42391a0d2b (by decide +kernel)))))
    (s 94 (s 125 (s 93 (k 7 7 12 0x146bb3482b6fb90c1446e2944365c70992b2758288e171a5362f161449fdf0b168b03efa562c46196afbe140ec5b8d86f983e2adcc78e8d941d2e49c0d839cd3a318664357f590d9cad3f501d299385d18590dabceb62f060c304e727403c1f55393a18ceb35a7507e2632ac1456ab84cb9d18f078a7ddc065b3d7e0db6fdee301b560fdf0933b164b95020b12743 (by decide +kernel))
    (k 7 9 16 0x1f9fc88dc7d28d34c93a1a2937c1a345d1a2b649c1f43067f9f20bc36f57a5e08568377a7de14e4c133de1305b0d17b30559b672bb4822e6e4e5456c16c31194f578f52b3de0986e3ac82fd055332596ee088f5d5dcd2e42e311e0c936df1fb1c19d8ac3a5d87572cd1201c74351b0dfab6e86dbe707fd10d2ba282429d67cf1a5f7767845b7c99215dc9825398d6a30dad5e0f761ed3e0f783c87f495d14afc5526bc24e10935188e154ee391a49766cb35f0b75b85b921e8e52626842cb61ac364934c8033c18a6fbe2ed7c134e159669e2bb35ce16334fb8cd4e6570a0364e508c8705d8d44cd3c592f07c26321833a1e961b436bb3850e2b31539a7585f4c93a5e16857726946124f6806fb6d7f2a07b662bd5858a850eb848500f75e0c5486be4680724cb7ba4534af252ac0033265bdc2e09aa4af69b84030a3ada69d5d01712623041766896a0439d64b7e9ceb383567c50b528c348bcaed6c385b8301b8c3686d1dccceb25bfd2321d41324e16290ee15d0eb2d5c6a1438a313eb575019d2c56b561cfa6d352b990e856892eb1da57af1ab0e493fcab700c352bdd7a96af6bc584af82644742b5abc06da2ff5064ceb4b0ce2893bac5695e1cc46490e3570cb5072499ad3ad2d53d93ad4743ece1703bd7657aec400bcc33746371c16c359bc3a4c86e9721b49cd1b6fb0d263e6f7733579f4ef9a5351aa369864b7c86b6ebd3e54028f10a6d7836cdf7a5faec72de9d5d253d1a95d809eda9bad85aba5324e0f4bacdb766417153ac5681049a8c464aa722fb4d9318371e8e13cb8ec6a57602344f693574aec046e0d6ddfa7e0f46cae38f69a74b4eabb2d8b (by decide +kernel)))
    (k 7 9 14 0x5cfe4463b40e672cab7e201a3b2e541967f248bcda273da155798b2cb992d5e5dc8acf3da5dc46f59252bb1fd48b88ee6e9ecb01b8c9714c81475dd7e4e81baf477bd91a07be7a5a7e1b1dcbb955576585325b0fa9ad06775b0d1277c0dbacab52dae46fd51dd2410b53d14af29a878931183f7e1c56a17658287a64bb88e550fb2dc64903972084f6414c36fd51e3243748553720a5f660f6af945788df380142ecb3da1427a533d965dde9c78b8a23c513c1629abecb0a6b94ef836b62c6b9523ea54b3ca1f3b40843c51aecbe4a9fc9218d0f34cb578a2bfb2578d623464faac7b2cd3644df16429fcb251ac4614f139ae5e7a968c8cd247dceaa8bbe42731ac546828a793f963cf6b850fba53e55490fb2d16ead3332e4dc680753ff3790188dd6bf779a4c2272aa485d96c3659a3f72295b3d0b1adc6830ce2e90a3ad4b0512f19c2ce8338311de5ea8600382d16519c558e4a44d150b018a8adb72201d87830b3c8d2b2c3039d6a5de40f0e0c46e3c6970e7596756afc18a70bc42aa8eb52c5323dac4b (by decide +kernel)))
    (s 91 (k 7 9 15 0xe91bd4f8540470da35d9639400ab5d168101732e2c4b8d6235c815a8931bdf202d5ab12e863b44b8dff54dd28a7882cc50103b17c2cbc1ca87712a502fc7f2f2406334cfb2e2c39be44bf2f9582e77b94d2e7c7a0d16d179e6901fe7f31ccd792837a7c587315b592efe160a75d94a9763bd132ec98be00ba7a802c498d68b27dcf013ca9a546058931bd53e7864c9d205552361b5e25d0e6b25e55e6278e44981c72808e45b278f4391c482b74a2f15a6df11260312c4659068f222c92f9735b5627d0fc78986484f91aa8de2424d72c7a327e1e2a94812f07b5a2548ce0a930e133d0de2e578783353ac4aad01b15d4af9ced5ae51f8af84d7c5c2bb16bcede2e558b7cbb16bf120cc635b2f1e558f37a0d96d4d78fb2e6b1ac3992cdf898563cd67588d9a5af43c40ed61b5a1a97195261e331896e3 (by decide +kernel))
    (s 88 (k 7 9 13 0x1106487499dc81be561404832ce679027e5fb58e5412b1e1c1ac9540afdee9c18960cc958f1bd04a85eeb05cab0e614f106f034cf6cf9100ac4bf1a0d2636d26fe59ab1e35a1d1e3d895f3c69061ccb20a1c0502d00d7601992f9f17b0dbc9530d060c12e6b11fa5979647378d7c70eeca37864ce23166bb38160cc33f78119c1be5e21942f6a07111833f19af5e0a77c562ac76af540819cd625d0e33e0cf45a7782dcaf073a32c47e9f145e95af4033c36bc79598fd2675ae59567e9326aa1cd6397552fe9e080cbe2e54bbe1c6ac05627952ee292ee35d8d541fe56bf812cc6f34985344b954efc100d60ad7e2e025639aecbf4ca9771185e39b38e6cb3540254596d0cad335cef43cacc66b7946870ec649b2e3d071912e6b0e6cacb1953c44d63583f7b1d450b38160ee629886b41ba6ce79b2f0f45e9caccfe99ac4b066e3 (by decide +kernel))
    (k 7 9 13 0x7a617ce35600b34889bc6fd5ebec7c70e70aa7acf5f6731a37c16c5d66b2a36ab3b28d7c3851a29a4d9483dcfbb5f6302c49b28df37be7c6291047659a3a749f0c1448975ac0bb183315c4199f7b506e4752cd6bd733c480dc461b436c961b7005f881033cac944b83711d8d76f0ebdd24afce2b0be1274a7ba40a4761ab45ba5d4f10ab63067359ae315e9fd93509a24fabd565b0fd30e8fcf1fae2b0af3347aa9f7126f91ae458af5729f702e6b6ae123460cad43b5688b4484d1e116204990d1225e6ac60cfc6258208d66a15c4ca070bf47a914cf70a62ef69d70cc76349ac732d488d06ca37d65d68cda1c32da5c02cc763067ca45ca4554ff387139e4c8f26584cc7e9f4e139ad6992cdea78a57335d8e87899491e15e24cb35dacbc268d08b31f8fd6564f13f0d958f8265e18d709459bd00af2f15e3cd68ba11c1c311d8c15af404b0e65bd4ee4cac82ca1cf878365e3815aa0c6b75bc008ce6a1cec60b4161c24cfd533c47834488c3d0b18960ce06e3 (by decide +kernel)))))))))))))))
    (s 106 (s 112 (s 103 (k 7 9 18 0x356573be6141834c6f73d832773caa9ef6dc6aa22d2e05634fc66b2ba31afe7dce971ed5206b73dbd68355938919d96439d1317bd2264e0c21da96607ca0580da3ccbc8e526500198d6e7b41c96992ae39350bd16e98e54a5d5953a1ae5cf11607c4a1deb14f1d00a5cfe25c96b5ea572a7c3d18da23921bdd221c6c5c8e1652d4e246a9ba038a81dc61ce0bccd6d63f55bba9e54dc727d57491dab6496e02e6b7299e5e8948e6d5f7b8c4b3182e2a2d1e7c5b52a4cb4b0bf1654cb6a902372f8b57ec9a90d29b0d8a66b6d355d5ee39fcd84c5b6f1b2683473c31a6391cab321aa385c3f3da66b6ab1223b6ed90871cd99d2f1356289e4705b0dc3debcabb7e015ea6ab4446f5bedaef2b01b304e4eb985da5c08d81cce19678b7abe1634e9404ab96e0c6a9ecc0cc194892db9ea4cf81556a61144c35344c1d31a62336ab1035957c5ca4c3572196a84b73da0c13aea7a53ee831a349775242d410a74c687cc79b261695eebe7ff30ae16f1d0092535c98122180d164a0c00d4970b042a3dc870c0e34d9d26a1241916b5d8d527dccf43c1b81f6be19586f5cb46baa98ef207b0c115e2cab33ed6a8464341b656f9504578b2bccb7caa541975423418d6eab95ac4b35d4ddf0a9f4b8786b5ce60f5a0e60912d96bd62ca407a5aad65b1c822ac87174b1dc4b41d8e6b (by decide +kernel))
    (s 115 (s 102 (k 7 5 7 0xcb46987a5f07d9d540e478530f6baa6303a558ecb (by decide +kernel))
    (s 98 (k 7 8 17 0x42956794fa52b1670f1f322cf46cb588cb8538e37a170e9f8f8794f9f04600e9563b2c16bdec01690ce68803bd1cd92e9217982ac6b09a0bb5d886bb18b212209406097ac564b1bce68500d11d8eeb39b495e6f5c6fd485e3346887632bfd23cfc0a8255444392cb363d23588f8bc57af0c059a3950bc06ab10886f4378b3928b53e48d31a948d0f311630e68315b80534303c2591620e4b0578c00e036cf1083852bb1896991265e3c6f4195e99e513d678fa3c6b4190c56997e3a1f2946e831bc734301c28dd668a901af8b80870512e4b0662b0910ca6cc2b48070f84ac552a8e0785a2a0762debd1e2272dac7d6486006bb5be71af2a97a328b30f5c222c683751bc8e7378e806f45a180d0b84d845119b703fa5069425953 (by decide +kernel))
    (k 7 9 15 0x38d65a489ec722ed5af304b778205a570996f852932ed6b560cc6b7c95e00c111290f1a37b45549e8baf88a98a950dff93da5dc7b880af94ab2a61cdeb41da9b73afc791d5601835b8a05f290f8b1ad0e236023745a941a7178298902cd0e25cede535b7d993c4465994e97223910f1e035be4982cf8b2cc2d226510cd46b7c8b332f522c85af5c870306725da6ef2a2a9f754a8307dc06f90233928b372e122e0b15a15c7ca4e87cc540889d2901ac9204035503aae16a154c7f92a166e5c245a0f5217b908445459a2d4e9469a2d1035956870e70b896bc062b4a8074add2e9d2d55abb4a566347b201e9a50cbd24c39e0a500c0bd53da579872eabc5c5926a600468312ec66a870a0b1d680b0ab75a0141e7ca65d54d4a9a166b4799703c46a135683070e078910de0ab05953a1aa89ec7c0ea359160384e1fc34e55d17ae3dc032da2c8bb3a5e094e54d06f5ea493006f02f5305a059a2258abd48121ae40b240885922c59a64d7b8d5f14f6d1664c0b21a65e4635a0e4b249125f891ac192bca8c0799510913569505d284d445895817887319a343ee3cd103c06ab224b55556ac8b41aae28d0028d55540644d5d2a9d0625d8d6b81a2b586501647b5300706420ce1a27ce473c91e039202f060364f8bcd3e77ad85ad77a2b5307364725f289fc64341c22351ba1c18348bf049625a2ca7cf1522ccb550a5ac5592e5a598c0faa08179991ca43992b1f0a3312d07b903d550695d8ecb (by decide +kernel))))
    (s 102 (k 7 9 15 0x4e532d789ca992886571cad65519537ad0e5b72f112773ced1a7e68ad6c9a2d2e51333918b343c960b2de1b0e1f431a6e354b4be0b8da0a9585986ca2d731a13363da4cea992d2fe43cd532423716933e2a3468ab92d3996db4e1ee4d535ced6dd18d86c58ed23ef3448e79e424b064a9391f32f9c04f997372c59a0ec729e0d5cb3a5b901e5340f2407e0c96282f32418a81e0792c38af9e837185154f207a0266c76540b91ee95b25c6494a709ce726761b16ab993cc9017aa63019e40f4acd2e3c1d8ecb4cbe6cf02cf26706ef0a68c92e24767e28331d12b58a4765f0e9260af0646136efc58ae569a9336206765817833499d0f3506635f29884bd60c8b271f25e9c2327d542b2e4bf2c1b3de8869925b4f8115e65c81ad060c84aa4c17b963e64af4ef1b4101b861b168335baac355c182c7c00314c964a07c0e3b2ec60c9d2b33a32db27c9ec20c182cc193a52297c165934a8d0739bbe421654f6b (by decide +kernel))
    (s 117 (k 7 9 15 0x3574fe72c8778542c4ecb62952a313a3230eef5a0d66a655235fd44959e2f0e136a05c1743019a74e81eb5add426a1c79aab9753aad0c070b942b5b6538a7a0d606363f5546490bc080e3ca1c174ae5cd21555d902d46834ad532152e5d16a5315eb82d057558a0046a341873c5a49de03a3eaba40e97d0cc77985cba5146838cad625d8d1b3e06c8d657a94553d8c798a62695ea517a8c07e9f0616813a374a0d1561b16a20bf4f853a0d2b74a834e8fd2a74187345d5319654aef2c9960304982bd4aef84cb064635aa9841f9cac04254b71a17b5be61f1b5ad02d8c81e5261cbb1a56a9fa8769390a57a76b61b16b91a329b35c856076cc2e5634ae862c82cb25796529eb949dec77a94b1c12ae86cb6884603d563a6d31e7c182d7af6bd182df488c16d84e60344fe28bc560b459a0f52aa378841ca990c86f13f821da8de234cfa1ae44603d4ed685fa5144f60d981d66a0e152f08ae7f8b1a5625893 (by decide +kernel))
    (s 99 (k 7 9 14 0x5ab89cee6286bf8deb4cea5c6c91676a558892d0e9923c289c6b12651bc58ab55e2a9e38d6859970a27d668e5796dbbcc94b16705aa50f1611ccfacdd2cd624232caba532ba4eec7ee62bb55490d534435a162305a2f17f2a1647f1a0e6b6c8931e9706391cb16c7a543894562b528caab064364aae0dc68358f43f9f5963d562b21cd74af5872cdae0c87e3b2d946f43f8e994a238161983d72891190c4bd5a084044740b91164259aa1ea913a0c6b9ad1446b120d5608eb2bd148ea5a24cb1661350f02c0829257a28ad09b95d1e06430523cd625c6514fba289f95d1c862cfc624d320447a551bfc9ca734dbf5903db47a955765daf9dafe1d2a543258b1197aaa5c292b51acb6ef7e5c8093b2c0bc1d299e24b502eb28795fc31ad924c63f2a776c8d51ec362d532467f842d068346fbbd0e5798da5bbe0b122974b2a57b81a92419962cf6b (by decide +kernel))
    (s 119 (k 7 9 17 0x8f0b39adaa9f634b167b907af2bcd3258b3d1e29892c51ac590cb79216196498089faf0e2c91924ce3cecc96880ec605acdaa50881ccb39be437a9e467b4f8578f15406a71658d070b22e98f95b3b816608571668c92492ace68f0038b1e2f8c2f25c3d8bbe170ee331f64101d9d6b02d92836ebfca2aa2cc6f2ae4739f1f654e2c15a88b0af0af8bdcb1d40b00bd522fe42dcaf91d8d0695aa54f54dd48716316f8b39167a32c8b09628578de2deeb4715c0b391aa498c7a495e00d5682baa51d4d0bf894117f23e15e2cec6830e64be9bac53e781c3675ac92492480ec61372b0fd9b1f8d2b4589169801f67c725675cd81670583e703f0e2cd1cad6263eaa84407256331b63c6831260b42b82f9e6b2533e6f02c8f6a0771e5caf931f9e6f21a0f73a40aaade5bd4ef4ba5f041dd655bad5f2a0595e659256f1206d62d4b04f6989232e1c8c6b42c96a1ef9e00b50f0a7ca4dd8f35816475cc9013f2e7c2e953374bd9bb3709a55d7f368804cc7099c92f57582895be6eff77bd093d183e7c53145d56497afcb8edbf99a3f09e2e569523c6cf4cdca727f7da9b71e5d709a6fcb2455f87ac268f1c5af8c29f0d46a5098c577ee43ff7c8ac12243eebb5863c09bf961b8c26d178c29817837c81df3d7bd60e502037a7192b662899e6583dec5a1796082f5f2aa98e6b21a0f33c74aeea4c61de5cea7e28aa5a73c5150199d86c5ae6489323aa255e3874dd66363ec6fdf7414e1ee58aef05a14c0bc1d8ecb (by decide +kernel))
    (s 98 (k 7 9 17 0x353c7c50a4a059b8ad1a66a4a34c0635d248605a281c32a3854f4502c3f1823acab4ac4b15aa7456b4dac709a340739a081372eeb4ac9541a811b029450c0e4af97aee92b82c104fb70543535e68ac3450e6074da62098e95896aaf90a1ca5355260e58b61be4540b318301ea99f55cf02e618e05a5765cadbf4fb8a8072c72234672903dcf81aadd25729266c715b2352208c1924e6a93024c362fb294c2a495f75aa6e80b35b85742351a0ec749d3ecacfa9e18aa559f25a9c5b45c98c7ba73d2bb181614f97a829178003d726cd2510782c7b2c0f634cd66029e0b159650807a58654625a28ad6ab87f042c6b84aac5e43bac611ca93466a923ee46be2c4603601318e037884ec5b2a8ec78d171c9338be162c0698ecb41cd74982a4c568d54839eaa424b152da05f571ad06aa978d7acc56347595ea48ba0cb051a29c9536894131dcb4ad15682b428e86b469957246b655282ba497114e990c06caa5193c202dcb41d8c598298f5b2ea0ac548e2c7c89715acd1c8d7b1a8d320c57378e48e2344cef5ee7163b16aaa351a4716763418a681973615f2a60fbe510c143bd6ea47c0297a5a729753267b60f406ccab3cbd73e3a8e5e99f1a98d1d4e98f3b1a57e3 (by decide +kernel))
    (s 95 (k 7 9 14 0x2a00b3a7ee62f0ac129582428962b254ac29966126ec39ac76e578c0b238af9c012d05abf510a530f5f8d2b04574f22131bd6ca45d97cb92dc60b7af006971f0c9297c5165282b90c06e9051e429692b09b34fc9f71a6e301c901783ccb9fc02e79a6182d94ca4c38f95f2639ad86f583aaf5832592bdec7a11326b41b1485e3f2cd7574b4c96519a50174bb96242d2cb264600ba5a3c39cd6d98a42f190d0709648f548325062fd2d924a43a2e33581338bcc6355a0e6b2c80d8bd07e335abdcf28a8ccc61c064496ab51ba96a99fcb9adc62592529c665c70c17025fde79aa8da63d3c06a0dd48b8500ba481e05db2141a64cd876ad9d2d942b6ca0d72b94531ad33ca90f34ad920c88252ff2f5b8c1925c984aef2a7b8d39fe5e8295cb573a50131503b831de44b61b17b903c26ad01eaa35f1325996f93180c163f724b2cc6b8a8133005a56137498f257cdd0118bcc89663351291a8dbbf17aac22605b8f0763 (by decide +kernel))
    (s 92 (k 7 8 13 0x353c794924af1ae4913b932e410c0b2ce9e3b5ab4553c068c9e4b12dd613e6a9aee8733c03d30e13bc4f52c8bcc85334c2a54164a831255751aeeb158d156391a358251a2d11b45a0e47258b384906bc4f25bac540ba9d68f3043444f3aee8ab753ee994394d23c59b0c32ea032accb5482f5e7589ea5cd74923f0fa9dcdd2565584d948d11688d12b1e64a8b33dc92993322262b7ebcca8bac07198ce96a00f2923d1748150c06d5aaaa8f35480d11611695c16a91a4a499b1fb2e5d3979902b439d26eb4a67361f2f16eb843985749248f3bca57018164972e57d56a319a47c91edf6e94558b34182aa8d319a343ee4534d5c670894eb6bc95af82367d955a1af70e28c06ab54a7c48b34189763 (by decide +kernel))
    (k 7 9 17 0x325cebb48e6a35b843c970a6781e47c40f87ebe170ccf249a996631ac163daf1f7995f26d589fcb6511bc7a28d79202ca6d9e6021ab32f945698fc643b52bd52d7d52a48196231ad0735ce54f02a966d17c2b3c67c6d59a513bdcf0242a57bd1c0ed5d8e73074cdd09772e179433adab9ae0b2515ba5ba58be570caf3f0d58ad024670356bb70ec9a18b299bd166b174a7f7e670ee405b8ecec9ebc829f8b5ee23385d8c56b5eb9b0e33ac33475491e2b2523b57e39acc70ae706c8cc2a16f2792e86d178bcb384d59cdaac4f4b179112c1c1499c5e43f1cd6f9554674b7911da6af105b4a691321b0d8b5583e2d56caa5e4a46a305904702aab4b5339a47023a6e059d8d0625aad1d4238d5316a592e2ba4080743c2d19caf286259242697373c9369618a9d3251a6558b3a1be71ac573c327dc0777fe70ee4e3b4b67c70ae3d3e7205c17aa7dfcf95ed30a7dc06bcc5343efb4816e312ec66334b9e52a02f2ad550f5e0bd518fc6f78af1f0b4480b2631c56a93808930d8b9590142a2a64c0b04bbb9e6b4abaad46c93a52f9d14898d32bc119a342adcb1676341a563936e8ca3e15d01c26911a83451a341e6a346857b9719c2ba01a562ae32489c6f43e73e79013d812c722c9cd8f0fba82e6b6534bd62cc4546f63dd688979e2a35a2036a84b3262b0a33e2c2c546fbac4735d25dbdd52f16a976e44466a983c99b1c56a95224234e46d1261b170bd214a7d96c997e1857490a729aaac56471c69c0011a8c56946995f292bdcb1676341873 (by decide +kernel)))))))))))
    (s 113 (s 102 (s 95 (k 7 8 12 0x1d52bb1f6b6dcef758629113b50bc6ad50655c56490aebe2a12d5d880315a35e0cd6e28a64627252d862b49a60802e93a3c1917ab495ee818f4a749404dc14094c5b0d54924403cc4801aaa5783b192ee55bdd45614d958f1db95d031e94c9304c781f5506c33cbaa964933c090496622b9ac931435136d7b4cd2f55845797e3409126324e8d5492c5c8f06036dbe7b1fab45b26d751774b935c9b38645767dfbf73d7a93938a5cdd78392cd68ed3283d01377cb16c322dd58f4aeb983d01376481d498b61e662b9af6b (by decide +kernel))
    (k 7 9 14 0x5a45214a24b31a6378661c699755966f31cc46e93aa4f0593fb9db3b513a3b525a377dac5643bf4da802ae2321a6df694497dcda9fa7680e20f9c8e327b54e57dd74a7c2a32d46c9f23851ab1ad6094ad26f5e0772468a8496898d6acc6ed755b2b151f72540a62994324b51e2f55a80c4ed5e6732a3dae46e9a3dac81afd4a3f48cd44699161933dd3639adabc4cd7d3e4cf90a3dad6b465589430da6e2f563ca1e1f8bd95aceb8cc17627501e111c8d2b82cc685ea931aa49a696b5c214b48b3da9a848f20ad334630cd514f4c69ea35ad8775d25b215f13668ed5a2c29395e6769eb3ad268abad5ae87759571931a7cd1da76e29c2d11669647cd30d18cc96f79ed53dd65599663696d546d5d5c280d284749c5c3acd92f6b14d1c280e1f6b01c8f469341b1ae66fda94d8c99b1e96ef90c9e5522a744ef32b4cf2ad94ca6bcc99fb59338af947999b3f9e34a42334f9f62d68d69ccc6c9eb9b1e9667e9227ccd736b9dfaa4b8e66982d29ae66f7da62c6f9f203ae48bdad86c5d8f7a8ec2a0832ec3744f749a54eeb35139acd66a5454ca68d77a1a22c95b6ad38506c9715ed665ea95ed9e1950b260c80ec98be4bdae46a375a74b4916c752bbf324465967cb2acbb2599c9f2365b99666ab54aeb11b244e0932c8f92966c8be5609a2e2b00c99172272cd3242b45f2699372d9729cb86d409cbc8b6a60ad65e4a64ba72ce98291f9790d32e45c89cb1a6956316683 (by decide +kernel)))
    (s 117 (s 100 (k 7 7 12 0x1173f46fadc2faf327199c1aae44e595c173652ae16d12975e1772ae188d1bd43509e549b6f71db04d99b4e332d124a8766c4935470dce6339a9b5cbc58ef2a6cc4637ed09342e325972c405e6abcb4880ad46d5d910f5cb817b8c4b (by decide +kernel))
    (k 7 9 16 0x8533953ada62fc140c6c3588cec375abcabbae328ed24d61c6768ab01aac5e8983e65362986e329b8b75f20dc235f4f44d6658ad15a64ee8bb953a9d5d4d6d48c5e348724cd755fae32cebbb4d8273a29ded581386ebef72cd0b1ce48271982d466588ec7a37aad1f114d1017b580df6d77d4d17099ea311dad1af6aa330e391facf0c9d790068f600b1db4760493a2ad49d6c63ce539c05452a67ab61dd7098bc26dde754353956eaa5a342c6e5a652969d3a130d153d0f6a85c5735ad6090140540ee3b4cd7195ab4cd2de75956597ac553d0c1ebeaa2f9ae168f85c3472ccd62a0951b9675a966a079a8c81cf2d5f41d6d598d3255623868e7b715799b70388d940ee3919ab977a32e0ad4b475c853a2d489890a35ab01a8d22e0771d0ec625c34745b9799c5406e3d4a1c487b9cda389e0352dd40f2304c173a04b563de15cb8f753b0150283d148bb509743018e4ef1cd1c0e44d15ab71d8c52197a6179ed4cf1ea441c28920825e6eb700565ce144f09ba70ad722477aa9b791c16994180c46958ad510fa62157067c8a1ba4cf91a3354e18d4a72b62b419e5ce9b76b4067c842c32a7d812c39966bb89ec01cc2d7296639f404c4e95a6d1563dd654e903d1ccb156aebe36d161e800da69de05f092b11e8f9446f508c929cd96c2532492654b6bd00466b94ac4744e2b4192955de4a079adbccbb5965774da6c1bff265ce80b425604d54f3c5d240b8ad4bc0bf1664eea8b11a1719153acaf5275554af1a09781f49d1a03270b17c2d0f0b55a4e8ceb11c2a551ec625893 (by decide +kernel)))
    (s 100 (k 7 9 16 0x24d1c0f99839a9917927856191241d46d46306ab21a63851e470b478231749bd581c554397eb58bc6609da7ab71be52bb13e78946881dc50e73b42ce4b25bb48b9622ab3581096a11a1411a0580dc50e478b4792f69eac2f25ae92bcf2e417f0e86033535226e50c950dc60a6b7eb166d61ce0bb48df0da46b366a11453c322f0c1424c6e5b8cf347c24344cea95389372c299a817038269e1c97479a8d06d0a62b4ca09aa42a4f31dccb820e60321ed669348161902416a3438659e78e6b05aa9966cc0e09ade381d5449c265c7384cf121b31ad97abdde499ee4c527b902669e1a8f72073230d5928f21214fa49355e3e5fecef3c7fae5315b8e8685a65b2a305561ed8385715c2b9490d73593c48a76a45f6e57c9e15f568b52b779aa456056cbf40480a76a12715d678e8902c954b1fe3fa0bd2b4a37fa22e550785699159055ba60b8509351b6408d9e1b5603a192da547691aeaa14d445cf6fd702ae144980e8763454c917e18ac940c540ee5dcd1eef5c2f8574d9e0b22e8a8580ef3d5e9cae4ba1b8ed21786d73c164b8adab330772718b312c96ed228138c193f6f49a04e8b4c8770a5283f4e933dd3058737c99f0404c07b590d3317967ebd583d8e071ab196508142526040a72a5dd1407091db04cc6e372ecb (by decide +kernel))
    (s 119 (k 7 9 15 0x18a8932d66c9f235cdd3e54e4923caf5216665c882f9478f961a9f01291f82ef2be40b3d1a34aa2eb59b27a973e12a9c46b02bd485991665acd3551c9f234196f7069d174fea75956a50e9e4695e21433fead54f9bdc490b324c933257fd787cc8b3d192ae66f8aed66f71242cd061ced4523dc04d0a5f2a761dd688b18e65e8cc698dbad0624c52e5cc6e469aad8ac0099aebea836ad0f70a6c3baeb388266b3aeb3c711b5791f8951c264b5aeeb2ad06cb3cf8a93c89c024703911640f35b83e71b48e47b886533de524cc8735b0fd56883a87168c22a6b2accb9c90ccd17c7e55566727c0e733932cc68e4685ee7ef64b163b729150852079231d5013a2f942b8f7255201a648bace57d7ca15c7b92a900e528791604c86c963b1f3963fe9cbba51377bbaf07a3551a551a0a0f3052b826515834583450242e4bb5b0793763a2d240b42c8b5adf21dd2bea53bbab84a6c5d2a0e55282c9b80d53d92037c916c5b0c96e9fe545e94c7d74b99419338af126fca5bf1bd398205f88f267873f2d0b9aecb (by decide +kernel))
    (s 98 (k 7 9 16 0x214c952075a4a2ae9223ecb900858777a277dd156e90e01ccbe59e2721e188f468b0bbc13293ad554f75956881ccbb1ec2739a9cd68b11a170b922779570b87a275a965b54fea97993f54bcf2d5e165966e14a73ca9c08f3a34aceb118963b4c31b0794752874e8482eb754c91e84eda3cc9c670b4af14cd0c6b118261d1a285997ca994bc0b90dc8f3874bf47659171930956914a822d6b3db77a9dcf456b4182ad1dea7855007555095d0c4b5503bab9765d8ed6922346c7698cb0bacc9b223d1dab0854e942342f7205e2f42b2c29a2b7fa717aa8f75e249b996d5da9b703dadd51dab35a385147a32c931416756b77e4d136e2711a1cb1ef35a4182512bceb45030552aeeb8468db92d519968c5e880e36da817135326e236db992f33c937e1758d6804685864af44ef52e102f0bd588e336312c9555d263d3e2bc9b85ea6cf133e8d2c0699bbc3835d67550ab77e5c46871d9a379a0ecb9afd2b7fa4c9ab44a572953dab568913a57a311a65c4f79a2f3b5cf9a32763419669275bae3412b11a8d3a21d2ac6258b3 (by decide +kernel))
    (s 96 (k 7 8 14 0x5ac8dea0ac958f25b778a9972286034ab59049320bec6e3856966c645817b8c5304b4c3bac545b9deb342805d65592b9e171a5aa748ef0accba4c26acc92cc9c723d1de66f2631c926537c5669b127f1f412a9eb9b1cd6c5fa64f72e3e6746b42abb785d665292bec7358b341bab1eef24cde55e2d1e686895c680cb869347853928cb8e4685acde07795e0b8474a5a2d551c596312d330c5696091afd452658568052e7ad58fb217a646b4c80c298a99f05ab808be8dd740a9732ca100dcb71ce58f61ba9d2dd6098b4a70ba9172a2673940c5b0f7267da937418e4eb91254abaae2bb5f3c6fb571daf120d0b9aecb (by decide +kernel))
    (s 95 (k 7 8 15 0x998bcc02892182e5fd7899e600f691ac09e24903e0f4649c38575f6b6ba585456e9421ad6b04e1fd7d53387d20a2199603410817d1b9c381f04b5a56091ac8b040e947b50ec7c0e58a46b1295ad7635543f8fc9a14658a98d5588ce95ba9e532bdd899738b01b7358904dd3d580dd5d2c280998dcbbcfd0658bf3d56ca40fe63e7eb727aa89bbdeab93badd2c40444f07a371da46f4ab4b8d3bd2406b9ee3d39e499d25c316c3bc817ccad745c9915ca5cfd49b37008175a4ad0b0a73961ba4e74a619f3d49d592e34e70b132ba064b8d29b1739402a6407716a832678a156a60077941b862d86083a58962e2d6ef4f75f2c0689744d7324678e488555593311b7782e3fae2bb500356b534c6e3a564f168342e6b (by decide +kernel))
    (s 94 (k 7 8 13 0x2534743f069e4074712e72675a860bb9c2bd192b6479b655b854100c58abf5471db475ae9bf668e4322d66e26d86de1eac79433acab749d04d5ee07072b12c722cdd4488b52c5681720b34af00194ee402bd1c255b850e61275c16578ad63bd00e862359b0b8f4e8a904f8746adf14968100e0ba1c8e11205cef902c2ec9d7220b74c1e45d7bbd01c41e48b81dc7792acac4ba1e25d3958647b8648b82d548f41ad763 (by decide +kernel))
    (s 93 (k 7 8 15 0x4273bb9e2ad46006450c64c6e39c8b30530fd97024e4ceb5d5cd70914650a6b11b475add3a115d6c2549a8da96b3acab05b6ee51782d0c8fa4dc8ba1e2fa17961cd7698482de50715cd62cc1dda7df49aba3e1659446b8022c582b61618395e0d5240e860b3b5cf056bab61cd675a970d1e6919b6e4b37cd33ad66d0e19118db9a5407a1e280a3c266b3adab759bcc95588c14020055a5190d93d154803ccf5e038f05995ad46d54344156907278b305a0e391ce5816d09a01cf259acc9829d71a2de4b359d721460a3453b50cd53ba70f3a6ae14c720066935b25d823322e0755cac78e3a1a2b51ac05a5573d36f0da9a998d5a8074d060c91179a05803e5b96e316763 (by decide +kernel))
    (k 7 9 16 0x135404b66a1305dc663f5a38527bb53833a061dd66a37dd1266f6aea8abd4c55093f122c166bedab48a71c2b1703852122ef3a72cd0dc6bb70f8203c290e6b3e72903851d4011653629c70c290e6b61ca468f69b36a3dbc3428e8f291a4503cad1c6b3674aa36a413595665a23419ba9bdc6235ab98d71f0e0846dd4de8311b39d1e64db9e5384dd13c351d0c568dfead5d68e355c3e48d99a9e49baf0a69dee3f2d46826b32d1699e000bd1f422a0f5e2f50199735b568adb6ea6f41a265d56233553e29971af17a8cb96486593ee592ac0b01f295e6b4780c462b6ebd4f9c67408c299648e37da801a3666b47d1014725de605a98d1c8df64550dc723853189a3851478926ebccad49b70a93e14599ed0a51dd655e66efca32d193e4623428921423c69a9dd38723dabc4a9c6bb1ba68eb90c9562ccd2340c9969f23ab51e274c46991f8933ec4d6d5c16490cd1e4f0c8b32acca96ef6cd2aad3aeebeac2b74a728e2c34e57ca25a2cbac699a72bbd3e6ebead4633511a647e335b57a331a4c63ae49bdacd715ae4d68f91915acd66b4280bb2c2eb916351ae545a48aabbbc946b95ea4479978bc24f91da7d995d482a8902e5355917631668345a88a69e6a9da829da48a6a1429b0eef85848128d131ad59d6f3498a7b5a379168cd7a903d46a50725dd655ba95f27925af1a404584ddcc03af148b9accb42d6b (by decide +kernel)))))))))))
    (s 103 (s 122 (k 7 9 16 0x9a200e9933ed50f118330cd504d42ccf100dc0b05af579a5a55a12960b4426489f334e283452f12f5b0c13cb4b70b52e94471367b8d255092bdccab79a4c7e6cbc36da1340b35e2d0b32c868355420e0cda00dc0f318654210d77a5ac125952eb457996334ab16488b25c2c66954aa1665a96eb6d6a8aba59552e4dccb42c46831af1cc85e0cc68e17e20cceb2bd369de4a430b52cc60364845df8558e16a7886cc1db355f8d06a90c9560aa0170b04eb52d6b12d17823a98279b0495d47a5da81f86b5e2ce7861ce95d214e731c2b58968acb5f99d7fdb397af86bb52b8872f8d5e8e70455d2ad76045a0cb6c508e671ca1eab3555ae5cab11ae4d487895743acc4dfbcc6e306763f490516bd5da8d7395c9dee0c625d2b813d832b5ebcd5c705873c55c85fd5ae469d4a355aa06b5ac15abce385a974a2384ca8d7ddcaf3db01f9f032ec6ae6af71de0ac6833da5787783c26cf7a6f8a34f1b1a0d1a15e05ae6c09663549b73065554a57eb3f4ea4ab52701060cc59a2e9e49320acd609462348e6384e60b42d53093ac2f706712fd38b87c17ea846587345cf1a4501da4698f75e2237af3af53759578ba4c7038d196a91af142104a592d8d6b2a76a17b283303ed51c23252e26a7068a7b0d722354a846cf7263f3e06590d06092c95e67e270b14cb52f150846831ae9752b5d2a6d326658a44c3c5119ab8d0763440997476b55daa9e6a67d508d36832c6837553ec2d62cd142846b7384a5d85aca9b73 (by decide +kernel))
    (s 125 (s 92 (k 7 8 15 0x11151bc5295d642f0a28e0b0b85aa35b6a949e7d649aafb2f785351d2c17a5a292d1a6a76a54f4d0aed294ecfbf7c110f11ef8e0c2980f865b5e8b69974a70ae5cd768ccde82b35da0ad82c86db5b3a5d56830cc81a29c26913566a4368cdde906a93afee179a588e494c800c4ba4d5ef93aea444f9a50f3a51a0d25397296147fee400654e152a524089af11a23658fc0bf0f921e7993177bd4a4db853c180f86191e7668787a5f0596d82b58261c2b97663d05fc0798b106dcdd4ebd28d33eedc35a1435a14626090d53d90af16af8edcfa690456e654c07a91ca0dd52b72dd5c8283525a2e1f0f0d1038963941916e7b (by decide +kernel))
    (k 7 9 15 0xc7321cf520c11e2ab46726c50fdeb6b56c5c8e52a7156aed74f06757d6d620c9515303c2c7b570adddc72359b8ab9fad48e58640e33d522ad727b459e96e953c58c5d0d7389c495393ecd1c69f654bc2db9d0d63e1f29039d311a073ad72d59534ae3254cc8b30aeb874935066e34065587382e3377a5e8ae4334aa0a86036ef826e60ce938454e726198b99494e6e9a92b62f172624bf3a9ca335074f33037485664874306fc38503b880e92506725990190cd48e0df162e0335464006f25b2729c74385ce54f13cd9fde9d205e39b8c3255812bccdffc524319a8cfa565560cdcb12cc6d973d45f1355b9f5a834a9e3ea88b19a8901c7766e0c73dc321f678356648b8592f1d922c2fc4d56c4fb3243b42f35b2591643819ed4a3000192d2b9ede06a4fbcc9d7222a3264369a57a508e5542972bd76ab0c755b964a0bf73a62a4c9582efc62d28ab844386adcbaadf2eec55bc359a43ccae64879b85c8b3abdc73957ee83559aed21a64e89c3c4ed319a734cb87396ac8a39b3341a40af6a2282e523dc403c711b4490d5b8debc5e3dcf22a52bc0492e5732544d732464f082b1e6a9921182d4e319ad58b022c598336e683 (by decide +kernel)))
    (k 7 9 15 0x351da0442e25d6d53c6bda6164edcfcb73a10d44e4434e7b5ce2236591a7548890dcdc779152204d228a0bd89c0ed42a528358825b0ef2a71da25f97a3f182d62e179ac0d067fac8c8729525067e2c8db9a13b4e26078ad445a3c786e7b7ad07535490368b0ee2dcd214464e2cc726b8e1c0b12066e7b31d6d1bd4f64e9cd2dcdc7eb1782d1fe5f8ce6bd406ce8cd79963deacae3c03260b9609172ad532d531f0f4643051adcf76b21caf2aa25a4e7b307b4c197c3c78ee7f3552e659801a45f54ab91e8f959bc9d568ff1f2981ce06c132e1405c355a3f2a2845b9ee0779e389e76b30411791b731668392dcfa37a172243c64890b8963942ed7a5201674973ca9ca42bb9fed42b9562340aee7bc1f1f126ed7ea509b9f48b41e34742e25a2b1c839eab54210d70a67da993b52552fe6f40ac959bc1128d0d3ead52849982db9d0ca980e96f005c253dcf11ee7da3d488f8ad5276e684d061985cf647e235cd2478ad1fa0a01a1312deb751253c295b78febe46066a8d00d7155077a263eac9235956a91a464b9172a41c8c59fa81e124703e0cd26b20d746431a419aa1eb3a02fc189619e3f5ea068d4885747215689683166e7b92d6b (by decide +kernel))))
    (s 115 (s 102 (k 7 8 12 0xa5a2b46f03cd50f4503e8654c070a10abbd6b7c2673c850d3a40e44d5e252b5add2b7882254fdeb780daf0c976dcb0e83971da07221a787a5705aad5e6b95f1711fd9d31db0dc06aac430f9ac13a9b873a0281755b96630676325a0447f523c1d20a62e14c0f0833862b72855688bc5098178365b522d7be0d3261da99f2b650415660c30cbcac87b36d8bdc16202618208cd32e19e560304f1deb1ae520401a0786705035c8018ea6af0ce08d6c5be4280e35a9cbc19f0cf303619937c40e51f266560c30681860335e605d8ecb (by decide +kernel))
    (s 98 (s 117 (k 7 8 14 0x2c8d7afa60b4ae93d7bde356107cbcac7e8f544be58a41c256bd122d75eaf9486858d6e90a84ca42b6a4ad1c250bf51afabc3827a12e867931495a20c26db782e2a6cc54098976301c24f3458b1296035c8b12b2cd24874902f44f5c6da201e8c5676c17172a5d9abb9b0b5fc46cfaa5439b170903bd58467096cd836695a0cd46f239e6bbd171e09000d0b754584a0c062a95a7d56ad36e88241bd6eb6312c46ea24a9e1831cc25078072d7d0cab4ca0a4a160cb22321d24d48ec5a384a9e6106ea942a34e152907571425bd7e3 (by decide +kernel))
    (k 7 9 17 0x112076cb574923b2c2c5a278743b1aa42ba9da86ba50b344bd630bd6237af0bd974b542b01b644e1436ec4d5f0f064b7ce208f8c5f258b3d1b29b7d203f1f0fab0d1c8197cc900a7c31ad0b873245a703e2142ba74201f0f07aa844b40b9e58b4cf0c8635d248f63b2f54c4169fa91eec36b925eaf8f8b6cc9e1cfd22c22ff9e4c9637b28b3a2ed6991333df4bd4c9fe38b6a21f0f3360f690f33e0cbe67c10f8bc4f86ae062b6527f248f41ac4f1bd70bd02f7f8d87cb79e3cc4092d964bc6432c91eca15258b3d1fa492d5d9b180cd4e69646bb0a10aebc459a34439c96497a197a4dde94e9377b5680ac8b5ad070917d57bfcfc145aa51587800f29ec88eafd7af6380deba1f2c5e59e48d32af928368a2b7af1412c3e4e0c0645f6d8a0bd402507eaea94fa8321983d0f6600882bf5b2c6982fafb7ebc2bf58ac558b80f0725a3ab9941f0e0626ab9ad226b5c292917ca01b2a5743b19648f2ab02a210f258b36c8abdf097bcf325b1381e245329258ad39ecda670626f58ae1c5925e8cd4960b92151af4963f56f5d0fc625a36713c7327817a2c16e1f3287b3913cc8df45f0c54522c226e94a7551727e648bd8e0679819799c1167a7ea458c5a67c317050b2b05a674281f0f5518035890b860c9fe2068321ea5323780e49d397c033a0d108590f8e8f015ad462009763a18338cd9e1459c2f1f0e2cd1e237a166b87c46bb165acd225171c558bf9defb08c9703056ad1a2d4a9c161800e8625c33 (by decide +kernel)))
    (s 95 (k 7 9 18 0xf5c39289117ea45e3554a0e51e61cf5a1af950f1b44f8b7981567293065e56f982e57a1297d5e1a0cd6f9ec7a00e63582e78535562f94ea230a78c87096af47e1c81299c0bf05a29a80860368fd502e6372c6b251522e7903c496bc18d116090a1a6afebc0557b8178762614c068368b0fa720eb085e804b22c73ab83d39aa1c87e375ec90d6b9714f2c5a031b9635bd6036886956645dea54dba31eb460915d1c5e0975d3c57897ac69897083076af7ca02e56b7e8903f145321ac5f1f5609b9227aa559a58fe1e8d06433c8ae8c0e0c51ac403833876ab409e0d4e1063130481c18bcc0b55b1783055ab82643130189783d5338101775e3e470df2990276b97bd6aa0f8643aca1f081731b970c2d5d79bd012d635c96aa24036a90e0c858a2869aa12d0eaa80cf06644f86eb6b200f2cd9476a92b86780c09ea7e808297ca032fe9540980cc67955a87e1c9643158215aae97eb52c40404cc60a092c13db4bc341ba99c06d560cc4b72cf21781c68468d2501624b5d8ed3d785f158e022550a62a447c8110cf68501783cc39763018285aa07b197bd6a8732183abc0afaacf695f24010b72c6bf4ab00fe382d55b190d120798f4d56e58338665913c88b36906783f55a13d8e3b78e2a44a2d1de44f5af070973c6b01da42f8bc009f69d083b4ad0d6f5ca42f01c74481c0bfc9ae566af58706b357bcd46b7ce833b968321a13 (by decide +kernel))
    (s 125 (k 7 9 15 0x66ef2a39e7901da46f74f00199e1982e7b53edfa249b02b74b5779e9ac35180f111ae59500e443582492bc938372d126f735397591695ad6d96ae7473d2f6c911c8d58bc93e409d0d558f40a980f1468a7949f7226af33f4abf7b56d9fbcd9da4c874178128c06b58966b541cbcf1d5606a9a1a0d323e7971c0a3275f4b21de58b91c769550c06a902e793cff30ac560e05c0b858b8ad8004c8679caf7500140b12aadcb3522e29218a8281633486e5e255954392cc60cfc6870544f05cf8662b54141a6a371b0c09ab588ecade45b57237e943a568d5a2b4234c2d39763409850c0681ec72a625c2c1762f258d091a2e58b4312e1980e12bc8ab2d40057a931cfd6e7a2634f02852a12e86aab58a81ceb88d3ada8a9a5705e26afa5cbcd28c01913bcc0d4680e398c9bc7078f1cd46a9751d578981b974b2346b8f305cb108b42808400ca9e244f91b4b242ad49b9eca45ca9a57692a5246948e7b29532ac39d2b4da52ac8949b9eab4c9a8db88d467c3ecf1daad32791703066534fbaa7b32dcd9e281ea34a01aaa822e393ee03874aa43e004a2adcbbc9543c392ce6a5755a241588d8094a00b1cd5645ad683 (by decide +kernel))
    (s 92 (k 7 9 14 0x2b287a014750a3aa9f493195375c5752bce9e29734ac59b97a903ca9591bd0684c96b1711a858324997248531ac96e26a6a04c8b0a2ad2205109e0c957ba666bf1eeb1ac0b1da4494b0c8fdcd110854255b8d9ad1ff4e59e2a10969c252b1ad064b80b2c7c045baf950c084c4b55a422685e043b4864bd5b966a4114a41ca4cb8171ca6a0d0b1ac7235d33f4e4ba65a9103ca3729927ecc547235fab2dbc702e59aaa57432a603f5a584bed0ac861ea921c3d195384d5cb94b1c2faa22fd57243aa4274b556f0ca9a8a9a0e18a0bea88f85a6ad4837db1417f500c57a9d6ab72ca9a2f487eb94c4d7a456002b4db17a0aad09896f5c265c2837c38937249b303ee60057831530d45eee99afc7bacb3031ac0beda9c05ba15d191f15e2911251687342d4b7abc952ade19a81cd9c0b5020e21643c4d5550b967cbc7223da450b68b42d39a0d23e2b1ad062aa394af2241c254e6a737a9468375e6ef5424bc505634cd4d807878ef415e0c4bf5122c9ae8c482b94ca62b5182b306b3572f6a1474cd68f150222cd98e48ba8c7247c0d062ce4b (by decide +kernel))
    (k 7 8 15 0xe37d619ea81cab96455ab25a0544afc64ba78501da909897492af0a698a5212d3295957118a89fa763916e35a8c2aa1e55d2bd5e391dc8198d7ea35c16150845a36180d509b5d68d147a3868d5e55aa74ed5953f52bc892b2cb9e59119572bc39bd68347aff5a0158d713f1c50ad4077ebc598a4e68538e35a240e04ab831602f1d086b866e9d272cbc06c0c140b05239660e05e0f1021adf388162cc19828285f15a67000d568a7860cc4b31a0d53e0fcb5b86ba9794f0e578e6598b54ef0321e2e46460e699424a369de0635e2517ad1fae260634cb69178a71c1d1aade39140c598978b6a85acd52ee5ea91ef2542cf461cf1509cb96e3b2dc46aa332180d23b90d7c3c45988d70d0854685845c0c19a0e4b (by decide +kernel)))))))
    (s 102 (s 117 (k 7 8 14 0xcd5ad8b501b893a56d64909a6caa32c86d1c0fb52325b522f7407a1d8d6b24a3b465c3476becfb5238cb971a2922c703ae4038f6b4acc6d2d7be6946d9a4d8e86b5c16c9527034a913d8cd5a84f35ae5cfb5ce5166bda4e7390492a5cd7b494e96ef90696596f5cd968b49aa5d138ad14cf1a7179e163db6fd5e8bcab7ac66910a94f4533ea84735da955ac5e079a2cb8d4bc58bc0ee247b5a8f15da75c88d4a5eab5f54239bc59a0c922b52b13ad529043a2ad1d72aa7a1eeb9ac12691ac9426a9777832301c24991098666371826ea6bdad0b (by decide +kernel))
    (s 118 (k 7 8 14 0xb5904df962b34964cb519a40f41cb17964cf90a343bd6b5e25542f0660cb2877ac562912878d6d94c8d6448321d964a0791f9235c254fa553d0f6175ea6154b32c46f1195968375a03467c28314b1673592d4a31e4b6690be5b3e680b239a4cacfdcb10edeaaa2bd0b06264c96acbe18adb3f9255ad4b74ca66cbc2c0805e0ed6d58b6cf0ecf35067c902c6b44f8a4f7a25e8c6a96e37ce8bbccac88b45ef71e5ae486694cd9635a0cd30cc39169cd237915ad8a41b75a9683750662cf6b (by decide +kernel))
    (s 121 (k 7 9 15 0x4ed664379c99ec734f933c8acea364f71234adaed526c9f23a4de7b8d5f4a4946e965e45ed7635afc6ad49ecb35dace6d48b61e65c48c122710cf6bd18ed63a911e8b4b845f9d5be51645f564bbf08b9278764cd756cfea4226cce4779702b613c332c56eaf0e462392c15a24f0e941265ae6c9b108988d82e75f808ddef45ea6977a5de664c89b970ad5d28d5ab7b99623058aec4d5c6845ed645e606c98a3135344b945069f0e4bc62957f8eeab5811d999cd6a3911344dd6458ed73c2f3179cbe4b71d8f12e7b1f5244c732e967b96499d3724a73f252cd4cf478f55aa70baa4999b7aa6ac463b4ca144ea9e3c66ad6e59b399ad79b7c4e865b16ca7348bb96436e9a98d2abb1cd609b23108bdd59c56b128b2e8d97667279da45f2fb1c968379b9914f5c9cd22f95d8c8b8485ec430a7c81da614f92b1b8f1234c733cb2836eb52e6bdad06f90286eca83c481f57e275f065e53d0afcb07e6e5e9e2973c0b31c28ae64cb366bb606ca4555a0ec6ab75554a63b56bc894fbcfe483562395326a36f556341cd74a67a274ff48166339a4782e365a6deaad53bf931735a9f99a58195d8d07b5833 (by decide +kernel))
    (s 125 (k 7 9 16 0x1e489c70dbd53252732f564f0a264f71c333190d660a683f15844e1da93cdbd51e52bbaf1492e4d2bd25abe901f6b070b43fad6bc7c6e97e340b34a539cd466c31c805a53fac95a69ac96e349b559ac2d5e65c79960e36b91b2d524ad8b74aded7b89cdb20be28f34ae15bfb387a57a5c2b893ae52b62e1256adc250174382e920b2cae60a9585985daca45c66c172cae78c1f85d26c7f6b539c1e34c99b1d26a5ee785eaf879ac96235cc95e5abc9e2344b8d39c8d11d9aef2cf128bf4ed394f48a5e0d92f2c4e18d36dd49724cb34db27ba1fda91a60b92d299260b16f530f726cb2cc2ae68359844e6f746361b168335d4c2d1ae1a530505e40b41bcc1af6b0ce0f3cc300b7da046483266c35ca5f4911de54f45f2dc6ca136d244dc69ce926934b13ca66ac5c692a1dad79d276aeb063be6d4e5d683b7ee73cf1e38d29a2817450a18e1dbe0f866c362db207da33cc665cf39cadaccf49064b6b91b1693526c8f136e07da5af86a34698b639cad62dc91ec83a8c8e78bf22799cc90fda9f64c1f372bac0bc1d960b9d869033e9fc93005fe605520e961b81f079e4561981f65cae1e8a34d064cd869348f97a0d7212906a6e599dd267b2e1be61ba6de1f599d56ddf99cc912290ce49e397b8a27893cf71caef58e4e706a7b5f90a922264cecb02f07b9dc81754d347987a57079e60f5da75e94ab94b0c1e9723703501663a1833 (by decide +kernel))
    (s 89 (k 7 9 16 0x19933e9365c2998bce68f392d4b7a1daa781c13044de1451a6a37ad86994c80d163c53d60a65d4fc58bccbb292c6b4ca908dcb11976a590bd2bb2c87c91da88f3619a58b8d752cd2c5c79e5d24554f2660c56cabb40e6246a37aec7a4443d4f653591a66cbf2d33678d725b8d3257a265bd265cf6a75d0a2b52d1a5321a7c973dc18e1708c56bb5a9088899de67bb2f572674cd156939e254e8434d4bbcee5ab227ad869973e1ea7aa6dbce60a4b54f53568992ab11a227dda55b2f0f55ab32f54ab821597e5ae48bbd2a548cf82c9bb1c46c9f15f26b73512bb062d970fb242c868c5e5799f89c2c4c5e65a974aa75211a66cb1ae6b89a73539ee543d737ae6f3a2794cf96a2e5d4a99933069b94d3675795a580e94caca596b8595f5ded546834afa2ed69914b22d06e94edc2ba52e45267bd249983a5d96e32cbdf37a344c36492c61fd734b174ad133e2b01f2688d299b2e2b92c558f87eade54723dca131596e3f2e06b1e29080f49b3ce6b1d4b22c133c1b2d06a973590d1e4a17c943e8be4a534c832132c5a2500f95488b6ca14d6c31af6b (by decide +kernel))
    (k 7 9 14 0x49a95d8f31a070618d5a516d685a293763c2c78ae9285d9f195e22e9fc982266bc61cd71374fe167da95e6b692c38ab2c8b949375e31e6bdac0bfdb94073394d03a160cdbfd40f4972f87854325b8ff2d415861f189b270f0a7181c29fe41b5919560361b99fa1126301dac30a94a4bf530e3daecb1503832cf3481d3325d9ee36ce3a5850ab8c0f67853f1b0b24e21b93362c59394d92710cd0b4cc370663b6d4abc4d26569b34995f3c56b01c387b1266fb9d2d69392cd284e3b2f6be18ed5a1db4de18994bc18c301c4d92ecf24a161fea15b2c9767b8c76b054a6469c24c655827deef32b55a312324b57c5626c01605595d960384d32cf84957259a454c0092b2dc7b58178315bc55427348ad867b598dd5e1b598cd56b95f1bf465f8d49ae3eb95bf5c48598c06edebdccf31b0a1fb592b80a66362cd69a58b25b8325bb4bdf29c217c3b2f920d970c19a8d44a6579e9767d0d4e59ee3e4e24cd78e26be4f25d285dcda9daa66cbd2f8b6b02c6b (by decide +kernel)))))))
    (s 117 (s 119 (k 7 9 16 0x52cb7025171493334d851ce7c7a673e33184db0b5a56099f74c7b0079aa498c3d8f18939cd84bd536731a65873127d1a54f4e3041b450b0c49b160b6191a5f6b2039a8e0b2503bd29cd35dc086307391503b863dd721572f7399fc695c27795ea960e732cd6461ced58e07259ad54ceb48da63ab072bc3f8c4986d7af3823c84e0dc70cf474a9c4a09036d25c577a245a1b7abaa52e89c570cd1a516c63cfb2f5c2aa94f908b5783def2a49c4a38ec62a63c6959640e0953e2f9adc07351a0c926b58654f9ebea94bc55a1e649b1dcdd86f2892d3757ba956eaeb7638c9ba890eae94fd2dd4cbd529eb78f31ac569941e2b4c907cb1463957af7b5871424e3681148cfc1bcb9df79a7cd33532cc65341eac1cac49e0fc6095386d72e6012aca6f5ec78a52ceb056f2bc1619e4cbbd7ea52eeb849053df6ad1878c564a558332e36e1e0ad588c6e9c3f0e460314c120148075028accbd5bd7a26b74be0b94199314cd7d269705cb17f598dc78801a0400d1573952f52f37affaaa52eeb9cae6ebe41bc55225702bb252a5220dfd3d10c70d824ccbe530eb47c5297e39ad0b (by decide +kernel))
    (s 98 (k 7 9 16 0xebe94add4a691d0b1acb38156b1d01aa042c6b156a03c558b8d7302a659f3b583d863b56a8ad63bb518c469d09655aa58909144b52e86ab735880b824cb821261dae4d2a82c26ef0a84ba1d8c078d26b249bf592740070bd5270b4412ad4bf4214100d8775d641ebc574e1cceb1da134c319733f577595619bac50b0c99d2f12e138499bad06a59ad24b0e825e05e14a82e10bdd2600ba5625a0b184dd3a111e2f0a4c8d70cdcb1cb3756fa9e1c1265073b4c946a0d3359aeef4d335912d79d64ab8ad32f5c56dc6c0be6d7a5934ad5782043c6b21fa890e680e68eccd59c6d43f94490f9a699667c31c8e70f6a85d735a10ed50f51b1ca1c1759ea8a424180e33ab49b2eb4026736ea8b85867a3e5524e5268bd1f15a0e26f0d541d274e75c2c3312deb8502e97c6d03a541709e5aa092b12c726df521cd07631192e9d0932e923bd69d0b4b8ac73079376225d389456193242c955317e8d950b3668a2362fd1866e90bd2c066a878d773596c19353b5d2c958fb516705c267ca8011e8fd225b56ca9436ea91387301b028bc568559138b341cd6d9d38a48e8584d13c2bebf1c5c2d084b17ad3a1696aa0ba04b0ae2b7cba58a0b95d531e8c1b6e9b6c7b3b995de861a983a312dab1cfa89617874c99f0f1b5150ba98e459bdda8f4c4643d5d3fac1096f5a2a244bb1a56991cbdf07054aa268515d244e2cd07e3 (by decide +kernel))
    (s 122 (k 7 9 14 0x5d7483fa083a35f2d366b97e012e58b6ac8f4b4c88e6365f3d946bd490f86aa0cf3520203baea3f4ccbf105d2d290f1445289c6b52bad9516ebe41b5ca305fd332d734a23f1a0e18bd12bdcfbad669964b6385a551c2f5ea78b382ed20066b9ec7bae12c8b0ef25165d6e5956881de8cbd1d295e0a3452e8bcedadfc5e847eea794db1a8e96c2a962cd078cf7048e55a2a96b943dd70ea56b906bada2a0fa7a0cb42d6bf4b9753a10b16685ecac7161dea35cb9e077351426a7a1ab82d72f49c01b45e2ba532fe146ca2cd06ea2dec1670b45ebc2ff4c263b85296e384b5675967c6630c95e8e12cd5075a97616b12d1629d48e2cf5576adea343a2e28b741e16a5ce4490a08b245d142deb18a1551de459993c24188f5227706a2770a343d8d122e546ba3bae907f422a8d0b5c953f3831f8bc146ca41f04fd342d0665873 (by decide +kernel))
    (k 7 9 15 0x1dbd7e1fcfa78602d0bcd285fc35709c3d0f3a5625de52f351387334a5e45c4ed35f897eeda213873726a395a8dd4221cd14ae2b24ce4cbd553d1546d5ca1cc929588d0b85aca527334a72f295fe794bb9933213c834f1dc9a7039a8c721dcaf6a8adeb419653235baa9e8416699ce08df5823acab4ca96e592aa9569989a57a945679a65de07a2f568aa44361b96498aea3170680d4efba755ae65a1635d274e24f340f79ba791a25e1634e52a093178d70cb33d19646b896aced4fbea532059572387db52ba9326928c6dd0bd9a501705d0c074a6972e9c1e6535cba13852a8585b638ab41866409715e28960e168ae17a734897437ad6b0cb56a5cff0e0cf0cef26b6eb53c4ddae0722e8b9f75d0d6b44d2a9a39a47b9a407e0e99a489c1315553188d151e6035a3af575686e91187b128dab4ae72c7dac8519e40e27a187382cd538b94a61df16ef856994d3ae7dc00f34582ed35389422695de4aa17bdb2e4d29c30e6a341b0d53aab01afb5fe986a8e87498eec763e1416a56b93c80dc743319ab2d137e5ad8e253bcf072f794a6a341c23c53c2a32dc2f45500580e86b589763 (by decide +kernel)))))
    (s 100 (s 119 (k 7 8 12 0x3128ac44494c268f75eee91ee195a61cc56916859e6cf0506777dbbde810a767f2449e8c930bd6d9ba266c58a716885fabdf2ba544410bb2d3364c5e8b9243067c3c19278e99e38333543ecba3e06f258fe0d5d5365c70e68590c6bac9138fd9acb132240c56c063d2b9e6031ec321a29ad227c774be78be808c5f021d966ac30033b19a82448b448c5fcf92e078942e43b53073626f9ff5c96e993dc64b5795e0a678908645e8c173c1c198b3 (by decide +kernel))
    (s 98 (k 7 8 13 0xf340e0ad581fea07c743578305d3d4365ab8be15f3a1c80980c4b3523d043ec86b258199318ab9e2a34d4ecb476acd48665cb55a180e0b94a9da946ad7ccf0c52432572d16d0c0625aaf02521b901c6acbb1da74fb2b3ea7d60050291ed590f172816302c29c28a8ae9051ab02c8f0bc72c853511e480bc1fac2e9c5589c28569784c530e86f5a30792c14fb85fd7fac564a7dc89ab218972953a28935763f1e249bc06bf33e1aa0bc74f052391e0a47f1b57a3f5c4b56258b3 (by decide +kernel))
    (k 7 9 14 0x53e74271d548f191a43e5b9e33e312f7219120e02a2d52e1cc2beaeb30755ba371e260f19801cc198b3870e341481a0447e5c1f8e720ba5ca9917815c242f0571c16aa141ae4318adc68e32e980e7d0d2f1700160cc5998e4b3555aac380de733976739fae8eb37e9cfc3446a3397c9fe1c703852aa3a9dd395dc39f29608a93faa1da4e8754b8381e976976f0b7eba386656e0e0605a38e0fd6c07a7143e183331a2d13e4bd1e97321cc5982e78303351292e0d2f0c544b7678434d46cb473a0d1ab35a39aca57e191315b5962d810c724a1cdcb7cc118b8edcbe4b5591ee5405fc70e7596a2502226aa558974301c2aa44e039227ef0ae38150ef301568723552551da459c8d15f66c955227f5d0c4b8cc971605f69118737182d2b96a7878f88118d940aabc78e1cf176bb2c936551897430596a949811cfa581a26f8cbbcc69431660ce0bb1d2d7c832102fa029f815e1a10981647840bc2835ef9271e8f10ae0785c68c0b81be71503831098a81e45dea192dc7c3c1d2d15b948785357e933c34264386482ba640e84dcb1adf207a5067eae3cc966941990fc6291521fad53d6f946fa701a1312c524dd880f128454d6e036eaa15b8c1844f875963d81e7805307aa359a912298706643d54ef591a748871b1e94cf20788d83c69c316c35505c66a0cf06e5d8ecb (by decide +kernel))))
    (s 118 (s 119 (k 7 8 13 0x69b502c8e1364f0b58bd1102af8f83d5906731a658d78a9f740aa791ccb41829d5d1a49885871ae1be54fa5bbcaf7ca96458a6d4af22f462cc97122dcab3cc28511e578b332dd32dcc61c592302d11a55518a6deab16649d0a7a520a59ed0a2bc8f5216665a32341ad69993f1df384a7e81678cdf4b75c2481960991a0c39a668f94ca68b3005a2513f790c1bbc17af94f8c029e8e1d2fca4029e387d33c1a418b991f385a40abe184d0afc7250afa34ccb730b581783d5e06b58f74d67868590c53f7a12678604b5f2bde947cb0d8faca17358d7aab97be6b31a87965eb21a666f1ad07659acd15f7975a2c930798402de6b52dd78f3565833 (by decide +kernel))
    (k 7 9 17 0x16454078a77c8c5f1b563b7cee31c8335cdd39e69f521e3350e60c7ad070a2788d03e2f256ac26c5e2c36e8447a0e14eb2af52a5acd2526f9405e291e8332c9681e24d78d2091924c98fa903d0093335207b0e466994e93ca03e5225e1cab750e5668627a9603f55390aa43c259fbe13acab5274ba90e4625bd6b582a460e7a92e44b24adfd42356fdc89715d2b9e0cf06b963b9e0358ee095cf52c4b99a24392a225170e125c6054092f504b226693145e8f969b952a4968f36684059a81096b5e0f5626a1e1df87cab5a65cb1ac07eb390670cd754cee5ad0d7b9c522527a18e832c8d0069376261c2e34eb58312deb25b8725b8052035cf61857d5aa688c6e42f12e2bacd37603972c5214c060fedfbd29b1f150d1e1df8f1c448734b42c6ba58bd550b5dac7b64ab45b179172af91aed48b42d49f06cc568d0643b2e1307913d6bacb1eeb59ae79289f439dab790c72d5d81d60d006e2deeb2af12be7692ad3750140ab5ac94399968870198a174a87b04c8d775a2fddab10e7836020de6e344342ccb43baba87324c1e80198b36c82a85ad33097398cb2835ac2e72d501b279ea7198d68eb12d4bc56cc50ab9ee3554bbcbd6c312c11263850e62bac80f162f5c9842d06435dbc12bfdfcaf785018b9c26eb4eb85939da94d8316e933a9457abf45bd43a73248171697cbc342c6bb2e6b (by decide +kernel)))
    (s 99 (s 119 (k 7 8 13 0x16686db2e481f871a16013a2c16d961ec7a489e2f875e2b2e8be1acd53d66d8d3380060358eeb542cc8b14f8f57d2bdfd395817f5ae41d3c085bd8f93607980f004f9295f9295d8b06cb0685c32192426b032df24782e316f9926fa4648352c96958b90c1daad723bab13925c9022d55c62cec60f1f940bc3be54f208329a4733e1ec7e3819ad62420223eaa10345e743c8683d5752bd0be4a7763d0a8b4a0d61b48e7dccfacd2d64cb30c9418d75992e94f6a0c8b2ae96ef8245c2c12499557a5c24835e49aad8b11b552ac4c9c2d153bdd7ace9696b8bc62d49c041a962ce6b (by decide +kernel))
    (s 122 (k 7 9 15 0x39295f9295d8b050e216e9ac9570af41c1182bc800bd7e3a1a8d06060591c15f355d2f9c99c5eb942f924de0b929ced6c929b1f79a2e4c8aef22733d0bf2e96cfa3d727b7859694d06e6653e7818355d138ae57097259c2ccb41b47888af1a164341a2f40a878513893b28adb3437545a1a9f4b17a2d0fc634d5274a7baf5f550a24c4659b2fcb6563d0817ef428ac36f9d781b7cf03d5f3bd743218975923bd26449d2d96994c95622cb86492bc459016c96526717ae79549399ad9e94d8bb5b552cd6ef54a91962342d0635aa88e4b8e95cbe2a73e9be7a70921c726234513a71c6a3c40070491c3c0aa83865b2f002aa350e62505d2b17704072a5924ab4406634584870e102db3004b12743b1926055e1c9ccadd6190278ad52922eefaac49f38b859ed2beeb0532c39c1688666b8aa9f60e9f6dbbd8855e978b600b0505326756712cc788832950e66dc9375dde58eabac92595ab950e66cd95af0e31649aaf59fa7192111b7622ad49ae712e5d9e0683ac91ce826d64ab32dd2335e9a506690d4bacaa5a90623750e09fcf2a520cc021d8c498b3 (by decide +kernel))
    (s 125 (s 127 (k 7 8 15 0x11e3aad561c59a0781046a31470ed74f02aaf110b916124af7664a57a93d2c545b81695daa90afd3f80735546f01285682a5613f1e1629e4067589705d25d2a3c60b25748cfc9b32583f309a75cd30cb27eb9c813b4b892819d3448d00293e8ab4dbf7cd7609b48783d2c068291e498aa8dd6e9309f39790febe1928552407821d260b35502ae207258172b7098b952a52f62e0355aa72cd5128ce569920725b270ffbc09c70a6b832af18966305d297a8c944f05e1e2a8e9711c1f296add20a4331f0f322c46e1349406d5a282c966324e5256059e6cb951e40679cbde9808cf2078872f1c244bd1d63cd93a5c8997830392e52c1f6e57feed9aa78b6067cfc625893 (by decide +kernel))
    (k 7 9 16 0x4381fccd1703db3b9b7b72b65aa32e37ef76563dba6353eef08ae0cc9f101e4a1b7061b4598976aa755b3f06e9d2e334d805e1c89f0e95544b8f3757aeea24c8b748138cd4ce83c79933ba91fe02b02c4d56c4c9557074b978b322703e4f0021c8e409c061839933cf3998198da9820a67faf87c9e48139251a51b2f5e403181779a2e6bf5d2ba489c52cbc5e165f789312f0653756ff3a220d367935a8c30c99e51b2875f2f33a2449fd63b4ce8a0424c4497e5f395f8c09d67eaa808368961b507241b466b0419160810a44b8964a83f1c0c5990e72671cd2e700b01a036af5270106aaa5d5409d9609ed022333c9e4a3607a578c0c499e73b86d03ecf02ee4dd44bba817547b409658d3266c3a55561b833f4d1ee178e473fcd8e05e2a5e2423126a339b755790e00b45feba690da605cad5ef9981b812dd20d56243924d109804f80176582278e47bc901624f062aa44be9225e11d1ed0e555d788291c9355e960a47aa12ef25474f3746c735660c0b319cd22e554a4580d22e450341ba9930bfb85fd340bc90177993dd43990dd23982026231262cdcb (by decide +kernel)))
    (k 7 9 13 0x2d3c0158e0b15bd6b9238d49687148a58bfa23cad5297fa72ed4698f4af6b83e1d964bc9e4b0c4bb5b2e4816cb64835cf644787ead962590d96cb8f0909202c4b0699e391e063431ac49da6cf1cda5064ae7d96f5b270117a125b8c1412add4468b59527f4e7864ca0fa1dad1c13bc1d3ccb52c3257864eba96e5ae4c88b44872d4a7f3b43984fa9a2e5e8038f4ca84643b4d032c6808e4b1262cc76ed79251c4f2cf0d5638e62b81a0c14b22b68fc48b16707418e68a2f1cd0c8e39aae0a27d178374de7040c5998e4b35c38ad4aec7c52a82d9aac4be18321d9699cc913c3f1c73871cbd6b348925c0cd6084f4516639164970b5809ef5d0e179387068799a6333090be18282d0cce7dc56c0d2c0b352cc0d06ab45f0e8981f5c29ac0d03160a29e1a1689b1dcdcc9bb798f4ca10d4e1515d9a27eb44bd70cb3033e74312d14c03f58a64895172b11813055bc14a48f41c0d149b1f703d555679c10974316643127e3 (by decide +kernel)))))
    (s 119 (s 95 (k 7 9 17 0x6aeaa5374a0d1ee14e68a6d77a201a174926e47cd0576398d0aec78ad1413a7fd78a4a22f549bb1e6b15ac029a160591dd6c729479d28134c85112f942debebe5f381321d2512e3eb51a4bd46a5deeeb34c92924cc9f7904ff7469f3fd6f5c2135838c1f1853d1925eaa6a1fca07925bca764b649e934cee74785d8dd212d93a1516690a68d8be5e5be6f4835aba510b1db5901f80a643e1cae921e0b7851689027043c36801dbe30a643dcc5e4b6baac4dc614f464926fb94af1794799e7168b01c9216b58178306116f9131699cc99ea98b94e002c09e2c97c516ddfe22e1ea8adca0e2164314fde846b5d383850be192da3c821e05ad60d12518f2da146499ea9eb63d866ac0d74aeb0e217358d6d98ad503be48b42f57142f86592562f46b9a6e9c9ee99d2d96d728ad438a5933d52631defb526f15d67890bf2db315cb4d78f62d0b21b658fe5a49e262d0b1ae6b41ce5389461aa0702d1428c7924298341baa94c89f0cd6f214966a40b7e8c7aa95f72c4c325b830264335bb961e035b83867926ec7c005ad763 (by decide +kernel))
    (s 91 (k 7 8 13 0xd20d1e3c0ae0b35f8cd24a67da893c64582d0a65926ec733c17c7358164725ba733fa8939c99f39a9b1c3e723c713efe43cf94072455cab17a229b45dd2b4c2c87e3e19a733e3863823589a32065c2c74dac5f4e43c624f14cf5ac0bc198d2bd48157275d295f4aa5dd6b5e2a78933c891724364daf9e635c8939ad8b259bed56b12016499bc794580afc647c31adf28dde6447ad789b501a0debea94b9acc6b6d5accfa583d2c94d7e3f2d724782a53599fca0ad38a9bfc643e55be966bbbcafc56065dadd2df34a58d683 (by decide +kernel))
    (k 7 9 17 0x6b7ef508f0ecf6ad574b9ba2491e57997891f63d2c9247d9f862cf1641330ef923d56e5e2b5791f82ebc48f32cab902cf47992bce6e1caf1af122a47cde64caf167a9c5c1d2b1e17eaab152e6ccab23c5999649a2f009257fd78744c093c59c8d96c2a34af4a792677951b0d86ab2e829831da5460192ef2579cdd2cad1486458b3b181689f6f02a993a414a799f6099b1d73b933e4796422bb591745903e833e47976af353bdd6737ca4635de4cb991cdbae41240bb1a8cf6d9ed446a9e048ec4962a9de88af5250235815f55ddeb9a541a8b6b9829336655997cb49314c926505d8c8ba523caf35a5791e65daa375a97358b34192d33ce459e9f73e00b91f47ac168923e831e292d2a1ac58491e0203445845d8d6b02cb2f7acd82c928f9e079182e7f221e3d1a28346b41a478b3bbc9249538b00bb1ad6834ad1b3be4948f5563b515d233f094b9aef2a99ad4f71a2578ad8e4b167b9c398d25e9d0af92dc0b3d19251bcdeb922ea982c99b1f72a7cde6374796422bbcdaf09ac54d3e5e8d169b81e68d3e58d1cd847b857635ad4609b38264bf571924269976b74736efd660358fd7952935a52e6b166830e7ca05e002d9ac1691df33598fd344e9b3a27c6434add2678a7ef24d53848990b1ad60ab9257a66086b567c4e97265ced7ae608f24456316705e3e7d5638292d62643cf8302ed459e8c128b35b1f5458c99bf0bacf5e3537dd6a5de4841d56ef538b16bb1be54f63c1f44254f63cd7e341893 (by decide +kernel))))
    (s 98 (s 120 (k 7 9 14 0xf56bd32c70607178503a408536af72c7ca4ac0b052f7bc14bd0b048e97d969984e9c2b6ae1c2a55274f29a19560b1785027ddab072f4ac860b14152581783bcc9e0782c9ea3473517c25efd553987bf46d99ad862bd5076593f470a279afcba4ca49982c5b1c1653074aa27899a1af244ce2b2ccde8590d07194be33343453c67ef31a74e3234dab8563c0a8e95c1749b2fb2a016698683b1c2e1cb217bde2b847bc57580492d89c0c9494a855eb92c18a64f94bac56f5a73a495114912e12c9eb627a3053015d782e9fea15c561344ed93ef831a7502c56d5eab1c149bc5683060912f5f5b25af3004dd2c4f7a8d7aef423b1a3c22f469590d164bba48e0af59f7eafd62b0bc26e9760f7d8a20ac13df60164b3ad466b043b581f7ebe28868b479847ac12bc79636ac558f078ed5543e09868a7931e564351a6702cbec68c974586c41933e821bd695d0c1058ac16890982923ad464ddca1f7305922f5709e3628ec28996756050f0b6ad1302b58f6ac962a06839ac4b948291e2b6bcf247a095fa68f196acd5af1a6ab2921d8a3a5705c2aaa57892ae52d7ccdc3e2b25ca4ac86a9560d78a108be4bd18cd6bf18ad148e89b1d1d2b12e54dbb12522a34e8c5917e1aaa2c510e068b144723c151e2cc497a3418b3 (by decide +kernel))
    (s 121 (k 7 8 13 0x3946a6bd2e932c8bb5b063b5b0b59e44f798e65e05ec69592d053acc95264d5ee6d66b6bc699875cfa0b587a24eb4ae0b4db0435c943915d2628eb2bcc6e266987298a2accbdc9a90f7335e397a5623d1d66488b4e2348f5ad54b2439acc6e12965b4880373334d4d2868c9a2e9e6b0b11d648e0420d5cf9a21ab146ae741a113a26ab5888f6d08b829173a3f331a6accf578113e660ae7cd4733260aaab5cd2290f0bb1a0dd4b29475e3996a00d6ae64d064ba72a3c90d2b11829de335ab01b0156899931a2e9b4c9b5339a74d06881773d95ca8695d8c4b (by decide +kernel))
    (s 122 (k 7 8 14 0x159d203b55ab1c9604564a032533dab02d94c8925798f156bd5440bc3d97868583a7aac56f9026c98d8b3560f9bacf227e387342ecb1af3207f52aa1e4301b29a2f15b12658f098af0b52c1257a92ab9e45837af9efaa64d4b7a61c2438aa55a33dcc8a58d775c2439ab2a1df0bf2e56cb9b754f1f25aa43990cb24bf8db1cfaa54398d6238758a48be10eec5a375c8779263f321dd0be2d3263b2d068ad1e5d2c465b572954dd191d068d5b2b2a8eb294eb2c3bcef0aa860382f552b82c36cb1e35d968986b2e8b08dac7a8119b3e4b1e5400d08c39a0ec7aa081456c942d32034c3f4360980d0e6c3f531022b2c8650b01e97e97492f5604593c80c4675a8de6fd29e7911e1e79b1b57c926ec4c7500344f6515a0c4b (by decide +kernel))
    (k 7 9 16 0x215dbc90182c5e15dab57b902e5902fa3b3d2b02fd52acf65b2e1c267dab0f111fa81d3247d095d9605e0f156f654acd46bf2c533521a168943c8f658d78b64f4995bd4b0495e014996c9eb618262f529da3c1180da3c5479a97e1a2cb219a91e02e6e96b1ad065923fad0758bc878a96eb1791c4785fa81c06a0ecb12e527dc463296aec286037491c8b851ab4d00198c93002fc4b562b599f5879ed73eeb51ad73b536f93c5b95a6d63c99a6d95b40699cd31b9f7581774a9f73b36eb026e7a2686e946eb5ac79a5753601de642a34d4f1b48f404f8ad0d08b6ad94096b810aca57acb0dcb74885cc976a1062dd215c3b5460512b5605d0c06e91eee7ba542d633d52ecb1605434ae0baca912a039ea95ad170f266c7ec87249cf6572b5a43e1e6606c5aaade45ef2c0797902cd446e5b2ad6162aaaa4c56a5e3dc2fb485e05ad775a8d07594ae8b0d5706881d2bc2e0f870015d428898b610a57df8321baa5763c150f7903d2b0543b16c3a4e0dd40f102b60070eb51b964b6903a573bd46e9c1ad60346877a9da8323fa0f450ad544117b4870eb5192d17c26ac06235173c09aaa2e16d902823ac79a574312d540e94ebc37522f0443754e6a529031e94c7239526ab49266c404d8781cbb2ec769b3ed2a7d3ecac69903d9f8789a210fb3c6bb1c3a4b9e644b178512a5765928aa5596091ccfb21003c1f263207118d68f65cfbbd4e94d46b900b981a25ee7ca40ba5ee793324a5ee7a8d870d7772328479e0ec605853 (by decide +kernel)))))
    (s 95 (s 120 (k 7 7 12 0x3b7280f23fa850edca23e292d31e9deb4ac1d3b8e96942bb571f0e92c5f288e5992c0bc1a0d21b993fc8869f19ae2ba5139678f3221cde85a0c564f2ccd60345503862cc62b1482ab9025d25c31e6a430763 (by decide +kernel))
    (s 122 (k 7 8 13 0x4259d5d3e1266c302c8e9933e249bde58bfca16a5bd26d2abcbd3f3e0c7eadadb6ed709a16b99233d735592c55aa161cc99f96d926ec76201a62b24de4b8ac14daa4d3fcb8716c9e065a16434182e77bfcf05ce9cd8f65a7401a83157503a33f2eb280eb90e2b75526846eea8de89faa0c5224385f55ad2280d51a159132a0e64cd731dc8be250ef5b16c312f13a7aed11bc35dbc129fd6eb7fa9947924282384f938cb6fd0653be95d694df3d5f1205d99851e986c58345d76fd6058941c56ebf5aa5bf43a739573d28738ef4a6ce5507e5926af75b598e6ca54a4f554ba0f8ba5e3ee8c7a5eadf146b1f590a69cf579629a53e1a1635ce7825745f3ef2a5bad7adceb973a732487068141da817317952dc694d8b551cd5e83752673902f3931b644b62d8763 (by decide +kernel))
    (k 7 9 16 0x2669b9371a2281f4b049378bc2bdc85e995ad2b03ed614ac12090ac0fc32ca5495e4821eb7e90242bf53cad69580c0bc1b670f4a17c57ebf474b780c4b4c8d73db8a14f7e8d872b0b1e54c8afabe2bb5abd0b5274a87f0c72c7dca5f15e8c86837543f8f93d76e9f17be78216434cf1df29487816b58d66a9449c64f1ae18ed155e625a537573f1724bd39a6d4a7522fc33c8ed5e7d6a352901131da1c4a82c8609aa0c697295b9694d8bc5555549aa81372d556ba49e40b404cc720423b2d65a631272d8b619a80d03dcb24bd2d69b40fe045c11c813578ee44c878f1ef205de74b90249b00b7489615925eb4b5ac06093cb17aa05c92b581695e0ec6d99206c6293a63ece05ea99c4b34bdf258709be5631cf9e997a9263c56480bc1a0d4a60b1913e184dc38e7cffce26559e7832265913fcf7cd8e63c0b07259a58b913578683542fbc98ef21cc4b7af47eb1789ec71da1c05d439897e59edd0c78a43c21df54c625bd62a978175cc168210e0968a5354839fae09aafd604562ec581331d8dcb71a6426c5f4942e52e7d248b6181647352502dcfa491759a6e0813150e68e46adeeb48696090adc70c92e31d0b47cc4016039c80bee0e97a7e503fab8f86f5e0d33278a7879972eb265f3bb94921eb596546af70e216431af72078205d2f62f12081723aa9d2d60305cf03c0bad25783b1853 (by decide +kernel))))
    (s 92 (s 122 (k 7 8 13 0x22d2005e18275627aaea5068a81cf1a166c7bac7217a650f4dc0b07abacc951e63324590e1740b784c909675c2e250b60091197723542d00d7a923ccbb94110d8a68e5247a81523eab418b3bacabd48b1571419f3d481e134014d22d065348f166c3d4c2ddf1434478b3648d01db685657e130d916832accbacf5e2df730192bb439a8df6b1e13158b30b59aa1e6d531c690bbac2696407998bc584599683dda57c1317e70b47c2e5317a290a1c24599d625a960a3473d4ed4351901d292d1a63fda3ba68fa5a801929d71a5a80dab82e94813763d2b1d543845e0856eb4a6a3a9b8a6dccaa88b16683458f5903d0c66b5e805989763 (by decide +kernel))
    (k 7 9 16 0x167b287a8d1ef4309a8755b0d9b7551e7158e4eb2ac72a592937ca03e5317a0ccb7533cfbea505de64c38c8de55a26b4819e85a1c3225a96035c93715aa51b1ed62b439654a13ac4b7acb26b6d48687553a12e2f4c8f74ca1e2b1acabecc521c3225a97259a78f291a923490c0b0a63953d0250e554960b4bd14eb2ad49cb457ca0f73a36219ec7b51ae3963daa0e2b2ad488b7544c156746aaaa6cd420d128873d3d67af8a12ceb39ae504e9350af47a923d420eeb44c14262b47a952e6dc8f4199655aa74e24346b5982d463946c9a2cce4b917e1ca55a0e47258b325aac91a2c36e08b20775e29f7221531e2c97bca0dbac28458d351ca45288f3447be03a63422dabbcdd2270e6b8b959871db436afeb74910861c86ed08bfd5d50cd98ed1ee94bcb0ef375f5435180d96a57fbe86e2b97894e6a31add24b5430f17ef2674a57ded8a193c2cac14459242ae53836a94817502c22eeb4ae26a52aad215c69ca4fbbe4eb44e83422dab15ac1564bfd5a81e3fb74e961374bef6ae86a9fbc28a301e2709d2143ae96ebd3c92b370b02d2b82f1c3c68ab544099b1c9357927f807926ab61c2d4eed9a4dd66a1cc2b41b7781649aac79dade3bf766e4a47fb3dd4227058b67fea3b7bad29a8e9548954bedd48236a8e8342bd2b72cf6c976fddae49addaa917ba8a72982c8b16683c5cae2b55c781de4c82a75c81a6a7949f7051a116d5d284d73cc9c853da5a854a5c8859a0db38755f6f4315f6f473ae157bbe408c3560d17482bb3839aba1fd6aa8094898ad40e5928150ccbc642f15a1c4a675ba40a46a30189763 (by decide +kernel)))
    (s 96 (k 7 9 15 0x2b0993a8dc0b759a6951e2e4c7da5460367b9001a15ded0208e8603b4db754b95f434ae333dd2bc66e8c82b10e383ec6ca2dc92271bd0b153ef4401c09c15cf6312cd540de879969913e730971759edebdc1962ce94af16ea2369509c926543019244fc771d8e0b9af1516392a932bdcb4da3c11278931f089c8bb928f86d9d55163f48072f32f5a3719a5cb564e8957097023e1ce44fa3b4e354e7da5a98d1c70ec62ccb2474cb1e56485ba646b2aeeb4ce2fcc672a4d0b61cac9e00ab32f7317eabf7d49562cd3377eb391b4b242adf9899e85a9352d66b0d9a639f3c592461afcc0680d5124df864e17e19644f52c7c50b352398add9e82aed58fd4a8d36cad227742cf876a42d46bc4926435bb3d4f0d0b11b25cf3913d1732196a9979270b644ee37e644cd68b2163bb3a5638b1499562aa739a17a9c468b8c921790167c3b1cd683 (by decide +kernel))
    (s 94 (k 7 8 12 0x1668ad13d2bfd78a2df0b148aeb948b736f5457a9354fd6e5ce42f6202d3ae13457c634cab5501c2741cf89044c8bae5693a63415a6c01956ece13bd54540e259131cb571a764d8032ad49a2f934b16a58ad0a15af403552055897f5d0d125df6014f38d6ae9c76e1e97efd055d0fce25ba63251bcbc32a34698315a1dd679f14771ba695cb5585c2e16eb62f54e9f1d0e0b59a03c11cf2bddc3974a742bd525403721da04718a5d2342afc74312ec6637cb1e2bceb35468d157639cde498c705476359a27c97a594d5f24cabb3a9372e7209172cb1cabf3aad0bc8b7af4683 (by decide +kernel))
    (s 93 (k 7 9 15 0x272d554270569a046adb355d1c596315055196dfac5eba3b57e347ce1947c70305ae2478c9c0f7972719a54688a80dd2046b85ce82b718642f73c0c76ba42b0c956cbf4036acf6a8c500d5aab8e474334b51a48bb938c59d8e66d1fcf0901473ac945877a8e33856725a075b8d569ed8a29677ce6c7190bd478e060368eca85e1fea61febd668133ad1421562f8ab3b143f1b5735c166954e1c8f478a14864fbe1e87d7c5057aba7849550dab1562e19c39f7a1b8fc60b4240b017a6c13053268c89b8d1316457098a0afc725c8da3c6468d5e2c4c5d7895d81a91744fde43c1e2e00a74b1702357430180d6c853166acb5eb0703d5461d0a8161c522cf87998191374af20bfe60e04dcb44fd7f63ed62f86c0e1528f9327235882b466a364b917f285e80595fd74371d8cf2d971d5a64e8ab874f0a74b8dd34de530543cfeae3243c2e12e71eff71d2e781d79f33ad4b19a346bc76d1c07137ef3c85604e3b182a1e9923c5709a382c5615ca632f5d59e74456d5f8e6b31b2c5e6971f642f621083a2c7462bd1f8def9cde78e0354117e396d81c8c5982c5e6ba31303167e392f12d416f89131cef1cd2ba6d4ae45d474a45254b97b533a3822faacad4ce843167c31502aaa592227044d469d05b90e060b4bc3130362f154bd5f4b00c9a8c1e3e26062cdcbb190d0522e47b8e45ef459c2d4f54b5e4aa5f949fb8452664eab11d280dabdb357b16c3a5a5326a305aa1db44f26d5e64c59d8e160f7a26ec4c705aa5180da5a27891f5501a899d2a8e2bf1cd683 (by decide +kernel))
    (k 7 8 14 0x85707360efb48e0b15996e017c68792c569b2520463b566792b5f0581e4724d509e563b81ecbf5f0b8665eaf0318d67b5784dcdbb523e7fe46b2155b2b5e630bc495ea4a92e29ec304d6ab1aeebc552c4a9780a7b0c13db9cd6901970fba7c4d5e5964af525484de2766a49ef6b78899b0cb2004643fc92c5156a5db5e8a5d73c5e203118d665a0d76f014f61bc04fe5a0da3c4357056bf56f933c945643f1a0e6b (by decide +kernel))))))))))))))))))
    (s 112 (s 103 (s 101 (s 117 (k 7 7 12 0x19983c65c3ed6afd68f609479e35afd56f0e6aa14885e416b0e71603ccb8a2c5523bf1bacc91458583ceb61d071630198e170d50b86a0af95401f8b64c958818a95f55ce51681fbbdb7d0d5d54012e54af15d38900c3988c72b48e280dcb844a10e623158be12578801d0eb235a13 (by decide +kernel))
    (s 118 (k 7 7 12 0xc58cc330bc55ef86ea38482d64bd64b4301aad0100c22e5ccb4619c57a315b004f888f5f2ca5572deb1a32c5789eff1a0d96f227310c01e299e27229a8ac4681d010df34312cc68dec7bbcc695688d4a44a86658cdca4af0bd743c6b592dde39039646a0f3588c72898e19873 (by decide +kernel))
    (k 7 9 17 0x18ba75bc39e37d56b0e716b90a15526acef556bccbf58eed4150ccc6078587962d570b004b843988c66da7abf1ba03bad2e61895c87168b04a6029a9425c1d93ef1754a6294a666dd44f1ce8f07784fd7a8731dfeb75d015d5ed7295c32a0f6dd1ab5a6190a6a61c1709d385425aba198c0759038d52c355a039857597dacb70b5083e2d52656b2474ff3d5da8d70311d8e94390b0a8395b55fad50730ac4f695af6af7f9767a2d1b8433cfb8642f52dd295c2ac60331b8e17d5a907f94479ad63351f3c2b40e90a5af8b03c2ead9aac2b878b11f8d16c5e3439153180f13382ad70e8748df15c0105ad8775866eb537790d10bc82d62554a582a2f5c2b2db17c1cb988d720923ced26512e8e9b56cad406c7f9c66f0474d060bd75c90c068b54d941f6568c16b1aec6eaea24d58ad56ea8b406b5f8f11a5551a2b111c09ab2caaf12a98c07a3ccc5f88100c4b86645c66c01cf2a2cfe0cbfa70b41e367438940e330952dd6cbb86cf5f85d8d140fa971ea15d0ceb61ba9e2c9406cf70a82c077598e5680a95291d60a4df524a9933a11bac6689ba8d3832675634656c20fc75592ddf0995e1473adf237dd6559cd8eef40754a8d112dd6c5e0aedc80d6892600eeb52c10bd475e0a801a07544c5d635d8d17aa0ea4a03b1f8d6b09b475a6da6a15c1e0304f5f85a9fa94602dea5dd74b4a15f13ad5645e3503118217b2d0018d03d7b8ec61ce6b (by decide +kernel))))
    (s 122 (k 7 9 15 0x135952faf39bc46c0a53d6f4db77a9e203980c160facddf3b52865a16193ee6795466336bb0c995f339aedd39a96b5833046b85f2a67a1e0cc0b05b241364ee395b14b2e8954ad38af1bd71364f278537cd92aa9444a647eba782d93aaf1bd74beba7cd313ca5eb0a6c3048240010cdaee6a63e2e9653c5c006713538f3469b0f66ad38f5a950665599713636f1e4ced78623dcee6fbab3dcf17b956e2349bf17098a62d69ca851b25606b5c8c8683b502284254dd07383c934a14e3cab4ca660b52d6b957bd090691e55eb426c873319cd93b644616347065d72039c16c5e673215c9cd305a3273181729d2312ab582529551b78f3165d40ad56559971b74a055420c32c46a342955db234267160a387ab2558bb26c0a96988d80a16b91a0c6bf59af14c3d0f391a6f99db548361dcd3e0738ec29469a973904f1c198d7a194d33cc32c822f6a2013238ad060ab7d2dd026e57b2f55036500759960cc8625a28c17090bd42e5c7c39c989cc1608235ae5c6c5c8e13a273559e4c97585a7c2c5cab9f8705ce58f24f0cc61cc46c10dfea15a8d4e1292a60b15d182a8f4b0cbad31f5e17a2a9ef4a319a6c4ae8ad315a180f86b5836ba581d43812f1401e446e5cd6970af3c98e3c874a080f16e10d757b8e72a67ecd8a48c682378f91022be172b8c0c09ca95e014705ca7a8045156c26c9d530deb956389e76d531deb65b5cd2e3429ab494d86e8619578bc7df168c08614d0763 (by decide +kernel))
    (s 125 (s 92 (k 7 7 13 0x212a2164b1c952a6c9ed5caa825aa719bc58f321b25a0e122454538e5ab21b535152615a0cb9c8d1d1a48e82a7ea358b83cec93354dd30e70ff3ea65f0879a0e52579aa5321c5a2196a51c32a0918c06b9ccf1f1e3891d36ac9429d6e938e2494c724301cac12845b305e9635a28f16399281a0c8b (by decide +kernel))
    (k 7 9 15 0xf6f0d5ba303b25c7004f1380d92b4c3303d5373d4ea673a3fc8851e17535a86997cf5271b16135ce25c8c1616140f434b6e6b96ef55ca7a86b32e33da5ddb26dd594047396a6e6c5c2b82ee9b4a8470adcca9c8d72a0cbdd1ac3315e2c0f3935ebe1ba30ce2c06230e7058ad0bf32e247f9001cfd6d2072251c33842f6a9cce4b9b7247087385d4916e7d1bdb9b9f569693a73cc301c3362e72454ae7d550030e64354ed5eb3dfea542bf551ccd964a856d580d185ab22e19ead500d4af82540e15e6489ab866dcf8759858665dc078d6e654f54bbf3cfacc9df81cf01c89abccb24b9b25e894fbc06e312cc6537c8f357d28cd0265374614dcb92157bdc72932fc7caa9330bb4cb2bce690d3ae430a497aa5dfec9b18b15e94615ca511e7252951e30a65ce46f9d1996ad10bd14a6438b252edd793f63bc2b9ec87ab44c20acc60345be78085ab3db55e35df8233e1ae4b3eceab93b5ae785daf65cbdad732ac09e2e139e51f17f9eda8f9ef4e12cdfc8b9856234b6bd7abd32e7966590d6ae7492e068a9764a972aff254a70ad17c916bbf1665a6d3eec97a725c8c46ab5ebb102f01c78e4b8bcfca8ae056034dbab24b81aad54c719b90dcfb558cd0a66322c86ded706ce72c59ad81b97a1a6de8695fc5c294a1a0079b8abdc7335ae2726ccd6c0ea85789fb88d8185826caa80acf69c294cc88dc1ad1e71cd99ca5a9994a643403172aac81d5417d98dbd40046e1eba522726495e94e55cf22619a4e8343ced695cbd70ab92118536e683 (by decide +kernel)))
    (k 7 9 15 0x1928464804207364b9e0044c94270cf842b8c3c30dc6b02c26b2446e764901a33c73e78d19e23426a95035c08442a17478bf2fc7a97dad5be46f35a41c781a7c5ea4c6e7bada15ed24761095684ccfada144279ff94210c46cbe78d03e7d1e21b814e5387a80be52a0cbc531a1391829a72b004b497e9c478684fd74fb25530ed68d79513a1009dac851f97e305ac081a728101be4a6a7322c6b73dbd683d4ea813576bc6913148ca96e393c2c9d0b2a75b4523405fe7568b4589b995393c295742e17071e1700d016c9a3e52dcdaf1a2a70ccd2e79af34b8c4b31b282add8829b9f9e352773b2b77f3ccfb1bb9a6f85b306bab79dad9a6e4cf736daf94dc69f97230a60a6086c8c14c10d9190c123eab8301018d6e7b41c970b2b779d29e4783373ef2c8c2ba0f1225d2d1bca9ae4b6e1f6bf9a29f1953c8b05b83e182d05bc5a11066b6294bce85c4bc78f306a17d0fd5405fe38cf80bc82132a603458506627cee7b07c334857f5201433c96c8d09b9e84d42884c6bf8d06f5c0dc480f1383e382f28ab9ee468314b9fc4b152efa9cae4e2973f980195392d6b (by decide +kernel)))))
    (s 115 (s 102 (k 7 8 14 0xf5d49500ba56c81e1999ed25df49aa1b81ff3aa1581d530916d5ea81dc663d1d2f1ca90a4b0287e4a9c9e2ded2600c69a57858121645518f52021747221b491696d902d2b86705d8d541f5e18101c8b0a61e1414600d552bb546e840711824a07984670a95a2b1d0b719539ca550d366d9beed9aa6acf16285e1953cb850202e4ae18f31aab25898cd63c0986f50cc0763b2c15f24373a40362f1447bc07ad101f0c6f7c8558f55b3606b051bf4b3c85654e1b3e8e32072ae2c94a6d50ccf8e0c16235174b21a2b1e0358b80dcaf86cb58b8e0e941654c0635a16ca55f540f63b2e54010e38de2c43c19893 (by decide +kernel))
    (s 98 (s 117 (k 7 8 16 0x282f5056b9ebc41e55275a300681762cd9c27cec72077b1697aa59808a7c9056035c9970e75e2397ab948679119b33da6c604ac5c0d2c17684c620ac6b6ce5e08de0d8e1387d0c06d9058e03f1a56ca778df6098b039675407a59a9df02162c2b060ff3bd2a6c695e8e36d111c4e091e4b2cb30a690c0490d7cb088cb6d1e622b7ac66c9f088ec78c9f47e672b84bdf256047793e09c068ccf2797aec09fc226548725c0c46e5787bec728de536c7e00695a0d946f29b97ee58a8b103790d178f66eb44743c96eb43c3d0cbc67c757cb25e087a9825cc910d008c0685c251446bb7ebd3e3ab45b02336607f4cad824679981a0d16025625a2c242bf5308a2ba33075828cd080643594068483f50a824aecb (by decide +kernel))
    (s 100 (k 7 7 13 0x5512479592e53fde48078e9ec5e33dc069b7d23260340e15f0c6b257a7cf5e742e0f392257a1bc0763d4a50b319aa74aeca53cf35823bfab01d9c59a3c5f24762df20732fc31bc58858a7b2018febe781d8be163b2fb3e228534725b1faf8cdb8a593633ce9fc7a580dd2a305824ac4b (by decide +kernel))
    (s 99 (k 7 7 12 0x1417cbc027f814d0f06a806b751bdeba50599568943f8e034d6075dc06d1683a01350f5ae3a0f19aca782338084871ac17550699d3d894bc02cc86cb588cba656be3f2ca519ca50b418de39a1da89e83c6031482e50d0b10b05c706342c5ad33140a89e19500db2c862a406b15c5218b341bad972469f27062c12e4b (by decide +kernel))
    (s 93 (k 7 7 13 0x1488f38b0168b0abdcaadf66ab535e781158f8286b955a6786744f74c99355bf5c16c355b642b72b87e59a84d63ecbc1f8c07c9cbcdbad45fc9c00394c5e2c41c960a0a34ace971ee0a1c11f56a301a5dbafb21ee5b44683454af5593edf55a9af3a499f57492b46c365b201aa0899ad46fd5a0c0763 (by decide +kernel))
    (k 7 9 16 0x1f3290acf6c325d65470014af14699cf789a4ce46bb08696c5c8d260f21a18aa33dcc0ce6b16f90a28f8635ea6b2a34aa4d0d366b4e224f55246b01e970e235b168b52eb33037ae1d8d11ae8bd70a2264b1ad13a7a562ce19eeac7be13aaa007c39485f099480d2b15a59fa2029d351c254e0c900d8b15ad47a53f0ec6e131020761e9763149664b452ac62cf46f903a2907c91d8b45c4008c0691cb6a28d3a24552c072464f1920a7c31ad14292437a50b342e1f592f117fa80e1e1e0d9277a300f0a570b17ea07e1d8ecbb8ec042058ade8b2978ac04a7afc65911aa79542d98b5458533c987a0a30c16bbab78db7df8b35666025599c9019a59b804672b0335e3d9bad5e7280685c960c50f1e8f223f182ca56ff085e2f84ac2990df3c1f6a71464b50b957afd43368829a568910cdf94142d2969f2ad643e53008381b65f665404e26cf7074be175a656b9972a11c580d14479a2d04f56428b2dab4cad16857500debc5a1ab54590dcace680e4b1ac269b7c44fc5832403549f24846f1e23251e0801a33d48f7001788dc5e2f548b80c46092bd86e8d2e3cc29a8c5706fa9f30a613599d9e2c46cbc79009bc43ce4b8188d3cad3edbc5faad7ebc445fa893c43580d2bb1de426a1e34c162b238af1e990e6f5c6b352aa48d7592a1e7821853ecd8c269a42bd1f54d998828535664b6af65313e78a6429d17c5fac85ae4b16683 (by decide +kernel))))))
    (s 95 (k 7 9 14 0x4a40829b05492f33992ae75bed05b85b8d92d19b56e34ef5ad57cf0b697a7cf5ebcc0bb1c331ce938d01b26ce5471ce419a2d33fd2c922e54c064340496d5d507314032d0e6167b6af0270d9ca8035ab92c2b11aa83793f54060358e09c1c90960900d7d8d540e59455a61827072425be5b2d581ec675827d40f7ac1325e1e5324035ab03ad58c2b22cb34a848364d9def9271e65af01a84837145e38132c743fe5cf63fe7cb12dc639f22039c1f8c06b10e50113d512f2db2e18f021201a8372ec70a4ba5890afad8dc31ceb7c8931d19e2810b2a6037c8100e04997ca374203b0d06793afcb168c6392e0e484b85402b4557bb0f5409eb4003b191663aca1e8f0aeebe7714595ca237ac73178e4a8d5b8e571aacd1ba0e4b7593dc02f7b9cb98e648476391ee7c36428d9f1e0e17642c130c9487f9c480c0bce4c709377a86605d8df6d5fa05695e03f263026d96042d355c058c2b840bc263b3816833ca2d16aa6363c2812297730c3858a70be5b8e1408142902fc60764b97364328f1da234b9e56bb446aed7274588dc180deb9ca28d785d004cc00ec654d2b (by decide +kernel))
    (s 92 (k 7 8 13 0xa48fe553c9ff3272281c966a8076a8dd4b9ba8f72e49727001903917632481e4b506578280a907a2f1ee46fc0d3652458af8d06db60f40ab434c8131c18af078ca980f52737c11f83040f03953c495106f5bad5599bb3659a0cf9baa2e5cc0b00b2e709d3e3a0a9aa541802d52345083018a5e80f6ca0c8bb1a57ca1cd570eea35ba8b323e4f44d50e37f1639c38a81201ac8b4a01833 (by decide +kernel))
    (k 7 9 17 0x4254c4e1c68a805873d713871a2a0170cc120d75f04102f0b35ba363964e6a57040bb4aae1fa08b0ad86e32ca27140b980ad8643c60c5e4116c5256c56e3158a513889a1781108afc654d5235ca811a253c1e931698345cad12ea7bc130c6b4be151b9a8de8c55e38de85f160cd56a98f8903b1dc64a0722f194d21b959166d018d6cb4d947e5728a94d02e2b01953a4e5e4a5ddc62352f9147953959055c461cdeb41e2595cf039cc8d54ab81e818f126dcc4a4dbc8d0788d5775186a8588d322dc8be3c2691e882a659a91c47aa242dc8b8183359a6912e324901f281c6f16417a312ae8598e19c96c973c013ce44f23848b059105b0d66e134d988d22f54bb8f7112341ce4bb911ad0215a04d2450c926dab45b8c3ddaddbf128e3fac0663fc95ef37e846d002d8e037242469e1f09548d697a90395351e2b9f8b85a18e0312c2695e5b57b9772a72c59925ab156f43152ff403d2c86a2f4fef99aac0ae66d0638b34bd1ce55bd065a5df9cd1345fa24cc371b4301816c9a0e971a0580c4b318af37c1b5404e99f329a5cc104f9a8d3a3971536eac1665cdcb29aac72e2c7a2eee39582e61142b1fe8e5d9c125355cef2dce85c5a609245f3938212618a9172a1285ee5b8c07f97bc172c7239fe6c703c7294c0645a0d2bfc8902c89cc89cb92565cc441743706d50af967227320a6b825ae5dcb4acb9a2d151a2bf8b9023418730523c4b12d901b640eaa95e8cc608539e9797789a9782c7a4bd6e5aaa5e3580db267852b22e0b86763 (by decide +kernel))))))
    (s 102 (s 101 (k 7 9 17 0x3654fa0568972c857a7aa3acafa5c23a52d1d3a2897a0675595e0e801e2a94966586dcc80d1e2d56230588b2f7a8e96862aeb098eeb54e9d04a6ab14b1f02a8c665b0c54cf46073745cb31c0d33eab52db3bc750617333c462984cf158a628eb1503e64cf066c5d9645820857eb652790d22ce9d4d583a7b51498ecba9ac714dd624058e0e0ecb62d7367b64c68cc06354bb9aa61c22193adc7990de24e649874bb5be5b0d8b41d8c76af7e4857c931ae44020b16b90bcc233b2c060a0bbd48402744a8cecb7ac153e14470a62cb92c06c025eaf262c14cf25a306ab2562418a51b83f5c26762ecbb1b8c52295262e1d550a5eac0c3b044ab4daa5dd68eaa801eaa872f154a4b32cf207fbc140b954eec21c1b17633182e1dd2c3bbd13a2ac949b8a6161fd6a0cb54ddf87b1e8c32895cb9665b25c9c58eab24e658f84f90956a332ed6dd31f6341aa4cb4ec93c80cc70b8af5259799675ae7f38792ccf64dae170231dc00cc6c5eaf9e134ce6403d503da819a33b2f6b15aeea28a2fc57244af7af6b658ca9ccbaad96958846a8ccb41dad9684d1a3eaca81e8ea352e170c7c65831f85d8d1baf3265a4d82e5798d4a8da32eabecd9fd29cf944f15b1f6a57d29908d4683253cedee00e6763fd765be63215eaede6365b0c7a0c49953 (by decide +kernel))
    (s 119 (k 7 9 18 0x72a9f64e58a14d0f7cf0b3dc9e80b3498259024f33098e121f92db0db968d9323b2c36d903334da9b7f501d97c9067c334e9e92b4ed7951ba5597eaecc0669cc80d4a01d966ced78b0db779906d7da0446694c56583302f068354f60c7830997e3a96c9e3c8d0b0daa7992e50fe1833b590058d68b729cef97cd9e85f252b01ee52f7ad122e67b64e699597ca53c97232ca542a1765f970b5890fb3c172de99367b250f2adc82990d926743e1639968c8c6b41f273283840ffad2bc2e48a87b2039177190dd14bc795f2a679272d06236cb4e6c5866c809d70cd53e2f93e5aa5d6f36581355fbef6b166301aa40861c6c38706c0367166407a309bd407b2f0763a4e65c2b791da648cf60c993e4779f3dcf14c5276f9725d8f464a0a7ddcf9232c46a9e049f9971c8cb6f32eaf303aa09a5dd2b73ed3024bb1a0dd58022452c36c8d0bb50daa5833167ca947243ff3098c9214d1d9fb9bbdeacb56c819f0f07ab212b5456c2c598c56f0d0b454cf0c198d64ac7c8858f4ac97068e164a2b1c06c5a2f0ecbb18299d08196a0be798d0819258b3866990223f240fc5d3d9033878385be4c77bf948e14d062b694399635fe50053a9962cd0990d93a51a449ae40e978921fae14e42c362cd2a382f529ddb2e22bc5e593dc48d4683d48cd46716aa560782c484a1b54b927175eaa519345c9f9930e391f2c919e19a16e9dca5e2ad79e4c6f91ffc17f58207b180d156adf263fbc0ee361d0d6cad3f23cb5e6214c2334a01e0f152dcbe40a8b619af9ea525e64d54b71a1765953 (by decide +kernel))
    (s 98 (k 7 8 13 0xdcc1fb9a641e03203780d4206ed9c192f1ee44000d6058a681a47bb905fd5fa82c7e165fa92d96c5820567a330192c2c5c1e35ee58fd99da23c5e3d399e4c30d8b41d8fd2991bf86437cf93a9c920d9685a0c29baba90fd46b9b753a1e4f25cab9f699281a1ec62cdf22b23d5b1a8cc6b574b25864a8615c17ca27039a88ccc8c6b42c1dca33b3e001b47c921607b2ec6d936beb31a2e04205e07109d0b41953 (by decide +kernel))
    (s 95 (k 7 8 15 0x4c92c5e94039641994d4260591ff3278378428e0c73903e8e44e5088ca5b0cdaf6c85347238749038ed2e7e5eb01240cc540f24e31586e2b0ddeb06e84c0bc1832414f3f73a51796429a1087085e476cb8f562829a112b250a12df2cf2d407056bf90534210d0b41d0d36fe4b95ca5729d21083c0f556270cc07eaede690b787f5b64288a6cf2004cd928bac1003fac5469a507a5786e4dc0e05a061de7c90e94c97192d56e9cdd40bce40e63dc81d2a19b0d8bcce66a9c2488f26762e17470e92d9da62a4248d981603c1d8f32c9b1fa7eb8546e074526e950a2a63fadc68a4dd96c9098c90407a5fd7636194df23cb5e6194171a334a01e0e12d7d1e075cef7664138dd5c43e4d5c9685953 (by decide +kernel))
    (k 7 9 13 0xf5f1a47b82a0170be789dcfcb17daa8d1bae532f75c5b5216272a74b4d297b8ed6a92899b2dae288eab4a8acb285cb6c8cb255cab84c8ab88d46f5a0d5672878d68ca5c50d96421654d182156a16e5482866b37470b0dc5bc2c9f530cca9a1663d4ea4a9ea5ce544e7a98ac156f3b49977ff2e4e2cc269519e4b6d7cf7a2a62315b1acc326adc57b264ccbcb8da5c151e66ce46a34458b34f9c6d0a15046434b3e652381e29aaa57844c28c92054c4685a0e4bd4c9e7357ea5d3a5e640056d50ccc64348f6bdd2c286086e0319b4773ff2e7f5e158a74fd50ac06a9c3c94245b569b748085685ed4c58add4846701c663d1aaa5e07b4c374bf8f5586e9780d872b4901d278a920361fd74956f4901ea692ecd9bc2a52b34e64b692ec6674901b0d8b8509ae5ab7dd8757a5e9e16ab84e65ab712345a17a2d3bea8ab91a35d4a18034ae8705ca657ca4baab5b078506ba566b4171be4cf55aa52b1532aa842835d2b266c3bda07c1a6772f32e36f9e2e97f2d663cef6df316c9d508f668cd3181f53e5b8cf26b259b73499cd325ab3ec90a5ea2b0abe2d39ee5c4204c55cfc3f66d50137268b4aab9b2673c5d8dd6ee0066361b16c9b202e7c96b3bc933709b6f24cd76b9f2494dc40d925ddcfaaf469307b84d2eee5a562cd0763 (by decide +kernel))))))
    (s 101 (s 117 (k 7 9 18 0xd5a039aa739f36067e6682dea5c320ea9fbd42074d96eb64d5fad1ff2cb7ce3cd46b5a2736c765e953ad7e9b2d1a00e6e98aa1a77d0d422838cd37158ce177474d4eb586439f160374c25d8cdcb38799433cb9cf8d8b04f851ea58457dec359bf1797862e57c28e8bb4950e60b69acbe6db6cfb5e0082a0567f1059d6f9f38d1e48ffa36ba2c26b949115a98938d9367738a9df67153bff345f8cf3b5aa82d0adc6c362e72c72afbc326574c5c56aae772eb98ad477b5c31e8a217a96b953d8f0b2c95ea44a55d5633ad54cba180cc6881dc22077025d95a97684093681fb9db7d025d935755087374a8450765c96ae18597bec7acb1415755d2e573aaee1951c30af85ba75380c39857996a8a8ca801e2d57cb85ec8c7a841ba873e2ed5d7af7a05e64f5d4d5278d7a617a2d32ec68892b35599a2870e7965ce7325c0c464949bf5ca44bce07d3a320124730593365044ac608978c0ecb74e07dafeb61be40ed913b2d8d07b57b6ce87da4e608901e1dad86c592a9124cb576f866e5864af863d7b91af9619ea1cc06d1e83f536e804b11c560a37d5d0b4e9319d68bf5ebd5da89e23366072cbd585cc1fa3d56b01857e35560918031ae8624dd628b243956679157cac5c9466c701a2085e5c2bfd619c56f5ba8e4385de54ab8af9224678700623ac81d8e221835ca54fab2902ed58715c243265b1c1277865419655d6446032c807ae86cb596a9d062117aa1a2ad7902b4f5b97538e456883344c598d698603f1a13 (by decide +kernel))
    (s 100 (k 7 9 16 0x5c8a877e2eb355db207cb374ae6098770acc6071cc21cc46b963b64d9852803a2498071ad546a15198cf3c46372f46cc0ea90251e8d158e075025893fcc5e49a0f40755b7dce86bfadf207d563bd35634437c82bdea36a02c962f74bd507a6d90381623470a89039d70b0312c8692e919c072b62f040f836aecb22f522719ad78d1160a8a151951f568c1e35893258526ef5c960c4a1b3430e615c2c9429968d00e7c5c2eab1181d745f36585794c5341ebfc8507331fa8928dd04cf16da78f26707badd188dd212d864b69a1aa98d1d1bd624c07630da140f53ded912fd7d8d468bdf45c91a116676ac72a348f81afb2c92a28b958f618ed1dad5cb70ac198e57e832c5b1d40a4c72a60d98751a33c89624c07e347039f24d9f1ea52bfded9fbfab75bf952765d166724b559e8b7eb4fc58ad676bf8b2cb383f27de0f6cf639ae8b27acd439e136c8702fb2abd98c0659ba51f7a2ddcdd01d96a8d16c57f58303abd1a295c17ab12c49ed7ababa7ed79363c6579ba74f508a070aeeb55ba0385f085ea32c856d6f5da81f6a669901ceb15a65c5be546d18f472ba353a9d2d43a76b318732ca8dab5b552759ca3ac06258adada89c8b4b0a8ad9466b1e28478219285ef5924cf6a6cd542bc180db2e5590398c1d1ed765a13 (by decide +kernel))
    (s 118 (k 7 9 15 0x537ca819fd4496bc5a8b778b47acceb5ea1cc0659a38d68d33ad00e6bc4138399ab5f8b1024100ccea9e3e574f0a31827583035af1d59e664074f067d61cd8775a4d45bd4c5a833a268e7c8a53ad70ed3de6741b97837c3821792e5033a19e6881bed3d75592e044d0dea696b3acd6a049bf7a89500c598c32a16bbacab41a5962f53b7d2b978a7ad474073a7a8c4b245a0f68f9e25eb4f0a8bdf21403048d74a0b544cc72479523916f4c5a0d54ce07dad866b4d690c18e58f50337cfaadcb2ca1c044daadadeb462ad203a195665ba871b217d5e63606634ebba965738db17c1cb283750e785c26792607a9968331a6432aad92591ae6f0e6a339b0366bc505321d4d75582cde1cf162fc523a0df2c7400332c4b118222698e07b4b1c0f4ac7066f5827aab2b46dc12602b0182756ab0678304ca448cbb4e2e96490acc608955715f2986381e5317b960b1e5b4aa2b89aa931a4dd244d86f5821c03830b581d754b5ead5e0cf07b5d960b1e8940a3844789044beffc99d69860321925ab8318f75bcf01a7e529726a394a1c13234ef3180e52b40cd86f5a3c933c92f414a0c62a2a759ad0251ad603c546a96b067834454556b06641ea87e3 (by decide +kernel))
    (s 119 (k 7 9 14 0x294f8c0cfe9a1dc13d5866ab52e0e8a2835cd96b946ec4d5a2b5a3a7401cf54382951a3f553a0f33d926e75f6546b5f160305d57633319ae7b85a74b67f964aa48f253bb062debf1ae4efc5fbc0aeb14f8f570167f3b92e1e69beda5ba65c52765d17c927c4924c1332e4873c2604e4d17c3c2e0eb3d8785c7204ceb15fbd8fc93ae15158ae0d19fa49fb83db3f09811864b25f92b4c4a2be4e170260d8b05a0557f5180cc6aae903e8dd237ee7af748d6f5b1eeb0cb1c92c71ac15a92cab0515ac2f2564ad457d5ca92c51d755a96d94eed94ef55b1f0a793181c1d202f52660fd74ac5bd6c38501bf47b40316639cd5715d974a9dd43035a0ad30c07f9509df720fd74ac5b0debf1cd6d9c1a735bd4058754fa81304d17098d877582e78035a01544f72c192cf9aa99c0ec332c547213439c1c325df31f56a5c24e9eb3dfe808f99707281d6c36131cc73450e24f4c93f78118c066b7f38372dd209124094c5205c976355b5c3e8e36ad7eac707ef02f5cac11201e0ceb1481e2a831262c13f78242b14816a3f1893 (by decide +kernel))
    (s 120 (k 7 9 14 0x139ba254180dc3d9703553874670358b6adb23dd4eb5a22b834506e919aa35af8b03b65eb83733e7227b641bb560375b2d572f87a93570348e8b5eb3da5ceab0ae95141f162304826abc41b89deb8033e1cbd6b3add2a10596ab56893ca87a7aaa3d345cc9865ceab8506e00ef81bcc1aea555c6546b58568d552a85ad07164594d70f7b975392b510fd4f7d889b5bf7e52856e362e89554ee72491e73635094c551939aa3e5c1730afac54efa270c5b0e86ccdce2ab1d4725abaa72ce7274c4a2e99e6efb9b29966f5b80af06031523b1ea111a68bde836cd573bc5454ebc58b518301d280c3d06dabb4b9929702b7adc64598c66b1d8f50871c8328e391c933638644fa1a335cbd277a00dd8b8c83751b5708ac25aba1c6519be58e07fadb6853575fca8300c5b66c367afa1a8cc6a3455154bd826ed5b0e320df2b9483d5c6419bd6d9b09dc540685711336261a841d564a070642896863c283286758aa006556d919b63548150d46b5cd6891c90c936304f225b0c726c0ac181d556f0664bea15f5e39b1e9fac268e4998e66b9f34f0afad8639d3981c9b30ac180e32ab0425a24cf5ac199d6b9302b4c81b896a97ab1e94e6d9044ac6c341b16cbaaa5cad1e2df2b44b03e0f540953e7cd74306103f46aab592506f592493ecd56a6f5d5925e807d90bc09076351893 (by decide +kernel))
    (s 122 (s 99 (k 7 8 13 0x2c91e9632b59dfa9bacab04a9d15bc26873128182f5381cf8289755e10ab5f1950b5eae2e2cb1f71baaf10570c7d56259d61378a09a90685ea75aeeb52c72a4f4734ea87cb0b25964b2c5d294ec241b14c5a8d4b2cbd7a4c86b9e035eb963eabd552e247025aa58f41f96398bc26da7de8394321b2d4a29d7315d66863588db24dd3b8aa7753c553bd561cd8f3c895d0e829aaaf8aecb (by decide +kernel))
    (s 95 (k 7 7 11 0x7a7d3f582f9c2e046ae133be5ef6ad19d514d03c2d7ad70a07467544cc55f26701fa5c7f5b0c1042b4563821cc06b9023e4eb0a0e3253bc2c331b8d8b25c4d13c68b9b1813321ae5c4895cf44e12668cdaf95a8c9ce8d0afeb1cb9fcfc561b83b27fce5d804c06c598c10a21ad58af9ec7b2586e3aae2b (by decide +kernel))
    (k 7 9 15 0x15a399c1aadd2b4a399e168f558170b64a680e860d1eab124172903c5e596a03891eba521fd6fe0a87a3040fa7aad535719718970b5d529c34cf1590eb2e79c98f94c10c1ebf4f8a40f58249bc2b7fd635b0eeb7563c081a3f568f5f144a03a3d2a2b58d675c2d92752196540d7759568f9e6a7de86881e0b0ee0a25a3075ac174fd5c48d6a384e52973e38eab04990134cc2f25bcc560944c743eaf0b61b427bc28560b47e02aa35ac967b993af8521897883d7cf3049931264a090dd87b851adf155675a281c492b046039c293721a4de068342f51ad775a96d903865ab21b0324b1e03546c90ae246ed5a2c992ccb8a8d6170341a2ea7ddc7e7d0451ba700170b3da4b4279811d6d58960a4df27ee13cfa0a4cf6f11938573e17f3e8f09b44a5ce44b3aeab24c1f5553517a7eaa7018568dd7166a7df386b2aa7c2eea69ea70b2bf12b3818730ca317a235c1073ccd654717e8e1d3c32a312d52a38f2ce1f748cd530341893119e5154b07eb0666811ab64c29de0a53f57180d19b256a06c95aaadd65409b2c1eb99331c9274f3181e95686b06a9c7f5b0e13cf9ee375709cdd4087972759ae72a8a0331c225b0d8b39af7ad71053456a9c68a237278aa49ccb6c2eae4d48c99d3a8d5d694d46b9653aed5fed822533bd6b90c98c2bd50251ae4ef6afab254448cbe112bd1d644c3267444beaf543ba960374bad3eeb47268aa4e8c7d7bd60192a5b8e8763 (by decide +kernel))))
    (s 124 (k 7 9 14 0x7a7d2833ca9597c96af92e9b3f4680399ed0e01c736525965469ea9732565b6d4601cb325d812ccb54a844c883a9b6580db3dab64bdf6112e755fe572030e61588f92178e495efb2ceba1b2cb3c280e77b57f933d16bd1d6298aeade805755916136fbbd0cf2ef241377bbd0cf45a67bd6ab426f96f433ec75dd52ef48da871caf3c3ed6e4a1967ccb9b274e13507034fb8972588d1699e3911b2e0f73f467bd72e45ecb838a76ba7441b99f55d2b1d111a0deb22e0659765abdfa4f4b96b4c56fbc7136b175567a33b5ef61d8fcbe4ad7e4f97459e7cfb3c268cd63b97e56309aa59dc28ebb5a63d2cff7b26ce1584d7202c9205f9026642a1cecb62f06d9f2dc9681d3e48568cc26a922d0b1a8c06d963dd9c9aa8aeb9b27ad69dad0f922a758add1931d48970596c5a80191663 (by decide +kernel))
    (s 125 (k 7 9 14 0x1d73274fa9143ae6cbe4b56891fd58f564b5bafaa8c39a324fb4cba9d068bd2d62a875a0e7c5b6657298a42fbadd2c785c1d668675867e98f828233755af6375b9d30ec6aa759d64eba1ccd961702af34092436af06c58a93e825522ef787286a33180c723963bd3561c038d566595deb385c287aaf50e6a30ae1aa0e5774eb8063e1c2ba51a0f8b2563d43a993ac9674e368e4b9f568b42f321ae062341aa7a38d5026aacbc19d1ab19bd94eea3653aec341f254024c95e4d5fc0863be77b498c5dcd1e5570a3ad867903c1218217c29d6c565e0c074a4dc13f5a81ac8b6533e0e09bac957215d8dd21f71eee4c9c1a254311a8fab248224c355f5366158311a154309a4c09ba7fd6c7f536e1583f536e15433ae33078923306b225b17aa4cf5baf5409ebf50bc40735180e1264063b288de24e77b6c84c61b16094eecb70b41a07dd6a341ba9318ecbd5d4635893 (by decide +kernel))
    (k 7 9 14 0x19a2783733dea4897b277ade1c2ac06877aca9d6b52d7387824af523accb8b454bd553a5b50531ceb85f2f8e5332cc6031cea46981f16cb18940e41b8235a3590667ce120dc1235e56aa49ff24b006759566b60f46f021385a2512090e6033ad4b81af4e43906ee90a51956393ee0de4b1c8370c837f27aaa32992951330199624eb288770aeb3c5a3a70c8129ed41989624c16af0e4b036a961b60e0dc4b21c0d12e27b1c721cc076b2caef85037abcf51bd6eb62f83e9d16c5f883383896391272588e155215c64c60ba0496b85c5a8b568f598fd4496b01c3a5c18bc860923e0d53c7985bdd20733fed33ad675baa291c066762f1c25bebb9881b0eebf5023beaa36c5ec5a2daa7bd463b403d50e5207050529d8260f71b21c5e0a0dc8f831da27c1c1b80a19f3748242b0c86699816d963e7682499c0e129a2ab401bd675bd3c1b9477c2a033b162b0321a2d2e050d02506d99657755a2eaaf7d0c6989033aad8665ea54e8dd1d19e114c0db2a35ac2b056263929df4321fe4156bc1ab79d6d9155bcb999755a976933c569504b148a7afc12ccb21aa543d78bd16d29960cdeba50bc72ac6645e29c3f94feb761f6b7197534cfabd00560ce065cc462ab4090a258bf000cc61340eabf40cc8e5340e0c7ae10a0618056b6cfad13f5266d5c56090bc120cec7aaad4e86c32cc41f3b57a921501e8dabc19d64af4001b8512c5f8348280e6362c12090ae2f6a0499024eb7db5dc69aaa58560ceabb2c8b (by decide +kernel))))))))))
    (s 117 (s 100 (k 7 8 12 0x95a3d0869a3e9284f470a5dd32d78d5172590df08e8cbbd8ccfcbd799f32652ae78d4918d0b4da85273212f6b952c8d057279573c53c542c7b97f8deb61a5dfc58d2bf4c52abdf69b1a57ab17b9ef5cb3f5da7abdaf466b49954be79be46fe190c1f3c66a5716e7c96d685fada6cee9f16781e84aca6c97883c2747b589624c1ebc2fe5a9aa43a7508d08d5dabe4c7a04bed64924e8c16ac16bdf600b4aecb (by decide +kernel))
    (s 98 (s 119 (k 7 8 15 0xc9b3f92f5a65486b1c94df2b2c52f5a658ea435e574985bf7f2a91862e0bbbeb93ef24d862f468a4ddf267d179f6f79d2705fd765b1c72679f7074ec3528ac72679274ec30413e6c2cbc1a296d31caa5dd664ab479863a2e929765a160307d50848fb9978a1e24a5ead8c52c37c8021765b97c9fa4aec4aaebe7a9596858e61b2f0725a64bba672b0616fde0b170583a34263aaaf772ea42b40f12c32638ac060b17cd0819c1d1d9097264bfd5258990cac1d3d95244b01e0fd5045f81eb5c8307e86380ec7e3 (by decide +kernel))
    (k 7 9 19 0x2251903111c9c3bd64b6345b2a9a75a30afab4cb2896caf7e9d0b4bd57bf4e15c5639b3c560b1b07e67474345b3c422d8c7315e054ff76a1ae8e8675b28151e0f65b182cb466736a94783c498bb525112565a164fd6a7a586b9ebd732423a1aa44e77e28704ec5e8fd6c60b2f54cf0cd1e0b653bd8b4625f268fe513c966b054342cd9fa7ef6263c1eca8b638ac077b168c1fbdd22307efb1fa89f0765f2d9f24a36cfa3c4685e96e962a3c1f191af2477b168c3220f363c1658560334ad2a597482939e961b165b4d814c7eab29b30a01d0c9680a8131657c90b382cd2b35940725c334da80e4a0bd5e3c110d0b1ad968bc0b5b27c9c59fa53bc50b19539157ccb22cb27b5cd2836c73b53959be5922b11eb345a424e8365492f7ed3f5d671588e8b62e1c40017868b923265900471abac4f889d928dcc49765a16836ce5eb9060acb4553d936590dea3209d33e04d76fe45cec6e58249a48343983e87a9a175b1d3219ebe8707a97b9a1a0ddeceb068b427ab2f73b9be65b469c912bbda2b1f7cceb63ded3ad5be2aeb3553ae0b0746ab2982cef12e876301a56d9b3e9ec90bd6bbef40afaf6ca1097aa1697ea15c57e9bef140d9e25831c8e499a2e9e15f5ca6abca4f9e9c4a2b1ce0ceb0485863c1e0e8c498bbdaa7891b75ce968580c17bec3662fbe6797bec593dafe901acd8f4241f270fc9cac390e531405d4b2f7aec6e60f1cd8efbeac1e73746ab04259d6c715d3a0b1a7405c560d9e258301a57e3 (by decide +kernel)))
    (s 96 (k 7 7 11 0xcb6294e798bf0fe2c4e8f12104e2a618f51237ad0f4b5ef0c80d6b04894a553218ba4e14851a22a959970388a1c16caca9cd9681f88c4295b2c8d4683b1fae0f5aa401788f940e2ae363e031c84c81d09d96eb81ce5de4e2ae4e12b5ca8e214d9e4a75a831a500f6b (by decide +kernel))
    (s 95 (k 7 9 15 0x57d2e791a1173674ad96ceedefbd24459e69d26cfa4d2690feb09ae136b3703b56276542722164233aa7c85fa76a4da05a57ea8c4a55b57fbac72d5fe90d1e2577ba4887162af705c281c4ee2c1132674911677c85e8454ed70bc3284dab5cb5684ad46d1e39bee756354f2e97b5a8dd3c49c66301fd6c35481710391c93303a136bd36ed1e40f8f8f4b1231ce76a46ca84ea700993ed7998488e16937426d7d2d5acf263019d799cc81c2f118a81d09b5e4b85c08077ce1703a1331ce76a468ce12e36aab5572e0b0df2d7de40bf1c2b97c3df2046342607eca100eaa07a6764f530074278deb24d56815d398e52480dabc2f7205ed695e0cf37524e785b77ed7ca8bb7f8a3ff2e301e9799ccd17cae00683cce65c7b7c8c173f97f394e3c54bc60375bbc0b6b4ac1f3be66ba96075cf9c8684d0b (by decide +kernel))
    (k 7 9 14 0x62a10b81d6f6583c2ade435694f8ab75a1668391bab8006392f5672c4c7748139e860333c640ee0cf758188dd5c1ad1eea4a72e7993211c8ec6b9f00b48014042a25563d08066335a2902e4f700aaaa3422e6ab27b8f1459cd35b27b83e795c8f6b5c8b7f05970c953ca58944567982e610bf1a654f7553e042f1ad60305b2903c02aa13f3ad7aaa296a9e96c57e341bd6134a68ab96e0b9ba429cba9dd2c4c374e17aaf334e9c240ae98550c07f971e11738e741de8b5c7eb042ae362d86f9d025eaa7718584d70e579d822f3ab3ae1375d0c06634514f9a25cd103e8e03eca28f73e603c6b58a8ab8ea938091eee5693e7692e60b9c2f0272e0351a0ec72a07f3a20b58b02d1ddf57207fa7caa5f5a0d54d12930d8bdc89313a42aa9c9caa7351e20791e10b82e7207523bc95480f75b25c4e7558603b1f2ea850e487ea0580fc66334d2a72d2aa45dcb80d476315317972ea7462b4201f8d068d9cfbe52e6c00d128a91801f8d6bdad2b (by decide +kernel))))))
    (s 100 (s 119 (k 7 8 15 0x2d295c6698954260742e868970a62d7bee9a41b7cf7599e18686dd6c2895a1092f424f4765f2419f2755af067c3c1a225d1e194d2501b16494da034219c56dd51f880c4986debf940210867b4cf47a1029b163348e600e0d670bcb00684f8685a2a678f03c287a13e18331af5642517725d3c9bba5469ec5031269b44b9375e0aa9c3980e925dc9453a5c258b1270963e001e8f560f6a3007874e958a5803a2098b12765d8cd3b956fc43dff2e5a563378f729226e19954a1d3972503126535c8690986d7af699212ff5f568f1be02e920e52424f598224f3ec9a162a4dc7be2b9707a2a130662cd66a84bc52076ae4ded70ec4c3884f9327fac135326f6b95ed499b13b51481f46bcf54b3f25e0cbf67cbc10e0624c4b (by decide +kernel))
    (s 98 (k 7 9 17 0x324c50079503a1637c321068d12b4743652b03e0f72179894a842d152b038d60584d2399f29d1ca4a98f0581d546be003c928d151406898104434ac4b6c8d69365468c8c95e878d9053a65c72c951a3e07ac06959a812575503d0cd7320702d2bd06a7a94a5562f27ab691ad2c54afd58e605933618cd2e0cd2576e5cdcb92110334a9f8f190be14ac0b7ae0b45551ae19ead464bc00b5781b345d2c56bd28c0609d0b8abe42b7ab1e7293a171cb2526ebc7a01a57a306082baf7c81ef9d1a1581ed4c9ba57bcbd60dd2f98231a18b7c8a42b02d8603450cb1f069d8b257a0381695d968acb0751daa3ecf550d4d79aab160f5367a4c301fab1ff3435dbf917772e06958976345150b11bb981c5b274765a7d8f92f48b24f4358af66f8cce3e8256432da0a75c47176302c29c24b4b20334d90564a4a14cfbe51280d2b02c8fc9e4e525ef4f951a715b2fe6d86a62560302f060a9791d15ee8ba0eb558235be7e0d181301896d9d5126a6344bc7ba0da4b0db2a74aa1f56a349bc01ee74d12e688f7457ba53c0f97cfd6f962e0f19a65f47ea25b0c0763f18ed61944de041fea27faa1096961515a664f4ce5635ca40fd10457aa41559894a58f032a0b4481f048590c15cfb49d364b9e5cec6958b3 (by decide +kernel))
    (k 7 9 14 0x1a92d6be329592df1f953b502d4ac8b95a1e2f3e00684f072a010b8d605c640868d34712f122cc520709a07e1db3c7d1e006b22d546f0a70a5de14688b1666392df681e6c6ae3c0f8912ed2adfc177148ad0d7b8a73b9723215bd603857bd2607a900f59170a945de16d295916f9a4cb32e2f7fcbd7434b81cc07a3318a95e61145aa47434a68adeaca6a963cc1ac856e5a565cd14687c7628c8a873e2e32bde32f5870c6191503c56fd694df3f9fac54ef62d87d97225147336ab8550d2b01b64a87807acf17a981c28d48c472ad4240a6335ac7038298d2b22e0bb1e253284e92072c8330a020a57e3858e4ac592da2314568484c0b23e25082b17806c8577c81d0992403d78d2b31be61050bbd695e8e1433a3e1d240f4956709de940cf17a0a60bd0aa5e03f18a837b1aadc1f190ed6937dd59f823eab02f066f5dac251b929730ac552f3180d0981783cce5e073bc8f2552b5521d60c0f092b564342625c28805a45d0d961afd306283c949bf06ac46b576241e95f55877951af5e0c0b0ac52041963e062cc603c9ac7fa3dad592e8c5263dcfe48fd2318658f8346c5a2b0c0070bc9b8ae1c0ef581695d8ecb (by decide +kernel))))
    (s 99 (s 119 (k 7 8 13 0x1737792a9627cccb04e1fc70775639e64b064ac7a121d32c06b04e0f8b01fe54bd1f67a28d78a37f2f9d6fe526315978302d575257d293752e0b555ac5989257a9fbf92870512c8eb91ad3bb175905a835a41a94238d196858286549dd11cfb99e6b6ef75ca32d06ddf4a658d66b4cf92caba54c89197591da9dd8fd2aae0b7c892d6a58b39ad147b8b76ca5e05aaa01bd8f75aa9013cfbb032f11bd134cd5218b359a4712d4bcceac10972b51377b46e95e5c06d176221e1c0b6cb1d8f41d970cb70201f8740aa8981e1c4bf18937563dde093bc522deeb2ac13c714a171c6ba512e9694af84d54d705927174b125ac59a978b52f96e07e1f56afc389765a13 (by decide +kernel))
    (s 98 (k 7 9 14 0x215c90c6f5cc976283d72b5d654f42c26adf83d50388456b550b2ac6be19e4692582524bc5b915e358166b2903c94170c9237605467b254b01b979ac0c464312d158facd0de6dde6b4cb42f92f36b7ec485816472c91d8fac91c4e85a0f93242026a97417234d32a202265f97c940840b15fedf2a190c4b4ce32a059568bd79079a64e1a960a0a85a282f0c39a66020c4635cd62aa7c60b4ca501688112ea72b82ceb2beb307a2a526bd50512d14eb45c2c86a584d53c3227b9689425a0c91c4b2ac727de4bc5684a0a6b32c598268eb94afac42e520402d1200082681e95ea81597833cb1e844741aa92eb1ffd01c412997d252e832952aa26580f07190ce0caebc62d08cf39bd91ef8c689a5bb767e4c99f302e085275c782410321896b9c08983e860a3dcfb9705239a1e5643167e3 (by decide +kernel))
    (s 122 (k 7 9 14 0x55ab7aad5becbe4b166b438a992404dbf5ad743048727bddeab72bf84ae65a17c963f9315826874b3deb7ec467ad2160591c16c5f8b4b65d2c5fc928f817154e68348915b177933d0b11f972b47f2b537a95b57cad1f24c5c574a67955288c93c5c042c8683758511256582605b0cba3147cd4ba043569045e0b07d0c69baf25abaa5a46aae9aa75bac0ccbf2cd5059216ab52f206ac1d0715ea99ebc4cd50656bcac33c78281d0c8625a658f44ade1ce3b2d8a63eb3c485a0cab4cbcd2655f19bbc39c16e9e3d56fde85864cb9ba264f896b04a670b4cdd61cf86a5f2d5e1c0283c936a85a307a1073e1f2b92298fa542714042d06231adf2474ce9fc791d064362f51a43758be7395d29d3e6efa541f1639caf03219f332eb34b77a0d33a9e3eeb75b473ad6b75ca4ca892e82ad50d66595639a5666adc7307b1b9590d32ac4ca274b1221ad68367bb1f8b3dc92a4c92c4c99890aeae91de6555f531cb333da1df4f1221c16a58b3 (by decide +kernel))
    (k 7 8 15 0xb58389e4b2a848ae5416a134674b50b05aa05f393305f1ca45d289d09b16c7b5e52388dc1e60fe36594f8d09c56f5a644e45c7e2657cf11c0e4b41ae458137c70705b8a8aa5a27c7a7810b34ad668299e7cc72f916f75d29f3069734541855ce96031332d860a87f1d13a78b30c896a5bcd16e878522e9e2dc48eb55402dd66f0824025c0d528ba7be40b16695f8c8b55c035c7a50e58fa91252c8b0c91e95e35c9ae1fc684c06eac75223dd4af52426ab87a5b0107e37ad66a27c33f53838e24a591725ad749d5c39ae011b6794080303f0e95f8e95ef049dea425b1d56932dc0f1a6f93a12e9234a203debd50a92f060912d5b6fccd5d2dd2c47589ec31cc5619e54ac0fa5d3ce84bc190c8b15abd8ef7890e6af7da0792896d780c132dc0f7af0684ecb (by decide +kernel)))))
    (s 98 (s 119 (k 7 9 17 0xa9a7c756f90202dbacce235794902755c2be6b90a6dd3436ebd2f46db6a9e5e24765e2a7b1f8a9f8b16858d68ba546960b60ec18b74b1c96970060dd2c754b0c1e97697afd4c5e8c528cfad1b77a77fc80c1fa99c0ec362ecbb1ba6f20b4b944f5c8dd29add3e70a6c3e481d69f2679bfc715ca65324d2b490b04c813779930c86f122b5c8c26d960a97e14a5460ac0c72905318cec13a804db74e1fea04d465689801f8f064b6ef326392c8c6b3cc325c2e4fac936981a8d2baa4fb9707b820361caad028c7f0778cb84901e0ec605a641a2e94c409d3d0b61a0d2cf96c7a24694723e59a7bd33a780db2c79e5f28cd0bf2d92080c8765a65cbd700b9844c366b9f97aa8405d3337d973190fc7492631fb32ae7a7305ac362c1694e7aebc0235a3dc29a8ec6835555b4cd690867cdd6f5f0a1e4352d7397aac96599ae46890e45e59c1ee62fc08cd1281d769c5f1c62ecb65b1cc3d8c76977caf58bfcf758bc8603758bc8f35a6d8a65b1cf58af2b4db1403c18280c3d8fc625ea5f23ce0fd0999bd5493ee5aac967dd8196f9424c8964752d169d510f79a63fab258b048162595873121a8cd420e46334b69d3cb524523ca8167cef239f2ed6b73520e80e9d6708ec5afea838b3e6099eedd0350b9b97d935a7cd925ce4bb18b3 (by decide +kernel))
    (s 120 (k 7 9 14 0x10a642b825c100a679ae2b04060a15b64104299f3ca253380d2b02c86bde89de63af94bde03e19648ef4080d8fb2d14aca05111785036bfb5e92ef292b219e54087af574f0a50cb5418251a69580c0bc1d27d506c5513edb237bc28a3550388d502e61eb4c85361d262f54c6d026618b45a04a498d1e136646a3440ee5eb885f960b1ec795b29da64c83c295c56a9c1b5c0273b66f31a164341c24520346470952fc4014eb5c24147b9d32554adf033e64994a5324e0d8e034ac163856a80f568257197bd4705ca452630aecf1ed903c69d8d33f56a394be4c6a0078b2982f290263cfb695e0a3cce982a9cc1f32501a57a3858b55b205a5765de79205f131a730586c7fa9771ee1784d1ee14ff23dc0bb214dc9f65b205a7351a0ec699e39874b910a07040ba017402e1e68c7a5c57ea05c94c62945619d7c98bf0316c942c56e9d96c98f4232cd983b93afd58b050bd2c06c9c00764cd7aa2903af381635182591137d881a841a2d1caf69a67a39f745a3e564375053a6ea736067cec7b9ca3bd55d74604f16b1d018c0695896ea17ba8531eea580d6a5e8940a33ae8a50d3753ee5c8acab2cfe42883068eaa8029a29b71e67df292b2182aa8d353a2d021ee4106ea75ec69d0799cd20047cd2bb18b3 (by decide +kernel))
    (s 121 (k 7 8 13 0x228911e6854b24343b1e8ba2f3a106a3f505cf45a35a0e332a64f7204ce6ad605a56eaeb65fd6764acca5074592d51a164a8ba069a5e63580722b7c82499b1d572b83c6b3acab31a3782e9e95a10644b52fd51325343451aadd3a109456895f2419e29ae0f421accb4c891642b94e51a8d20f0e68992e69468c1e4b50b1ace6bd70a1be6a4886659b9f2882b27cd2b34666347245c0f11a3c0a725a8d072345d1b955818281e34d462b3b4eb90e55cf92467d903d47999572e0683fcba9d3751a78810f3054169d83a03a72b40f996df22e6e5a5763 (by decide +kernel))
    (s 122 (k 7 8 14 0x4ca65950fd2c07090a45e89018166b65261878a35d16b32de8fa3ead47aa6763864cea507e8a1c6781e5498bd1646cc1ebfc98fa5a2a8d0569d1f46a301d8f56d4efe499d8b8ad09158e85c9112409ea21c568ac7f58ad0807a5aa8d7b591e5b2d050e50ec6a312d146468ad64af94eef961b166a6ca19a679d7d64461451c16ca5dfc3d148ec5a2059a594298170d0b1afd322ca186cf266c334d932f1e0289cad910937d49659338af7317ee58f6381b2d1fe7b28d6c913d8db247c593881aec273bc91f97ab8d73b499637a61e2de4f27cf118d617244378815a6008715b17e9c3ee8b2c9b033bb3f88db66aa2139c8d464b40812578d30bae147cb11b2d651998f3cd43bb2402336498c8765a1683 (by decide +kernel))
    (s 123 (k 7 8 14 0x52a7d3ba54029b2abf92d75e95a314d97a5d9f9217f5f59ebf4f67518cda395e210f1af86590a2541b75d92568f252ba490e92f5e0d1424a2bc6b46d295b654eccd11bd14af8ba49775aec605e300e6c8b3f24f227b3c0d56cf4ad87c993e0254564cd931457f64b6b93b1faa57b3dd66ba24f21be58d32d35d094ec723518259223c55bc8e092bc40d7759af9f65a1683 (by decide +kernel))
    (s 125 (k 7 9 15 0x3e5b30d073eeb51a8dba7a53c8e123dcfbca80d4eb5aa4cb81115ada6ca9d06f02649c25ac799e414158333055a6eccf3c58cd3e50dcb94a57c0c744c5d6195147c0f580d2b94a8d4601c6a4b60081d298ff5ea528a68de949cc161b160baa6521eb0e28d53c762538655519e658b24f0623666a15d65460324b1012574382e520ab4f273cc729ebc2bbcb5726f2a3deeb548f7818a82bd01634c135c1a65709ac9a0233ad86f94d773cc7d5a8c192058e0c960c564b8e05433ad8ad347ac936d55a982345a6a3019284dd2c162db20582e97b1d09ce6a709a078d31e6ab718ce0af4078d372d1255e3d0d330034af469b489052b4c9034aa4cb73095d1652e78881ca52b266c345ab40ab1b641194ddc9b3064b8b4e6cb6b987b281330c362f147b8cd049734e65b529e14250695775a0d9245a3ce4617da6d2b4c782b69bae42731561b75c84a605f678f002b5cbe1679bad928a3df8b9188d46834563ba706cb015469a28f7723ee8a233be4756a38cfd315aa8cd6d0b5f2612d7b34db87b551b535e61962d5d39b315ba5b0f5432a30e6032563c4689e4ea3418ad558261a0548ad15a7cceb1e7f963aafe4c9c0d141b968aac130d14180d2b12e86b0d73d69f93242bebe86ad3c98f41ba9b73cbb775366b4dd7cb55d5418f307f2ec02eb4dd7cb72d2bb1a8a83599d00d93c72d5feb4a62a347526ff5aae4c6804f182318644b61a8d51a7cc8949da01639d198c180ecb (by decide +kernel))
    (k 7 7 11 0x224c19a2299a33dc989cde6cd71e10d126233dc994cc07b923a1637ca42fb1ab4a7a17811208b129e2006734401cd6a9e6c21a1635f0c94a92fa4e5224af01e0d124a564014caf71a65788018d6059ae8dce1e7505ee51529884cd5fd284332c0e8a34c0074592d468a074503a960af7ca3bcab4ac4b (by decide +kernel))))))))
    (s 96 (s 95 (k 7 7 12 0x109a76b43e17bdcf4b787836ced12d266c794aa6899322b25062baacc6c284def0a02f785055532334b07bcc735f970c5f37a1086c580df3d0885a0f54e8cfb4036aa974fdaba6798bcf20762ea8c7359ad2388c0077523cd629dad098966a82944903a9336183c04b06699a43b264089a71e3046763e001b1763 (by decide +kernel))
    (s 89 (k 7 8 13 0x54825fb7e2a10a6b4ccde63459a666f1a31a2ccabc693a359a859b53243d14ce79e354634b769341335cf34e7aa854b76f167a5b0eeb47cfe24212d423d68812128cd1f3debce7cf5380c2b1563d461e99b2415d7c5cd6230510a6847bc86acd26657962a4b4c7c5ca79bca62fc2f522cd19b64544fe58b1953bb81ad4735acd9bf522c5196540b12bdae470cd0d7159bea8552b34cd551e4968d34ac99b0e978a409e16cf96e334cb2bb810c273f5dafe79a66f3666378bbda4c700361b170963c4f089f88552b903cc12eee40211e62a636ab71ea81c93c5c811b9324e28f24673642b74acbbc26a8af9ae54469ce9576f370ae1154acc983d94aeebc51e48d29a8df6caa5e57c8e53d4426b16763 (by decide +kernel))
    (k 7 9 17 0x1d295e1a198dcbc461466eb15802b00464b859e4c51eeb79a4c91cdec5eaa8bae0372b9bd96e1774a78ac0c2ba118245412a39af6a47c31af52e212a7e16f92a55aa58df75c2772890ad40d6b91a71c8e6f5498d420a9374aeeb3591ed62cd730a9fc3054ac3d862b038e0ad48e11ef0911b2b93c2d4749325d633780e1d0e1852b53d26694b25c2c166f9c98c152bbac54c6a5c4d72362e86c0902a47054bebdc4d62cec60934ed7c725b495a2630c138315bbde8ceb505a5d2455c62a0333b166342f31aa731c654f23e1d8e1257d9e6f453187e970dac59e8c144f190a2a7eb46ab918df39938b3846f1623c71bc592382d7321732a85e6f918d6b9959be462cf8fb592492a7ae78635e2a90b35ad0b59a97829712fc52f0198db6ce6068dd78cc0e0b5cd831cd68a614fb1b598d83e124d3ad4f31b635ac4b (by decide +kernel))))
    (s 95 (s 125 (k 7 9 14 0x6a6902f1335991044b99adab908cdd6abecfed821a6a495e64c22e8766f360a698edba21e66690b25f6b498ac9e07da21f0e145699c06eb5c625fd6c36380a32a929eb0c826ab0a60a30f20931a56058354948301b5425865052cb37523defc48531a64b614bc0b4004c99c6da481385cbbf20a73379157304c5331ce61362d35625fd6c30c980466eb791a0d72740ad7aad2b5ced6e9f3ff3e7bd6134101b266b52dc73956fe3325de4620143b89ac104f9825cd2b4e749915ca58695c9a5604d26bb75afe5ea33fb632d65b7cf59d274a0fda3ac55c60331a6d9cfd64412d86c5a4d29ae385058b7da600b4af541355ce7698faa91824cfa5c9862cf2600b4acb9d0df3e651bb56b4e9bee040344bbdb99808c598c13cdf733b162bb996635f72c404f54c605a56039cd50d2e75662a196ac06232521c00a9469b5ef9252e056f90a461d356b44bf7df70212c408c598c06eb64b8f012c384cec58acb06b810c0169591783 (by decide +kernel))
    (s 93 (k 7 8 12 0x2519a5cf2ff383038a518c407f1ce68be0757117c718bdaccf6355be1c18bfcb7523f8d1327b88bcb383dae464ad782d8bd8f41c2ce74a72d5a256b3ac95c1d1670233c703166301c29deea6392c8bbca7763c16adaa541baa37aaa5266a9fadd64eeb4f8a4e731b17e5eac293305a4caa3484dd231b168321c577903de446f97e01e949809fadab404365be47ddfb81d4b0498a531a5d2867298248e4cdab05195483a530eb7cf91b8e2b61cd6e9f38d18297e4c2d5e58ed5e0c0eb99ac1d3e2f01a5962cc2d00d966a2f04e0c9b98d03b0dabdcd516da591334c715b168321eac516707b5a13 (by decide +kernel))
    (s 89 (k 7 8 14 0xd9926cd56f90bc09b217c2059334ae96a171782e74201e133cd70984ad533c8fcb9e44074adc6691503a33aa9ae1aa4a41ac5a137ac46ad0a6b13d65366b0a649624be7b9e6b9444cca68203d2f6b6198d6ced66944cd60cdf55a5456635532537c8ea8552b267eaf4d90a77905bb53911e26b7ad39d2692f5fe429ef9aca6bdfb5d274ef785361faa5e0f8d06e830ef8deb92a49975a6d79993fa810c735c56c59e6af656af32a3406634a42fcb7c98d4a5a00266c741a3494e95133493394be689932ab55948a8164cd2b8ac92a37c21193b5bd70937874b619a6a8d24bb24eb288cf8596f5399a49994d012b63937d5e67f1e9715b1653403e7cb6bea8f6a1394da82d9bc09b5797ca0701b37f8f4b31924ce95a1643 (by decide +kernel))
    (k 7 9 18 0x24da583e1dafad29c2699bd09b5a17082d467894ae53a50a3096a564cd86f98499c2637c68ce126e95c5749dce930f324dc1f3e974925dd2416e9763b8ad8b8504dd79ae165ba13907b40e4b56b4ad0b02c8eeb7ce8403aa68808f59e6d3458a80bade2853dacf327b9e122d7325a415a10cb64ab3c24d1cdaa7ce8403c2e3876b2c806ced6f9ba71e66e73b56dbc2739dab27cbb782ddbc0604c16d2d7af69b37ddb6e160349b4b5ebf3c135481d79a4d03f80269598d9339566d9da2af1d562b17a50223f2224b71b6db5aa6737cb06ef1db95f8f6b91b286412159170bd40901e2b7ed684e15c36429840cad6d9cbfc7b5c8f866936f39ccb56acf12a9426d798018aa101690df164c0863ccb9c16ed72362e140f0f8d19a27ce0b509a2486498a01964cbca429bd7892571e006499aed9da215cef397b2d7adc0d3966090afe03375b5d160b5cbb024b6d7ad0998e49d2d3da5df6b36e00f681c2ae3fb5e354f84272ed6b59332dee957126a97c5827459ed038136cf9e73e78260431b169581783 (by decide +kernel)))))
    (s 94 (s 119 (k 7 9 14 0x59348d7692be40b321b7795f22540fe3c190d661773ca801d8d191aa059acd62fd3e916605e8f9709729dd52058d6e950cb6f2a341aa5b160563f482e517715aa66cc9257fa7080af9fa6a9ab315d9b54c70b022af8b1667354e8a17e990adc5989705ba74e2c86e9aaceb3496d8f4684c582d05a34e1639de5342680d597582d100f1e0c5207f177c0b4ea80dc76302fd3e04b31d2a9f6342cd63822c2ad13ee3dc101d8d1a232e0dd787040f63f1816b5acd9e128b099d374c8b7f2c4894971566b0e79d339cb1e96968b1bcab4e775b254b9779595826a42ade6a38a2cfcb0ae476b5a69862f15687982e59ad648b32bcd695eb43cc172cf9b2d648b32bc968f39cb97538ae530888415bf90b372cb9ee5898ff935a158128c076341a4c638abd380a796d90a10e163d458fc683 (by decide +kernel))
    (s 92 (k 7 8 12 0x2533df12a44cc925509cbd4b94e5fe3d2c5ba2a9ef37c7a78b742c179712631630d6695777925526076917d942703c4e57e302e948f7c9770a6542deef4ce1e2a2cc8f0a78d06b9422492e56383f1816885fe74180e96dd15fd903a248b06268cec2d09e1fc607ee62f41be4a3f3a0debc4c347fa09ad7f56430bc51eedb4aff1ccd807cdb6e0d1e65cdb680c154e2c22f4bc4c4dfbe26857f989b4401f5785aa54ea974b0cc62cd2f46eb7c428f37db9b469031ee88f7c107f19f36cb06c8d0799736cbed1a729c3e1629bbde8c6d95180c5384d9518b015e8c6458172994933638a997c26ca7756e83528158162ba315a5dff23dc2bbad47f9ec9162cd0763 (by decide +kernel))
    (k 7 9 16 0x3b2e5aac7babae3cdcb17a561c13eda3c0acabec8ed99a3dd89035e7d9ece17aa67424c8cab3e743569b94a1a55ba8c79d0d052cfa93d52516785d79e2856e590d5ee14435eb719736db0095ef2dabccb9ae5ebcec5cb8159173913feff51afb97236d73897f5b0d96a93162ae5d28a3458809d385eab9d3102ba785b6d5eee04ba180c168d62c6dd047a130fe302c143347c00787c116f5fe6d3a2b47c2c54ebf0037190f5abaa40f814690e5bc03e7f996f00fb9d15396437c053bae32d7fe45680c8a96eb0cb56c5c2e14640ef7b83ac540f47165d789f1e97197bdc5d01705c6698f4fbd1c3c343d5a2cfab15a040ac56bb78ce164b6842fd6c3d5bd7850b3d2c561eac298a7dc0115c6e18c81c89eb87af0a60f398b18b8c81def1503b8c0bd1a6d8203d29d72e1178ca70a0722ba17179fe48bc40c14b8db4b803718976331e248e35778aa235e534cc2f2502e2b4490fc739a2efb4b8c59648f77a172ad92179770a62a1391a253bf929d92422bc482e9e84d87e37aed6c1e141aeaae703e10d15616c52eb31894aaa73804cd6f37c283c2834c99b0c5428336ab1503b8ef2674e609e4998e6ab85c6c362e18569eac105e141e76915019ed3057805a79b5d817817e4298f309af45df542f01b8dc9f642f31693e77973ddb9a559973b48f08b4e60a0a04e54005665e40aa7055d9e8bad29a8fb260a81588bdcc1a469d409d32acf9b24af848f31536e8355649b37222b3bcf96e5973fc981e02e59162cec683 (by decide +kernel))))
    (s 119 (k 7 8 12 0x14aa78270ee3c6abe92cf8e0685e9f15582da2d558fc50b0198c123dd16baa530292c15592dc63b6d6068c9e8309a630f24e32e75358be65060b8e8b09aa78b74db1467a6d8a5af06e0b22c32e5b7cf9eeb35891464d29ca45805c9795c8ed6a7764a8e9481a5ce636482d50293385be762c868344a00606b5c56c93daa45467c80533f8c868582413d790aa3ad4f55aa2065824154b5592ef317a92b7f271c8c59cd67b4172b07882ef372cfbba801db95836480cbd03965599f4b97c248026ab81a9609cbe002e1c598254a6b91a13 (by decide +kernel))
    (s 122 (k 7 9 15 0xdcee62bc62f62f7285865d315e8da242cc6595ac33540b60bf482d53d0fc2c14eb31a29df19adfbf206b5aad8c9102f8c87898af6a2b6078c8663a53bccfc70a06b5c572923883bc33d7f2b1c86632cee60fa19deb580f4b05a0b55a27f303ebe4709d4884c9fe60f55fa44665ae60eb37af91c162b613959dfb90c99657233582b1035ad46e993c27eb2bb135e2355030cc649679964ef27fb164a4dd0b21ee48e87816db64ab899239330cdb75e6d5d808ccb05a4dd796b74dd347656af478ca114baa996c3267895e675c654b9913791c171993f2f8c8fcb09ca6c4e26ba4efeaef6d6e4210fc9cb94d87cbea42790ab097c7f584d02ceb5e66315be7918925eaf03a8b436390e7bee5791923d86da0782d87f59d62b547e9fbd6693fcd6c7d6430281ad6d5a6d99aacb3fd6b364e85d4d6501d2b2e172475d29f7f3e840d972b9f791996b9a3b5e77c08cc8e0b86cebcf4b57e9a664fd1a79ea784df253e87d5c205be4cfaacc6e3a5052393365a4420c9848bb0ec6c5de596d8d46090490f72c4c32a33e94f6a1395b79addcd20623c4ea90eafdcb11f7c4fb88d56a88b81d2d2b1602948b31f8c1689c1690d8f64f85623391c56c95a05700992e474a578292917aac876316683 (by decide +kernel))
    (k 7 8 14 0xb588f6b502d6231a13052523fcf8507d2e2f34929d78954f0427036ac94569378bc59e38391e837da75e76db947791619cbe8e0a24eb3da74a3f1a1301ad789810ae246aa415b967cb16f274182b5f9489d7758ac59c9c32a7916b58654f85548b32d66b110465af71c8cc725c2d2b1e8364b9f81c70b95d780b796e16e36da0996ed7af3707592e099bf79d773d0d19badf73a54b0a004e3c6fbe160d8b0199f324a8af301eaa87199e8af0bbc921d143a27dfcf719970311828ed5bc164b6ad147ba9c588304d6c96e359ac45be002b568a3dccb8129d06134c4938cb9e661503832c4723051ae0b2b70ea069b56b35964968e98d0c20d133d6812c73ac569e4e988d691f4b14b56c340630191763 (by decide +kernel)))))))))))))))
    (s 113 (s 104 (s 121 (k 7 9 15 0x169b3da91ec5de2325acb4525f2b8e5429e383c8fb302a96b99a7dfce620e24c1682d62e4cf94479e062983b8d2b8cce7c067cfe02381e347c1c3247d56b5870d34172b922f13e35ad2b82f9436f0cf2e7ad22f5324c1273656e58fd3689dbbf96cdc29c3519ac72b6d17b1aed1065b2f8f964f112381a25c8a71dbb89ec3291377baf12ddccbaaf94cbb2c0df247d8f0b58cd2213b734ad06f90a13ba83dded98af33c6869645c644e4424e32bc7015393bc8b04c8ed5cf15b43126a32da40326415c813ce632a5f819645d56cb479002e4a2722a1a5625aa90f392f824e67c74598cf3c09f3572523b9508e639a3a8d06aede5c2d07968b8ba02e1da7070311ce44f3992e8f2489c87c7550a49f4378e048b459011c0f164baf0a09e8723a59ee64c7a52ae3223f0ab44ebdf567824c3c5f0b7cf7e175da5c675da67bb1eef14b9197e0c645e24af918aa6440c96050c46cbca2781ad78d2b0c94d8067b96442b5040a3c17cf2522c860a8072c372c968623358047f189342c36817a3ed48f127de0421fa44e4461b98224e7f28a8f323d6b24985a6e6a37555c3ad7e7a3e150e235c87732b0e7ba88e669841e3126cb9931daa0db9c0c933931f6549f4e7da42b85c10311927ef239242f301932527a349394e8beb72d14ef6da1575ad645926c02971cb85c02365b074cb7599116dceabe533bac1c464bf791dc968ef0491ed5cb319160a4467e27c62973c14862312685833 (by decide +kernel))
    (s 94 (s 116 (k 7 7 10 0x12d93f869a072afe741a162a906dd3951d5b9d8c79828cd03953f39a6c364a9e3d1faf9d0bc1a644f1cbdff591f96068354e240a802691ef5d17a311aa5b275e9e4b272a6d911aa29c2e46cb63d1eac9d0b5caa548884762409743 (by decide +kernel))
    (k 7 9 17 0x21048103885a305d7d1c8a86b8c4bf51e42407ca47a3917ea3df6b04edf41168e036cd1c8b3acab456f23c32f984a9e174344a8838499f2f450183858207223ae8e25a96397bf15ef03c09a289e0421a0d12c5451193c2d1a0d03c4832a74c9101604e06274747b8d06991b29dcc8a3d385354e9ef3538a9d2f468350b15aa70da4af5d5a95ad524565664dd307e8c2c56a3763bd1d625d0c4699d187dbdc6a28974371baba71c9502905d0c068a2785046ca146da61b5805de70faa858a76bd1c34384eff5c18a72b6b2a6e391a221c5e60eb5838ce08cd64cbe16730278912024a3ebc326e97ac2c53238c8ad32719c2e458ec36e24c9e148ce6a314d01a7091424050dc18f47aa090499351887083474e5401ba785c18f1448a3a1897631c91d769d2a68824c0f2a60771a8049eb0a4a88d8047b052ddfd70533b128a6709204c2ceb0abeb049514785826c6e9abfba5c992e395c02260b87ba4c6a31cac0113d7a3c71026ab846207abe5d8e4b95aa607a3050502d6b42f06735409277d3fac1787d59914d199151699870f43e0a8b5274faa162590c4699448802f45b2b2d170374b15e706844af791689daf460a8049568bf5c1fa89257cad17efbcc5f800b0195371f8db22714d8f12a792d11b2e1f897c88ceb84448e8705c661a3c8ec0ad23d4e23d1f65132e14b02341b73 (by decide +kernel)))
    (s 91 (k 7 9 17 0xc4a4d050a625c322423d8775824ef0c8932ac66ed150cdaa23b1c8fda32eb3024fda91c0d74eeb31da07e330f6137c9f9f2e560a0152c11bc0cacc689a3cce458282e57ea0391a256ba260624fc78325a05dd3aa3c9ad4758ad93832c85392d9327464a4e244e7a325aa3cbd7c23a64c5781d6a0352e453f1fae33818a417478e469b4db8174604d8ac18cc49d16db7ce1b46f6333ca304b82c9fc60a891278ce8b4492c83502093f1a278e048c12f8cc4b24b5e13546c5293819649367b52ea357bdd00e472590cf26425c14f2a04985325aa3ca82ce0a2e06fb79409a8d60758ad0240c49e3372c46393382b9093c7288b44c09703c364c639116f34ce093bc133dcc64580d9ee4c1277580d200729b87900389319a8dc66e072aac8b32d8639abe5bdd0ef3c8e541d61932c499566aa712248e58679cee4a259968ee64b3c896d5d51d683484913724f0e07eb8b9dc09dadd28de6d3724e8e1d1603406e1674642589311d67190905a221e57293bf1bad72c997214580cd6c71ad17b96daa5c070e4b3dbc3aad72b12c4723a1daf58017aa55b54e5c66aad340cb65a3e832b9f40cb1cd567591649f0ab959aa6d3af2e8f65a197a01351f9a2dcb11c0c16524b6a86bb0eeb250380d22ccb86fbbd09681cbbe5113872a8bf198e1870113fc89fcf1aa2ef34bf911d170387e925c53ecc52b4c468e9728050e46e3 (by decide +kernel))
    (k 7 9 15 0x1468504eb469cbc398a5121cef2cad5e06e6ca8d8d9512a7b1e168d9d8b127a3c74021cccf1491e4797f2c9f276e7ea149388f89da91e8933dc6f8cc769067e9f06741e24ef0a12d968ff48538ed96260f95efc1b5e8d134375124ae590acb3871da7dfc45fb581654e476a9374689fbc081982dccb9513f7e023418ae5e1cf578baed41a23f9b38169f28a6bb970f9c560584d7229e493bfe68b119678f2ee2029c8e06e3b4e32d49788a5825b80dec645e2e477fab2f449cb0ac33640c956e547b65476952db9d6d06feae4a312b1dae9ed506ddd4e14c72475c893960b45e33119a79740642f63867af7ac4b8583bd71311fab1de8cf13d9472c77a3afd7284a4cd95eb32f89916e348699133b511a590d3262c92f589766cba5b168c326447b6447c4db9d0c926233744b5cf6399645fa82a9c49cb05a2c468e1ef2f5a72e7eaf78d50a2c1797462391b8eab (by decide +kernel)))))
    (s 100 (s 102 (k 7 9 16 0x5545ad8018aa872cd706ac175e0562951b64a8d5c960d81639fa933c4755c2d9ebd97b9c9f6cdc6d50d4584fb85aafd461bba93d9433c1abafca2a49643b4daa24fee6d4e120716152159407259f391c268e2cc51e6002f4af54282bd7ed68b9f25b7d16bb488d543c5076f72d57aabb8f28ed795e6423aaf9754f6c9ea311b2b65af92c050e463b7a80f0bf7b10f335a9dcaf11c23dc29b249bc17a262fb5f64af34af77a85eac7803a1a5705ba52bb13e7ef620230d5158adba03cb3a78518c92d5e0e928bf4c4034503b964bf7e2b1707b50f3dca5762a4c1ec311de7076385311785314b1701a2bf7b5661924de0b61924cee5820c560e0e4bdad97ef4aecac355e6397225d60ca9d96c935b143ccd6c508cd4cb068bad7ee446a8ad135faf24e569f7012ce76a94578331e299e61aa2f05940bc1d962a21937919db0dbbfa708965c1e0d9ff5b0d86ee4c70f93c9a266aa353967d2276593302f0763dce6d0acca4ff4be706ab7dcc3a64fdec99240b06e5ded56f741370e05c966305cf1155f6442562cd15af07eb454a6a62d8faad7c24c78324d55961c93542cdcb35338365e1c526059c97b5833 (by decide +kernel))
    (s 101 (k 7 9 17 0x7cb6d5199c532707eb21967019dcb06470cb26a25a9da8f6c8c439d1e35c0cd419145a3156b669806b33c8cad124c257ac8bee495eb2acd51bee49529fd6e90bf8bc583c4b0e70a040360b44e05198d560849dba2892930c99720040343b856d5c39180c144f8646232c9f73cf001887481c15cb5398c57af03f1e140b919a7af8a3480c2f35ebc268f02688c15cb8ac9409c006a309a00435625893a18e68085500bb4e8748f0e8b5da74fbc53c372d122b9403a198ee3b87a2449a8770bc08074391da78eab8309a5de4759fbc0a4f3bf86a73efe1d16834e877c6787832b1532abc470371a2a57fbc15380a94d8be486d73e05133dae7812031759fae2ba5900b0b8c0bdca979381c4417430a608128f9c9a40f872270b8a2f87093cf06ac36b1c9327021a787830190fc7699cf8ccc5f81cba2ccf9983c8e5781170645160c5ee580c14b38049cb127b5e667395c1f323514e749af5cb8497a53c97e35325146b4371d171935ae75142699d0899598e73e32a478ba5c4d417c2c5ee200964bc565c2c5e34e246238c8d4eda28bc6b6926896e5dcd32ea853645e35238512c47e049953 (by decide +kernel))
    (s 99 (k 7 8 16 0x9c9775e16453c7820e7258a995ac5f7916725ea8b733c562f4516725873cae0e6a0b453b590cb2e5e21c74a2813b2ed526fe5c7c342f8b01ba488aa1357925d531755e044e06e7f05343bd9d86877daf0e49802cdf6b13ab53558a439b8dcbacf9ff7a285c321bbdce90393d9237c92285c3fcb968d646f92fadf315c0dc79971e3a2fd2e15480b39cd6459acd92dcffad1f3e1d3344aae5b8f87690e72e97c01681703cae668a7cfb4937eb21a6548c9b1f5b968a139f1508583e180cc7aad7f9e14598e453658b1cb248b723e2a159397c58a90b5c3d56bb4ebb57012e06238573e54280c1f1b404a2c144fd70a04fce7903f8dac8788f774a51c65dd7b82d0aeb2e714997a255c3e57e331c0d2b (by decide +kernel))
    (s 95 (k 7 8 13 0x85fbf39ab3902f8b03a65a92b25bb50be31260b2f1e8964e1331b8c14af1be5380a5093cbdae86970471e942402745c32b5931a501f6b2c8383f18223c1674ff203ed7f5c32a950a24fc7b36994403ed604c860b9d3ba281c28e18f61d2ca98a27099d8b8ae54c0910b454cf170be4b998e97884608935272a0763d9c55978b44f777ce13842b31b8c36ed7f5965cfc781c52e7e21192db5dac4981372d36e9e048976e674a73884499d29cf4a9b49bcaa569624d588d29fd64913b5f554913d26922371fd6c3dca8d03c1d3f99b93552272349975e0e93f57549e3cca93c7997d774ecc98ca240da9581685953 (by decide +kernel))
    (s 93 (k 7 9 18 0x365cfc08165cee5ba60f5165daa5b66af7204d5237dbd0dca4675992ff5c1644dd2e9b2c4ccb3f475ba529dad727eea32ae860b4593972e12bd46937614af5b5743a575a7453bf3462f2acf6a9f86a35ab2a6232c97076c96e75ef6a17c5e8b7ef8af602f3209a59f3259a77d8e4b71e56bb62f15329ae747efc1c739fbc2f6ac47034cc1ec9da73a1e2ce18ad81ce688b2e32b8593faf21b1588c542695684caadc29af5278aa76ae180e86caa5d4f415bc65954615c650b8654e478b4749a5dca9a9d76ed17781f2acd21e281c0f6aa1ab3c544887ae5c2a6a744ab8160b576ed3d32e40c2b05a99fbc862b41685703657a05e891055c8d2a2542d942949d664b84d0e156d55942feb01d0e0b4aed40f0921b24fa8acd2030ac0689d4bf066ee90afaf2da8b7a87982b968359b88e2bb5d5a4db7984d72fbe098500d46593ee13409c0061354ba846d5ba612a33c81702d6aab5403e63cf16af3ef39a04c07ab6128cc554e3cc4695da514bf2f3dbd7a3d7a5623555004e08fd603a1d8ed2d40a0a74058ac79884ac59828b7008acd81b97b584d03d2fa396769cb158bd46b56796bcf205a56232a68c5e272ced3d6c483ba5af654bfef8190e92a35ab13953f1893 (by decide +kernel))
    (s 91 (k 7 9 14 0x970955f12e7598c9b319a5c71ba68f7235a3df010f6be1c2e12ab9a9d396196e926e6b4cd84178d0d4b82a6e35cfc3a5a3ea5c15332f86b026fc20b11f1fb9e3c0a8f39da2a6c9262a81c56bb354d29335274382d121ca3d640f472a0d7f901250c947371ce704e4a835d051e6416e0c58e36be1c8d97ef3c95099f1f199c9e4465dca9a8f7359f2c81a46bd0e0b4adb6f179ec9fbc873951b50ce4b9a93fa72c92a11527f46973d1f69018d746eb06ece189ae4071a70a95d790c1e174384f9f435bd28d739dacd2e751f0e925973fd61973dd67b5472bf7dd52d2ddf3cd46ecf32db5a8d6cf3c5b3cfaea9c6c5ded1a51b5c32a66365f16b1377b8adcac2c0bc5bc5f8e501a04cd4c969955afd70eae8e6cc06c340e22269501cd4471cf140e6a23366234299cd4dae5ca9915f1dcc3b2a57c73366232a635c26123cd559bb966a55146a578d6233c936dee798266b8580e8ea3e505a4395512bf4a1d9a3858150d568e7903c47e0a9a567b78f23ca8108e033c953c6296a5df6bd9e2d898a4a9b97b5893 (by decide +kernel))
    (s 83 (k 7 9 14 0x168b70515ebdcb71c252682e9fc4a392fc02dfbe669d32e3a64ff10371d17090bd40d2cd23fab2336393fc38f2b05ac72562d40adc2557cc857095cc97c7ccd8f2ba180ed2e705b4599ed3091aa1c011d57aa2c35be94e6e763f52a5dcf47a8f1167c3fcaf2725de4b81c25c5128d1a7195e2fa64bab1a11fcdc26502f16ceecc54b31375262a74caa3e180e8723253592e6c35466f9e1f5d0c9686c8d26e6bf585743e2f33a91571e57032515e3d0c58d37839d8b31ea8b38f03d309172a2662bc3a1c8c3982d7185f2847cd63b1328b37cb1fcf591efb5fd643acc9722e8de459bf3fcbd39fc6d703d9a2c1af5903917ac9576394c222c78590db3ed7163b3e80b25b18a27b0dae714008addd8f4dded96c3643bc5a3eb21780e1252ac474cd138a23167a5d0d2b (by decide +kernel))
    (k 7 9 15 0xcb1911e1e99374f9a2d5cd4f98528e035daac8be0e434a9ea402cd8a64256c57f5ce64b0e0a2ce1325e32b95b4701856e973fd3f7ba5f9ba64f3af042e424e87e9449d780490314ce7c51619b4ddf83caca9a8d46b9cab891d3c28e036acc7a973d1ea0ce22ab156a26f87164e543549f038481c2f84b9cc708931553f70fba6d14a8cc9b678b766d99526f1cf870b27c0e877360b8a9b3aa13c28d4972be3156592d131b8ca9c8f17b38444bd225c704e8e031490818b612047acf20771c0a18a72f19afcc0235da74f4d76e02e654c2b69ac5fa9b3470182c2c5e17aba1c27ef2ca8ca9b8db27368b2b070744a9f8cc7ca0b48605d10bc2b8a4598f71013728b24711f8e0629a3c441e110f596d9e16ec1096af63cae8659c079b1c65cf94385b6f05f03b428b81385eac46cbe32a624d2b (by decide +kernel)))))))))
    (s 121 (s 102 (k 7 8 15 0x16b09abd28474ad78252bb182f77b6f4b379645362eb21df71a986d13c94d1f391e4db398d3a0f2cfd7856d5b5237d221abb561236b81c2ed55629fa0a0a6eb25ba7b0e4667af11a8cd3aa0902c8b8f157011722ec6212bd19add14d32e4767cfe3b37baf50a6234db1473446bb49b92d23d2996428a332c8fa45ef693239d8f94449f238198d8ac4cd6d62086d8ed698c4ad66b35dd6cb344465d564b4cb89c54cb91f639095a0c93a4e7be48b33866e994cb5ca3731bcd2629eb5a8c3374492533ec696046365320db25adc36d1732133b1a0e07b9ba9bcf69779a419271363319254f31b635af2689e68cbaaf12a78aad01e091e645631095833 (by decide +kernel))
    (s 99 (s 119 (k 7 6 10 0x31229c70217d961dd6499ac66f42d28abc5841c4809639d7aa23b911789f7aa64864a88685cd665e27b2f5df3f5850e48703053aba3223f94eb96eb329aeab048f7224ad4b (by decide +kernel))
    (s 122 (k 7 8 12 0x355af0c893f8c3689ba6ef7074cc72b4e8d42412c3344b5e3393a221219e7cc7691e3b68f127693adf37586d32d4b0da8744829096d423b51502cad169170dbe5b97db4e8a5d8e072a57f2d77c8b10235894f6a5a51447037075e25423728ba5a977582a065719970a2794977f56bb1cb9b32afb6d914bcdaec61a4bbacb82edb97c5eed7fa6f0d9e2606e5d8eabc46bcf75da1c73c1438430daa4faa5819f332ed4dbd51d1561b5006d2188d0b (by decide +kernel))
    (k 7 9 15 0x1b776f90732b5cf83389333c789cc2644e24d944ba5604e8b1c89d08948faad12274ac11225be11f55e24cf05a6312217f5b289743d12274ac0990fd3978aa93e88b33be4ce81d4c84b1262b77b8555264bf599ed44b896a3f492d178a7788c16533d499285f7c71f591755e291713cd76e35f030bbcc8c6e9021de8c33c72c71189342dcb0daab829439a599c161dd78915ace1c878916243e76923d8665d64794b47e224dcbc6d7634cf4fc0740dd66445a976a2464b330da5cff205c4bd16c95212ecde9428485cdcb21a17e2508335425997d9321264311bae0553e0732b7512e3cc1fbc5205d531355c391f6dd920bc0b2b2275351685e059588fcd5fb9aa41a289645da8f03824dcbb1fe426e561b479fa7071373294fef2ce1c0b626736d8296a7d9f4c960cf991315a5dcc02ca8392e8b94927064369ba8d2dda77a4e0d8bc49971db947cc0ba4e1e95288b14a5e24f4b1da64737e996dff9cd2c084989643f1c0f94ce4bc43dd121475916e9c3cc91275893c4dde64c7c44bb9f94f91dbdcc48742ba7dd63356865916a5f4d0bc0b2f74850a40b22ec6f9cbd1224ee6b53b264d148e65c87a61beb0a15a2402f4b22fc70305a628f249320b4fbaef9720ad154fd3f95cb81ee54fb1e2f9da5a9926d5863c2bfb363f034c8baae546b91e242bd06925db8160fc685aad9d16b173a2be95441297f955caec63cf175a7595e1b54412974a056322c6682e1e8b7ce56190a89be5dd80bfdc87a5917e34ad6b (by decide +kernel))))
    (s 98 (k 7 9 13 0x116b9f9376a6b31a65c472b5cfc9b35d8e421e14c6d175620cd3b58960991193a5e669cae5229abdc77fdbb5f5853466acde2a420cb3fb72f8cc57b475bcd0a1065c812d46595bc5235e29abf392d74850968d351aa7ced5ed68cd6d1e22f31cb1aa85136852fbeb3650a13351e34196d6abcfa7c47341a6d53f6b5c8ab9f3465f88ac4b81e205c16ad64dfd245e2b2bf4de63bf662b0a78e07d9223a2be331dc56768164444ec69b42823c5ac7f5be422f95de42903f1e8fd6005732f4789ef3a75ab1de60e3b489a319a3df29548b5afc683ec9de9b60ecdfd4c9fa9d6238cd8cb307d1e312d2b25aca4b729e55a89e0719020a0d38cc56a3e532e0ab5e341aa9d15f1902f895017cbf46795182078d002e3951820653dd1b533a08f1955103449e607a3c4ad7e34af1267c8dad0b (by decide +kernel))
    (s 96 (k 7 7 12 0xf573820b27b9e47458ede53a156e12b4c8e62f34da8e4c6c3450bec6e3c4ca4301ca97b5c0d53210213ac11d5812cd28bd7eaef7e6f1c22f0415d8f4695e5669d3de786d20fd225da5ce6904ff726ea5ed6937476b604b81bafaa0badd5c4e4c9ba95f75d8fd307c8eab79bc2ef74b9ccb49b2342e6b (by decide +kernel))
    (s 94 (k 7 9 16 0x34c27d7af3bcab9143549d69e8016819712d4b4da2a9b42fc262eae128315d389639eee2a64dab9f252836bc73460591345ba37ab22fa75a1dbd54382ec60919ac5d8129d6559cd5bc1569062b07a07425a968ba7a10a5cca5aec63ce334dfd46bed10fd58f9435d56adfb59d6578cdd3c76c1df2b5a0c494b1cc04544e0227a3bca1f42247835e0b5aec6459a5572f801922f832fd1d8dc78e9f1b143ec9d77a617f6452940ad18ad81a28b205ce3205c560b2b9507a375a074c95388ac7caa1f565588c73a209022c1c962ba26c60a43d1de67275e9de98562a05c94572bf49120f4655f28175562f47a2a16570305c047a2a1657a331a2d9caf751e64adb5063dd4bd50b0745de46ba6629a926707ea45e0ac795a6d512982ef30597e8cf207d50520d54821645ad7e3 (by decide +kernel))
    (k 7 9 14 0x4e7688ff52605f35e243335b560b5f2a7d8f195a4d22ed5269d28912759929709b1cd663bcd055d6e935d9de78735c8d15cfa1190ae32d5826d3402f32c8b15b4769bd79deb5bcd3bfaf9c8562b59bc108ccb9af1444951d172f5ae3317c14d72351ae6af7d1ac7766663568ef902a74ca4599705824ebb56aa47f22eaa2239de6d48b82d36b5345548fe44d940a399cd0a11059d34198d33e402529f414a58668f93fc7159299e6b40a47fb7e8960b1198d73f32b4619591745b97b911782ec7f9a3d89e37184dc72f1da75e8a6b32ea59cd2c81727c8f6b8182da233c815402bd5b811ae4cfdbc8b75e5dac43ab89c993b18249bc065719d68f5ea5d689bc040935c6659654f239aeab3492d1c4e67dacdf1991f576b15a8cc69df2208c32e575e196d598d8061819e19802307c689921137c8dc6634cf45927123dad0b (by decide +kernel)))))))
    (s 94 (s 116 (k 7 9 15 0x69c5e4d7771aa59731adb219308579424195701f8f5214f14954b5cd90d7c90a61b506a9f470a37a9e151aae9c1267cc76b5e83708499735af5541d72a7aa75f0868a4dcec60944a9850eb86d53ade54b3850f9c242bd17ea2ac74283d05915301f8c798ed23d69b96784148b32e597ad2c1200148be2fc61991f9ebc15045d8c123e0f798a2d08f7ae12600e54fc7a371a0722959581d1e44b5e2449f9d0bada54bcd97d3aaad63b5af6e645d6db1aaadeaaab68b5522f8780ca9f8ecbc1f26aff0236cbd53d68b44a5b94212c72990622896c31cbd7f590f523dfc3644b39aa9b2e6cfc517cb0484e9638ad42c4b21c0d32bdf9796d360b5a9c0d06aa8d4eea329b837af468bc9c3d77f5b272785f26bb9874b26cec9d526505978e8bfce80bd5274196a429192865a9c9f9634f505a6576a1193908351c2b9753c2ef0030d768910629b2d4b0582fbd8ebb5a9462b48e8589654c4669b1e981a0d13c884d8debf4953bc957ece9e54118363e56daa44a74ba08f4b652a7630ba9ba7b1de8a975c29d2b9a22a6233ad96d71388a958d182e1c0395391c170a14245ef0aacc2e14f58a890eb057cbd65411ca432342a60c2d448c3383b234dc6a8cc58f4609accb384b5070e98905686d3acab45444988e520711052342d575bd162892f6a2d1785a961b7b264c540ac31b71e6162346a8af1e1f70da543c11d8d1d6fd7d51f72bc0089189743 (by decide +kernel))
    (s 102 (k 7 8 13 0x9481fa0a9037d6cbdaf0e0984c16895fd7e8e87c9dbc54f36729a6df95898136bb2f062b74e69f4db382ea9b3fa647d5c174301a2546ba74b6aef3a3b3e94ef2bd4a8645e2c6500314bf5c3ade479650e14ecb75049d7016582419c660f06617c90601372e4bc9c1d01a7194029b2c18a5d8c79e4dae58e50a6ea54e1502ad9655d49c285785410b65953b9b236c9916bcc86e9c86e1fa7c16d34f2bcc8b7502f634516984a35a5d1614cab7caf7d3aa74f82d96812c6d92ca8418535daa990d5c1e5941c2b2dc1d9654c0623 (by decide +kernel))
    (s 117 (s 120 (k 7 8 15 0x8a3fdc4b0bc113c861b43691ffe986da272b44be160581e140890025bd6892c8923a31572ea71561b4dc221705a6689420ec806597bd1b1ad63cc3691fc1224a67b97e029f7e212ff5a8c2c1224faabfdad54fd6e4e26aad33ad617941b7af01bd7a3d55a0449a16a376b0f7cf3372ef906cf6a9d2727f5ca930081fac8986d03d0bb2f078bd064e8f4c53a7ec9de25ba5887277b55b73a28d8ec92085c169941b2d42b2c07c9c3d96c1764e9cb7f5cc09a90a977d5217d7312c4988d1379dacbdd688de985e2939b15a3b583464a258e42f7ae218ecac742e0b5511179660ba1683eca1596031db8784e7014cb813798e4c899026f4f2b74815d73c85639327f75222d0279580cc6e3 (by decide +kernel))
    (s 124 (k 7 7 11 0x1e73bc2408f4f2f33b4d0bc5699f660f7a60375ac78a7aeea99327845ccb2a7a2b6f05dd40980c463b57b8556407231c997653119616de68033add582ac109f4303913456aec7f91efd94a7f7ecd2cd55079373c99ff23ccf3ea3cc0623eb61de6d6aaed354e97d6e4f07ca042efd90200d126342ecb (by decide +kernel))
    (k 7 9 15 0xd2aa87d97b7e1cb6f5e3952e422b4627a897eaec7435cede0e8fbd550bdbecfc194d4c8ac17d5eae11d2384537a8eb12d4bd51daf4e0f549f00b44d81c09aa55cc2b9186db2eeb719aa7827093ad55ab82c32d424d1d8d29b0aa5fab3ae154625d8e860345038eda3a01252d552ba1fca84e95542f06aa878d7b5d962ab4881d156b82633686c2daae17db33a00d156b3af925dd54ef83ec806d5d8c79b4d3ae6b483d3f3c1d9ec99790a504cebb4d759a01319a3cdf9ea696d9a971ee75bd30bfd36433509070a849941aad96a4dd6698073453b7a8cbc8b220d8f10b34d9356bce123c5c9d7826eb343a3f3f5b2c18565cc52d5f9b6fc7e8a3ff265ce94685a651ba6547ead5896795029c3c08293a51e8fb27789615c2aed3a9039623bfb2d5b93518cf4842b9752fae158be5b6f05fa8336dc79a8d86335f9737a87875b550d86a9c487275f29b791a1705a315a932e85a0d149bc2fd6e972f835552ebc02ea368b42ecb01c2d77c140b364eaa2db31427f6cad769b45fd38e7d013b5b47dc742b0b54c1702a6e5b5ea0b97289813d1ae4c96046d93a94fa2f15a0d559697795a8ccc9b4d3ac0ba0d8bcf2431a952e428ccc9faa30eba2d0b01a0a8c30dd974ca3715b9b6446703366037940beae170feeeab2b519993d004c4b74ba74ec365bf5835542ecb12623 (by decide +kernel))))
    (s 119 (k 7 8 15 0x729003e2071cbd614f1a67467723c36853f501e3a31245c83668bcefcbea0315ac08baa6743acab1c8d12916a59ad63d1fe78250f1af969371dab7a1e34c8b3da2463faa0c29d978e82bdd68886801e268b9120f79d1b648624dd4369377add58ea1088b44fbd10535afc63cc143c8ea45477c8040baaa1e43555af4597ea134eb2bd4a940b90d12a4c025aecb1e679b3c8f8b22cb4603e4a26cf02699b2067deaa65f2f950181321e344841b4cb83381f249ba1e1369bd9016b5f272f818e5007af47e3c1a26cf6481fc6db40fe7f3d32cdd92c3b3c1f1813a2f94088c33f9e07096ff00ad148575901c8d92c7e0b2c55142c003bc94f68b31f8f46e3 (by decide +kernel))
    (s 120 (k 7 9 16 0x44e2d16c97502f45f249bb17604301a25d22790df20df296b7ac1a27501853f5c741562b4441d7460321a072295bb3489c0db21425b18cd1a752732268c15e88624d1a3c26e53d6eaa7250cb2d23dc26a9a71467cc944be576344fbd1053c79363b1a0cce9e9538d322d6b1e7cae9023de4319bf79318be53d2d6f9fbd41970219f94b26385c2fef54a8d6b44ca9171b5d38598507cc49c0f548bde7c8c394f5e408be5779338cdfbf122624e060a8a56a60e118843ab84ba487958a810ed0489f5603a57490c8b7af470aa48709548163b60308a689f32a88ab2555c2c86b5aac1d5207ad64b97aa607a312685824f2b4d4c9bfaa656b7c8315fd67919bc7ad794c12d79336260903cf28798f465765f2f2a27ebe481321e24a47d2ce68166715523189c26091e64c49c0dd2425b8ac93e8c707d3c150be5e53ad47336cb4fdcc07a32605ad60cf06391cc574e68c5244430c86746f4db281d68b5c8941ec72180dd540a896394a222415e8c16bbe2739d9ae604d4a1742a42a062590c4988f92f433910214ea15ea9e4d33e56035492d82c0ea903a24c604e8bbc85ee962f942922e8b1204f128ccc70341a89226f40bc5367bac1385e4e0d49f65861c52f444c2b018ac0c9af4b5a0322f459598f46e3 (by decide +kernel))
    (s 124 (k 7 8 11 0x7e40f9567152239a2a62c99734c99f2bb2d12678446837cacb750389c56aa80cc59604e8b3c8ad2ef2314a2489d8e060c29c2205679f3c0ff94e70d16234c9770543cbbaf3652e0562a1dc072346d89c25226196ad1ea7bc122783b1e2506f958faef244c5f65f3f7b9374b1113c1d97a34503b6dcee145b4065663e5ac80e462945a67cada6e134d3a0acc34d22fd93ad55ab82e1700244f468b25c8bfab562580ec743 (by decide +kernel))
    (s 126 (k 7 8 14 0x4e24a759560a8a1d1066b5a961b506b13464a835884b949dc158999325c2ce946b5d8c1289fad892bfa89774e9e4c5aefbee469806186d02f2a34406bad685d978356f01cb075a3a52c36c1d15aef295eab46aaaa64d15ac19d8c7699d5345cb04aa3190ed699132d4d33c5aa897d54231d17aa6743c8604c568ed4a393d523913d1a6d220305456f16d5f5caa240b42d6bb2f061b515ee54d9124255327856424c09b64bb9564d060931cbe7059604c8789e480565dd1122da3dd2e6ea64f0a8b1c993088624e078f294f529a45e6145cd14eef7a06a157e932510e48624f462329aab47a8a6ed9a3c87d95eeeb46b8061bd651d655838475a7e27425a96893cbdfead4c68ab4ccf114e62424c4743 (by decide +kernel))
    (s 123 (k 7 7 10 0x62d00da79511374a8b2ac329c53e9d6ac7db57b86dea8a61faa0ecb1e66953c29c34a7147a34c81715ba7a8e8619850b759ef4dd46b1c6b4b2adb20af5a30542e5654b9a65199933af5b2c49d1623 (by decide +kernel))
    (k 7 9 15 0x53436b370da43eac7380f2a33b9edebc38259d655aa4e836c1c3698e0a1267c2eb275896a5fa95f8719bd457897236cde468eb94aa4eb4b549d096a58f37c8ad7a0439e8de686dc1a178368b7bad1d3a2abde549a2d17d5896aa2abdc527dc88f5d3345d3c49e992a9fd40b07d584de284b0e1395a8df6fd7bd62ba70e675956a93ad3cf6db76f9f5c1e1b4c7cb85d64eb12d4b5552fa114cb850adc2c0869a67557be8f06895e42a2140505a9312e460374e9d08f3a74262f95ef02c56a65867370b4ef5cf30dba1080b86d39a753cd469ce14af5ee15a78572a0eb21a57b640785c17a5865e817d2c9c95ebab3cf565655a8d01b6dca97bb0de80619f5ebc93761f84976c168b8176cf568cc1708e87989312c468864c7a7ebc1367f056bab02fd6cb81aab65ea917d180db3014e3b7a8c759ea53d52746382e13edc085b5e946734ebaf31e8c3245ca846e4d027ebd589312f551c1bdeaa334d69132a7668929b2332e1404a4f16af3eb82d130439ef0da17a52536b4c7d5af30439e8c560f02be12af03894fd6e5e7b579c25eb0e1d61b57ba8c4b01d0e56897621e55274a3444b0dacdde94e9cd16bf0313d18a4579be166a5192f2419830da64f5aaec4c2db275a8cf9c246a5204509cd16bf03132e68b012f832b5adb3950a7505c259bc2f5a9d1469e8cb6897326142243ac4ba18f31540a712757bf38a74e7a7f5722274e04db300d219ce6e482c55527424f46a384abb397f4dc1aa4fab12625d0c4763 (by decide +kernel))))))))))
    (s 91 (s 99 (k 7 8 12 0x18edf2923d8777cadd723c4855824863b591fe304c8ab1c5ae4f16a74b14c56dd127840ccbdcb15dfaa65b0c8b0da618155de4a25ccbdac130bb3878667049d1a98ed6290322fb247ecad71b408a0c40c49f8f07b9ccdd66360619e21cc0c8f2b8ddcb1c817c7866b75e227c0e6b32e5603259315da8d735a0f95cb9448866a05e011fc6798a2c8d3963944f0c878cd1c786c96ae4ccb2406aeb4089b7020e48e65c0e6b126231c99eb3c78ac0c2eba9b85378a5cf2ccd67ced2c332d1699ee79ac77549d7e7b246b33ed5073588c1a3fc6e3 (by decide +kernel))
    (s 98 (k 7 9 14 0x885745bb78572a3af1247dbf10a6ab48e47ee53b853dbd864b4abbaed2870ae795521baa3772f6bb2d2691eea098da43dac29f8f130824af00a3f1e28d73b6cf0cc03e6a3528c325b21e6e34fbf2b0c06c357994500a65a6db2dcbec82f10108d51a33e6898cac078f6bc182e308ea368f9acf24dc32c58289654c73378a5ab8e62b2a6199bfd6d30a5abc54731c9d654cd980df6d77c20cf1064cb8004cf2e56be7af78135e0d02e6b62fa2ca9c73358ae540a14e8f35c6e4324f034d1e61b358e6693ae6bb5b2ca3e5596946d3804ca99b31acb235a2cfa15f1945fe46fc6ee5ee7a8f2033cc04ef15d9f429ee7cfe035cd6a305e1756415f1947926c82be31cb3c9e6b77e5d1b4d9e04f79cd7cad40005fc591e528aa64baa2e2b35bf9bab202fd5458d654d062331a35e88144b34c1755c2d5327114592956280d11d166b793a32c4b366030591d92afb39dc0b88e52aa746455f2c8f173b81754817eaa2c471ced46bd115f8340b9a9528b119b31acd44f2b8048957994559a93759b896233acb6827d56baa2939824af1a73cd97ab933c1759ad04e575e1de8ceacc69d70a66a59b1d9a8df9ccb2cdc4b119964a220b9a8933314e57ba3526785c8d4743 (by decide +kernel))
    (k 7 9 14 0x5a478299164d855e69c69b79180cd307da92f56026ff2dc698d2a19715a8f193cef2cc1e4663746e628011ca999619dcb572a6635ab90e0b6ac46ca67e2516460361b089e0b93c24afa654dcbd9579c0666f34160b76ed360899b0ccb51bcdc282139de7b4a82783cc48c4698d3afd4a8778666b71b2311996d5d0c12cc179be024d6a318666f80a96a31b0ccbb59bcc6950cf3ad936b15c520623fc9941cb394a3ca863f1f2f9f6b25031db2402861340faa2cee60bcb11cd76b17aae56aa031054e46e3c797cf8ed654c12096bcebe222f552695702f576f6a31aa4088eb4d7917cb240795791e0c535405e540b91782186789cbc49b8149ed78a40e35ca37a0f8be536ed4071a9195325b998aeb7e4df72796a6406b724902dab51b178d20d39ea58fa502ed7b572667926f84d7b0f96afbafc483f2e15079eaa0086ea05d552bd16359539ac4789e3dd728c72be7b2f9fc7ba8d744ed20f2cc604e8b949108e3f769773cf960cacc6e58cd2e72bae092c47c7ba6eaf395f69d9a031866e89be640b91953046fa6fcb499c29e552d59d76bb4800bb518dd304edd46b169b507c5cab175089ac95625276bc4ece47e5c2c34f24cd86e99583dd986499a0f2dd46b2a735b8ecb75bbcc852e34eb84d2e6e3b2dd2e733f2f81e676f01a6c03c3478d743d4c1591912db201c24f96525b8e460932d4c8e12a378a01f384fd30ccf45b59e60362babaa91f29651804dd40bc979e54e2c06e1f452523b2dc735873 (by decide +kernel))))
    (s 88 (s 124 (k 7 8 15 0x5a7445202ff563bdee44799789319a58fe972e87280d0bceb11cd6394eee48b58e54c2fd5c05dd4b9971f690ac8b71b232574e0dcffc94fdcf1aa2c52e791663d5338931cd6f9e39b1b8d9a1de746a6188c6b5472e5c8bb51f30449870a238ae6bb2fd428bbc9e669f2cf73f934598fd21344f09a6373c6acb9ac39e254b977c499779c3d9fc41d1ace0ece29b2dcb2cd9fe28b14c1c96c9cb22cc6c36cf3ee59b3ec397c9b0358e6cfb6e743bf92d588e6b0676a8a77d3b91502b13f29a9730a6532e47f952e0b47bf24b9857eaf4a1af7c1d89b1c5314ccb22f5367f8a3c158e67d97822cc67b4cbba58bcf8a1aa3c48eb139aed51e25231cf9e2775be79ded5b5158d59735f13 (by decide +kernel))
    (k 7 9 16 0xcbd5bc2685e1c06fb50356bcf8ca2cc72372d4350a35c4c163fde47046699d89825cdcbc5882b672e7035526f440a59b4fba52ca6dd01517d4fd663042892650351ad60cc8b71a0837e552dadcb056fbbcc81b9241ba96493382b5837b1916dcdd2196a3240c3b53afd58933d06a3250bc9bc041f9756be6bf198d0bcef6a7534856559538af158f378e66f5c891530acf24deef9bd46e2b0eea6fd2c324dcf2a575cde15c578b6ebef84b1d4b96426b0ceb26737a2b1c97abebc054dab7cc5f82ef7ca57c054c6b9573ca92b2a558aa9726ed5cd683b2f1217991e71bd16e980290bccbc64b0a04feb1990f925dca82fc532cf2242aa3b1f262fc5b3d861974916159e4af22e2f19b970a2b0475a3e7a288576515d86a7aa9de142f327c9b762b2e2bbacb32b74b66743bdaa070a839ac19c29545f37c0dfbf1bae7af5c8945735b0e0699e5c0a1641ba9e2477f06a9ad72a22f1ac67037a152553e6bebda69d72da89655b54568a3158d654f89ae4e6852c2933ceaa1c29951d65bd7725a54438d51704e0681734a8d49956e34af53a91970ac7a1c0b92752ea54ee7ab24cabe0d4a309a5c75e3d93ea7252e6b6e62365659a04ef8af4bd1acb35d590dfa8ac2b84f1cc69576a45a8dd3a2721b35c9dabd4e8129bc39da985ab5916a45a9d113cd3560a541ae0b7cad29dab46dcc06b4d2a8ae6f2ccdfa9e2e56135c2b732ac143835fe22a2967596468c839eae552128adc68d67588cb2348a35d4e0a35917a93ae888c89b99978aaab9ac9b31aeb2158e5ab9ad96166bc6723e2743 (by decide +kernel)))
    (k 7 9 15 0x16a3953f89ae66b1c870fbf64fbb97d922c49e6649a76e68933f6bb37fa65f49d68932dd3b2382d12cdecfa7b512c49b71f6b37cbccf04892976a3c61a7454532c4b11f13d1acde0bd3a72da2589314e9db996d8253f898d351e35b572ca743cc4b251382448eb91c4ce9ae43691f83f48971e634dab44409765d3c2689dc84b856d4fdc3689feb157ae041933ed44988d46259a48839d3c72158cd13d4675aae6559c9dab21aa14fb55389e23127c4e2bacc1e8d678e595bd4704a588acc77cbc45663bf1daa6b91f131ad966f31b99119d66344530669130d966ac615dacde77b570d11ad0dd5d9c26b2503c56b033b4ecf815391dac50d09d06d8e6f8512fd345f95596794e584d33ec4d663066834a82765220af1225e249335b56634c6947fab31bd7c1374e845ae34eb61dd6db58e45eb4735a7cfd4a8c3caccbe5d3953c663e26eb45629e242f31a4417b0ccb09b279974ae052355a9435ac94eef5a8cf3ab6e87791196c3259af6a75b54562331a63ef63dacd177ee8c751a266a8763e5222eff90ad132d12f5f7ba62b31f8ed576f00bec721d34303a70616937069609df818bd1c66ce2587331a67f84707a5e982d4a664fd36a53ff2697334cfb1e3866712b5601cfeb14d9c56810cfe302cb337c921cc689623066e9cbc38679a14e9dd2141cc17af5931f5fa8702b61dd6e933c64399f714ed30c96e81222ccbc4fdf0be7bd28ff32583d398d361664bc49962588e329b744166448c9a5331a834fbc9605b662b049e23fc99166327c1145c9614e47c4e06e3 (by decide +kernel))))))))
    (s 104 (s 103 (s 115 (k 7 9 15 0xcc853321402c8f0ade0c9fe01990d9382d4ac1805e0eb307c291c18190e6c5e2a5ef7d24184302c6b05939ab8e13e319ac42269d680e14db3294bd6807e7619aa9e0eac8e4ba481c2990c13492ad95ab1ad078a07504f9b84ac538d521cc723d4afc095e57692087c65b8f75af1c7860de728331bac8d1d38651d1e978a834ac06694a53c93a9a72a4b2182a295b9623b1ba9aa05ac388a6a05a0abe49c0241927b8a2cc6092eeab4816d5a92dc02c9fe3a2e46093aeaa81d4f990ec22a02e6e3c2574914c0c15070e939981d17634d5060c1491335f2e06a9643757521d883ba952aa021d84adcb118b3040eb7f299c39ca9dfe951c134d453adab013344d9c8909d6d4c5e648e5b566c978a8a6acc32d50581723450cd8c0ebb4ebfa4eb9d781cb557e1d111c68b15e531419aaa75c1603f1a5654c9681e47a481f8325a0ac344880a10d060b546711eba4812bb1e33 (by decide +kernel))
    (s 116 (k 7 9 15 0xc495e6368ea582d1e998439a96233ccde77c043d952be523e68403302c8f6a0a1699138730543d97d7c6958178331b1799e6362ff19e416c0e5604d6c3a489d968f83a578fcba4a902a9e23959bccb21a0dd4394a476180c7598388dd41845828775cf0aaf160210735a3737c9a3474697eaa730c582e841a5763f4dad7652ea9323e6473db4365d3e1e458575905ab5e8919dad56036aa943823ba67b694f989c2b9ac06e1ea799529158cc60a9220465dd24703f0b11da680a5948bd1d8e33e34ac4bf4e5eb9b135f299f966b12e1e59ac398cd3bd8ea4494503a9743ec9d7b1ca4b6c1747a3d530403f1a5654d942f01bc5a227b10305a3d4b13356b65947a908ceb46c6b91399755cac2c0d076a47a04417d2854d625fa8922d8c9d6a9ba29bac3ae8b13c0c39f13 (by decide +kernel))
    (s 117 (k 7 9 17 0xab5c19cd6ce49e00463cac96ef2532cd59bf1296b973d8e6b09bc7bbe94c797820324d9d1414eb0b19ba5b0e94eba8d115867af7253c59cd6b5e2a951f4b477167cac06d1380199ef28dea97362e9852aad7a6ab05a659d735896ab63325b83be8f33ce4ce0345049ac162585ce4cbb135873c45bacd049b7803ce4b91a45fd2a7c91d781c6436282dc123de4b0592f1c8d22f81c65cd922de81ad212dda6eaab7a0630e1d7890d02e0725aaab721b24c8bd664f3adc7998aff78178e8bccb24f96329ae73efe444e094a55e0cac7315ec1cdfa3bde9e67c067fb917c07dfc38c0becd9c8603e5aa854b15201256cd55544b9a675ce6aad6992e6f16434f987249c11720273259d644e6b91a2a2d0d568cd01b97693bd8f75aa54092a60bc275c16a5aad16e45f00f78c80c3381c7238cc12a9640f1a7093bda69d516e20b018e63bc1453f1a207dcd55deb951a22582da1ab43ce099d305a7c1ca8019d7634aeb20795bbe8fb51cd1dc58f2b01a19baa2d12f5c09c60331ce6725cd56abab7f2a127e66878f3277b8e8b6da1444821565619221cdfa3bde9817a486039182d1cb37b18666b864e991186b9f1993be47458cd224574a014f44d8dc735f13 (by decide +kernel))
    (s 101 (k 7 9 16 0x296c9ca47157aeb9967b2b7b0eeb248e5548516fb68f5aaaceb2ac12093acebd10f1d78f353aeab52f14efabc7319d1856230495609204fae0e9715874a5427d0c738331828e6ab91e578fa8e6868dcc78cb7360f79180cd249f566e2590dc99217b264627d0c4609abfd4e9b355e0d1aa5bd1d3ad7163cf1721191763c484d33ed3414bb063f5a12371e2e66725ce465347857aa6c6134aac18fd569991e6e246039cf64ab54f1e3dec645c66b31972785b248bd092c4614e944f055bc38470a5658775c66af710943896164aa75bc956f539ad56259d7cab7dd6a5fa89f00d4c8b96da259d755fa85f79e1030e62311b552965aa21ba58956ab9a6fcc9472471c91c67767bcc8927352705925a8362bd2683680d304cf7520021db30562d5baf3205894d33ac32b5c3345aac108c96e3e940e22811d7035c8955644e46036a8438856bd2d2c8e69bf31ccac137e1d35cc9e161416ba512ceba522ec735a2270bf948a6b8b40336896b31a77e26682b12dd309b3d3b2d0d699594eb9ae47e3 (by decide +kernel))
    (s 99 (k 7 8 13 0x53c104651bc01cd566304dd75af8d046667018a89e0ae5aa5aaaa942b814311da78872a7d831b8f3377d2c93819a77d515f24e28b319ed8502e6591e168f63a5fbc7204c8f4b67a1856eac9c04375ba92ec40c462cf322df0650883f8e32d5554ab5aa89f196ad954be3f5d57e9a2aa5aceba5a3c28f7aa5ac2b750cbad56b5f1639ba99b55cefa3c7375559566a6a83b49de25a974b80122cec66322c3354b46a270ac168d313c168f021cc51f0cb055bc3285a012048704a86a5ba82877e1a64e8cfaa12c4643c4a644635e38a1ee782d55e5cb3e665e36a8352d569bcf75533c4b2382a0c462cdd68b34fabcd4d68788b35acd489066b89d667b285625d8e6b (by decide +kernel))
    (s 120 (k 7 8 12 0x2e268a02d6a9d39aa16ab5960ef5a5605e1e73ea078522b45bd4214f657ac28c3e513c1f574eb52305bc9568cb2b5a57e5a0c95c6ad1c04d48d6b1489d539e2589e9fd74f41816bf5cbe8695d8ed466ade47a64c96a6b3afd708e88f2c9d746089ac2b0cb5f47ade191135c8d540b9e518a90af46d9b1a7a1a5625aaa1ee95af973347c1d0b1211a644b956b22c520b25d0a3f960f404723e5802a5791eb5a295f6286958b3 (by decide +kernel))
    (s 121 (s 122 (k 7 8 14 0x31389d2d86d8e3cea54cb8c94f55903baf87691a33c96008c0ba521b74e9568ac819ae11929f638b4184dea52d54134dfbee6c3cd2658b67343ad068d089c8c9357c84503f49f2cbc3766cccd249abe4553c4d446cccd99a4d4f9dab9634f9e0235a729d2c3d97874342c920a75df300d6f1f8ba2d4b0cc8c66ad1cfb1ad76b4b67c4cbba76a15a6d23ab232b4a788e1e267d558ceb5cd290c86d011c8c4b1c8e669bf75c88823f0e98e489cad024c16240b616be1b2dd7e581ca58a4685873 (by decide +kernel))
    (k 7 9 14 0x1720a6a67d5724e092334eb2bc3257c96e28b318296d22e420e8b72bbaf16b597355a0b45c2a04c5355a808745fe4f6b53aa9d6f9660933870eb5556eb4c96667c81d1725b891c655546081924bb9268b5ac9415bcebba97379aac3ae758cd2e5d655ba95e134b84352fa6b11f2c6e5b84ac55d52bac95f25590af8629f285bc78a61364b8194d43eb2441a2ae4886c8ff29594d14c5361aac92e0745a2d50db8e60706675980ea6de46b4f335436e6a27b3334ad32263966f0b00726de46b4d4ba4a1cd4899ac17498ee81d5a99d10bf2c875966f4a1c21dad558ed50f594043b10375ac956aaa5c14dbf920c868c0b1a56e58af1cd29505daad753c8639450e68b2392cd349ebdcaebacf0cd768cdfe84bb1d0c463923d254691d8775c4d2097f28d0e68f4ac2755d334b47aed8d4b3a485675827525c350aeab3cfe5f215ad695dd655924559bf1c560b4055f2e0d3a1d3e785d6b5c53a5e3824eba0e9385a678e24759ac97a4c73bac86a5ea68e57903beaf1c8578ba813a09588e95d78f35a8702e39e1b3321d29e52b72c330bc42342b1e7554aa10256b5d8c8b (by decide +kernel)))
    (s 122 (k 7 8 13 0x2adf4799564156b0c997e25bc394352c143b88f96520433c42165370f1aff353ba6469d162364b918174b0b8d4f75a4491a0d9211742226192aa6894b051182cd0892321a0dd46ba1e448a8a85aa48f41a960b3443871d49bbae968588f567b8d26ba148c6b09a434efd53bdeba0236c9de44918a990f81c52e32a7866a9c48c69baa94a6876a136699deea44c3245bd6c3a50cc5500cc51f30ca1ec332f94d7e90a86a5ee53374cead6ab0e2ad76ecde80562309a000f13aad5723218974a399aefced200e98261b52189675e2e4195bc4807c31cb6404d33bc7277b9e74c068e6ab22d867925ea51d29dfc04b11fab10cd12c13551c1cfd775c3a18cd012a00b6bd0d38a2974bc7cadc763 (by decide +kernel))
    (k 7 9 16 0x52d91af18eed9c2c4ba4a6586078d5d66a4796e671e4a81fd9aef44831223a56aa37dcda3e2faae144712ceb2da0782588086bbacaba4adf0782413554355b83e1cad1e471ac70b419ad24c6292075896a58e4ef55c44b3beab14e9ce84f0ac7247c5db89ecced239d19b356504ac46395bc1255e092155bf05ad3e311d3b5bfc62149f372d2b75757e675e969479d6687c335c1c644f46e6a6a1cd040c92db5820c527b68625d5663068f04ecd07e675e94ab1ce0e4719821d725bdb55432ac73834af2bc4381920b5da438db68eb5ad7c6809e8ccc6093bc72473a5a609a0425be26cc79c8dd38ac772c53a347af208e96816bd5044ba1a5603348e4af4add4b6b1e1c4125d64fbe559f7eb85e1b485e11cd9989643b5aa35c01de0763d7229d112d2b72d5204928585d3d505694435af9189743119e59be297cad56e5d2a6dba66ef495e8dd52faa5ae96156b475b9a9b3aa5bc2b2da8775aa5af8b1ce9c570f53ad6958f3a55bf8f4ab7897f7bd60c46a5e137433713c87eaa12f72c4645d8ed2a7d24ca408f2d0ed953cd234e92a7c8e5d0e423f2c4b6534816b911204bc1b2811ca80d629d39ad0399c4253970b6afcbc050ec6e324a5f200f23e2880ca5f8c8c0bc1b28d6ca081c4196d34ebaa588899569d6a4683ccba9f1cf4ac14a90eafb56b04c8d2879e38301ba91e92e5e095438aad6943cc8b69a45c14f255983a295b9623b1853 (by decide +kernel))))))))))
    (s 115 (s 102 (k 7 9 19 0x55a8783753e15aadc87dde036a989c00a749100580dcbe8e87833d4f214ecb850f86cb0652b171da075a42d52410f51ac5d9614f86888d7bd698ad7a018304e05e0c3682c98c8d32185e349a1e1fd35a8099882d0b548138f83da918947983da90bb2c140b86d3182477c8176498e0b42f1066994ce7302e8b45d96c5c2c78f256066925ab5fc86b904562666ecf1c61b311a8ca21e08018ed5ad0b4ceaa16aa1673026991a6037560b021745d96036059185a859bb2dc034c82160cf8749cbc18d9266bc80294cf0dc9be78a55c98136cf250f4a2cd9ae0c2e5409d160a6302c6bbcd173640bcab2e9c9a5f2a97813a531ce5d3b034a51ac79a86d66f048487a5cb37cc1f0bae74954e97c069ce51b86d72710331e8cd2036431f2deb9d2780d304be7880b02765aad92d0670f1ee20d6cb80706355b2d19aaaab96e0cf037db898e7205d560cec60a13646b40ab4a923d84adcb21b07058ae42c48c86c1d2b11b8cda4479b838635c9365c69c78a6f96394d5abacd6064325804772f525b4d9f1c149364c09c78a6c98390c46ab5c685c2a1f4bede9589ab31ae1b757031321aaad5558d33f9aac8f4b6372fd223700cc59be566c9d6879d2407e94bdc749a3c0e091e60a25c7949018d60bd0cd2a7a1e603576a5603a19ac50d646bb4e92b71c17cbca35c28d7b1b8851eeab291e510d76006e1198a46ac01dc25765953 (by decide +kernel))
    (s 116 (k 7 8 13 0x91ba425f412d05a19a44903c685c644ba1e0ccf2cb459802f16512ef586d3085fad961b496c343c409a3191f8d0b25be2cbe194d00270a727d60257e302f061b71c3f182d0bb20db8a17640c62c06c012e234032d0d0bb20da87833e1da408600b1afd572f5e3f50a67980c305a3f2836d1e0aa588e92006b980a60350b8f49d1b2c0fc643659531c323e355f112ecce067930e58d68364e9e815eeaa77531b973350685657e9c172cf9a5e434394a0ccce4378f57c091e572919a55e3407980d7581e5624c3294e4c3c14e8098a74faa830628c4763 (by decide +kernel))
    (s 117 (k 7 9 17 0x3e68ac7158f7d851865c18fd6ab783a7707eb92c16ab8e2ccd2016bf5a075db7408b239c5324da63982d59ae5e164375b81eb9ce55cd7045c970f307580ec695b0daa7490a3c014d16317ca000b3ae73ecfa5a728b3e1c2d594d50075af1312039aa409ceabe359ae90203f8ce9fe40f39f00166e16081734e1f3e2e59d37e6d971cbe395c3db6e960816033ad2be523d24cbd274b1ae86ad1f49c56980d254ae8b1ae93497ae64e93d5fd50c077b408d37d8628b3bc3347a33958af4c0aea19b444381c9799d6e0474ad33bdd30344d07a058e034afc624e0b21b879ca8aae1f640f54b5832039e20b6099d705b0f9debc1a5653497af7d17e9c64bd57bfc7038c9e6ce03870ff1a5624f4777d7a197ecc9e4385466597a03d4739861f0f4ccb8139d478a33aa31de73265c870da8d47bc2e37a197bc816a39194dc598024fa2fd2074da44a3e4b46624f974927e526d95a05d570daa132b27f8218938182d8459e1ca1167882674d66aad14501fc6aa075503b9792689826e32267346fb1e901c2f5e312695a0f56aaad0f345ba759aaecc93dc51fd9e38100e468b2424e66d5775966536e981c3235d6bd10df600fca8792c49a3335cbe4f55ba8971a3c91049637512e1b68b84b973660c94ef122ae0c6bb0036cb2d027f9a2dcb75afde13ad520781c89b8d92bb68b950203e0dc4387123d7e34aecb (by decide +kernel))
    (s 121 (k 7 9 14 0x7a55bc1f5355635a83503e1822983d16b5b2c5724fe639e108f04309ae0458d2b05a3f33071387335201962e521c381ad48d7696d4efe455be606c92bfc2d695f2d6486f923e223c64bc7c70312705d244b9f7a4d174911d25cb01a25e54af716956e23f095813e533a3236521a8cd4093e192de5dcab7dcf8c47c3e521be046d5ca8524bc63ca04da84624e0669fc95fe12b5ad060b48e5b56bc0174ae2bbbe723d16633572ac90dd60f22514577cf9fcbe32188d61a6c667cbe392e06230570edc569d09fc7c791baba956c95a3ae437cb3755b07d3fcb11b25c6ea2721075af1a56eb455940431381725b24ea23c7c7c305ac992f014c46e3e5e3e311c0c49a178a07583e3a78102a0e8b31fa6942bcca1ed63beaa0c874a1c41638188f94f243c44729092fc40c49833 (by decide +kernel))
    (s 125 (k 7 9 14 0x37983b290e4b856b04b9786d3004609ce6436e9c981324e92db1dcae1e14ac726e7c2b5a8c26b8bcab7caf173d6806634af56009c3bee54f05f733dd4f8303d46eaa8d1aaf87238443882f59eeefb609957292023064b3dc28579290c1e967969a558146293181695ca8f722764450f4b84647bc90825a9ccc90f4b81a2600e23100234b4ac554f243dd46a8227591eeb5cc4910d9738a7307b4009e4ba1b1624f46abc7a55af4aaccc653478e145e519ce541aa333180f33c721ad588e578e4b78ea365e3b540e46d34f69f32fb5eb001e8d02ea0467b408e7ad49329a071104c8994d0480fd4460d8fe15a726e595695a227e1008ba0da481c4113d1f656ba320577a481cc6ca8de56072590c49a0dd48bad027540f23124b7ae6036ab8e34f15a03e2e433da8ef11e207c44624ca6805a26e07ca95fea24d0695813557523b943a362f1d08ce4bb2dd4398a3735417b78f800b81e20a05a0aacc609508c01a6301d2d285759cca0e06236575e391304d5068dcd50f03219ad0c49833 (by decide +kernel))
    (s 89 (k 7 8 12 0x369cdea51a140e5e1c97ad1c071d25e9d565e32cb8e05b54e335869134af47495ac0e6903b9c8bc9614ed27479a44c150bfca5ee785325b0701acb796cf3824ac0ef5a39502bae074bd6bf1b0df297c4d4e00d0e1f30db95d161360ef94ae92b4e92b5c066a0a87893066a59a7d4498f71079ecf0c4ba336502e3b54a9a83312703448801a0dcc7cacdcb69b300f924f0c1989342e4b4cb94976518841b62f4ac0614d95126746684592ef9565d3327d16034fbc9e99a2c470341b292265485eb0194098934afc6433c91dc96906aaf7373d692f2afb32dcc63234655224440f86ab0793c0086ad06bb736337b4833cbc414da2039a83331e27972ff2cde06aa075ad2b42cd6d9422301a0350a8be1d272f10cb4925dda630c04ed6f6519a170c870347bf2c96220624c6b (by decide +kernel))
    (k 7 9 14 0xca1b41954ab43685342e06d51a5e6c502824d0badddd70c214c06f8d8982448cb541442dd225e4fe5f1a64460ce061b68f522da1b4d9804c83392fd6d7bb99fd64723449a16990674305e50da2342fc795be53397d16085365ae017251145d242b98fc6cbcb6ebe51103657ad3395c960596418a905ab5d18210b4da0cc861b5eb74b2a1013959199f024f4765a8d5154b48953893a54490e8e8923f8cd22403853648ad0182c9e43c62342d92017be50ad92c3681c405334a310bc7658adc4b7f0393d1247a1b2c1f131f27142c49f8c19f0d9682a5e04e106516a0d2bdcb347adfca2019826470395b2e583ad6f5c97c92014cd494d60714cd60f4780100e5643c52f5a7afd51884d94aecbf181783ac82893055da1423e161b40b8ed1240e0b42d140bba49681321b2a539765829e40f4dfca8625e330786dd20da8931f964342df279f2c8ecae5d964359243b2066c5e658f80d59963e699a40eb5c65128ce03258b1268b889711824cec361a1c8f103d1e20499938441a40e204841b0da20c985334e5e22ab42d96524358f15a0742e8b0cb892e460351345a248624ecb6583d900da3fe7ef8198d683699742c19f0c12294bdcf5a72749ae6ca0217270d73026890063864ba4c1e99e3cd34490c138a95bd69993ce52bb2e8b02c6b (by decide +kernel))))))))
    (s 121 (s 99 (k 7 9 15 0x6d02f4786da3d544ba1c46391c91e63faeb225c4e04c86ca392391624a184d03ece1b40fb388c8a72636e6c90568698ad70acc32226facd1e69d98116a0b151eeb791e3973e8093b4f9294d76351e6568396724ed7042a77a265fa4ca49c72f8cc66356b31be91262933c4847b4897b188c39e976a43769ab0e316a36b69f3b3ed56db3f831ad0170b25341b68f21b2b8bda4c7144ec6bb4cbe5127291e4847e341c0c06dd723db935aa476ee23556ee27bcb54d60923e55b9aacd664ec7e915b3b5326e8aeb549b5d823c430cc6e337aad8c4703adb67da719d75b48acfeb5ab6b35a14779532d75a7c82c8b79b05b5e968ac5e24ea018f490fdab9f1c9b98160931ad7a0d2521916dcd0775ca5cf05949736e62983b708eaa2477d8c4649fbcf6fd3978d0d95b9916eadde68ea44dfb9d3a916b9dae6b32eab656e79e4a645434d544f1c9240b9e60a635b8c58118d3025c730ca8d621f7ee190394cde68d35dba58ad0e7978590c1548171270092a786d80239ad73cb55cb544392a59ac46dcd078b0bbcab5219239f39bccb05d3c494bdad0b (by decide +kernel))
    (s 91 (s 102 (k 7 8 12 0x8ccd61eaaa9d2c873922daf339935766cccd4d9ad0a6da40f40b5d09eeea3ddc956a023dd6293590f4b61dd6c9dbca6f93b79c9b324ad7c347081375a0d4b052da6cf8e537c906eb25b27559bf0d92839ac163b8116d52ba76e9b6b7e4b6efaa6191acd9f0e16ea722db29b7fb2241c537c91088dbbae9fc1998292506b4c169507e5d02188e5377a8f9b039cedec584d1ae430fda02c15c12596065365261ff2dc6ecf8723 (by decide +kernel))
    (s 119 (k 7 6 10 0xaa4961e2979578cd48c16966b31bd78e40b766ccd7239919258e558cd48ea99a81f54cccd9da44b92dde6535ad38490c3d4fa59bccbc60635535c8fcb24924abc4cd7052d6b (by decide +kernel))
    (s 120 (k 7 7 12 0x62612a5f288d179409b2a9117a2e18a5168f11c0f12b5c53e58cad25655d242b8973ee5c34c0be753e62914c5e0f83a1a9522050e8b1da748c33d1f195a4ac8b0541cac7402981d76d3682e9677e0de7436d4ef4a1201334893862981b531190cd2f9239a7877591f66ba2f1e29827c12703e583a0e4b (by decide +kernel))
    (s 98 (k 7 8 12 0x33599182cd09dd74f12218281e8bc0863963a303bc8d71ebba7412c3988dd9b3334d577c9cd0efc335202589d999b33491dc8d335e282911d54b21cd617e5c107c439bb3c66b143bd166cc46b4ce6dad664643cc853348e4cf31b2316de28d62e5341cc8f68a8ba5a28975976e19367c330d8291e6b0be205e04d1b3a6623f2f1f3f1640d364c1e418b15a05f32273bcc839d6647c3456552222189743 (by decide +kernel))
    (k 7 9 14 0x12ddf3952c16d6ab92b499ee3c592714598f1052e6f3715265b629d160a5c056aec9a01ce8b92cd68f71c8f968e6981aa9d5d15e8a65d4b5af1bbd8edb4eb141759568b4afea19a4352dcb2dbe4e34aca6d1e8b7569b49b3e5a1f1c39956c9a3eb34392cd4dbd027cd5c72c7350e71cc9261de3873d2c862379569bae1fa932fcbc5a45c92b5e8b8a68bc7d245a2c926555e0219a9b761a6a6cd99b0dec9b33bfcb353be8725c0f95dbf1d56c93b7e3c0e76f1cd64bbb374c03664345358292d7243a1c8c1417cb2a9cc1e2996d05f2e810d2b11da4cf76f69366cded48f43a55af113d56205f1aa32766cced26b559b345ba2be16aacf4f7521299643a1c291f4f2a19aa5ad675e2c7e52aeefa576eccf16db5795743e524f0aad6b318ed65663a9b30263b48f43759efa577866eb970ab525ad2b22eb2e117571b53ab56162309ad41cbacd59bd65cf85d290ccb7cd2da40ba9aa422619964945a4465a9753694bb651e9d2a9311dd33509a65f2d5ee752e1615799add6c359265a2d56e311ca628ab0b94bad2e163b8964379b14d3c4a0b619d66b8b919e7cdf37464c33504864e9d175633688876b55a96f945e3bb345e39b33576e6c5a66b39c23241f96f9e14311c0c72c99e6476490b52384d02c69e17390e4f78a04dca19705eede63287376f8fd550e6084743e1c8e6b (by decide +kernel))))))
    (s 93 (k 7 8 13 0xb9f11993cd5abe910fd3470ac471933e727592d1c2b75706322c95009dd4c8273da4465a2d22b1dd361aa4263119e158a8110d6ae46ed41675cd61953f1337997899ab1baf1e8ab325d8250e2021a2e6759bf0393588c49d66b325d668f63f4b9f402b159c9d645b8d2ef8bb53992e8b8c88e47cae1142f11d832ecb75e7215996095ee435c68a54ceb0cba88c32addc7239af72cb47b3ed2f305b210779b389fd3b475fa44e65873126a3c432641589c95c4654bf032c8be546f7410736c6034888fb589ba7890accbdc9ab8c86a9e54ceb9aff24a54a2dd24c60239a71acb35b8e47559a5563b88fc3260f3ac446ab5462c6aa4713ba89ec6a4dcbf48361c10d4388cc99d780268a8a43444f63a1e254d2b (by decide +kernel))
    (s 89 (k 7 9 16 0x1959654c013e045fa7102fc04624e46e648bf0d95ab2264dd324a9f8d8f8b9db8e17ca5d94823b5b1cb18939ad925b6c6635b929f2b0cde086f7d4d76fa5f8c5b4fd3759a60b4e75b4125782d9a4973cd384b413e2798d33cb718f04c1614f2ed2fc3cb1763227ab57a3b82d62666237cefde73cc8e31644cd3e0b7f5b64eccc29f0ff23dcf6f0a3e4b938252bf529f35e664ea4dcca9a8f966f23c2b91f385d99912f21489a4cf4836f57224922897eaf35ee68887e5e16238552e7c859adb85352b89c49de48e2499a4c11ee5b9d13bcde66b9c917c47bb56dcd5772dcc49e176311a4184ff936e21b9bf7dc886ee6df8665b8d1124e115192dc5ad63e281464c1724c89d6d36f39567c4fcd95b8cdf9b9ed7e11e27eb7399913650a7c399be7ad6a9178aa3d59b572334aaa2bf7064b21d17885049f2c53948bc97634fb931168b2188fc703fcb77d4d1fc788de3b739ac86f1d43771190d6ee27c558fc22f35aed56377049179acc9d8fb25c5a355a9af8f3139f4b1f347e623787f91134d5b6d562d116dceebc66b911fbf06ee7b5fb94d7eff936fc36e623959a6a9137ef2bc39acb6f111665d56c913f2f8f144e089372f1957ef14b02351a272566230dbe3326cb47aab96bb48785da6d2acfc5d604f195aa1922793f8b124c89de7084f23c3f321b85604fe049c0ff2579265377c932ee57b97e1069cd21a2d3703c836d2e5d655dad26f07e152dd6a5e8dadd14b1e3e322d6b0da65c839ee14f91e0a9e2279a3f769a697e6e4437c84674fd2e764c5082ad8c4644f15bd49f2cdcdbab228f9bbcdb90c464902b1916dcd2b (by decide +kernel))
    (s 83 (k 7 9 15 0x129a89e6f71f64c8f5fea7215953d5bf4e97ee74f56fd1d64dc968d7b513da976e3214fcb2a6169358bf9b9df1f3c94d395e5f1c53e1c0c14bb92e2953a2f95c60b4016870c47ab5eb9f232aaacceb71aadca6c53a2e6baae54c38d91e67c49f3327f1459a66b81826374f3ac32a4eb4abd3c0aeb91e0aa7cd775d56b5cacdea93265b59ae46a324994df19e3dde6423ccd163242355a6535c8e061ccc6d64a987cdea598db2f25841dc47899bccb79b6b2099b2994666a461cd4679ccb266b0e6273cf129764d9a78104675b2e1e75e309a75d69698a1011e35973c4735f832e0624eb2a7c3e570bee42bbad738b3dd59a5d2cf159a79258b2bdf243767437c86d2189df385e3dcbf36aebdcc8e064a756b6eb2be954b253aba2bff2a5b96f96dba7932eb959ef85c3374eef2ac924dc974b52c8b8cbe68f45e245f8d6b349d7220658ea4e5b839b47d1fc654d2b (by decide +kernel))
    (k 7 8 16 0x31a434eb6521eb5385c7e990d13db33e66b619bad1cbbacb697722251194d26f74549accb49addc86953f4ed3a579fcd31a35c52d443da527630b71b14da99b63e530eaf1c7e5d46f2c9e7cf79d81a6acc96bf096af356fe95efc5f8e1c0e53072a2b721bc5c3355608d948bd141ca979da6e6adcc832adf8b86e349a49219aab0466bb435cd755c8cd26deb6c81e66934f8a2e564f35c0fd355ad6434a6d8c26f8e0e0b60e639024d149ac2eb04956e3486b573e3739182ad372c693581247696feef666b455926abb30eb96da1aa4cb6c0cf9825b9d8dcb253a2bc12dc22f8b5864cb19e5b9eb628b2559cd72b1ad7759165b558c2ef49adde475b6c6e3f4926cf55cd9aa415b8ec3658d998a62bd883b85662314ab06bb8d14c730556714c1382c64a5465c3914737e626eb21f8d2b (by decide +kernel)))))))
    (s 94 (s 117 (k 7 9 15 0x36b9e1b4151b5b9e7deeb9088d78a74d12e4305cadbc1126f5f8d56e2aaf5f9c49c6d5551e579defdaf4669950203bd78db3e762c16a8d07690caa9d35512607d5ca0025debf18968b27b27bec3a8d753c72c7825468d6dfae09f24ebb19d3d593d92772263953eca564f64f592c1f6435eaa8474f64247cf92c7caec7b58f3870ffbd26a8e4e4b1dd36e17d64754e5007ad120e11f3dafc6a964ed6e98a2382f9c2f2b5406f5c4d03c86336bf1e8c57d63b90c3696f70b2b00f584da2552195ed7e712fd4d32ba3c2db3a7d2db259a4bb6499d1e05d97837c81cb6e33ba0db744a078719e16e903e334b52dd3b05c3385b148f95e8159bd1f8cfc6fb453e7d2c36b17a394a2690182dc670582d7ad122e07a551a02f3074f574e24ec625d0c9545055afb4068d09a6fcd16cb9203b0ab6c50d9003b668a0763a8a134ceb05b621939df05fa62816aa81ec6a3418664e8b0068607b18976444c732a5dd540765e0e66d572dbc5e5ea2583c615aac0e5793e5c8c723cc127b22e66955f1b2479f254b72a2ca6bb7e4f97eac77ae94b1e9cd3e7a00bb2f1e5689c10429b2db9ed6e3 (by decide +kernel))
    (s 93 (k 7 9 14 0xea27b3ed2aaa5062771ae586044084ee7da2dbb5e302745aa89f079db20789f1982dc3ed6234052b1c4f82c7593656569a280c4f8cc3681ea984bd30d08c7874cc1e23f1fd60b436f9ccf83f4aaf8c4604c86ea27c3c97e808758aa9eab446e33da0453f6b7532f844aa4fe84f8cdd54ecdd494bf5cadfa6381e7966eea64ce94623a5139dfb4e306f8addd389135a783b1b9629dbdd48e1b48e6df0b6cb8f143871e8cb8a70bc66230dac7ace712b88d23c48c311a4d7190d63e13262ae97a62f0bc1d8dd5eb122cd6f56318bd136508878314bde9de88f31dc8f1210c468910148c4498dc7e3d1ae4461ecaf79d70c85271de48699379bb4762b0eb90a734e5e1911d578a7b4c980d6228d94c2f2fd5a2eacfa0198da691725ee226099570e0f554093d1d8fd558c95282c960f2acf6b1048c7d543e0b2b2183a32fb1e220154e8c8b7afc603542a406f8d113c8e0b15b79b3be50f5105b0c38ecf9403654f54235279b58faa437a65b1fd6cb67f1a3c6743 (by decide +kernel))
    (s 89 (k 7 9 15 0x7291d52a5a64afa3c8e349df143c69dd7137728434ecbc50f1af21f6e2409d9614f93c90a13325aa3c4d300fea0a30db3e59e4c7f7a20380d5ac2f7494e9c4991643f1b6d3a4064aa4c10f4729bbe459373c6729b3c8fa739aa7a2db50bbad6ba56e60953825b904fd56b55b9957aaa08b5583a3a312763f4d73d2a30a61b6cf070db67d19a788af426e78cc79d0d7cb33a3d488e355b6e933659a7cf51853474ef7c289177afcb4c9e5184545a910fc68aed53d76f9f85e3e36491791c0c56b9715ac5a9c868f1992c26c24b9362c0ba0dbcc0d0696d227a325b1d8a24726e5a8ec623adb69f3c6986cd37e6cb6531582d823f3cf69a62c6c582d41af7b0db323c7965b70b55cf927eb04ec6a3226d90a69e16e6c71a22d92cbe28b81a9f272f92c98a6b9608be580db9a16e3 (by decide +kernel))
    (s 81 (k 7 9 15 0x725cfdbc940fe30501e7338534c8d7e56a777e29370da4dc0bd739da4c429ee141a7ab7798d87b9304b5de8a99f2a731a3d64592ed2a48fc4e16d634c668908fa2c79be7ce5b4972bc6a9c674588e5542124d2ae1e55075ba770b11aa4298c548f159c5b5c8c1275c4acf9bb7fab70b3633a2f72b7a1f85825e898d90a769dae55c604ecb9cf1050f345f25134792f9731fd68944933c4bd604c8613428f78384d1244a2068b28410f0b25b2381b651205ecb07cbb670b0a44ed6c4f924af591354ed51699c3cf6d923009eac03190f469358f8933e1389a337298664f468d7052182bd785ee50acb5afc783c716c96b3caa7b9b57d26e61454a2707b5da5b98798c66ca05e032b96798aef4dcdc635ee70f25527d6824ad6934490351ee6cfc5727df85f2792c5f976c852cf2670009b66d24ccd30351ba4cbe1024a3797825eb44c0cc78374b97c0534061c148bde746dcce683506dd373db8e4c09de60f0e8c921b606cdddbab1cb5188f168a76a064b05ef383dad182a24b9d60da72f73f5830f95026dcdc763 (by decide +kernel))
    (k 7 8 13 0x437084f23593b5c8f1691c36a245d969996ed83ed7185bd7b5e379b85a754f9cc78b879a7c30f6b42d520491544b6b98bf7e1693773e30260b6e315517a3b2e46e1e628f3905c6719c3e0b42c528a85d975b70f30936090b957029dae8fb2d8b1ad14446e18f8b9dcc7ded951e0cf32c36510539dc52e0c7f59267be051d0c97086b8a48e65f09539cc6804c133dd8e297bf0b5182a257e0a1b831e96a376b006da1be60bed09009aa488e6e14139ced6d9ba1264b67be1417da6554d0c49e735182d7db85aa44bd0dc18d8bc40be9d7355b2b802ec5d9763 (by decide +kernel))))))
    (s 91 (s 124 (k 7 8 14 0x1c96efb7e26191e646914b2226cae5c343e4c387b156ee10614ef5529b73e19a79244dc8d30d96dcc0bc3dad97242994dada0352f16ca5d99121866b85db8d352eb685361b2d1f6a2754d96ca07ba7ca2781cd7797233fc18d534a7922623b26e7e5a0d12446935b2db99ac9e8fe5139872cb99a44eb5c1947b2c1cc397c90c89e45970cf205f2506dce299a5564f65b7792d53056459b1ff9f67b1769d202f92b9beee47667913d6db2cd9832870c0689d5365b2dd380dc41cd635dab2cd7698af198c8a5cb32ea88b64a2b0e6b3ac66da581970911d7c4dd38ce56a5a27c663649170cf9f45f1d16868b6b55f9f35c8c4b (by decide +kernel))
    (s 127 (k 7 8 13 0xc51daf9cad4b1014a5adfc129e8aa788f560829239ad96b39b6b77a48252f1998d224640b2e635699ad05de72423d505024882e8bf1aa5d28c5a30d72e9d91ba768fca9ae0b944443f1f0f061974eeb014ebadf8d1768508785aa49601d70596dba34d376647364e1647c428a96502735be719c16c5d28d74553d722321b28534553d7223e5f20e0524735e2cd0d234ca689c878cf8635be71bb1cc680d32c6634dd3accb1ba41a7c30da4a75c2dc3d49c39be832d9494eb54b1d48419689e3c8e6bb513dacd76a8df2f31c8c489c49f8c190034d3c31278cc876a8b1ceb0dae9639d7226b64b2b57d221f8cd20358e4049e3382c4b (by decide +kernel))
    (k 7 9 16 0x25a56eec14b120da8763ddedb448559ad0ca300b416590c126ab79d6245cd93731ad06e28172791c936483844bb706b0a7f9ca12e69b21aea4dcd10a78cf13ca0591d9347c9c127b4eb22c14498d625b5c275c8f88376065c0de3a9603478aab5d96a903c8f0c9f861b4d5b99159614c7269a3d56c1e451e05a256b9a68b12c87658e5e6701a74608b0cc0a3e461981b03127c3f1d6d01b67b77cac28b5c969100f9408488f640c09024e1f8f1980deac3f81fe705b9582d1f6be32b31f664986f1fcb355ef03972bf1c8f163d931e0569d025893e49a6c98b54a9f201365f0c1367816dcf6bc18e48f89b3c51bcd68f522ce509643666ab695a9bbbaa9624430675b7cf43c30d978365b87e280026ddc6b0a70897e77325ee6b7714accd7a3d46161360f69baf01e9da4899968b72681752924a7455565d66b2ccf8f051412fcbacf9f47828714b648324bcc816db688d69d000314b54d979e0c92d0683629abb00da1cc4b21c24b6b0dd69ab3372787c2f258badbc364831066b7cf29ac12914f399aa2d33d06e4c0986d43f248796534078833a2cd403a83352c6b9ac3682d176a244ae8b48814ebde6014be515a03938924b05a3c172a4b02c8f9923f2c911c0be583c9fca0b2590f8783466f31a7ca2f3d06d1e43819e426c0c49a0cd5abee40bb0c8e2b48309ad1513c3238666b91fa8108e2b48309ac49897e31c86d800a2402c36a0e8f05f383313e7066f301cbbc12e8352c9642a60969e01824c4b2186da3cd48bc801aad05a3c4887e3c1aa6d25366bce18d72604c36f040479a52c6bc6623 (by decide +kernel))))
    (s 88 (s 124 (k 7 9 14 0x6bbdf8f9bcd4a867baf97cf1a8388c183cd3f747876922ccb0511193754fbde6bb1b8dbc8538f63578153d196707cd2af4590d51817231533cd4eb23c540685e5415faf81d735e254fb4d8cc64378f4394ea6b09a1799702a72312ed2390ac4fa9e3c8b2510379528f952aff7a96d376832c7f9e1589735fa65707c7d5f3ec4de2592e02a723b2cf68e7eb33b9f41d6cf97f297711c0c73e7ae46bb13583349a936c797da68956ed19e937039f40a963cacc6837d2e585fcaf56394c8b9c0c47ea5409ba72e7eb4086a97dbca9e5621b277f0d566fabe5ed745c8d8699f40974f40cfb20acc2e5ea8e75917e9b23daa545ab414bcd37e62b00e9ae4fb8e569aaa328b1cc5ea4d368bb66ca0a8ca2e69ae4e99d71952e1a268a4e4ac565ed735f13e583f12c7252a77596515e9166b51a1c06f085ac086a0d47c4e3307f173adc6dd6a5f2a93a8656bd17137ad97aa7529ac466bb455f42205c6d21bc069ccda2cd54be272375962916d404a2902d003355a2e64e2663b1b73 (by decide +kernel))
    (k 7 9 17 0x1035d3001b829f7d2a2e645acc7eab5e46dce4bde54fd26764c8cd361b9ed72b6cf0725bca0aacf8bcb6b44ede54e464b4a8dcc79fa72f83a4da229b67cacc64b7d3b5b7372c142b82ed7c7d114d52f27caf198cd1c85f2b5b419b0ccbb56195c5d4b21a1932e2c96e773e190e96b748ab975373b9f0c874b5aab7306763f5befcbf7e8e2f5358bf0f8bb493033f589e17f12d68913c8ff7ad033b2c8b2513c8ef43963d43330c89e477a0c89e477aaa75b5999b3d4baf135664a5439fac8e2ae5fe6c854e547a8526e60cfd488e4a72544e0c8e2ae58976375adbc4d92876eea30a6cbd6ee035b3c5cebfcc0c1587e58f7af8bc8e8b39a65e7a1cf6d8fd3e464e26a3dcc5ea10eeb17a8e26a5a8d3da8de17c9c293361a0de4c56c794dea61bd6036e88312e6b65e8671e240e8be5f3e0e65c5e428f94ca0e87750ce93522c8e07c4d4b25ba4de637419e15e3352312f1988cd3abc06bb57a1e3772a629b1c72a2d373478cde0b7362066434d58a89b8d3266567cbd92a5ca997c8cf6c9ce8d38cc46caf79de8923e3eb64c43d6659164b89caedbbd7883be8889eb9ac4b25ca23d1335bad23f2bd78c1ccd64af447956e354b3adb2146ccd789818cdb334b96e664c72e9d53e06635eb3ac475b496bb954b7c5ba794d92beab8a90779bdbe9a4b3626dcb27c37411f1874db22322ccb71b6b688d54b3585e0c589735b2cdf8ce47aa27c9f554ee96212cc769ca7a13c47aa676e6b944bd752e7425cd763e2743 (by decide +kernel)))
    (s 124 (s 82 (k 7 8 15 0x3d2dce3812e68f1502cafe6c516b8336fbbd26d8db9f13b489f0e4b6ef32dad5387dab3b73d1b2b72cfe3d3140b4970b3251fae1fe789d1b19644053c724c89de46ac09eb6a73f4a5363c56e1e656a9cd28a305ac99a6e3489c56fcfd227a2e65c341e6569e08bb70d7b9cb35c58506b09bc4a709adde4bb19670ff4ba62b6b51a3e94e62b7eb92ca9d6d2af05fe5efda03d570fb56314aad8bc0fdaca9e8fd2c7987758a354ab14ee36c31eeb46915b6d6da61b6dbacd4724c89f289c29e78d5e6c6fcd1e1a0fd2ddfd2ddee80a0886d0d62f1b69b3b67ab426988d3a675ead0e1b25886ab5fc9b9d0c190dfbdd21362b02c28e9cbec3e5dae8dcf6be272334a2d0a2a6936ce54d1ea6c09c199a7944e7592d25b14929a11f0d1213446cae5d0c1a2493226bdaf89873 (by decide +kernel))
    (k 7 9 16 0xa9a381ece0dc5526b73bc8538f79e3d8cd41e0c417ed654f46935b8636c7e92c9b756557a1bc5a27c7b595302e4609ac8c196734e82a61cef327f08b7443646ddcd529f662b52fb2fde4edddeb040e948a0a6335b34dd3844ed3a1b845b0cd74f2734a5386ebfacd48c466b27d385394c9793917cc9ad93e59c9f86dcfcb31af5cc6a5332e699a22e05aa6ebfacd48c4763864e0bd332e6934f1694cb379b181779e3cc29f2348bf091b732a68345a8a039bd164ad48b551065359d7690cfa99645b8d56f40ef9ac2b848bd171d17ef03d0c86d00cff30bc32059a90d3ac4735c4dfbc321582d4a62956e800b2a72312db362324be322e682f6e2021b37991df6a47c64ef9ac2b12c544e3903fa9f70ae6b0e6c9b5b0b9b049bb4a25eb811536e6d301964069d32203c929e337001ec743b4ba58f435cb73067197dba325cbf6f2a7e331f13 (by decide +kernel)))
    (k 7 8 12 0x1a436cde1b7198d75b4954bc0932a689c3b53774db5bf4749a270624f491470b12ec5d9d52c425ca9e8d17e98b079f1c3b7319a5af1c3889a0e6e90a12f34238763066e9d04882bd790c1836722702a795e664e1c6a45b270e053855cc8d7277d1073c6623f499c1cbf0f67d1fa718e9d62e0b448db9fa7d55324c5c149c89e64bbf8c63e0968eb74851738ce4fc381ba965a3d8b25bc391b5735f13 (by decide +kernel)))))))))
    (s 103 (s 115 (s 116 (k 7 8 12 0x10857aa8525a035ac19ca612fa4c903302c8f091f0853aac4b714ed5893bd69443c01ad64362fabc54c25605e0c154b32a5e346d934e3b53d7cba75a064b0a72ba7f28389426e58132c96e4ee3362b4b23e068361469ad6c3c544e2b52137ade6d37f5267cb2a0018a5f0c460b098e4b04101ca52bc56a06993421bd5c69f0d0985321a0d1c4a8fcb720b455a31a34ac120cd16fbbb7b1b85d6d61e96c50b550addd6b19a67ecb775ac19f0cd4cf97e2e42395d395e95825abd24c1d373d8e540b9591683b1824136a2922623220ae17ceb480550656ea23753ae45c0e192b108308b318edb3e9fd263f491f07d0834ad948a52c901bd684c4b (by decide +kernel))
    (s 125 (k 7 9 15 0xcf0c1232f95900354ea418431cf10a606e5d66112ca988c55a9f30dc07a781a2df855721b9e2672d50ddb9e25b9a780de1d56196a63e154f0b2595391fafaf8d21e2b960ac35c98d3d78a19b73c2d66e9fc681d48bc72fd772ac21b04e19b73d2d94e84a073af0f0cb528ca9a57ea9795e1ce0b24e384d181f15669790dcbc39d274f0cd56dd11dcff1b74dcc19d6d73c9c392a37b874b9688562e64dcc070cd8b9cd5f0b69ca6e38e159384d58c5e14cb9201c3375b5b70b29acc8a10c19f0e93334190293a36273954a57897a5503372e12a62598e94cf99a5cbc8b07eb9d32f6a2db4a145660c22d89c0e93d7d24afe0d52b7088b0ae16f652988cd488a82996d0bf2f4e65b496ad334a500d89e8e920e8e0bc20a7cca11f0e16f1e27309455fa81e16e64f98d08dab218305d9604263e19ad82e5c1398f507b99e649a56559ad054a11c0d33d563358e14c8b72d07f95495046837e1b7309b8b80b9a5ea9e00ddb9b966bf991c966994f1db9dac91d6693bd69a254293ee55acc527dca8e6906e599cd96e5c5e1b3752a6b312a4b3e2e4632df8e6a54db98f3adac5d1ead00cd2a69580e06e2a56ab7d6a9aadaa52589ff30bc29eadcf0bec81c520cf866b415282b054a0a688b2ab418aa1cebf64062b540cc4b22d6b (by decide +kernel))
    (k 7 9 13 0x32780a486a771ac0bd5f3dcec945be780d09897296bc56a5fa9526e5d2da3c2bf2a909df690d3185321f0f6683c354df09874c2b8a89e478b752f1cb371a513557a1d3f1b0e5384602b90f47eb4b48fc3f58a42e471a2afd426a90d21721b57eae5178063ca81f4360635916f5a0f53aa042cc469d7d5023ad66b12ad02dab2a727c50e73971a041c71b0cd59aa80d7055c4b854af45c735c18d43301f2e383e3ea4586b078660c0b148b04b066630641ab540d12238f0784c6cb021d1c8c876981b031afd64fd9839160c894b5113e656817c381ab33566e3422f14f18e595ab22838331668392d66c9e14182ddb9b8d71a5c16697b71cb75c51ae870a72a75fb2d5aa608a98d684e5215c96f8c1e35bf26e37e2c17dcb566a14d1954afc634d064b54a23bfcec9f3a1312f173d5235fb24350192ac3e0b1ae92c73252d1e7650bfaa57fcde815f578ca980d724742f4a9dc8f1ad0f0f8749653bb102b42625bd78837c38b38f03656b568359a25da9d08d32ee348e7cc7980d52278e60639a2cc7d926e55ef3880a26ad06d9851620c4b9184dd01789e0a3582a1cd449af4074c68182cc8b92d6b (by decide +kernel))))
    (s 116 (s 102 (k 7 8 12 0x18d42191529524af3bd320df1295dd6640591d5707ca4729b443cecc9645354b69b91c6985a966356b9ac0cb2f7aede1359e48e14d09996838cc2b5e6b5bd152b2a78983a1df28019aa468959af505ed4b7e64e9d5b92db64d2834d070a95aa5526cc9bf1d6f85b2f3b4d9bed3605fc4d44cd060cc79d2617874954e970bc3d1e0df2c5d785ed50ab5faae60bc3d2b6da97c1fa40ce8763 (by decide +kernel))
    (s 101 (k 7 8 14 0x2233511185684e55124270a6acc6f2f6546238bfb2645788dc3d408fb3e301f1649c2510b45c945e2784d8e06882d3a11ed5f2e802e513c2816cba33ad11399715d572b4b409fa70f32e3f460b41689cc9e24db813c6160b6ab9ad931789d531789e49917e5b0276acb34b1788d96c645c0d07ea274235553a9d7138a5a8b6a1ceb917638189629b3e5f07ecf28f38b019258f0a96eb63e5aaf191649a505ba3aa2d4b75b1f2f8e6b25a67a135ac54157335a11a69d6960a27651a294d615c56292a0d3a833820eb4a9d1c56a3249972a10ef650af46254b56b01873 (by decide +kernel))
    (s 117 (k 7 8 13 0x8a2f03a09dab7ca845a80b56f15bed4daa5f1d7305f1e600f8ca9882dab42e5219d3fab8a319782d3bcc2d253c5e71e603861470b19a85a5b0d5235e2899bbc8715cd6b5c298466b65f3824c98270bc40e2732c2b12d16284e8c54d7cb436682fe21180c39ae4488f29a1aa46bc314fc6d34eb9d58e153e8e8c174245abc82f85dd22d11b1cf55799d623b10a5380f75e869065c94ec46f5c668cd3ad72d5a1473f1c164b77a922a2dd6c74552e8760c6a963ddea449c3e870a3dcf85cb1f64f8ab60807e35ad2b (by decide +kernel))
    (s 125 (k 7 8 14 0x4827db824e9871e756158e4d448698656fead46bb7820dd4120ce06a061a38331e5e396be5414f9c44372418e7805eebc5baf1ee5a2a2f174b4a258574306623fcdd61d6f1ce1cebb560ae6076983ad620a61cb3a6c32db04477211a0e94cee7ad31c72e42306645a25e94f8bd20cd568ef1cd560cc5412e78d3a946095e3348b41b0e54af6ae7443d66a81988eb2740bfaf078e244752067439ac53071491e63bbc120972d472950b5734c7a30715062cf78aa0c0cfed99714a0b8cc67403069e6dfc8d37a5bd468ab4a5e968fa856b982c669118d8b04c11974e55ae412c31045a0e3319d3b2993c4e8c2c2bb4e29f381a4598f1307d08312d2b (by decide +kernel))
    (k 7 9 15 0x2b2a7ca8ae8420e623038cdba5a6af13354dc69478c996192acc6ad03287cdec9a1d16a5eab51e4333587033c5a16230670b0a8583479ef13468a933c130eebe5223be3375956d9aef44234ae53c185def3781df19bacaba59bccb31baa63699cf3e0230660591d73590388e150a16b5e8e5602122d6bf1a2d4840b43cf1b46987a80ac9254634ac0bc1e65ead285c2999f99ecbd7998bc29f8c16a660f35c5e3c4cb9e0b3599e84d4b31a6798d118266bc683679699ad2de6b0d4e69734c68a5de6780b62939e2497f89767a5c2a771a6f5daf80a6c3e592f566feaf59e68b15cbe58182e84acc988c14f3c7c0226e427c5e0e7a1332f944fc7c2c9f71f91b54fce8f81faa207525ad2bf1f972942e674a29b8b0348b9aa2f95094dc6985a960b2de88c6cabde840386a5c97288de3a966be5034a327cb07e583e84af0b11e2a14dec79482bf74231cdf15c2c93cf0f8b11b28cdce605cb284f50ab781029cab02a9ac699ad0493352e76a50c684ccb21a0e06d1d0b873d4540bd5a3b17ea0e18d2b848738e8212820eb5e281fbfd3a83386637584a04a818aa08682566a8c06663c2d4ba4b5fc066c1d9bf9e0a0a9590d07ca87f523d00bfb307d0834ac142f4bc39993c491c3959838a74617fa91d0695e162381b4009a04f5350e2781986cb1c5501ed0664711c2178328735ba882da8785008d76b372205e826b21ba88bcadeca039ad4b04a234f72a006f59aed2fb9300f8b574342665d29930994cb0bf9429b2a36a6ca0e063b453a36cd0c2f4095f8c4b (by decide +kernel))))))
    (s 101 (s 117 (k 7 9 17 0x179e0b7e5f071ca23dd6b9c8738cd8ecf8fb2b58738b019268f8ca81a64d071e5799a3c268e74467993beea8bd53234d0e056a7a2db1b8c066344325415da9760a6af95401f8b802bc457d57aaa787bbdb7d0d5d5629de0770a4d1ead5fa6ab0af18be0625dae9eaa97f207b6eb9eafb9ff0b257a3a7dda77e9cc84b01d530af8ad64a061cc478a17d08bda69d7659a1d0eb2abc866399509cd9d668e779d71e2e7737c3669b4a8eb11856034582e75e1923ae759640aeb32620b2ac6bf51ae1798551ae600f0f7706386c52745259d6e32dbab1ce182d1514b760b49f0178a6d62d962fae1100b860bee76ccb2e705b458e42f2004036a7cb249b58b79a77d531417e5b572384697275ea82febd72e4a3c4eb9a56980d14af1ad86f903a8846ba2c32a79d72210d0055c570c01205a19eac3315a235d562a6c038d48c86c5f2a358af162c8c061cc47a9a5906901a96bb4e8693aec6e39aeb327e541f32e28f8ce566305af2eea364f1a7145e548eb25b7c1510b025e2d5e1ce2eb3a921d89281c2902a8bc69c48c470cc56120751b1e3217a82af52e21982079a3be13244c70c2ac103b8e1e8cc685f17c6d139b7248d39b8670b301580da69d73a1ac32e391964c6a2df185e400634b5c641049b301964009cb3adc98093ac32c701d0cd20711358564b14a370258e40ea99ac4f3991e30cc39a13 (by decide +kernel))
    (s 118 (k 7 9 14 0x398485ea0c61c1cad6090e5646f61dd70a03c85e8145ed9a0bd41d7746385a340af09d774b5956795a7ee2b4770143ac96f0dd2eab5b64ebe07cc6691232eaa088f5bf38cbd1d6c39531698bc03d6090be860904a0c2995665f640e89971b62f81daa0cd4d746598189619d3c225873118266866d64eb6020c6d02ac94a872233660331ab44a428f199afab1daec9be3698d18656b8ac768f093f7b498234ebb6664030ad55560a69824e98d6635fb9d096ade2342bcd655a0d76c6633359d6e391bac644f0cf0d1997ca070a4e5ebd3d091a2e9a3df6a8226f46aeb74b0a0a60340b5f8e12349b5c68b0902e8e15da7828cb32a646df49400cd7cf71e8c323791e56bb70bc0fdcbb3ea0ba1ce7472387d62b2c80a1c3190ac878a0770f589789ab9deb35e3f4093ad3a3850638ce89180c39c33 (by decide +kernel))
    (s 120 (k 7 7 14 0x72d7e9ef23dd6b75603dc8bd169c96e1e3de896be2c0e8e9c974ed5d536489a7a015f281f8b11827c6b2d535675fad5528f16b0ac66b5e001283e2c8b9c8ed25b45a8d14c91a844cd9ca7b385856076536e8c418a5c7a39cd0e10cb5f45ba6583cd6b91b299765c2d0ff34ef0cf5e15a85da4575c297264e2d0755b2f5eca0325a45ca907238cc66ab8c8528b5ae6b (by decide +kernel))
    (s 122 (k 7 9 15 0x54f6a8e2f01a7414a20bc643361ad8b4d14466cc06b936e2732e2344f85a0d18a3bc8bd2a913913f49168361ab415a1897038485f47d4b1eeb750aefb6eba3c5541d655c2d73f14268f157180c73878a9d74352e554e800681d860a2a03a194d0141c76331b0d73f1502c8d7acd75645e34558d778a8ea59d78a4df521ed478b32739a3d4848eb11e28175212c522a260ad71bf144f8a44b4d06335c664c72178d2e5c675d8eab874f83668004bc429a961dd7cb74f348fa8cf39a73b559803acab0ce2606ea7555a275cef8019aae2ba0f354e77e375d16a5a280b69d73bc32450374bd556c31c85e0287635ae322736fca8cc56ab6543fa5c7aa8dc28d80740ab7c920d7e955a1b8e69bf365ebd73d780c920435c2a4e321a23406ca15b674baad1c69c26c6e3b670cedaa1cc5e230ad5325740435a25486ac1640fa1b8e699d7eaac5c89c07094655164008c2be511a23c4db89cd6c0e49b2bf341913d4ca4dbad3753aa2f5393df276c2e08c56ab2ae460b9c0eb439d4c17431cf2ad785a9f3982efce175c37507d55288d03e8c2be25491213c38188e7335dfbca89cabb1d2b281fd2e39aefce11385e44e94ab91873 (by decide +kernel))
    (s 123 (k 7 8 15 0x1ca6765b0c2e42504291de8a86ba2ff2c9a1075a6bc1283a2e4b14e9fb3454371c8c26f64abb10cb53efd996e6455d8b536e9b5ab86683b2b58738b09a19a3cabb169ba021491d1bf1386ad1c33319261be3f5eae2a93e80ba18cd01b2422e7580f9864d855d895c681b3710cf47191eeb5c8c072a07aee59aef859a64b34c332cf949f0775c3e4a19a322759e2919981d16e5a9348d00fd62ff3e4ba188f16bf4e5900b5c662f2ce932055e2bd08fd4eb8240788f71083b1ce4043c5c0aa310cc8b (by decide +kernel))
    (k 7 9 15 0x6a614868b469eb010a47d3c38711a3c8ad6b052c91f46e91be2b8020b5b0eeb755ae3cc7299eeb040faaaae151780e55bc6b3acab05308ad7540932e290af0b155ac4284baa3ac5481cd0a20b5dd6a59edecb57f981c5f0bf981a0ff317865ab12ff3a92aeab11dcd82f64928c91ce8d7a207901115e678b326301e8fd62f1a2a315582c5e004b866290498f2f11eb4a616b22ff34bd9c04322e322a43d389c46f169d688b3a6d58641277bd28c18a717050c12a3cbcc60914d0f2f6a91929dee58ac7a188fabc4a29565e3982239d722d86093ae09eae4e8a7422c79c246690dc84683c4b290d95cb251e65e491ee45ad6358cd8660348f395cef6b590ac4b1180d348f30644336263b56b45a619b9a6eb060b148f07294febb3eddf0495c1667a35a2182c772c724a27e8c2f04f16198201ba30a6a3182c7c100dd184d23886dbd59b3ec88860567b569ab91d0c0763f5acd0eb3e781e4a89b3602b11c277c3722fc6a90d78203b27c681d89e8ff2f7a3f7c97e78086f45b0d5a230de8b2bcb64d801b96b9151af800f0cc525340763a198c13bf329ca23bed4dbaa42b4e42c4f07a31db956755ebe1345e5497e9f51a60fa8d3fe6178a40b01d0e46e3 (by decide +kernel)))))))
    (s 122 (s 102 (k 7 8 13 0x420c3485e0d5e0cc0b85cf84a78262fabd0865d2d91b2c804a771a297897acd2f911853619a56b8267d56bb7819f2109d2de4aa941bcf3a66995da855bb21a2378b5a5332667933f862321a0d336b4a55ad6f92087c1ec5e660f30059add59a6ca74d9689cab070f42c890635ba824eb463ad57aa09d2e866933cf305cabf0ebf03cb9735b5ccab4188e527952aacd3059a98d72fdcebe4d0ae1a0dc763f4b4d36ee7aad95ce85c25422340caaef32332c06d51a6c38cc7fb63b9a89c89a1552d6a84f7991ad334d8567e952bca108f8b5cde508476019a0fd26a659a569a25ca49d69d35a1d6b981b63aacd2a484d6b166cae7323104d348b956a4af82cc48e554f739834c1685acd3ae779a5146f3ad69a3559654f1a426b5953 (by decide +kernel))
    (s 117 (k 7 9 14 0x32b9e0092cd0bd44aa9e5b6c08dc755ae572cdc808ec07369ae70a51e9e1a5aac108b88d13d5210ab91ea48eb916ee7e1a17b94c91d09888ceb21acbe365f5426030ae6681d36de42b566e305aa312e575689d1426997af7911b8c061cccb0cb9c33c34b59a1582f83251c2b97182d03b8b662aa00f4a21c644d940f0b50978b1acab91f2a901e1329035da88d91b8d0b650be1eae275192f5713a9e099173489cab844eb91185d8e1ce64e8587382c554167d26b646e36668890727254752356759aa1bed22a1dea94b71f16aa410be285d2da5a15b812e968730198d184903bc06ab6efc582ece35a660940674ea30b0cdde1982cebd295685a5d285ea04b61c235f1629ca4c0910e2b0cd2f5e1592b9ea4a355b09aa82c6b166b9506b5cf1521c576a1792a910c078e50053e40d684d6b (by decide +kernel))
    (s 121 (k 7 9 15 0x29414398287782c144f0e197ca9981fa6692475ad779a3d2d8cafa5b3e568b8405c08649e3fad2d2be0b3123a521b40cb21b40ef906312cd5d8cdcd8134c50c39864ebc1ea96beac2bb4a95a8960966fc7820e79935a1cb5aadcb1a609a60b76e8a1dcd98e5598282b33e3c1036353c172e496bead46694c9854ad657c81a69930f9425ae29ca56f0e31014f704872b323266090e52d1caf1a6991a453d2e0b1acd44f62a9338c970ccb907b44e8493d5306404d13d883c8c274b0316466cd69de64eacd322754a9ea936e0411a6d82b1ee4db9ad11a10cb3a66923fa5cb1a6535f8448435f176a6a451370b3252e4585ad072aa7b0d506dd08475788de20e69999ab4cd6472de3a166cef227ab3d4a64bbb96a5c5996f9023bc46f0c332369a4411bc5c30e76b210b82e954f5a6664eacf52b972f8b319ed349f3aa36d3121699a559da4d4cba97c5a0dc78b670294ca588f6cf702c8685872ebbb4d55665323a31923bf3b189619c4e961902ed48b8af11561ce0bc5aca973de9bda950d3c4ef7163c496d32e53474215605ae4b6ab2940b32c8e5b6811c154f8eff5ab2c62598cd69108efde948e859519f8b4b008bc24c996a5be60550e48efdf12ad08cb11e2b508f8952ec68395318367bab0c91487337c894d33acaf45e59ef4dc48874a67a0d4b29b0975a74f15a675c0c522aaec6b5833 (by decide +kernel))
    (s 125 (k 7 9 17 0x62a9320a687e3d6812fc39b290a6872ae478f0c612401b98c4b91a925aa345ebd14860cd53057dfd4dbcd319b078d7a58cd5388d3a033e1a279339903312d6b3acd28cc12747ee3951ab7cd33a1d7883741f414e1a248b818254fc25414cbf80278be0c947898d060953a0b574c255998c1989755e2871145746fb7d4cbebc28a35ad183c3909d213bcabd4916b5e978a1c62ca6b67c603407085e63a50bd42d625e2fc29b2a5df3155956795107d28def58cd0a645a0d86390ef5559aac56291867af44974e7580d5691c19896659e6b2a382cf27981d53f0eb82d56265f0e97f2a932ae7c5a26de4655a0c46b9a52ac66df76159357bc69d678f7deb3c721a96d92daf4658656b12e97ebf1ca8e8630afab1c9d704892d3b513c460304badc25bf4b09a779cd23c0c38534efc606b5f0f15bcefc3ccf5498c1fa3bf181f0c4b067431c99c730a9e83d593896a8918e69bf3a53c98f5448cf04e55d80443bf33a68aa90a13cc6758abdf137efea33833848519c4b6cc8d9a65b536c13d5f39a3b395a017e93157bd0755d2f1185482a4004693fa68f529e02d9926af129a61cf86e3 (by decide +kernel))
    (s 93 (k 7 9 17 0xc4ab766ea904ab38a713506a98af4b41bb327314f87734cb9f106a58648a2f81bc711bad5cb1e44dc6eb4efe13906113426f5e8d2cab3e0cdcb2e197c0337ae87eb4dfd5999a81e7685eb58aade0cd0ba97390cff372177cb30309aa52109bd66ba5d16f558d264248b82c56f5b4db6f330619eb93182a116b0af0bb50bc1683302e8634c568f19c3c699662996d9ae447ae16cd0c2f31c670f1af14cdba26b91477054205f85bd6b5d2f9c8fbca96836122644f5a0d86092ad78da234cd869a21332e33f97a4260934daed199dabd743f533dd8aca084fab6584a130190d00334aa87090d2acef90630c99f216b8ac2ba5a20d20b54c3053ae004644ef2c7a511c87eebb4ab228ad76f05ae6a67c85adeb41aaab3827733ad1de093ee5502aad34a7ccaa2b353beaa94aba19966a5465f6699741a7ce86a5bad516685292ee169129497783b8db4b5bb356a77ce369dec59962306643 (by decide +kernel))
    (k 7 9 14 0x296f5fea67da9b309a0a1752d6b955a3629e85e3688c3980c14f86795565327795608170e58da660a0b75ba50f3ad39a9745f2dbfd15a9864cb04924c677956193af02894ba1f2c9f0724c00e54dc232d0b118339499f200eca840ade6f033d0fccd5064fb99633696865598c19816992a33ef25523e503e4ff1ce50923c3d60b4b7e69058a93fc74ccd399a3f3315f8f0b0a60345606093295f1d56134e6df38bb54ae0371e0d8067c8426a5b2914d018a69933dcf1a6f35fba11104d9ee8374b9a7144c8d352c13094e113227ade6d37f5d2ed5e86985361caade6b4782d126509e16a59cd5c9b354813e0235fbf081ae4c95588f5626cf31a4a499c7b2d57732ac14e4f0124cd7307aa9e13069bf35c8371392d427c3a552eb53de96826798d33da275ca132675344f2a84f8685996d9a5a14e680ad71044ed50bb152d36655c8c8683b502280ca16a913c17a582e55a107383e46c1e84448a154bc5956994cc16a5ad6798ee4dd0fc542c50e66339a852769a54841ce0b62cd26982e06bad2a9198c0bdcb153713eacd32ca9f1344674d96289bf1f4a63905368aa8f387dae97c7ee64623ee6fb68faa89a237e655d2e971f01970b41a345cf1ea5c082726665a17ca09064564b85a9e45a0c6b (by decide +kernel)))))))
    (s 125 (s 92 (s 102 (k 7 8 14 0x15aef04b514db301b9111a837cbcd41bda856e44474cebfc95ed5c7a1db30a0ce560b85065d7acef6fd67340e17b52a48b2a4999cdc1f1c19aed20f810afc5e2f7294e1cad90d5a0e161781a906c2bd1cb3c4a1c86a1dab24e8f33744a4a5e9520cc99c284d01e20cf07c33663cd668d228f71620cf22cd3d0033aae5377e8ecc97bbf11e629d50e0b0c8d71668f0ba516ea982d66e8ed305540cf4b452a74a8a34521e6579120d2b (by decide +kernel))
    (k 7 9 17 0xa506f243354e8b56334668d0ab41c65d4eb8d079c978b8aa4d1c541fb3849f3d4e2a0f8b1ee5ce474ad48b05da8a9ba95ed44ba7e0cf9e257aa706e3749ab2e7eb48f5454149f3a51615ef9c2c197372c53d475ad455c2d2ae3cc52e4c3e338069c28f77ce0d467cfc695b6d16e3ce3e647829fe76bd585e2aeb4a853bba557ece338149e3d9ca6fdcebc67878f1c481be0cf9b67869fd7fded924deded64ab9ced0e6158e6ab3af3307aa351283d5756340bd79529700b386a324d1cef15c3e34381f1cf3d477ba606436ab12c1998c11a0a51ba3dbfae1e247598eadd48723c70f0496815252f5a5cd33ae5262094346b78759d3c58f8e950fd7af84e9e82ab202ccab81ab9bbf0bf59afd7926abd2f0695e562935a18a6848f12483307990bc850cebb51a153d564cf20eb5a799e3e65066b8a7dc7b78b95d787dc837e25b84d96e6ccc99a8375392dc3e8f150785e67ef51adcd975aa7e9423acf143950cb82d20290a785cb3e2d196e2921fdd313a66ce463ce33fc0bd16d3a3eac768a7ab3390d5235d4ad2a3d2f15070bd7902a69580d72540ab91aa67f582a530a23c048e6a0eab442f0ca5e430a1e69428a3d2e940ba841d283712d868e1e97d2ed766f8b05aa429a0f7253fc275785e19d31da17c04a2520d4f13a60cdb69ad24a8c2b01a3499241fa5e2c1e0c418d63cf14bc56bd29e93a306696335af11a3dc07d35db85e4019f0e115aa200cc4bc19a98351ee191cc0ce9b57a359bc120f16ef82f50bd1487858ad56968a834ac1699f7f4da60560df1a955f66950624430662cc8b (by decide +kernel)))
    (s 89 (k 7 9 14 0x42e733c2a32a88b81b97f1dab3265c2aa88bccbf166e5fc36a5c986cb0d06e93573a0d0f316116c4e0789a4c2976fab25da337827a0acd6b0d8a64bb485228e6cce148a0b85227ac478bc088298abdf045b7b39505fd3e09ce13492bf8111939ced19beac16f415f6429b13d1eadaae6df17abe5f6a235a789c511f164373303d12b4c9c3548176581e823f69fa9d765e1b2b5743415f9a508b8e6cccd204a4a57d195e696ad66acd3260b65f0b22e0b0466b0e36c90f30a74b4bc427026cbc3653aed53b4b6a9513321170306643b513983cc0f533c133ce64c40df99d365814b4ae31618f86cb45905cb82731db4b86047a8b34acab01a944ffa488c28ca0d5744fb34927c2cc1528464a14f0bc501c7e66060b4b01862c31c20a634acc9916e5ca4123e0789aae94af224ac83a59a0e958935b074a0ad899a615499e5499b9ac0066159739db5caae4b7cba506655e2f913725a94f08d294ae66bc7b52506980fd5af11a17c03260b85c2c8e4b1e7d9e3da80f8a235ab33f56472cae60a958ae4c16419573c2f1c254d5081560a6581381a67f1ca99355c808d32c56c8dab92c47d98694c674f86db13682f5d1341b546c2db1cc55eb06193e18ed5c80cc7af5f14f5f2e898ab148dab71c2b97f5aa7155e8e6bb446f0d583348b698cde0d44348b8e6cced5a69d3b56ad725dd81160cc59b73 (by decide +kernel))
    (s 86 (k 7 9 15 0x32e796d726e0b3715b5ce1cc4a370678b19218359a4722d2bbae1bbc38e9067a9c0e1843373d46e973db90b0d4bd56833618b087094bc1bd0e0b1499f0dc531ddc60ae02b14b11ca1ba8e7347157222c264fd0cc0fa8e6a1d9a57a3a4a8c582e930543a4c2d1a51c138c329781e934319a74e3c2ca9c280d84d1e14a9c25af6e6e3919e4efc5b3a70c95361d0019e4ef72dd21461bea03618b08b7095badcbe92e00677c2979561cfd711a72d868652f72f52ede0bd908bacb9fa115b980d87692a225b9b8e73f7c10b3866c5eaa31cec3749472a65e5b609b9b9eabb4951cf4bd7a8a5a3b8f2b001cc335b706fb72a8719ebe4ab34701856c35598146d9c38a68607226ac76951172ed25b4a9c268795ca466b974006ab6554f3a6c9cac037371c330c8023e2e580d3af8b91156d92e062a4176b73867830505867adde6fd051d70b42fac90f07234efc003a1aa5cf8480a1aed54c97d68c6e6e3067c32dae97aa182c97d78cd46e030be1223bf128cdab71b692a17315fbe8e54cad16a518bb900dc78952d6d0d86b091b3ce9639da56b806cf5e04a1e17f5ca68eaccd6b8a21d10dc2d8b86af4778cd9fe3357bfac9683337ad1a560aa963a24045307898eff7ab05990f154b0d738370e9560b372f1fa3c9d72ac2f17eea9faf876a77b801e2aa7eb4ae860cc4b (by decide +kernel))
    (k 7 9 17 0x53c2af75a179df8380736cd1c3383af0acd5462b8d56fdf803312c72335c09fa3e201ce43bd52a4b6b5e6a0cc866a0ddcb8535067432db1dca98978b1dde84f81a2790df20dc08278e74743fdacc8ee279530ae73a7aae2c32279724baf1a35a389e0ce062371ae980a055436429dce182787d1e160afddc6b56c5c2c772ae25c8d46c00a3513b56f96cf0e1b80f4eca2dc6852e4205b833aafd576b5317236e75b5c32c31a69d38633259d75b6801c68ab91b4d222ee8952a3b73d58bb720b9d374d1f41d6440374b7725620d09619e8c949619a910c56d97f5b92c173ae8655a57ea9795e1cf12793da650cdb9d5e7b578e7c25587aa54b8714470ce86c37168787bad76f8519e6f89826c3950035c336e695e2873f1a4bd9af7cc2eb30ddd949c2cd6d086e236b6c3701d5ecf30c667f4cf3fb5990ce69b0f47a5865af93e1619b7715846a4855c2a5eb6af3f56e05675c67330c6e6d5c8e32d3746435b9c65c9a8c6734352ed3f935af45e3d00f727455e8e1e1a4dd9203eba531e70a4dc470ae36e70cd2bf54bcaf0e6c5ee61bc9084ace5b9e8f12dcaae73c4079580230e7c38cb8abc3959a3833139163abd7b550e46c913e2a9772e0064af0c85ecb4aecd4855e96c543c563ca61be93125315b8e1789bdda5c537cb150f46958b3656e55e8e1130ebe663bce5799d6190392e1ed5f886b2ad468dea37ca4f62dab91d289c46d549cabe01cdf339c2d132f202f94a9c0674d96a852151a6073ad72d5a5654e0b (by decide +kernel)))))
    (s 92 (k 7 9 14 0x22d02a5206fca6b8547a9683a506e77896694385394857e523d4b69a991ae768d70a665f285791a1ed50f0b432212d09ca500931fd52fa4830eb35bacc8aba49970e393aba9374ac720cc8b3512253ae67a0dd52b426a58e5afbc95350f741c8c599a47ba6642131bd7297a10782cc96ef4ca9697b9654d152885c96956a51942ea7e2aa78a5b8f7f1e0f87d993857b59084d14a5cb0d322a95a952508a3f2fc6830cf29dfe3c4d42f1ae42869b59bc52978d098962adc22ec8f385e40eb349deb4f171686ab42ff18f384ea685d6c78ca97ea178a7abf1a5669320ed32a38cd54c563c8da3cfe6f4f1857a921a132a603254241f8b89f1e1f868368986129e690a70b0a35f72a590c154053dc9aa8db999ec99aefdca855ab91a13eca1096a17f2e76a84bea987e341c34a0ccef447bc9ca7b87cbc8a07e374fac50009be7066598418f4d87e43b48940698560b0a69418d3c532911590d09896f5ae48f90b35bbc22b471615791911d33ad66c9e5b8e416c2c8c599d745e2a905e47ae5b9d6d66154b112ddcd98b746590b70d9953918f3b51491ea5c2d1e394147bad1eccc59952464b7c90e2912dd613ecdd6e997059fe72b75a3e46ea75c182dc8bf1c0e4b (by decide +kernel))
    (s 128 (k 7 9 14 0x55238d0ac0d8189c8a168fa308929dfc98bf502e462cc4681d9609b2ea4d9957a9d4b8c2d92cc20c58a81675a8d1bd922ceb6b30324362f76db72dad4c0b6ae4ec96be032b9cdbae48ec781357238593b7342c1673230e654cd4481bc52a8d6aaa5883721b65cf80dc0b86783551bc29c2dc86e2ad547061f702f0e346912dc6aa0dc26997890cd1655a251bba5b8d7d17cb94dddc7239cca41990d45f2d8b21adddaf44b7771f0e3217b54a7003302e198b3d4ca546c923810949d46e856794336af955bf900c1ae612002badad5d0d561bf8deacd2a34593d1fe35b9b56342cd127dccf1c8700edc52ef2a91a61363234e140f666ace13af14e160b919abb2c6aad666acdd285c7f2c86badcbf8743866e32a663adb27854b7dabddaf6ee273239a2b24e268d792e2a9c21bcc226d5b7391f975b46b73b2c2ddc4e65f2de5abcf81e289172af2f47d923c23584d94c93821172abc906afcb6e7230a7cb078bcd347c25b6451623f2fc60b70cf21bca0ce0f0360e2b783566be7830cb6e623f515a346e7295107dc8d722edcd59ca4ab4f3955a4249c1086b56dcfcb919a513dabca2e07e316683 (by decide +kernel))
    (k 7 9 16 0x5a5ce69c5ca19a13fc802273c37c3f0f161847d2509d2c3723fd61a1b721bb8f07390a2106b02e92a4b93af554f90e38713a2add3c210661674a5994842625d6dc3d4f1db79c2e437753c6b8ed6ee650adde475b447e5b8d967220cb19a35c66f97a72da35d113b33cb6e7230a63913e2a119ee5da4819fc3b5910be79011e8d09b2693478576561f2de54625e5e8fc749e56039c2d4b35c532639c2c8e23adb75f52ddc2b948d61664a7d6d321979e235da2ad5b7791b8d1a26e79e2725715b7cf119960b8ba364b7391853adb891e3923c8e231c8e62b23957859e592244781b7319a6fde52476490367b971c5f0ed2dc8a00559e78686526edcdab32d19ef35dfbb51537791a13a5a44e3fe7f244cb2aa14426c4e077903b9df363759d9312a3618ed4489f97a3f1bd683 (by decide +kernel)))))))))
    (s 115 (s 116 (s 102 (k 7 8 14 0x12de54bdefe5ebd8ef54302f92034328c22e10a7094260953bed4605701a170b65f0e9387a8ebe1345c24070e9f2b8481defa1d262bd25eb04d9645c241315f252b42605e0c1655460a24f1c3c4bc659b9082d0b854501b9cc09aa52f6bd086980d31d96094d460937cc1e85e2840cd15339cc0b98b2d8b04a32009715b026b8bf5cbae70732d6a59ef06141a60baab5d099590d0b51be403748d8b5df26c5af9cc09825184b50b1a7658ad01a8462699cac19f0c174f7243e54174b4af93a7f10133535c2c08e4c12f7a8cc016358aad10d72787a5fa912e4b42058f5d941c9a560346f12e04cc41629a097d730f14a5f878d331a394981bd2acb048247984d1ee6156cb466a903d2b06763 (by decide +kernel))
    (s 99 (k 7 8 12 0x25126744c9e3b68624d0b15af3785d60591d738a05d0bb9eb4c379a1b74b02f6bc78918fe1eaf1d1b9a89742e4bf04341f268324870a034c78a16495af862b4926792327c5b9e4a73e0e5816f36558f42e191f7205f83974b44887ad6831add54fa189355a52f721b50b854ad53c3a18d3050f640922fc5061aa68fe589789124288e544f6922dd48f4049a3304d44bad61b44b51ba91cce390bdd78b118224b445d568b2a931cfd6e7aa4af723ee20c09286aab5a5763 (by decide +kernel))
    (s 98 (k 7 9 14 0x2ad58f2c5ef5a1594255234d4f09548d353a1765c3c1d24441c46817804789be54362e338d062f73475a51a3114ee8c1103e1a29014d1d8b5cc6669826861c2834ca6d095367a443e1a176435ea781aad6090c93ac509e1d0e5325d785f19c3d8869abd5a8d97498a0ed5dcdf21731d2d2bd1d274f65d8fd345e9ba82466e7174b42c86991ab00d37222b70519ca857aaeb4f08590f87a3608e6b371bd89d15269262cf643eda5b68b30cb4445813652e7a489b658f45f2964684643e2c46f17811b99e2fc513bcd1473e523ae46b566d5c0c46c0e58bde92b2c89d960694436525aa319b97a779511c0e8695e412bb1e8c968f251ab03cc5558d7c0eb3c40442fd3740abbc5747c495ad68305c4c1fb6c1fab0aea6c0b3c8d9ae6b20178f19b1df3ccd64b772269bb3f4b0c69e66c4d762e57bec30fab51f2f5fca3c10a335548d026d175743466a913fa4e9f2910d3e5eae06d5824125bb90a704c0c6bbdec1948bad58d06c9e5367e20eeaf7de6c7a301a35cb6b1e0b257ad96c7434ac4b (by decide +kernel))
    (s 96 (k 7 7 10 0x10d7beca2f69b492ae32cdc82160d978a840d96c58d78b094ad1d958e932a27312a87a1302688247b095e8e550f5ad074b42a53810a0e8451a0f56ae741385e992aa3b1ce6da44f85f97620b4ac4b (by decide +kernel))
    (k 7 9 16 0x8a234c000d048f346aa974f41ab11c2a37751ae655591615eaf1e094f197a6afe4b7b56d941f6d3dbd585ec9b38d016f56a34195fa466f1dabbcd9d062311ab5676a4075df6a31f3c776ec1470b41363bd2d0d5ae49689eb418d322e078946ed7fa568d9f1a0f951b80cc6c9f19964d8c89c2a08182ad68b50cd6bc462901d0e46ea097bcd5ea8634c669521e525b60ba1914648f1af6901bd6c335821129a1f281debf2c122b2dd190742c2e19a0edca1a7c394c6d01bd7834278d1cb6d1d466113107a17193167db603a59730b11b67ad929f265c21a3450634bd1d8e36e1ed983db2b5d160af463e58385180533ad715e36e1f446087ea7b5aa86a921030a05a6339bd78041a45a116b7af0643412e445955aeb9e16d951bcdc177c0318d6437d60f5afcb93c2da685ed95ad460a75dcfd491663b1817a9c4a9ec6237c6a40be243c76d0db0cb9a2b266cfc11703e523c1220a6f4a93043dda8c132bf148bb1e8e54e92903f9ec11324a17cb17c2d52dea565375b0c76a9e35d822d6b41d2aa5efd1fa702a916f7d0e1387b4e1e459b719a6c4611fe381b66802aa4db8072f148fe85d5f1599e25eba1b0ed34232579935cc674bc2e47978973f16876382d9385c26aa95e4451b3dba0c374362f55eb03c66385085b6c76936fe08f81e2d9f468312d2b1c9b00ed5e9e3cc20dd78f7546e6302f45c2a093ba91385a2f8789420e6abd4fa507c5ea753f5ea6950604cc60a56e59a5290e240e9ed4958334a310e9563d18ed7a1bf8edb5ef4bc0b125aecb (by decide +kernel))))))
    (s 102 (s 98 (k 7 8 14 0xc354f03b221124301a2006c5e2091eef59dfd903a3381c31bc068d71bc928ddabc3e151b81331637c8df0b0b45a3701be46fd5a07b08c6ac4654db2a7e3e1ef2d5c4ed7d7730c7e25af81d8cb20ad7d8c59e8d97b275f1fb2220b11ab5e8878f91190c6f84910538f87c5951907b1653518c5f2b8635a28d7525af8d1741144690c4654c0685a28de3cf48de23040e37d862c163d13c303bd0de082c5f0b1928d71bd368df4581f5207119534670be446e9f9790dc69aaf77c953a2cc00c6b42ecb0561a008fe3e0f142b20c9044a3701f0c6b049ab5e61199ac0ec7d9116059833 (by decide +kernel))
    (s 95 (k 7 9 15 0x2a850561b81e0dd09e1c86f16261b99ec982cc31699cbcef1576e0ccbe19f0d12bc02c6b84a135e27e513a1fd986635953f1bc755ac7ca02c8f1515627aa03589f0c29e1f9442f7d55ae9469a246e0b1f0cf29d2579b13454bf16cb2d3043314b318b026180d5ae942914b16049999a65f0e19e5635b2701a8d60e1eab40bbc8ab56c371a28d745a2cc0deabe403586e342e17cf54e0cf28ab5d158634d168b1acf2e34aca980e920922e9284c0fc3dac2a334a4534c123385867c3a4caa7745e1c3302c6b94f535e35a935c0d4034670936f8703c223422570a85e199537ae10ae841da15e1509f0f95b30cd0b816ca5963c06b921329d2d5e6c4c17ef045b6143d29f9ec58100d4542d33050cf8795d278013d635d25ef3532e435fbc169609a2860f34543ca6d12560385b25c6bd17e4ca19a131aed5080e79a21af94f2034ac4654c86091eee06bdaad0133c9862cd4682a079668a07027aa634662ab4078d373a5c4078134ad15d969d849bc16d461869b346c3858bb081a57e564301bf4d52a630ca541635e246f01a03860bd4b831e862f53a7a24199e40fc417c17396ae1747c3953521042a237e9c93960aa3395c2e0349bb80ad2b01c24dedba4dfbb9ae96e595c244bcdc03302d54c62b5e3cdc15386763 (by decide +kernel))
    (k 7 9 16 0x14b0df8e3795344e6af87886f2a43302e5255c6f0621f493ae5c16ee5ea69205f650f1bca9a131da14d49b343f126ebc1bc0b54c1e97f65290b4cd0ca980fd4d2a7aa1ee6942654e122420d7650854eab5309224260c26a10a9a5605bd6b596d73d5e3b456fde6581dd2c78a6538e1999ed2cb4082c22d2f5acd6338386ee42028035428ed01b0c826e331aa5afaac48b74ad6bd194f5f82dd66e2b967b48b8660557f8dc48a48a07f929fb1c862459d5629cbc5395e03872c158e2c22e19e97a983b4d73c33e18ed02124ebb9ff36bbe7422d1305dc755be4a3f97af3130344c1771c3302cc7d924d56a9024ad6b0676b57d2f0e9528a9c2ad42433742612ed8f01a6f550e336c82e09b2763d7615189b9371ac7a0078522e1718d34af0bd4b852eb404c1466b9e44bb7838eab31ced01a0728ff0dfbd1807826c4c3201c0cd6af4689f3c6f4499dc755c2ce5d203e1ba40ee00b91c240f0937560ed827a5ca81c280b4ae19c1763 (by decide +kernel))))
    (s 98 (s 117 (s 120 (k 7 8 14 0xe9c4460729a234fcc880af470fa880ac4b7584bde6dd699d4279927bf470b53de2596d923521dc7429eb4188d8bd5202703ae648809d0685e30ac7e9e144bfce545f0911a0deb156a41a2c84bde2341c970344a1c4b0265f284832b44e0d16ef78a1190d1792838ae9945c3ecbf2c554b04a9e60183f46842a25b0dd62b070fb3f06398da04c4603e491f4f120409a7c10add6837ad2ba4bdf2485496a7be164b12e92f7c2c9765c33 (by decide +kernel))
    (s 128 (k 7 8 13 0x128c449f2070cc74f658a16437d44a86b5edc06888389ecb05b2e8cf9857d5cad9f0de3227d9517cba04a128cc730311b5709a3a6626d9726695c219d674f9203508d9e3a5b55177b40945ea24c5c2f1c4fb24678a1623018679519a0d1640cd517abe5d221a1669068b7dba79df2a028b42e1a3d19a64dba66abd1fc5c33b2c6b59b8b3005161359869567c58d77d4b8e031188dcab2ec3446b548eaba6de4913666028bd57ab2c5f90d0039b844b11a333c89337e5367ca4785ebc46acf16c88f8bc78f5ae072afb4d945f2a333523c0e111a1683 (by decide +kernel))
    (s 130 (k 7 9 14 0x5b46f83cb6c5f0b59835a0d8f3c96d167079ad9637ea50685cae9e06ab37aef159e68948e6f1d6ba1669462159635a2d3c8b34685ea05ecb4ae920aacd16ae6f9f17597ae446663346919a942f9295ad34190fa6b50574b4679a2b2c4b971eee5c52cf247d18908d025e54fea7a96667921a0d8b5481317b6dfa9070a838e25cadb2d19aa466e1f87d1d9f7360bf24d9f5416b9e661095b736e04ea41a56b909aa7897731cff3e4e4d5a29e2451b027734db811d7aba2d0b018e58f05418af2b1ed596d0a6a4616d81a0fab8db0ac7d16436bbd120dd4db89715b0d5cdf7e58da04f4763698832da5c8485625b17aa27d90aa0d1980c72795ae236c98e7ab41a56f580d8087965770572572935cd1b2dae20f0bd4c295a301b0196a5683754becb0260b476a29a8c2db0341c654bc0ebf292b51baa8322eeb5eb0189763 (by decide +kernel))
    (k 7 9 13 0x35b446a879cd45d2ecb5a647a053700d0b384a50d6ac5e95a301b09819cd36e95a0ca6c5febd589709e5464306b7536e95d96f5f2446d00afaf01b0cb3c6b94e1e6054cb9f04b83d526de868d2b09ab5d1b80d8196d5a3b739a6cd2b41d8e128ba5659dfc9466b5dd51ba2fdfd4c5d17ca2b15a1d2be9ad45ae7794da2467caa584612be5d524d168cd14cbd1e95a0cf2b5d168b451aeb5ed3b1c3aa2d19aa60f4095d962378e8292f4d15d4bb6b9a2327d5a28d75af444304f305e9fc10596858d623546c77362d73ac55a969448ce12a7c270b4adb2c7ca52bd186796d42b6a4672963c1e958966b4982e92f4ccb8e60fead0ba18e7d6bbc244b36eb4cf35c2a3c9e74fd1d9724db896b4ceb15b3e86205d04244b1c812cb5a68cff3bc1c88d025b31cf56c345ebc4fa1f25cb9cde49d634cf225ad34aec603 (by decide +kernel)))))
    (s 100 (k 7 8 15 0x85a855aa870f8c140691d8bd592ea213de3389b391ba599341a8c0af86359ac00248cbc8f0a278743b182c2a510c59c29640fe723be5a88fc3c1ba41488e9a1a8dd2146ac46c24064495ba5462d5b170bc32526f6bd7e56c98192a73a4a240643d2ec64b64f3ee44d7fa7c112562cf46f9c78f83d524d1cdb81f192ccbf0c6b1621689f1eb0be7e1e0f548e990a6a03c2d1679a2019790f86359e60f319791f72c74e22487a7e8ec765a367a205a2c472f22745c32dbe4897bff325b17f1c0e11612c2b131daf5f8ed60725ab92d13ca5797c0a48d14113b1e8dd2d5f2febc54574bb0ead4729ea6adb309b1a5709c3db38354d8e5307faf5e44f5c26c6c301d0c4b (by decide +kernel))
    (s 99 (k 7 9 14 0x2672f4cc0d3397ca4fb8f77498e07258298055ade6b1217434489d0f6581f8f932369b82f5727cd7e4b177983c9e893ee09f72260b14fc61368643e1e0d9247e48f710c9051e60a232180d6bc0698d6893ca8c62665d0b0180d20b49932f6545c97c31af102e4359558471af8679cc91f163c6be1a337cbd3809c8e595201bc73043f5b2b479931ae4b8192e2e9e79e180d1ae034cbdd70e4bf0430481e4880d685a0f9412c7e4e0c8b055af182da05582d04f0a180c150f646a820fede2b92135068cc69ca62907e3d960e4b12dd42f227511c4db21027ee732204b81badc20541f0c89d260009233e9e0e5f9933c0f870817e06b034190dd27ddd21784deaea990353bd2806ea250792dd3490ac8b5ae9349856b518298856be1b0dc2cdaa7d262a09ebc06c312e876335ab7ca50017a3c7245d0f037583ad725b2de606b563a4bcdc1624bc18d0b4f4cb160943f560683218b3 (by decide +kernel))
    (s 93 (k 7 9 18 0xe4f9ef5a72db83c8a8f2bdf000c89a2cd73566e5c62deff3e8b45b1bd7e1f292dab91a705b0f000d9528696b825275202f3ef95a5c79c2d11f568bd7b1c06f5d0f9235c13078ac152be48d72aed42fb20482539d1456f5f6528123dd29862b658301917eb17d57f56666ddd315075ae12f7d0c15d529f2f57d9508c41a8c3efd922e0615d90d384e1e9984156bc2e29f6443121303e1c24dbd085ab5bd63b40f65e0e4bacfd05ed43dc547ba8e11ee75ba6062340112570b1dc68a39283d55e2a58b2b45940ec5a0f86cacdd97cb81c2a50d05681c95d9a8e113a8809483d191374d534e3dc2f15b4cec8570d507bf56a309b55dd3259140d6bf563d18136480680d81d8dd21f77a0f3923db0047d5eab65788cc0615a2728cb0301b24178d3b585a3ce4b5447d5eafab0c06a309b25d9508c01b66008dab3ca8dd1d5d0d0231c0649db0f9764608d2ba1d8cb247e4d0536e8722744232a2c82b37419b744ebc52d7258ae65abb2c91d3226eab5d8c59e673283758bdeb9da17f53df29c02c92d89c1c552f4381c57a9eb63b66cb062ca485f6435e29ef4e6c9fee07757ad2f627a36cb66a9d0d03b1d1aa0f33ae125c227bc2691497035acd692c782e49169285635d142f14b16c3ab7ae87e3 (by decide +kernel))
    (s 89 (s 94 (k 7 8 12 0xf48b043e6ebc64a2c6525e9b007634c95ef44792f4c30de03a2c669b096dd603788c597b9d242c8604e122711a45e3e365f4917e0099e4f245f8e2e06d919a44a203853058b911e829c903bd116c3bc91e2cdb24a14fce8916e2321b0d948b0d9e203bc90119e539091322ec7a39526e734a869e2d1f1435c299e7aac653d1a39b3c4a7d37d8159e4af0014c8b85ea121407619640e431678d6b (by decide +kernel))
    (k 7 9 15 0xccd1f591bc799646846cb676c81e9be90de2ca2e547bcb394af7ab23672b2c82e4c950e62321813ecf24bbc9517089ec7e922f442cce6eb25827b265a26234c9646911ab321f0c16be7816d0125b2f8c87882d92c59f247bc24009c89c23de11190ec7a39516f179f7a21ee23329b756cbb1b6648923780e8be4c9fc962d8777652480ff990c09f658f038de2c59a5372f0163226b368b847bc2c8a27fb64f3222d118515990d25a03b2c87c3467990af890ae5bbcc801ae15e8be52dc15f942b92d2dd813eca3791f0c9682d0a30f322cc968f74e42c78504e44ec7a384468d792c2bd1f0965ba40acd6c0531e6b5a8c97126a3dc298cd22f4423166b34d598b46a14c268d228598f309a33629599adf7e2df3c2eff94ccc464b4b223f190c546b91feb1785ec0b243f1e246b7ae13890ac6684d61b2dcd519b335aa2e282984da2ecf0e1314f5faf83190f06d57c5999cd6a5ac6b2da134432813656af42b394f0e2d6997c62ce4bf50be12271e1e45746ecd999edc5ab41f3654ee4422cd9e6496917a92388f8bc4e2689b5eb5d8e06b3596ca540053a2f92a445085301bf903c951635f2f1780ae2cf864b45bea45925c0e1f6f47857605340f2435e668f1e057166b596d93d145bf514d1ac7988dce275970acb39a734b026c3707acce7b9cde6ec5f27c0b2111c539593c06d1e3c01f80a7c34566fe0080b78b8192d0392654ab051e70e4bf0b590d0b (by decide +kernel)))
    (k 7 9 18 0x1bd417b522406794a23aed4ef27c0d9601e6010f1dc8129b80e86c5a0d11b7794fcc493e593c99b661649931198ac9f99267031503a376cd16737c886b98e19703d0d8b34f5e20281429a8f8635d8d60bb46be1090a705af14d6b99a81330890e4964311a8de5546d433d4ae14d3d5940362d16accf5f9403e1d0ec60992b0d5b983b516d2a93c2ba8c6982412094ae0a340a745c9635b290b1a7c1d692b1670b1e59ccd087c643862bb33cc54ef8bd59bd7237b3ccc2f1503a8d13b56c5b67981785147c3c1ca42f94ca5ab81c23deb3acd490213545ac6691379b8286a384bb7364a4c00c411257636c6e170a8ec9140f17a80e4495b0ec6b04e68903c0052b21e962aa386cb79a0746ac3227cef4753c664beaf1aee61964b01b176394ab7e1040ad5abe22b05a212b2192de0a721b076ac86908ae4b94a9c15ab6488224aec62cf464b51249cad2c070e654eca147c90c07c3c19ed9283c8ec9d223b16f96282452388c46d1c0fcbcbd5c96f9cbe0f21993cce646bf648641b7c81e48c9853e18d7a9c71d2d2b16685c280c45747179e5f215a301be4280ed96af8783a4a13e508c3169925a04d928aa42ad3c09b1643ec81d1ba674f6aa2c06b17d583e41ad83d0bcac33443c7ac87c31acd4146256a58be043c74f052bcc81d8bd1d8ecb (by decide +kernel)))))))
    (s 95 (s 117 (s 100 (k 7 5 9 0x226734595a58119c16bde0e5f634ae92e43b40fdaf5bb483591e52d78d42a56f5a13 (by decide +kernel))
    (s 94 (k 7 8 15 0x99420285c6b64ad19dcb8da05e88bb88e36c25cbd730b303350a294358e77a179641cb5db35e170ff2cf24384e1f442378809e0c468ab5c6b8adb6f459b755465a7e4147cc3313b7ecf1f98009ca7a8cceac6bbcb1fc98bb0de2026e35572ea9027e70a85d55aa68ea34ce9a2d1714d15dbaed6bf0bf2e1508410e574e4bd3a1b108d5e1e13717e09b8daad29d81783f180c4682fdceb52fdc0b4134e134781c4211ab75a0725c5db0f5497603f802dcbaa79552e4c0b039b38daa3406166109e0deb1da07bca280dc0d3fc89e0b9d350133c81cc763 (by decide +kernel))
    (k 7 9 16 0x17dbf43ddc35feb2dc7bad7d91be7384aa7d9967ab40bf6d92d548be3cce98247baa4788b45c9774f8b91b830fd127c2c9f45e65c66301ce752e24fa2f2812b5cdb8a8e56b1e7bb786ad63df76b8e8a4b01c8db361ebf64e9d4d7daaab5635956337a9af7125fa9e72be8557accb1ccad3a0aeed64ac771b6e987c3f4bc98e6c6d58e4db8f24a460311824c0de47851a7af86c9704c85a620dbf53a7e8b410d78ac8cd46b8deb58f31c9832c0684c769842e37d2d33e96b1330f5d89cc9e8fbcc9f2b34a1dc08e4bbc89c32e30be532ddd44b4279952767b2e4c6987f66abb124bddba04b0afd42909b567b5afd23cde64b02e46e65ab41f17cacb5c65df1cb9d862962e6429f1a13319aa1dd59b9096662569b0438350cf0d005ca78e831e72592fdfe99a010ad41f0c4b9180d198e506a5c48f2ff499e392ac478c29aa0c69eb4275594d1bf52ab545a4d71be8be2c4e6108eabb7490b60aaf6cc557efa44a63590d55af45d3d03900ba2b81a7a901b9cc0b8f3c517c598dcf00291ce487281f83451af44606b42603d4f65c5fef5247b1488f8fd4811f2833188d1a70d52392d0b (by decide +kernel))))
    (s 100 (k 7 8 13 0x2969e696f0e93a302c8f4b5c8094b74fd182d22074f4ad18170910edfc81f2b7a427c3c1a2a13320b170813c4a1387459e60f0a1e74ff262c0912077ce5ef484f8643052f212499a6e4b95e580e14dbf599e1426c5c285f866b4928dbdee00b72c6bbcb95e689c8ef22f138055cf63be5ab4f8301ce74ee4f5a1312fd72f51a3df3db05b511212c32886034069377005ee7ef46416e5fab9f8e45c81e649d265b97c58a48fa7f562c08c6034481f14c3970b931d1243d18a810103e8c0b4ad552ff52274925066e591763 (by decide +kernel))
    (s 118 (k 7 8 13 0x3578e0902f0f4a0dc8ad315d2837c18976a675a7027b1c113c76f0ef3c04856917bef4903d5225b53ea75357934f46395af066b4782e5ad0d603f563f280d3c20a560ad605c2e57803f0f07ab4b29a2f860b96b4358a538b429a2e170e5d65cf63e062ed24b83468cfd5c8b2b5d5625bd6f9e1eab497e0e15090f0cb7c246ed9e6f55baa17c31a70c9c38c7ba81d199aad21745a240faa3582d7bd2f02cb7a99d2f420cc643 (by decide +kernel))
    (s 94 (k 7 7 12 0x45040e04c17ef059790cf26772ed3899f476325ad9f182d2009d040064de126017d195fa91e3b74e6cf1bd783c72ff5af5b81afd455c7881c18a5d68a36f9060268bc26cf3982488e4c99817f57bdc18ec605e2a12654bb970aa937b182c06a8b55421bc1ee15e09176372e18203dde0855be50b21813e50ae077a85e9864b487892ac4e731a10d31d8f4683 (by decide +kernel))
    (k 7 9 15 0x84ce05eb243870b99dcb44e3a365a67c940d31b9763846fd189c4684665ad0264f0be47c3cc85372f405cd3c37c8568f070a61b32386d921b2f1e61cb1aed40bda6171a392fd4c76302fd279d0e333f2c9eb7c8fd2edf4fe972e1c3f4ed5c80e08ef3e972e1d3b5769874663251ee49f325ac8b12e722a0771a391be9e1cade39a8d679c64bb188f53608b41b648e3972c72e7917690aed279357a21b908c8b8b32f3225a70bed2838b13873d4fdeeba34da37a0f5967458a81ca6d1fa78171aceb3c89ef4797af2c6873f7b9f637198c1c3c387a3cc7a707d643864a8f0af4b8f946f955658d07c31481c2bd2e365b3c908bf041e8e46c5a26d4463b57b9a42bb491e65a2473a722cc6f59a72fb511bae9dc88bb18e7d24372658522c0984da243ab7f127e19a50eaddd78bc7c7a392e54c02e59a44ff490c72e5fd73903d071f3999b47d539ce56630279962e3dc2f6bc56d1e428bbace64b1262e1732831db27890563ce47c35575126ac2ff4a1f8b852243bae258b12cc66b9902fd3c741c8f460346769138e4688b0643acb0540988c87f993e50aa704f202304b177222deb75718817cacce39919aa00bc0bc0d7212c46ea0c22ee445d8eab7595e5e3dcb138248b30359a8576087bc81eb5c306c373bf1e60172d69d78f91c31ac066b0b8335725a1ae4bac8de7b74fecad02bf0d0e79d3d56f0d0e23e2f546f4063359190d0b (by decide +kernel))))))
    (s 92 (s 99 (k 7 7 11 0xe9a02c75f1f2f9cc60b40f4ac5234a9e0258a46b8ea3d49002c4f1e8441a1788df812b01e24c624c216391caae1c80d70d66d11af4241d162a815681f83751ac728716645c0e4ba51cc966b2df887ba8de3891d60384a9c9205a387c8d22e492aff38302dcb4add5b6c01cd33fad11eeb36069415e6479071da67162560592602014b90975591763 (by decide +kernel))
    (k 7 9 17 0x372bc45bd58788d6a82d86234cbf502d1ee840aca98ac835824084d470b5764b203c685c2b05b2734bd0d3f59a40b85005684d460b5562f22df685e35c55102e2b4270375b4c77411591e2aa23917a28342755bd7b984a99a488799a7ef6be8becd11b73a93a8dd2ea5ce4e6aa714fdf142c6ad0516ea2dc54698af318685e05ddd39456cdca2b22e07258a4b92527ec85f0996ff5ec1ee234e96b8cd1e7235180c150e75e4685e8a0aac698022ec7b93a40ea85a9e2903cc655f16eb98c53ae5cc598280a945e31481096ef8063d4ca429a920ff38795952e635aa99dcb2a684c97723582d8af9b4c10f068bd5e284dc8f3caad6fe99d4e284dfc68b7ce432579b4cf369026635e2a11ad22c93136e85bb55b6bf924f30a789c9de5e96db319aa5f8c69a0d769d3aa9e4742dcf25c3e0f4035aad0c668ae1fa34255a0e1c870405ae4ebc520fc654c0789422771bc54a6d9fd385c22cb24a0341a45f8d52404bb91bc9b1577b158134d09e0d53a7a5afddaa33e214278302ca9a0d2bd06a2a771ae9469916837af1c7ab478e82a70929c492ad17adc6b17318172922e548359a29ea709f6eb36e9956aa6365a5df53aa98cf9aaa011a07a092657e072f8b8059973c503f1506e5f15466006e5aa7f2e5c9257bd013c514bd6a374ddef500c76916605e0d02e1346992d51e2b9e2cd0645d8d2b1c99dd64f919278f1bc2887757ad09873 (by decide +kernel)))
    (s 125 (s 89 (k 7 8 15 0xc4c1c06e5ee42b692a40c474b8981bb36666a6ad50711c8b49166ce94cf21698322142ff531c8467792af275180c10055d974e234c001054e09b2ccd7ae3466617a24c7093ca973161b3ca970ade63962603651c8500605e113e113d498ad3004dcb2a4932daedd699792bb2f6a516980cf20711c13226caa5cf22086889430c935272a0009b970b1c940e23b994d2501a22c11c13d19570ff765e660946650a73302ee58ed0bcc40e1fee940bed2f455d35280302d4695e230a68c8b4ac14bf2f71bd4e046ca05cb6ad1cb2a4936553d57ae5e212b826e346b8f1394dd38811b55f89cb4acab0e609ed22dcf07861372fcc88c540b2f55a2423e1b50e42f4da27b9e05acd11917036502e47c522e230e5c2da9822e0755833 (by decide +kernel))
    (s 86 (k 7 9 15 0x21a478cc669729fd70a54e06978b17a18e133cab399b418f6985beec3000c86c9167a5e8e72335c61169f4d3e65f88d68971ab3c53af4a75dcb7143f563957b6f05fd4a9ea54b1db90bbfeb44df2d36e36e4a1b1324d1756500260302f1513a7a5fa30e70c33972d7681e87f5fad1ad4bd68971f0d36b84a565081ca977ca2a70e10d58bc0dd3c20bb17920390ff3a9d3f2bfd789d3e073378b86e5e2c1762f2407a1c1799cce535e43a7b8e336b240351ce489abc632c784862cd2e76be58981695e8e19d26734973dcf84d69d25c856a8bbe539ee3f2c66b84bd469e6a8e9e64eb911c795d0d54570fe1f5b9d130a54db2b4fa6812d5cb719d7990bd68791572dc68cc56db20bba55549f454c9746c4e3204d2b018975923c652fbadd34751d29073c53434db15cab065f536e9cbc687f58cdcbf1cbe874923d539604f122921e25fbda64b062ce07a5a2dfbc2866ba729a320f0c21e5e03618030522f874b0792d4b9ee3b4a2d6a63413648143b674cf325070aed34116b9e44dc7959256bb850e99cf0e1980c558bd54941c8bc68f1928de5e7973e85d719718a48a06958168983d269955c19397c0c899ae9f4902e92bcd54068b381aad538dcb0515aac0680d54768130b4ae8625833 (by decide +kernel))
    (k 7 9 16 0x299197a2e0470a078522f4f0ce32293aebc2ba561a34c46d0ead46e2730c96ed98638466038cef7869bacd53936d99c385c245e84254e4bbce9dcab2f543b4c7763d41530ad36f08da5c92ead92e38188d122f3981a207a1a6dd55195391b2b37839b1a87691069b65cf3bc668560322c4bc4da48f02aac38f90bd1aac002ce42a03960b431182b9e458960cc3227226cd1ca87789c89ab7495186d1ca8a3918ae25db8b14619e0e381fe589a784410c32072aa1c240e77c240ed59536c81cab81f095711b939cf5e34f0f19eb8a38ad73c9687a5aa652073a674d454d46c370989a7f52bc89cb84ef8481dab25022ae862ac703c274d540e7592d5703b5654c4ba53a7515ea473e063e42378aaf694d18b34af544ecb35df98af50d505263978836f55a34bcab0e66ae7ac85e5797770958cd3bf80cd918a95e95e573973f168627b25dbe88502e043c512058950e463b4869c4695ee5c2f5f434ac07494e69e92e59170ce0b (by decide +kernel))))
    (s 128 (k 7 9 16 0x312d92ae1427226ad97af0be168b1471971c0cb6bd51e46a70698b15458b354701968e8595391a250f8382f5ee0472039c217b549cd205a0dfae39a50b0e0d60b1993c660634c4bc64e442ce19a67072a3172e32a607e56be525471d0c5455ab46e5981f8fd632258737dafb50b71a9e389233c4570eadc0b1274a332f23d8dc035f0e060cc936bd4ce9e1494e865607cdb97a24060ce332dee3bf5c501c0bc78fea598181783454255aa51fc5a2ddf95c701d8d4afca0721ba78e058331ac55c177cab49162cf532b15dc739d19cde39042ca9c33319a4ab8a82d319ad172af23467890be1f055e46a335551a116cc09b45c76a59a079166cdc6b2b56aa45f8e0603542b701a55e4e335c4115711f161ccf3c38f3c83c34666a2c139171f898d0b1c8b71ce93c9a741391f1a3f286be18ad94d1310d5ea65ba305947cad32cac42162a34ab47b9110599170306683 (by decide +kernel))
    (k 7 9 14 0xc4be7415344b9217f079aa011922e11db434261377bd1f1d1f8f076956e006b86804df195302fd439b271aae18df492afa335804352fd1e1e54071c6ba495302e19b8d424cd5a759a6ff7d1feb69da7ab4dea9cf84d09f9679d0c7f273fab2783100945bad2af3dcb4270b478adab5684d28a980c528dc0eaadb5c80985a570b2962e018e45b8e87aa17d240b62f071563e04e3a4d42b627a37cb506897b8a1c285c2f6a44804aca9f8c4bf551ea0b9fa119d2d90a36196d8bd4af3ebc3f56ad19d2d90a32a77942c4901ad3d548f12f5287a9372c9696d2e057a2c16d162b842396c3c542721ac16ab08bbe50b2181375a75c66c5ee0898cda2c2b8e5ced34eb910abc639024a116c325a45c87a34553dc781a05ab9b5e8d68b628544297e382674e1204b0fbad2124d5544133c9e649a2e5e4ba9209b8c554ecb62924d56c775104fc644d171e0832f5772f04a5b2d94ad71183bb5c35a1654d2b35e3fc11c86f1cc9a86bd4ea7c10d19da46f351a304342c19faf2f1f45291f031a78bead5da67303d045b0f56390f851e8e3a3579560b05aba36aca9faf288f10a132a6f972c409e3a32ac16b92702f5531c1c974645a56e350bb8d2ac39bd683 (by decide +kernel)))))))))
    (s 102 (s 116 (k 7 9 16 0x154868f3926bf8bc9fd3c4d4c1624e16cfa39553c82e4a9c9e140c95e6ac42a0ed32f8597794997cad4b460f1248cd4d6953522daa525d9635f2e56de25d54a975ca9de635224cab29a25f5209cbf6be1f28272bdbca9a96081e4763d4e54dfae146e63898b85126dd13a58d609a3ce919aa891acd9ed7c39db27914ed2a96f478278e6ce54eb466d605aa8de4a35a7ea787cb2dd688c02f6b2a765e0c9225f012c1ec79a40b1ac369df220f2a74342e5344b91ae5247b12eb521491ae6cb41951c6bde885334e1fc943c69865a8afc52a41e8246a334b8d2e6a58d7ab679d751a34c585928d38552ec63cdf6e128f4e8ed284a4a9bbf458d6bf563e532dc76edf45a4d43f0b02d568f01b7953b2f07a9b007926c4b795b85a8f4e8c1815aa60b86640deb9b1866e8a9f57e95cd82a63ce0b7cfa40b5ae869592ddbd0f4c9a708698101345817c904ede878276fb2f8749a057c8a4d26a9f12670f4bd6bb2c0bc1a66150f1a767a6419640464a149d47c9e65ad9e64f894b62e54efec99343e42646ba654bb2f86a9eef274c8d2cb02c6b34964872aa78d76a05eb944934894b61e254f7a0a164cf904dd868d361f95ac81ad469365247ed30ca6d8ffc9c94b33d92378524703458f7792d91ea6cb4ae52a792de50af352a55a910eeb851becb42d076b2396cb15dac3e4ea9b2d19b242f2bd024d63dde890a63996b5a8dd6440f89a13 (by decide +kernel))
    (s 101 (k 7 9 14 0x2240a38d7ae1614a9c96085f996ac103e0819d8fd5018874e935060c61ddf1b66fccc676b8330bba3198dba11a159841a97035af11bafa4069f7a291b13f4fa50615ccdbbec7a7468046967c469f7a26bf099074d95dee8bce4725c0d63e6593430bba52c53b56331c0dc608370a325695419fa5cbdaed54ac117e969a55c0d0a151c6a8d48cbc58bc46ab0186bf92cda90c9a8ed3a193ae7ccd4cbc82e6e36c9f5392973588ed494cf10f5da95614444ef454e16d267040b8206763f4c2f93d24cd8688332b657ae6ba19a5d76f49b97a240f06f44dd4c9d8cc6795dbc26b9ad1a3a7cb5f9b58d74a875a96596c9a99351c254b1182c963e829763d582e0a7c8e6b71d569378fbbcc8c6d77a291aa68acb14edf199af0f939a66a5be15968ce5632578578af4a9daccb95bbc4699683ecbab64098f18f75f64ebb37595645d2ee19cadb3f5898ac2b32d6b518aa2659288f57bd4fb5a0d92c5cca470304edf29a2020332bf734233ccdd28cc4ed456a332ce6cded932d4e239155a13 (by decide +kernel))
    (s 117 (s 95 (k 7 8 13 0x31b39b39adfad5615ce0745dae7363266cae2c6d7d6c301a07c3db3a5b5e0340f87c8d46bded9aef4524c12a9200326605e0d2b2491daf0295d3daf31a96bcc253fae17d3b5f5b0f336ab4c1f2c10235300524d5689f17838670baba8d6024becc9ec9056be53c81e9580f5347c97b5e0f5225cf344559e49bb6d02fd54594d02e5dc860c070b2debbba80252acee358137552e6bc1bd4d788d35f3da9f520f97000e4b119e77b9e599f660b44ba646ea2392c1038200430dd7cb1a0788992346b86814b9ac1f29bcf24a83cb01b264b45beec099c10297836b7182e7556ae4f9ced70cc123791e12a7cd684d0b (by decide +kernel))
    (k 7 9 14 0x2d644df4b0b9d2bdae737966eace216729ea714393e1b98c86c9def42f5494b5acd1266953cdfab672511a570b37ed40466faadd2cb5498b1daa78ed6380f6b4adc6d94642d4d684db3254af972e34524aec74382cd6de539d9d73b598d73d568a075273917b3ae406d695a1196ef65a2757c2f469dad2b34b9f6f4bd935b94f426c5c568b37b67692b65f2cdb04a5c55e7849779e0a79adc7c4735a281f093914a7c3e523dadc66a54cafdf8154d684d47791390d93a2559c42381c9e5995739aa1353ef22351924c94f2488eab9ac59a0c7681256eb53dcf4945f6817e2d14acc9dd08f522c00b5baaaad3c90e4313ee701e7aa8b1380c49e26973ce619f0cd480f75af11381c6849b2c25c09ceb8591c162346bb82da6b5a800866b7cf45e3da9cab8cd449c403326235c8b2eb41c96eb77ca78ee95a4172375bbcd6462cc12a7badd68b234270c9e722dd899990c449e3e7ce709f1432382e16aa16a886b9bad06239af14c3264e24c26ddeb596581506d9180c36c9e8f5cc0e4bc3bac2c3bbdb6e501e0fa481e490659e080c674eb75a96e993fcf010c166246e374e0ccb8d92e731c33dad0b (by decide +kernel)))
    (s 100 (s 119 (k 7 8 14 0x1894ca1386142ccfb94612d72e49088460b2fb6eb0a68ecb34fd77da4ceef7da5c26287ac76e9ee3e4993df284d3982e4b4d1885c2ee746f788dd242ecb24b118b229ba4a2462160cf878315b47a10c21e29a9abc42ecbc4b240f4592f9e84cf6803085e307833a9ac5c536a84d79b270112118765b17c9060ad42c56a1e0a0cf06995eec5de909f0c6bf574e97490747b34e907d96c5ba74f6222cd41be0e920763f47ac131f658a419b8ec62b4b979ba92f128432c1417cf92c89c18e72bc2e1a64bcc914ab8cc685c299125089301c39fa598c198b3 (by decide +kernel))
    (s 95 (k 7 8 14 0xf98be142e9227224260791f336a0354850325b8ed708287690c0e14d090830540fea8525b8d09c3cce1703836af5809206679654ac2cf23c0ac0efb441f792dc76af79571f0abc0afc953d60cd09817834576e01f26792c17098d8b14f0e16afa405f66893395c9ee395b8a178809262c299ac1e95d562b952ee85bd2131af53f7a57b5f261a031506707aad85f914abdc2b936503f14160cfad863b40e15c19839cfd2576cb5fa307c3bcb9c0e035ab8d34a0f03a2be64bc1fe4ed2ece1691f7c905913066c365b8bdb2c44e542f7ac0e2b63b88d3ae1e9497b4e5ee146f13d744ec7ad5de938d9e1a8dccb9644c99833c1817a9454ac1fbe4691416032503c1fa079de42807c18a5801e183c6bf54ac477931a192020b71b1763 (by decide +kernel))
    (k 7 9 15 0x29752e303d1287b9c6f2c8d600a2a80c3a246b71c2b856fc542cbc2b83e779226670ae34629ebdc69ed485ba6ef4221a2921e960a35df6c0218160cc5998e4b558caed166f972cbde80baac1ba6dfa01ad91180d6693760f4276af46d98ef2dc0f87851480e870a2cd13c358bc900dc6f903b65ab4dba4d4e3d1e20b24f1a2787870f432573dfba2706442cf4f058e61f864af3639036bbe689e0e739780a1be72f721660583331c26a04c4e06235c2102c470b46b8f0816e315bc7a5f490674b0f11d315cb06257a58aa57709781c56aa1e9a15a560cc0b61caca88e55c6aaaa23350271a53956bd9203892b69a9795ed36a8c7a5ee528e00e05b0feb2db69f2e13a2434d62fd49580e16a8e6b505f23054aec136c2bd32afa619926958f3d4d5f2056951280d2b1183e7b0d562738432d5c3cb4a60f9e0c176a01b0dc6c59a5a8171f640e95c2978335da754a9455b56961945a54012f927eb542b23266f903b5384afac0ba1c1763 (by decide +kernel))))
    (s 118 (k 7 9 15 0x65abd2ad48faa4a2676b6b55a545789e1e4358b2922d86a375c4852ef4395e891bd029685ae4f281d48f5216775a566903f0e345933cd64683450f77a265977c552caeab5ce250f75a56f5ad749a4d86c553385a5eb58330e591bc138434812b7af52b7a1eaa812f15ba9e1aa40b9541a1634c06ba857048d685d169943a9643b2d33290201699b234a141f64c5d2b549ec81869b242f8679503402c6b65ce01765f3eb9e2346a69326afcb52ed643b77eec92acd3c351c2b1f548777e2fdd1e199755e2a50b8788d72536956b21dd76485a0fd508d5ab4e65a656b24c2c560c3551c299556b93cd508d0b418b39ad1528c7b25dbf242bcd717895ad0b2cbde092ab222cf3358166906192a78f0659669c576fe7e2f16b95ad0bc504a960cd3365f0ed6cb8fe48334ca5285ac0bc18a57b8d7a243ecf5cc1e2953ecb62c56c5743d56a1e0cd4f04a148d72c7f2b1742ecbe1a646809a2ecf02c6ba50a2322cb2949c6f963d45deb95065d91176b55b94ad43d6b95c9654665eab654723f2f0695e05f12990a745f250f52c8683515a667eaa891caa1f658d6834ce0a4a1dcbc4b0eef14b930d3da75686f3e30419974acdf9bc519f494efc2eb959bc928324c5740b5a160924a0c19a9699c1091ad32a5d53b4694b2b9ae462cf6b (by decide +kernel))
    (s 121 (s 99 (k 7 8 12 0x4ca53ac1d76e9fd5c4e8589375324da848711c96c91a02b4acc92adc8185a8513a0eaba523a1dd54b248904685cd69933a06177be4d6a1e075465aa436b17aa6575579250b41a97b5a26ef1573c88e8e34b33f6d3a61dc26dc3b802ccebb656897d672b5f84cf32e341c0f1253f44d7760fcf9681629bbcc8a7efcb502cc76a53fd669f6a05ad7f3669fbf1f93559e8de3cc998d23f6aeb24ed732d0755aaaa6538575e94cd1a016b5a5763 (by decide +kernel))
    (k 7 9 15 0x1a933e6f25072f667158f6ba59bc46d2ab3dae463b4b895fa6af99b69bbc69d9d2b5ad154d83103126634d518063dac14a6c1dcbdbe48a6b9f411bd54d665ce512b5e92b5917b7b0c36a33598d9205c7b5c8d56a2658904693526996634ebb8318a64faafe4c9dbccb49a63948893daf74fb793f6b1270335ac9cbc8b6b33c948b6f5aeab1daa9c4e9777ad695d8f4609b0468f311ae393de436f962329b2aa79ac8dc779ba11cd76a6dd6b9a68bbcc5615d29ec991b8f6b15bf35b6b9d79ab393b263baf2d7870b842b646acf8846791e10356af2589c4988dc25cb9e45246dccbccc8f6b5dae7a1aac0dbc59ab1f14f2e5758ca94f32e3667ccf55f84df32e39cab77e11ef72c94a79971f33226ab4dbab1523de484bf171cec703b5e1a0922fbcef223c4b1c12a5c288eeb957efc088cb9acd599cdcd489b262bc4c4d4e7052eebc4b1cd72f2224fd79ad4b32f6b2db795660cd47395d1bbc22eacc164cd71ccc9de657ca39996234c6ab3d1bc5ad5d763aae5247a934d04d2b9eadd8a2924e0844c86af72ee4342b24ad645d8c136404b13b3b6d2e615d29e234bbaf70a5ab1b960953c136322c568538f6b4ad06eb49c3d069777baa973964b9e478b3217cbe213a0d6a4b348dfabe7b37d4c5313a2ede46e345a9c5a7586a577ce646635489df2c710b5e948ec042971775a0d534b75d2a96b5cd79933e2837cb87cade45b0eef64b12d18db8fe25c1d5d626687b75bbe5bcb6eb29daad32e7348b9a1af860923dc71f0906f0bad06a5a327cd79ec931c8f6b49b8949b85ea768eb52c1794cbe13533a21f96686b1188d929adbe4624d0b (by decide +kernel)))
    (s 94 (k 7 9 14 0x34830d3cb85a3b2e73ca87853b3d26b1635e2b95de79e51a0f310358356f7a04e1e04a6e795bc18c301e0c54f32b858500dc765ce4f24dd45df2094a96b3cadf1b5686df958981007cae5b8b2f07b5816abeae3849d42e3c5ebe86ca0dc09b23dfeb6545abc03b8d8bb9b05c79437273991a0563615c607c2e8634e968e2a01c6c7a9705a2e283372eaa34d8fb9c2025df29d18330689d00cf545aa067a5ca7080805d0d6b94ba5af026b962e1c3a4d03b8ef325e124ad64cde6e949781a4ce59e1c69eaeae0f4b578b02605d9763249e6cbe4800a789349e40f65f97ca43dae1c60854458961e2a93176364d713345d9e79b18531e6d944680615d15c8c7d50276311a4d95f2b1b7b175e789b12be5618bed615964d2a34294ca65409a97897ade6d37266d6c33cc8b222e8479b3f6bf2c564bc1128c0d6b1ec36bb180dc683 (by decide +kernel))
    (s 91 (k 7 9 15 0xcb8b0b65d01079920db439af680b23d8dbbe46de4ac9920123cca97b78937c81c2b8387c938c3681d1bf126d95d2cc7b5d9799b3dcf8e9ee2cf038530cad1b7d20663145bcefaa2af96ca476b9724e0a774a55a96c9012329e9a70b861366c5c243b2f6be1be5afb3d5324e334d2ad64b2049ccdc4d981c56b8e2df6d1eb5d97b5817830dbd944ade243acab25a8b3589711a0dfadbf0e6344689060f76ff535b8ecb84d20286e26fda49b2731ce59337b9d8982a4d26e1c0765f24f307d922d0e6bda126c5f279214e10ae893bd4a191a26cbdaf061b42b9a4084cc7d88b535e73588cd367b2628e5d287789d97cf91d8d4a59735b8f87c9ee357e4e97c9718ad02280db43e4b8e6b349ad97b581635d295e0a65c6a4f52c668085abb2e16598a47bad932c3671e334b8d5d9614f526a05c184312fc903f240e3cfcfe481c6b0a68a95e40bd5053e4aa6c889f972aa7c2c970b859e6a897e0575a0d02e79926aecb21ae6170b35a05ecb1ae6b1192ca980592d93b59e649295a6c992c19ad93b5e166b253435eeb52e26a9e793c913f2d869ad32fc305053262b70b22725de7cf1a9ac46f9dbd8f999ae3ef2d5964c7e5825378b9bc6bb2dc683 (by decide +kernel))
    (k 7 9 15 0x12d09a2249af12f04291275e17b568ed324040cec66b27d3edf874593e6818358a91ef7ed31cc688d960569378bcc98db2c7c2d76910d7bad4b3ccdf25c788c94d7cbec82018634fdf83d6734e6c93f3c8b9cde1c97299aec9227c26b84c3a8a44fcbdae46831da1462f2c5d0fb963f658b4385641debc0863b19a58b857a40863dac56c9ece69dafd3e90666344e14299308465951ab14bdfcb1a91b264e437898bb1a0e4b81b8dd2e7ba48b3382b5e268bfd19cf2616b02c1bd9c1209d1ea985a067e972f6b25b62d5182c92c7817258a64b1d8b52e46fe787e78d28d073588cc682495cf9a31837b1a260fb137b1608d4de0b51e56fb4cd18c19d8c0ba1fa573b796dda44dd31ebb68705a2589064974c17daa2f7405a00676331866441e37c0d33c66178296620bb19677bc16d5d1a997f3c6846b930c7d8d0735b8eab (by decide +kernel))))))))))
    (s 116 (s 118 (s 101 (k 7 7 11 0x17913ccf8da9344b919a4d9a40706200e7eb67de6084f32cc6e1ee941b425c8d19b2a0758c896659e72b964c6fd6c7badd4f88b468c332d6b24ca56fba1d196e9e1a0461cd4789476b11a3c0e5de936ef5bc483865b0d14088738bc684629148d78e6836a470394d1011125582b1e8ea712053ac46ea0b75e33a5e851a283684b32e522523b5a35e54b3fccdbe8b12b2eab (by decide +kernel))
    (s 93 (k 7 8 16 0x11914d0318285c675b93132e7d930706958a9ac17568bb5c2602118c9602d68f5e036839929083e121c31a57099d1901298f81158f0bd7c252b81d0d16930731a1785a965b548821db21792f9e420b4bcc9f651bc0426bc38d9050ae0902578588cd6e003ed26d03b676b526c354815be5a8c6a0cc7194a18d76ea4d04ccf6a908c1a336cbb7410bdec3a9af463685c6fe9195a64a8119b6d0a3ae4b3780c47e592cb74608c1a8f726aa335c1d5c2669c089062953f6b8180d26ea372c4c951a0f154b6baac52a78cb570ed685996caf4d922e4387d97be9223818a7b2f7c0d6b851bd522bd28cd56a03562b0982d2ba1ca54eca34ea6ad324dd92a301b254e839ae464b8095efdaf503e0d19b6700a76baaecb (by decide +kernel))
    (k 7 9 14 0x659084b95488c93218bd542c6b159009c2c6b924af31c64ce8e24c6b58208551eeb2ad1119242a47838ca34a635ac4466463581699c3d10bc6bdd72960e7aa44722078e8d10beef5ad0699e12a954b35b0e57ef73f94c68e141357a1697c262daf860e9df6c299c2cc256b5817834cc9ea912878d77cb1e8942c972f527abf598dcb74f007ef024ad1289bac93c30242d6b04b521f5ddd6f063d12810b52d328701a1942eab4b31cd635d96cba48781f6b9299b2e1e0da69d763c170ae892234647c36534c1ec5824011e6a8236431b0d0d4b91c34047c342cc6f1f05295295d2f6b86879aa14dec5d96358cd7c91ed7cb9bdf992d4afc325aa4634d2b5b0ed4133523f2cd7686b518377d9556940933d72b932c8eb9116435f169485a0c39a6412c3f243ca6ef84f1e8e8a1953a170c92839ad4b7566f1445a192695066a1ce6b11ba6969439cdec5d9635833 (by decide +kernel))))
    (s 94 (s 127 (k 7 9 16 0x6cf9d095257a948dc3d725b70b3a5188c3307a168a770cd313857a2239e649d2cd275d111f9707b1635ae415eb461365ba929e0819822a7cc4238a7dcc7a304182f12bcce2b059f3100cf4b8504e9ae54bfd1f3055388c6699f46c5d8d535df544bc15167b56bc8c72533a916aebc5b2c7ae79829ce26d77c3d5307ad5160b479179cc7a5f29f7bbd8bdbf67b96509f9a6d0a6c3c4bd634db329f2f1c23bd5d7209344d9019564a470523ad6aca3f129af5917e3c19a581cd729ef892be40d3c175b2c0c6b4716b1ce692b9775a3820674e958223ddc8aaeb444ba354e1225c2b45abf5156f59f30daa711d8c0bc616465362ebc0e68d6250a5e15aba8faf43d7eb8782aa4af3e78a23b1fa60ef5e315acaf5c8c2b158023711e7790e62319b63b2edf35bd1616e96390b02b00c9b2c0c2fc78a3c3ee88f7f023012382c53d5090e43d7e16a582d295e7cec699258145c2e1e45f8cc7cb811652430b52f1b0c6dc782347af1e12c03a62b583d1f3d9a6dc7823b1e2dca31c5384323d78981f8c49896bb74092a82d61a04b0b1a61b640809a23c61b74624f586d73c432479a3b48812e25d8c560091f2c4a79ed7e2128c48461b6c77351d2d1d2b1a2a5e165b6163d4b09b6395b6eb91e754233ae144e24da06d62eeb19b05c781c03aa5894faaa58908e46334f973d19af4cc36d7ae6199d165b61449bc6a1d1e9bd08fc705953 (by decide +kernel))
    (s 130 (k 7 9 16 0x14b678161db225a640f05a07d16a4996af8a25d86f425a66b88a2403e8b5285c0d993d5e15f2a90f865f0a44162b5e849897f590c922b618db8f2a9862b514246699b0c99b266cd72243cf72c78a5155a0e46ab14e241cf669b71e55293f48106d638704bfadcbe5aedd9ba3adc0f40ace26c52ed1228d0fe5bafd0e5013363f2a1629c3dd48ee425d86cb284870db874212ec99b3b4b9715a3791056b96a37552c3688d6a67412c79aa42f15c213e0b0e659c3d1c181ed9bcf96a95221a0e177b86d6a64712fc703e4f328fc250f782a2f5e1c0be5c269a2472f2b05c48c5a8c36d37a221a0d5500914f6354c971221d8f51e7a8d4ae8443ace1fe02f1260c544987b1897a314a814e1ea346bb536bd60c4be1a47b039bca923baf08e39b1b0feb8527f8d0654f4e6196a36fe186c592a6d3a6a962226fc3a6a5194de501f108de23ace69d78d72252342e0bc5b00e833401135c9d08979c7c901f9b17158a91715af5dd9a209cad76407e6a3c68f51caa1dbc052d0b41be4ef65b5cc1e1ed9660011b64f26b1eabf145ea5d6a5361f7e0751bd0b52ecb54a65029705c15c9d9ebe5a2f9e61bb271b4b6d17eaa5d69aa44ac37cb936294b2dab412ec99b38dae4c3dd41779c52962a25f8c49953 (by decide +kernel))
    (s 133 (k 7 9 16 0x1b613389395b6990c6a9267f4a16bbaf111b77d5772cab9049fa73e05a66b823c6ad6b048d72e7691db0324e13a4c673546b5917631512152523dd6b0505d20a18f36be7882834cc2d7458255ef6b1db2341e6b580e170b857298ce6b50938396476b1f960664dd6c1f4b2cf16b5917e307f2a4f6f02159183b7e25eb1daa923e0779227ac0b05680e54fc7791a025464981d798d1ac8d32e7290daa31dbe0c645d8f469358f2a0281e54bbd4b948fb454f1ad78ed5de54a5e049a174ae972db355caa8f01a63dc86d0044f581763460fde4942c1b188d7bc92fb6e80089eb926fb70b4ae8999250b02d6b54985c8df2a05b597364bd00d85c2e540bdad32c5e29e3a2e268235b2da21efb5badd3c9269467c585de40bf180ca9d97e9fbc8fe972e66d9e66f8f460b6771be305d187c8aaf672e60b407e9f5f191615aa48fb3aa5d28443da71a030522fc66311ab4b382e9ca8f983e822fc624c4b (by decide +kernel))
    (k 7 9 15 0x5448b51348fc2c66ad036ad4b3c20489099a10d30da55e28b94b1eef2a250a51000522fc7f54be762cc609b3ed2c5e35df14eb9118c0b1ac66855df64a991cbca6cc551991fe381f291e4c500b7cbd5c3cc10f46b99491ef5ca35f9486479331563f928d0bc6b5a0ed21b4cb9073cf9ddf2015a0da01ebf1b664e2af5e3d1ea48fb48586d32e41cf7a0dae78d29759dbc0f235cd172b16a1080fe3419536c8d725b45ae54e84995becbb4b16997261fb904a1634c12a302c6b34f883b24868d268918ea499e500c3f1ad68334ede4a4703e2f5f8c4bf599a6b6c9b64eb72dd26b44f62c54eb6849f42bb7b540c36e8c33d41a2d6a33a62aa7527d6de03549f424dcf64a7129a394db04bed31c55737794ffab8d1d5eb126a35acf9ae50ff495d96b16cb70f1a0930e158883746b52915a7dc4990de2dadcb51973b19646be102a8c33b5a387c096b9d4e17b7b1fefe55262f546b52e4cd29ce1dbd86a305a85c168352893607a172c515de516ed62b607a1460b50b4182db4bd23b7d8cf9ea6c1734c8aa8fce035add295fd24df53636ffad860b5c8690bb2ca98f3 (by decide +kernel)))))
    (s 91 (k 7 9 16 0x1a92ae0c810a55ecf9192d6382d21a1c4812e4193a70952fc45cc12e5958d624c16994265238505f3be7cf95ed603406635cc1e1dbf8f230e60949bc7a3d556b3529a0595324e9e45f16093cd1ee4c5928d15331c255e47658671b2cafcef98ad42adc552e1b8db2c6be4867c653788b994d2aea7aaaa953b2e8b5c864c78f2bdac49e0df6b52833e4e0795a3c0f87c1bc781775e3f4fe1358d6aab41be1407a984eb9aeffa8354b43f2b1f000cd503e4efce65354b1af8bcc8d3548ca9d97a95afc93cb8da2f86032c867020e5c167f2d9e6cce8a980d173f931dde935f2738e402ea0c6a9654c6be2cd46f81a6d53d41571be461ce54683bd678e77d678fc591ccb249b71ae3a0c198a4a917e2ad0b3e32394df047954ae79a2d4be5360ad66f47f17e22b2a68341a8374b754aeab679d654cd48f355953cf6d775e8758132a6b4ce6d914d13df41e1d605d4638ad72a734a5f1635be4c6a0c4ab347ae539a5386473573cd40bd678b9ac6b06624c46191381f062279ae38d669e39a60b2a66aa74499078656b8f0af52c40ba85211f0c0973079531ac498644785221fded3af2f57fbbd4a79820b44093d275962f540bac89f8e471ac19c2b1c368d314952d640d3e1c2d4a9229af399d53e04983321c24a8a76a010589743 (by decide +kernel))
    (k 7 9 16 0x13e79a848564b079acd58fd234cd66fead4789c3d46a926a888b87cbe79bd6b6ad92438e3789f53a04a6b0e7e9f0b7fa5ab82d0a6d5b8d53eb3c0a8231be0b05baaa754b5763d1cadf3a9d9516d8cf69178dab12c49ae4721c3513dab71ae5f33234da778738acd43b8d6235cade2445d654f110b6391358244b0f3a53ed2d42b87e80e457591ac470953c25abb1893e27c9121db07d1b7f131cedf6799e8b45b3e7dac4fe202ddbc4f1cedf6598d26872cb8923cac57ce35f536582d500b4eb82d1a6d5c50d71322ed6ce690bd134e0f87893a6d58ad4d45a9b8dcae4474e06833cd115712349d38a6be168f9bcb3c5a0e36a90d765b8d24d971e838bdd636a95963587385c489faa27a0c1682996a33a6e36f20a432a4b2b9bab970cd93330cd979745daa8e55c6b33859bca9e5a9715a2e354b1af89cad116472c5ea813b51ce507389fd6434da5417ba5d6c809f16e5ba752ea1c4e6cbd4a6c5926cea3751beb3c4e2b9ac1988f1389267e925021a6a309b2705a1364615b67ce13647c36afd44839c2c9c32d7ae4ef6a83866407345a5454e2b79b2caeea0954b1ac462b8c0d158e79522c8d08e06758258ef9d1178d40ccb94b1fc6459a58ba2d439826bfc99660899b0d94efb12206690e735f1345e232f78b1cf102b13826528b65b318d3644b049de0932c54ebc6c7e2645e36724bde35600b12acf139ac19d0eab (by decide +kernel)))))
    (s 101 (s 100 (s 117 (k 7 8 13 0x1f91c9a967d481ce4b9c89f95c1f53e22993e1c6935ebc52551f2e168725e67cfa0e3464fa1e3a2cb6965c79739f1fa4aa879598f3219e127ed38c66ede3b42b6a1efd965b14dbe2b71973d49adfbf6b93d26f8c19271d166ae7cae46d9b0541c74b0b2ff255d7c295456e04bc5abc3917f246be2f323992ea7227990efc3ccb5703a556f17e28d79971c8c47a9dac62fdad18939faaab4392e33e395b489fcad5f57734cba8aad4870b7de89eb8ac93206b118932c8d3895fbd8450de335c714c66c5e4362f11dab1de6dcfc6805c5f432acb34a5788dd3143590d1b50a5057c5634f5a13 (by decide +kernel))
    (s 118 (k 7 9 19 0x4b7148f43c572e3f0fb95e365cba1b24af73c958b8ed618b9590e87d585629a0579ad07ad472ba723cbbb4d5e191564ba723e2b86546da5864590ed275cb820abd2f922461cf1cd0c2b15b7457fad07ad4715a2f79467dba4a09215c1362e89baeae32a0cb07af024cd14a37e23a5266a659b3c5a3e967b4c28f464b60b99d8b83d5c268e6ccd476927e8615c8cb22097064a57e0a1fab1cafc0f5896085e51ba8cad369b0df562e4659b3b2c33a78bcd60f35d1d0c33a7f5919b36535a1e960a8c3980ff359c2480181053c3a3c328bc3fbf93f7c564386cf258afbd418dcbac9883d126b2334c107301d0c6b41b8752e634e5b4dbab3ca29dab134f59a2cb21472ed640726be0a180c76e9cd48a8b352272cd59383b53045d0deb71c651387a029a391fab0ae32f7a8e32f7b8c53c722e4b7efa2dd6911d335c88c306460c86880d11c922f2cfe69b350e307a301f8e1355200947b6616e0c69b24444f92235ef7155d17c3d51ab57be171967ef501ccc60cd764b37b262c6aabd533f56ab12dcb6cde40ff97aef2450b5933cdebfad864a073159039d72e48fae2b19b0f1e60b9a8c92c98aeaa540596c36490b499853c1e8f6b (by decide +kernel))
    (s 119 (k 7 8 14 0x2b496f909497eb3972e13552a0a7c52fe5c9799f3dc799f1d1663f564f5f8792fd5c6292256588a5dcf59621124b818a7465cf1657ef050a6a360f54ea69b3eff2e4b04b3e7c96e3ccf0d1e3a2e470bc08bb95a5aacfe4970cbef50e951158cd62e15f07a3e2cd68f149128b466b59315b9663058fba14f0eb375f7c5f83472301fad2a7762e941479b85182f2415ebd5597d74aa3d1b0c1abe0e0bf9e3ed4c64b03fae9547a39cc09aee5c56459a4094792d121cc96450314dde7342a0e25b964aa7323d7dc81d8e13712c38aef2078a1e53325b484d6045c56f4feb85af93203f861f565991a4cc1853d1893 (by decide +kernel))
    (s 120 (k 7 8 13 0x1ea25f1c3d01491c36a2443d76287d5857e98cbdf2434d1344678c83a3127d5a8f964fc933917ea4587ec91cfb9150c499a86dd19d3f5a3e3347c8f926722fd4fb9161e80931a61b54bd1d93273da24f87b9519936625f47d5b5603792aaf799e461f8644cd2c460140270a2cd28dc06b1e69fadab8f311aa04fcc9d542ac7b07e9663fad866963cd375c281315cbf7375f0f064374a8bcbd58fa50c36cfd118d911a26e828c46c91375a74436c9b32522ec424d5721b572cf07a301ae42947a24cf0e1e47a3a0e3 (by decide +kernel))
    (s 123 (k 7 8 11 0x1eba5d146b15ccbd38c55868100dc0327d1e35a53fac15b2e74e76903a5362cd303156017655971a33c91e94c396434810d92e0623569e58b271200f4744f1938322eba59005e2ac7cb88a7a3faed207b4c97c9e492ef984362e2bacb1f29bac0e440a91cb0da04e04a937ba7ae5af41c3660791b8b85b6486d5c2e3d1e0d948b95af12e0ad7916433cc2fd48cd257b802c33b9527f527dcb1049e287382c36931c073460305939a40bac91c0ee20b85e571e203d1c9743 (by decide +kernel))
    (s 124 (k 7 8 13 0x413e0a407232daedff3247dfcbccc9d9439ab309b2762703e4e0802993e46c9361a559a7384cf0e1e46c4f4743495ef667935896dccef7a24ce59ca1b3ef91a2db269f7f06a81c97e5826ba24603a2c66f013d169f0bb88c2f153281b0d35c14595e5da8cd0e60331b964ac5e14cf45d299c8b2ce53adcbcc6aaabd588dfbfcfa2f2a4725b27058d5448521c0af06cb71da1c0af321ccacc6e9ec9a8730afd413e79405c8c0743 (by decide +kernel))
    (k 7 9 16 0x4640fc57aaac6bfe48e238fc44093b52beab6c8974ae94efa305a2fd6884bf5c5324b02aed3a24bf5d574c536a6ab4493b8e6e9c0c669b2958fe3e83d3e4fd4536190f4b051271f41ebbad12016d911e9c183bd1555623558aaf7d0c4b51c561b43690c36bd6fb48f6525e1c3696d822186d7ae87f992c39270e433a6890de223d54ad9783457a23d0c69925f204e83e682863dd06d7af46f903c409781c56d5a268f8d962922e59c043a1a3552521e674852d5d97c5925132c532598c52e902227eb17b96e902a192b5e431260355af525c7967062b0f8faa6e98bf02d3a503ec8868a47b52beab45127431aea693008e7cae572668c3683e5ab38a061b4a6e1c8b05474674dab1ce1e8e17fad1e028f2f1cfaa8e8ee5244b0b437ae3cc4986da385e1b547eae44b4315f6794c1583d577c36fb352623eac66e0ac88e4c1ec4041c917fad87c922f5922ec5de409e0c878884aee9bca8d8689208913bcbd783d1f24a6b159fc5ba4c76a6048088e8c49b964a57e57448712e537ac3817ee5e839c5a25b2058aae48b9565705be5465fa331cae9e08091408d9a2493ea41590d52ed5c8e124cd9a65d4e4c3f5ebdc9eb1c85e39d0a3cac49d0c066b5d3591228d86e78d763 (by decide +kernel))))))))
    (s 118 (s 88 (k 7 9 15 0x5ad1264d06ced03331a4dd3892d7cb6475bd5f2c66699d369c735c2497ef4e6d6d99218d5a4e689fac19c64eb8242b9a8acabdcd0d3f8a3251f8ae660a6dd6b53f5a30174926e8e2b5182b1fa7a0511902d3d42061a281140e595663c4c248f43758a239643761fc149f6547acf9bac511de986db4298b82e5a0d462b0bd6b2ac4b32f1714eb81a542e0a957ea17c09af06cac0727379936c996a3c5c5baf026b441937993c59a3add433159962588db3b417c678f1982e33c20b998d3b5a3419e0e364ed737d170921bf51585e635c66376b12e46e374714131f038d151ee5922d6b14f331a669dbc069d0270fc583304b4d34f10739acb364b8399d16ab6892ab559e3c19fd7052ac598c5486ad69f63598e9262d615c56e046ad6d62ab7b67562b9ac19897659ad61822ba0dfaa395683518390bfab404314d0b551e29120e32e3c53147155ac19bd7e3 (by decide +kernel))
    (s 82 (k 7 8 13 0xad4d1ad2059b49b199ae699641ceef5d676b07af9ad4982b514c4685f341cb9a23707f936e3c22e2f4419aad1ea36b5adb334a5db36cc12478eb07034ce3b628b59162ba70e020fd608568816b5ed6c3bac3247ed0e76f62d269970a51b66868a4dbad6f8cb97c3d26a8f46a9dbd407384ede65f12f7a3b5857eb17a0218967cc571c18a8abdef4cb24322cd6f56d6c332d172f5c8bd023a90671e6b0e76af7c255215964cb2e61981bc39ac4b11ca68b6f62e3b5cfb7996291bd00a47bed6b588d739df090e39f868974b13d635b5cd723 (by decide +kernel))
    (s 79 (k 7 8 14 0x11b4dc478c3ceaebd7d6eb41b281ca76976cb6739be5c988df1b46610eca730e3217b654bb91b33dbe3c2d26e9d06e3633e009b2b1fc3c490e63a0d1896659ae887af84ba609dd6e98ce8ccb619877af74ddf04ed2659578beb874572fe573d1a30ca980ef229d1d065b40a9bd7e331c2f7ed765e9bedfa4a6590be69556bc522476b905735f5b0eeb7dbf42368f2dcb815c4d02c55e98abd1c6a533ac8bb34e362f0aeeb2aff3f5a94094e5ba4d1aefb72ec5c96649fac92cb746251585665fe788c364ab85e2af7fd3fcf1224c7ece49aa831ef14aabd64a178115301cb32524e0c52f581c19f5f8d6b44c6769830ceb40704ba5002b586746c3bafd568327cfd5698665c6654a981c7375f8a6b11873 (by decide +kernel))
    (k 7 9 16 0x72b8dbbd07892dce605ec926a05db64a4cf275f254b856259967b409a7a084d1e133795369e205d4681e8654c27881e3be920bae3254d3d0196c315da4093612c340980ceb49a82eb49a80cb2af141aa469a65f5b970987e0935d9789518e79c1e90501d0365c7e3318ed9a868e548ccd72c71b3585d7311b75f0b81d78234bbf5c49a8a6cee9cd745a4d0a9ca062e2b5ca2eaf59965038da5e664639ce1f8e590017b8a1c6483d0662a800ca99cd8cc575e61b9ac4b91be62f40479c831eb44dab0f94ca7280c72334a90c8c596391180c722706cbbcf091cd61ccf26c03ed18d82d165a015416434c2f50bd032a2f8cd74152cb01ce68f81eb3da7dec9cfd1b589665fae5e8213a77c8509719066ea0cbacc9876a37a5762c1ab09328ae99fac5ecce54e6b1715eacc80769066c3b2c55011c76b9debd515fbef2c5b0d13eb2ce3b8572833c180fc6631da4be016c13018ed25eae6b9c99767c38d826ea3432c072cc53c7dcb87aa1b64b219327017d0c0654cb249afbbd7f9384b8e6bc2c16c276b49beb478cb3360c5c97ab14f8c071cc1682de18ed9cf57e3460b6cb0ad018e3217a0157af6855c7de2bc32cce68654c0779da62e934fba4df2fab9ac4b919a58baf71c8e6cf526037513ccb1c89fd6cb2ce1f239ac39a33 (by decide +kernel)))))
    (s 88 (s 124 (k 7 9 16 0xeca4da2e4e446b689c8c9620f296241cd7470bb545c8cb9a2db3dad1262f95ea5ce47e9f4bd31cd9fa7722e623e4bdfb4c405b645cc8b0ad268a53bb91502ff4f009a5dd3bb960e0623a9afb72842933594e9e860cf9c8ed369f5058aa1b93d361b435419c1d89bd63b76b85ac34e17a27c11a0c618ab908e065cc8b32c76928a476e7312b18a6cb72db2a4d9961d0b965c67c74582dfbe2baed73ca96baa64327e6754371af43a719c1d8c16fa5cb47ce54f6bcaf93e0a6833c4532daedc184b4333ecbc3d769dac8b31faa973a60dcbdeb6b8ccd345a6bb44fb64953ba24d818d76d3f198e6632521ac786ff0f6c9eacabceab18ff3f534395a0ce8b1adb24a99d6a5f29365ca86bf578355b35266aa7a973265995ae5d8f7a1a616bd724574596666c179e0c62d4b2521b158967588c730aa4d72247ccf698f3d4826aed319d3b9aa5daba260ae519a661f9fad82efc339d332683528c7bad3a30c1d5b6fad3ea1c9f37aca52a19d76309b19e66db4b81c52e23754bb7b73acb37193e3011cce8b8c96d3a9aed4c9dad8be11982d4be54485e7589723d4fde95d9361726be7db7da7ad39fa529b1639c2eb5f94d9b67ef62f2d87a9b6ee941ac5cd33bfd5ab25dae2bb2e6b (by decide +kernel))
    (s 127 (k 7 8 13 0x44f9c1916b17f28d6232a7b9624acd7f55a32fc0861da881bf2b22f144eb9128daa4635a25ca2aceb15638227c0e2f1a05dafab0594c19997890a62a0dc8f265a91e0dd878906f95f8c86592a2c88c55eb9545e5963950806665c0dcbe0688e520dc8bf1b2f5f8b15b1e8b501654debb53380d3385ea3ab470e39238130d46e27b74d10c8836ab35c82d0a739dab139666306797daa9f144feac544f06623b188dea3522fe789fee0d13b260b1c3900e9c28d7cb37cf8b52c328ab44c0051adf12967582d1f73549b654ba3c59936db071cbd67588ce68cd6ad72898ce69d05286a12fab4576f592181033b1ae79548d83580d26e1c53cb24dc4b0ada6dd119479658f52c32c7900212dab91c291e1617c99edb04cd8688332bbc8e5abebf1066f5f8e6b (by decide +kernel))
    (k 7 9 13 0xac8379009b0fbd02fde27ba40b506306f95da429f2ae6c5a793616b31f2f9f23caf6bc568fb83764fdeb7ed79799d26e5f23f1a20ce485fa906196c4f1b4837ce78d9ed7efb2c1bb13319cd06f6781a1798b2c142f053a7035699965cd15cc5634b956e05bb6db8ac03e6e425b66cea3066b591639e50a7e3968d1920e0dc8b05a39757aca9da4a827d8c72477af05913de8a9d87a769b20a236912ec7e0b9856591a2afc44b4d254c8a09da6ce14a1aa032259530acabc4bb9545e351b7e9caa6bd77a2ef030660aa7b4897630a3a41b91fc65984c53d760b22795654ccbfcd90aa2fb5ad483af251adb2c78332db09f2c18db60e77b25aa47ccf1659c574582d102936e12d7c2db352703657399eddcf16e4cc99cd7be1254fc6a32519a870c82da2fab754ee94066c59375487b788c9caf8d47793a0cfe6c819de761be2d984fdd5c27e5ba8338ad4b75063ababd0334e6c7fa4c9e146193ae0b7ab618ab1ee52422e55c9defd4a5dab01a1790df26ac1875c5625cd623 (by decide +kernel))))
    (s 124 (s 82 (k 7 9 16 0x521460134c61c26b022ccbc4cb7aeea2d70e25d172893962341b17b5f294eec43ef833da7de89799948c7227655222cd244c4cb68317b98a2d970ecb17e022dcb8a62993977ac99cd3c36aa2eb2178a4cb4ef44235c8825a236868c9629062465916f5a24cf75b4752c3309c3d5775f2d3bb27afc3b135529ff66a9e6d4a66a95fa839d0cf9ba7cf25be7d0d92c9a19f3a2e462934da8773ade95972fe79f34e759acf0cf6b2579b574588e4bb4837c38a64f8db5df52e7cc397391e663239fbd69473a675fe4c60f2b85c11b5410d92d39b908ec7593ee8b4731e12e468460d8cf32519b16c3a68e32079b78c88db673492e4679cc966f3be67cf9a679b189675d64cb8529e4372bd107711ead65d394dd2051ce8723e184d938e42b09b2702c46f2de7c83f337cf5e7d5967cf06496236ae6bb5b1e972d929de4fe5a8dc78c4ebbaa5cb3594e6c43e65ce47593bfd2e5e564b4cf5222d73ab27c8e8bac997ebd9215a9f2b62f6266f3362febf54c9fd797239af6b0648b69f7138e6c735836735b4595e911c962344f6c3a69c46c948c4a6b3ac721c4af4387ca23d7af9213cd6d5e647317973939a68b75129195b254f55fa91cd7b5953 (by decide +kernel))
    (k 7 8 13 0xa7698e8048974e1423650bf4e45b8d22653a1254dd32dd3553ac19cd6d58658f61cbd6866b4dde854ed74e6a072ae1588ce689e39d015cd61cdd2e7e8f4cd7e931a55d4f31b63da7e5d658e55fd6eb45b1b8d32eb255e539575b1c54aba97609376974cd76b6347735881c63953da6036ccd6aed73ee8b5860732eb26559bda54f81d32275a024b4db85a34eb9ad4bb57e7cdba1d7993a780972fb5923a78006335aa6bb1d0e1b3cd22513439a5270d1e6acff5f00666b43f21595a325dbf2f0054fc663 (by decide +kernel)))
    (k 7 8 15 0xcd3a53c3688f5239067a91c8333a620cb9da1792c578e2c30666786d0da0cc46f584d2c88e4ed7c9e14c3686d8ac4f59ebc4ea73486debc46d5c9654cf21b6c986dead13a96272b436af3b26eb4fb8774531f0224563c1b8933a7cbd7e170995abcb2e743262342b3ad4b356a5cb0203424d16e7a1dc8984d0efc3ac8903712664c73859674f098592c4b3ac469b78e378e40f09a14e8f2c8d08dab91cd60bd705680b1135eb87a6d1ef247599093cccd66444d1d36ac122268eb9de3348bba414678310199ac668f1c8409e24c2b04a2889a3ad558113c029d3864c84bd50e624d46ca3913cd6d5f5779049d7221d6081f83b58592c477984ad091d6d535c8d760e44ec75198d9233ad50dfbe8825817b9510589306763 (by decide +kernel))))))
    (s 117 (s 100 (s 95 (k 7 8 13 0x93556e970ba5d73a58949349a24f9da9a7a4766d9abe5568fcd2c6b9cfaa570a94271278a1305bc0d4a77a5fd3b534d23b31c89c871d373a495ed10c1d2e035fd694d5596ab9b3655a7e4936ab9b70dab4d26e1697178cad8eaf739b3ed3931cd9c89fd6c36c9851a97bde05893e7cfb7f3772e44a4c57a4ed775c25af2481e95ed3d724e7245d5448d5b4f5d1309a0b76f126437c2130dad786dd1a564cf06791398120de296a7cb50e825c4ef902c1a566ba5c6b218edd3ccf2b806f127258a68fd3d2816893dad0b (by decide +kernel))
    (k 7 9 14 0x13981a71213fe5138344d0fcf0a9547f084e152b472905b14c5b97759b9582d1d38437eba2d1344a11a3dab64d071e8f52d447d4c6546897aee94a719eadc7c342e4b44b89cd0e73434763318a4ca725de86f5e428b3180da3ccb338735ae32ef39ce0a74f9a73984c96a4e8b31a17f9e5e1c9d14ac4bdaf55569073e2f1ad2cb3991ac2f91dcdeaa3d66ab774d9fed8d5e8fa1c97e1ab61b41524921cac5e2b437aec397097bdd36311b291c26f13d763c6959edb389f012c5721a4373c1691c47a7c565b4b2432cbd7aa74eab1f2f29d3a84725e644fe36ad52a921bd5873e540bc25eb25a0e9e6253b188d1689c8eaaf5ba72fa163f1a56299209b87f1ed7a365921bf8fcab413f84bc5315a78edea73c42573cf53c3219e7aa29938f178314c965992953ef83f1ed68582dd3da5dbf003db3628f03ebe33e22b0af76db7849910ff97b9b533c99357ead19ed11aaca145c97bb6dbd4d65526f46a6caa5f47e36ac17402bb19b9e569d072cf2f46b58f55d143b188f1056ad0f5d8f1a564362f21b8321b8792fc6d625893 (by decide +kernel)))
    (s 98 (s 94 (k 7 9 14 0x92c75264d97b7e1fd7af3becf43455bc8ea78b345a14871253f6f49ac73cfae101313dbecbc1830983d16eb61eabd3e829b6f5707a9619b9b05cd9d50583a3b1a793ac4bb1d0c060f5fea84c3bbdd5d76b52d5365c921cad9fb5e0d1516eb63a2a96aaf5fa89017f509a2b4eb12fabb1d0c76c1eea85a9e2cdcb1cd97ecba17d73d5b95bde99e3d33b7fd7aba7401583fdc8765d26e49fef7ccf261dd667581603f59a7240bebf93b58e70aca7699c8639b2fd71eb8db840a0798c4b6b3e6397bc1b1e9f00bd1b5e577b7efba5505efeac868d0bd70f72e2ba7ae69931d97ea042580f068903c26e5096337af3e0e6fb8cdea3af2bb1d0f1167e38db67ae5150bcf166c9ea0e502f3b23676cd66f9e99f3cc36c9b9eaf3648b7ea7646cec9924a730de2ae4a9737a72abce570ec942ecb0271b7268b7ea6536b8f4ecbc6394c85266dbaf31ccf31ce1643e563a15082c46f8e562e2fe542d06037ef65ba7c1f2ba94602685d9603556a0ae9c4bc90439daf4483451541b5139b1679d3f2b1e8384f9c4b8acf279d1aad960b44bc1c27c09f437ad96c655742d7252e7c94679cf92e4c09eaaafd3130d555493761f2ecd94674312ec623 (by decide +kernel))
    (k 7 9 17 0x3227f5e270bda915e84e33517ab88cf9f5e3913b57258cd11d7b2b5763454389c8e6a8793ba88e4b451219a65e54cbe108e568bab246839ac169e7c21c46477513baf8e4b3c99743a9eea34239ae062cf3234026b927c70d3c8709abe40b1aecbe4ad7f25a8ee4952b2d2cf2246cc2682c3018267a9593960dde7dec94a4b5503c91d73bf92b4c13eeeb4865703f1ed7c9f3d4a6f8a84f929602582c5207d97aa9b70f34c72bdccaf2753cf86e0e190cf277ca9d48a2e0b45a3d1499c2d1490f87659b35cc972e383e19e4ef82f97072a949116f971707bcecbd2c065b79494073505f2f1ecce552019ad5c9d74535d966b793f5f9294d6980218d78d377202f252a05d4a564b05bc445bc769d933c9e548872b65fb3e6bb2ec9694e192648021997848f759e788d43ba33b2e8b4188d146f5594d370cb33d552e3bba797ab106cf86534ef46088ee037ead7abe5119b382c07437c91d978e6344f058d78f28cdb2f4464c47e1062cd0b (by decide +kernel)))
    (s 96 (k 7 9 16 0x3336196f2fc8cf0ec7797e709ad06b0dacd38782c3dbf470c267857378970e1194dea798db1f28009b3780d8a01857c4238da63649917e02bb5c8d06637823b5e8f4ed4d0970371bac9e8f9ca011c9f2348bbf0d3c35dae7eae3483cd26dcd3c5ad20d476b07bf7348970e07358b3f48ad9e5589cd49be7dcd345f13a8845ebec721d3ebf7b0ecb71b2444816735d5799dac0b992c2e75ca697371d9e07b583a093cd4cb06d11adcef44a4431bdc1aa002f99c5925e74580f8bb2c468ea49649c765a2f0dae472a878603af1665c30a1f95486be2ecb440e35238406bb70174e028d2eff1667d288e3b2c1723b48d6ed52d96d13aa9725c59ac8ecb71a2c909bc5b8ccf35918b39ad0b8cb4d13b8227e9318ab9e45e4d245c56b9351a27422456899742c47797ad1716341ae646072f4c883d00f32dbc462d3672e639a6ef40bc06e3dad2b7553d0f1becf4c9a57864a313a656b54de499a2fd6396388c1ca68ac6b914b42ecb019a41482d66a83b27aef3c117025ba89616889efdc73c34da7cc50ea5a1665a64170a0b6ce120dd5fbbaf0d14506859962375e39aa305a17235dac725aaf97143f1e0368f01ad29685d9735a13 (by decide +kernel))
    (s 95 (s 91 (k 7 9 15 0x94f2b5309b25b24878f151b47b0f6b05a348bc33205ed72335a3782d01a281201bd924007b5a567922fef216901ae1ccd4dba404c0b25203463a9bb7f1c06edf47c90172305aa348fa7ccd3cad605f9c070ee40bc345817b5a578385c1a37d17172394e8a34e883b5c1b44a5c5c81acf25dd2b21e2d6bdf3877201752b9b0780dcee04d76f8e8be2d73737c517236daa5d7805ed6f536d027337c745e234e4dcb0d4b4ac0788135fcb800fca6b68809a0f8b5536eaad5c8e4b05b47994803ae78fe02340be5aad2c6ba55c8d5977ca37027c5a0d76c111cf2c721ca35e979945a2c0b6dbc4836ae6b118a4a34cd3ae5c1a6c9a2e668852f8f459aec0940bf8d2cb6971066361a6b34f72c3e502e46ca05d1479ccd31e34ad978f7ca250663d480d1005c8e4b65b04070cf101730c375a5b48769e7930ecd8683cb75ae92db049a6ecd1586814b2da69366b445b7fd1fc58d735ae64b0875cb84925d2d018c1004a83cb0c9801bc5a9735924954ffbe0be19902e464982264205a04af6b71ba94d1be8f451bf4fd4a0cc66be2fbea503f74a6a590cb69562946d952feae368d288798265f298349821aa90c1f2df752fc6038503b8753390e978f0147cedd3d018c6bd4b8e3c02d29735a13 (by decide +kernel))
    (k 7 9 14 0x31a6352996d225e5cf276a2660e9e696ac2c4beb03de61499ca83a79a5ab0b1201fd735b0c18512f7bee5af9caf791a24c785ee70f126bd52e912e46e9d21231856f96af74442181f0663646b566346bd4cdee3959bd09e2d7b813a10c6b5e6346b61ac36698d4dee395f084feb4a66342f1c95ec911bc5a5894d6d58d5a89f69f2537c8998ac171ca3331f5cd6e374cde84d8767dd4dd64212f58e6465fb5e0eabecb9ecfb4ca093ae21c58f68f2275c88d4b8ec7b5f5a5349b0b1cd36b3365a079133da27bcae7a99013f66d877b5111c60386dbb508bcb8ec6cb68996d8d96c1e4471ed64cff30789e1553a534d148627853ccd38a38c070b44ee00b98b1ee596e174781d16f24cd170b71ed7f5b0eefb77aa40889b2d75a098a775e244e4bfa927988c9182d31fd6ab6ef07ebd2f94924431c9702ef374e9ba6ad96d730fa291aadbbf464cc070f1ed7927474b4c725fb324f5f5926d4feb85cb9b10935c863f5e96a3636d11892605ead72ea902039b304c2db1a0580c79c387a13266f5c375544a4346e903ee596f309807faf46d924c9395a600d0bc0e74feb9198c2c1bbdeb17bc99817b5e0d2b (by decide +kernel)))
    (s 94 (s 119 (k 7 9 14 0x1a415a056b2b7bfc619263128d5d182d12d544bce63555ac15385ea7f2b128918aa640b21e34180c1365d88885f548752dcb95a4c622576e07e2f0a3d5d1fa40f0f8c4b44fb92f9f2b0bc56ca856c4d73211a1bc415928d7632e7caa18e0b50b01c160b4fba9c2f09bc785ec4cd26b5458cb9a6688b2a301a0c974e844dc96c366c78c0b5cd86cf8d4e84835ac79e6d7a03fe55407a334aa81fc625c20bbde8b1b0f84dde7958e48e0403f198f1c499a1e8932e8d8fcf975f9c0b5af063b728b89b6c322f4c072b2be18b47ce05e8fb32703a24078c4b15a0b72f0afd25cd155e55254fd7cac5a87a6c345aa7a160382cf2074ce77a5de7aaa109e9e5fabf79e42b39a7c44e8c0b01f8cc6b9b09c4a0ad93f834f862e2b86120fbd35e02d31a8e17aea7f842d06e3 (by decide +kernel))
    (k 7 9 14 0x4766db76381cebfcba54e036ac33f9726c76ce7715af4e4d4619502588d11cb1c89f6516f8d8e073add2a04aabb1c0ed5b8fb227aaec45ee897ae75c8905f5408eb0ac5758a272a951a2d1a29ce9aa64ea77044e09a2d15021a6abb5d88d9db75cc4d72b6639227d5ca4799d6195571aa546d580e862952c9ac4d38964d62656a972eaac580f0e29bce0cae863b70e0109f8c66913afb1b7951de5abab01d29dee5a27c68a25eb05479a65e75c207891135503b56e3b198f944ee2968ad22e235daca74d52bdc4e737ce21c644dc9a8c16df7513966e418b47cfaafcce9b2e3e3227159254f471a3d36a975e28cc9e2c7a973da045e77588d72b9022882663c68594d03a704ea722ef5b2a2a7128e72268b05c436d03dced227128e7226a3b1a0ed2b35cf61ddeea87b93aa121352d720e516509967468583f1a2d1eef63c654beda741ae60b284eaa31e69923e0f1c65be5016ea15a13f180d1d1875215d3e1d568feb83cac5203c9b140153a3c3a13f1bd64b0aa354a24ba5e8c66c244da80ba1d8d6b (by decide +kernel)))
    (k 7 9 15 0x8b27a3a3afcbc458d9432b41576e03564d6d46a67d9f32640b4d40615ed613568acb501cd723b530c791a67a1e5e2356823b3dacd6537f39799e2931f8f6b81b8cd2677593a8d14d2b5e1070393f542f56ee740696add6fba9eadd6946534d2a4b5c0e6b166b356fcbe73b59798d26c8fd2232ca1dd56ba0dd58ad59b8d16a3571a016735d578b576be7303ddb6dda8d7b891c298cd716aed7c162c5c8d38f0c16e39ac16c9ccb57ce63c382d11a03c48dc7b5a178be78bc0680c2f8518d5e2c7965474a57b545ec79a4af8bd46f5a0ce69642b022c85e6902deb59b29b541e78adeb81babdf55ad73940c35a999dace60b34a0d69bab1e9dd1026830822b7523bad53d55f7662962cd59bac5eeb17b164342f826a1da6523519a4ce8a40cb42c076a17815ac0d14155ad735a13 (by decide +kernel)))))))
    (s 100 (s 119 (s 93 (k 7 8 14 0xa4a12940843aca92b204d2f423640955b975962ee7ce7c3173e76964b8cb9c0d152e0354e0321a135485ce1327b8f145b670ee007230523d5116297be171c21cd09f0f1aa23f550808476dbd7900ac500a4f1026e5e355c385a2c4ca6549ead3ac8755a34266596f45668b9f2b0ecc15cfa4d4749422160ba1c1ed8017b9697e245d65098b382e14b27791769c58b8af5038330684ecb8522f0d96cc1ea4dcbdcaf1abc3e1c98996703d604c522c6ae4df730997b96ad898a426c56072214f8d79f258f5117dedc1bd7a3d5bd90ad66bb7667f92ef9e4c9b9e44b4f9766b112b73f964bf2fb213707e381893 (by decide +kernel))
    (s 121 (k 7 8 14 0x1b9fa53ec117e3d24481b64ba4b8ca6b9753c8b0dac4e92241ee44e060a5dff22a7dc9bc0d2b25958189305e5ac2a986de2c8b250e1291684c862a85c39894218ff29dd08c41798fca9306069584d54f1e4ce56d4786b4987569b6269703126e5ca91e84957cf0aac66b9f2b5445a1332ff3f926f61c88e95a2dfbeab16abf110c8b252391e84e0b45be9d245ac5fd74355bf9177427576a47b243bb9e4484c8663fcc93d11682b971364bf4bd722feb64be588b24fbfa3e7b96222c57d40dcb15b01855722c8624f472a25c469af1645e250991e969918d523c911093d1b250bc118120224d2c11da24d8bacf1217e1b968584d83d882f83b841aa480c417c1e61cb4bc16383f5e3030571a799dcb22df2c42b059873d09833 (by decide +kernel))
    (k 7 9 16 0x103792f7a1762f5611ee47a12cb062531da072264a579109163cc7694d0e75972c8909a1679238ed12ee5db7498944b5cba489009d97c90660b42933519098f940e49aaf75b20144ae142765d0d05a0b96432ce6d6a5dfe2aeb13edd3d765893d1ddf4d3f4c9977d2d90f594d30036472ba49dd1884d0b6ca171ed942e3e120342765cad1264860784a1e84c19f0f0759fbc15c947898509b0dbbdcf31e2e424d0b4ca73c83681325bf485d0f21d650f72ecb34fdec981925cb41b64bbd2b90cf3d9050990c926772d0b4ca73c808991ee99fad3d0990c1a3c76a134a216072ecbc60fb2066c59a6cb541983209245a1699e3e45160d908790c0e443ce1c1eaa8c43be3f559c2603849cd21bb3a5ac90f8b42cd6d2bde9462f0430c93874b42ecb4cb668b05cb06684f8635e27c7dee9d2df25cf3b16479512fc18989070563be54b92b57f58ad8095e92440186c590f560e25dcb1e7692ef797201b8f553bb829a9507ddf588420f22053eb501b6efb05853ef25aa3d2f124b52b54e30598dd38b572241624d8b61d640e15f07a325c0e5a3123cc0479cb964b58f8346c58a78f22e1d96ab48fa7b1e1e18306763 (by decide +kernel))))
    (s 98 (s 121 (k 7 8 13 0x246f083da426d0fd3c3cce940c99c1faa87fa89639c71b7de8f4b0a8ae33892664dd3ef194da141a71445c0cd633c09b8d382f158b2be24a27cae8badf8b3a60b4882b8d32678ab7d262650a61703d1fe4d446134e9c5096d59a9ac97148c95e8973e4b82e32858d63921af982c4a072b582a88c2f467973d12078950d5315e5305e8cab0679848980acc86896893ae4b9434d4929a1f67268d3c7c4f912e07058edca56fb5c86c5614251ae4dd13a5be44b82f47aaab3cc06816164b9505a16430522f2ae7d08e7198105fed8efaa0444c943395c082f46aa0b05de60b4625d8d2b (by decide +kernel))
    (s 120 (k 7 9 13 0x8535a0046cba1afa182c5e592dba76180f92159ac03efa508536af73a703e262b051e79340bc011a2cf13834a1a560591c123b2cf158f5d274e85e2074bf4f65a2d79248f2dc400d940e85b65afb2f864352f83d2747c9e3c29c112446268c070d6e4bfcbd274f420982d00adeb8c830392c162f0a25ad5f2533d4c9303a13343259ba6453469590c0bc1e3abf4f5df2c46323c17793dbf5b640f51e240e9c204462f470900c745a9552b4e7a7a4804af49d3b0c863ccd4840c6cb25b4985d54ac0644f478384fa810f3f553aaa5795d0ec6597bdb324c4e0fc9c3c247b8063e0b1eac5ef7a7314b13d18add381cf3a703e97097480e282b45bd93e64a03057a22dab453cb568b03cdaf41a6abd7a34ac86590bdab36bd06895d2555467dc886b84dca11d592a9e7bab22b7ad12224b6c8f7cab1d0c4b (by decide +kernel))
    (s 123 (k 7 7 12 0x228a85a65cfb2c97069e54832b072ec997041f17261e8f4bb1c3178543891af436ac8681723c174f2db43cba731e695f269355cfbb9f4922c8749e3debc68ed9d180f078c2e58171481e87006bece00553b33d49e47895f17eb8701d8c0b (by decide +kernel))
    (s 125 (k 7 9 15 0x628a2503bca9c1ebf54d9a57a3b591bf790d17af126ca822643460394a500d3d24010c8bc64ba569fa2c8a6fa80c0bfcc972a039e52bfae1279b8dba7475fa58501f9235ca8174ad8b84c2746250a5e4c61bc50302d46e5cac1e2b5d205034aea352f44f56392201b0e92b5c152f76749e2d39e8e55160ec59a93783fe9abea60694e163e0ffa6190e124ba329a450712d4fc91ac152baae8eae9b60eecd8b60894db0376fe4abc5a8d2b72c79cac1e8a8debd299568ecbac94bfd408034a66b07928964ba351913d545b25e31ec93c80c99b578094e14a6190e132b6435a3e4ece202e0bd59293745b074a79b5e8a31e695b96238505d54bdcb8e72a97b9ea351a6444bd70e01029ae58970bc720e565d256b9adaa75ecaa3019178da0722ef5e8f070a944b940385c5ab9a72b85af580f87096ab3ee5e212bb563e526db582c99daaf301a2d5c3d1faf5ee5d9ea4bf2b3cb57ea4bc47ea8c8da9abfab575e70a45ec3ee4c30ce05195a2b5fd5cbab7ac0605c254365ab94a3d5a57497a72dd2d5fd546036e3e05c79ebd5a5795d4dedaa7527d79e511e6d5dd295d47569588d1d004f5f63a5a9af314f9774cb3f583ccb6186700ad51e5629b3e9928deb0189743 (by decide +kernel))
    (k 7 8 11 0x464d6d0d1d935e0af34060b0d021df668e7cc174b6ae769260919c2d5804e56eb178f00c3803cd2b02ed2978023faa5e85c29565f25afe49f701f0e33a4076ca8c14871f349ab95e490c036d8a2d77ac0b82804c90c79a5605e0d94af7a805378b8747f252bb1f14f97cb57ca027c10b21e28549eeed5f8886ed3212f160302e8635aafab56ca67e9c86af7d3c0d2cb6d1def51d4d81eaf5b57159291dcb145557ad46d54301ba6e69f1c80b6c88d3235e28031df279d1e56f4434ac4b (by decide +kernel))))))
    (s 95 (k 7 9 16 0x103508d689c2fe2f1c258a14a68484e15280bf02ca5fa32c91e05f40534cf0d1e394a6786f903a568d09816478418490a0e01c29d26abc69903a521325a4772e56540e85d501395921d2170392429a5b2f53f221eb9271e2498a0a00ec6b2d6a714f5a57a315038cd03853a481fc749200722c56a17d28bc32bdd0b9b7d201ca988a4908d7adc6d9c2e0791ac4634af4605aafd792fab2cc8bf1e0799ba24fe3c478b501fb2238bf1ce78f22e148fc378f2efe08bb9f86931a819bd7ebebf4e4b8ad772e4b3107b4e8291980d09f0f064af46b25cae9f17a27ef0269fc10b21e2649c709084421e7962e520402dcb0a66b47eab04272f558f14e7bd65942958ae14acc1687a64b7277acaf028010fd2d8b527594e2578a040217a7fd62ac7ca9770085f0c8684c6bb481c2f4526ef4d789c8fe3b5ba44706f296cb0f33838544bd033219d6458a7d6d2a5de4b3a3c180f570fc785af71a31563b96f5dae9e15179ae001b2e026ee961ba5eb6ac8684c4bc44fc1552f71885e9423a48ad11ea5c7f5a53c4faa57494ef89262f03894c4779b9ecd1cba4884e779e0071094dc6c5e254bc1f54e7a28512fd1c0d842f73c09e802ec7b07d2ea72bc16e5a2c357bd1da44e4425fd679fa03aaa564707aa921790a4c1603a4b8d146b6522060806a4ef688078bfae552809b964b6f82360f6a66b61abdc1e14d2d2fd1b16c381ba7b13910d15038332601f4962f5428aa0cc874972c0980d6bd548b90e2c0f2a2322e1ee58876ca489bd74903c29e8f0763 (by decide +kernel))
    (s 125 (s 86 (k 7 9 13 0x42947d782c2da01cf6a0773fd6e5d27e9abe975f6976ff4e3bc8ad711cc57a9eb95727678c97d603a18a81e8ef7a245289a180dc7c3a559b25f805ae32efbb5abce6c7ed4327198eff5a5b9657a94a22e07f903fde0b48a06aa0ba7a8c140b1439b16e5a20787c29c89fe72a064aaa6a1cd8b0551b96e30521e854073dc65dcd7a82f054aed2e3cac8859e29a8570b78ea3554ae13c77c813d345bc792dc689b3fa2d449b712bf7e974944c8fac0b6cb80e70c074382c52c5c88e4e72ef193bf002dc041daa50d468f8c70709d3c0a86d34ea0f16695de4d5e9de4d687d58138f2b5551a9796d83f4b62df305f08b8a3d54aee961b8cd245ff2aa44debac91c29e0e93d7e344fe943edc5c195e968f0c970017430182d03a5315af851b640f0a60c5845e8ed2e98244a260b01d0d66a6d167d629448b3ac977527f4e5864ab1c1c6d9ae55f5e2e07daa4fe8074355b24e30e5de3274748c91f062b87e66cccaf1c38b08b81e96e973f76fd694e5cb0c855a5d9c2dfac07431497714f7349cb2b59a45c0c0b41aa7e1b1df15662aa3c1e38814930ce65c7f5c242947eb5e9c0700743e1833 (by decide +kernel))
    (k 7 9 15 0xac837c56685619aac4b8ccb118278a4bbcb7fad3f1603a9ac77a52e0413cd4d84af4d588de3b538f4f4a0cf8bac8373da45dfbe0e025c0c47690206f57cab5ee9e3f000f4619c41bc0c4b22ef3db729e644f7efc1e9dad5f6b24259d76963da5478b25fdba245d19de4abeba189e6a8d1e49a347e3a330e719d3a34039f1603a9a43549d5e6a4272e59edebe14a9ab80c194312d16d0024640fc30e71936e6ad5b8d3c6773c30e7c58cd4576b8c1844e57870311ba40fa72523b90f3167af170360645fa901ee0b78ea5d66f1f8b71c67af50f5f3275e566b5c1ad22641d2c7d1a32bf5ba74bbd057c739bf78966a74e94a6e00ba180e1e29c91781e8250390cf6c975e33db3f9adf2603a188e464acac58b2a69330bee40e151cca978c7fac46d664b913dc873eb956178e42ffad6695f8ae0062149b962b42a4b9172281c207da74f840b2230cd6c293fc163989e7b74b61fd78e293711b851a8b57855f4c46b570e08dc2533dabcbe0ad0395353b4ee4ebe99ad3a9a7a5b0d8bfcaadaafc5e4558b3d1e2af76cf308b9509e15ce715ab4b0cce5d924fe80b15bf5a095499281156d42580c5614077b5d294c72a32ac47434ae0b (by decide +kernel)))
    (k 7 8 13 0x12dd3a285c6fc70fa314a9ce690a6f7587a1833e192c52283715f1a1286493aaaa5ae289e27cf0354a9f552bd19a4c80e44e7c4f8e558bbb25787a109d0f074b47851c3a782131ac0b01b47f3c67ce0591eb307738d6697aa382c81a719fa6129796e7c44e69a1f8c4b1c87273eae72e7952334c642bebeb245e0fa1c60a0cc46442cd33e7e5a1fac023e2f05b4302c8e6a0a0ad5deac99f00b3541bc72e7eb4006e334a10338f091017e3c19abd71e0ca3d568f0a60b0369945b8c6b4c9cd82d8b90d64c160c818a6ea03970ae3465de33e352e20b9ce8c32e34f42e32e981a5e28160cf2bf56a1a7cfdf008e0ae583322c5998e4b (by decide +kernel))))))
    (s 99 (s 118 (k 7 9 15 0x52a909e0913eaf4ac180db4a163905a85a52d769e08dd2acb019cdd2f381f871a05b4712d86b1e92559e4c25e43547e303f0e34c342f02f3c1c33e7aac4b5acb237b9f495aecbd48282d83d51330562d8609abc97cf038ad06f5bcdaa53d0fbbd738427f2d0ed9a1c9abcc9bb4c8d5579f352c32a78d3a5c2457a45719d6a78640bf535f5423f2c4b8504a9e130374a9d0b0b41a675a3ad3375f0d3377a0d3314acc17aaab50b4188d7282afb2c6b94e5e77ca6eba583e86579ed2bdab17091275f530ca9d99c1e99bbd06a5d667bc2a93acf53acb334ce15d20c462ce6b048268fc38a459bad5e94b7b0eeba48e5122ceaf04a16758278f8714912df3529c3b962ceeb2af550b8e378a5084b0572a59ae0f051231a2c1f4f125ac59d245b98d42f0b14a171c6f4c8974b07aa74f1231d6509f22555ad62cceb4cf1c6f418ab78a5d539d16eaf5ca932ccdcb2dba4d5a541a739ac59dd6a59ab1e37ba7839eb583b2f6b (by decide +kernel))
    (s 121 (s 119 (k 7 9 14 0x536ce47c6cee5e5e671533b9e4594db38f0888e49d3eff43348ea5e277814ea74ec6e5893dce274bac8119f73a4c3bace68539e087188d6b841e214259f36065a293743ded0a0e697ca243cf54d625be5144b3ac12c559d2eeb14f0d9bfaf71996a5ce4725d88e09fadf36a83120ac26db7c26b96b302f2b1ceb7049333a22f15ae458e344f13ac79c95a9d2d438b4e5684d3ac79b9624ec703b5b3c1dc0345d654f150cad63932ec639bab4996092521b2d80e5d8cc795dafe4cf72c1fac11da535c17332e06f9b1074495fa7891d6e945d2c085507758a95fedea6ad332d6b22ed289ba7536ec4659560a616814c6f7a241da60ee0eb454ee8376bfd696c5c353ba0eeb0563f5506435884b32d4b9aeab7561778243354632ac72a9a54ef37dd68379b77a05ace6bd70ce110c49a9689125a6948645b2557c832433e79b6af2ac32e3af05218e6ab52e6b32d0b0548e7ee42f3103dcb0eefac99dcf5a3bc173d556bbacab24824cbc17840b07e224d8b04160b73ce84b52c1374c342faa73d6a0b4573f0bc602a67b85f4a6305126e5a26948b5ac0b0da0782c1625d8d2b (by decide +kernel))
    (s 122 (k 7 9 14 0xc9c51a63953e72ccc68acd970f04439ceb653dae332e0bb5ea2686743bd57a8d874b4e1307aa98dc68b5912623b1e2448c425899c3687362460f12f128333cf98e48f89125d06d32c869d7058ed23c66d10933241a976a1cd5a1c3c9d63932c49c1fb9aef9b5fb890c99920c47595bc4969201c7eeca25e0bd2ed2675a02ec6d17326b764bf782266e1073904cb9d0135dad48a75f573950658976381d65c8af2283c12bf7bd120c17948b9520c4609c56a4182985a95dae0bbcd0664ec6f953d56c797eaa97025cfc09c7e9d26281c26cf47f4c0dc18c154fc59a58d6b3af569d0562606192a22c502cc6236829629169e05635af130bacc08b483baf15d6c116ca5791628ad975a11775b20dc64b76375a92ed3a22b1ce5062edd596d0b1dd6f698e756c05a41fd35512d2665d56c930aab5b28930c99e07e1e34d12779ed9eea9f2d8b44cf702d544be53a24e962463b5d2029ee57b27494b5ad127799f3dc334c1a790118c2c4990e95a914470532c1267d5e55e377926af32d4bb5eafcb544311a0d0b (by decide +kernel))
    (s 125 (s 94 (k 7 8 13 0x32ee4cbdd11e1788d6057a9372c572f1057d2a82bdd98672fc511a93a1a21791f030c9129008e7d084d50715397d0e32a4f16333cf001314c0f4b3db77b873f14a3f7597d0c530302de6d17c639ab272058660b12cc70b8e17e68e5e28f3c6b9c5c0e5973a5c70b459e11c283355e978ae781795a217e2d562a430b15f5bfc066990c5728b955e963bdb7f8a446f1616edf146ff8d405916b5aa412cb97e1705828f773d148eb5e96caa744c082c4b0ca8c53bfc982499b1f769f349527405c78e5e560b60605893 (by decide +kernel))
    (k 7 9 14 0xda39bda83138e448393ae4599feb044b813218cd238819a6722d5409f4237bba654c0133a63982527d05624dcb0ce9e242155172f12c49d0c7225c36c1e5bd76ff4e9d2c08c6e5aaaa9d6f9467592be0f118387812272baf04b12743448e47b85e0424c368a4482b1ee45ad6a345c4e706097530fccebf642f0205684a69824e99d6091c9f71cf961cb6d8ada40bd6644f1c6f9ded56e05e22599fb6a979485e758e408c6b5e0f2b444fbc89f05de49be65c68311a21982c76e1efb9d16804246345fa0ac410af0fa5a291c4bc5aac02d6bc5fb8aae4cbc164cd06459cd83ed243131b2b9e29218731520b5e960902f141a42fbeb345266838cbac110ecbb8df3d669b5f3059d68aa35573c860c4b12703249954df66b4b4b8fc3a8a4d88052a712ccb0cad6290529b433bc148e658cef17a9c016823365dc78c486ad675829962598f2bb4d002158025be42f8105da4090b034188dd23b500919e534c703151a2005bbcc623676880accb72c54af551231837cf36986a78b95edd06e575a76fd1e634d6b22eab (by decide +kernel)))
    (k 7 9 16 0x9264c71c91ea58ed23c782962e5ca2fc7caf9f399f2b45123bf15480a550775e2e5732c14690781028960a83f19175583d92bd4bc4f7c045a1649428cc168b19bbf2f2ad154b44a2917e3d2ed37795f8932fa5e302d2b94ca5598272f3bc1265c16091a02506858253347a6f878d33cb9e2a04b5ab344d1d556b82d2b19bbddcf19ae7fd19639750e1d772f948b52eb3594185fa9d6503d311d64085225ab2b227f065c169d767d32f4f1282fb3acf3a0e06aa27da814f394f919fcb40b01a63c2c144fe106859e77bb9e893a2ad144f3ac273c894be5f2f6dc78c7ca80234563e522c0fc69590c49821b4fb9973363825c47ca67f182b435c12acfb3e0461e1b4cb82d460a24786d3aee0f99976a1dd148093c6f25d8c99920c46aa098ee43555bd5986dd3c4a0b2cca489e268f21a0fc7030db878d71cf9e8f5a448730f12643c5238d70513f968342e4b (by decide +kernel)))))
    (s 94 (s 125 (k 7 9 13 0x27ef826512fa9d2f05137efdc856e4d82d6a39c99d72e2733df1f62a7dc540794b5ae5e6e3ed725bb126a32492769c24cf24d400ddaea1d9ae5c29384905ae0ba1aad5be098f0973c4bd2c1eb5a8c95cf12ea711b81573c86c1dabc50860b9f57d9789260e61cb126837e91fbdd324e69badebc92e7d56ecc768357d9396c325806721ad783c552f87e8dc649a978aa5d78a3c59ca6d23e1fc67cf1453bef992a900985e5788d7cf38580cc74ae7f8c455cb152bfc67cd52e4c6f98463c54bcac9412180d6ba1e9643772b788704344821c27351a289773cf28926f64ea942d7d93bc0ba812e23b499ec9c6c3e48265b926cf5bc132cc998d38512e7dd6b782b64ebb4dd624de6a0db4a716b252264cecb0260b5b375da6ef126a304a6d81da5b2db6eb5ae86c0e4992413038e2b3ebb4ad28cc78305f39f754f77a53e7a4e595a381c317ea0200ccf69f02973c142bc67cf15c8492bcc79583adc92a324e0c06b5d9775b833df0a08eb3c98064983f5e0ed377cf7c251893a1816192adaf09549305a74a3a3c1f88149086fd78705a7df1c5c2de6be7aff185c11d795c24efc0797180e8663b4a223c414cb9d39783bda75800f01a7b4eb82da6f879b0475a8e8624c4b (by decide +kernel))
    (k 7 8 15 0x79b3f920be305dac49e29dfcb06de35a647ba29f7a1ddeb7f66ef1024ec932478f0927df4a86b7d90291e3c3c88e527de8624fc7b40807a60b79288bbc49d9380555a0b85e3bab08608233b3eef5ad7aa04064b9316bb2cf38931c6d1a4b7516bd2398cf98299c8e7356bd2c49f8f94c06d5a618255ddfcb0b4c982477da609345ad67cfc76902127169335aecbdaf07c9bae826eb5330db6ccc9f278b71c9e4e0f6b1ac0bc4f9e8f19c3c15e8f42707ef7a5660c8e8a29559e60e170443d502501982deba1f8c49ae436e1e0fe3dac4b (by decide +kernel)))
    (s 91 (k 7 8 15 0xeb27ea71486aa47a1e3835add48e357782f1c8ec316065a960cd6ef3223d0f17b2b9e2dd6066b7019643118937555a391c148fc7c1ad63923c7205e002a57053af862335bac3ae3bcd070b048b8625d0c8e4903f8f15c14568e6074cc14cf2575f1c8783127e395c2a532d0e0a1c5ce57f095c0848cb8da6b439828162424d53744424c53e5524e69b54f55bad29c520c8759acf1ccb351274b5bf2049a532e29a0c6bb513f83a573fb7cbdd73cd72c5811a8d619f025d1300cb12c87439ae56002a0d56e541dd4688b5af1247f3893b55cad0272b819cd87ebe38918f163e52650b0fc0160be712c49e0f6b6482ae4c725d8f63baa48989d0e6a6aa59ac574388c6b9add44b06d6e3 (by decide +kernel))
    (s 88 (k 7 9 15 0x29bf429a74ca604241344f5bed29c20f9ebc0b1da47a2fc9fac4b31e57e9cbd6f5512cbcc7e31c82d33d16095595a2598f2bdac06b1f284fb3f92395adeb056aee98a667238edba806772c154ea34e8b431ad608cd33ad605e2e467b2a9be0eb8d16b12ec64582a258ea5c4f23d976b07c42fb2fc76a2b6b03226391513ecffad8e39b3f06431502ea39225b97636cf28dec7c16d913ecbbc8d42f5762e56cbfa976715a0e6b1182d13c103c488f1cbd6b58249263ac89e0f021ac159413e37ac4b9ac2689eb7e277e383c516bbb1c81d66433b7cf5e0594d29faacf312cc60a2799e2375aedc121824326302c269d186cad625cd763a1dac1ecb94148b318a5884483a239c1b963933dd4888b4b8e58e60a8663cac72e799e23b1da4ce442933c0f6b653cb1eca5da2b65b212fcb6583d73658142a0c6b45560bc10e4c743b1cd6e3 (by decide +kernel))
    (k 7 9 14 0x4aa5caa7f288f8e24c536a25bd6aa25c541205e5110812e258e64b35a3d6fd5e3f6729123c22c409624c87e365d2e1b4cbc170b5f9f5d658b35101b7c60591ce6f1d144635a0d0dbe705be4deb5cb1e47e1daa9e221690f1c1625cd64a17864eba6dc190dd3c37da42480bc7807319b808f8f0c119baccd42b02d6bc4560b29ef08231e204b5896bb6886aa313ccf11e2b79d7ac9970a04fd7c304816bb4e8eb911a833f7a8e18973584dea157673484fde490af3223d267364f07eb21a3247dcc665479382d605e2056aa329fc8d14fd6e902fc9e205f7a8e18644f25d95470589624ec63933e543bd9c4a0b9bd546f19a45d572f72dd2a9eac0952f432e89c3feb0201d0d53d40535d8cc639ea24f802d958f14830594c9072592a81cc9789bf5f50160dd4d448cff5ba81795ba8919e23b1da70e39a2ed395ae48bdad96b7f6ac7c509c26d6ffaf53d111897e5ba78ea7a3c70ee6ad483118d6caaa674e6a7060a87639ae06e3 (by decide +kernel)))))))
    (s 98 (s 121 (s 94 (k 7 9 15 0x5caae5202db45dcda3e064aa922745a3118a48bc1e56e130d1aaa965eaa45ad7e37575dc817751e605c2ade07aa81772d540b8af640b5ac8ba660a1dcf02e591a1e6f4f0bb48ad603cceb8c9b78c813b49d345a38d62394c56835b95d1586393af07e574344c4d454a6458a76bb1d35afc655f6413bddcb040bb9fca35dd62b22d150857e8a8445b1af3b62b1e6893acab1cfe77b9adc2439d372c13bdd0f8445a96eaebb5d46a013d99faf9644e76bacedde674c2cea0b19ad451a74f2c334342c46a347bbabae8e060050a64b02867cf2bb3077cc1e0b85f79a65a9f53ecbd311ba897a91325d389208ae768d782c1426f532a3c98d0b22fc643c4087bda5ebb250e1912c2bc490d4bdac159baa55691ef6844c1655cb35b438e65b7730089a8ed34155ca855ee3ba6d4db14c185b168d3c8547302c89e8c13cddcbc70f2c7b9f895ad999e6d3a3721e6d6e8d8b04d978a644d060aedd9bbac77d065d1275f96e796da196df532e75e5d022625ee6c9694a703102f511a0c120930dd97c49b3c9a4744d0fc664ce6ee40b8c88c121e17eab4c725d3ad65675c1763 (by decide +kernel))
    (s 91 (k 7 8 12 0xb525b03c58b12c5f1a30fd2c96f1c3220290592d1a7298ad1347138524b01a04190532e0f11cd6a37ca803d168e57b26285b40b861983f287382e6b119ae660b0a635f2aaade3cf1049151e742399352c14dbad353c5e205f17295e1d9311ad41aa2cc9e26ddf2b4cf303cbc2c46ca4711bc35ac758a207e341bcd5521a58f7c408fbb032dd219323d329ab4535cb2204cd64352dd23dc8eaa3de4b47cb35c8f6b (by decide +kernel))
    (s 82 (k 7 9 13 0x62adf33859ad5a50b1be42835d522956715f8c1698dd327ca65327908afc6b583c0ef32b3ca9df534cb13cd619ac93732d40d35c997ace11d064cb11cde35d65f23dcc986890ffb2c3d3d4bc47bc914d32ff414e5d8f6b82c96c92f367a27a404a9149171a58d4779239d30fcc89f5689ba70bb1b2c572160e8a91a7e36ac955235c955984c48a643c715be47b9931ca6916387e2758f311bc5e525dabb16bf97139763daf476904ed11e8f22c126b4e98eda2e6b64e17ca4268788956714978921352a42566b0272464d148fca05e6b92c2c46ca737cf9bc4f61b39a208f36f69e2c09b2a3cc8e5135573c86163cd94c87370b8b355ae4bb1fa7b243658a19b65bc6c04d39bc5c977cf5992d10ca43351a4968b4c0bc08858c99b262ac28fc68331b2b7ce6a6b059d6ca65d8c26d17b3fa7c7e93a6d5b2e679bc71ab9cd3a76345a874f1a0c76f9c16a0e2bc428fbf0d73f966b7ae14414b29a443c04c96c94da05f29182dd9ad39763dac4b (by decide +kernel))
    (k 7 9 17 0x69b56accae44329b36a9ac6b64e5e4c0e6d705fa7d2e5a4dc2cce108f1953aee5d8c099cd13f2c910d21c8d56e173658f8633476d178e1779bcca9d71a82cc9d670b11b29b74db0404c3963d511b44d59acbcf0e4735a0c555bb518d32e2745b198d91a0eb3675239e8ae7d9c09e2a7c89af6b12d9473c774850454dcbceb6532e32b52382c1327419d389a3dc2f19a77e268b0a6099179f18f73a02c6992dc3f4e35ef20b746838ae52190a0a5a43320ca862382cd2831acd44f622a8d72672954cd0686905e563934c161cfd447811ba7ecad72341c96cba7b9a2774a2d226cb05e56b9a3e5e8922fa34491745cbe8625e536522fa7bcda9ac8e87059333a779d06b42a0b1a7d90bef2058e4e845dc84683b1daa019a25a3734c1e80d28279a53b583cebc57d669b4d8c0be5dcd87d8f6b078733a68a837cf97576641e3588e6b1513cef53dd21465de74e89225aeb2778cd466eb879d0f372ec6aa3de4b4eea3ddd64b5af966b91ed6a3 (by decide +kernel)))))
    (s 94 (s 125 (k 7 9 16 0x2aaaa0d922b9c53ba9d09694f7275b9ce01345a940a167c96d135186416a8c4b6182dcee34957566eea15ed78d469cf46e92481eb9bbd06a384b930fdce84004d8f0b528c00f548ad02177bad06a3aa67925b77a8c0f24a9d069cd6b75c4b1f3981774b1c4b21ae409d40b8d073f5a53dc91f61f35a5cd87c902eeaa5b244b62cf3c7baad68aaae4d8616135db9e56bd02a0902d0775ecd3ef94c3789e99d6a372c16c1ca6b96a98562264002663ebc653b4b472fb205d6bbac06812ef5a7139f79c3cf38b55dcf0aeeb5ad46e9465b973ab200e123d7852abb930c8697881142a768c6c5aa55357bfbc972816c0c898285345eb02f47ebeac5fa81765fedfbdeb120089e2d27ee17f790d9682ad372c4bc1b2d7536fc44def874c70503f07eb8bc7caa373a644e56574682f36590f39ba9179503d0396e4c099265739a354c1f550e7585a32272aeb63b95823c8f741b9372d470983e8d56180868bb745ab4f554796e5896230519fa92397a30324db346cff97a367f818cec9207967a3441bada952d3739a9e13e0c7a362cb6c7782f203d79e44609539f71e7e111ee046af0961b9775e2e1c0b8a4c7798e5d28f2b65ebd52a754dd60c7992e1cfbe578e0609538f709be71a68a67eacf20f563c01bd605e2b5ca80b8aa9780d5f47568ac784e570b55d7bfd641daaebddeb46737401301a240587ed805c06c2bcfab72d14dbf37025551d7926ec3e5d8f3d48cc460a95d430dda3a70785ae72f7daf59d63cc95e814e982bedebdeb3e68df624f825b46762a49bb3df914b2bf189743 (by decide +kernel))
    (s 119 (k 7 7 13 0x96ca123fc7c923d5429e34cb9f67f8f2f93e08683c74fe712f924b64791a78d33678d605c4d4e31eefb4eaa101325d1d9609f221e341e3e712c7982d05a4742cf3c79e4c7ca59f72dc8173175b6c90f47658cf6887be2091ee02eb61cad96136109a0299852ca26d9313d1a26a8c45ad520a63f5cac010fc605a258b9083e8f389783 (by decide +kernel))
    (k 7 9 15 0x8c810e46a99a65d62be5a190f1c3d4b3c8f3540b9972bfb27ce87eb6d261b62e3c1da65dc98607e0f140f1afd4f2b5f2af71a31ca88e3cd07759e44b0e35191bcab14bd6ea59c0accf207fab65077cf8b1cc5fea8754896c58e50b6661370f13e864311924983dc4017d12af780d390de2078b4605e0d5532431af57b2210b02f298bf4683b2ed367ca8f763f28f7a175ee50a2acb253bf148ef575fad9783ecdde57e2e565881ac0bdca151fa91a29fb2210bbad94f3a22be5648f7218177242ecb41853048e0c4d9e6ac7ac142f133b644680f47658215c97fb80e769160b2961bd0f325aeef9eae04c46599ee674ee6b58ef434e87eab40ab2f2c4c2e061372a822469145acabe4f1e14c5b97f2499e8f16289b49be55d0d35ac06a9e4be7a9813e4967ee834c96002daec00291679b27cdba2d3cacc6430481c96c50096e0951e263c2db4d3c8564346bad633bc4f640605cc136debc18173b61266d95182e86cad6c341af7f960ff703820ff3b2116432cb674fb96ca8d6b61f90248fc3f1204c863cfd5ef45eff3c89b6533658174ca964311a0c52c5dd588f5ba40029170910f339a0e16acfbc170f42f068b0751a007bbd32cbd62321b6489d40e44471e7d97aef447119adea4e42589a670f5610f07a32583c76e25868a19feeb431e572b70f828190d570e0aa33efa05384ef6e0327ea8cf35612760b3adeba1897e3 (by decide +kernel))))
    (k 7 9 16 0x94f1cd54767acf09bc6b14a9fb2d5c2a862ecfa384d9e13675ac2fccaa7464984e16b5d9d46ca29f1ca47b936848f75267dec6d5816592cbd725e74592f2945927eac5fd757630bd966f83e26c170f3bd653d9a15e1aa8d309b44f3aa926b3fa91d6ca65f576351b2e387f0f1a2d2546e7cec6d5896b9c59e0111d0e3575c365aae2f9b2c6b555bf163dd769c1a4588fa7f9013e59223b938765a0c29b250e250e9e794190fc7299202dd2d736569b3d8bb4d9e058d60963dde4b40b91dcacbc7c68312dae16064a50d97c95007be6cf3e1501f8614c13ef95c9c490f4f8ad406412425bc6d12fac7980fc7c9e4fdfd9fbc1681321caddea52b65b960f66abf564346c592c8f165c9f11ce1b244c1fc7a592c8f0a302d7320769083e3a3f1897b5e0e5555a9144741f2901af53e46b8393c06fa2c0614e1125da790e7cbc4794ae8cecb25ebcc3e043bf4f4551897e58cdb3fcf008721e387c1566cb41acdc841f59d3eb3e5d96c582e9ea00bc58f2dae4d152993f42981566cbe1c24938a5701b45d9604f96cff3e5518030e6831ae6bcc9e7cf439a81f0644c5689fa40711a05e020c868892ed26ea1112fcb8da8721cd7e31188d039ae1cc6cf0441e25a8d540e23486895e0414c4691f163c29c3955005cd635d0d0b (by decide +kernel))))
    (s 96 (s 118 (k 7 9 16 0x39b57cea4588352d0b2caad955a82d0f5cf1eb40976e03579e9687f0d86e9eb93670d8b1acd58f25aa5e578685a0ecb45f8493202fa0e9a6d0a31ea38769b4a96210b5cbac8cd46f40a7a16b59a8df15ea27b0f72c0460f5295f071c73a3466cb8745a3e524372e3f2a290dcb4b1acf6b9eb9e1a0d0bb2c07eb6baaa5896391cc0d6b9c9a8d6391a4667b4bb98aaecb3cb1ec354609c408c7a89a6fce73c91ad470d06f59a793a5a1e07d50541b6cce985752b00468c8f860c118f3ae6b58fe1d96ab78f95c282ecfb593c1ef9b2d8bb5fbea94f4dbc7c011b285153f5a355c8d7344e2574bb2f86858d729bbec9f247f26576fe7a8e5275eef048f65d56fcf54d2a3e1aa4c84fe78277235ccb24ee4cb52c4436590d36f1e273503d9635a1683358a01a7825460b8f550b0b45b1939a8db39cd33f3d4beadd486659ae9e6a67a8d76f041dd7462a06230518436abb2c4bb5306a8505c516debc69c794f5416a36591c77cc1f4bc342c6b65a57e649e18254f1085a0c59cd6994543ecb94da6694b43d133e42921e99b2f068c9f19a53c7690950135c8d0b048d75243ecb1af86095c81d4554d669f2ed334a7a1e432553ae6cf42c6b41a28429ebc5284433e7795182d50b52fd62fc15565896634123dc698777ea655cf3e7a961996f947866b7582e91960b266bc2c926483b5959af1e3a05ad0b0568e8124732c4b52e97418d42f8e82462cf6b (by decide +kernel))
    (s 121 (k 7 9 15 0x267d5cf399cc1ea34127a2f172b050bfaf2dbcbe5f138e55062392e738b07a04ad92179af566ae383d1ebdc41e335598e12e273a3412384f950f512cd245d9340ab82d02579582c9fea57a576b24e383e578f49d1a0c4763f573e285e79d057b96c91c85f0364e8fd5c6ea608e0ba02b72cf9a56990c896b7a9e1377373f94f0fe6a4ed7465348b9cd3282c4bb1b0dd2d3a2d9c4b83d518d93a764ad70d048d14c1b31643a91782b1f9695e57b5daf5e35e97e117f4f0dc72aa7ed7e9f485661978f3185991ab9e46a31db73d227e9f3dcf8539b53a7a5bf3e1aa7b0d8ae23464739b1f0c9643a7086cf3f89694bdae06c9a022736332e5b685d78ac42bc391d57e90be41a9890a334f9fb7c0cd3c782aaf466bb554e592117e1b5e5cad829c89e49917dae2c5641b76502716b4a3953259cd78fbaeab41d2ed309e7a2d0d69150197118aa84179f3dc76345dbf95046ec9a1c012a7ed70332c4b7504dd704c0d4f64c011e173995dad96aac3e6b69f7a553e3d07cbc5016bbad1139edf3f89c665a3e7b141e8d4d50e3a5daf872342e6b (by decide +kernel))
    (s 124 (k 7 9 16 0x1c9e4f0f334b05c92229647c335b2f92c9e29167b16e93db27aad92a378b9165f0d0b9ac6b35606982117e0c5a2669291337d574331ac75dbb5a59a60845d8b31b4308c6bb7a123e1a8cc6f1cd265bcde3867af0a62cc629da8198daac52c799d2bd198de069e29bd4f30c5d9763864e69d6e6334d17c79530e5de5c80e936ce6329a0792117878689f3ec6d723d192ee40827f2d92c7d8d955363f591c9322e736f227f3ec3b395026fced42a19198e1a0d34a9797b5cd7cae46764dd4a88e1244478763d51ad5b19ed0230ecb9aeabe4f0a2e4b9607854fb54679e3565c2a7a281fcf11dd3249913740bf9e3565f1735a168d9f0a895325ecfb4e5b65a6d8f6b4695a0c325946196ea1788cd6c0832e651946e03409a0cb0ae6b49b69a197d8cce6be79f7b3c2f69ac7f9f6798e6baad94cf9bd0b064f1533cc65f797233c476344ed6caedf4867d17a4c7e9a1cd703f513bd5e7d50769868663b1fa76b4ac4b (by decide +kernel))
    (k 7 8 14 0x6a4d66f15e3f5763d029508b641e05620b3e9320ad95473589639cbf6ffc85f691bcabb3b4de100d49b67de8a56dd72a90de7963d0765f173588c7267b3822783d7d9c6a0b9ae875588d1becfe3a045b45cbd45403f3ef267d979f3b5f6a5333d93c2cb21f1687b580259a6cb2bf1cd29b7298cd7a669a2fcbe5eae52acd64603fc90fca1eff74b67b172507c239f2d559ec54bc3648041bd3e2c6b5cc775127e38de25439ae1c46f91a327c1ed685faa9def43eafa89709cbc320384e5e4901b1673706951d797e3870189743444fea57ae4af62e11065d132e558974382e154907202e8e7712d19562741d8f103b95a51d18f343fa9dea560c61c4bdad2b (by decide +kernel)))))
    (s 95 (s 118 (s 93 (k 7 8 13 0xb6911e8469f796f63996e3715e388565923e0526e5f0c4f6bf73da75b0e6bf585ef61e02c80d3c2b68b3a2690643319cd8bc842c39be47aa17a07572e6b86e71c1e8c16c2479e028064bd7cd6d5da5ef21f7eabdfb5a3b56381e6b31e30f0cb242161cd723467695205b8315dcb1312c38ad958357aacde294bf04190e15038f56556f54fd58f667f9fbf478f1b0fb33c05eb5c56f5bac5e5b56986096392c2bd6822b21cd7ea6dcb3816bdaeab (by decide +kernel))
    (s 129 (k 7 9 14 0x6a95ff2a4e9318ed5ca73d3f825362c12097cb3331c567b50e340514ceedd978b5272b7799febbdabdd56852eb41b07e56b5e972ab52ab7e97f932e3d07c342d178ec78cd73d698609c19cd900946d998b97572923ad0f35c9832d0b01825fbc12e6afe1867e88e5366b99dcbfcd1ea5c362df3ababab6cceb72d698609a3c12cdd818e2b7ac530829ce1c1e972986c8a545f0d720a5363e1d3fea15cf17c342c860b1e94c1caea6342dcb15fbc53c34a15b9574e9a63318bf1fc30242d6bdadf32b62b0787d6e9522c9256ffacc7c105571343364f8fa3f954b21bc463e544a968a634a6f3748ebae67ba7741ba5ed6c344a9e8931c56c5baf93ea54b76d016a96e41a7355b2ab564d4840262bdf22ab767b5681363b55b77b8fadd4874ce558f0429ddf2a834e7a5b4daaa3d152ba97c342e6b (by decide +kernel))
    (k 7 9 13 0x1aa8bf554c494c76e56de85be50f354a1da15d0b4ce1634cd28de53b7b5217458666b469ed358f4acc605ccdca01a07a5f1a56677234e1703ed1a6968b49a952b1ce9244cc64372fae929364e94691da95d73c2f19381f4a576ba2c76f501e932422f198f46698505b13447801c8d19e20b64b90e6635c13b7d16a555ce71e501ad6d685f0e146f0a85a652a8896a170cd20746e2b5dd2bd18ad6bdf2ac21a15c55cc66c50547f6999a634d2b5ae5988d049334be154894b7a17858ae9e1207f1a77da2b7524d6b4acc605e0d32e7cabde95897be9255a937c99db3abb5a33b495fb9dad2bd1e292ddae55f203dbd19be78faae6b61ee58e6368f95a638af72c795a678aeab062f4acd6a8c6c8e8f31b77e2f04ada4eef5a96637416fd3b9ada2aa9ad1a598d8b0468590ae35d5499c3abc5e96a4c96d1ea4b932eab870a9e626b42c8683 (by decide +kernel))))
    (s 94 (s 89 (k 7 7 11 0x5a9368f1e62095549bc56840857eced6935c6a4dcb9caabb73630ed32921a3094801715c215fc3276b5da447b579b58f3b4857f04423e59572dc6c592df0c905b45b900d92e5b5c247f864857daf03cc410d0b026aa4dd8e4bb7b4d2202e23f4b8d8b9491ed3518d340ba300b266937cf41b5de8886c5c57a3 (by decide +kernel))
    (k 7 9 15 0x1ca67f39a6a8c6d6e54b75a3869aa1e7b783ca4946f5463f1f298dac860edee5fd74ba340e89f198c098edaa56fc4f7801db79ea63b49301d59c4f5b8e7207874f7ac29a258847c5bce51118debe52212669de5eb2003f1ce5abb93ef75b84d5eeff75c5429c62513d7098aae096fc2bbadb64870d1e6029ed7a3c453f7a12d6e21208785349a081325bcbe5b590c10afb4e5b1635da76f0492bd01322db3e3f57c9e49ba16b59e68829f825a05eb9444df1234f6b1e622669b00fb7ee4162fc6935cb05a4715da36e4b7c64cda682d526618b3da010b0272af7f64072af7b8c95c32d7ac299648f03824c3c9862debf1ee5b38b429b17b5e8ff24def2c5e28858261f62ea91e62a65c9b81301bd125e829ee58bdd652248653d2631715bafd6e5603d5a9c620f1ebf1f298bbc9249a2e58fb409933dccb7baf7461d96137ba02685ed6b5e0d269e4864b769cb4c8574ced6b58d605ce67294fef94ba409fa88dc30db2675bfd58e4099bad55a676190faf062b44ee006e0ff2e4aac0ba95a492e5f581096e3b571b05b9cf4629dad3b8cc6c5928d724aad6193762026f96393769aa47231623d505cbd5d1b8ef325c924cd6fd1af79375be598d74da091a64960491e6b7da486d2970a5a3664ccf6b918b026335b2db6eb5be499e7431663c181763 (by decide +kernel)))
    (s 91 (k 7 9 14 0x1a91ec68d6ea47f1e26b78e35e287f2f6b35919aedfc781efb40be9efb78647e3d0609049d6ea47d3f871635917b963dd4dfe00f239a91c28c9e047f1f1ef90aff9abd52d5d68d5f2b5ff9a3eabba79340597e962b02fc5f976a036aba5ba67b6974bf2c5ac7c5387c590e6b419a91ed214d93a469e1d286729e9ec30cb55569fc2ebe56bff344a555d2dd3a5d3cf2f5fcba5e1f16839ac6b119e6afbcb57e7c2f99bd87ab44cbc37203daf4b24db5a0179afcbe2ed2635876944da8139afcb31a1ca6817b1ff1f436a883a637672ad45a7e78fa67f5e9f2aedfe986967eb29b17d8ed8b953083f2e5645f78dbc7c84a7c39bc6b71d299f6f225bd26b943e74db27dae66e501fce0ed64372faf1233446648be2d76c77c74b449072dacc604d8b29be1c1256feccb770c4f6b05ae046f922f8f9c82da2c8657dbe47c3853a23c56edee044e615eee34b22f8b359181783 (by decide +kernel))
    (k 7 8 13 0x4e5f6749b97b160b41397ed62599c73e7ede39dbc79e2e5fe391c2965a9eb91ad56322cb2652a5cff317bd64344f8bc68abd4e07a0a659c42f327afc7a92bdd42b02eea41c84bb19246fb04a15b97ad5604dc2b8adb317b2586d5897791cc2dd19215933618e68b92b5ea5c99c578a1452eb9e2d8b41cd623c4f1c681418a90df01791720f2e46312ca6f96539e67bce891da4476344b9f44679045b582b5df3c58317c2ae42b2667930c5f960bdeb5dd6bdee90643d69cd8f6cb0c94fb85f21d2638afcb12f954befe08032eb44f458aff26b9d14b2daa535ce86362c6b354aff7828049872ae5d932a9cd28a5ba74809e7b678b31b6592c312d8bb1cd6e3 (by decide +kernel)))))
    (s 94 (s 119 (s 89 (k 7 8 14 0x17423a7dcf9d6b619a5b3e3f2f16ef90390a001c99c8bf190c133de9be2539e254f856bc64ccd3ea995ac0fe3f2d06b1f12142aeef900945a03f190c137795e495bd4b9035928e64bc1f43163b49214d1a2d0bff214145e6e58ad152ad6b51d8c79c3e7a2806979aa72678f46c739a4b74f23e5804b747e3f2d1307d551a3a563d729c4a28dcbb1b8fd69bda7cb6497773d156fc404e5673e5c0d1409c4b5e12978e8c6a886ad16ed39e269ba70af5be79dd7f983b25c68e47ea7dc13d4518e9cf98ad51d9c2ba0260850140f417372e95cf2eee3a1a0d508bab3c4b3ea99105f977932f74b5e564980aa4378887a395b79823262b4aaeb5ac8bb18b315027220a5eab44ab34af04b0e99cf359a17d516fe789ceeb4459a791a13 (by decide +kernel))
    (k 7 9 14 0x3edc2a1a2cc86dde57d8f004c8e29f03b599e2c7031da2dcf2558a45977853f22dd9980b1b9659e6e29926a05b92db029b02cd8bd525b614629b02cc0bd1d28108e1902aa72d1f3f09132f856314b8f1c0c337916f63870fe3d189769808a931f634cd1610168a1096b963f46ab97671271ae408d225a13253ef55fc87bb24cbd9c46815d617fa6abae6c796a4dcb64f648e5cc76f11973490d7988dbbc2b8192476e505396434488e4595ec9712315b7b6a85cf542bc6abf17915763d18b382c86e9d085bfa433e7c688079c298b166d8f470f8bbc8e0b429e1d0b62c868b71ae4963a24efb4dd655c34792c0fbc92c590fc78344f9c8e0ae5b82db4aacc59d8c0b3ca25e8eb453ce1674a58a7d48b90a572c59d8f1d1cb03c3b8f18966355a47dde836ef2af1bbf88cba961994955d647d8c925589239248aabb1e8c1e550630789b6e854b46b39a478b3e51ee01098361bcdaa02e2aa3a531e1cb2e78b32ac9492a339a140545d783f5ae79272bbcc15a6eb22c59d8e524af43cf14031ec62a7dc969b90d185054fb92d1784d133b5899025a2cc9b6da3c0266f6a158ef2f327caa705319f3c6880053baf07e302d6b (by decide +kernel)))
    (s 92 (s 125 (k 7 9 13 0xaa7903d1506abf5a53a53c8d34683d507e5c83482c99fa9e40bfad860b75275e169e4ba7e8e185ab248d72a22c9295c16e9c99d302d96c120d926fb60995e8a1422d06a30533e102d6ce1724fa566d984e20331b664b81791bf4636a78961aab409b0d31c93260d3bac1678ac79aac32fe3949822ef585a0d54bb354fd775a8d147ab20a9bbcebe23cdd2a187a5ba54017a3c18cf5152ee6a233bbcfd4394f5cb3d1e2b9fe066c03e78b95a240769f07dc062e77849031e57a3d2dd6b9fe1191a49c1b960a0a892704c382b57e33e649c3eb05215e6d60a0abcad52601d66494a6d9ba51a25ef74e1775830181743c70beaad5e281f09e678e2947c0bc2dfacd372c930457e175a879f8c53d7a922a291319a8acb50724cabc0e5973b491714dd7a340f22e29baf462b62b9173da45ee8ab41de48e347c8118e95f3bb747d58cd2195705e568917f5a9dc819772baf1766983a74b0a058d382d548baa453a5dd74a35e0bd1dcdca24dbef6bd2ddf5bbbcd2dd714d06a50e83482d06458b3 (by decide +kernel))
    (k 7 9 16 0x8d28d979310bccd042b54c0f06b5721e9f31da991e664dc986991ee83686558254c08f0a6991ae3b62867619e4c15684eeb248ab0c181d102a1657293084c92a9300b17a2d09037cf57e561e574324c00a608edc2e3284de629a034c96045645f8c0f2491fe3970bdd10fbbc2989f18f35ca1f77a67c684d0689d3f43e50b7ce83bda90896d374e6cdc2e2360f8e660e9a65e68510651f1dad58d319a5c8ac8bbad124b95058a77305e8d572f42ed3ca45a0c95f395a27468475c672fd3f722b97e97a307d70b42ee691e65cb2e58500b91a845922d077595689dafa79cdd3c999edcbccbc1fa7a16f97245dee7422d56c161699bad06a5f66ef25aa699966994174d32c481a6533834542d3c0a8795ee74e3b686c53d3d0bc9bd91a64b158179b626c731a164ab41917437068515629a03b77845e57435e8543cd09f8c59c6508844a358b1f06141495213bbc949479a111249566e466a8f0b1a7cac78a63b5b6b0f288783f181773428c9c49ba81a655e3e543eeb8579c79a2510afce84d0603c70e85c76d51f7c38a4298a580a4ab42775965f234a1828d228119d9272b21a5d9b6b0e868f301d97417d99178983e552c5323625f2cddee32793124cb3f5cd342783f181fb95085f123fcf15a0deb (by decide +kernel)))
    (s 89 (k 7 9 13 0x2ed8bfce845cca6eb24a17526e5ce797942988f944ee742616f369ba6469dd64acae7f2cf698a2d3243f1813a5a4be32521e3e72adc81f7961f910f3c13c7ce45c568c9f97c7e7900a7a30542ec791dfbc227f3b254fea07f38a8011b0dc644d97b3e32c811ca4693751a34265582d626382d51e315b28ed1da63f1c0f548f17e3e710c3d1916f59e51818025aa7d3c13460be9cabc752bdd9b856544ba70191639f5722a40993363fae15d125c9817bcc972212d8b21bc4740103f295d8117d1e257be2856e5a8c468b58817a24c64ba701a3e30b5454c28e062aa0a699753a734a3072e498224c7d3c1371fac1745b841a05f8f9f2f31b25cf64e1780262b47215ce7c18e0724d172f11a782644d9325dcfc593ab85dd39604ef3e7f865449d3c7dcef26b60b827a32ad1249218e5cbfc85e62078b55c93b5c98acf178b442ff1e8c8b16763 (by decide +kernel))
    (s 86 (k 7 9 16 0x310a10dc20084a67e71ac5c4f8e8fa36abce84e7249619552dfbc0847a5ba47ca18eda033f32e0481aa47691210030f47e3c18d017197386476811099574b54bc4a129bc530ec5cb25962d0b82b1e8922427d78321d2d7103ef21ac5e8f14e68eda6f85ab306a9c3e574ad581098648ba1f8c4b74e5ee9bac8e437f2b4eef72ca694d72ca6917e2069b5412536a861a303d2d102c9384ac62f478e5ef50248198eeacd0c58cd60477aca42bcf1f3c0feb12d56ef802b87ebea8f9be5f6e93168c09b38712fc619bef434ab0bd3e13e0efc1a78658bd18a74bab8ed3a7835abe0f4e9a3eac0bc5c5c70664f175b8af5e4307858ad3dbd7e737a424ab3ac4bcac56a2452f5dd01e252ded3a5ea89296c4fd44809e2e9ec45b65b96d6390d2d1e6ecc62f468af7926d770accc0b0ce1e45ca8f6e0c4beac07438c865aa8fa5ba68f018b14a268689b63512e0f4bb8e91784e0d8bd18ad1d89ea2b437adc8a697314a2d2e113caed279a180c0b4481e06822e2972c76e1d1691306567922f80074312dc60ae7da599926a8cc5660be3c4ebe5f43bc951122549b9ea9ba76ea4cbe878981c17fb518eec443687802c89a319c7c7a5b15d6aac505e8c86917057295ba38e71992e65fd4eb82c4b16763 (by decide +kernel))
    (k 7 8 13 0x391c9140ff27444e5ca44b477920e463e2b9773d460b8ae7f6486c3502588c72e93adcf1ce8dc6cbbdfaa9712bcf72c579649564464cb69516d22eeb0ac32c92ad49b963992e45c921791703c4e2579b3c5e2f1f1e227722a4a66b6cfa4fbdcc73551a644c56930540fda7b94a714f462ce172af397f64470b94c4d79b4d3ae89226d9fa1ce8cebd51efe20875c7244d55b2bc12ceb7a68982e75e7227913626158ab9fd92582615e3a51aee5e0f9c245bb1e2587f5584897acc32db4a379484a935caf3c2f2b7cb129e123c12e122cc4655ae432a339a142aa4c56fd6a7b172340b4579756dd1b6f94f433b0cb903234d4696a4aae3c2d12898264a44d12ae152be2e773ae4b9a546a4e72f7e2b52f3fadd3a312c0743 (by decide +kernel))))))
    (s 118 (s 119 (k 7 8 14 0x4cd2ad65e59abdeb3ae5289d581964c32d20dcf2cbd7e5b26016506e78b33dae7e3c32c8b26bb4ef3d42f626b366b4670984bb79bd93a35a0ad46c354b9d21629649774619311ab4c94611293c4e932196d54977f3d6899a302b819f32da2ddcf9a6490e1309326fb453158b02b5196deaea3cf59a77e242b5aeab6dac5d36a8cad0b2accb15aa848b783d502b842cc623479070516f55ad6994c98f10a81e174ab4c933d2ad7037aa5f3e6fa5f3d0fc063719d6a9165e466d90166f7198d00e5ff346998573980e7bac5fe78b26bead32134a6c0d00b32196d36eacb4dd76e935f968916eb5d5665a96c976e99f3c86001acd63d42b39cc0d1280b2f5c05ad92f7d2d17c58b8ae53e4a364a16ea0983a052c59cd723 (by decide +kernel))
    (k 7 9 16 0x1835d20771a582d0ada8b313633c3f3b8e062b17b8aae324b84ac8ac5406b9902a04c5e878dc6c5929e744570ac7858ad19b25cf90a3c4c1ea816a89bc566923b51c02e800e1874a22d756ee6a987e390438ad8b2cd5ee799f2146f5a0e14d27b4c88ff1e24cf9189f1e1715e249b8b106f90a33c57c717acd59be341d566a4b4314f8f2b931000cd2697a60b6401feb8cc5f0b5800d0056435049c0b05a82148b0501502518d315c490ccf918d87ff23ca67e38ae06eb195399f6b6a15a841e38aeab7ad6b85934006d34daecccf4ab5a65158e0ad6567595709e3d502d518c16a96b06126746684ebd7c0f0ba5827ce5ef5029653d5f9ee331d2ad675a96eb5ea08b357e120c468bd3ac2bd715c2ab7e0cdcb2f5d0db2b9c5d8b63b76eb94e70a9e44e2b85aedd33858150c69baa96a8d1182e86eb488d4f5b0d1699719ac72a73e83aca5c6a5f57798382d0dd672f5b170996fea8cd76b64eb8ad461596d56fc0b37963a938deb3541d560acdf96cd1065900b47ac47e5d2d2933bcbd316c70504d5e4ce12fdce9aa1371b75b1db1715a2c50005c5266c415b550d08864ad7a03ae0acde0f05619414d44341d592c023a08ac5999699b5b54676b558570b6607032c945905daad6a3b5456ae4cf18261c0b5aa7adab01a6aa375bc1aa06833582a38d7602b047dd852ca7ab52fcb71c8e6b (by decide +kernel)))
    (s 91 (k 7 8 12 0x3128b88182b50b78cb8e46b362a0fe7d3da8d379a0a5b8cc6caa1c5522ab7cf1638e464ab378ea3858e7791c4ed5965570b8629b2459c3719965b58fe782d63b5e438496d11a9c06e27903b0ceb6ae865b54e4ad5f5e2ce5347639a497ab11e5b2459b8e0b45872b8077ca6089486d582c5465ab166b9914c4534c737cb51d7e7ca687d5d538cc7359cd15b15fc70787cf87868a69c6c3666e2ecfcb167233498d800b352371e27969579f358b332c1642e46bf938d933799ec9918b382c155247a58e7a5959adf2f3ae5cb9a718654f64997205998f6b (by decide +kernel))
    (s 88 (k 7 9 16 0x8b7b58bc8b05a2b43716a420fe70533dc683b5c4d0f1ad6f5b2b2f5e15c64586bd788d4779111991b8f13392e19f0720e42341a3405844b5ba5e96bf939ee7156ce9f4316325c83217d0dc7959118ec68bd0a9de6584da20576f17b27c30ff205ccb9928d49a0c97f6b37fa7a2190d8ac1499eb677ad5f2700124cfab6cc5615eab6603370a32d6946d96ae87193ef4474d37569f3153accbb58ca96435850b198d94132d1b1a0dc6ca7b63b82993b1a6d22f676a687c50568eb5da54659a7cb9320056a1a936f288ef3630499683eaed63b91d580933d07159aa05ae4bd2ece5d8959da99ece83cb718b39ac13e7cbcb345d8b2f319ac8d9337a9f63d68bc6e3448272f3382adc156b9ac55f8ac3ad4b054fcbc86ad15e09d3dc94b22d92b4a7cd66594d22f1dccf9782de6386591763902cf6b (by decide +kernel))
    (s 121 (k 7 9 14 0x1a50ee9e3c9dd68ff198dd5c483488c13ae8722ec77982b3e5e534cf22f979bc8f6b7ca0b1ba756fab7cba1192676b58b0ac32eb636ad14555ba4df2e822592e33ad4b7532dd4e8b4ebe12e3b198cd48e222816ac1e0e364b9f6b64ab107239ac1691e8a77e5eb7c8d168e14678272ba03ae45bae5eb7c8ec77944ad62a67917b5bcd3bfaf9c856193ae6a75d5b25c6236533dab44af3af3bd6b449dfca8ce128047aaaddc7239ad462af923fcf159ab5680548f3e4e60fe566eb7a0e465b7af71ca45cd305a0c4659852109e1ad62aa3af82e17cf85ebe8f1043062b41f8e4bbcc119e6ab5b53a43305be412d4f40568aa3cbc55441e23eac6691d36f1da996fb9d3b2edf3abd67ea27228e412530491751a0cd2c922fd93272f2bb488dc763158a6a47af8a7676b058c9ec20d14571bb35a673514ebebdd4cb9c99424439e0b09b4483c276a75c2f51d7c52e60f06c6e3767e58a89f9bf5e438e0f5f636547ab82e870b5bf0aebcb6d1f25992d7358a91e5b5db9b0f9ce68f7cadf95ccd45767e7ad4d609faed43c3af104cde15996a596d76f6a6cdd608cbf96b99bd6b91e65c48456f05699176485e420bcaf32779905f6902c8bb1ed703 (by decide +kernel))
    (k 7 9 14 0xd9156ac4adef5a262168fca5ae4bf1a2d39acdefbb019a4391a0c973262963e96e9826a7a02b453dab5a8fabcbcd7aac6e924febe0b11d8c338f0ea69f1fb9d354c56b95cf0b2789d335b3e274ed447d5fa99f87c5615826c4274bf377488ba7c3656da1434c97ab82d460b54bb12c2d35735b2cdf99dae1a3af9bcc688ceb86cfb5419609b52c45a200e8cc069d735bed0264a23678ec41e8c2b65d0679ded58a40f9961a95f000c89d171c960fb3d0e337943cad3ef0952f6b7664bf5b0d56272870e6b91aaf9c8fb58a64b178933d468347cf34d0cc234463cf41c9769b53ef231491704c9cb09a8b64b83d1680d92cc743caed4881933dcb11d8dd4c31def7530c7b1b6d4532b6deab08ac2ff94675eeccf9b2a1e8b2ca9f6212c331f966a6962e6505dac9deb84de72b45fa52c97af7aec7439ae168ac5f37f9ea588de532fe5c8d13631db45e3dae06e3 (by decide +kernel)))))))))))))))))))))))

end OMA.W315Endpoint111Case4

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 :=
  OMA.W315Endpoint111Case4.closed_to_case OMA.W315Endpoint111Case4.closed_root
