import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-!
# W(3,15), extending the case with red sites 74, 85, 108, 111 and blue sites 109, 110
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
namespace OMA.W315Endpoint111Case1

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



def initR : Nat := 0x9000002004000000000000000000
def initB : Nat := 0x2000000000000000000000000006000000000000000000000000000

def palCh0 : Nat := 0x222c1d2620aba5212ab329a8a4ad2ea7aaa9a6672f3231ac35302ba3a2349c65379da1709b9f36734c33a03a9e42743897397699409a663d475a50773c414544644349988d92538f79514e7a7f5c5e6196634f5f7895825d5790757d8193874b4d8b8c46487b588a5680595484917c527e858688
def palNc0 : Nat := 0x29341c2ca5b41b70a4b03520a8b32e3037a22f42a773a6654cac743a2ba09caa97459f99a332404e319da149a9513650399b663c645a337790763d9e44478d5d5341384f4357615f787a96639a58798c8f80925e4875987f4d548b8a7b4b81465c52595682879593847d917e887c8685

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
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro r h108 h111 hgap noRed noBlue h85 h74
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
        i.val = 74 ∨ i.val = 85 ∨ i.val = 108 ∨ i.val = 111 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl | rfl
    · rw [hc_lt 74 (by decide)]; exact h74
    · rw [hc_lt 85 (by decide)]; exact h85
    · simp only [c, dif_pos (by decide : 108 < 217)]; exact h108
    · rw [hc_lt 111 (by decide)]; exact h111
  · intro x hx hbx
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        i.val = 109 ∨ i.val = 110 ∨ i.val = 217 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl
    · simp only [c, dif_pos (by decide : 109 < 217)]
      exact hgap ⟨109, by decide⟩ (by decide) (by decide)
    · simp only [c, dif_pos (by decide : 110 < 217)]
      exact hgap ⟨110, by decide⟩ (by decide) (by decide)
    · simp [c]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 107 (s 112 (s 101 (k 7 8 13 0xaad7885659d15555963bad555bd9ecb74ad754e578a824b1cac868c9e88168f02cc6c77faa3e07658a9f793d176569e64fbab7723f3759144a3bae860d151ec628a8e86a4458c866aa0b8996bc79fe4472aa2c51634c070a35cd46bc8e111ae55205a528fb2d0b1549a24430e23a9a1c9244b9d8d16a41ae44e99d2e4acb61fe5cf8a408bc5c3ba8060a4d55ab9d79e6588dd3000a8e22cbdc91ea0b807554238c69913 (by decide +kernel))
    (s 100 (k 7 8 13 0x26dc0c963c315dad16e0932e148ac88e362daf3da25ca81b64029787362e2f22e164bf700a7eca2a56a119fa937a9a74e5e10b3b4bd28073619ed2526f84640ced2fdcc2861dd68ad54094c9c8198065326191311925928dd8ed43cd920dd8e23a2b19a9aa12f3358e715e9499842ce166b928cd12ed4f2ce899a6509599903311aa747a980d12e4a2d4a31ada73d4a5ea192d79170301c281c5682489b8e2b468f67850e41c071435958d3 (by decide +kernel))
    (s 99 (k 7 7 12 0xc9b39ad39b230e5d68a167b4cf1391353c2c9f16cbc5ef6a118b658d3cad3309a3b274f63b2e93a72270909b494eef7d9f464ce9287ab3321a60cd122f094521b27c292ea6b1704d163cc9f678634f52a5e172b4180f1039ad71c648b04e5ec799cd6b8ce99aa8eea2b (by decide +kernel))
    (k 7 9 15 0x5ca37c0cb4081460115322c3692c8f14cf05cb0e78a4cc1b1dd4069964972c899244923012e9793e0266a90e1977588d52675498bae2fe481cc32877c02361a0d133d4e8a27bbc6908198cd10891301e24790dd3a6dbbe464431c5634f92a41391f148ea413a17a95239c6b0ca904e44d4e8911086819ea50e43726a5353949932a0d38af4a35cd68d13311b6dda86bab311aa4d46a99ce0d0f2934e0f0f5912564e0b836ac69d0c078dc7eaf1106b81c5488e38aeabc799f52e33a66a6ad59051c57d9700ae0849f03561b526897c3992e0e1153efe4137376d4e7247c19332523a9311a3070ee637835f8306f2fcc6a468361b1749321ae6b5ce7993ec635a9d328a67476584df389eeb0668c2a97ecd031b17a91ac32bdd47242b8f30dbd932ef4f13a5b167972e231a7d98ce9ea32180fb2f5e93d9d3d8b51a2bdd4949ec81c4695a64428d19d2a7705a959f74589694694166634c0094a8ec23070646830e64b1c25526990190d8785aab96159d3234d92e5f1337a5e452354a2a941cd6cc4513a8c862abc7a4ac8d123a7302b2d52990e625895182d22c69d0d1ac8730a0ecb34d98a087a91e42ed3c48d170f118d301d26cea7156bc070dbee132c55cbc53365aa8d321af4d39299dc3d6c5e1635c671f67379a9aab33272c6749628541df33481dc0d38ae1b66bb1e6435dc391d38af2b (by decide +kernel)))))
    (s 113 (s 104 (k 7 7 11 0x255f3d5379d126af01a2d53d025bac0bb1c2d033a1d0f8af1c2a1f1218cd25202bf4c1dac0b7c87741d8c09a266f63c519e580ad403be40ed5c24590cf3f41dc822d3cf5735a2da005a2d6003b1a668e603bce417e7608bb50e4e78b21a0d8bc48f33f9c94cfe78aef2679612492034223d06c59b3 (by decide +kernel))
    (s 102 (k 7 7 12 0xbb4668162897291663f182e81bd019d123f8630be310c3018cd19ae5ed991fc10b62f19bdce5b5af31c9c11e66aca63e1a3a4953c596680b458af2466620598fc63347bb1e1f398c141b17159a58f63d299ed46384d2a7848b618d08c94947988638d43ea3ccaa2b71c3178f7852ae113c8846e5973 (by decide +kernel))
    (s 100 (k 7 8 16 0x5e4d2c703d664f7190ee8a90c55d4255da6af21c4d2a60a47bbf06458a89e5419b69e2fab048efb4a691d89952eb820f0d608545e7d50315423ad72a79ce5096834cee483768d7a0d31dd64332e158f0b4cee4430188c66d54aa3319a2319b69e2c4fd5cdf593da199ac46758a88651035b4ee8b0c076324b559e1703510c66f5f358a89c5579c2d97eae076ac7b16a43858a33dcd53d858c15390dabc0696382431180d8b (by decide +kernel))
    (s 97 (k 7 8 15 0x3adb3a38b632af96ce20070be793d1c16698a8f6394c648b8cf0c06830510e467ca91087270059a714ab053bc94401743b1d9719c5a8c6e096c64a67b108d14abacd53840d96beb8548df7c27afa9e2f7ef7721184c768edc2e060b58f7210630190d13cbe590d21bbcfc89fe69ee78dd621bbcc1519cf1f9bd3440ea91083be619938f2330a54c09558532576ef4444ba1eca4625a6426a8c883959218971685b25e8b4c78285c64410d973b9de6be5ecadf566cfaac66a13960b5efc2e6b64bde83b18d719e5ac9d7658244838ae6b679d315039843c298623166a9dc49ca05d96ca54eabf540f79a5ef01d8e2bc545cb19a07d96579ac67a9c67099a817670184dbe7107734897c118ce13f00902d4685cb3 (by decide +kernel))
    (k 7 9 17 0xa1d0f064e540791ed903e1e1e26ef5cc8cc6838af3255cb3f40a6d0802d010d26ff48a9c8bab65dbc28578802e56cf32d141a160af5dfb82d2666aa74e3d36bd204140f32dac2855e28c9f969214feabf68a4cfa5e755ca81f67a8d0bccbaf573792c0dd54e478802e7375eca7b89ccb6182a3e4a3610775b04b658802c96c8cb52c8604c9247c2b1c547bc93572b2cec689551ae14f235cb0f2f9a1caef7f261a97630542cf367424ce7713a6659bb30a013ab9ad11bcd3d4622b4daa723c1119244ebcf5247daf97b208fab21c0e52672c957fc19cb30aace6ac7a5cacb7b39539ccaa1182181302cd3ca230505a1ea54b9664a2742c15f3e32511d806c0f08b61924c588ac148ac60ac937c957983d5b56f943cc08c86034cea6ce4339f5e0a0ad7d8d095681e2b6670a65e18a62ba1afb1ad6499a6ce93f247e731a0d8b34928f711c2a0c0f0be725100b7c60740c301ba06b31b1f8d24afd084df255a24b3ca9e140634799bf16867953b0ed4400d4bb57bda906c5d8c14389d32b4e3360c028782e237e70a05e6f3251c6656cbec53cd0bc255ae3ceae06046455e3bdc16e0f1def81eb05ac4466d437e5aa36adcab265cdf1c00b1704c46030615144723e1a0451c649446e206091ea078fc54c0c06c345bbc4e9dd69074513c4d9bec6b47ad32a31ac1149e57994db3a7309aecd46134d579bb14ef5fa54ec3257e4010e5197ac06a590f0b (by decide +kernel))))))
    (s 104 (s 121 (k 7 8 14 0x12d9a73c0f92c522f6dc36cad720955cd7ba3570dc68599c4df66119552c3d66059b331a6d05affaf25558158cabb2d33e0c56067418241274d15468b37a06199cd9f8e11214be489dd72a6290593b555ec0066cdd496b0c0fd4b001be489b8e1deef782c3b1c2c5e1b500e18b9136af5363358382033664384920953b3052b167cab79ab130e78933896234af71caa4c9698c868362c160e4965e180ecebb4af14c876ea3619e69598d07895e0993ec38ecba4e2b8f116e2409e074e116e25c2ab4551e299e01030cc66ce8b (by decide +kernel))
    (k 7 9 16 0x49a223f0e54eca9e45d008d53db2cc04f8c1325967abdca9e05cde6b57b644bc911644d870a2ce204914d6a971b1d066345b534c8a7057bd0ea9ab05380f8eaf7382952b6fb3c99f078c8b61829e5aaa8c6f9718337f9f2b5f99e64b22c89f66c7fc35c9924fbf95acde612b1665b6286039ca487f3445a0c06c58a6e9d207cb35cc1ecf9650c2681e1ce02951aed03c0be15d7ea058ac5cb30660ac7cb701ee7783ca6e7931c20a33539e5ce1cf150008b0270a073c8f785c4df567931c2a0d8bb48b7adbb9814cdd81ce122e1d3f14001351e1613426c1c028c52a74a745b0ec6cb77ba41ba2a00264a0c02ecbdce36309a640b25a639660ae066b1754de740b47bc900c8b8cf54dfb902ceac699c50272b0b473e7b9f2e8bb2cc699fc62b9d8b853efe4a28b366c342c520b51e48b226994cf1d096bc589f278187ca8f4b01864c3ed12491176186ea45eb2d4c968ee2b99a91700d5c27922645a9679b3d4bc1e83e5cfb384d5220cf2a7ec92e966362c070b6706122ec3170b42cb61ea40ea730c792b825a182d7aecb52f0bc5569128c1e25065eab03c2d54039a673ac53579100d86293593bd00e15ef52df682e361b174903e062686bb6af404b237aecb9603054b82d52e0361924926395b43054ef5b280d4bc2cd9be6001c96e9088b7cbdef972c0ec2c78935b5fcd5a48b98d0a462964c8fb2d59cd7ac068314dcd01f2dd7852b24b8d49be49b87214c9b9df32598d098b11a25c52a741b248c52755fa7af9ccf302ecb02643 (by decide +kernel)))
    (s 102 (s 118 (k 7 9 16 0xdcf5ee78ce97100f11266a420f2986e2a63da0ad7301a06a66a0de1478428806759e456098a99cc9a0039a58f200752f0bfcb9f148fa28ee9c54147c5744c4e93be8dc7bccd4d432834e60b88a73921b471ad1d108624f9601298c0e35f986af63cb89cf1fc80e8b8acd419a561b4e8a22f33c2677183430907e3919a5a95dc334ddf2e5c8b5123e9a5dc869f7525167592af7fccde4364704cc985a286d74d57ea842e6038ad93299181c6b0caa686100d06d59ab27863a38e74b14cd500166a812f749df84d5f2c8a278c0669c4c625f17c80cd53b81e09cd256437acd2835488b34d1216693491d3b9a48ea5e17448ba3a18acf7d18544e3b2f1048f0a98f01c205d7e26a033278a846678a8434809556b170a54c062fb85550f1cf100e4da9c8cd46f852ae033af7339a2765cb3 (by decide +kernel))
    (s 100 (k 7 8 13 0x4554cde9c1143426489fa8caeb7c0ce1635b4e65352f10e5037cc6d5ee6411a2e598c06899c1b94d83be4c64790ebc50730471180c6b74c1d14468c1dc6c95a64f561345b9d6cb7d7866598d928cb9abdc5998d13a8f83a64e3c3488c8b01a267a20342c15c80e1b568ce779909384d2834e9b8cc4d7eab7e0120a5cb22f930df0181190d87a983a13abaf56ea033a61c3ade1b2697fa99006acc70b4cd4c2c0e6bab3a74c299301b8e132051ee75b96eaeaf58225d868af901a0d71c6db5d676b64cc695a2825db9d6e590e2b454a456ac95af8accee49b68e5360e03e5aa5140c60d543358245bd669454a31f6686c37cfa916e590d4b (by decide +kernel))
    (s 121 (k 7 8 15 0x1cb6dc8f044b064e0c9f49ccd3ef8a4ce7875e2b37b2c8609d499dcb86089194eb0646cb6590eaba491e8a6370a306dff8c130780f3f533996089213ef0e9391c275d910d878b65ca4bb30c6ca83870a65cef3241895ee194c674e94cb9deca65d568aa321e8e93a97231953659a03d15940bc54a46f8a25e83a68aa3d4c9d8663f1c2e08093523c03ea5c60d5e074bc860f8da20da9c2c7e5f381e0a0331c2820582037182430413a6735868391b166a0464ca6401f2b298c169168355a85dcb52d5c4920c78ad941b8ce9c297b519f15db8a79203326e3b28649c1cbaad14cf8ae35182244da67c58b6a70b5214bda8c78aedf5264dc60b9f520341c8f05930e8b (by decide +kernel))
    (k 7 9 16 0x45acc0233d254f3ccabe2c2b974a18fc78aa796f4903d5681196ea0361d16ab50e8c9d1c2d93d5967ce05b1d106ec06b854bc461ec74198d5273687d93047e1687471f1d911d71a9ca4e6a1c4693052f3551b539182decdb323c5985b0c956a4e27f01ac074a4a4b239660b574646c342d8bc78f3c1e5a4d2c3eac368d2d7491ac64f6408d744d5208872abceb01a2a203125a5ce6a0349c8cb6c9cfbf9290eb41ae7b2d87a5a2679db5ff05de64dc4906a0fae86354983991aad24754df6abdecf819950c69466a75d0f6bd5379966436bdeb4ca907431aa27cb597a2aaaf12779f7867288e86a5e8e1126365f13260d72af41d5a5e835f3743181d008da9aae2978831c2c742e151c8d8bcdb471a355ef0752ef5490232c4cd7028634a3bda64abe950629c192f378208c1f3d48e580d14103e3986519bcc6fded2bdd46a4c9416a9301b0c931dc335bb553498727e6195eeec51bd68f9e8a8c06a5e1643 (by decide +kernel)))))
    (s 116 (k 7 9 18 0x1b54f739173541965ce3445cc688de4b276bc41132db474180d8f45886f05aa93a1c150bd521ecb2ac940795be66f053aef53cd25aeaae32ac14068b1ea5c64a6817caf4218f01c2f7a0f69c640f015ce12af9792e274cf2f5d13041f2cb3a5b161cdd275864efdc9de9cd29b92be54afa274405d9763c6ca3221191c383b251c250e8f9e0cf36a675642ce933c3163172ec58738ce668bc58f01c2a7a4ef344cee4f2b12f1b2e1a160b0ed3d10a072274a0c35504b4301e811a0c2501e3a317daac7785c9b5391e297ad4960c46c29493a8c46c94a4062364a5203b6645da63ba1352c859a29138604c13ce3059e311bd953d801ed305039e489d730530f913fc6aa7df8277352218fc0bec1f0e5da9c8d106e45c1417180c399a64b06c5e34711b270268a52d21ee1468a94e14f19f2d1489a306745faf9feb634ca7731a05d966344f1dbc38ae8aa346c6037c9929c1885c2a21b7d9ad5689d5919635e56ab0ae7d388de19d31079e3e835d39e78674df245d68e1eb11b4f1404244eb9c227c397f0f442653bce782dc46f9c4be1a05f60b091f5fa399cdae393059e6d4e4789e787c92a61cdd3c24a72979533ae953ba52540bb2e898d3 (by decide +kernel))
    (s 101 (k 7 9 17 0x4286403a5eb446bf501ba7a27ac45d6e912e8d5f47b530e30fd78224a3cca9ae58bc1f4f25d9763b4f9d1a2d11aee9d3677511b0e5794abf668b02dd294d1dcd16c3b2d0bb4c9d0e2361b188db2ed32741f0fd7d5c9e4837c88b2ccb51a27054199fa3c4cbd50f0e6b1c4f4a7564a27bae727df6f5532ff4c06f0d6bc1c26a4592dd112d64ba7d8d33540582cb92c860b57d805abec00e1abe4e85a282ade14e112e8688278e648321be5132c576b46af33b9700258d63342bf14ad8c84ac9c29c485d9795ae57254e11eeea43152a5d645ba8235867d4c775ba8b04889fa9372a8446f537ccd625a5196f9e6590c4708d2375a2d5c38c3b1973257392ab29355d8c56a9cb963f243a4c9f67ea9ad1b06b67b2e072b67816635ef35919ac9eabb0832add27557971d2e93aaacb934c782974c90f0fbe55570993d465c91d65d4c99e4d264eaf6eae96a7b58ab524213953beab502a9de0173749df636ac54b8a93ee9df2aab05aa1e64a2ddf24392dd3637af723593bc2c0cbb88c062b35b93ad01a70bf801c309067234ab918aa800234c8373bd292a05d96858ab97b0e2120355864708eeedf688324f642a7cfc93bc27cf2727a099c308f33521e8aac5588075263584d4a422b294249309a9432625b9a7894eee739be403566a48aed9d4a0c815eaa675a7201874c26f1d09a01e3d16a91ab22a62b5ce0a0fc755c269c39e64b21a8e948e9dc0fca2321a25090dc65cc898d3 (by decide +kernel))
    (s 117 (s 100 (k 7 7 10 0x834d4d52bebc8774235cf75badaf2a60b4abd6af219509225278291eebc19170c5e67b512e6722ee311b5dd3699c8b8a5926301b5709164362fd44b8ad56b923b1364c1d93d5b2406c5be47bfad1c010dcbdcb530baa6f64af7ea819d30ec7ea01ce290390f9632c91ada73b5abc848181d722b669c656bb1f2f2a77800321b57cae2001c5341154600a886f58d3 (by decide +kernel))
    (k 7 9 16 0x2185ab84af7ac06d0d83e0eef118d714d9e57d24476711a0554d5f143988d738011b77917831dba7ae54be0c469b6173c52c3e1c958c33278664ff6619755e6635399528c46a3e9b6db57222ad49be569081972f876590f94011dd40eeb54f74436ad1448d41480c188d1455e26539a8c953943f4e956ff14cbcb2aecb1a604c86937e0999bd33f7f140fab4c91fd13d5b5e991180f5220cf0b5e93446432276a65ea88e45f53674c91d32bce06f92a31ccef921913d2624c1abc1038d329ae71a78c11e08e11ae99839ad5029b180c5489b566b5cfe3151e29c1bae0f53216311ed3048f57c234d3279018a9136ac930f731e0a4d203b188f52671a78eb9ca9a6cbaf20608172a97b1ccf2a2dec84322624da9a4d238aa5e2bf788fab83a2058a911a469bd1a6afb388c0608b12f239291d819e14ad54cfe322d1283669803093486232261cef222548bbe4c9e9026038a71a0d925a95527c0866a2aa395a1b5784c98d3c1b161b58f03c227f506f434679ebc9406296ee4a031192b0d8bb184dd0495625345264fb4e0fd9d264fbe735e258bb3369a8a8abcdd8f5a29dd78037cd9e23d383026a3c52503b166321a648693ebe2776ee23354502f2a05ef7ebcd3965a8d170f5a2556c66921d9eb435b3c0ba8e86290dac59094b1e41ab7dbe7bd77ad33e784d5efe75188c0634f0b (by decide +kernel)))
    (s 100 (s 118 (k 7 8 12 0x22bdf817347202311a274ac32adc52442acc96be4a28bb3ab9ae038d72278501ba4e69ce52b01a9c11a8dc4f6049ea6ef13a377d8e06b5c2ab7853e6235ab9d796a1c60cf95ce97a829a97f25c6436491084bdc7533553872d44b15b252a9356b10d90fb68b08f35d92250b7a8465348695f25c635b4e68f244433441998d23cc6b26af211398821b570301a2a946eacec6a68f1167f53212f0a247aed44643a19a44e67a1688d64ba97a21f26cb853a9ea48f440c6488e0603caf5247c1c0e856a2dc49eac7ea3b407c9ebce8048c13b912e3c4ac89b8e2b (by decide +kernel))
    (k 7 9 16 0x45468684997c88e32ca23ea68b132d9d944621b458859baba8530ce16cb0413886d931c63c598d6d39c6592c7ad6648a64627031486d7e784277cc9f09afc488d8b3180d96af9cce6468aa31da0311a30703d8f2b05a8a94238332bb546e97bd2d78a0eb34c6430189f73b9ead106f031501d8c6b75464fd535c03285057a72b192cd74a9be969d4138a06230677582082dcc482905b984d12793b3db45077c8f0c724da8d34301b59aa167808623a5b579909d94415613546a8c4e630662acb57877c023153bc4fd4c5412cb04f88462a2a2b04f884635b4e719656ae1c3db579d6233180c89b245ba5ee795957191ca8c9339ae0c20390d8b6ad36834c46e242a6299501c347a160b7790f06ea420eeaea3cf936c5ac2c06c59168a4464d3115c9c936ae4f532438759932913318a57bb912f01ad4e5d466922c070aa00e85b292dd6c975626648a94f9988d866be12d69454dde65c137562e9432d67c44311ee772d4c4be1327ab9bcd2274568a179c67ab8192b2b2852b9b5334b9080e64b8580dd2c414bb038404675d8d862a3dfa876c96e7656bca9c3134a9c2c73dbd5ba64b153beebc19160a9557c2d5be45b89117718ed26ce00f6a01c18226d790dd60fd7ba80c8b62e33d7d648e75fab5f5972e32c301d8e2b (by decide +kernel)))
    (s 99 (k 7 9 15 0x11a0d5ea9a196d13d5bbf364a930384d1007a004a9d56a1cc1ac960990068131e67cc06c3255212a900644d8b5505aae849caf0573c16ab05ee6d306afa009a3bf391fa4eb01a25c49fc2cbcaf1203d68eaa0cecbba09a8d5ed5c527df0b51b2e12d20ec951a5361d8c1abe865e0c26462007699572f830446081f0b278f0fba801b17eb6361aa40bb0bafb207a500bcac2c844d5f601981694cae56568e7cd33e5c2a5361d9685e658e0782d93b1c06cb4899278fe96084ede4bc191f8acad5e0602c669e4873954a1e60d8ef922e236af224ae17c9136acc60922e0b519371d4d63d8d8b15a25dc932d5c652f756ac067b7009015ab0572cab8cae786ede33c1e9916a94a72326231a0cd357b0e3c92ac1ec765c578d5f740a95e4e04df3d78139c536351be6eb18a62c92020a5d5156bd4f0eeb45c6a38593a1cd32ae4e164765e57434513e2d9ea096b6a539181385508d091e5685c24ebaad0d4236354a1619f2d12a6595d960cf92c94bcc9be643570d123ce4b8f828e1616863c3593e035027618bd4c9e170705e15449c09c967ce73eb84d580d11a93c505b273a7ae541eaeaf4afd5ab119580e73d7be4066a020e833586498ad9bd3112739ebc002834ae1149d350e75ca0f07234cba80dd40e836ae16af43ec59715928372552e0325eca578364ed599e15f3030638dd4c954038ac898d3 (by decide +kernel))
    (s 97 (s 118 (k 7 8 15 0x2556f613365aa452c794dd1bde22c60e9dcbbde09cd86277a66452341a253bc0dee4a6344ac9850498adee1ac9785bdc94d6c98937ac410c7692e169dd1449a205d974325e3e323ddb9d648e0c81830bbdc0f31b4e570b1853429f8e462a1dc570b7afc93efc97a60ed3f1237ad924715ea6c923832061923e17698f0d384a2a88663850af27f1b563b70f1180e14184344b91e8ef953d071c8c3255c01908d15102db2a74a765a164a996bc070dbee123c3c3c3578bd699b2eab15b2e2bb5c37c12ccb31a295571d26c6a34407858d788b7a4896aa3bbb7fe334cd43be8566aa65c57458399d564f64e33a7083c38542ee3f55480e32834aecaab8717aec7e3a37af7365d8e2b (by decide +kernel))
    (k 7 9 16 0x35da25e7b6f7f03c727b0caca24c1c3c4ec972dc982de2d3aad56634156814e868cdf2931e17232ad3699eaf4498d4ae872742d147698282d567352fa1bede3827c2150df9c8d13ae3347464648bc2c06880de2f0a0e640b61b8538e838cd66cee7c334c873c4a688dc9b241cef550cd0f8993108e468f5e64a3a1c671da6c9119aa3a4e4e7588527985f53e4a1d88461364a1d2f64b56e51929a97a65ab41ed3acdd3ac88e078be709af10c598c076b44bc37a3c9d0ef933d88468590c148f6f9cab2479bf0b7becf19818d87acc62a273ae7b4cf62559a2a6ca83aaccee4d92f5c4e848b92ae17630669951b248e610e08f764c1d0ec962c86d58ac110190ae1623018d78991527bb2bd70a70d140ab2e392ca695ea3d5102c19d8d15145699e1fb4e68a24e8e43953bcc90228504b880b1dbc457e22a2391a244b894694d0bb2f148f2af8ac5c2c2d5f2b9609548d070a57d64eb552bd0ba0ecb8afcae1a98fdcb9ee2cb3a769652a7c972a5da62a24c112f23453ad078bd7202415123d78a578b56c594d73f950be521f2a0ecbaadf30b52b98929401d6036f824f5d8fc5e94a85e6b04f0c86336fb8968debf5b2e73578f7ac81c86e5d8e2b (by decide +kernel)))
    (s 95 (k 7 9 13 0x4d520b010e60c53934322c0e637c18d11a1c16af7500b6dba9301b0d5400d6c78a51307a18a46b25f5d1d64eb4f65d674fd4757583301695bdc84e7953ee45224c8b62d8763c4d1c6808ea05c0f3ca970240ccbb38702e65434c8d6a3959aecc3ca2a33024d71931ab014399ec5e5fa642f3c9462943f2a81a6add446e4a4c064bd79962c73004a0792c9767f4a9ecb454f83026d35781903bd3526c321a29aa0de69550c697247ae487271593d0c098a514a21e29d710e335160a48bb2d173a266f806565d0f92db5c749b18d6a344c02a05ac41da6401be5e96c584d149529309ba7a775190e151297a2487ca143a5670ae4d79a891ca91f953be9723cd32563c26a7750ac21a57ca47aa547e36ac06a5e4159c92bd883bc6487e59aa8deb0daa74bf17c623018d3 (by decide +kernel))
    (s 94 (s 119 (k 7 8 13 0x3295934080cd13a4037cbd00ddc682954ef913833d4aa43934d12094ee7cfc945560340ba936198f934b57a90c70a979cdf1925ab7180dc04aa4ca846035489f579e640287322df2959e66b9511fe3856acce1374f2491e0b1f89ab3270a2414dc7899ae67226a350587e3c0838ad36835cd095cac5f2314ce1ce570645a0854b95430b53ae60b024c5624e153f07c9aa733eea0d44bc94566391cae0dab755215550001b801aac1526c31190ce6f2da89392238d28d1257b81a066036afa00354773ecc97d91ac06f99aea96af97c67906e24ccea35c66a75ea907158d3 (by decide +kernel))
    (k 7 9 16 0xeb17b1ec4e469ce54f14996190c66b504b82782777248ec3ad967e71216991ae554e99e25bca9a706634d55ab9ad0a012466b707d5cd6498ad0890d33c3bca234d335cd043126aa6af963916422b153efa0d62bd27234c8d72049a1bf2e8448764ef2636a70a47b2f8301a34891a31ab7928136190c06d9f481b8d35e64a8817a191d3235a2fdd4ba381464761bab1c8f35b35da8c7622beae0739227a1005c6a56af73902522d3261eb8ac124012676a6834c07315c1b0c0b59a25a91afc3d48d71043048f578234cd6f8c130b52f7c98c8623348d74bc948f29abd8834dab1511ed30493ecae0a244f93982a2437a75cda9ea7484f73c6d22f53a953b8c4693d4f25c621a99289ee71ad17ca70f9a2e4cce84f95190c134a47aaa0bcc320404d1e4b1a3e72993c694634cd6d2d56f9704236916c38ae466b4d46bbd669b3b0c5488d234d2b35be321b9dca8a42a11873349a58f159a58e23048d4538e540bc28851f0458e8590c55ab99296931b2acd48a3949a5eb956ae8634f06030493e3e481d808cb6b5e089fc9e1d560b6303a65c35f15ed3353c8134cbd6200e99abfbdf15de5131b0c3982b6615e605e3443202afe04badaac5012bf7a4c32076114e4ef3a5bede22bf4fcae78afb9b640eade72ade8e19026c0f9864afd19262b7e7a9bcb5e037c88c6b91a265c36873e5bcb56c0a6a10d0d62b4af099249297bd38488807009f562a3dfbc828f6e29b6d8bd81935af0683 (by decide +kernel)))
    (k 7 9 15 0x10a8a042d720340f2a6b9e3ce64bc191eb903d73c354890680f54f16a961ce64f7598d0715d2a77e243a2d1eef708a858d28e734b4abce06ea57dde2702d1bbc0f32dd6e1cd749ca99c6f4674ba59130660a09176a64abdcf845c39a2be579c2d1e6b9f3512311b15e828c180e1b61924ea919b34cc88999f164e4471c5711a8a3b489c336ca0ccfca45dc674d14cee1468a67d4911841dd7158d384524340f067679574911d9d32081c4699bac176828578803c14140b9232ecb05b3cafb4c8d101a0d0ba4d55d524c8536cf4ee5555d0d15015e858678eaddebaf7a4c9603e689102894e474956e07a66cf819922ed68bd5d5e79a59aaf7908a57ed78bf5d0df26789df267d9685a8d526354627d4c801bc301a65a0c956a486b277021db03c180f52d5c383b5c08dbbc8bc1aedb5bac188d114b571261cb1aa68e9dd1ae40518650bb2d8643a4f0202b67d5f43a491caf42cc6d5e2b75850c6d0ed285dcdfbcfba5089c8e92a92389335b3c79d26c78a65b5c2d9fa5d24afdbc5367d5ff5d0c56d3d5d276be80b7cd9e65a16a3a4d253981492379595b674946645f2a70fbd27cbe5518b334d9f610b860cd1223e600f705c2fe2b8d5f27c05016ab4b22621a9ca8b1e92a3ff25166f42661491c282d3270fb2a7a043c180c69813 (by decide +kernel))))))))))))))
    (s 106 (s 113 (s 102 (k 7 7 13 0x4ab7a13f31400e3356210a74593a2d0f4663948805c635a3c1163e8ff304c9be173ab022ad146b77c3d74663fcbb716ff9938f04bfcf0c06e5a3a709ac79021c1ad0d460a1b5cfea75bb4e8a8cc76be77209b3788c0683ccc244b41566964e568426a3b2fd555d98507bc2e5c2e1078df75027e3a3b2e2b556a821019f05c6233b0c73e734d1f2bb2d4b (by decide +kernel))
    (k 7 9 16 0x6ca8abc882356bc0538d6090a63a970c9f8b159a5f26384ea4b52fd46b71ead37a504eb552278c1264913f480b858f8372f13044a638494c6b4c173d1499cab945609175ae07aac79a307953af3029382526c97a371a0c9307a2d0c1245c7bd1e55c6a3d573c08d21465928f734d1c69cb2265588d60e355cb955522f07b96838aecb2c9e5cba4c970196f9e0ba4a9f27fa707d59aa9fb587e5f2ec1cfe180de0e7f8c0b15c6164c7c36f2c853bce966592c9c41041813858e2740099721c20ad3460647d2d575554c6d95a6aa6781a0fc649048b88db2056a2701d8cd2b4a744e975a3190d4b62c1002a21068a372278adee311a2351ba8cd402244d183b81ac87a59ac3caecc5982c70e649702941a8fc74b6092694676bcbe3166a3d04bd78ad02c8843b2f0bbcde4064bc106648a74cb214c2c56fd2bcf5e0111513f731220c29c7381da8139819ebc5337981e76239f12a9025a3b9597859568a45af9098c8e9933d4bdac172d3da857bcbd7c3b5558accb6532f797ad95962bd1f8c4be514d87104ed4ce25da9c88facf123c17862df14f58ad9d0984de2b18e16231af2be573dd4874a2360989c06c2208675ba91f870385d58875b8c17a853d5430480d153bede08968a55a2671db030190d181d7824cb1adf3d79d1945795d64cf0a63d66560b95c1b8df23df542ba2a132ac92c5c2bb18225c1f2e99567558ad6278086a5973 (by decide +kernel)))
    (s 119 (s 100 (k 7 7 10 0xbca242398a8376027467742a0183a405643b9061a73658ad73033add449cf15b57e02186dc3dd6f97245abc877495b2d1f03e19289e155912eddf6f61e24952fa180ac8973190f53596bcc6c01267ac90c4bd65aba180bad4b (by decide +kernel))
    (s 99 (k 7 7 11 0x2f3798e67362919dd76614e7a093033af112f47c179c6877943b9695be68eca6381f0f734dc2fac881e05e34c538c1ee5ee42b0592e4a101746dcf18a62b744d7438aecb5c81c291b6e845385fe58e44eb582dba0600a48832ec40ae87ab897e6602f6480dcb29a1b406734cb85759020ab2c5275c04139715f13 (by decide +kernel))
    (s 95 (k 7 7 11 0xb962e7dfef5c8d70a73431724c0cebe54a8087539ad4bc0f8a8d19a24a37b2a93067c91bc0643d2ed3ca7dde8a31ce2add2ba53eef451a33e553a5059da91e4bed55b9d08d15bf030c39f8dd44fca8fd74375a0e58b4772218330ab2c322753f64ebc01573c6b067d9eced6ea476bc6b01c660f300b6868da7c7e5dcbf4f84a60c54fba516b61f13 (by decide +kernel))
    (k 7 9 19 0x2f26782bd703e53dbdf38dc86b53f1a64c4b6cf0121ac8680d4af55a4d35addc948f703da1245127668b5590ec144f3260a35a2edeab7921dd6fdd629eb440625828d775bd26591daa79560bc4358e76b04aaa886eb3428c3685276e8e8625de44f2c95e43badf90d13c28031a15dfa789f2071a12cb2070a6493aef35bf13f47a4ebf6592c82ed6eb5b569a90537a60b54e29538b3f4f10730da2752d6bbcde76bb58a0a665de54e1507ced53d0dd54f14f586d73c06aad90ae927c8aeaf659bee4924dbede9b364a4bcc08c99d37cbd5e40655bcd53b2856358971ce57c9499202b9f837a78c3714a8529ad14095ad7e9c2eb465d2b9f154ab5d2f16cacb1dc3965e0c4b467ca7dd4f79bca574af5d468cf550f17897cb25c4ea5e96fb58ef5f0e4a17bab0e2bc5e3cc7b99bf4698e84227a53062304c5f0792c10564a23b2c8689fd234f4e9529a34b837bdd66f310589609d2dcbe274b1c15baf954f6a87011425f24af00214f6a25e4030018c87a582476e85015daf14df54c3048d6d9338303d54ac474a27e971fc98ad07e30c89e152bc5596efb5897d30df297f24abe4a801b66539cd46b528f72c33188f92a5e66f525eb4a30ce977ca56b46321dada90ed4850c4be0bad4bacc5e0901ee6cbda589857b9b2ec461c1fab299ac9413b5c7ae56b61b646b1274ad598c112fdd7c3364c47a95389c87c4d8b (by decide +kernel)))))
    (s 122 (s 112 (k 7 7 13 0x271b864d215f0d542fc4eb056cd37592d873582b1db2c7d1bf3a554df7d2f2f452ea89ef98930d46a941aa4de4ee5e247bd0d5540571582d1a05aa71382d21e80664ba0324361e163912eabe3acca6399d364e32f9b5aa896ca35e569b5cf65d3d8c1b829dfa02b15b47fbf445745ca5efd5a3f46178e7339983d89e8e95ebea85e25f8d86cfb (by decide +kernel))
    (k 7 9 18 0x593bcb2849261a29378049bee25e8c738adf4b4af5e274d09f9639454278c97a3c50beaa092d86a335938502a1712e3ca506f2334a9ef5f961495439968cab0573c0f1ceab9675990ad92e51cc16e5a0e2b3545427eb258d3c4fb8abdec3862ac7ebe557849eae0b5ca9f99e181783250573fcb35aa785361e3026494bc92270cb97c5b9957ca15daa23cd19e24af15a23166a3f57a72ca9f3439d313d1a24534379b076583b173ac568160cf14e82bb54230c8785e225f0af20585d5b240f3a45d27d43cc13a755ac5f0b04aacdf8a15f8655824e8ebaaa1e0b8afc6e58aa94d56429d5059e40b55b5f9974aabc0ab41a13caf321df87ae8c1baae15370ac168e67b2f1f282907a755c2cabacdae33f4f63752bdc22d0c17405634f570ec70503c3283fae1267caf00ca17cad07a38ae8bf5d3a92a956aba54515aed0cf5eb44335c48b73c8acb25915ba32ad55578bd2a28acd3d7ad10fd9cd6591cb9ecb64de9a32c95789ea83995a9d643653bc76996aa57a0e2bbe6ca14c34ea4e9d3c56834320ddcb21a9364b252bebf57a99265a5faad763cd56aad43e16b5a2e2e852e65aecc81b5922cf420d09a8cd28a84e8ec9ebdc62b5af702b556d76141e6158d33670984f978acbe3cbc29b2c9e0f4b60b41a384c27cbc7eb5cb1793ae72907a3a18d62997f3bdfa02b1ce3f7e8e57c75983c428c80e64fb1b0f15ef752bceb8e5eb0a7aaa7f3b0fe93275a96cfb (by decide +kernel)))
    (s 125 (s 112 (k 7 8 14 0x1d586b930d267e41378b031332d1822967df5995ae670da2ce193391eaa9d526326eddf72d412f20e9f97b907f99af1cc48c1265ceb8da6782dcb05b830dad7b9e2b366b34c6a5e424f0543e214d0d571c56037efda2cad6941cedf3b7e8f989783bcfd1d4f9de44bbcfd036f9711f3627aaddc126f238a367a362d5408738314c5f65d8b3db3786d6ad8f31a4dde065c9058054f118c56baa8cc009a6d9d5c1a53d5a3f102d83f06fcc47aaf493d37021ce0ca6e298c46e5de410e6ab84d6137aa493cd7e635236cc833a2bd675a0fc62b7d45b93301b43c4c68b70e08dcb61b4373bdfc397992674bb5e306f4e954e2af4cc91e467cd6ba58cad74ac344641cbc094c951b822cd26c22cd29d546230c8b762c53a3879bb2ad38382d5afac866cf0b (by decide +kernel))
    (s 102 (k 7 9 17 0x41a97b9cd68e83f539a65d0915ef9f0cca9372c56baa575ee309a8351a8d32e77fa9964ddbbd8d5493333d01d1d359b2412f549bfd66399a0f568b9e937ab81a2e79973ac14a04466590cd7172e2bbcc9c439e27b3e15aeae107b39ac1227d5d1ea89c07157ced508e35506a3d59a659ad1a8d86f0788cb277b2c1615aa9de7426e3967fd53f526eb425c8cc7e3068e0c9faa0667af33c160c9e0907a3c52f5a0cda89f2331f8d8b51be713865698b14fd28c942926f84bc468cd86a861be74bd418d940e6056da81fc695daa8c476aa7ccc9e818d8b167ea4ddbbc0d1f64c6df6903f37ecad3819cd53a93eb21e168bc9ebdc6ab64f24f241b2c9e0b92e015cbc1b28b74ae2951e1603c62b64babafb39af8553b1a7dd46a9d32b2f57634c9a0ccb46a953daa574ac60a4ea3167ea83478598e8b29a67d53a1192d160b64fd7da9d643fbc552febd123b978386113a8d944e8cc111ea672501d162cd956bc1ed4effac8785973 (by decide +kernel))
    (k 7 9 15 0x54bba3d7977fac558a86805c800e745e0d322a2c538ad291ed2980ed2c7a0f0b0449478abf18be02e7f95aa201ba2888313c2d33a78486c5d56cf354590d62eb923b171185e02e7033ac1bbe8f752e689ccb9e6440b9ae504d7c449d16958a977850f0dd745c0f87ab3364907b4c79280d43ad708ae8bd53a2e7995bc8f6b2bb4b425da90d8b844f5bfd4cbb978903cd129c3089725d17e974f0c8173c1ea86507eb25628bd1caaac0d135499bf992d79c16cac5d5655464307d58122507d9150af6b1556e8128154c925ae26b1773cb875e16e39576e77cde5340b55764ab3ee6f255aec340e95c8eabe4b657905810246806c592e70cf42e93412cff3acc6935fbb0d5e00c2cc41e844af552f0dab5ea99e84e0623d58af85fd402d70c3a4d68c74ab78120e3950899ad86af382dd44f63c06eab79d725b8f730477c9e9b82d37938242b02f535da10502cea99c9cd66faa05783c514cdf54cc34d8380c46e5b2bdf04cb04636554c178254b966326e4b3786d82ee4635ae54cfc5ad304d5186c9e4b9a7a49b8ad93a260b7a6fcd8683b7c354c476ac5e1688d695d2a5e0715a9788e560b29b2729a2372e06cb89ff6f6a6344d5f0525b8d07e37c887047c3a25a825c38048f5e05830702e7ab81a362c720467dae48f872e76aea9451dadc67efeb25b8d156fe213f16a8455331f8d4b (by decide +kernel))))
    (s 128 (k 7 9 13 0x5e245fea6dc8feb159733521a07a0e181335f5aaf45a26dc6ae896824eb8acb9e0c14af0cdf730c5c8759128ae120b430aba71babc5c2baa7ab07e2f59ebd06af13cae2ba2dc6bd771a1555e8b67d8a6e7f40ce0b8a3e560952a4cf458568997219af1732e8435f5e2e65d0914e41d38acd9e8f94c05ea90a82dc6aa7cb35f6fc40481614c13edf474371a178274c6bc5a53418e0eb751c833e260b6b8912ceb352bd07c43a66b37870f215ce9c7104bc74705c57ea279e64fe78130532ee15334634b018ed053adc689fa30acf34a15dbbe33c48bfa973e97b3c7884ddc6339ad13c38aea9f8c96e9c1a1c9c52f7bb7a2c4a5728b374873ee7c9a180c1d39b70aff38a57978b7472828398d70c1cefd2bacf2799195e05cc6f669ba0ecb57ba4ad19da459f64c07301aaf80aea9fe46f71b97d1c6a460d2e734496926e0677c2496ad7527c4c1992d5225096e57072a01fa97762f4a77803661590f0b (by decide +kernel))
    (k 7 9 15 0x226805225542b1ca0ea9b8dbaff2a77384d0250aa20c96d5761ae7360f335f390d36655acd2e1b7a2c0634db26dd5397d0c19a51e6df8815baa9cdbe50272fa1f2e5e8b57a5ed9abcc7c43660cc87091a6a967ff170bea9b8d4586fe5438b2b71a0d57408e6cd4b71b37aae33859f18ed479edc94c056a58294a507ee6a9b815b8b94a4630ac6992c9e083839d57ad86a5ee393c4e47e5f266fe498e4f0414c72758257d093a86cf170af46831c99c69637280557634058d0aea98d7e344c1dc2acdf274db21c6e53d6a3a1b8d16e1c76e94e95180d54db856e35125c44a8e8ee373b833fc997ae426af91c1ca807ccf72020990ff23cfc81d2b25a07f5066562cc176ff903a561cc14cad7cde0807218d6e35dbaa6c9e12b03a1fb2978b2521cc0e3592d0aea9fe72f65a1435e334b8c69e1623 (by decide +kernel)))))))
    (s 112 (s 103 (k 7 9 16 0x5c854266fa29385f54d56ab85fea85b0df5a1a0f7355e4fc5eb43bafc7f925aa5a4dea36e5df062a6dc6f06f0b15e0866c9c8faa615e8f738dd1b897c0443921aa5d57118e507e372c12ca25f4fe1970654d1572d7aa60b61ad50a8d868339a6db43225ba85f54df9ba89e0c9ea98f3f1d67ef2e6236c9371a2ef59105dfeb19baad798655a2a533466ca0ab5952d772e5e3361a8a54420d68cc4988d539be5ad71313d1d8e55aacea730cbf7b2d537af4f890ee8b5ef4758e44fc1f8d06ca191cb962b832a74ae78e4f698dcb54e847f5a3832e7aa734199ed0adbba2882e5c733a7aab7eab97f592c1e606bd19b361e6508694fea3595ba69429c9c13e77add643d564a9ead6646735eba2febacb77d57a26eb7eac8e2dcbeb2583c6b851641626c745e8c2ba5c385e0b7efa184d7583d6b45d60b627a359b47e215a3d285783a5a50adb363d195309bc58012adc7bd0e970eeb05a00ac12095664c11f8d87658edd283fd7e44b8660b84fba160d861960436ce8064f050712f1fafab0ca6d5eb432e77589c32642723865efdc977121d08eeb3cf1e3962e645cd87638485ef7ae5d6862344f2a31cda873c0f5b0d060956f59f22562bace5223ccd1c56b9e668e7cf282b54937464f03ace1feb42c73e713f487bcab17d282d8765fe6cf09ca210412d9615ca6cf42c69d13 (by decide +kernel))
    (s 115 (k 7 8 12 0x968df61739993bf02b1c9052ed42fa2cb217adf959ed010a0e1c6f758ed42f2bc62b942af7a92ef0670be782b5e043f65288aeb01ae5bbea6efb2eb58ae0d4bc2c461b7ce97a1c4e071489c0ea58cd13fc22bde3585e56a913c2a0c2f05ca43c578545b9739e3e28d5af15dca96230541e0f55bbc535e81cf9911e8c1365dafd57e210011d2b5e071083f1c20a0d558b26e8aae375532e49068c1f8dd98c5ad70c1c54cac6ab893065a24cf1a0dcb15356bd8b2cd9711aaa0f0785c6454fb9cd2668cdecc30b58ae0f0b366c3 (by decide +kernel))
    (s 101 (s 102 (k 7 7 11 0x21b8b5dfca8f22d76d1e4788c168f03aa54e150e550deb9c917e13d5c9606aaa28056853588d064b090be6b84916eb47418240e84a7c284d0c4643b551854781f5384a00eaa15bd64b2726fc5695ae8f03c28b28f42e0b1a62be5ababe5e25abc12d7a315155ac56878582dace6f9f962ad5e0ac98e56fdaf06c3 (by decide +kernel))
    (s 118 (k 7 8 15 0x2ad97e55284e0f555085c46e305d08ab35258d924ddbbb25eaea06094ef0036a538aff9b1b5f696ef058f3b56bf8f8a37c48b392e8bfc826ef2e653ce024bbb567964c1d19b2459a131180d36b57c10b6013978cef29aa76bf395a1384e72132742623dcc26296329ee739d9615fe47bd12d7427e48691653ce628b10988e14ebd8caf9cb5a3d69d9685aab9c95280305dbe882b857014f35ce1474cd428b9cd3a4a37d0e9018ad753a65c71ba4e85c0ad59ba971499aba40785913 (by decide +kernel))
    (k 7 9 17 0x34fe47bb8f54b8e722623685d6497043b5a045c8bfcaa4b994e183d1213ec937a2a1a3745a3d14b98b3fc93742ff96afca1364d0d2bfca1751ea977fce162cc32259ed83e8d870ad48446ed983e8d92ddc12addc8fcd450ff3fc3da85e0bc184c37514973f513f29e7193a7a305884c0775fae094f1e3913cb9dae0c4b7f9da093d227e0d59ba51be85269b60691d197d97480d1b8b30b226a9c23afb5f4193ae2465927af124a2e7e96bc190c47f95ae43509880c9909c86197bd920764d0c4775d6708574bf295e2d66b170e7a53b8528f817361d8dd2c921440384c9e8a124364c9cf3b78910c334580d322b636b84ebca0adeb04e5ea1d4862a2aa3c3dd6689485c6f85dd60325a0158aaa6876b8723a8d0b11aa8855648011b56c9f2d4885ad1c1a8ed439834eebb7856f5b0d062a276cd8eb3f7a34582d1e05a34563f05ce6e9d608627031db2784c9ccb84f1e25f8e87b9b194dce7345a2748164a27f8e878a69c190c2b01ac5e0e941533d33c3d2c722dc8497aa9780d32e4b16ab12b87459e49923607b5e342eb2658b5e421bf968ad6ab27ea89fe3e2c73078a88f062ab4c41c897243913fc62b85d0d8629a252eb5c12a3a38a83750230cbf1405644ecb (by decide +kernel))))
    (s 119 (k 7 9 17 0xbcad41e791bd4ec7557190bcbb1418dab4dab7c541e1c22c86857bced5cfef35bb90f58e74634c33804ea7548566ad78643be670623619e63bc1c48869f7fae2b0436b56b911ade885fa961f16795a32ed7f88ad13ef8312dcd3356bd72073ca774a357e2bb8e7f824f3323bc9d14500e645bad025066eb7780c2a1aeed91262b836188d599e76f19bb7fd50f01e7ea2b5267b58ee032c77041ab0cd775cff049864399161b752dccf37445fdec8b5f11240101551e0c52a08070d66fc1d0c46a5aa80d52f4bd32c9f7d0b5a518693496865960e5daede0732e173fc64aa7bd217db04cb364d6b4a60c470b77a3e4fca8f80b31dc68fbfa7cb95a342cf2d1ad74a94ed74b62dd44e0b686291a06765a2c5e7e053baedeea3580c69e16cb4944981065c89402131c8654600cb119a83aae36af52e722dd6c385adf4046c59ed06fab47b5f29ad9594e9bf30af5755cbac9a40ba1c5765b240e8a15a28e64b458ba180dc532e155ba902f62fcb1cf91eb42265e6982b1f24accc96b550db34cd682b3f4c9fc1499945634e8b3da670609c6ca25c53abe574c752c06b1de98932a9e54f070d1ccb99c136bc324a96e362dab05a67e4f2419b9e670ac868e5f9b285e7b4e80ccc6c3d4e26efe65842cd398915bf7b1096d72dc567ab69b99784fcd4639044b69a9467a2c0623d50014690bc008ef31dc05e6f2ecc598938c69973 (by decide +kernel))
    (s 122 (k 7 7 12 0x332f5ed74f671ad1209913f660e4327dd2bd34c93712f006b460cd1557e8ca496b448f4355218361aaa771da17e9f0849b242a2bc63b78f6c857143b476f8f0a399d3c5ef3bc16d1f0bdaef37972ef785e75e812f1217b9e35e57d9e39de8ab7b959f468e9cca4b0b06f899fc0ef15bc704c96c4fad96171363127a30af193d2f05427f7e88ae8b (by decide +kernel))
    (s 125 (s 102 (k 7 9 15 0xbca9f1519d2b9fc321b270a73c4173d56aa38ab9643416a739e04cc56c7ee0124de0ba1b16735fba9d964ff35c353ace976a4175976e3926ee4959d62cc3686d4ac36b561b5af7186d0a72f865cfeb85c88220b679c3522e78309b1c65707dce9eb89a0dd49e24163bbd7967459f3d499d375aede7b314bc0cd4d78efcc52e7518e4fb9d18c6bd9a39bae0c7ac9bb77bcf91d603a7ab818b9940ef9de6dbd6d266dddd4549b8265e39e06d524dccb952999d3d5818d053658a3532ef459a65de8fcd94fb8d71cc16b1312c36f1c9bc9f556b064e0c16e5fd7a3f481ed2b7aa5fb802e6a3a5567a5c9a9119be3bbf05365f1380d2bc4a688d468cd53078c8d76914e2c78d6a326dfe7f2ec62c6f8e6b34ce4b2744c9eaef14ef4cb9fd62cce6ee656b8c99b7745819aaad83dc28cc0d7a305bb7e24029207d9fac8689f74499b77f5b897a7b592bb7d02a4db45dbaa833c270339aa3eb52f0b (by decide +kernel))
    (k 7 9 15 0x2afc1a2a0e5fbb3716fc0813349a2cf20e499c9c124de0ba1964fb857166b3982c32e1abcd1f780d5aa507158ab5e0b6724dfd27c56625daa53510f72a3147ba173921a9623454fd429af5134fbed28c4be083c1f671be083dc5a8b12ad78b2cbf3319cd2aef35b2a598f55c6d5dac8d727d133520aa9623351083d1badc1079ed26ea46375b2ea98231b560f1f8356c9cd305ce7064cf55424d0e60b70e25ab30cff1b21ce738352c46d9062b0ee09379259afcc6a47a913d73c3c1a0fc64a1dcb23cf4664956b4a10d556fa6f820f21a597e663702a036ebc16b78ae0dab62f33eb0c0fe899ca5bba9efc2143ccf32c90c1ccb59bb50c0fc6e5e66c8aafddcb8032e10609966c9b16b5c4d0e29665e9aac12c8b5a53062321ad58433e569010648a8de4b5ac5715560e232ce137da6039996e5d8c069910d9bc0689fc74a65b964a93447a0191a23f1aad062e190aae5aa936f0865933552511a319aae103865c942d7ae446c5ad7190efa30683c2c14cf80d4c0b73552f0b651e70357ee3dd4bc386d2a6049a7b54f31e645ba938f0b62dab6ca379ce37dbe00b321b590e7f582d0ef83cca9c952865cced2edd8f85db873d4a8e09c294321e78588c724a232583c2f62e0b43b88feb65aedc4b99e0b43bda43bbb315af45188f0bb1973 (by decide +kernel)))
    (k 7 9 15 0x2ab5ec7c2c7e836762520723d8fbad33a14b5536ee7b0a71bfd46f25aea05fe469298f359bb434c592da3929332e5160335c39a973d0a58d325a4b606e9b034ee896bf784a8e1234c2b15dcdd6d9cacd8a5966469379182dd27afcf8543c6817853d18e57e3fcc2b7385b2fe20777aa5eb3305c8634067a480d32ba1c2baf7359bb4dde05128dd60e433c931d76b857521c0c16977a2eeb7491e4a4ce124cda54c0fcbc16981479731a603c4805532f0ddec79b099ed37325b4c251553bb77a5f36acc0adbbdc5935ae5234bbec377157ac97eba1ae4860d4bc2c474b67418b17e2426991232e944bb10a9aa50fe3f57ef15a28b2e7e548b28f565df07a9b2f99e97137df72a4e2b8a7434c6e77335ef26332ffcc49d2c262b91f64cbb30eb19b833a60a9f05e8cd98a7bb89e880fd98383744d9070190c54db83715406ccac6bdc893728cc08cfb3da4176fa314b30866ccc68305fc65ef5830572fa1e276f0436f73b1030188d4bc2dcb (by decide +kernel))))))))
    (s 113 (s 104 (k 7 8 13 0x10a4745a8b4ebb3a170a4765b1e978903b51111d4b75d5d6e8343c12079269ba8319a89f25a1e2bf1c2a9e8455cd54e093722cd76f222110c33b7b9cd76ff192a1715a0db6a9d0ec70ca1f12a10eb5e938c95c986decbf592cb186dff57bb45aa7225e685d8c0990d438cd064906858cdc4c92142b5c95c685a5a0c86d9d3ec744c0690e18b1c06a1d8f63202a75c144690f6b5a60b7781d1260f680c8703d2fd2b5e001e2af2f7e0d4a63a5b0cc7e319bac0a7a58647e2c158c76cb106858aae4468280daf2221bd62ac33499ea9aa59a96c5b66984922cce6be4e5c3d3ca859226399fc78923d0e59ae286199fd247b1c9247a0c078cb73cc1ec0936cc8be08b54b42d8b2533f9c150317159b3 (by decide +kernel))
    (s 102 (k 7 9 15 0x6acb70cf89601eab05b0c1740d629d389f57c68333a2599664b2dc46de8c0d068c1c16ed6c301aedb3d946b14d1ca9cf6532ee28e83d5e3dc8af103598c15cf0581b408968301e565913c1f2f45a83c70a24ca15e5854d16c9ca9cff1d2e570a245404cb766e84f1b6648278d657358166a8b4799af291714e174fd1a272a74b95cd73cf972fe18ed939a699f02245b8bace493b69b896cacbacd81168b54bf182de67115e8b44b1acacc66996f6a833c8f7300d1dcbfa7cbb6645e3c32491e621307f480c46a5b1685a0d63c56c10f0466913b8d8e35aae71be17af0532dcb2ad1515435620b305b1c960f1035e642f3bd113c93c35232dcb31b4dabda8409fc1a693759b85c1d863973d4b01a2fdf2811e09c944e2df2979c656bd93ab818ad2cf1ee7b2fd3456b5e60f5705d6d13937838900cb307da44f76ea0460825424ea8439665a165cf36d8ff96abf56ad55eb34b5e038cf5e6902d0b349a499c1f68144b61fe6333781675f9858b32e8a14e9786d5a2a6d8ae4dbd4993f198f52092efd7824060e503e302e464a29267e44b766290a63cf144b973c1560a77e8dc7cb4df8e2914933122a31c27409965cdcb07cf95299bccb3553825873903ccfe3ca919a98e1a394c37e207ce4cc698b41aad1c56a1dc78e3358173cb2e2b (by decide +kernel))
    (s 101 (k 7 8 13 0x31538a50e2cd1681c6969a7865c60a178d7ad0ecbb1e329f496efd3f7f73519e4abf8949e47b95346645d24b7ea745a7454d16d9fe3167e99e18b01ccf3c342e15113db6a9c0113446bc4a1c0f88022ec2d3d2c170ad50f25ca92f05af06e34daa7438cd11a16234af7cc285e55835670b759be64e14ed4476590db299f4aa7884b01a0d532ae5e432547432becbb513c0229564354952162a550de738921f2b733cc33f2d686bcadd48eb981ba881a2238d13bcc84f0109562a2745b18d795c261215e06a088d30730d49e0b345a5fac1d82d4c86278544eb32252282ec685973 (by decide +kernel))
    (s 100 (k 7 9 16 0x1091eb9021d0021bb79976311ac5eedb1fe26b84760ecc8f63d124c3211d7241d9bed626354a670104c470a472aeb976ec72211c46758abb74a0108f2491eb7b17c38182a6dc045da88d5a2ac569d2d10c47ea25eb2d59258bc176371b2d5e472a7ab9f8386098b23cd307a5bd50582406648983fa8d2a7048665ed62b69e2e145579c1206d956e550582407cb75865ad7aaec81b4240b1716f05c79c5f59d6238572fb48ad689d74abdfcf34b1fab6b24a9d6b44eb82ed22798d13ecb64a491e62cc93b7bf3d592ccbb1a162b0b0b432bc022f7705a24cc09e858305c02109e3b4ab218a6b21dc4a0b649963588d9596ab23b29166920691adc84654cd209ae600a91452ad0b9512e2780f4e1e67802ac862bb7a2bb7457a625c572a8f568a119e0b444fc232c6bb1e56d34c9435c0f323b972dd6ca475cb5654e10a65baabc86b92a60ac723b9e0a47baf06459a492d798c111a676ae122c870b00449c247e0eeb62e327426e25ca25c726782e172d151b8e589b14138ca31c8cb0574f81a5c6acfc9ce5f2d7c28de0b2ac29da5a90795e84c97d4e99371cb1733ceb6b61d8d4b (by decide +kernel))
    (s 97 (k 7 9 16 0xc516f1d0e03558ad148ef7a2d9e871474e9689d141a1f95ce8a943d520354a1e830a63b70b5541a74ef22b35d496b2a3d6592c80e152218a95727f8122b0a7797bd940e2b15853d2e39c0f55cba913fde8b7b2c51530cc1164abe05813450f208953e0b2cc1c54ab603e67792cc1633579de4ab96409f563370ba23c8180e398367f0934a9af709b19c6e6029c73e2eb3670486aaa28e8ae5d978595699c6e8d043c518d16808a04cfb3b15330e7ca8a0d12892bec765a8d33a78b3c1e58b22d140ba777a227aa0e6455b2f2c0d94c603c69355d88ac870a17322389d1a3a289c960bbdc00abb18664fe5b190b2d13404fcb2ce121b16a5ed6694ee5353bd73b3a3599bec655f2d9d322301aa5e828200e8394c17519365cf41c80b950502e8f63b2d156f6533cab4513180c878f2d8f96cf2a05e2cbf26adf969325b29530a609a4cb15f2fc454c46858a95745ba229a5c743c501b650bb18ed32d02b7442867c483f54025c76f2bd605e27478ecb8acc6a1eeb6860d882d332479b3953eac76d5ec4103b70b98f0bcc66f5603e5b6fcae414c0b0cb9f49b3d1d89b289f4b32d4b0570d952eced9b2caf4c990108465374dc20c07cb6bc5bcd192eb48b96e4c76e9685cb312c1287c64421e5549acc1682c70cd16cf89910e72dcd92c5cc81486970cfcb64c1e8997674c99f8499c2bbda0d6b0715192a171933dbee72a0142ca7393a755aac1e55f174943f94e8d20a167332c1744d74982ec6f9839509c86e59e4831ef9729be08cac7aaf4838ac6b (by decide +kernel))
    (s 95 (k 7 8 13 0x2943d2f847143b916970b4af5d2a9c8987e30c85ec14b31e37429d2f971dafc7e95e1104f77a960362f1d3852df4a1de32b4dc6968a8ac7454674a678b3519299fa3b2c32c79d0f2079a44e033da179d32670c39b6ea8708eed39c8d53804686f4c3215ed78bf5a9763050e235032ddfe69b3142263e66b44496d9084c09992d6b7188dabca7dbc6bd2356711ac5ad315a87628563d698f2078a8793811c7a5a22350999437e572f94cfc592d4e04cd444df2ac5d28a4df24423940bb8d4783b2f149b9d71da892670311b0853de44ca639abda2512891dda732240f6b24cdf000889f5a9643 (by decide +kernel))
    (s 94 (k 7 9 14 0x5290f4ae7a8998ab30c193b1f8abb322d733422e6002e48623d526e3517bad21a0c46a5008d348fd4a0c46f916d0a694c0903e1828a9d326424911a03b01ce1e1c243daed6c4570448635d282ede03055be943bf1604b1c288d1278943911ab21ad3a5458e0a22eb019269609c28f38ac9335c49796ae948b98e17b3b4d580e1502321c0f4b1cd2917c5638d5abdfaac341dd3c5638d1256f24e8e2d06b4f1287551ae066305bc5e9d2c074ba7dd7b52523c88b35077cc26e97038afc79944ed7aab5a32cf32b5cbb5d8c26a0d13b78a429b7e960f8f15cbe280f2ed991799cca2d1afab3c8161cf1c5f980e1c229538a4e98a44bb0c8b411b73bf5e89d260635a1190d0b0cfa78bb3a65088729b084336ce74c9ba258e8dd6670dbc7d0b1e678f9242fab9ad143d124309a471526f7cd79a287f670f3902643eae07e9d275b665b51257cd7009bed797e902ff58160ab01a3d86be5982d791dd6afbadeb6c9a78f2addb7c52bdd4687209baf1693b3ba6b95ac4603a1b7789e1689f944f7580c73cad951daf2a770035b29bd4eeb1198c125bad738323c16add54e29517588c8644d4b (by decide +kernel))
    (k 7 8 13 0xc5cfe92bc387983cf265a8f8596d945790590dfbd1a1a2c31da55816793ced665a968a592caf32caf73a6495ef23cf0a40c99d27ce8a9e14f1578b5c9bf165592d9e67e2d9f0079e2e011ced1195e15152c29957b5d264fe91e633447f5a164a4b7bb563de0a07d24cb61ba91e22afe85ede5943fcf11aa79a9324e8585324a1f2726e15f4b9ca736b8196514729a2bd7b5a2a79814b57abd0b0a62378b2af1657202c8eab45460a07b0c140f52c89f590e9307e214857d2cab1f3e91330533e16cf1e72b67957cae705b2c87b58281e808e44fae2b (by decide +kernel)))))))))
    (s 104 (s 103 (k 7 8 13 0xb2471481c8fe01026391d4b848fe0554b6aca9fad1f0cdea7d13a787253902f4421e0e558e4012c742f56e894a5f82a645a2d45a744dbabe165baf1202a9c0cd24c1244a9e8b63cb10bb1c0d80779249204d16b77c4ad204331480c13ae9912d8744f4b3cc9f45f5659a164924ef372653270d570b93002d136b7e9c3a792409b33319244fd22481392fc68319bf7a2da27470a1c96647962943a90505345a152a83a26558ed1cc8a2657e33ce115dd3359a64ba1ca91685d668f2795033072a02643cca9c3344c2b123c61d8ecb (by decide +kernel))
    (s 115 (k 7 8 15 0x39b481d860b83a3c8ff573d8fa7b8c4e13e7d4c23304f002d86e709ae5d8e85d17632c99fcee78307d224a964385ef53e2f33c97a90dab7515b6ddd1288b5ce91250bb19535c8262f2c83704c16c39cc1ec7966e375869bf063c56a4e70593965ebbac85577996106acb2c7b51e31fab155234b0e0639164e579d37c0c782cd70f357cd5ecd699b0c0645de60876f14e7ab6182c1ef35df5bdc6d5ce78f05a1cb3b1b171942862bcf7b481e8fe1aa66f54cdef5b16c3e4b51149d0a535b45947f96399232dc516747f972361825dbb1c0f51acc24817e34500c7a2e2b31fac5fd922f2c18b099e8b628ad86e3f562c2f52a70a15c5064abc55e58b094b7ad9389c11454d864305a889d327167c02f04d2eae39add6ab7cc9cce45b0e599b3 (by decide +kernel))
    (s 121 (k 7 9 15 0x4ad9c38d921dad1efb931b1d0b1573f126720d5a96ca6992c12a2c70b6d2e445dab21d96cb4ceb992c18241264e7227816d94a3379c89f3932c0b31e2e299c4b92d060943cde07e2f0f113e4bb2fc65923b2fd03f7a9ed59536c8ab1dc60358e85d8c573249b3905ac93b5b8f14ce4b25f8d090659e553ce99671b8acf26b7ac2b82dfafb407a0fac068a486c314f10afd644ecb0262b5cf07fdf8b4dcc39c960f12e0d7633c0b42d8767e4917b4d8e6199e86b1e4b2563d8c96e96dd96c1c1a1913dac727ce4a64f9c1ff5a1683e4a13ef15b54e715b432268a8783795e14361d974580d2029e188d1543fde44566694ac53c44cb4896c304a1ccbd821a2505ad6f922fc3719cde54a6258aeb05b8ee9aad2f459a9588d3dac37182d249374adc1f38083f18287c5fa13e0b051206c6c342c17bfef52d8b859bb294d7ae724ff76f21860599df274492496d7aeab019266f24d566702c8789aa1e6f02c36b9f2419b4dd998242bb90642bbd68b346a836181663f1c3ace2c570410053939291c52470a6f5c20b8cd44bc35590c869a9f712d06c362d96ce7926391d261028786e39c99e01018d87459b3 (by decide +kernel))
    (s 124 (k 7 9 15 0x2d5d97aecfd78901b08192a32af24b37926a627a5a16268ec786d3c5e0226e4d444a5ea48bc931702b2e9207a6406c7dbc3285270aef479b206f0b67a16c32cad38b4889c0e7215e4f8851eb2cf1691132acc6e2d1d4767e2d9e858cdb252feb02679848b3cf2f739429fd2168335d6f2775a14f1fadab874f050a60bf5bd62935dbe000e540e45d86183b5c01e202697694bde8161a97b9d3d4912a798dc7280dabe54dba7c0df2e3ccab0d5eb044ba9d86a59168089b170817abf4f44bdec1c767253a83f29175380d2f976b81dc68309ab5a79248b91e235ab53864c6a5b162354bfabde2961a66788cc49a0d9202e8963936d1955f640bf5f3c02c56db60c83185b1954b66724c4ecbc2ed5cf6b6971a11171366f9239d090725850a8c12e49e3eabb3d53d5f940685ca6793f2a8c89a0f4b95a4d5f23c5f2e8602a744f324795b86d4ad46df70dab5ed3d61913faf9bc030f12b4e28aed9aae0e0df95c995eb0196d914993c931481cebcbf500e5b0f4b7c81e64a4bd4354458761fd387584973d49c37c59be0625800cc6ccca98a4521414c73438bebb50a7d3d6297bdc49c1a1b0d8bccab70da674af2685325910bcb23927ea478e4cba0d6b75acc30a286f5e25cb5da9792d1dc9eb650a765e2dd24bad6df0187859b3 (by decide +kernel))
    (s 127 (k 7 9 16 0x2eab8e5207b852ee876ba813ebf4a9f802a5ea896c3966335cf53e1a3e54a9ba61a3f87298aee97273c92f068349b895962cf16291ee038608a925b16c322c66c1faa89faebc83cea99a3374cf7d531a28172523f82c0e8bc67eb3c308cc49b29576cd160340981689ea6c937524118d8b63a2ae4ab92b1e8b02c166f8262e59d8c166f85d945c64f2278ade1cd6e3041449b97ab37eab16536cb7ab14c58335dbbd36f31b4580c8b94cde6763b9297aad933eab1f8ac7a2f49c735cb3367198a5ad0ae95290bc9bc1331ba7e94f99538b3129ae551bdd7dea78c9d7064615e2bac968dd52d4360b3a2705c0d01a2584c12c7d15100b966835ca1c0bf00581a55a8b1c940db395f4df822dfbe88a302d320df733dec7de04d328dc39c289c0e06e33781f25ace1429f8e76cab934be8fea45ba66f06e3cb1b0ecb (by decide +kernel))
    (k 7 9 16 0x8d02f4447e1cf2a454c5297e9e4902fe30c99d1bba54e2cdc6838506626af96e45d4b7385325ef961a8130c9b70ad06790622d52c8b9a8902691645c2b11a0409a6c0ad06d95aed913d4b8dbb7a9fd592d6cd5627a0d92dbcc6896a581737b241355f9d46cdfe7367058254f6c965bbcd6890cf16e3aafd219502591644d93b4db44b4bc5f3c13c5f8d927dd410df2d932355a7de866cd06c331828f25859e2ed3779134b24db7d2b4f929785e29c63b9c269f7639b352266ddd72147bcb385e3e54168db92d25adcc15e9f1273b5d2f1babd7d2f3dd6c3d49e48b19b94f5466d566ac5cced59e48b6e644f6b1dad587bd21c1717aeebc71bad870301a4487c4172bcb02bc9deb0a6bbaca6966ebabcb2d5ecd9270a4459132ac06c5a260ae81809657e719bda620906a361c0d010b1eb7811ef72bad132cef6a1f0b89c986b4f4fd56523d19190e7d90e3a48b3ac943b9d019a5b2d1fc361865ef72bae0619a2001c937c68f6efe592eab7343e34de0b0b65b45ad6e90e4644be2e33ab3483871bb1438dd8ad9917e90e604d864a87a240d618a8379c28b3cba2cf3c7d025026c5cb371a2713b99ac0b748373ad920dccb6502226998730cd1712c9347f0df28963b268757816899ad36c4d5668dd1681665be5cf750351d9763 (by decide +kernel)))))))
    (s 103 (s 116 (k 7 9 15 0x8481e5900c7c191f0a9d0f94d0d5cf8c0b9cdd79e735ce77699739939d78cc6234513b972ec7a2d0b4688a912a01fad110bcaf949204f294bb1d281e54680fe3556cd172bf4b5cd324995a980af9afc6b4d2995a904b5fd4a8063595b6d44f255d1342d072ac7d593c9ec722c46343d5a3ae5cbae6ab9bc472aacd3e5029e64b6eef368744d0655c268a4f81a559a78ee992e86210b749644f0781213e1ca7404e962725d8ecbd586f45e821f548ac2268765f28840358ad44d108b6891670340b548940d1ae8b2b42c69fac101e940eca27a16c3c712af8feab5c7925d988bc36398e9469e8f1001b509378168ab525e166663c74ea7060d3f1ce4eb8932a5293497af550fb291853a4e8cab04ebf169c6bcae738eaa1f35817399e6cad504bb4efb2d8b75da2dcef328a6c731ce469d166ce57163817e192719bd298e04f4b757bc0ec10e34f1e2ca55831546bcae1237aa4cfe729a134c745b0cd9d53 (by decide +kernel))
    (s 101 (k 7 9 15 0xab4af0ccde03e3f281e4bb1881f4fc72b21e3cb07b18d74b75faf2a0c69c268fa2125585639790e5347c40775c242f1a6f5fed8a49eab8994e8dc9aaa8cc789d3ec657f2a565e8415c250acfca831ac1bad53071be97923cca90b1a7059ad5c97380a3789b205d2f96d9a5f2d2b35a8b25fc86b81e97ea37a8d83dd667f58034fc7ca47d586fe4358d32be5ccc8c011ed22901850d62984c8d44242b1a68588f1c52bb9b0df8b15a6d361bf1257a5b6d0512d1655066339a88d603f1ba9f04ff7a16c314fdf090ade6e930db397a283c6053c756601e8386335894784856eb422b8edd115e0b41c965596dbae10956e07aa9f207472a759e3eb34392ec64914a84cb0c470993e8089186497b94a94e4655f270502be560fe4b772ac6b468ff58568586debd6b974f92ca84314d821091eecc03c2b549311819e40f2055a387fad0b757583e49c813850d634ecb (by decide +kernel))
    (s 122 (k 7 9 14 0x31f392dd3e3e3e2e972b1c92d6dbe7ae44f61f8e6b02f1c629e6572230a9ae79aad1f10af866963eac9c78c722d53f7e3a3a1e3f7e8a1aa4c30ae4b448e7072be33c81703d13458315a05e6f03f10270fc7e5cac1f979640be0e12ca05e6f02f80e64bf185354cacaaf35103d4b179282db34756f0419badb34756ef415b2e5683d19564b459eb95ba8f725b458ed2af3215a2707aa2c3f18adf39b39ac0bc5ca848f028aa29c266b9e6ca07fae56ea3ddd24581e74e941c531da57ae68735f0c7275f41961c9685964f205c0f849d02992853d7ab47b0d098e5b2270a2a63963d17f5cab1cd2bc81a30b589c1675a3b1c2704ae1f33d5cd6ea05f32a5c0e570e05e6432a5c9fa328eb218660f3a9c851d287ca50f0a7230274ab484f3f9ff5a14609c4b3736fa28b548951216aa35e56e90a49e53299adebfa03c2b94bde9983a24af3a6eaf58533a1cfd6a58d3 (by decide +kernel))
    (k 7 9 15 0x14a0de948eea470670335ac5c169962a6b68f9274315b4a54fcb09ac5cd6953e2f2b1c99c6f0c86646ead933d5799a1833219b3c4568cd9af75816aa8b0584d7bf45d6b905b6ccc90986723cfe2fa7ea37fa8dfa4e1aa3df75c93c7d46ba5a66090e6cccc6099e09cbd0b054f55939d037529a60893bac133c6b1a7e31c9f14f36512265cef36e15745cc96967cf2c85302745ea1400db8d024ef23a965cf060bea608e6cd3307362367bad14e8db90c198a9b70ad141b89fd59b9836647f5e3a1c66c8c2aa9e57a3f593d5713c28375aae27757bc0e839bc0b850fc31ca9166af2da54ea98e50663f1b96c35484ec35094ac6ca0af5c4395167b44e84e901973366b3454f9e28e60b52c54d9957b505319b759a4b55bd1dc87cd421745fa89dd36343c544bc89a21ab5cce8505d645b91ceb3665cfebfce297f0f324f943b7b5951276ae590f32e5f17cba2c8f84bb8afd2f784bbd167cff27588d0b95aa05f6ae7c910c8f150208d4bcc91d2febc790b965dcd9e0f1215461a878573eaba1d2be1a0d5ae0b4cb653db04e4b4c7924d9599a2a08af89d3f3e199d163875fe8866cf478e2e4f484fd489d05535c89e4b78b000d73a44df009e85e2e7d539bc0b751ee0723c734c759ad07c3048e47295a0e4b7c9574545bae080681e09b275fd3f587d74b02693a5bae499e43955e48d4ccc4689df040a29bc49df055db559a0a5a7aa39fa639e1c925683d5f3fd613c9d7a4c76ad724fd479a21a670916cccd998fc6c3 (by decide +kernel)))))
    (s 115 (s 116 (k 7 8 15 0xd6910b117866bb582c9f4bf3f541bfd7390ef8f0d864913f1c2f2495e801a25b59250337e1b9c76827830f4b24ead86387324897c10b04e802c4b001ce44fd2939244fc1a0fc6c582d05af58b7e1aa17e8c2b82d939d328deca7364615e8c4bd506f3991ce64e14f4bcafd46bfafae8c2b09a947bfd7cf066cbadc2b61b9c11622439aa5282f3af56afb0c342e3319b6e87c9fcb048d73ad94d42bd1e5745833dd88f207064e158d3c59bd52a96198e17485634c8b51ac40bfe873478cd0bc16e5614dd275c8c26ad0e42839060f72745c8d862ccc6c9ccec4c712e323b72be19b3 (by decide +kernel))
    (s 125 (k 7 9 14 0x18f1d152f8b1454468a25e0ac60a83d2f1e0543ef15f582e291f6bfac1a4d3389c1507e32cf1f8b9d0948fb8138a1592da456b43cd4524352f9287e1e0d32cc26f6ae3e099ebe0297a3850fd55bd2a6bd57ee3c75aae560f6ef14d5967dbb3046e3e481c43ab8e0907e362f193e3191665b7fb8b029e8c140999232819d689c58b1698a665b58f82d541925ad6e38cf648beca33b4873ec90f4b01a9799c4e034cf2483b48b70e317e3dc89e54c417d4e9c43735bd142193968afde0013b1a67af5bd8b8cbf31bcaf8c4857f6719c6735e0d4bc2e7247a30d4fba1e1b3a0b67c3f4c9f1943c39ce44b3501a8772f878365b39d6297b28b73ab3db781f0e56fad9c141bd6e3d1fa4eab36762c0e40471e1745c2c5ebb71e1d17195afacd78f47e0f1022cb538b513d06c58e599ea270a6e60904bb34a91f264f1598fc6e9114a09f31533857232da399398d6bb55211f07859b3 (by decide +kernel))
    (k 7 9 14 0xc512adc1726071a78a07ec856459ad9c9681069a512d1ae070a22d19da40fc9038d7f381335af7c9d0e35958b34cc25bb9e599b166a6be7f8f286987309b1940b5e5fa335a4b56bc00452e95c14d80a58e68b29a608050644f52f2b04e5e5936659f3f280b9ce949debcfb50ae2595964b324d986ccc7690ae25978d38496406c8debcb21aea070a12c2994d43852968d8bf1830b05c6843cbe5205cab1a84bb71aa5c0fc141eebec811d7374582643066b916071db80d25b64fc0d5d32df38d34acd69160325b0b1f045ae949680e476b830aed36215ee657582f7ae46b80d320dc169adbbec76ac01b73f2c569bb54de6132c564c1f1ad76b37c3778d3c1b4d1ae47157ac1bbe53e7a506980c09a978588c1449b4593389d5283f1f9e598afad326796d2a627e299cabd299d07e3caef287e382c540d13af14e34c828502c5683caf4f458aa9e47e1e12080f921df419c2b154ee05de82b14cbe979cce0352c470b098af3cc0681ebbeb7a5e67c22dc39e331a0e966facbdee4f2f00894501a9763c2dcb (by decide +kernel))))
    (s 116 (s 118 (k 7 9 16 0x4e4e92794c9c29ea837facf2073a7d1132da942340e97e97882489e178599e3a792c1dac4681d9bf0d1207d2dc76942e542f757bc072a836ce04a69113f1b16397cbd615f4525142b050a2160854733a76af7ed6395bd1648b475a8d33f462582bd1d0e78fd18d795e3475388d0af6b5700e48bc96b58e473833adcfebf485e283795320aecbb50bd0a498b2ba2e5275959de539449b6a13e8866f8948b7d125caef742b2953af8789193374f894c3394d148e498e46f33a5ee91a71ba50b84ce9782a172966f65b7399b496670cc668cdbe7090a74523f2d564b2953496be1727e4d4e5264d08a3074f27c16b59e555ce84d564b5584c9ec84bf1f1744d5239b3d46e9ca22e53a40712e92a784db722e32d4e1d28327215f9e727462f8a72434882ba2e470c2a3c40f84db322d53c37afcb059cc8c15eb21a55c2b1ce5614e941255c063342b8512a21acaceb74d268f06615f5aa68031526aa2868394d1ecbdcb854a9dce831ac133d049ec83275857a3a495fcaa02b0013494aff1d2e5739a2c59e2d966f0951dac16031a12c7397f0e960fa541e8e899b3 (by decide +kernel))
    (s 127 (k 7 8 13 0x152145db61d6cb619289febc5e2e5918285e0b230a78e1dcbbac15d7f5ca81ee75498db37789f05967aa6f0558eaa7cd605ae60baad136361b16d92a1a252a91d24af0bf544ea5ca5285bf02bcc68012e4614c172e3475e5709502c058839a2c970ef73bc52f5015e29417e51d78aa7c553eaa5280aeb9e28302959fd6093513c0f82aaf72a05b8958f9365b0e8b2c8e68f16fc2470953c113e13c3918538c92d17f5c640ee46209d4f305cd72925a2c5b9e44b52aac1365b0cd9aa55363bf3e934785795aa17e53b3a4a572be72be8833f5a8d3267a64a9873c794ebc9cd9f8a5d3f2be1d13 (by decide +kernel))
    (k 7 9 18 0x7aa1c8a8b9a8563e582bd05e14e566f50e73621f466a0dd722752c89ae56bb1e4e4b7ab74b1f3b8804a94d605f258f4a19638d7566ce0b1c82a932a5254b1fce0358ea584d026d7844ed696136631d49c75596de3fa749f879e2c145bb339271b572953c4644cc6796ee54b92bfcf8d0bae1853e593e02c950cd026d6b9d2fcb94dd200a6f5eae9eea63c60b4c53ccd3cb33ba6e39486d33d4d3219d99c938dab34aa66b04c9dab366b913d2f09aa77a71b520d8729522919c92e304f0d3c326752dab5ca9e232260362d95974b8cb31966ba2d951400a85ecb91c674b1a2debf2e934902cb305c281f0adddcf6582d54120e460acb358e60b40f58530593a1e3225d2a1e798b17c5cad17a3b5e25aee10e3409f2e2358a3379291d9744d133c1ba2956e7a2b916976f16aae5856aa6ddbbad7ae9f8b44d8e58d6632cb2f1cdba08a6889e0941d1751e2496d130bc6a0b01e5749c66f32f32a788d124912dcf0d69a58249274dafa02ecccc6ac96e355ae125a9c21cd4b62ca6a06ae492a8ca8fcf82ce872c713d158b8376eec7d1d97459e4f3c7ba686e32daab25dd59744e933788526c856899d49b215c7344bdf44dae06a2856a425aaa1ed438b4528678e9e88a731c5b9156aaaa55aa85745e5763 (by decide +kernel))))
    (s 101 (s 102 (k 7 9 15 0xb1d42ed304b47b1ec9199160b1eca93499bc0b31e32563d95162ce1a3cc38e1e2cdd6b13efa70cad61624d9207abc66d1fa96a6b6499741a560a65e7b8f3d37dfab055af069344ba53af5a064ed90db2351e240f27a53aeabd2f13efa32da60a9d2ade639bdac13c2c461913e1fe697d770499fa71276bf7e17e952e848a50f3af9aed2edc4f01e0d86a367323ecd1f0b0db83ebca69d013337532e0c5aecb218264e7405c1131a30de1f2d182667033ad635b667bc2a1765da8237ade24ed207abc36adf35a04ae9696e994d7196dc3c7bf04c12192acc81c2da9f24c5574be7d02a62341accb2c87959a6d2b7f1516e993e57aad52a3c2849dec901856c9038d6d92bdd2a308068315ee0ad56a0b6f8842a2b9a80aad448c99b27d64665d57c724c540ee9856e7202b1cc8ca1afcb153bc54062a779d384ab00ea35adeb85590956b7be5bbd11501c86a17c5d2a4d23ff521316f4b6af58974ba322dce78804e72b93e3c7f240655c936cd1ea9ae6a3569a01a09a2c15a2c51ba48b42c0b82e9615bbb6d51230aed48fc521a17658d3 (by decide +kernel))
    (s 118 (s 119 (k 7 8 12 0x1d36ba5c3e7a9138156b47f0e940f0c876f1af2f956bb54249717a5a560923d92670ac6a57021d69ea95eb7e2038b4afc729e5e3d198b3941b881ad92a783e526341c0c56badc609ad7299279027cfab45ad72355b0527c3579578f8b9582f89127d96a6e97bcc98278a568b3a6aa57c162b85e0c3689fb4093ad26ad65cdc70b872bc8fca0dd408f73871db2371aab6d9a6acc20aecb (by decide +kernel))
    (k 7 9 16 0x1cc08485e39338d6758ae9788057a0ed74ffce1fc29426e17a5a56e94bcef64910734b74f0e074a95c4a4f692ac96952b0afc6a9dab512e042d23850d79580c526ab5f2887f9b1fa5cf34d374bc3841956f9ba83da769978966b57d8ba1e655b34946698cadd9ede4a97fe5c76a542e656259510c978e97c0714580c55b8031e1caa1d2ff18a81dc60992e095ac1209c29ac0173cac2b1ce5ec94a0bf2f9ae072b9790831adeb01b94695a66951d8c453272e38cab94ad774caa5079a57292bed387a2dc60374ca78f01e7a9212a523a5b224d59a56e922e556f874be5f1a8d19f2f92d7853e50b375bed24c500b4c39a16ea0494039568b4ed77381ed285c8c6b82d320704d8e3ed4b985639846b19ba5d29deb901f8ff237e1f95a5729bbd53f94bfc6160384a5e35a37649dfe00f091ac59c0d569547e608ab92709ebd09fa90dc6a37f269224aca7295be49ea81fa80909a334ca642f266542ce12ef27504342c46aa404f0932ea25305b8cd30df8ac7b914953c366c6dcc5706f36048cab15153ef95d53596d9202e1275f739de48dcceb0ad13bc26e02ae0b45817b9b1fba43bf0566d951c0fb25782d1694c86adf25e342c73595566fe5eaad6dcd1e08f8e19ca7448c14ebaac17831aecb (by decide +kernel)))
    (k 7 9 17 0x172394ad43dec10ef9f5c246774f7b0438b374dd110a8808ba5ba24d1fc35cb658649921278b5a68c3792f082c335e157960358fc5c0f4b0c8d1e78f61b8e56e956dff8a3ceebcb2da6454e0b992669baf2e199e64b8b959525bac49a3478e4a98168a9c76e658b951799968d54f99d7081d0ecbb1c2c9e3b52872d41661c31ba6c68721a6721a3588e52edf48ab8f785733cc1d1647b647bda54517630c8974cc17811b928b311b0c66e949eeb3dec233cca9e5466817e02b166b99e580e6ab53275a41e78e9e49a2d99e2b5f0ecb42d1c3a254f15bed50257995ae8732d1f0ed20743b66cec315aa74391329aa2193e110ec2681196a92a6234cc36af591106b4e94049f59c42786940f35a0d2bd2f1b51bd0f99d1f0ed7490f25be479ea27b4a0fab24ed4961b7ebc966786b5e0dc76b872da60a9ba89d868588dd083568cb2da54c36f5e1b56bc1a6516ab3cd002f04976590e520915ba5f0ed64bb4c579ae3c900c164ac7a903aa6ebb801e59e4afc25ad3227d0deb14aa956676cd8e0b948ad02f4698c46d9b3950f24ab5e4657a0d32193213ca906f5e257824cbe5f3e81531190e143eaa1d3240470cd338c372ad544e0cf9608544603f2c5592835ac6b94e3e5f102b379243c8c76b97c3c144ba18240f2be8f630554e9e558d217ea1932c8765e57c99223dd0ae535e54fd5efba9ce1d8645c3c4478609c5ab66fc4c13e2166750341a94d4ad64771b640237251664346b86132c1de664ea1a990d0b04c255ce509090c6bcac47a9abf2f7bc4324cfcbe08572f118d775e94a311ce84c3b1973 (by decide +kernel))))
    (s 119 (s 100 (k 7 8 13 0x57ef448906a09c40cd81244ec5a234d76bf70bc8001c8024a29cc8654eb2a4c20bc698ab08a819d6b9e4be5abb56bc86f9bad8be182c5feb2790fb35bf7ad4b0c8e23d4ed6a793c0c998d98eb709af10b5b177964c28cc589596d12f320c00430cc5f036bbc89781d78a95f64d6b74de5285989103ac69b8c148ee78add6ca4724a5393a90dd6eb6aca9ee5b9b7b1c7295da99d2f7182e7ba5c8970c8312b21d5619da639256f00e341a6ab5a5fcb75fd2f1cf23190dab62d4b (by decide +kernel))
    (s 94 (s 117 (k 7 8 12 0x5b56ad619867e825d2b44cd7c3dd627466faa7513d0dc6ab4773b260bd06bc2b01bc585896a648cdba774dcf6b0cbde25b24e68738b027d6c3448e5129cc59a240bd4877e2c466364b24cf0ac931b73c159056e6676add60bbabb3eee4aedf0b11ed60c17e0eb6d9badd7dd6ebfe625ae572232ac0689bae67ba12e19a62e619c2634ac943bb800978cd82e49026636ae5716a8c64bfdf0aeb24c10ced582e0c8bf4d9752f6b05d36d93e251da80de2f940998c4643 (by decide +kernel))
    (k 7 9 16 0xa52bf0b9639ba62f0da25b15567796ee042af0bcb5530c9bee2721dd76a0425afd8243c46b9044850d18dab5ce0c18e5af96d78af9eb7dd60e061b48e2b75fc625309c2b5e8036ab3152ad6bc45bba52999701a55806a0eab74a937cc515663c5a82eb4af862ad7de50665cd687315f22a9ad5a66b68e24f07694af09d2c1e2199c2997f2f6929ba4f10e769c2695b25e81241861b439a24c984e132eab55b336acc75901a900090d866b5bb857b5822018e639004229af115fb64f96191ec97c5315158a25325ab31de506fb4681c0260cc99ad0cc5e55e1416b5aad5be66f97338ae1ccbad624ef287b4e1731e20956b5a565b56babc26766f55b57c371a28753a244fc019c2a0a5e3e49468f0066d98e6d090d30cc68952e0dc1656ed0918d86b98047a512415a7ca95b56d911a8c868c1f14adb3c066c952ff7ae6891efee1cc860cc69829823d2c162b5795777151af08460a35fb243825a6498271fa64f04832afee7cb85a560384d5e809d9150a71ce070db7e4db752614150af1ccab1db25c1666d7f2c163b52b85c625c57a5ba89d53c7e0821083539ae923758333512e47a024b644682699278f6cb658694f164bf169755e3a7eadd6a73c8332ac924374a49d0950e5a459ad78598c13cb8f920e928d4a6e3754a693ae92d34abaeab5cab7c2d5ba60a612b3cc9771916b9c275abcab0ae9b256fe592fc5a5623019e4af3c95ee30cade251df542be96459e5c3acd3355666a55a0e2b062bf2e0e4a0cc9c172d55e45775ff1cc547312c135ff4a7883006c316b8807ca14128af4b1a7e3 (by decide +kernel)))
    (k 7 9 15 0x1953d69c5a459e2c69355a375d2426d56136eb4e7a59560aadcf682bf7066c01a4b2dd60f869cf1e3ab33e7f591e548f211de5255d9f073543d941f8b959523c85971de0e3b4abd2f73679f7a4f081fd715b2d8bdc5e4556bb2e548f4a5251bc1e2bf1de64f5bc368b2551b917e3e2c52540354e6a308a3bc0caa2bd2c56b9cd449a773eef34fb8330583c57f58d385429ecbedd429e45e1f32a7ae59ba51087944a9665e0e679953e0988c26ad69ea741ba91e2397ea86892bc97eb4ee8a100b44f375a40c1986433f7a8d4bb2c8e2b821486a0fc6ebe734f96013ca512adb550ecb51a274fb495e35e301d2f9d570e4b43b2c2b1a785be4141e303e3dacd7922daca941230d13c306459251bc1c5343dbc1c4d6fb868371e285e680f15ae734b9eab34d0f8689f4a0e4bb2e2f8601deebb96bc2b05078f642b85500d56034ac143c0f86aa7455a1cd7553a2ad0d59e161dd56f92d1385d692936adf83e1b8c15ceaae16b83355aade5759e80505026e38ae5553c3c2053a69b40a8615d9634e8b (by decide +kernel))))
    (s 122 (s 102 (k 7 8 13 0x176ba50b9254f3581e2b62b91f3cd0b55ea3a5542e8394ba50e84c56a1e6b02e13353ce2bbc96d73ca98272b0c89ff449db2337b519a15d99af38196d2da259d6ca65e8d06a0d5a51a92b2a5de999d1c36f5f07c18a598a472f0b21a289397c7471a6c9015b87e8a1aa46b4251ba51449a335e5d6685fc60ce738a3dd0943cae52db78b853aea1b9e262b9d115472355ad56a779163ca1857eaaa15a11a428ef26dfa99385f3e80a715f28f3d61b91f6a3ca190c95bb92c5669a1856a58d3 (by decide +kernel))
    (s 99 (k 7 7 11 0x664fd38249277f0c92e5d9bb2de19dfcb25cded7fc0cbd1d8f73c7dcf1e4677a2416401e15fd6b9b6ee5f8e0a84fd4fbb97fac17544f92f06c342c165706c7c64fc64f4ac1509aa50e7dd3357c0c529932e0482d0b61fd72b040a6582a0f4715ee61277daecc9c0174f675bc7865de7461497ea65e540bbc8120bc18d3 (by decide +kernel))
    (s 97 (k 7 8 14 0xbc8ac5e9def215937d03d7b78d4af97a3b945097c4c9e0589679c5058e1d72a91d2ed52e96f5f976903e0a3875f685786ada40b3a76903e0a150723b491fd598dc43d6558534260993f1e185705220af4a75a17392bc29cf2ccd607826870f10af25c563351509c90d3f1caca8971156354a9cd96f32589f2a652a832ac68498264f958ae544f1a1a7e3d1e234a521291a70ccb68d29619f968a391ae74cb2407234f6b6db2ac43272655d0d76966c68a4372f0b (by decide +kernel))
    (k 7 9 15 0x7935bb912f37d910f91bd4e60151300fd2fcb35a97ea8d722c829228d75af14c8e5cb207f97caf7c57a585314a20a85c54e78f219336182b1c80d31440a75915e290d8fb5e29d753c6bca8110c29e0c164e14059261964af93c2bba81e3dd8715ca91f2a579d752c2b8d3f1e28f72ca9ca823050593f13936c82d63af36cd9cf9a8d0bb572ea83828164344e6a13538d30503c7b908afebe506ec39444ab0d1284d134742e8cf957989026678b351925790724c174a75b1724fb79bc768530be76aa332f46390c8100f13e285684d1207e80a92d1289d3ac91fe064a9dde815b5996a58a70eeb409e666facc3278b41e40e87cb994e799ec95605a279b92ad381833cc81e3dcc989c9425b3754ee2402467a02b1c8649b61425027b7bcdcaf89d1c0ed4538753813fad862973f73b955a1a73c1b0c5a72acb57ca81783f66cb7ce6b657eef7fd3336da896daacc0bb5c38664b9acca028d4b21a3a08b0e2aadc09e299665ef9af94abe841103a18d29d1717064b37b10c88fa28615a253be776209c545681711a8d17ac2b331dd127c3ab19cd3a219a44fa1b99cd2385685a62956f9923bd6a3a1a9634f0b (by decide +kernel)))))
    (s 125 (s 102 (k 7 9 15 0x19b4779b5527548b0b2fcfab55a197e705eaa0f465903d028df251ab5c17e34717c78ad673498ddfe8e6d7fc5bd17232cd70c6aac1680f9d0f0bb583f49f267a0b425f64c5aa8c33d9dab6645da4cea35462cf0b01b277bc1d56c16bb7eb0b008d9297b508ebe6f7513c0d06a120b718e5d39c72c5b9de7b45bc170ad368f72e77ba54e9482cc85992856dea5e166374ba5d9f06546fc28fc19a44e8d1e95c59ba5188b9731aede8f4a62cd2b7489d4769b6e4c80d368b22f0b019734526e8bb5977d503d16cacb8ad4c49a2e753c8f158a154e5ce0bfae11ef0993a9cb2ef83f4e0d90e4d2867b513d498bf1a17eb8a4df164f4362d95a825ca6c8fafb54594599ed52664ceb2e6cb0cdee732e3cccaf79bc425fd5fa91e21cb2e783753ee9ddef13fe914a312731a27e0fab2da8897916b835e7595ee1432757031496d7bc4b3ac330de0e6344b32f464bd9766f4c485639ca68b57bdbed3b4a5de9101c0c1ba61201a9cd5ef35f6607d581036a89932e675fd78590fd28ae797365aedf83962b9c020eb6c9c8ba2fd25de1e3a0d73b9173a2f060892421edbee54b9a49b853a2857aca6eae7414ce07893af478e337816aacc023bf16e73d629d326f8a25c8cc78c2d733ce2933040f12e46c5f8e2b (by decide +kernel))
    (s 100 (k 7 8 13 0x1d2e95ac576b43c4e896415a8e588ae65933c49ba5c3a75b8110bacedea5c1763450f8c8905647d4e79ad520aca1deefea971a16bcd1708a17d5c0d33198ab0e3bcde519d9d0b82c66b12b301c11cc6a16233afeb5cf1e2fccc0e03952fd64f7190daf5ca9e0a0335f580a590dd327b9e2b09b07803a1ee6bebc1d9c2743ce8b87d44982b964342c8b34ba4f8073a72d0f11e0e123c104e2ac592a3774b93b1ba49b8f04e2a27b3c0ceb8585afb522d8b15b07fa90c462a25daa569a69ba3382ec6e3f4bf7ebccf37c063c16856de4aede076352f0b (by decide +kernel))
    (s 99 (k 7 8 12 0xc953e1dce693effce3e131607f586eb44a8df0f9516fe5a355323af32cba3e1c0c16d9abe5b7705026d90bfeb95622dfa3d4c9e94d0edc0985b8ec719cce8b1ded1e32bac131e40f87abd405670541e3038f1901a19c7dd5e419f3faf42248f0562d966b94d126833ef2b5df6bc1b8e2bc5fe08854670b182499c0eb558f6cb1eace158febce9c99f351ab675ca5412e60f3e7c18b8afeb5cc5739a753cd9597ebc3229b2cd7c305a6be9767ab35a331292c4220b77916c5e0d0b (by decide +kernel))
    (s 95 (k 7 8 12 0x5a54a97d3e743b735aed24cf3b77fa918e7ceb99bd4ba1d2a5e67a1cd748976fb4c0c6bc6c580d974f7472f37c2aafdc041345b2623474ec5df6e9ccb3ae96956992edeede07a5ca8552ef783e49542881b9b160471a26219ab1dfd31c727f4b598d8399ee5a281352ec65925766597a6590ac72a7e531ca9f57bdbe150aaa09992bb7dad13ea03e670b77ad38c8f381a67af023a7392e29d056a5fd643 (by decide +kernel))
    (k 7 9 15 0xd98ef0705522ca1451d32c91c4e81b36381933b55215b083862b07823efb42aa5953faf33b599e1bb723c421fe923d0fe115a0d0572c29079dbd782d23c40166be78efde803dae727de0f39ead7205fd643c182d03f0e3dc8ff499c46878a40f23c7bc57e314c12a62f418aa802fb5a26c40bca0f86998a15838a8176a624c54fbf0abc448f1439caa276bdee934c5d705a16193ee15c7813af6a09744a2440161cd4b2513dcfa934a57c3b593dce8c1d4b21e227e3f59f773c57aa834786364b23c375d562a9459c2e3dd6bcb05951e642eb22e1c2ed9eaf556bf487712521e62342f07aa431315e32bc7d8c80a60af2835adc6f371c429ad7c3b513f33d583d5630c91e06a5e8db2b5e4e59aa2ccdf04c40171b5f2b4e4b92fcdb375c6b82db2b44a101dd66af782e94e246b982e957482d0609921a8da3b88f40278d5bedd6d81ce1b79aaf00b1f250e96c9d6b91bc582bd7c5fe7ac3ee0b4fbed78312d59d2f1257351a5ee054388d70beb9ce78312db3a5d56032ceab8f56ebb4c8d2da2780dc60c383baeab29a97e1cd305916eb073db0582058382af0188d0b04ab77ee3c73eadd6d4b926070d305e083ce40f3cab70189645daa5048f6a572ae3c4bd759a95b83e60dd1ed4adc09fa5bad3db1cf5499c0d0715f8d8b (by decide +kernel))))))
    (s 128 (k 7 9 15 0x2b393eeb42a07d841c315da1552ca9813c62fa2c968120fd55944ce65cd9851d647f58acb982fde55178ed05abe724788a1fd64302f445943c369b7ea8384d839d64b42bc49dea5f28ed7bd13ae060321966b3d4643adaf153bc8bf5039b38acb9e0ef37933e399d721a47b3966ce658a953818a9570a7ea8245ad9ccb2da54c4b2caf7eab3a062e5b6eb8aa5654f8b84a660fc053670541e5715d178b370db410fc333fac9704c03bd0333c6ab8715a22444cf23b5c1be7ab83de44f6c8d665ca875a8d82508a55150cb219b3d192d042bce5140457458080e998cd9c578e337816f9661640b2afc9a3bd52c1eccd1a0cc6a9039551d0fc3cafc7ea034aef87d7470dd75a4275983d655419d0c0dd671419fa40774d544ba3042d665a970ba0ce5355501b0c6ab631ac9699e183d8d4bcae126cba14851b701e90a566e999f6352cb9c2445dd4fc3c268e340cac977cbe0e030cd66aa0e0352f9b9660988e94bbbcd8383315ac5eaad4470701aaa10c913072e6a5d8cb39de97f275c73f5ee4c0d79cceba5b5fe298e97977235d7ed06e732e665c2ad706e0bd7d29703ace5785b5788819500cd990f0b (by decide +kernel))
    (s 134 (s 95 (k 7 9 16 0xad60f3f266f306cc0f198c80d5402d18f2b8c9701997aae5e6301a033cfe56f0ee397660adfa3caec635a2f6407a20eaba50a07f1b17ea0783973bac2693709b71f81ed5de070cad064940981f6bb780d0983641e1a4e9c091b0072e5c080329daab3daccb0cd2d8182059a5bbf9eb40362ec6a5fe72f362919cd7f395a9213ba3ca268634bb68ea3849b06f0201764dbfde347583325b95ed25dcdb825df2b25a9cff35c766d361355dd48e070975abcb86ccabdda654c4a1d69764d9e50d603861026a5f33a5714b95e2b79b3c4d3329b7fd29704c87f9e499172070be50c0201c26cd769b5dd2b03c0f4b1c9e76f1a018e5728946644034af16e8abe8c2203c0fc68916e2b40b218b43538538fd213426ed7e992f59daf2cb90301fe76f0ae5202530ce532901f96392e635e57c9f00786eff3c3392eb98619b4d03ca499ed373f2d16ef6ef097afd5bb937fae870e174bf552f038f3e4b101eebc1eab9d4f29f3c99b4d360603026a58d3 (by decide +kernel))
    (k 7 8 11 0xb9304142e4199ad35ab5b8c54d6b67ab9aea6872ced921c0d4ba2064ee95195ed91ac5254e5ecea58660e14b512cb3895635c590dd3415b8e6b8658644f52c69e574acdccf4a391bf55066362ca6d1c681a05346b91c6d43c9ed7076a2992312574351fa993ab66ab510306619316b474e629caca94b219b32c9b3154b95eb42abd1f2d58d6a463cadd40f779d086e2917230aedb6802ddbc0e84acd57690bfa850d18ccbd543ceb857d0a5e5634cd6dd49c386b7065959b75aa55f5e0d39183750a9659bbc69bd7e5ae795e859ae46b916eb0a1e15e509614d72871ca1cc634d1b17e3 (by decide +kernel)))
    (k 7 8 12 0x72678ca9ed4c795a25cea70ab1c26ebc084e83664b4af25a0371a08cade5c01f90adce4b592eef78730418158951adfa3caec635c2f9c0ec7dd64b716176fb7c032f45ac324650ceb25cc2bb1a978bb5ce9f973d8cd506a784d0c06e8cbc26a1cdb92df3f0171c6a31add3cac7e974b95a5f4b692bd69ca95e95f8e961237956d3e5c004f1d138e16ba5461b7f295d2fe68b51a3341b05e692ffca131664a4df6bf3459166cc064a75dcf600264cbd0a58d3 (by decide +kernel))))))))))))))))

end OMA.W315Endpoint111Case1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 :=
  OMA.W315Endpoint111Case1.closed_to_case OMA.W315Endpoint111Case1.closed_root
