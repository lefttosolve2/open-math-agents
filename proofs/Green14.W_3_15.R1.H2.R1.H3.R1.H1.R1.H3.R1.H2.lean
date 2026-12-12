import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-!
# W(3,15), extending the case with red sites 85, 108, 111 and blue sites 74, 109, 110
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
namespace OMA.W315Endpoint111Case2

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



def initR : Nat := 0x9000002000000000000000000000
def initB : Nat := 0x2000000000000000000000000006000000004000000000000000000

def palCh0 : Nat := 0xb92a29302526a52ba767a6a82c2ea231adaa352fa9a437349d7473a06570943332a3369f39a19c3d9e3a999b5d3f386466979840764c61963c5778478d7a9579425e459a7741498f63447f755a609343925184508b4e5c907d4f5f88464b7e8e878c814d535659488054855b7c918a86587b8252
def palNc0 : Nat := 0x2ab1252bb3347337ad74a8a5a6942e659ca7a4a2aa9d2c2f31a035394ca999a35d649f3a333d4957664096763261423fa1369e78988f519b4777414b97459560388d75795e3c925a88446350468b9a935b904f7a4e7f435f808c84534d8a7b8e5c7d48547e8558875291815659827c86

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
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
        i.val = 85 ∨ i.val = 108 ∨ i.val = 111 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl
    · rw [hc_lt 85 (by decide)]; exact h85
    · simp only [c, dif_pos (by decide : 108 < 217)]; exact h108
    · rw [hc_lt 111 (by decide)]; exact h111
  · intro x hx hbx
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        i.val = 74 ∨ i.val = 109 ∨ i.val = 110 ∨ i.val = 217 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl
    · rw [hc_lt 74 (by decide)]; exact h74
    · simp only [c, dif_pos (by decide : 109 < 217)]
      exact hgap ⟨109, by decide⟩ (by decide) (by decide)
    · simp only [c, dif_pos (by decide : 110 < 217)]
      exact hgap ⟨110, by decide⟩ (by decide) (by decide)
    · simp [c]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 107 (s 112 (s 101 (k 7 8 12 0x8d5f8195e9f874d5f798381f2362eb354c92a1a727ac8d1e9a93bcd9d498372a5ef22a2b0311b1723655278e6b951afebf5fe4ebbca5e4cb1e357a9e6780a25272a5b6ab2192d6bf06307751a6e952eab2efb961ba8d0c6c5ad68f013baf862520d3751ae630c8edb3aaa932e68d9e8b0da42c1d78be7e6511ac8a06c5d56e3b489214998b77649564a97c8d1890e9ba78ea4d588cc5a44bb9428933274da92b6c89d1bc8c53c703951331a683 (by decide +kernel))
    (s 100 (k 7 8 13 0x65b4d1f558edc64706ba7775b3e3b81ea886c9bca373aec6b5de51abe8b55b3f1f578d0eb719e40e796ac52aa05c240634d06ea80068d00d8af060f1e77ba816ebc789771958d3c2c06d8548a8aa33d1f59962b59e3c4f2e62a65d962b472cd8d5247da7cba034df2c7855a6a6590af65ecbe180d559bb538b4b80a7b9adb436cf1624d07b5faee7c9b654a9679ee7c9cd3bc8d1a9c205f282d9f44b5e102828f3acd97b5da507e582d282b1c48c374b05b97792192837a5321a615d2829719bed685d0d968f05b3e896bc24a7796a29e2a679574ae79ad0ae87c5a93 (by decide +kernel))
    (s 99 (k 7 8 13 0x1a2b5911d0f00ad9c36d908c1c862ed321498a952ce2a218b3563f065b4b2c5c8e6b39b07a1c953d8f40466b07c0f2a034c96d1d578bb1ba40ea4c36d021ea4bbe25abe82398fcf47925df186e2381a530da5dd4f33f8b62d6b1501b45c8acee956ed5d574b5265ccd6a5eab6315a5421d160348583ad1307f586e35fac37a2d8691cc7e7f1316e301a47a15678f23eb3f59965b52f1aec7f2dca37d3df84596d42c064956ea7924bb99716034058c325dcc8954f551a603b27b901b24b258d485b4cbccb2873724201a33351aff92e60346865fa91088946980c4bac8674f2e6e3b2f6b (by decide +kernel))
    (s 97 (k 7 8 13 0x63618ac4f47f80da07d883ea60e03c3c862ed3875261350ff0079ad146019149658d01e1207b3cb6d178309a4a4762b2c26c5e1356984dc18d68957b3b1516237563c3685619e2cc6b5aa977123e7cfc78964a24f3e0d1e24c9031b147585663c2c73e706e87967cf43100a2de0584c80724cc8c16fd7b4cf78014c7ba1743526abe7cbdb36972a199615924ca1b2e8c12b2e122e89a3997e3e2f6b (by decide +kernel))
    (s 95 (k 7 7 12 0x38d86cb0dac18b858ea4f0e1370e79916197d786c588e6b553ae5decad20331d92bc071fb397d0c4683151ef8dc159982dd747057ce9d8747118ac09ee7dc54598f78485188cce8ea4df257b1fc8d72f32a185649b38005054cd9ec4d33834e764e97c32a738ac9367f3a33a566e6a834795f0f6b (by decide +kernel))
    (s 94 (k 7 9 14 0x254929cfd685d335e3cd245c298c19ee58ff92ee3cce6bb7e212f59e0c322cc7e4bb80d938963dcd69e586244598faccb01a35db3c3bbecb9cd525dee301a271ae2596dfbeeac066c980db0a446709b392549b8c33c425973248159785488cc068d04b32ecb1536e2a6dc798acdefdc8b54b1c466479fe54f048d3257e64343bb970c8b309cdf26ba5d2be5e3980e67946397f5a27efbab049e3a91cf4ab2799160d373ecd9439926d786a472d199ab1e056489911cdf2a034c4bb2c0759e3dafb4b37966e78644ff7a56d9e3db2c3e04a658576acdc12d474c448e1354bcd42bfaec829f2cb03bee6b3e5d00786959aa37cbd4923552a9546654aa9332c2bd1b8d0bdc6a9708d7846bc539aa1b664ed9938eef438cbff30dc8b6c907df2579d31a7c3dcd1ff39455f1624ed30b2dc398282f0ed32c11a91cbacf1c4f25d81ad92af0d1b334acb6b1df22391bf341ea6680689f0f1f658f315b0e3e5e3eb20ae7f0cf3c5e965b68fc0f324d2b3cf1180ac298ab8d52ff207a90560b6148087756e34f7215d0cc6e5ef9bad56a3701d28770ab1f0e06cb70cf2b97a5d6647ca15f1624c06cb70ee035cb0cb9d2b2db4701a089761dd615e0d555bd812e39dc85f678971485f35a73b2714cb9586433a7c8e2c4b627e3 (by decide +kernel))
    (k 7 8 12 0x4367e1c166b254e5971252639d3c06a564c1aeaa62c72aaa17dde34d49b8dd20714b57f9038d34196d402a63479cd03375ab440e59e4ebf38dc069d190e9e56aa6475e2c0b05aa4f070ad71218d542fe4f0eef1cf1ceb65e3e01d0a42a86058e4cfe3cef44d0c4b74d0e3c73e5402b52634f0bb563fc39c26f03eecc41e650e03b4b1ea4b4cd64be7c2cb6f9dc7830563cf322c1282f0f183a96c5cd67963c7362cb75ecb164590d2ae75478cd1f8647a2dc6e9559184d83d03a7090a683119a9536d167973916e1ca5f07dd98e58aa9791d0cd4d4068711b9585f0c69bf3 (by decide +kernel))))))))
    (s 113 (s 104 (k 7 9 15 0x569331265db26bfcf451721f9b2a367887e7c9f1d8ce6f1eb5a23344f19a437add225e371864113ec78d16c3f353c974f15a97bd70b97c9ef92aed728070a1dc9825bf311c65e84e57f64ce64ecbd15e2302d3363e2d060c1e85a58f6972d544be1da6d9948bc903bb79ae4bd1b03327699be4f044b1c8949e64c13e4de354207b4c8e8aedf4f13e6680fc682f0c12edc4b1c8ab90d70321a968ac7952a742d2e58e74bbb703c81d6735db81e77be4ab90cc9f17859a546990739cb9627fad90922d16f0922d8603060e8a642590d4fa500aae7da44806a5aaa262b44d1d89bf2eb24da5cbe525baf4312c87c305f385b911f8b7cf2d4af122a8217c74315321581a972a67da687c587304826cbd027c298c87631cbe439a2d1f2f3642e5f4b35f4e25873d2c566b4e195ac3279b2f35bf34ad36c8e15ef13f13632188ed337c9eab0354d1763acda1b8780c85973971a968d9f4735a07d9ea5d8f69ed6ab6192e192e792957235513f0be191cd6f8a3d9c1d48f3f01983d878a1f2b1e80f087c3daf925790148e5db89704b8c4879e16298bf0893673ae0b5c4bf1ccd63aaaa9d3d3896e36b52c52291ad94c6aa15f6b149895226c3878e95555bb0cbe46396039e1f8cab55d3e4e39c2d92e5aac9cab21ae47234edc0f2185caddfe33ac9245c83640fbae1e31ce8daec7c5af3 (by decide +kernel))
    (s 102 (k 7 9 16 0x4dc3d0a728403156293c021e14d72c7c9d7277ae58bc2dab14c9f2f01d5f7c5f4b7af0e41c6bc6163e4f69bba32f1347d8cc647655573d54062a3cc7245a06bc10479e0f0b1caa8ac9614c5317e10648b993949096d5ce707e352d5317d0fcddf4921f0e548e15c299c8f63b50bc8f607227a3c395238570aedc8f63faccbac8a8f342549162359599ad27325a390e3a9750a8f354917098feb01c2a9e3b66fd1c70abaf930a5df9225d0e14c84f52ec7e306562f0015a253344dc297b4f6b25f3a64298ad1f2026e164a75c4829129af43b1e36add453e7baf078b372bdd48e8a2ece2bc60bfacd2478209a472a635e08583c9244c858cc6ab0c151e68d8319e41692c97a7256aeeb15e3d8fc7b5f16eaaa3c5542c68074aab47a92af17d525f2d2d0c0614ff3fca3e805757e69be1f4475b5749fbccf25e38500e934773c192c52033af06cb7790e388de2c54578615f79964a9dc547845f5f1c2807b5bd3 (by decide +kernel))
    (s 100 (k 7 8 13 0xac9462ef6b979932c8b7c3947f42737cd37354e675d956428d527b2db3c28d4033cd1d92b47ac4643651555219de23718ad8a05a1c3178d0af1e86d5a2c678f432c977fbe41571932f97b834c9cab4552c0b7c947dcf74d178af464c4b6cdae5e5cd14c980c46837545a3dd5245a2bb7f9aeaf5ad6156580d538b1dfeb03fe46f44d1cbbe28174ccd682817f59d7f941b56aa3dc0f83c2d950fbbc871d1e2c9287e1c467913fef32cb3f789e7913cf30b0c488665d973960244921b4354bd765aa552d42eec139a3f5a215d68cf15a1d97c3b48568ba16fc02301a2d7245a231513c51ad0c29a0f6b (by decide +kernel))
    (s 97 (k 7 9 15 0xb26bf5ca91c4517e0326b839503e46c5b2d9ed2a7f161d8b9acb265e82945eeaab42f3260590d3208dc696406aa141182d9ed5d2d1be184d99966321a22b4466403ef95e3ceb59a4733a255c4745d8cd6937ec05703a267d9ed58a6460fd46f86c72419e2f93071bc8663c52c81f062362d6b0cf17550c9b313e96192af24eb431390c32240adc609903de101bad1c547982a9e5deb2258d6299bfc6d5c20706c8698bc198d3a0be485237c1cefb4c1cc990ed3052477f1663c2e56ceaac765bac46191e18865486a933d8feb32d54084e88523c599765f2cb1cf2167cafd58d15542c4709fbd08d2630ac0689e2044829963244e132f8bbad95965b8770a32c552f81c2a1763f1ed68e2c5b2d9d92a7e1d8b9ad323c0af80c38c53a963d4fc198c2c1a5a39fbc79f645bb5765a9fca14070777a9057b5ed3 (by decide +kernel))
    (s 95 (k 7 8 15 0x1cc874852d3d5490a6030c95792e5b014e1666635ac8eebf51c910d1f63251e3f3ef3a05c1b6646c594d8bdd53be578b4289bfc99bde9d990d144298286156345451bd6bbc55bc123d5936f498b5ac9599097ae12cc5ad72fcceb8661b3f1355558e62b45c56abc5d552b66614c3215cc68311f2a643bc0f333343bf260614f92cb507e0e9b52c8bb82d838974345bc9c6ec3efcae17c7d956ef983c06f98175fec8732ef63ece8f3c126429a20625d0f869946677b3d8180ae171ab5d5e5e2bc70a86cb32d1605cd82f43ebc072b63a87214d8839f55a74991ad7b4c868b42eb0f9991865cbd96a916eca9cf536580f323b66b89fa34188f6b (by decide +kernel))
    (s 94 (k 7 9 17 0x1270e2773e9381f35ea9e643153c88c798ed46f77faaa5864322cd28dc288ade44f4ccc32b7d1335ea68a47d198c06b0318b5181821ca837b18a91c54798254f23972123b0d112c8b451d2c920dec7c798feb32d12497bc0b13a2a2f170fac4b5507d749a575922fc20073b1aa58ee50a25f0e22566e1591d13ca2a5bb3150ee140cec665d962aa78a88cdb9ac2d1fab21c30a231e749525ae3b5f975916499bc66b335a351e74946f4921a91244645aa4c69ceb2e7ae62f5cd0faf21926c702ee24888c79c28b03af21c244f52d1451bcd68ad62322e15488cc7f5a2396a7097ad9479ce6d9fad9dcbe11044e71151bad906c46c3335627bce736ce898cd5afcb568df78619a36db55e390de7ca25854921db3bbde8dd2e549ae96a50e479a9f03facd528d2a7b968aadc862cc76a54e42b53e111a290c8bb2c067374ee4a79e7efa3e658ef5a9e03052a121cce6977d0a59a74f0ee15c5d8e1921205ac817f7c86182f0e10cf11c2254bd2c33a78559614c1472c3825e25e8df2ade4fc4b0e1a77212e1406fcc46830513a79cd4ac299cdd1a9fc92eee146897498bc3b90d91b2b5ee5f0cf204e4159a5cf9015c5dd60a9fc40c1d4b4ba57c983f03c9e62b0650fd6e88b8a996a59e78b0e679bbc2bb1f8d156f11b8583434593d59cacd0343818e5e88f4592e050eae562bc1df26b5cf032143b192851880e0c2b5db743dd98b5f96bd5344d868b45c5807926c9b2b9355b5019adb1a334481f0b0490ecb4cad755badc6a5ed3 (by decide +kernel))
    (k 7 7 12 0x1c89ed7a1dd227b5f830b24b9f0f6353c56c9e3913dab438cd6bcc09f858a62f40aae7c18263b1f17cbd7ce4eb45b3c0614238e6ab9de471caad76ec00b018285306cee99be43178352e13c7c3b1e8b22c3ae1d8b9ad7239d3ae4eb62c1277d97594bc8117895a3df608f45b8db3a7e2e2b64f15ac963c24c98737212c329780ce9ae52f0a68311bf3 (by decide +kernel))))))))
    (s 104 (s 102 (s 117 (k 7 7 11 0x62c1e87ac5f8a25953c5d3d5827f0f144f2581b16eb89818df0b8ab5c1663552231b5a2d2572ec51ce560f416b54ed68589ca6ab184656bab18656394e79d8153bbc11bf07845b9407c6682aab3baf0b3af8b (by decide +kernel))
    (s 121 (k 7 8 15 0x5337e024b5705a5790126134808c6bc5cbc94864ac5d1629cbc420d5224a58add56f82fef04ef85218d6085704ebc1c2c9f74491044c858cc759224648bb05665654651eea346be1e2ad155c65471a3dd546be190c723dc9235e2b531208d59a35b8f14c675bae2ad26886c5e164aedd5429830a231ac113a0d1400dde7449667837521a331bd62930234b8ca24c526322639c3bd30d962fe1e397be58639e19568aedcc01f2a8a44f85d675be40fbae163f1820952290ec656a927f853866a49e1cdf0b631e68fdf0af5c2d8cc63990f92ae17858fc7b59a91f8f1dc7257ad6493af831caaf1c87618a8b148835b1a0d1cbcebefc0c9b198eab (by decide +kernel))
    (k 7 9 15 0xc68971dab5a313a289f4f25b658f4545318a84d9ae0bd2f5a162344a2ef32a31e137127de6bc48b016c30b254ed98e48b8acb2c7c170af588e06d923e974ef780d158bb58543bd6691cbb1a88bdaf322dc8aabda6a5b0d15c8a91609c6729b1f530798d158e24a5f26af63b853f69f96535f287ed65dd93072025fa7d2033a8505fac5889d635c6507a915d2c3214f924239ad22e9d6b6b42c462bb5a963b852f69d0cc6fd0a66b8be72658acd58f3227f6632dcd124f92becb1345a85f8dae86496389125c7b792c72ab0da3cf3227fdf2714c17068785ea6ab1ad5472c711a25c8c95d225b8aae8b7576357e582f42f3bcc73c98eff5d15b361aae9c32b4a2c4b42c86291cd168311ef858e418be8788f3dac5580e6851682abf481f9747289312fc6a59246f5a711924cd79926c45c26c1ee966897f58d62a97fde23489a0e462bf7dd0e479ed6ab63bfaad60c1e08486b21a25f7f6489a0eab65b537d6ebeb8e60b016b45ba16b6b42c47c3 (by decide +kernel))))
    (s 116 (k 7 7 12 0x14b8435e8ef7be68f69a3d8e9377d89c82b43ccad36817431a7b5ea5a957b8da0532f85828a66f3e6b97ae0779700b697135e163932dafcb15c3c66c073ed74321a247824762c039c2debe523ed56b41558e79402d6ab40e47e17b58e58f09b5583b5f961925c2e73b5d0c3367edefcd4b (by decide +kernel))
    (s 117 (k 7 7 11 0x4cc8ba19be78be722567f81a7c3c612ace00d74cf1c6bdd62a541a2650b2ba1957b7d2d63c6f412317cba52f8add297b0f1666837e7d92ae4afcd56f69518b5ad0bdce5f4a35c4f3674a27873043947b55bc69a56b340f14897237cade85ed62309be1324df2fbbc93a79a68e95e24999d785e254f99023daf8b (by decide +kernel))
    (s 121 (k 7 9 16 0x7c9b0a6c674bcb37ce961cdd6c3168b8f1ec81657d841a2cb65ba485108ece8b1d1a211b16aae7e1c98e956e77b166b40d7464c21b8cd4af03ec1ad8d1a0deb749decacaa59931495e07a0c5317a0b1f8cd68fe3ee4d4afa2ed383b1e2c5ae66a38b9118e48f0ee4c02c86c9f8ae4466aacf8156c5ad70926111855e3911821dae01a316e3252be809fb334578802e540f559211d8d0755f28e469d170669eb1da893a79dcd80ab3cac36ab1f21b51689c6469a5913563b31c86d1af59bc0ac61816090d73e56cb94ca6374cd744ee49991345566ecc0b3ad16e53b77552c0f3272a55c12af40eb24f0c7245425486f9209be55845d01bdc2d76e6259b5416e373b9d705598139769751ef8a27b766ead5e298fcb04825c60c57765a4c654c1255df2edc0ff2ceb326434523f3bb003d4f04ebc4a2b972b2bacc6f7af2c94c4164362f0b1db69c3dcbdc8a48fc2e46a959ab52702ecbd2aa659877728ae1683d0a469e5655aa43baaade832fd2e408d52d597c2be56be5e52bc49caad72cc135ddcbcab5657a5873b1822414e17d920f8f03263d1b8d453e06489853149168b0b633195324b3048b5e33a3339970b84ab3562cb8cf90f3e190f6b (by decide +kernel))
    (s 124 (k 7 8 13 0xb2592cfd707d85ae150f0b210b6bc5b0b5c0eb30763e12f7c1d49062b07dadd3455962c574f7bd49062b07d3e46d60cdf9fa426a3accf935ded0394d5a43d8b82c1410afdf6b7afd255d8a97ef8afd2076282ca691caba203d4c54121ec5cd60ed20476f7e6f5c0fd207629bdb207438aed6fddeb52e97d6174f4a0e4812f6b15aac69b0d16803a2390d43df2cdeaac6b5ba91ea9c70990fde1322ab41a2e5e19548f106569587240290c15b397adec3ba7c91f4ef5a17b5d0f163f7319dee034194d0580c5fab1eb5a170943965000ca6c1ee087eab7b862eab06958e35e42adb10b12cb307d00188d24d61f5513feb21ed7c3 (by decide +kernel))
    (k 7 9 15 0x27235e7235d3227a1f170b1af437adf3ea5dd2b1541e039f256f2ee2485d1f15aff4299ae2f14ab0720332cb36325f3835dd009f4a0372d3257ab046897230cb90962bcce9c4b42e87c31c8f2c8db872471eef4c89e1df3227c8e8634f6b6ca2b91540f5364b97eec375a6dcce39d1ea589bdf54e395b6f82083acc6b7a6a64a608bc2fcb63d92e0170b64b87ceb7c2e069b753a352c4def71da5f207b8c125fbe59e326bc2fcb327a96164e9ecd17a2e42164a87d112a1f23aadc1a63342cb750db3ccfb86d82f4059930798a5aa0b83431af0b8513c92e36ca26b375770191615779b84fdf62c9dd5962b3dcfb822cd983ced3d966ec3464ba762685ed7c321a3b7bf76545eb2570090aaf174f2591ae48785f961b58e8ac79bf0b7e6c5a641864c4d37158b23ce4ef257184c5bd73903fc7e586d63b1e2a83466fc2df9993ccc9c4f43bf705200b1755e2bb773e41a61bdde9780d36bb1abcf122182cdf8e0f186e35b178582292afb34773d564625aad0ef99a3b960325b20da3cc87b5f0d4b (by decide +kernel)))))))
    (s 102 (s 116 (k 7 8 13 0x642bd26c60e8e59a3d9cb267bb795f2e8057b58a7d2e3a3e1273e76bc13e7c19a512458a7c7b5f2e1712337e546e45d56c352fb257f2d8db367adac5c0c29f6c01ce1e0ec5e67f245d5fe92bfc6a5f2a161ddbfa4abf4a9615b0fd28dccf05e49f69f7f4996c36536e64c770a5de4af5262c2bcb2cc90579c82df1b56c943e88247183e5f04a85ed7435514f8daf5495f624f0c856630c9893ff247b1d4baaf09a93 (by decide +kernel))
    (s 117 (k 7 9 16 0x35254c5f2f5254f2bad968ee5bd71ce1fcef93bf0fb577bd3e1b12a68e8781d9324f5c29dab1e1370b757a6d5e6729993accf8a72018b15c160b91416eb75f97cbcaf4c5c968ab78d10ff7bae5bbaa789c1ef4ccc8a06635554a735491f74c92edd690b7db4722308403dac87e924bdeb449c19276b4e78ab5833302811187ad5488c6d7f5da9b78283d0ec91713e0502a683454ebc0f87c935a4ba37ad080683cc924a9e678824818de8d080b5c8811bc11be06637ad1c48960923ad64972f8342f1715c649b2ee471837a6759a44f6581ae46888878adf3c83fd6d87435e031e660fd941e664f758198c948b7afd7cbfaef375953bc39b02a685b1623f4c2edec2eb102a9dd85deaa232a73933ed5111f2b95c44bc593b9e4362c93978122b9f326ccc8d6eccc68b2bd372c54a904f4caf4c4675f17e943d56d6e9a16de4355e2d7387fbe5657eb219972b2a6591e8b2c86d32f0fb525c5e344f9eb587fcc9cc76ae525cb27e3033190c964e27dabd32a178e031c0c46c5a93 (by decide +kernel))
    (s 101 (k 7 8 14 0x14b57855e68f6482ba80b0da73ba326419757f0c28d355999398d8b219a672c1c60c54cf000ba44b84a1e8ec3e1e227b1755a978b57c7216a85267c566e4a2ceabfaf06e946e079e44bc51bfe67b8af1dd9fd715de6d3e3b4ebd51b30a1ac1486c53ccf179ee4b5dc02ad8192a9755f0e87091785b4d0a6ce076341aaa3471bdc64353bb977183abceb459bcd0e55be0f16d3e4b179f16982466332cacdcc5536556f0ceab81b2c9f3307f5aa755a977925a573feb8ac566bc1c362c469906ec4b962ec5cb47520672c97e36ad134b30cf2bf9486c9210a65d8e4b0c85663103953cc49c92a4b439638951d558e24a5c8feb33cd4c49e6aa5b1755a93 (by decide +kernel))
    (s 121 (k 7 9 17 0xc3586a73ccdde436f46abba7e9ba0a8331e739b6e29d074d16aae9a2bb7b179ba69cc9225c1998db2acc486671ad06977bcbd7cad49566aafe1de64ef429b17a0d12c19e299d56ab938ad5ef4f2b41b978e5db89757f0cab554e5e6e98d65e431521c1131826dc578e0ceab7c857c00b44faade9d8cd3832f652a72195e9a2b9b198d49d171952e0f96bff32731f66ab2ac17aed460a6911542be53d315e1d5763458cd0d06c5e558a8577afd92bcc60cd06d8613e815315fbcafa1c311a0d96af361ade46becb95e7335fad15e82765aaee99b0a77d9657a62765aad39b2b2e16caf4c79a35419ba0ad5e6cde9d17392388fbcd86341a25dc20d72f0e8ae745c22f9f2cda8ecc123b966315821485e54cce8987ade8231aceb953bd574fb7e53289730249dca9caed517d206777a2fa51bcac56040ccabf4aae56aa54d944b98066a4cea69b66c1272b2a566e8ebf4a774075cb9fa416ddf8312629c3bd2295674bb4920cec6632266b72aef4506f9455b0c95f20dc49ddf875555ba6ab340cdf29c15ba62a0ceeb1c9562a2b75837b1ed7c3f1b2ae44f8079b28d669c0cbe4d6a8b64a23788dab048f15afc1859a8571a5c85713a0deb257bf112d532069e8ab3ab0f9a9a359ae9deb2198d97113e8b5cfde2741a2b7e0b063aad8b (by decide +kernel))
    (s 125 (k 7 9 13 0x16a4bf599e734066b45315e498b1f25c0c89788938662a6537b0fc62b75c0e4a0732f3377990042c566f87462af92ab09cc9659893f1edf4364e9eafa554e562557957cb8006cb7925faccb74b57748772e6c006080aa3aeeb2cce40e74f52d4d1281080ec3f4f66ab12dd5c7437a6ab47a1325e9c64e6b5360240a00c36b1d0f85a8e350f61da897f7996596a31c4803daf524ce5224203f2d16c3aac87d903823cc3c15e9f27c7832523ed44ffaed4060aaaab74cc84bf1ed6ab65baada1458e752c0cb22d568974be4ff7f291683aad4bc55bf6996af24e1de99276b4e6cb8b55dad248df837a759bae3c22dafeb1523c54e9aac5e25f7a17993aeaa14de9fafa97159893a77b80fefe4fde3444f93f7fe46b22eab41e2b2aa8d608de45d578ae705c1bd38ce9d6b021675b28df192be00a8d2d3c12385b6e8929575b607f5a178b66a905e2e5ba6aba909755b1623 (by decide +kernel))
    (k 7 9 15 0x42edec5d92bf96c6a4d46fd76506c4234546ea9d1a1ec6913162791ba7faeddcaacf6b15d8b10a4e06148b50952f7a374ee0b5ef23c5263fae07997be15ef22d4b8513defe48083ed513a0e9e64c6f5c0d140296836ca1f0a6344ef79e41ef46781a2db0ced97be325ded77993e685c2c1e87b540f5aa4a6cf3c4c53ccc9685c2c16054bd6638188e96d70bb57ad4b62f96558b2bc926799f95b2618b42c865350f11a64b3876543c466b8731b17036cf9d976bcecc65bf55791665b1296a4e54b3b7fd667ce4c3e5dbed7e3c7c19e67da105584dc3ed19ea58a5b8cc4276f1467cc99fefdaccfc4c5e6762c8615b0c154815e9fa63347c5f0bf474033190ef3196aed7b0f1237c5775be69ceb828b382cc6cac71252d8b950a476fac833721cde4c48feb32c55afc531be654cb21a905516c933e2f05b2425b2ed19ea58578f525c6561892315cd86362d49f96ea29dbe070be7dbd0b20eae70512de9fa7d374faca7ea9dbcd6bd34e653779f7b2bd716635aa706c1e544e62dd0bfc8662bfbe2bfe60b41f65ef7db877a66370ef5d5381171d5635a3079505baa617eb666859d623f4e5fe932cd419ea5a899126a97af078b71180c2bf48d2a76f42ef2c71243fef32cb327857e5902af4dabc145b24cfe51260c561bb0a225c18332ce5e596532e2b874f0b3df0093067b58ac97e352743 (by decide +kernel)))))))
    (s 116 (s 118 (k 7 9 17 0x60d6264c9756e65635ca66a99559d958b81a64af82e158a932015e69c0a5b28d7bbca82bdccd372d4db2178d1ab6c99d1bee56b91ed6a931b457aa703298d8b6581b295056858ac0e52be010c1209da28db3300d3ccb2ef7b2d02ed33e966b22d4baad874a2b37a02ad954b950035c2b34fd45e6b5522dc88ab32c10bf064a54334005634f6b95d3a1f6b7365d6b2bfd243e516f67f248f61a972a8916e63072054c20d8baafcb1495e35e6bee416e0d862a15f049e09638d381b0d700d864e64963996092ddfbce8b924bbfd60ae4b98b36ce6705d634ecb55af905b032114c16c265aad81dd63cc5261f41ee6ef14956c092e781f8f6b15015b50e011b3c4a4b0a6a916ec7c1ea4bbd9ec36b42e8779551a6134268b7a24678587dac54faac26e161f6ab355d1361ce769a9de5d363ca80d312c26b9fe30ebb48906d6d360f471a6e37e72b23c6d72a6d9cc5fb400837cbe4eeb7792ae2cc872b852b20ab0521b17396bd13bdcd2c39c89371834ca644b8376aba69912ed504c10ae54f6ba1da5dbd5004c9700f324c80c19b677bde6f203866c97e6c306f30cd3205f2bf7167e5a266b9a5864a2dccba1a960a99c3c49b8c3ed72ddfca25c066386ef976ee5acc3997a4ab34a96c3d4b9ea780f2d12028615a530c91dcf23c001cad357398bc26997398bd52c440cb456badf6392c32240679056635cf9e1b673e1873932e86aab79572b55e4f0658c36e6419e633569e64cba185634d146c496191a6c375263499d96a5aa64755e13 (by decide +kernel))
    (k 7 9 18 0x273d9438670903f30ca17477af92f549fcf5e558d354d8df2f79298f3c12c7eafd7af2ac69ee72b72242cf9f060592ee4c7e585775be4168f7041927d9681141b9ad41c0d52d4b22ee85d8d3335d8191672b1480c2b86132bad36ea4cb2af29b39dcb9d515db27cc36b0db265d2d24f9bded37cf61c0c0b84cf018d3a1ed6a9313956156d7cb55e259aacf80bb7bd7030cadf8467bc8674863aa6e9d245e64c395aa81e13f4ce41dafd3f5c5779da3e5e5abb88ae6bbc8d63376f95dbe2b2c80ccbf2d5214c249e031224d4cd771f2d92130f6ba1caa1e4bade44562598afd6c88f3e735e648b805498e4f2cc90081bd76942a1ed7d590e72b370e800ff2c1687cb8754d13708954bde4379a2512032044cd26992c59d9639c3c73adde85227b9ccf3766d445da8e449a0c1c3b2893f1826cf71e5f282d8064059280cd6837b1d0f6bfc91e010f69400a8dc8117b584db3ed3b7b0fcbaaed38786752edd8ac597a9b1e371e1c3287aaf32c3b354cdc3245d96bb556eb71ed6fccd2236c39fcf080c58bc2f061366f61b64b5d5784d4b470789503f0f081f2362ef320b32cf3d8ed2a7e1ef32362e6b0c8668265b986479c9e14f93402f5cf9c8bae4c99d74b6cf1a31a9dc59e352d723464b18ad03d4f62f06ca07f648192cedde4bc5c3dde1598dc629050beefa0392480f162d4bc1a21b42b656ef1ddaa4b31e17899bd8e3932f2c1f22aa1ca8343b1820f101345c49f645bb5765ae7f6917067e540798a58fe352cd3f7866e8c6098f1a1057b5a53 (by decide +kernel)))
    (s 101 (s 118 (k 7 9 14 0x3e433a5fc61976f59619973990475262e18683534484d21b0c16d1c2f1260325207dd5875ecaf6a0d21e2c582db1c974ae7d2c8db2678021d0d0692dd184d5acebae58ed4dd2e4c933ec49765a96d5c2a3f5c5ed905219968fd45ed923997624b05fbc969960b6c61598dd28763d2bd309b279ae95ebd8e95cfa591d0d069ad40c52384c8d1e650e3c5a3513352eb20dd06d0c2b118e54f4a0cf2d9ea59330dbadc0ec4b421aad82ef8aa7b16e36cfde679a9893c7244a5b172334b00c99727c658e64e79a58f23a19ac9e4b9f705a4cd5586a5a0eab254cb179cdde74da8d9e9e495a61e4be34ad5753a5b1773c24488355c2dcb251e31066ad384a1fc3564cc54cb32c3a3b25690156d9d0c493c2689f342a836188e466a57837f24ca662bab314947c58cc32e8615b649b864bbb138c952f9572c9499a0e964755fe497cf01b258e2036c8cd6880ae870adf47a02ae944f27d8de98d3 (by decide +kernel))
    (s 100 (k 7 7 11 0x5a5b2275aed545e015a9c551ae4434759a487596a0937365d8d6b64b281e7589d561f2cef86c8efa2b18d371d66d3c3ac9935513ec1d784b56aad424c32d793311b644ed9138170d8db3081600569d36a1262b56b1a683e51485664038a5c01e778a40617c3f781ce8c9e0ed2aa2ddcf97c24fb81675b4d3bc0f3262914b0c0634f0b (by decide +kernel))
    (k 7 9 18 0x9c851a745509e87c21a7882c30b63c2692b1f8580c56b1d6f90d5ae553853c83d5327996c5aa70f09b19c3d8703326146395a3e05021ac75bdc70cc98ae790c5d5643e5c3d8f25f003b5a944dd0ed5929330fc1aaaa59b8a933aae65807483374c29d1064a87019290f864b60f225a1cc9e25dd6f74a0ed6abb372638d8baad4b84d6d5780175bb72afdcc1c0a46c59a48f82a972adf7225e670fe091adde4870363e47359e47bb1e1356835f059619a2e1a3ecf0d9f4780c61974d9cb99e48f45824eb1ce9e420feb55d4be0c5d56e3c788797639f21bbe34455b26ce640ace9b6d3a25e34d72cdf73c4cc78ee64fc4d29ab6c8e6db897eac5c9e11bf06f1e862b4dbd8ce9e3c5d2869c2cddbb98f46aa97856646ba5eab25d559985674c95ab846b98c4992928133752e14bdb224e7834c72c0558fc31a293564cc19bec064dbe335c0c734309aa5c27ef8bc940eab62f12e6b7ca93948a1f0c974f910705e1929533ca5f228634eab4188d32cb359a70232798d6b44cee3e5c3c1e2e24c1927c8c615c3614814ce435beb2290ac0fc3a3070a31e1664d94ea56072a77800ac83658e1971da5ab0c98ed2d7e0e4b44e1edc1e006a85cec306a5b175972ef95a747fac862d1b3e8a3c1275b2b16e311a53 (by decide +kernel))))
    (s 117 (s 100 (k 7 8 14 0x556ae7789f73458b87652a08f17b3658d31204a37ca1390ceb71ee4c9891af4116d115623dc9a71fc9b3ca3eecc1a655822b4db8d781e25588c0b555592cf2d5e2957e1d92afc089c64abbe78664c4625a0d54ef4124d786d76e7781f8339a079de34f0b2491c469d0f451a0a973b2f7225caf450ae2411a0f6b44b5fb469da4395719a388d94451e290a09f690654fd2aa3dd1b9aad7459668eaa2341e56aa87550a4968930fd1dabc065a93 (by decide +kernel))
    (k 7 9 15 0x75a82944be3f52d79b00eb96bd06101ca899c85269929fce459a9733ed247c3c07899fea64d723c03b16a5f074b477bc69b28cdc3cd6c784da3d49bab1fb9dc89e40eb6562ecbdc917b92dba5aed625a10e8b71e67d4dbbde97c83a68a3c660d34188df9aa4e8d4448b44c6a922309ce1483f74471da41facff508e45fa91d14e663ba6ca2747860890a8e44fbacab06ef13c552b118d3fcb5e445b719b9e492489c0b45fa12c92a4f4b24a92cb925c989612565cecb44dbaa91ca76aa475554b53ba14efeb449266f04eb75ac869cf72c7fbd1fbee9924d99291d1ba7b9d3cd9a7322c926ddc8c690d529dc8ff598ff339bbcd99277225e12cdc2d26493669596d72c924b3de0b35bee89567435cdcfd81a98deb21d9603b495e0345257e3372c06807cd1f88abdc8a95fc0399e5cbbac534736293d2d56f1d5879bbe82b0ab3c8a6e99b04b5248fc75364e35e8fc0026d1ae3b44bc9fce5444e5788d3a1f1157d945a8df7225d86e21557cb910537af4b3c9e429e65f9fde3903e8d2b15638ab339188f183fd5eb13fab9f2286a4d07b5a666fe3bad0e3335fb305f47e7c05bcce1b7cbea686b5978e60bc645bd0c07b590fb255d95f9b1eab7b5d68643748ee8af89ca053f531b16b5c67d68057fbe549839b3cfb38ad8765eb41aa6cb52c7a380d06d62355afc0382bf711fa695fb88d86d974dd09ea9b289d8654e54cb80bdafc62ef6b1f15debeccf0c553057eec381aa76f2582cbfb254c46337b814fa0b7f4c5219d6d6180e86a4d0b (by decide +kernel)))
    (s 100 (s 118 (k 7 9 16 0x6257da5af90432cc16011be45696679e53ef8acb2d4664178206bb48f33f0297ca57900adf34b0313ce5cf018d37ca2a5ee4b944b0c6980d53b407dcb948a2c550655a2832d4cb52df2892bccb256ef2403219291d482bf2c16b3fb9dcc8c150bdc8565cc16185898d361d2c9c28150b119ad03d9e6a87d16592ee073543e8b1adda6cd45b8d0d53bb2d16e34b2c06cb8a8cd6a8bdcd9e247c8d03397886de84683a500892e767e66059ec3b4a012659dbf2fa5fe60a17ae50b8417290bc4db937ce2834679943deb1187ec1449b993be50b050acb98291f7215e650b61d2c9c2b53e9cad0b118d6e2982ded1260b65e966e85d10a46b8a6ab41b0d9287c8cbd12d7d5196004bf481c4661b3543950b97943c4f2cd1ea94188f2b84bbfa58b853960382e8769a20535d3d1783353235b2f15af6cfde342335c1d168cf946856a169c039640f65aa89e8b5ac46b56003e1694f151bed7e55247b0c4b16025f59968a2a9e5ccd6fa74665d97b965c469a33dcad745a2c90d0542baa893dac52a42b63c68755a0f8b (by decide +kernel))
    (s 94 (k 7 8 12 0x689eeba23cc883225c71085aa478446b6148ec33c897f59966a8957e3deb1a5640f13aaa2de2c4b2e7081e59a0a489e2c4b2cb1ecbe80ae22180db1997659660293df39b3fd48b1a64ad5e123f0fb2c6bf966ae440d5c88050f38611a765be6ef13a174354977ba25109ce11ee45f5c385916d81a566e1599a1597c30182e461f84a142d5fd70d1cd7862b634f15d3c8f7bdcb0c857c5853dcc315e86191a71624cd5cf6973f8ed58ede3c49d5683 (by decide +kernel))
    (k 7 9 16 0xb4826cf3be39e03535e06a94ec9f285fa325ad47cf1e232ae8b7c89ec3e597c946cb9e2e5e64dd25342b1a3c9166a85947cd42b8edcbcbb89eabd1a73c5cbe9bbe4bb884e675c2baa73b2f65baaa8568be7993039658fc555baf1ef7ba82e06c9bef9d2e8623219653877baf1f6592d6a2ad5f65be52bba72fe2c4745d8d6b0c8504e19aac686ae9abc4b2e66a79abc864b5288081a05701a47aaec745da9f78648598d7a06a94f144b5513e2d5643bcea706036afb2ef345d8ceb71aaf1e27964c8aa27aaa31ce2b44bb1f17259e406190bcc9f913c03e686aa014be1b5629ac89003a70b560a59b1c57c56a0ba1f64d2438ab7caa8538c93312ed72f2ee6401f0c568ad2a76755749904b51b97c254ec614f8b11a2429c7993b3c7955011aa8167932e035c8574bf8fb18d38c99212071a7e459adb0423051a743350daf94aec8b24c0a625ee4296a27d9603b1c3ec95f404f8c5417de1b54fe065e34312db3a7f2c9256d93226763e2eab41f288da1a2deeee40add6cf83de8c981c15009f4a4001d3756a7cbf7f7703a2d3ad00560bf7a0326d5829e40e2904b8ceb1e6358304fde67826cb44d1ed5cfc5aa5cf95ea5cf400b3add4123ceff3c0b3266b53b910a686736870ed28212b7bde45b0c0634f0b (by decide +kernel))))
    (s 99 (s 118 (k 7 9 14 0x854600d3085230c9aa1f43258beb36821ad68a711ba66b406dd306116a9a3a17b580d01b35989398d9047ed72a599be47c92ee8912130cc2d64a4715fef897322d0b6bfaccb0c95086f1e4902d3e076069b9f16a3033b9366e5a79246ba57b9266e32cd1d552f1a7636b2e70a8dc4b6f32ecbc5a47d6ee9422e6f94a55219334659351a31f592bb7f2b2ee5cd519d978345388fd6c754b57f2c946ba5fcae5d97696391799a3a17b580c338c0eb3b913dd2e3066fcd1257c64471932f0304881a7cafdedbb6d93916a5b0ed3699e67dd862632bf954bf2c530dd8255ff5f3a7c538272c5454cb15110354947c72dcc727cd8723255bd0ba19add3c54cb8cd172206e1b680d39506f88d3226c054cb2adb33783705b6dc3691665a97e93669e95ca2b2de0b9226763e2d078c1cb30752050e0cdf9a38bea83c59e67cd9411afd5070cc598e24331f97891d1446f71a27072206cb67b28d6a5a53e573d0fca879183e790d96cfe5f3c8b0da67a0d4be2d8b (by decide +kernel))
    (s 94 (k 7 8 12 0xc35386b74c925dd1e3ee98308b474eb5c725a3c2f0c4685aa4bbe678f1a30d1e3a375b991aa4b98ed61f16458a91d1e3a9e1913f8b22d1e3a17f599688d18fe46b0c44a6d21b0f87b9cca73fa46ef9ad1fbd6b22cf22742c060dde6a058e6ef1ae2582544972ee0466a05aa8d38bef12e1285632e689b2e59b3a3344f1e2599669a0aae7a97c765639668659e188d546980ecb2cd1c57ef44c5f95e247a97c3c44b8d3c4c1e320a34d863970a5430494afcaeb30dcb3659862596407c311e2a5599249f8639d21da1cdca1646559a6b209f72efa5873b1b674f1c8918f2311f1683 (by decide +kernel))
    (s 86 (k 7 8 13 0x53bc93fdf89176a03b5e389e64ec726043755afcf1fbc8b86c5a9e0e90e559c1d4a325903c0d4a15d264c0e34d8609662bb115c166b7c9640705d0c1448d20a2b8544b938591957899086c33ac9332ce30cc732742619293323dc25db852b80e5765b12cb29b44fec7522660374d57528ca900dd314822ac564e84e50362f862384e9e4e57c67ef1a15fc9a188f9235dcf1cc8caf100590d0db20cf52e12e7acc91f2344ae47c35574b915b853864346988e168771cee4464cd7297c8cab12c721dcd6cf6a6c9b3049d704461cf4bdcc91e68695d666f1571ae4464cec62982f27e4c115e3992c478db756f378ac54de2b2332d4b159bdc58cd5cf6c9334489e2247c362f8b (by decide +kernel))
    (k 7 9 14 0x3931dc800d119ac1c069810034b76ecf066a0badfd5b989f076b59c666df72478172362cf27912c978e74c451e6a6b64cd4ab64ab7c1d8c068d006e5313d724df8f1180d13e0c0689cc689e238f22d0a46c5cd759dcfd3e746c3751bd0a8659e189d92ade127442d8ec963f1cb34311daa72e92bf7c5196aa646bc3a2f94ebe2c86c913b37a3f0e5a3e056419bad150d29fe6cf049d769b6dfdcb8f90ee40aba2f8bb180d448fe3c06ef31260340a41737cef0c8c68d6cb07201992d298648716631db07f552e1bd660a0fc37cc1e5790d92f8b11b16b5ee78f7488c4f35bbec689838d713ba44b35e3ec65cc7227dcf169780d553215355e3f864355e3c96c1df21ca1e96abc7a560372fe043b1d160370e3429fe64f99100db3cc64b46bc50da1df871e34c4b65b3e8b8fb19e46f219d72bc2d3021b8668889f9ba786a5dac260fc311a237e2d16f910420f24634a6ca77865c81275ab3e1b9a2d1b03422c3240c7c5b16e3 (by decide +kernel)))))
    (s 97 (s 118 (k 7 9 15 0x1a6ebce5cb9cb93160a97b97a64655ce5afe5e2e55cc60a65b590d321403820b586c782891c02d61993c19661bf6432b7a1624b48dfc4ca998f068290cb3e7b1ed608254f142b6e19b6e6c2a74596406a9c62b05ab5cc2de35ea4b244f06c588e068831c9af7cb9e4a87833c1924cf2cf8f6bf49272b8c9772c964b235bb4d966c905e574588c9387b9fe921aa4d7068580e86aa6b45e3b7f8dd387552e66afde0e9b4aba145ce7063b5f8c1990d6bd36b1f06ab67e3e3daccb85dbf17eb0f72c949990019a89006bf165367344c066c96bd86ca6ddcff2d8b52c3255c85679432edf6ff1dd72a67990526a95e933c49e16ca36992dfca99699326dce7377917323527ff2e8cc9e0e550b01c33659c98da32cd38733d4b1c964cb2af976f21b0d46c2b5667528bf948e1354b72d96cfc5223518c07e5b244e6b0574ab5bbda7cb36482c4f45f8cad3315b7b91962933c800e86158a891324dc19e2a37c272daf4c84d6bd4fb2d3224e171e0f1ecf10323424ca9b679487e598d1339922687d60b2d95b244c16997e3daf8b (by decide +kernel))
    (s 120 (k 7 8 12 0xeca32a1492ed423a2fc22f903f06cb2362c568fe5f1d9d93658762e6b2cc5f0c25950b0af2c0b84470b17b09535d1d170f9e03953ac87ea6400e8d60f2ba792e8bb1ba929801030a9521b297745861931c976993d4b62d6b46cf97d1e0b6c61e131f8ed3630f8a633ac321993c29e2e0e192206362dc62ac78f784b1f6588d24d9603151ee2a35f86ac17500c56582a2db202c6bacbe6eb03c53357780fc783f5767939e1b788861b51b8de24fcb561598f0b (by decide +kernel))
    (s 121 (k 7 8 13 0xf913991a90e8ff019c0cb2362d96cecac5cd6eb07fde351799c768d1de23e59556f2475a2676cab0808e8bb19cd33d64199a6ce6792d13bcabc908d8b5acd548ef653bd8b0c857b4e0d94c6acc268504e193190dc62a088d52d8b4c89ed5a6412e73ad12a7b17834cb9ef90aeef09a4304fdf691ac13833acc785a375c183dc320dcc72aa9b399feb32d94bb8a9032ecb1ce0bbca996182ca889c22340b28abc54b12ac4bac8702ac665f8f6b (by decide +kernel))
    (k 7 9 19 0x132cb5399b32f649d699761832e550f32867e9f3893839ac9ba42cc60cfd324eb27fa6eb866598bdc7a50ff3dd60ce06b9a3c13239b03f183752c156f2cf9f6b3ae99127e912d171d0d192ed547d65d2aa85da6dd559ae5aa0fa390eb394e5d6947d8d6b468fc513fb2b547219d6e325a0b35c01177b2cb38763966e94a8603dac47e98251a54eefc5d3c48e713ed15721ca98d33ede03053ad469806c7cbe7cbe29cb0e09ca31f280f0bb4b5e674204172aff763c7b5dd7696bc0ea583b423866f9f39872c3df377a6548cf2af6b2cade672ced66790d87e9339179c81ceb5205c3e540fb5dd7e975f4997e96ac9516ad6d68598c87e5830789ece6a37fa50b2cf776a83c4f67a2fc65769dbccb45c8d7852cfc5f024cb24ff6a5bf6a0f1180e8615caa1f87c23a34e29573190cb2e44a03c3e2618639521a8dc38ed8ae482d5a6606bc0b5a237e07188e06893bd46f9e03256bf97cf3190c2b0cca81e4a23c1826466991826b75f22a052c9de54fca01a9a95347cbc0d936f4b28636c6b5ca857651661933b730c8f3718387b2156a1e6630b92d959679ea5b8e9103ce4b9c9ac9e05392ddd5e226a9c2566d5f2e09c8f365d2e0b02198d61993e05160cd36c93559f0e1daa8b61a3278579cb570e0fcb52d8b (by decide +kernel)))))
    (s 95 (k 7 9 14 0x557be56c4d4875a79b2cf36785303c674e6785f19d4c1fa762d160fd3993f2cc6b590dd78f22c32b2c0f06c9f86c5a2d9df2008f4b59bc1e534ab5cdaff4a06c5b0e18e2b198c0949be0b94c860b24cdd92cdca3e14f058e86f9e4c1e75c2953656985086d980c5f0d6b842bbf332397e68a74cc26d818530d36c57ccc1675da682b330a743ec95ec7fdeaaaab5aabf33aeaa14f2be1a0c4789c4ad727a65072596a0e17c674da9f9b2cbbd2e5e004ba182d2ef34523953056674a0206c7a5cbe14070b97a07c80d864b97be40775ea70f97a0a5d3be6eb01bd74311be6ef7cd919e436382f2ad19c87e59ab0a185769fcf9ecbd9e19f38970ced2ccc17cf37b0c542bcf73ee2a3de198ab33ccb0e870ac7cbdc6b1c96dbd96658021a342c9f203cce84188f87b5b28662bad68b549281850a8ad118373506f037e6999be418da6c90f1c0ca6362fd21366b09b0584dc188fd2137ef359ad6b09a277e70963f070335dae489cab2015b0c54056d43f2e77b3cb89912e4bcc80c29fe73bfe5281459b0f07695cf9d8b8963dfe6a5052d2c4d99c64e80ac331a2decb5af6be4a1cbbb2edecab545a0cae32ccd2ec00623a1a93 (by decide +kernel))
    (s 94 (s 92 (k 7 9 16 0xc287393c16c970ef07a1be6540fe5a912e5e64028615c29b763fe7f26dcc80f0ad8f75e33c2bcfb90d3e05493a53ef2786eb00c3a18d38772694acd92195f323bbca82b61e257f2c852c668d700a415f968b97b806182c60958a8d3736f969897a513f4723061bbe44bab784e0d8615d0d49c20b67bb32e066cfce1722bc93164ed7cbe449b876e242db8645fecb8085f63d4b5f540e0ad7ed89c3339a07c39942240069b0f93c992f6305866c07689e7dc10439c0567f903e0dcb21a2362be522fa5cacaba58bdb6ad33ee435890cf0bab4618972305a25e480c336015d0f12bd58395572d54d26941c33612312c52c773c06a5f0f7389961b4cf52c66cb34b7375f5683319a658a50723e1a290646e2ba3dcf9fb963897a582d04bb7226c15786e5aa88d62e3912605ae46bb1c16f0c4b91be42bbae15181ce572d172b25c4cb9bdeb11a605d2f1f7265c9c4b2adb2f932c1257bcd5232df267f0c3992656541999615d8c3254d9367a7f289fa791aae5ef906e65856a4f8b (by decide +kernel))
    (s 86 (k 7 9 16 0x1f26af7d822ed2f7b97693536e0361827873b52e68ae5e961451bb573cc3709acd66bc74bcd75bd9c2b667092dc6a4524dabfadb691ea78d046f1f8b11bc79d0c1576a6928c2598526d9acb1f880bdc8e6b364a0595096d96a63a9311c8e101a4796dc66e79af1d2b350afeb35359265b68f5913f0cf998049869aeaa6cc48732e68b6b247bd6e5f17a5a2f1e5b719b9f6a8dd144b4571e96190aecb0a61b46b9ad0ef0014a91c3151a64a15d0c142ac29679fce562259570d8f8b841b1c8d8519b8cad46e9077acd0e095c812c470915a2e20c48c36aab0e54cb0ad49e8f1c60e006989c16166635d49b1f9711ae23e1ee64f0e234f2b70837004dadb96dcacb6b54f7938d38a7636163b3069cd66ae78642730cc5797e234f87436ce257cd7634f395d0e14afd20ab1824c34d7d1a79a4af918d3e2c498397da952a80d4be3e3471a67986e3961cb725074e6cc720e8c3988d72f4bacf1e4bae6870666b992ef97bd99b0d2b11bb97cf0d99c8c470a2736fa7c2a562374f72c568b88d3c8d49bf3 (by decide +kernel))
    (s 134 (k 7 9 15 0x1ca35f952bfce114e321aec7f234a9e23866ccd4866afdff377f0cdb9af1c866a158f32dab5c7682569a37bac8b54b50bbaa5864911aaf1e1b897103cd768b7021afe4635f99ad25218e54b249b71ae23e1916a924e9e6dc3835d87e4634e65b5aba223444e893521b53444fb955e1b53ba653b354e64ad5c48cb15553ca730608c7986d61a2139ee53bb1fcae9b6dd3c28198ae6586659170ee586498521a435205708d3f2cc7f5a2e9f0713c2fc0670921f981fe54b655273983c4a73a58aa566dc544e1cc69b0e548129a4cfbcdf80923e6b0fbac69ee5728c53f27b993da9b2b56a4fcb857bc8e276573c82930a21ac70ee4342b1a743cce016fd97721cd6a46761d46617b92521fd8646397b90ae86aaadc7241acbe8666436ceb721acc32cd38345a43fb0c8c73e86a5b2fe58e34f73a587092959011f0ecb (by decide +kernel))
    (k 7 9 16 0x2275d52d4c920348645c3e50bc598d52192ef088c799e6ef2045984e68a975511aa89c7980dbbc0690c8b01aaa230da8f1645c291f8f3194ec06dde6bd5cd64e0590d39dd335359e66bc5e227826eb22fb3a0d61b194ed3863066c35525cd959bad30d86e20dc69c7bb049b2ee6465cc798e56bc86a126ce0dce68d3e3c4996d93a375a2e7b95ac4a36a96e65b4f9ee44bb33619170e28df8b66e4a191afc5893dcc9d6b318a91d86a24b9a2258f304b52b2a5cb9e648ec344f1e404b22f3395e4470bd146b9c377e9688558f8b31fd665cadac0d49efd3c4ea348b4f7bf8b0a257be549314d8f03442b455264904e9f6a27e9e2320f5f1654ed44e499af070db2d9e3c4b6c9af1e25986e6b9a89fa36573e14337b1c06dbfd99a7d9119c2e3c202db36446f0b8f09498274fe3c11180dc4d824aa6b12eeb1a68a2dcd4f227f1634cb69ad1f8ac60ef359c7bde6ae7c23cf1e258d3367a58a9e4f373bdcdbe3e60067630e6089cb6b0fca7261f0e50c33c34aeb20789cd5ef9cd0d49b965ce72aa35c2f02ca913c7896893ee89d054cccf2cdc2b6c9f7664678397c590cf3b9854675c120ee7348615c5d8d125dc54868d12246348655a9332ecb (by decide +kernel)))))
    (s 93 (k 7 9 14 0x11f137a2e306d385993554c833c58e65a935530fa9e6429a2a3cc8bc293c3c074ac4aae0141a932dba7d2b1227dd49f96882d8a609f352f4392eb2a484a97f180c29da4cbd07bc16f9d3274aa034c9b0c9e160d8f19ab4e16e993dd207d96e362d4bd4f9fcaa5a258fa274f8d86e149e0f1060520ee903f0f0ec7baf1e45875c3b1735b2e939e4cc519cd51ea4cf2cb27ba64f21b8772f430d1e1b164b072afc0b90ac598d13d8a82a91f8675d97d92e1d0e5e98b22d174fb49573aa38e78643a2dc6e909b42cfb6dfdf9993932d9e672b2205a65f32f7b0f186f8b0d5bc0c14dbb1defb0a5c668709fbe2f0582f1cbe87c33a76aab24cb6c1cb6d0f81f3d3d2829a0c474b4ba587772a3bdec926f67f562db6c9fa7c82620e83a605013c021f8623c47b9f74cb94934526739d3cdbb90a956b9038a956c5f96f916e6b74e5d2b3791d0d498d3 (by decide +kernel))
    (k 7 9 14 0x19f5eca1c69d0def05be7e1ccb89626413daf41c2d74dd7c703829939207e1b56e9bbc0e0a1599307858302c6a58e689b9d2f72c3957bed3831a1d769c3993dca970320960b664b1c893126627b5629a9a6589915689254be47c312c69a0d94d90e1e1ce66c3a777aed1aeca3422eecdf38761ee48bb9cc5a70e1b48b8d376675bacde62469df8332605d2fdf4b4375750e735b5e6176b1e80e4c8eba573f8634c4bc2d9654cf5a607b2f57e55a7758ab5f0e0db2d5a46dc382a65f01a735a01cddfd926f25f095326e3b1f170ba5f300c9f260156c98bcc9af74e0d4bc498e528cac9ce0c699529056c39cee58e691a1b3d2eb2ca2dcd23461e93651a1b34ae412a94ac1701857e5f2801a6e60e0ae594a770cd9459b0d2695928d7412325c3800daade486b59609b0c6985743e5d2f09a532e4cc29f2a5f4a4cc56dfeab59bc4f98339c88ff93e40de7265dceed267b1392dabe5c3ec291375506e15e0c321798d970f26f20574897c8a1924dbc89bc550655d81a7c5a93 (by decide +kernel)))))))))))))))
    (s 106 (s 113 (s 102 (k 7 9 16 0x133ca47e1ae4ebc4d7e1be282b76eb9b1c04b701350f8a84f1f56e360b893aa8e8b2687c5babd70529d25ebb0d4a1e253a2d54ef7ae83b1b0cd2b0c92beaf19ad4bdb2c5b252b85685c970d9d3ba1f1c09a7912c96b53eaa2c950bd015e3853d34180e97af2489fca84eafc60f291fab15ea41bd35c85426cfc04b42d4614d3337a64cb4cb16b99a3264833cf630c92f8d28c5c0d7277b5172a36c625a8db20a192e6c0e98658fc27a353120562b37d8acdc460992bd33638af8ba5f0a7b55cae547e34a317d5b570a0d12fd4430cfde65a2dc3c5217bd301b16247d572ff465925c9a21539a0dfac07ab278529b1635a0d3c91debb535c99ef5faba2c95405f490628e19262f35a25e8e6b6eb066a2c7abd7fab0d8bf1e0db27c42f0499fcd1665ae496a1311b27c16f993ccb81e2dd11764e119f25a8c12234480dc040dd6efaae69f387322ea3b1a67143d17f057904c99e75c976bf923d3224d864311ee4b449c9703446f4706dde0bb2c96a362e7267ce6d68b01eed0aec345a679d7806eea45d4602ebe5be729d643e1b250b88d83f868b50b8d21fc156ca89b6e45e8b21c6453e3b1b250be093e0e990cc8cab20c5e67bbc1f1992427191ac56c675f164933e028de5bbf948725a8fd6ef21c3d5ca7260f25fac9c86c5f566365e3855de0364391f7a18086cbabf5e2679db7783724c0febe199659654e62a459981a45e118feb0192f1f4eab14a20bc0b5067c70abad96687209ae7a3b1f8f6b (by decide +kernel))
    (s 117 (k 7 9 16 0x11718437a25060ba7a1d12873a6234481cd64ba50388a184d518ed43cf33543877723a634c26df0174747e0d5285c49278a4522722687d3d9486a33182a7e107d3cf37dc99dcd14c1f186dcc6a7c5470eeb95260e503972b9dcebab1542ba0e46559a4d2e5ee587cb47f298e4be0896bcc1572350ee7e51e6b2489994ac0e4b51b17e309b278f7225cb170f182d9e0bc34417f9acd88c5e0c728e1f080649c38f322053ae8311bf384fdfea97fa90e6b3007354be12a7bbc40773ce9e16eb21e570b0b7591c0765c29b7ca9aea7e10a35f800dd2cde15bbe9ec384bd62341ba6572a5606a7b5e1dd7e3dad33aac582733034ccd60a67a2c73458cdcb3cf9d151493c3851a66cdc8069b4472be5c0f07cab730511ea1cd92e5c96c5e97a9abfb90f71a09aadc46a9f501c2926061c723a634f724414f692b0499d8f918134cb9eab67e5eab45e9e94234cb9e57ae52f64ae7c6e5c0d8b65bbe4f95059ac94f982d118c1c0c9686434a6cb391af1c1f7827ef1accb35dcc2ade23caf7265d96a96ac047456f11d16ab24890aea37cb5657be759f7b65cbd3d1335d59d912ca8f2a34ac982341bd3 (by decide +kernel))
    (s 100 (k 7 7 12 0x5ca177a43a9cd2159ad1a68b50e27a58385345a85d0ed59560a35d9383f52ef69e2654038d702cab468ba7c1f4a55ea81f3903824eb82f540f829e634c14ab8ed5829ac17831acd4d72ba23541aaa8b4ade2a8311aa4e8a2025f4b17c666bc9609bac2b1a675b8fd4aa4f64b2606d5b2d1e8415b664fc1c5b26d344acce84924e574509d6b5c6681664b2c8560311a53 (by decide +kernel))
    (s 119 (k 7 9 16 0x3aaa4c5170e16eb0b44745cdc6ea87d3babaa0dd70b1ac339482554e443adc6059ae0a3d89b26ce334c4305ef98340035c9d70910c946c5a25d3eae5d0e96cb8128cd6b9780adfd4498016a3546896a304911585dee681f7df04e970429626c30aeeb05aa7d512f93758ed64b9c2b92e6bc640f1503eeb44c9644d920931997d9819d7081ee912cd317e0bad59d9d3b51add3b51d3c177b0f13a64b024a8dab652ef05d87166580d4bfb32321b05fe64e05c0ec7d973c95cf92e54cb8b44d2857918178f1fcbc7c0ec68a6751eac92e489b25126332e01d6c5f8c325dc48d72f01679289e004e8386cf4005e8c32679a80d89a2a9dd2f7a80abac73c78e61382cb6ac56e6ddec381a3b1f8f6bf4912d12e17c8875c16db8a9d3dae969641d31543c80a60b67a0dac0bd1c26a97c17190a61d06270bb7bde8aa3455015759244f9e7266fd074cd6d10533ac12493a177020a76b4b9b5e9e140fba3aec7e37593fd56f90095bce9ae5a99738cc9e44894144038cc1c058d8689439d52c1e0311e2b7a2adfd4cc6c5a176ba5e7b9d368869d1efa3f29dfc5058d7ea77b8c14e9546b0505d1c710b050a516c4f5576d514e1575839dcebf2ddf09afde3736633428749acebf1a26d6ebc12255b9656b92d5289567c5c0d53073ad42e4950fd1f2a1f27c0c06c5813 (by decide +kernel))
    (s 97 (k 7 9 16 0x7244f2a14c5f74d59650ba4d22641b3a7ade6598d72294c85712dabb4a225feb8ce91727cd0998e0699000c974364f8304bf780f1b5b24bb953ce7517c6419965807007034ce1e17cfb5d0ec65983f2fb3e8852034dae196eb92dd5cf20eab79d7da83e490ba188d1318a579011a222524042b33572d324108ab92c1205e5265347de29c266298725c240b80d924be36ac968f44f8f0688972cb2e2ec192598e06c59aed7b794dd734ebb505925888e6956e40078324ab72007c382bac160a54c4635ae4d5ab350390c1d16692593eefc1ed78c964f755bc4699b2d3ed6858561368f64f8d55cf0a84f9e2b85c725f25c324851c2988c16815668789a64bb890904456d5a2447ad8c860db307c081a8df9448ef8cd8f4b366196ee1ccd4a6e1e75b97ea242198d1b3c33e3daf8b (by decide +kernel))
    (s 96 (k 7 8 13 0x1b20a15f281eaa559d68a87f8448d78a97e246f0af1217c2a1664f5816099aef799496c58cd01474cc04be4b55022c956a3e1ea97f9c7297f9e4be2d72292592d7284cf9dad11890993c130751fd70993d09c578a5027c6c432d8b0a6334a80e0f1e0f3af558b3ce9cb25581df2020f3ad12379122c71d56b42d8b3a6592ca133ef14c7853119e7960f3bcab8b1db07e13c83fb287ad6a99e41caa0f54997231db999e707aa509a4d43d6f7afa9825d78b1ad8b753669e3b46fecd161cc068de8ddd68b72fc663840acfd3b136b (by decide +kernel))
    (k 7 9 17 0x22079505e0b161346889d42f718cdc2c76a0e158f718508d3883d121455a258b419d311c219ca71c2b170e9d8f625178375d3dce8c9e8a8d8b31c2ab4de8b8b87e98f1e5de89fab258bf5e2c292b92d1432ecdd5c625089129cec9b1c04b0a6a384d9c958b84c1f8b09a75c3b9305323e18a64fc7e20a066eac5f8f72d9267d57149dec5f112cd05725ae4efb0edd9363845f7425a8dab7492c9ea02b24c5eaa4dc2819b8daa28ec689064f4ae0ea18bc180d1be06d168dc52c7f10a5eac66903e4fe27562c26d8cd9e976996e8ba58735cb258b75e2dcb6cd9ceb80d46625e4663f188d83f1e021325da8e6c98ad33560958b81f0159bdca4b8bf1b568b1fc92eec78f344f063fd41bd8fc783470ec7865c61370f843cd1e3c8b6c9d39d88269d35cb1e14d06237e66b97c203b3df2278013a0e1b3d0017a744c8d406c4d13a7d0e1c7928772610d2ef2319ac70aeeb45b4a8bbf8eab67e934aed2ca5cc95afbad16cfaefa30e62bc7d39330a8591d8fc7b5a2a2c82afc3b74c89709ad4bc29d4bbb062e4b09b4413506034ca66cb3cc5f75e712d4614c72b4eab4fceae8363d36cd7dec7babab16b5c25ef852af562f82857ad8b419d3d5a87d3b12943bb9fc2498b0a623c56f54a1f9647d4cc74af90185581db67c8db6f9427804188d16bb76017817a754801014c4e14b80de04248aeb0a748ed03eeabbe8ec7e3dad0b (by decide +kernel))))))))
    (s 119 (s 112 (s 99 (k 7 7 13 0x2259be6686137068b34fd2e44cc9460344f99a0a026f17ea27e3f49a56eaaa47a59c5873155380d060af1e65d0c99c8a2f1f4c9e0e75c5916734eff3d13ca059cd3ad46c95a33d894e09b70e1d7c598c868b7d167edf0b6b03027456a078388d8feac41360e2395a23afcb64d378382e8f334475d0d0b (by decide +kernel))
    (k 7 9 19 0x1399ccf30a11e601506c775c3c170516ea8354e031f97397481f0516899ae65edcd89784d63856836573d53a598d474be42113039504a5e8351f5679bbd881514ce24c3132d462ac14f84c3519e0a660582b1c1547abedf489582b1ec705638928dcb9103b4e015825d4d6cb85b57abab659292a8f93c332c954ec58a66ad6cb01a0fd62925cf88a63f3fd686099ae654a3cde876f24e985049bb75dae39c9b7d3c143998ce699404bc9825a8f56943680c3982dd6266490af86759289753e34255461b50fc332c726dd81929f1818964ae7c26565854126a362c526df4f04d301274fb31587339a27953ca6bf24cb0db4a1cf86958262f26675f160bc72503829939722068aa7c7860107d5f8cf2678086cb86cf86684993354c821d203d1a0d520b39367a5da439c831a2c060a70daa7c78665da4db80d32d4e258e40a0525d3c30a6aeebd1ad7da52a06e94180fc7b5daf65eb0a458388e94c8eb982252e908ff0590d4668b4a1fc05322fd7386575e48f580d8f992525ba75462113950ef9442e47fcc8712b82fd21405dbd9be8debcc9de15f9799aa51189e930d74cdd2bd4e864a0c2ba1caa17f592eaaccd2b74cb7423cd0391ed2a0b25ba006b0322c9215f0d0b548b7e5e2c480bd58951bd7aa1582c0c4cf01c34481fabc44826c0f8b22d1339d3e43578f1c26a8f8b31dac1703b1fca1a18b709b19f3c07a3eccf0fb8b026a29100d870342c46b9e153c17c553dd737b561341426b9684c35103259bc498b8bf1813 (by decide +kernel)))
    (s 117 (k 7 8 15 0x9ca240e336f982e8e002df3440c1d179983b9116cae7b25c6966344ca82980a72a24d546bd2ed56b5416299d335a6f0a030a695a0e17950702960fa78a5e829a8e964fc345aff9929ed78775924932590d72f77f9312428d187ae16e9ee8d9aaaafab0f19aab5176b1e0e25e96e5a2df7b4e8daa15064cc06c973f964b649b3d7498ee5b249980e94898857619281f29a8d8bf1da40f20d26dc0fa7c8319e5d3a701ba40fa7119e6d86a6cc4f3268374d2c8dd2549551daf0eeba51494ecc7ae9ee8d993007e3dafd613659a5c886e97e35cbd42d83f9cd9da8b7506c4ad32e580f168f45362500c4689c4cf25c264f01a844c1e120311b1604cf2aae7a1f4fa54ac4689cbe0e09a1a1cc9bd3 (by decide +kernel))
    (s 100 (k 7 8 13 0x16cf43baa1629f6e84a3050becf05abd0b01b4582da40fe59281c14286b40f55d9685817a32ccf2a8ef2cd0f83ad0755bc070e29f11a9dfc38a0b05b3e285dcefbcd0ef225d46058d7091f09abdd6ad3ad03d39c2b7d97d94bc2b87c4459d619a2dd6857bcc17aa05aed3bc069df57c162375a79d2ef305ba81664d06e385a0f7c30977167401640530dd60b8ba2c32c901b25d4e99285e14fcb868685b13 (by decide +kernel))
    (s 99 (k 7 8 12 0x28a6ff6a942c17122cd40689ceb3c80e13e789683b505119289d9bf964bc342f15576e0a2b4c36c37530c25a0dd4176fb2c550685817a35543ed2cde8e87c53249dfc0c74a2754b370ee75f9fc20b2c9dfe7e66874a8464a302c6b9584910ed319d6192e0ad839d5882e8b44d044c97a3993d573d49c260e034eb82dd265e8e8930fb080a5d47aa44321d605a0dc66b4c4ad573672aa4d12842304bd070060b373004894388cebf3c36e772c8130714c794c143a1529df20c6058edd2e45d12e741e30731a129351ca4cf44c881e30722cd69b9ad160a8f968f3ad078faf537063e2d8b (by decide +kernel))
    (s 96 (k 7 9 14 0x864bf1dd78b23d08b2790ad542f42166798a661d78b86381de2925f8183c9dfc5c1635c65cf7c856a5c29ab0913e07922e88eb71c30d0f8a32e7aaa970ae1214f530b0f89aba2c1615d4e9853cb25a1a16c4cb347f0b20573cb5737cae37aa051b735bc1599e4f324d12c33cd514735dd70f1e4b92c9751b25ab804b072e7ea4ac96afcb39bc382c0603686d9225c79cceb80d01b5fbc6e6cc06c5e035cbf2e0362f3a603589cd67354e49a0737865ce080675f260ea7f550878960b576d5353eab5e15dd65963927cb2e167ca0b01a93f1a24b6daed32ac5239e209b707449ac0c06c744984244bde592eee525aa50f56e23357252703fcdf0d6b8c76da2c42f47cbfdd592bbddc828e9f2a336ad722206039564adf25883afcb44f65a88b14f50c7e20ebb7ce6475f169922e848a673481fc70a16c344991dfc5b262f839292dfecd8e59280d49a8d8b (by decide +kernel))
    (s 95 (k 7 8 14 0x75a0a014eb82a0dae436d0566675c142f666d7e5e64ebc24c666d7c3053a2ee24ea65e86a2942bd2d93de15b59addbecf4003037218605e8cf28b41d48fe1c5330ea75d9b98f3e578705ea9d70bc922cd1679ad3075ad7200b1ad92c901e673275bad108c9417327588c2bf2dd317b2549c9e0a15d0d89a2e70ca16c1cb9d2a4d22d1c170b6b80b450ae8b81a46d7a7b1da6ef0ad7285c54b7116147525d26910530fcb69b0b0c66f6769eb0a26743153e65715bae4bd291e14c32670f14f3658254b85ec32dbdc4bde84b51f8d524d90b8dfde6f9393de6917d9852eeb5bd707b59eee7a0f05b428628b01cab0b554bd62349b25c1c95cf41e21a2c06b933a2ade804675f97997bd92740acc28d8b (by decide +kernel))
    (s 94 (k 7 7 12 0x1755064b6dc4f00273c89e64c56817a3621ad2612c8e8ebb4c9470a4de9647c32521a4cc168f7308ac3049b712d464343b8a4999a44a47c311aa776f8936ec30aeeb1cdc614b1f59d2f1e0b02d392e9c95ab822502eeb21a6cb26532cb980c5300920cb2d1c28373286cb6ad8f8c1eabf2816a32483781ea0decb132dabe1c29372506e6523e2ec7e3 (by decide +kernel))
    (s 92 (s 118 (k 7 7 15 0x86f959efb747eac79ad26b500d6292f558f822592ca74b3c9eab1e24de8328a07f2c13638b2525227890a350937a519b3d2c13a4364d71581a9f1307e5b1a4c326cf8b4acd36765d08287899aec146ca6567e2c999a4eb8ed4e5cd3a7a3a2d512e65cb471daa312d072335a75f05de6b58e03cb35a07b1e862341365d289376e0971e240fba61a8c2b (by decide +kernel))
    (k 7 9 16 0x1cba7da81e14d16dbb1f18180d32e87ca97d1f37a084cdf8fdf6dd0764d14d88a8a6cd87000b51ead0a5e2c984bc7e7216d87cca090723e19ad7bdcbc056e4bca4cc0b349a6bf66995afde3336e2358094d68ac7800c9532c0b51ea826cf2eeca079b3618570cdfcb8de6aebf09d3567c3bac934b01cb4563dab5f75f962a45c52c314b1eeb5192e9e1a2c974ed575f0cf37dd17868d142ba0e87ea49d16a14d5c0f2c46f2df3d14339ae90af865cfd65b9a44b46970a4ce7269bbce9ae589f972a1dd870e0b4492a172236e15e5d02551816038410be69fabad0be04539267c4592ba0231f9ee932814305159a60b6413c8982bb712bac16862a6dc9808566405a8f961f20182dd7d94be0bc0a1f0f16bcd84d76de6bcdaedd3339a74e940a4813c5d2fa526625c5734f171305ae4120c72c79cab56892e01093226093a390262b32e97921cc99c3e2cebe5c6063362804225e422cf3921d3c429ba707a305b3f96c8e98ed0a9adab63f658ed4744a7467cae576103aa7899f000b5182d6027806525aa70d772e775c0c4cf24e2145ce1d3c1674e19adab0586abc25ceeb3af862a64ca678963032e6e995fafa5bb18905f2877c4933253af2302f8bb190d0a39f6ae780f96c6c7c655cb03e56d5cf6180d7275f96bb50624ae5817c94bdca41968973917149832ceb85ac393279d6eb20cbe581d8f8b841807e248837826d36e3e48977a31e240f0be16afd4ab853121589385eb61a8d8b (by decide +kernel)))
    (k 7 7 12 0x10c530ff3e1d4e1e74e294364a274f52e8315b25d1263f3d4503afd7cf23cc512a7cfa07597371bab9fcf15a0a01476873d54ac2b4769848568f1224dc68339ae4a731c244321dfe7c275e874a64a31ac0b75f3f525dc9b8e5cb15a15d0f051ec4fd69406c7a56573e06334c4ae0e1d3a0c0609974499702e54cbc9620ebf2e158ee3051e8905a2c92e15a0cc28d8b (by decide +kernel))))))))))
    (s 122 (s 112 (k 7 9 16 0x5a8531d13a0deca74ca4331f970a1c11035b291cc6a3871237da6718a586e9e381f10a63f1d4614ed20a24dab052f2572e0e4be7ba7860385d22cc1786c751e0c174f91c73ca17656e705d9449bd28cc7e3f513a1c940ed44a07c1f8df9a2f9e4bc30398b5a2eca0d3681e54eb43f976b4483862342e133b42b85eb07c709f39e40e85853d5d50e7097a3a6885722cf275dd6c7342c470937e3b9e60bc523354917e1ab055390b3c163274e39e2a720b598c09aa54688fcb5604f54860c722dff235e1e8b94851abd45b8d60fc68944b7353c1775d3c86ae9e55f8b1266395a2f085a5335c1f9308404e5287aa40f3190cd4c38a23ad1354a62dc88d74e05fcf42e06ea041055f332dc105027a59131bd5207996a48663519a831132783917aa63e2eab4c8b72245f38f253e7115454f52b7c1745eb64ea4cf5aeab31a8f542b4c8a42bcf0f9c29a8c160b82c56d588460b9118f86cfb (by decide +kernel))
    (s 103 (k 7 8 13 0x228f1b225d14598f0a98a57815c3f382dd51e7c089157b85037a4c9ea079911ed148528f87e30a729ebc88f2fdd0729ebc8936a0ce9850464b41b92d1e7c102e489aa0cc7be4d12f4a25e460a15f0fc708d64a578324fc70563dd7e1d5916d5aa4f6fe679c167b4cb3daf5d2e2578336182c10baa4cb75b1a538cadf3dfb2b4f5dabde8a7cc188a54d86693ee0c93d29c0c18040fbbcde49f32a196993bec727b25cf20bc7ad46c95ee67c173dab799f8d8c8be198cf6bde19d3dce94cce0bdefc0c99d29c0ec68b72ae5b4b6a25782cca9a0d52a933dea8b31a8e97891467c9fd74fc4af311ca60b950cf21f0eab (by decide +kernel))
    (s 102 (k 7 9 15 0xb34de8ad789afc1e35ce025bc555966380b830dba7abd0674c06f01bc8909a997344e8f394d874685eaf9f57ce0ce1e5426a7f3f0c8a964f79b27f001866bbe9d721464f48351a1614d3245e17ce45b570aa706324a98b764f0fcf836192daa22bca0d978ff1893ecd37d2e4f29d73af4f41f859a51f72c180df2e15f954fcbc3b117c2db4f80f4b0cc1e46c1f8bc6893be198648fa5b558b346745a6755bba65c9833fcb1fc972a36ac36a8e0834cdd620fdaa250bd8f1d7ed94cf86703c5465b7cdba7e5619f1f172331a2eac270e54d29ba917452a10f12a3e155de48b6531eaeae974b7cbd50a68b59b86d51f0aafd4e8148e6eb4ddd7eb5ad0b8cf9ea3efd5d1bdee942ff49581c2bdfe5c262f857ad466b7ef45a45f0d0b0551c40badcb9c3fbc36a9f4717c2c2a8debaad06233cdab57ab83ec91ef5a5112c79203ae47ba28d7c147e34c97195cbece96a519d168942fe7cc90f82e7cea39198fab (by decide +kernel))
    (s 99 (k 7 9 15 0x109fc8132a35323ac140b9508789354ac1bae9e4471824c8195b6d39cc41531db15ed696dd2cd9913026a34787c94ae39ba71e89aa8d73c5e8c36a5394833849aa8c76f9e94ca98b346521b56846a31ac148f8c1f8bf50023e1d16b97eea1127474d9689e3d72a72a6231668922e27051245c46a31ac9fbf7d109f880693391c341e294ff14abcf386e88b30546e740a0e6e9c674e05dc113667e78a64fa902f05c87c3358be880907948662f664b30e6095f4a45ceb72db362479902f079910f8b22ff347b256ba51a15a77b8ed277da4ef71e2d16c902694c323547e2d962d1604cd9e964b77bd1eea95c09ea81746fea6ce0a59babad96fd4efb1dd1d4a9e961cfd7174f71e2e9e83c18ba7a1c0516e5e2e9e03749f335e9b8135ad166bd3710b7da80e8b15b83218ed12e7965de625e8b9175314c939198f3345c916e8313ae57253f8678ba7848d2d62cc6fa0ba5b330269356f755bfa9b246b31f9ea975a2dd7e916c2d5ae8b1ccb744a132a45ea44188f3267e65483581351d299e33a702e436486daffa0e2f11f0d0b (by decide +kernel))
    (s 97 (k 7 8 15 0x10e9e45c5255c47f9851b8136acd4b9f7b919306885030323cc720c51a8b51b853020f3948d6d5ba610643fc72eb95ad8b9531660b67881af0745a247bca48b8d6b9d3c983dc29ca419491e634d592d268fa48072c59ea8d783f1b2f9dcfd56536f8be36a7aa0cdcf6e705d32e46a199afc7c03acc8b7ea81375b3fc7a582a779a10c49a4d7382e5aa7f2d545b096669325dab7ba9b771f84264bc93661cb1e96424b31aa516ad2266ff1d131c29ae7ef83f24eb5be88469363935e4f5bd734598d0b (by decide +kernel))
    (s 96 (k 7 9 14 0x56d7a0656d2a70da61db14c89c247e1a2d90df8a1dc2b468ae3f1a28df997bf471c84c22cd6b42c46f0457144c9b2019176a79d2d2bc76a07f9e8be7f001f2bd24d7af2e4b50858532daa705e1917478fd5059e48b3cade859e5bba523d4a1eb4787523c5c16794a2da94e772d148645a2a9d169be73005b5391cf524348f4cfe96b42ce9f25e88f5cae72f4267df562b7a42c2988cd6ca3bc279f6f04cd509f515a9119e28b703e2a9346f45b262fd394d3a603516c56db4b6fd679e3d09c16881ccb449bff7d90d68cdd7e8f3a019885ac8bb50ee1475cf21dcf307ea8d615e8e14b6b93a2fc6d5dac1dd61bc97d369247f8467643b599e243af1e679ea86f6922cf3d5fa999cf382cb691ea9a2e6df8b2db0723e4bab05e182890964b3e6c9fcad41cd9f88ad330744ef7235796a913f0f8913220f9921f5705a1354c9c17cf83c141586438724c1782a64f44d103e49f5689f19978991053f0c4f168f0eacca11ab8ba4f141701b1591ed1ccdefebfbf4f8bcc91fab6e705827dba911bad0931ac52ea35a66581df548765bacb03b9a90fb2a742d6b2cda519f91bddaecb6f256bae745bd663 (by decide +kernel))
    (k 7 9 15 0x19b27f91aa8c5bf645ba0c145151d474c46359281d14512873a614f2d1250a7d588c8b75b205f3e8bc0c964bac17e7cb30e6c9c0e59aadf47e67cf51637abc190cc68a17bab8e1614598642b86c311a1ca52bdcbeadd2150b1dc03385c03c5ae50b917eac79b261019164b95f4f4549cae1961a8f8614c15d739d9f4b0ce26770efc424e46a241982850174645b64198a1ec28c070d876b88051c3eadaba4d275992928734a2612857a3045b8f293f5b963974850b38786c7eaa2f060a6df4f05862370e7478a4d80351bc5e1cceb4512ee30107ce8168b72c138dc68298a9dc49e9f4409b08ce4663f1a3eb2ddcf2023700b9f6ae79311274ed5cf0a62341a251247e3c36ac952899a772c1f8df9d2cd0a6b9619d5af5e8d72fdf81776491c2916063353691edea972bbf0af2e74525a2a1fc69e8806b90a7a3c9976146c30a69b78f8a55cef53f05ad133493dd56f2628f820dd5384bf58e7b9a7a6eeb5fbeb5ae149509a8d53f042f15ae58f05c2f9f0aa37ad0674cf2b7d11e66f2da979f38491456f4830a62364e28cd14299ac1db275e5fac5e220fe1aed93de946b598d0b (by decide +kernel))))))))
    (s 125 (s 112 (k 7 9 18 0x9c89d062c7fbccf010d960a47bf21f6fcccbc884bc25f9d976ac78599cd63974eb3ca3e4ab324249823d1a0e7369d3c39d2c8cc7b592906a1169dac1639852b63985a787329a0716f696ac8720c604f54ebd249b2c93871aec7e9920b1400c5367cd4a472d586d03d8c1fe76b967e9f4dd6744aa0c00c86dde0b78839bac0765b0530d9a46f0658f4bf4c3714edf24f89c6a8d2b0e669b4d0b380c180d46fb5933d5300374f466d7eb6391ea9d7a6c615f8cd6a5f5348ba5e674a140218c95b907915acde628bb563a770381315aeba77c9d3f33a6620f15a15c8b4188c46931328ddb9da606853818e498831dacdecf6c89f2f41e8f6b42c97ef33f9407b791e8332d42e3085b58e6871182ed685a347b248f6ee3c0660b442cf88469afdeb5b82cb708905a7d16758a5c10d13fdeb5d120cc6bcf16bc411e6941eacb734e9723542bf1aa68fc047d566ecae029d2a9c79af382f690da84e734b75ea884fc9913b4ade4790a95e645925abd875d20ae1ce41a4e887cccc6cfb (by decide +kernel))
    (s 102 (s 115 (k 7 7 12 0xa96493a7846bea8567df8c1689e8785351ecdb6f9368be175b971d25dc39ea62fa1f2ea8d77580c06a86eeedc142bb1f9f06a9c60b70542cb3a77cf1e55e24cac7e3dac16f1724a37ab5362b8ba2627b8d48079a4367d825dcc8ebc562b3fcfbd0019adfbdf3232ad06e9f6417a58aee8bbb26fbea8337ca0c4b42eab (by decide +kernel))
    (s 103 (k 7 7 11 0xb4012d0f96f82df41d10e76829d5d78a4310458a4af1480e16863b457471788d0757c2c170ad4b770a0a6a711ac1408d1200fd6c783f1f668f64ad667badbbc860e0bfe46fe4a17b1e4c8982d32b045a4d039016f4a85d6b1a6499f6029d5663 (by decide +kernel))
    (s 99 (k 7 8 11 0x22b79256ffbccbc5c54e60b58ff5e9e3803048030a37c53119d78a430e49d4e0e47de658045ae0eb31a2b4a932ed74f8ba74e603051bc808a119a6ef5c4eb59d685a0d8bc16d8d7a6030516e0af4ec6e36c09eeae3a1b2d7a066dbd4da2625e2c173bcc643e4c668bc66e9db3202b472ef630c89f40ebe2e8be58bf1aef8ac5655f2fb779b24e0806593200db77825cabfbf1acf95ecb40795bcd12ee0eba1eed2ef88a7eb2ad54ebe2c76c778bd469145eacd66d9005cfef0da6c12250182973d182c644b3ac4683 (by decide +kernel))
    (k 7 9 16 0xc906e49a232cd6b1e134341c3472ef0a47b0c490b0ca1f1c5528f8f2c5162a837a7c912eabbc93a187e7850b41a818689755df0864c9021361f8e142c29a8c469df07aa48bcc9d3750a6f5d0f19fbe150b916878caa6494accc8b3ad0b1192d248761f20ca4e5ea335bd515ba4bb82d61c224a1acd1bf0f65a65dd6038563fd72492546dddd992668298285763f1e0fb387405df948904ddc8a8b4cf64198a6078a45f29065582e406e2981d8f950f4c3a72d1f6cf32ddc4837d8019d74b042993d119629d6f4a5ce968b01f28b0198adfca24d0655e24881bd8d8629c3b2b28b70ce5033b581fd665a2d65c546e0dfebc2c07393af1489d449a37f591e29176ee24c1f8eeb64b25b99119e2df95dbe2d17847590fd7ef24e163b62f1481f59b64b9fde83456f83c53a78d67588f16dbd1e470da379d6dde0b86d0cf934c864eb6e644db3178842e99938f382c3345c55d7e99571ac49f166371b05e76dde0ce07de67d27ef01fac9d52dde0b88d82f32b445fd667867d479a922febc20198d1d3aa6d6ef06700cb0085fa95f0b631cdac1716619d1c291029bbc28931c9160cd870a87d0e1ba32cd3299e2cf44139da44426db7bfafc446e6eb476e8c49910331497706e846b4cb81dd6392be320dec7c5f8f6b (by decide +kernel)))))
    (s 117 (k 7 7 11 0x95ad7817357a76936fb7ca5af0502efc11da40fb590e4117d939ad5a5ed9266277af6a8b62b8284ea499cd7b5a0f1fbf33059a872446414cb2181331f24b96465e9b2da5fa79335cc3fa59571903b5fcb8365dac99ea9d7daf4b0fd375fa54529851b575bf4fa50717fa5598732ae47e3 (by decide +kernel))
    (s 92 (k 7 9 16 0x4a598ae6f853a41c251992585cec92c2af74bc5d1887c2e96085dd6eb3173e4c287428aca65961956593bc4897937580cb227e363aa6eb94ea037c89743c8e56a161455d2dd09e5963dd00e94b363b26598bcb335e2c0e907cae9a263cb1d532cc5e599acb2c7018395f5284c34195614d462a4a75e1617eb4024c732cd267d873852663b4af43c8db365fb137cb7d214933149d714a0ee9168d2b052832ac5274b1c8c94af0ac19926d64ba6d9e466eb914933e78b73f92f050cc16b0c39c2d9133b5a5ca7741580f932dc683b81e14162c98ac335a0e5c4e9cd58ea9ecd43a8d966341dc52cf90f23c50acab51b563905aacf66d1faa4c0ad670946e3575c261bab2b3137f50e60b60be5705b439cdd615973250ee734998541603248de43659ca958738521c0ab30a13334d570a177a0c9820185763c19a60fb3c14cfb16789714f33d2c7689f8a67e29579ccebe2d504b4fbbca95980db1c8cc6aba726e39d3c2b0c968685fe740d62572f95aa977149968391cab291e566aa25f2a9c58f3756b9e8dd214d5d93c44b928562d9564e857fb7489286bc8f6ab27251242da9d535539b832e775f275be9f951bdd64badf4f05f2877fce842cb980c16d1d54c3e5dc734346ab7587314f1730cf24897a1d2d2897a1dd6ff267d00e723a5d596f37d0d1a16492582c96861595789bbecf34f159f3b419924cb0e70a4ce141bfe4cb91926cfd3b65ab0ae328dee6e95ad9af46ab608aa0685d8f6b (by decide +kernel))
    (k 7 9 13 0x4a070ce1de9c26124dc851315e3cdbaa4999096755da5eba205d536791de988e5320855645bad84be44f7cc3701cb31e6d6ea4de455683ccbb7065a506d7a368f0dd80a8002f24df20721340b94754326755a174a757922d0687341a8741a80d9d5e95b29891854a56b982256c1775a3e2bb499c1409dd6ea6a6c75726037a755a16eab79d7fc82d33d6b318e4efe23304e8a3c5a305c8f60a1c3521a305f8885b73318132cd2b566a4306f4e548e8c3749a6342fd905e54dba1456593e22a942e19bd3aae0b1ae54ea56aa8b7489deb8adaad06ea6dd055e9793028b9ca8774a2609dd4720344fbe150d9a04ad5499d5705b8e142a52d7851d7e90a03a73c41bb5e22abeb442acbb54a7ce8f6f056828a7b542f085385a95b5621e9ea74e034ebbffbd154ef074e7559b267d922acc956aaa24d9f68e4755a0dd79bb3fc8528d48cc77933cebef75da4da04ecb54c2cdf2bb49172a75a0ef26a7deaa499a85766683546958e6d6973988e1a5ce64a17a8f324788c29d2ed66a7c552678951eaa179a7526f4317dda6d283ce722abd1ba8830eaeab5cac17ba026f4aac6b42cab (by decide +kernel))))))
    (s 128 (s 89 (k 7 8 14 0x26415e76ae73daf79ed71c9699bae07cb79ba05b25c0d29ae626d5713626e966cc936970f913801cd0815e6a3455ef0754d9f07fd2120e94c96a1e42733de0f4a38601c4d41a2e3087681d06bcfcb2cade95c76b86d174f36f77b8c245aa09e835e6a31182a943cb315b893d299931daa942d15c689f188d0e21386e4912f7ca5eff1c0cb2897bed21c727bc0b71a248884558274f1bc528dc0f0e0a5cb7ac76892c7e3549101681fcb3902cd9e9629b3c281cdc36a3e67caa90221f2c1fcab786d5bdc6966cc38e1faad1274b49500b1bf921dec739d3dc37e3f5aa970fd96b95bf9207f2b86d6f701b542df85e966ced32c54897d522f55e961cc1c6e6dc56816e5e24d60be2e434a7137174fc3d07e68bf134d134bf91ac9f6991be3234e190734e26c4dacdb882033226c91bc86bcf8b (by decide +kernel))
    (k 7 9 14 0x17954a2b7a20382c6b708341b8d42cd7004139de5e9f5af313a24fbc320fe4fce146a2f02ed7a0d11820cb03bb86eabe2d069ed50f78ed73eaaf37a7135f9c4d7ee0abdde99d311c2f78371e1af9fc44585301ba7af73550f4dab41b41c2ac168a8344b014142f3048fe2c06993052a538dfcceab41ecd05bb3746e059c4d89a0cccaca26f3029063cc52647b489f1f5fd70c1583ccc6b01a7b78828199ed23eb86e2c287991053c522ea7d51bd2b9170ac72cf87b8d29f99866b34237c3599c360df89c4dd3f464d9ae2be2dabf1c2ae74e25af74c8df2415f26ab872eb910af05d388d8bc09f8f9992d32fcc41a85c281895c96993cb25a65f994392c16c4de6747018a857274e0a55f335185354a5789a0c25a47b3da946e6a97af25d0e957ba8d720dd2b82b3741a94e0fccaf7cca0dc37e5e64f6e2c57854ad99a0d4a705c950d52bc519d355554a68b4df4eb4aa835e70b86c2988e268373dae18f69ed0e6ccfcbc5c5e64335497789b47d9604051a83dc32f046cce56d289d79b862674394f37c522e55e28775a40275e6a3aad0b (by decide +kernel)))
    (s 134 (k 7 9 17 0x64af725a3d7bc0e06917f5aae8f5eee19466963af724a533da95e074a54e19b3a437b860e713486cb13506bcfcb1194d4057b9ea4db2cbb4cf996ab70da9f99c4d023d29e26811e846a376f45027134466ce97d2c90274b458cd140be96a372d46bd328a7ef4188d7994d89b833482409ca51be171c59b5ddcaeb07f5fa7d3acfd375b86b516e496ac09d97eb19f5fe604d29195e74590fabc53db828e37bb367d1344bcb711a24c2d3e09b2b3ecc68925f4df3b904d0bc0d2a6abcc222a9531e6496a24f37c1af71ac93e9caf746cdcb96e97998d47d5e249be1ca915a86f254a0162b5fa59b3c4a572b499a8d49b64f6fd7827e2522f7a06f89c4d967b4bb9503361c0ce6bf39982dd0fca1cad108b82da2e3445db9a5732b32f795a2df1798d5c070da8ec649c3ce6ef524379496ff4ed78dfe494e52a3227b369686ab871bd29ab3c56bf5365b3ea1b3547ccc2bf1b253305954a8378c91fd99bed3a3dbfc6c3819edb2a24dbe3b4c4d8ce8fc7b5d550c97cfa795a2eb32f751a0d424a45b95e54c668b72bdf9b1d36d2a2dfecf6f25c3645b0e06834287b6abe4b87e39fa6cb89b57b928bbcaf2b6b86d07136af8eed9dbecb25abf4fe970da0f59ca515c3662176b8ae1c2a683528bcb8d44044dae1b12fcb89ae34f8acc844d66251841f1349b71360a89db3a5d3af77bc59c4dabe8f4195d0c467b5dbb640992da397725ad4d55e854abe34a59614e524b429f9e4b6957b8b3a5cae862355d3c2bb3b3d5447b5857e976fe976f433db0ae1fc6f14f5b5d551ec6152be1150f9df4e55aad2896bcd47cced2f795e05e97ce07b27ce94e52a72ac299292da188c9698c72874a2be5235d56a4d0b (by decide +kernel))
    (k 7 7 9 0xf699c1bb0f483781b26c8bdf1b2f005a8ef3e7fa6aa867b65207e2832ad467b54f63e66c9da4afe970dd292d92e976bf4b87eaba192d06f63326d9a38cd19bf4c9b9f28f25d295ec9b198f1b24155a93 (by decide +kernel))))))))
    (s 112 (s 103 (s 101 (k 7 7 12 0x9990990552e0273481feae79001a8c09b168354ea4f1050278f9ec66374f12ea7f3b172953a939ad928368fb1c334bd14fc752196ca4734f7781f5a2b5f018a2c07ea0bc1ab0531e305cd295ec849a26722d46c5ad629023d14f6aa747866371daea89796f20e989cb6bd11bea813d502f2cc99aa13519c8dab649e50bc9f467942f275acc683 (by decide +kernel))
    (k 7 9 16 0x6a9de2f0c880e72b48682944ebcd12d7a1fc72b7aa15e3d1d2bc3a08f93497a6d5a0e72647b4ab0bf141b85fe5822344b9be16a331ce7540fc3f56c669c3cd9e97abd54951ccc39ea857e33af52c4038870fdf55c3d323bae1e46ab770a7a6bccf69a9df859a40e47718404c164d87c1864a75e615da9e99172b57ba2642f113217874c47f9b1c9cac2c090bd36ad0669ccfdf64659a4070e9e8b2386d3bec38e133ce69d71bc2f2ac0586c85f6346b48305a8213ae1cac769b73bc8785a245f9aedb42b873759ca0fa9c17851e3245badfa1d500f3f2644c14e8dbf6753f4ea80ce16ef2adaffd5332c8b6dba70a12a9f4eb525db99258213e523dd0f30ad7998e9655c994c0566973e95af0af2bc2ff3679a74f1ad06ac8c2ac7e3e1de45bbf74c9a5680bd5e35a53bca0f03c06efdd4b44ce158e6af85068a15e3a533e954f33c2f0663cef2944513a0c968971efe32a70a05e5214e76b560923c370e557790ef74aa5135215fd6ab52c19bacb0588ad7d4853aac5dfd24b95322d26e9d3bc365db7442859b6dd3c81162a5b5cb9aee3c5e9d4cf0ad0669d3d688fb3e8578598d47c986ed7c2a9c2c942f11a17e568331d2c9c18e4d7dacb10ee7aad23e462381a6d2ae27c49cd719a70b3190cd247f873c0bfaad7fcb97e79ad1022d680074a479a6141e17395a34a0c09a305c945b8568e25c7844598e1681ed6897a522dcba591ce669019057e351f0d8b (by decide +kernel)))
    (s 115 (k 7 9 15 0x3d2179ed21a2a7121cd20a7aad00ad44957eace6a778bc4947b5cab545f95691275233dbfc76be2d44664852a65e87daa55e627d4f8dbcc9f962ae983d898ce0bb30f6dd767f4993a18ade4af713990a99ed41e58256baf73250fab42c060b39202323c520936101e787eae1fe34a63b6ce41171d56cb47a4801187b135d268e20c20d0b3acd48f378e5c60e111739f1d242857e5ee90189d07693bf0e635982790e93bf07626b7531992bf339780c468342c113e165fca430260372f2bc529de529dd59e5196896bdb68b1f980c531782adf93a9827c59595623552fd4a9e4cc060b048a6cb8ec683a5a54e71798dcad452956890198c1415b982e8e574e4c41a16895618dcadf34943a33019662f03fe718b47143b1f8f6b0516fb7d26929cf4e0742d1c3a1f45b6709084e835e7c3 (by decide +kernel))
    (s 101 (s 102 (k 7 8 15 0xa56bc548f0da27ad7ac8feb05b45d13a6c7d491fc4ba2eab2534b1339b418eab478975580d958b8adab8eab3af53a156af81a9d01a6afa3a0cae57e9c6b13064b5182df431d0896c0e8b34984180ef284a356abebde74b2a819d76304eb98fcc7307aa711ba0c06aaa297b9892948bfc86dbee9df072ae3aaceb11c269646a729b35e2f3ae8711bae0d92a9e5be5162cdf681df265e8f94eb5482d9354ff78af290ba0cc7c3acd5f0b4761ab5214babfeb33c96a9ccf45a93 (by decide +kernel))
    (s 86 (k 7 8 15 0xe4f003e24d897c8b1a258bfcb6d42f260993a137322e53740108b49b2c7cc8d088be24d90bc3ac8314cd8f9d3f0fb9aa9e599b8abda57aad953a5624ce988cb6817948b19295ba45bd640fc12bfe7159e5cf74ff3a2cacf204a4ac817019e794396ae5a8d2b3c95e25db223266192ee20b681391a331ca50a4525cf578e2384eaa52332db4df888cb2c09b960bc72667928fa37f528c8b4cb46e04e46c5b5729cca17f2e44cb3059aa3098aaa347fdcd51919d1f965553469c0134ac72adc7335dcb6ca6409a56aaadd54ab26624e5287f0d227053cc1a61f76c9d1538ca1f459652849c32c9f7c4a98170943e5365b71a97c26090b8ae12edf2b01e0d03b1674e52a75512f0911933fc81791b5634d26cb03bda40bb96d983f4e5b6c312d685e4663 (by decide +kernel))
    (s 82 (k 7 7 10 0xb6e9de85b4b99a8d72179e102c6aaa4f2bbce9f794acd6f2a41054f810e8b95b3ee549f8fd62f1aee956e235556f5789c870965f04cec67596d02e2df545bca549aa2cdcb218ed025e54b2da05c1688ce8698968ca9a91ef98b30668bc9b1283979219d7e5eab9fb9026891cd37d3c80d64555c0d8b (by decide +kernel))
    (k 7 9 15 0x4508d2ec13b734aab25b47a1eecc1b2bd334d1f2365f186d6386d22edc4a7aa00d5b9a227f2eab15b51181e2b639192997c38a60e093ac69f8ed357f2964cf358390f399d369b0cabe0e234a3e8b730db05d330ccf9a8c0b440912592e1a5cb19df732c9a487accb2c70e10bcf8a5a8688b68c7381fa91c4603026c5a2d7a5709b5784d6ae468a3040b539eb347729cf2b039a54f4546c5813e551aa34de9a93d564d5729019d1a700100e7423bcd1e07326ea279eea1ab86635abd4d203aac92ebc2c9a1e8c2183902a07c51bfab5096a3f1d8d1264640e35d8e85dab1d99abeb3cc69e04489f5911d572314e06a03b2b1eb2d425a8c53aa27c1314e335a0a60ec31a7e362cd234bcc8c158f2c8d712c958f538d049b13c66351538d2ab16fa11fafc01c09a939ae53c076a50d364d643929648d34ad39d9329b44e925b9dc96fd745ff3f50ef57caca873e1c24dbb24398d34e715ba8d7abc088cf153d1f2b47f0ef2944aa7366e9fae5629388ca2c07094e32bd746675d8d16c9ccfbca57d00e568b527ea645251e8368fe1ca54ec9aaed62f33b2506b0d47c3bca9332f962f33f1ceb41bc7521d7afd6cb796198a2c0643e596f57890f3806921954e94f9792014b1a796303aacb9e3aa94d87a34823579d68fb73628f13490f86ea34cc64a4aa3bce9ef3a7acb577983f840e59873bca9ea12bacc5f2305058ae6c34f0d460be7f2a8eab2181362d6b (by decide +kernel)))))
    (s 119 (s 100 (k 7 8 13 0x1294eee149093bf0b2db45f2492a3750efc38549b875c2e52b799e793cad60384f395b8b2f6b22ef235473cb1ccfb2d3fe4cf01f9b2d99ed685aa41b2cf3978533c9e586d9e2d14c3fc1460e3372d143b8b07875ff244097afd982579d1b37da07f4a70a8ebcbeae282fb2e725eaf2fb4a7007c34afd369123002e535dc940fb66a752615829d7b263f52ad37e1448cff36782d061f50530221683 (by decide +kernel))
    (s 99 (k 7 7 12 0x502e0b458280d12c4602cc8e6bd583a53901701ae7c822d36d1d0b5543e6b526c983f93a3812be5d09594a77460d6a3ccd118f3cd48a54cf3af8b75c68b2231ca04d46c5eaa51118526b5caca9d7452aa4c06a53941dd227f1e75bae9e042ae244444c0d46c5b8f5403e5c69e6cd36eaf161cf57e8cf91c2c00e010288fd40fe58281f0017474342f6b (by decide +kernel))
    (s 96 (k 7 8 14 0x1cc248f300325e388851eff25c27305599cd3399655f662f25c6397aa67eab940e33a5d59cb7ab61a57a90a24d3cbf392e2c49a63d1f678fd9eac8b42c068339a67e3e29e7eb41c599f4b9590dfbccf19b37f8c4bc2d52a9567d667b672f8489765d252f3607006437947bab21cacab1149aeed5494666c0e25e034190de3fde678ad970b0ba46cc3803850663dad17cf54f842c4e2749a0d878aa48bf18a0f8b83fa8921eb4594196568b22352f27d9674683f2c067340fcbca45985ad52a922fc38dd6929f1cf12366b585e24fbf9f1c6df6659cd01a0d46c58a977cab3da6a100c46b9f479da6ddcf51964078a4d9385113c6068455a0c16cb8900dbbcd89414e340635afe2bbf0bf1a2c5fe7e284c344f17070159df29cc9effe6c72d32259280d46c5a93 (by decide +kernel))
    (s 95 (k 7 8 14 0x260fd901baba81603cb0481c86c112f820522e060a45dd60b0af2e6bf563c34369bfdc2bd406c7d4a5fa90ae8735a9321a579f7cc8528bb5b3e166f0d1674e922b48b0a0a7c3878fd45798d57afa6f5dcd557ab2bcf99802cd5149f69cd10af9b2c4117997e79709a192c973523da74ac960b7cb1ecf7c88c8be1d977abc2c5385b58a734c34583bcd23fb0c0b4dba98e71786d3acac4743ab01da81e1a1b1d49c29de8a9b4072a7588d92c9d265b406c362d07a946f4a0756f4b4b801589a73b2699f5ebc068cd328df52c4c4b9ae16f9f0d0db6a523305f3e801ec4d999e58e60cf354bd14c98fd42cc072a45f4665f2b97993e40625d9749039545ed903db3d780d19c34946795a0f46998523dc1ef4796a31c40564cf6b (by decide +kernel))
    (k 7 9 15 0x59ac66949b8a4b9f231a4b9f23c99136cb9e4ca4c8e0bec95e740a085305c66e5bd68344c97f513f8b3c9a66f1e7932274a0701aacc7cb3a6053b5d78b23d8cd9bd8684d12f8f1e7e4e0bf194d83f8feac4ab7e0e734e166cf4f9c9dfc273c58736cf0ea3ef89f53e725c76c1caa0be2dcb22e1bbe02a552d4c97d924e3c49aa44952ac6a7f59960e9faab4959a42bb2e13040281eaa339bc31536f694afab01be40fa7b49cd467691260eb332ecffb820ff3f2c112e6455e8d2ba481e9255d240e5505e640fd7fded966fa34ae86e81264cdb397bedca6c91fcfb950788cc0b5248df3992615693526d33aee3ce143453ae548a67816a4518568301a25c53a3b4ad6036cf2bf2f856a018254fc3ef33e144f35e3dc7658a80cd9e960a838917cf51c52cd86bdfa78522fbdabb4f17a5873a591d2f1d26a1d461598c92243dc5499214ff953857aa25d3b82d466254cc0ba4a3703a90152fa5d2b9103d584d973427b56082a330487e97c8d50ac4982a37266833ca90152f75e225d3be28cc0b45639929e0097c5f8f6b (by decide +kernel))))))
    (s 122 (s 99 (k 7 8 14 0x4260e43cf42356ee69d2c532dcb6973e2d0a46893eecc44151965929381a53b9a09d2d468a369bc4c53d503cd6a93e2c8bc503c80042c09e6db3fd428590a3af979cce9da4400c56c7458641739966cab247b05b2d80d0af6312e168ab77f251f1565f988cb38315112de8b8f23d0a473586d2a09c5bd64174f4a2e68917470e54c47092004d1350e251081a53ada1c3669e948870ab88e1204d4635e244e881364870cf35a1c81f1645bab5764e8c8ebb547cbc598d6b55b07d3d2884a54b90f53bf4b4a51e2b77d055d4febc5916cba73a23a24828f88c6e3 (by decide +kernel))
    (s 97 (k 7 7 12 0x42428468a569a9e1214d58a44604df23de11ae116745b24290703ca47bf256835a8f1707e32583e1d0b2ca6d8007c551d165b52f254bc490303e2a8fc735c20aa34462cd468114f4b513a6b422e23a5a198acbbe245c47831af16eea782eebc424c3686d16f60ea2b501598d6b1573f0420c2db80a9a8c40a7542b31ba96d02e3dc554b8d6ca6351f8f0b (by decide +kernel))
    (k 7 9 16 0x1a40e79cee8a2dc0623440e6983c4735b84708286b87b5645d66d786e7e2893a7885311a0ed5481e1c2406d5693cb0fd7838f07e364b1c2bf9c0e1b4f2d4cbba2e41b406c3c1a65f691f062bd9f3f653303e1836180d9633e5a6d23e6607c311cd6eb4380534c703a28b7d39d79fc0c6390afd98501f64c1d7e5f011a0d0bc1a3c45ab4d4f093c856d5a2078011faf1c41e5460b0763f16a628a34481f8614cc6ea80c16a9f8949b5645f28500fca07f280d47e33c9e4f214c0685a2c24e9ad04e8f1c978e470a6a731a1dd2b12a3810c460b4178709e2dab22e106000536e47b1f8137d460adc35e105850b725538288e19164331ad60354bf80da40b6b96b4c4a3c30ae458af8d468a75d69524588dc6090be146e94f5c30f17072d4356a981a948f1287ace9b508d16aa56823f53cf1623780ad66c1251b51b5645c2b4ac82569b96234b6ad3aca90b6ad36ad47e354891e4410d33a789332b431ab591767d0ad4663c2d32d461cf07ce5b78f73dab8ca5e850b232cab3c78f6005820360b0786e588e060378e89e3e01e7cb6af1563941c46a5ca9e4f999eac0ee99e0d461cb95d3a1603c4852721cf524497c5711a146af182ddc8b890d245f0dcb44947e1669c29972311b879e5ab348b731856a341813 (by decide +kernel))))
    (s 125 (s 102 (k 7 9 14 0x2f5c2bfabd106b1feb33c16a0d3516ff5ad603daf148fa725b6f9790d3d243be9feb32d9594598651b0d8d68d116eb7fa6bbe8feb01c23dc1366497383349addc8b9cd0ac6b65b51e02dd18d38cd4483585d33055bf0beb3acc68fe6c6d709d0cf0d7622d97e9d19b5997f9c16bb5d269214cc08c0cbb5a7301e24e84733e9e553847c19d685d250f5563bd32523d0f7a0538792b4c3214deba8d163baba90d0b0cd2486f4f07a94221113161a85fc9c17896dbe4e2bba909a608572ee1cf12d901e4e2ba2192ae69e274e1cc89a4d164d76a0720b6e6d9ecc10d0736cb0d969d10c948eea57946d09b65b2c37521a16158277e9e0b43bd9f464598e8b0cbd7b503a1ea93a01ed43ba8de9853fcc5f856bfc8bd0b11ba91028490a163c51aa739b9780c122f3b7cb872465655ce4eb4260a740b979d37382e24e1a244292e1585391ad98270340e1b4ab8a70366bb0e3257f160e9c462ccc683 (by decide +kernel))
    (s 94 (k 7 9 17 0x1f9bbc528dee892a9026acce6ad714e3240268cf2bc58ea9c3c0bab3fc817cafeb32f96133ec9b8fc99e035cf6a071aaeb1dae787d990d0eee4149ccabcae12bf2fb1d97099a41a9de2f5acdbf2d641b997d63941ab5a7384d961ced25569ac9968cdcb01c2a30eb890a9f6d978a70acd06a7252e7b774670c2ddccb7a23741ae32ac14ee5423cacd616d729f2239661ceb304ebfefb53676a1cd2b1ca77b2f9559a492fd59013ae75981e640bcb34a466e5be5f22734f568cc9980c160f05c4e5e441cd2b0499be4ebdaa37127230ab1a0e73f799ed9cbecb014bc40d9e6901e961cc14388dbae2f1ba2db2d2dcba591926cfcbd52ddf435196db7e9061598ff222c5ac8d08c8bc8ba8ccaccb84ceab03fcdadd761e9e5f65dadab77a4c0de89cc76c019af4f2fb2c06e956f63efe52627293498bc777f48cf2ba48ad83fde14c8b41a174a47a7294fb897466736ebe5ba46ee0c9bed554ee0b416c0dc7758264d598a51b88614a37ae680529dcb2d40e16539434660b6c816c0566e3baf2b1c98d8aed245b2bf52c91f65eaba50624e949885d5a3301d29a78aeba50ee4c1ca042c062963c2e3438a72fbae2e878aad2ee85c0ec7e3 (by decide +kernel))
    (k 7 8 13 0x2d369ea038823cd6e01c222e93830ff1c240fd94be8e5597c28512f2600c4683756eeedc28ea15e1e9365c2bf644721d277e0dd5dbb0c3d8e6ba4c245691603cc85312be2f8c9d00c16c7a331aab2633fce16c5e9ccab95a3f2f0188d0685a26e8ce21126784eb831c8ce55966c341e434ab11d2dd19c4617959cd34cb70ee4aa58c963971922f085a0c066903b8c2856a03aa4cfc2cc60a8590c09b2a8d5b1cbc423e37b0035adc1a43bea90c0ee3088b42b4ff794a730385794be40761ab41bd3 (by decide +kernel))))
    (s 128 (k 7 8 14 0x34bd1ed0ae27a67b415e1ed92e7b46b0e763078baac06d5ee735c2df9ba4e81413af2116e091e14d4fabd4d5bd341c67af24b5fe41591f174f5ad4c735da3df4f5a533d539b45f2ac6817c5f2f57f5e168b9eab8c820cc6904e44ea3a50e3804e160dc16a223f2e940fc3d4615b2d2916c4b143b8805ab5d59b8cd47b8d08da67a7ad317ebc2f8b11a6c320541f1029b722f9982c140f5f96091ef87825bb913b30139119539ca8fab5e663c4c5e0cc3ec61c00ed33b2f5609d3cce0cd461e94fc7096e3b70a61d96aba3e644e1b63203ebc460ec4d749d3e5e6764c29d7648534e79788d0779a3b2deeff7e023f9ecb7011e8623950add2cbe791ddb98ff34c25a9cc2863f39447a2d00253be5ef94ee43c180d1691d1c1a011f56bcd0b (by decide +kernel))
    (k 7 9 17 0x52af7339295e4b97d0f6b4c89f47dbcc99ed31d5aaa1cc2a85fb5fa6ca8f55a9304c1e4741b50bf7a05e66485bbc8ea4cf687705a441dd28c34549a8d17c94208583d29ea8a9b315ae5ed7cb0bf545e5c2fde80464b4cf25a4351af3eacb6d640ba0ed4c0aa9d499a54e0c15538f31516ea7b4e9fd5916a5fafe4d21cc980cdd283b18a88d2246664f6bf1a8dca438ae5fb5d2af3d4f8dbcc992dbc833e4e93eba532f22a5c16bb5f8ca9b1d13da80599edda22d8fe42311be12bede64c96c5e4b66886c7527032543a5fd946f83156e52a56836196df2bc417b5a0daaf33ddd116f9505a6daac4699402bb5993f4928d313d294db9a65dba6d0a695be66b0e99ba15caf6b82d06db7caaad49d0ed75383ec8b7b2027d902fd9c1a651026990a7a923e0e6b5278903caff503e819330ab9788d074a049404a52d58654fca974f3ca50a7032bdf280476a83c193dad934a235e7d5a1603 (by decide +kernel)))))))))
    (s 113 (s 104 (s 102 (k 7 9 17 0x4658ed48bf2acf77d86ee43df970fc06365b53e60c2e0742368dfaaedd8016d4692bc4bc0e4f6b0731d8f954e5467160644be8c5387338ae1675f0c86abebe28fd58acae9f07955190c73a3c50ec69925166a3419c019a2ac4f1d0e12c782e4a3c31a321f0f6b84b9c11e689d77145a36ad4d66acdfad122d009364d9c830d16917572399addd98d5899ee5e930305beb25ef39db8b97f58b11681e40eb1e78ccd9adc6b8c8b057572e05a0f0be5c2f947eb3752a7ef82e6681f499ac8b8aaa40fd5c16dcd56a9d2b0479e670fa4cd73340febd6b49ae322f6b1515b39171c99674392bcea99d7315802bdcfd227e9da8495ce598a4eac18dda12cf9f0f1e209aeee4f0ad4cf76ed4ca681f685366b27643f5c96ee1247e93618ed8ee87c212c46c1e94c5d723df0b71e1352c52f91af1715c7223314e5dc7afd78cb33caf0663ac9ad82e323cc142e9360b31ed7eba7b2b9053f1aaa1fd46bcbf1fbe32091eda9098a60e3598c5337c5e293ef8a635ae49d3e4795f8cab148df44791e0a46bc2cf23cdaf15bbb2f97f5ba44f0db99139c8de24cc64365bbd72e3218b34edc0f4490f0b95bbfc6759246f6ca0dcbd2e56291be888763d1a22f8e246b12649910598c7239fe7178274f93e57e3468ba90576ef05eb3e73044e574f76417b5d8f8b (by decide +kernel))
    (s 94 (k 7 9 16 0xc490157c973a1d9f53472064fd5525432b1dde2b228634df22b5ef92d15462ac0c834c466ae5c06b97b1f2f1f671195a289c4b15a2784b9374f1f6711958ad138968a5453f11932a548b9aa572af5d8c8605e8e66ccd72688f731a315b47852608d062b456884ae86e81e20267eb47cbf6997315a2b6150e234acd7812440f3404ce0b15a2b4468a27a6eab991a63cd013320aab5ccbed302dc7a97bd72e5c822ddf79e2ddfeba51663ced384fc93dabb4b94e40fa5c89ced315b2219176a79d3d66c8d0e14cd6c8d27dc8b5acd6b3e3b846b73056a1e496fced4540f0332026959a8112f0c8f1c99a8704b11b6443d18aa712fda02486e352e15ef4532e05c142554b9aa89e0be1aa8d3549d74571a975983e32694bfeba1c6612d791ee66c11a7c9c2a57f5d8c688a5e6aa4346668e9dc6f5d96e9a3d65b9c1779bdc27f8d12b15b4706e847899e0b78679166a5c163cd898297937a3f004f2a5e1cdc94b15055b8970d1540d3c499c5dd6e94ee242bc72e7a81697bd10d82e87c913d4b74f17631571470cf1664fc7c9dae0750998bf8f758acd71581c26ef1a6a92ee09daee5c064a27a0c57c664e87c9b561830303f6b9a529321cdc84b55bff8b704fdf3366b22d8f335bba50aa5f65f245ba0d13a78aa57b422e0689e180d4ba513cdbc6615b999c39c64d207d27b9366082b1d5559e9334be46bd3324953e01cecb04db9162a49a18c785666a50ae341a564983e802c960a0c99ce6540b9188fab (by decide +kernel))
    (s 90 (k 7 8 13 0xdcb9e07cdf335c6082993048d3626f7ae4eff9b9799702dcf697a02a3f0626430575d2a387791058af177a1a2802c123ddf22cc838d1c4180a75c1fa974c16f5d0c546fc60fa1f0dd469b13ccf97956e61dd73643b4483956e6492c79a026723ab119a9df997a2181eea4dd14888607b8e32edc7204c0f1cbb73bc0f327e3e2ed7afd3dca521de408cd74f0eeeae5c0f72c4b4503e5337d250eea1ddc809817290ee23d2e86e579bf6980cd22decb9794f980f5da6458a75b82fdee7893b31ac12a049dbb8c140f3cb960912d8990d4b (by decide +kernel))
    (k 7 9 15 0x18a6ba72ad86e9e8f85c1a96f7c2a9efcf154a168bc0f79ae9df9b678f638922ff1d8c13c90e7b402f49d3e1204c476bc7e3c78d66b603971be66e2c8d4bc27635ac06b677224e2fcf892a3ae3c4013751a2b7dcb0c66e928e64deb4ae169b9af505be25099aab732353b2c06f8def2663361b953de0453f69baccda1a2c2bab0801cd2b52e521dc982312d55d7408d3ee3405bad42e5598c73b5f4e7555c86caeb352ecffbe8c4893712d4ecf266c402dc68930025898cda212c12a352c120911e4d9a03f69aaf1655bd64371c6d99ae7153a4cd71e8deb51a0c175110eb048b8977e02a366b027b4e369a74b8eee146b9703e5297b8d15fbe12398734cf1dd5cb8171b639b9625b660f7a7ee0485c272994e579481784e0729e180d36c77848a5f9b4c0b59b23b1a96291bfab4f902ba7d3d72adcc8196cb0c1327a31ce9704d98934adeb3c95e3952d2f05ca3cc704bd1be4155b9538456c0554beadf98287753c94080757a7aa893ed75ae35667340fd902d869581355705dc115a95817882acf1619562ba705026a5e1311a664e74645583e33097adf85588f13382aceb20df29862933812063b4ce45e55ceacceb950559e2c32bce846082fc3103a12ae73acc9816291bcd52f7acd5f9e3e3b1f1683 (by decide +kernel)))))
    (s 102 (s 116 (k 7 8 12 0x162e534a68384f0785ce5af24e0ed5d9f24732785304dab536af030f92c78e64829b51270624f9274eb75f57e365cbe0e14991628d067496ae06ad2459a8d066cb03e1a64c728172ad585775ae69297c9217439cd17f0e0142e499af9375e3ead4bdafd2002f34c5e002fbadb2ca6742226779a63b95ec5838424e1cc8c70a74d5e14c68585725964ef64b042b1d0c72acf499727d2d6a656a7d4e28b348383c26a5a53 (by decide +kernel))
    (s 100 (k 7 8 13 0x65bbc86de2bb78d7162348fd5b28d1142885217a7dbe9287d250f21e0feb32d12d4122244be522e726b7068df7ca656175a7329a47fd7c39cc66ef6a65dc481580cf32415da8d3c433d4f518ad00a8cf1713d4b01d6518b401a2a67d052c29c2d59562ae3154f83ab2a0aa9c9707c3b6f0e918096a85706a70953f4d65fae4beaccb6553cf214d4d800c8745aac92aaa85351b500d84b925aac214d46d4558aaa8536a01a0e959bd102d1f84b4c968281e8305920343b8120cf9a13325ca1e8614cc6a329be1e8b57ea46f45ce54f3ee3429a1a0dab45f247c2fad15a6b93a38c5347a4f1c87c435d248f45aa4e8aa8d336a68f5685e0ceb (by decide +kernel))
    (s 121 (k 7 8 13 0x729413d8f11a95e8b14fdf34eb0287e34588c344929d1e81d629d4f9cdf43c74a1355bd1e94d4684d9bd87e392c2984d1484d1255eeb367227e31485033c53ae45fd7bb8ab1f57b4ac48e5926894ff3cde99a1c96d5a2755912ec5a274c435a275dd529aba53a2c26acd2eef961dd7e3c1b2ddf5349305f391a4a09321e64123cf149294c49c8f12bc191633c9170ab6e43a2c53c166b8c5919570b9e458d06637862e289307758a60e37956d9f5ca60574b5e458fc79942f8b61c9a670969ae5739cc3205b8e332575a243b90ceb54c1cab28cae525070c95723f512e4362cc6b9b05dc4a73f9662d126c323de4663f593e149be39d2eeb1ce9f88c46ab1f8f6b (by decide +kernel))
    (s 97 (k 7 8 12 0x24ce47e4c9e67eafd247b1fa5f21798c937dc8f874673200b0bcc68a1e62cfb5fd665a385b43dd11bc2beaf48f7f4d8cb30b6dc939598c2b24a97569cc9367470f85d7225cc615f57d60305a3cae9da88e15b2b1ccf01d58cdcae0711b278534589835c89e8c261b1596674fa9ab52e8b2c89e017247a3e19242c29ce71699d13560dde5993c010f06236e811490e06881c2b65fabbc43f2490a66552598cebc5d68bc232c1ce90b14e541e4e6375a4b57498bd92c3c1b2c1cea4f750acc64315d49118e25458ae1352d8b (by decide +kernel))
    (s 127 (k 7 8 15 0xf4fa6d9fa689fa459d264f93a8a4c9f07b5f5825ab0fda019a7061e7594dc3c4f62db2248f660828c366996674dc1a5a8a35af61f2f5723a2c26b5e3916e6784d6af0b15fbd16f5e8dd6807b5916190ae2922b3b5653555abc2d06ea25c96999f774cb3751562e8b1caad77a678d164909b23e1c8d13cfbe345c9614d9245627337ad39429896934884fead461362fa16aab4ceb98e48f3e789f72bec45e4ac58e6f3f0992726bb7b9758972cf929348f3afd535c8a2dab5cb1f95eeb07cbca7cd8f6724cdf4b756c3775a312f6bf1f2d9ca9db9248b4dfe7c212dc12f9c002bb770a35a7899ed4b521fe91865350fa9a29bfc625b573964f9f133dd9b530561b8c1e13 (by decide +kernel))
    (k 7 9 16 0x32a8b38a40f0e17a2c1da827ef32e9267b5f45ae636b0ed449fafa8d74445d5b1723c46b0e6463597eb0182637ebc39d66912feba7a9fab62f0b874e136920354a5fd7a8d698a853149f0b51872b252a87d580c122409ead4614dd64f63cf214ecdaba258f858f3a70b1f0bc36a6c351a8b6892beaf0685ae493d4d18640bc446f570324e666bbb751c3d3927ab848cf2d43cbb7920e7a7c6193da6c0bfaccb0499eb4f9c1c288dfa7b71a0afd62bae40beafeb01da8572a879b15edb8081f56636d4cf71a3e1d162a843ef9b7064932e92841a5cf560e078a158a70f0de921cf8675b29d5132c8f146ff99e6678d3e56be0d96ff7ecf55c875f95c9a67999635824769b64a171a5c9df838a7caa7d3f0d8b3190ff3c70abbe542fe499fab21c26723d8e1b1c9bbc84a91c2bc78053b75047b1fd665c248e45d7a1e8f1c137799c2b5491d0fead398ad256f54f5e4322ed6ef5cf5e4331fd603f54bf8e592efaa95c2c1763f52eff912b1c2543e6922de2b5104f5488ddc88198edd3c0f86693385775f8f6b (by decide +kernel)))))))
    (s 116 (k 7 9 15 0x19a9585ececb477ac1594c32f56c7d242bc82563f97abc1cd6ca336cb656581d003faa8fab4580092af964f7a62d17ab31ad685eab562a763f0784c87396bc32e1170bc1aa5c31e3993d0e02962f3262c2981381b0763c02658f02ea354b57ebe76ae446ef3992c10af0784d4be5001589bee4481d7e5ea3d4c5e5dfcfebd5eaf9d3245d5f27cfd4ace93f79963044bf0795f0d32e00f0ae57ceb9039a7cf17f0fab7064eeb4cfaf842cbc0757c0d349bafcf4a842dd15abb0ecb8fc605d240664fd456a5ef4e3b4b13348ad73a56f5e3b1d0c15d335cc807b8d36d0e0e1898264a12d7fd609929aeb4d14070baf18bde876a1268fbc0c172947c08be4bd18fb36598f405b8102a5f37c256b2281a17d590e7360822c31102d1619bce898240bf54e485b6e736086f3faf54123fa5496935eb1666904f508fd59240f718241bb93d053132263368909faecfc7d40f35f0026aae31e639a231cc691f0acb04813f546e05d2b94dd01ee3050234c56694268c1f9205cd6097afab22d14a318606840b1c849b17a8d9ae85a80c09ca683d4a52b51b24a283d756e5a0c94d6dd01f61c7aaacbaeafc6a5ed72a8e0d1c62203b1d93005c0b62e92d7c2e0d1d3f8c3d8c52a7f9e4f4c853c5d3fced5e2a790c1b1735bab10a4886402d113c0f55c662a24f3cd614d56cf8304a1793c28c6e3acc9fd78d2acdfe3c58f53e3690f06eaeb2790cc785aa8264b9502ea0481c87278207f9d0a8664c1a3d8e069a7947990df1c96a5be5af49a8ddaf319a5c18f1a1057b5a53 (by decide +kernel))
    (s 101 (k 7 9 17 0x49b1ddc48c5283295a31c89e84fc76369bc1d011e152585ce40e0b1604d4f0429554b7a7394a33ce94f23cedc3d332c3e43078171e6a5a662f4c9973970c1491275cd694d8b04c1e9402f348b51bb101753e1a0a5178a4cb85e8405dd25315a8d30eb25b45bd35ac668cdb5638114b62e532916617a53c2c0683432eddc4e40fcbedfc31604d4b51ad3464312e44f4a31fe79ad16a9f69320a4eb2192dfbecac64b214f148b11b2e4fb4a9694d8b5ad5389d31ca3726096d94bc0fb2d4f0542e9352ba034a7bd341b570c5f840707cf22c6085f8783e354b57f52eec391b16a7c2a7c5e2b45215dd7598bcef32616ab0a976354c1ce9732de405296c5a532ca9192b215a5725aa4adcefc54ae03c2de9d669bb1eb9cef65da56fb4e1695e72c58935ca9feb27b16c309ae321e0e1a3e4565801762cd2c5d56aba951f6304a9e4ec5cd619cbd15a517091ceb1553d8b71e295ea1488baac96134694f22eb2c7c254f4261350bc56d909a13489a8c548ba962b42b1adb315e86092cb1e805156c946129b7d1a97633a76a8c26566b244d8316b92bd8966a3098a5a56a354f0952eb28cc6b6ad06b92205a9c0392dd51aceb0ac96d2a122b09b6535daa9d49d43ba95640fafdbac56158d6b9a19d325a0704b1214a67588db29bd8b5a6b90bd2b9deeac5e0f0b11b258bcdec44a9785011c64342973fdc2b4634e00f0452e7048bd532a6e913dcf25d02ad469f700c7066b95e7dc0496c5a0e184ef71bab131593d8bc2c4f0a34290bcef71fe4ebb51a956291adc20f09e98d3 (by decide +kernel))
    (s 100 (s 94 (k 7 8 13 0x54ca558424b4543a8e97ef9481c8b0aff287326fb56fa546634ff3f902d080689e2a4df018296488424b50143402ecbd18ac27721cc86562a2b058101713aa89e64d06e315fbc8966e9d52a94ac8b01924084f29fa12d5297aa42b464732d5244935e92b2533c8fa301d96081711a8a9580c55152b1502ee311a0d4b3ca214cafa42fb8669e1499ce40f13967ef12cf37790451196514873cd1619e5765be54b803474551e5e0a2a8c152c0b121183475502cd77b9adb312cc9a0fab (by decide +kernel))
    (k 7 9 15 0x59bbce93bb24ab59aa5a5f095e8589eca73b2e09caecba2d1b65ef1afa7b2a5635c29cb2f9435ca17c3c4cd52ba2ed265e12dc11a1694c56a700e6a454942ceb7cb5e49ebe17af32d46093bc46eaa7aaa5301d966baad5d4b354a42c3a53356536e6525f574590f722712dce57d923d162350b8d09f548f0ee0b47b9ac66ef4e7644585634dd22712d551843538358304a3721b9588c8675b8cd349e21a669a3f11d7498399334e2346a2bc6b552a0aee3fce921364b33cc69b662f1a500a6b93cde61e2336afab11ead264e34e9327d251bb57ebd7b81a66cf2810a29e12348ddab21a3dc699d74993f15ab047b9de34cc98ad73ca5126cf28ab4528ce404aee290a7ad26a3a4c25dc78e33add5d52b45eac691be29df19026e352c4605aac9e59a4a178a03e805351c257317d0eae128dc6b6add46f53fa9cf4264f5ee2128cc56b90933a6e98aa0e715a5922e84dd62ba1d5853c55ce9e4cc54afab6ac46259a4d65383bdc9166a9cf7327814a5939cc48232ac5566ade84e09e94b4acd67835da86b01a0cd40e8a1781c8b0513a0c76a1dcf2122d43bd2b97200fd5a0aa239e634e069ad6459e9e45b56881f0635c27413e0b5d3cd40f0ac699dee31489cd20a89d6231e7596a440f831ad29f29d6e4d486778d6090e09c986a43b2d143827d3c9883eaf0b (by decide +kernel)))
    (s 97 (s 117 (k 7 7 12 0x2e6b327b57221347a160d57b2959249264c4416879ad3771b2780cd705166a858262b897e4c966321ad6ca4710546523c0d320a65e092d959606474dbf7c2459d1fe24b9acd4a92a0a4381b28708517ab518e4b5ad8b9595d2c26c9e4371ca88d3e404d93dd68e231eecb073190f0b8543c4e8e9e12b5a710f01ae402922950a85e5e590188ecb34d1ccbf8f6b (by decide +kernel))
    (s 94 (k 7 8 13 0x6a6920234ebc1e090a21f1622c18e148e8d8f15bd8f742342e52195bcc6196ae5dc080921c79921b198c32b4670bfd4ce64d0bfaccb4514e72911f5f24cbc9e690afef31c28f0d68e65c59c22139a160344cf0582c920723c9649028cce70f2592687959252f0188d1ac8111ccb6534936edb9a4a7e95f5b2e56030ac561bbe11190cad132f8bb2d13ebc58aae4b9a240f0ac574fc4156af8bbacb2592ee479b9c172c967eb1669e0b554af942bb18a9883826c42b8a197301ba783cb34792c19b0d31a7956accb327e3 (by decide +kernel))
    (k 7 9 16 0x1640f2bf5c2673291c27942b29a471088826ddb3954447f5a26bc46a0ac59d170ad701a25e4667f1e28b735fae13af034c88c0e4f442b01d8c1b2b5743df6e5e6391e2936b6f94671004c3394951a02e478d8b61a5992cb2d5c070b1c4ac9ab90ea3354f16e7545ba85e85e0c14974ec942dd4b29cd1917f8f07632cbf02b8cd16ec7126ae464d4621784498ae225c49a6b0e4b0a6894db9df1b8a7eb92dabf1a66c8485903b24876b68f52d878362e6bf55225a3c1f248788e141887f240a06c94bcd62f4621743326ea27d4dde659a9534bc310b55b2b07dd7c904c162371b148649664c2b757651f0d1428580df30a9e036adc6b9240de3368b15a85e0f92096188dd60e25e1440299392c06d1003a8bc92658566321a225fef3ac3c20046880352bc81241b99603eb3a31926132face90b470e60b20783c0685623a2ec7081c0f25004344462952138d6ca3b44745ae58e210bf5e3cdb8977586e6a6dd09a265aad9ef8392dd5d64b758bcc8861598d8b5ae557285cce29649b311e966a2485b3cce2495103ce4b2180db3cce2493dd44615b8e109b2079c2c7a179bc49e311a0309b2789e534bb890d69340f63d6b8a44a6bf1b5759239d709a75d59a2031bc26f8f06ab808e5350bb120fc015bab9e410bba80a18f3c60f121a40f199eed4758563588c2689723c1cc68814c371075f284d6ad268773ac861594d6ee995aeddd8b0ee6ae584d32e235ce7590c5277f2b5615c97291bcc8cb27b170784cac98886090bc186a0789416a931ae10b817259d7c598f0b (by decide +kernel))))
    (s 96 (s 94 (k 7 7 11 0xac99f590ef5972ecb01a05a701ae344a9683dcc9d8b8adb632dcb173cf5795d9775d24ceab04e755eaf2f2570a425dcd53d58c00b4188f97297435c40169c46a022fcfde3de86b33ef41d28575045a562a87d1a968b54f44850f36268a446a6cdf34b5cf73010e8ccd895daa9ee5f5603 (by decide +kernel))
    (k 7 9 16 0xc5ea700a0aa75a7391a7437bed70f03a65c88b1cdc316237c4e40ff3b1ea3848f46f6b0781eb4c5dae16035a6894389f094380d3321087dd134b27fad3284e2b3262c29a960963fce99624ccdeaae34389f4a85cc98b92c298aa1f0ad60fb542635ca7581f8b2362cc699050639f3e162783cb23069646558ab9ceb62c69f178a1dd2829f3a775ead0b153bdc70ee60f7a45d2c88c07704b11cb04b100f8a079130acebc2d122b5901e9f23460a57f1d12a58d67971a4dd3e408d42fab841a3c160a77255665583a7eaab1825685d5e5f597085eb285e2b0628ef5282dd42fac91375566358170b196381e51bfce5f85d4c0674c54146b7107eed0a120055b66865e598ca1ec301f5634c869f7424d68700ac32bbf057464ae32ac152f562f5c8d3a00a17c4cd60580eac298a816e4ab3c81c86817895635c662f667566341e374956182f0d16d7e0b448a630e694095c98e46d9be6a8167485ad64aa9618a9de8959a56e311a291ae3cb3d273f5647a95bd0b254bd72ade2bae60b4bc39e2eac5f14f83260b72c46fd29e2f5cb1e0b42ce996628b9f67c11359b29099f7b5f6e85e2b0a78a0acc758ad84166344c9e592cc538212c950f01c655897c8422ac69a0d151ba0316a37e961dcf32ddd55804834b72f164785b1623 (by decide +kernel)))
    (s 95 (s 94 (k 7 8 13 0x1ad4390baa532639465a56b1a63925438535a11f29902ad202eba9a0771a87b182993a18edb3d065e0a0a0cf12f7a0c4b11a24963a26332d101aa8ae9e4046a91a68dd2265ee40615d962b49456bd74315a2788d0605e8c96ce228e6a07dd640548e659244a11a5de432b0491ccbb2c72e41213a73734720cb978f3b2c06c4dd2f78d7854be160bc49add26e3587a77aec62a4dcc9d1c33c0f2e5d199decbfc82d82e45c3851a65ce11cd91196361e24b86b6ebeac620d3327af0c4bbafc62b5330cb4bde1ce028d97426607c34519b05c0e978ae9c152b7ac69c256f408be3327433cea7459797c255245faa3773ee939dabd596032182413a32fb2c924409bbd39c66ef7ab2c076aac13d8f0a85deb4188fab (by decide +kernel))
    (k 7 9 15 0x199503f4e4bd5b2d8f73b903ecba2ebec14d3ae35d07437ae9207c1218f09babd5857a4b1f24a246eb45a961b1faa97babd7d5e0e6b842b81d4664c7a70c99f4e55b119414e9a2ba85fd4d17466362d162fb51bfa301247dac0e8053c003310b01140b51f56b590dd58bbaf5747b668fb18cd7ee49d754ef1cf06b97ef2362c56954ad97b4e57a364c2659c1e14c4e14898e079d7560a7df55ebd3954242989827ab21a214ccc1e63d3e26ca8989d8db327c77ca05be78ab723a291d46059d316b58aad5aadefc3a7aa452414f10ae559295e8aa303e86f17452a7200f2a28ec82a0a68a8a55e40165463cad14731c02ca695625e8c86b0458eea32500624f1a6eab4fc757e2d1d3051a6a931f5364ad2a4e98e54fc03bee5872414d2b456cc9f193a634db2c73ee340a66346c58a982a4af0c46c1f44dca56ebf7e5e2439bd56cb1e2574f56f980f6715da8b128eb828d3dcd5e4bdb24585361ea9d73085debead0623 (by decide +kernel)))
    (s 94 (s 92 (k 7 9 15 0x1ea7984ae5e8998d3a1c29ad0e6e5a7a2d0ed499c3e2e96f879e2c06ad374917e064e922e65c2c37a3f5d3c3ba2d3ce8d2b3ca5ecb5eb2665cf965bf2973558119e2f86e5a96f95ce5f0321a43609a5f0921a979337ae9204a344bd3d4634e926df9416d33ae6bb6f3e45c4f967ebca05892b0b9a96cb6bd5928375572764a4c56cae356689856aaa67370f40b9f5656aa25f0cf37c6a34e57198ce7333826dcc86bb0c0b0ad120933e54574e0eb9aabdfa5b8cac187739ccc7ea5cf72c302f7307d3c66b97b9d3f026625f1775fa95735bc334f1e2b3c833fcb8d3e1214cbb9e44b51c24c803344fd1b50d321ac483f9253b5689c1ed6e57ea54cd24dedbe2878af8695bd50f133c8fe7dc5494198a9972ccd2c78bdd225d2b8cb9a97d933f2f2e9e59f674177d2c398a99f19e1933b546fcb95c8e32679506667857c5d8f962f1283d24abc298f1363040f0ae56d7ab59ae15989426abd8f877590d6241f242ae09be49d4b8eb98ab1c76b8d0695d2cdfa21499bd74395bbc96022d0c0b19b2cb58387072e5e96b9a3f026625c299e33a78734526722c7c5993 (by decide +kernel))
    (s 86 (k 7 8 14 0x15b8d9c94c9d0c54cb88c56d0100b6346e6a148ccad14d5f98299713f1567e12f5fd3350e131d98972a2b44edcc568568de1466566ba78737295e649989605e8cf25df8f84c2499ba4bbf176386134484f0167a5aa89f634664dd367a3c8d5cd884c109605a5e8f7297d10582ba3326237190d21a95ba5d261b719771ca5396e922fc3476a5dd15cb3c89f69fbcb98ad939695c64b907e027e8c070b41b80d3c8748902b0fb3030559973b1a26cbe8dc485454125cc030c578695c2bb58fc04bd1827438c46a5a2d0449e74f5617352dd3a35bd0349b734fdfa12b261774572d4b018204250973c9803a3993a1b67c28b2d429b56968a7972ff3a7bf3ebacb1c5787a34571a7ee44fd19934ac56ae598e1492b6a2671953c0f9188fab (by decide +kernel))
    (k 7 9 16 0x378e2792446c5cd51eac8b875b91c0f3554f5745d190fab319ad62e335a8334cbd82e6aac5e3297a96258a90d13d2b53c8b0cf1e495da4302cc7f59966aaa215519f59a9afd605e8e1613f789709e388d4b1585b5bf588d899a9a8b73502ff2274ad4b34a9e49366979266f7a218e54f73c92434e7b963f666f4bd4b10a986ea7ece93b75203d862b62f8190febeac8b84d24303d526a6ddcbd64887f5f5663018207a26b208d2eb02c47b90eee489fac4b957382fb5cfa4d2b1553c5589bed71873b19256f3524e9345d60735a0a86c080c85f3421817a30ca288cf2b4ac13ea89f49a561949a4922c12277af4b0c824469587301b07928d702eef0ac32b4190adf90c3a39a0164371c2871c84f39ce3de27a18244fc389144f891a615dd60921b13049ad81a9f85dfaa8b2b77bde1cdcb4b3ce278126d1619a56234553d085a6709d2f34723e68a63e043eaf2b0cc3c7d9e1878fb192f579a10c0bd18275bad1c88e2a096390d2b24a32ce25436e887a352eb2e7ee6eb1553f89f215d8d15db90d899970a2937c3b852217f28d302f46435cf208856a9b2ee41239ac08695a35f914be11e70cd1167bdd1b67a352c93c71a1cde388d54b9812ae0c6ff4d7a96979af976544fd7b91e695c170b4713ea54b1a3d6889c2b6276ba188335cbb2d53c4b54a77cbc86b93d2695fe6bb90db263344b53dcb55cbc955609c0049f7c0a5a570badeea4b24cde89b2e7cc8b5cbf77ac87d580ecb (by decide +kernel))))
    (k 7 9 15 0x37367b9d93d78004298cd9be4613563963c7207eae923cd17af9be8bc190e728e1e034ca1c2683184960029a3a7622258ff1cde99c2dab45af90c7c2d1e2de14eb0563d8d3364c961b173584df0e311be30bc1a96c953c85240f8790c5ae7afa3db2c4a3ec6335938390c5cd7d366bb205a28d32fb19e52f2045a291e8b71ba5ce85e4f04b9dd2add8b74b57eadebdcab790424fa275e3cd122f0b8596e0871c90bc9fa9d382a9e2de39bd60b458a7917a5c811aadd148986740e9e0a57490e68a1374b7639625d274f854ac0759c559b083c86d24a81cdc9eb92ce988dc4e152407a7c89e68a0046911d68b25e9f20e98d3ace9e47b65498e541cc96958534188f72c9651a78d8b648cd1af6335c589d1e69c16a34fc6c5cd6193a0a0670627748d3468b09a97901a117b9f1b8c12779139dd235c786922d8bdcb578f0b4cd664b2583de8268967589924bc2988f163c47a95719420f0e9ae68814c69a0f8b (by decide +kernel)))))))))))
    (s 104 (s 103 (s 90 (k 7 8 13 0x11b8ddcf263e40f21997d503c8e3dc88c7333c9e4598a442a4c9e136278b704820c8a5927cb9171239e734172cc99240fc2540f53f03ad54c9f33f198d23c83503f1d52a7ace1307d487761f35a6723867cd099a8053d40a70b9140eb3e706e0b014b09a248fc3d67a9c2f8e17927eb64e91e6e38da1dd96b97e33e735ca8cd9a11cefc264ab99bf15af09c0d19185d4b82f96cde0dc5b913d6c584d23d33c026917379b30e69eb951a27a218d718f3266b92651709a45c8fab (by decide +kernel))
    (k 7 9 14 0x16a0529021ae66f0abc6a42aed755e18132ad12dc1212d5664b5f3c36d5fc3c26d352eb3831646abc03bc88bfc763b550e916e3c7e69b4f355d176ae9a27241a91ae70b92a8d7317daa9e05a2db06cf4b2553e9c492df567bb1f4b0e609fbfb37cdcbf5c2e1425838933cbf391f8d8bbc8cd0e64cbca9e64da733636b971be47c9d3f69a71a319e6abb1fac94ae53d5c2e05824a688cce79aaf4b2610d03e570ccd4700bda6e904c1e49b130bfa8d69364f8cc6db1c0f5636c9724c68c72362d6b15a2b6380411a639be333bdcb15a4ced40ba9e64da6934569de079e68f3c99cc9e3372c982b7698967933a17f556f34535d681302cf27931a179aacb1d43d78cdcb8da4ccf267c5027591263bd7b4d8bb49e4287942fa395a1b6d359fc67b4c0fc198c13d933a8c12c7ca9dfe5d032609a1b4deb553ce2e1362d5787331cc6dc5a1817b4c099e46f2209bc0c75590dc74926f204f8957c48173ac153f51dfcce9277c5f9423b52a26d06e3cd48d60916a5ed302c173d3341490b8f2468b1c02c4086b3c956a423c51e213c2e47be3c37e7d5ba6af49bd7c8f99ed04b3cccdeaf2937d2639a6d16e45ccea02e93a78924dd20e64c1180cd47323352a1ce1726e9b769817a345a38d7ab2700abb4d4b1da043991f8ec683 (by decide +kernel)))
    (s 115 (s 102 (s 117 (k 7 6 11 0x3548f53e964fb5c35cf9c68aba6458992cf9e998ac49c98b2f9f0eebb5f1b40942d323df560e45a96f37cfbbf8603151c8a8d64585ed2162ed6250b01966fb8ae120f8623 (by decide +kernel))
    (s 121 (k 7 7 11 0x44691307c1adaac12ee35be73be1e6b7c63cc198a6323cc5335d320cc6b2a6ca3587d5328a62bf1f0c1060e441e788d629a5aae33b5c5fc32af11bc12a779bcbb76a624bcb8f86439cddf4b45edb9130fda1ef398139218d654ef3e7de7c8abc5baf8623 (by decide +kernel))
    (k 7 9 14 0x1a982e04d48cd14833c4bb57bfd4a9b8c1da03752dd6df76adefebf5c546b69aa59168a3cac9170ce723b48f9e67ded64988d86654f15e85bde46fb57ad99da8dfe2bc16b36da54e336b14c4b0188c14f8541bf33698cf00d4648968582a5d0d26ede0e9e9b8305d0156f5d2bde2788aad56b34c427b7bd0ad560ccd5a68b3976fd1f2a0c899acd193773e03830663cd32f360f55a2971c083e7889e67a289e032266b77b835bbdc60ed0bce5abb8dae2504d3285df35582e37bb986d32e4deba18331ac54ebb51986782971148fb471883e60bde0c130db5dc1827e3460c1752357ad0644c54cf057beb3609139f306645f2d77d38281647f4c70e85cc16bdf1de8917159b828def59d3d18968a442342d462a8dd617abb5eaa8dc2d46d5635a2d42c146ff1de4d6799f7c4d5eab14cd4f9c9366635b70bbc9171af33bca2e6bf5a17e1c9df36573f831a6aa5fdfb4dad66ad29f559adbbd5208f3dacd68955704c9227a2c02b47c0e3f00ae5c4aabbe62cf56736dffad9489f8359ee7dc9340b314d54f9c93c542f791a826a36e7aa878289c5754476dbfac89e1c9b2ddeb7d14371573d0fc1aade3c355bd89ed66b44aab1660cf92948b479f8dbf95a84745ad5f32a289897ab45c57eb11a162a89d36a22398af57d9a2b4c6b068bd5a2e6bf5a1755e8c76917158bdc4654baac4e2ad9e4ef04bfbc46d511311c8d07c3 (by decide +kernel))))
    (s 94 (k 7 9 17 0x44f2916e0455a770596260b54b7c91f4ec470a56ba9d3a16f588eb264992a69901993f2db2e70499013047b9530576e25a742d4b13c916e4cd3a1664e863b5084846b9c4e7dd0b8343956cc932cb64c777b44ced9d3a1754debcad169be9ed54b23d28115665a2e9df207956a347b8a8b71481645a9629bbfbdf97f8c06a30da6791f2a645423aa99745218172b2a4732cabd1ba444aa28172a5590f2f359481e432a6e3957bd1317cae5665993c7c5e4dce4aa0c156622b3f7a26dba2489c175994d67ebde68b50fd3db332cd3a2dbd0c4b2cd28b72ad556baac56c4e562f7278ce695e7dd4b019649bf55fef19a4df02759fbf1204eb9ca6c919b21e704f4e336322402296d59ab804abe2c87c32c9710bd02bc400d83951a98db28595374a179c9b7c4a56e445ce4dbb918d33a75a32eaaa342c070b9472fbc36c16279660b80f87d5dad051c0f29595e79a3ca9053bd6e32c91cb265e8669e1b13041bea8371e609f75045824386a5ed3 (by decide +kernel))
    (s 90 (k 7 9 17 0x1c81fc7f9e52a388a8a53341277d0e66f9e045190dcbc82e51ce6888c0be2dc79983dd419436260351205d4711d61b5ce0799315b475003f18f3c4a966439a7e2486f99188d1aced332688ad8a725ed20b5c67cdd7069f366743ccbafd2ab5372681574f1e62435da65f5903c800cf9ba91324a932e0ed0b82c13548f1ea860cd46eb8dde232bc49972186d2a11f3be24c841a6950eb766888c0b8ca0c4bb7321d017e3e2c6b044e645299a7444060281f2994d33819a81e759aa0cf9e2b9fd71506a5bd6a335451118d68e7710e3f1c5917aa2348e8817c5b2b8d94c98a0751e24c87407f17e331924efc4bbe646f6278c37a5666a5aa8d38c4b3583f15899a9decdd4baca5f37e57448df75f8c07293be09cf8a77b1305ab14eb52c87c374d1c0f09261d6ea44c06f7727fcf0d78f92ca9eab5311d66f3661c4a90358246f3bdd66f3660a7dca895c822f147b9b039a798f144f8c93701f0fab (by decide +kernel))
    (k 7 9 14 0x314d6415e85e6789a8243c88eab3ca1f7943f4e059654690d167c3c4a578b50fd19570bc752c09b67a9f2a703ec9b2633c88dd62f15a079d656c94efa1b9ea5cbc738524a73267d5a1679353502cf255a968eb2d5f566b2cf0118d755ad68a62538caae3cc92b2b07c73b51e01311a63199d6e5924efc3f1f6a04ea92b266d1540bcad572b2aa7c6ee593368f5896791ef8769aa1a6957164798952a72bd923cabd002f8f3adf2a7da6f580d8cf0c5b8e40a8f75c7980d7bc8b026037546b65e398eab21b8dd3c7ca7ab5502e97930eb3239d33c7c8c183e4fa4ead738cbd557165588f926cd3fb2240e7b47c9b34fd50e7b47ac174b9ceb74b9cc9f8f9566e252f719d759d3f129588f6804cd54e37ea54fc463aac0b85c51266be7a80efb47ae543bed009ccd1bcc63b4e1d56259e4f2358a4d9d59cdd5da7a71a7ac5207f8cf297caf0d1ea8777ce97aa95ed06baac0683 (by decide +kernel)))))
    (s 102 (s 116 (k 7 7 13 0x1516e45f1716bf6640cf141bc0f12378aa16d91a2a0ac7742ec7430cfabdea79c99fc3bae13638fc99be92b5a1743daf55ef638e5bbedfd5de5dbb0da3bdf54c349af7b8c198f272edc10a6f7ce5c6d609a5fe717d561366fc3d8ee3cb4536ee7518e4cf1ced7d5917a9cc8f2efc2e923cdadb2c712557c3d5d57679922abd86aa2df09c784d4b (by decide +kernel))
    (s 117 (k 7 8 13 0xbc36ff48101ce9d5d4898f364dd7a40639f075917e914a1c2bc8d3375b0d019d70d4b9cead0c3c6be4897148739231aac5e5344b42fd7566f61916495bf328351a451dd0bda04ddeb411ba7a0f0b01d2892cd1ee85c69c799339247b9248b9ac86c1f77e9e35d0c2c55690b3ad268e7c9e2e16d37322e39c48d74a4ff1551f7324cdf57b4ae94921dc6f318930da278043c021ae739b85a11d705f0c546f2283e26365b37e164ab49abef6a39ae7a7be12c0e398294d8ae0e74b5a16c588d737b606678cb8d1acc79d84ac0ca9c8dc3c6f65b846311e266f07063dc72adc8835f804e538070f8598ceb9569a3527c50b8d09cc7033af51bf0bc2e4c6a362f8b (by decide +kernel))
    (s 121 (s 125 (k 7 8 16 0x366bbb973514bb71ac968b218a511182d1ad46d16c5fad1742f17e061a77b9c6b6ef05d26926cfe4d268fff17cf6678a54db99136cc290ec843dc4fd322789239d797058668be246b126631c91736f17d045ae7dd10c86dde1b5cae88675b132d4117b2d40acf937588f0b09b678be6f910972f879ce1e2bb175f8d1d38ffd9819e270b6731f26cfe346c3e6bf5a66324fb76e6a0ce6bb1a55db305d8c79ed68924d4871cd86b679303ba11ad68b1f06193a31dc11d8a8b0ca2d2be845e2341eedc3d849b0598eab (by decide +kernel))
    (s 89 (k 7 8 18 0x58daa73e2d77f4fc2f92c015665586da2fa577a2a8c156e5588d730435631dab7a4d93e1d39a2b0db4dab1c78a0e0f0b8cbd22de5e8c365c0dd9264e85c8f775dab56c883d59de5eaebb540c17bd8655a2d12efecaf48b44fe9a2a2d13b4d1445baee998d73c81af53a5d0bde599b2b831b85e7791ace090590f26ad19963d61c9e176bd1a07b4d85c6ed534e064b272ac8763cac52098af15eb11b05c672f657a16dce47be28938503debbfd90c13078ce3721b0b1a2dd7c96d7e45c0b85e238070969db31195304dcd03c89e51a93febb98d566e365bbf15c6230b8cf9e8ae30da23752cdfb9c17830dacbdc82f0b219d6c9619795266c7947cb0b01960a3a9b59fc5b134e0723457cc1eb5e8bc2c5918a7448cbf064365a85c696fc591e108d8b (by decide +kernel))
    (k 7 9 14 0x26ce44e8314c05c89724cd76761f8d1baec745c66ae34f986d13d333ad15a9431ef22362d560bb2489de4960bb2489e2ee49eab7782e4435b779d04d9bcab7ac924a57d5ec954755dd39ce8a224ab72e68ae3076f29b2ddeb11c17396a38bc95ec352c198b3f5b3b52c6a909324ab0a88b56bb318b11826a079acd24b3ad88104863912025c6b99a119d63913b1644df344d262acbb73add60f118334448e2327442e49a2e753588ca9e16393ac3cb875da939127e30c8257a1714d8c89830c83e32adcab2488eb245ec60cc183df307891c10c53630cc108ca9ed63cc922722ee5cd48e54c925dc16893cac53ea6956eb4d982362f12476a02d1278911a54218e4eb71924736de469132a74b07e9e75b108f0b148371495362149d62922703c78909a748ee5cd176e093bca81989355164d09309c6aaade13a214c372c2a639c3ceb9cb16237ac6b (by decide +kernel))))
    (s 124 (s 101 (k 7 8 17 0xacb72b2391aa675ceb2a079864c645e54498ad9e84964904bbd30786206a01337e1ea59168a9d72a780475aec1c1f3b5149718f038ad7287faa0fd64763a54bd192e8654d66e9f6743d736a85c7304d7772f0aa7da7d5909fe7eba7d7772715aa9512a9625a0c76a1f0b01e67ef43dc0283a53ee499ac72478d6b9a1e1675d2c5e2a878531c5e84e688beaaa9575512fb98e415dbd0d550e54e9509154b4312eaf695acd43c5f398bcce84e6849f0fd74b166bcb43ed50f8e64ad439b58bf4bb542703918e70b62fd6124461c653646090615727a374d1e2f708365b5916e74c57271cc86fdee9fbca6e97fcdc9178920c062a87fdee01419d7594210dfe3910ff7e2509c570a1b63b8b3429ac574feb1cc574e83158e21743e1ae748737dc76cd7d7e5c862eab (by decide +kernel))
    (s 125 (k 7 8 14 0x189a5d5fef85924c684f16c99d09c5f39da1ef35f9349b340b6b3eecd3f0f3035b7322f8fdf394196712ece949f78951f7355dbc723cd16e9d0b4157b4ac1601d2028fba446f93ccf9edce59ba8ae120fb9ba947dbb9648f62ed21373ee73cc16fb8a8edc2d074b87a11d6ece76f240f4319a2dd4b0660a85dd4a3073ccb0ec7b0caa66382c66ce62faa6a4a370906a941f7d4d4271798c57124db22f4a6759b23facea548bd299feb953aea9aad55a630e63589349b01c9599ae3b925c965d56c1e2b8cc1d8b5acc698dba8e7eb17dd2d6a360e74e31ad16b97f58bd96b16b5e2b8e418c953bb979abefea351cc1426df38074b5a16437ef21bf7e97f391b5916fa5b938bdd5c75951a7447becab2cb625a0eab (by decide +kernel))
    (k 7 9 17 0x233a5ca935e164bd9c89a2ab391bf5d68a916a924a92a10de36d5314235c6f5fcdd696d98b1730ceb36497adae070af7d281ec66754e9d0b9ccb79da7cd14b991f0af7a168b2de148b31a28a4c684398bdb3637a22ca9aa4ce842df93f7d87a22c0739857ac8f31195bd0b62e06696206365eab3364f9b134dabfefb10b1c7ac0645a96c395bbc397b60b8cc962b77a962c157fc3977a95cee563314c38a45bb22fb247dac936c9adbbed4abafdc53d54b1662ba731bd719f2e47de60ea344bf521d53958bc39ca967b245c53ec99c39bd654ef36b44abfef8ad1fbfbb82d122a4f382e3205751451a441cc6b2c8b7228ae5356bd28dfe59adc4859c1739badeb018266849566411fae0f24a2b485cd6496e4e7133ce0b1ca11174ae2ab1af170f07170b1cd8e5038b8dbd675dafdf17de6ab8d78af45922aafbe2fbcd571aeff7ece73543794d7ae29e658bc77e4e9eac5ae461416eb39ce77cc7ebd4bdf1ce6b62fcb75f583c1a614d4002db12ef38aca9eb167a983bde54a512c256e53486031ce1e0081d635f645bc6499bdee9fbca994d76ef782d82c5b80ce90ba1e2d822f8a1c73b0076fc252c8b6cc9749a9368994da615493fa6aa35aa92b9f0a9b916a5bd68ce56bb83e68d8e721c308c710b7aedb86433598b95cdb2838044d1b3b804869e4bd2a57390e0d6f591654d76814e49885c9235faa1f081b2604f589675c2a1f8ad198a47dd09dae77fa8e4d779e25e569b306bd4c29d3466b8ef84f5b16a3 (by decide +kernel))))
    (s 122 (k 7 7 11 0xc57543e6be1e7c2c66063919a7cc1c10e5eb3a7ea87ae50f8bf06f4d4d867912693436bd78de33e7a8caf156bd16eba1c98331b85c8d5ae9ccbe0f23319e64849aa0c47196619a2c01168f0f116110cd6a4b76bfc784d871b5ea3b9e636b571b6cf35e072312d4b (by decide +kernel))
    (k 7 9 15 0x554e9341224cc689791e81dba733a130fd66b950c94727ed659812b2703f1c4a9c0f09da74ce2b6dca9ea7c6cd7d7d1929802ccb5190ef2d922d43258f84c54eb8e4498a6599f7a223c168f747122e25916a3c5a98b97b232486c312c2665c6d01a968a8ac34581a2b1ca99ad80f7901ae952fcbd8e3981928052c8613d4c77c4b1febf2483b30a60def8c95014e9096a7a3dad0ba1a2d9a8be72658e50ac6196ae4b358b34cfd4d45e656019a2d9a8bccac40d32e5d3227a0d2ff5a21541d5799820cb0d03c13804ff4ac320c6270ac4f1faa5e2be0041685ed7432c9895de745f1aee4ad5c49898ea9fd7791be7380c644c5478853966090c784c368e587e9a19270f09248deedf616aab5e69c6d6c3454c5164a630755c131672bb7c250b91a4a65d5619aef87772ee033b5a2d83d0b45b8b1ceabae6cb8df393b7eb047bed7036568bf2fd75cd542954d0b29a0d937214dc1d5704f468b6338ce06a51cd33c1685aac3782aae55c72b8de57abfd60ab7baf071995fbc7376df27c1b60bb5361a25e167590c66c374232f9ee71244b9c4bb2cdd8644db988d44f82dd171e23dc4b6047bcce66cb66669d012d269f716ecc71b06e705b644fcc89fdcc9fe4a33556c136cb9c84163bb2521fc309f6ecd3214d2b05b0dd052c5e6427f8c49928aaad618b3458f1b68e25a2e3a2dd5cf210755a97c3 (by decide +kernel)))))))
    (s 116 (k 7 9 17 0xd9b3aa50612573992e73d983993b22c83e24c9d963435c0f738ab841e150deb19bb94a8a7055aed6cc566706c9015e34fabf5ebc6bb67a8028f5294e0af0589caef069d5a8daa0d762f3982e978906bf56acf8775964c8a9bef0069d297153072ee35f2bf51ae05b8c32192e62b40b6260c506699fc069815a5ef1af9592c5e4b95d8cab6caa60fc982e4983d968495c965609972516e85dcf52cc5365a64e09a562b64b02c6bf5743dad168f2943f468a05e8e3592a16a52b455720f2a37c9aa816ab79f1e21fcbc316604cab8da25d72a1ef61b1609f562c6e6dd738702cc72b2507a01371b9b709b35a8debb5c6fa736f341b7098b4302c09b8d94dbcdf076222cde39c249f6fb94f9ed5a2e31580114dbab18f35c0df8c5e1659a3daaa816e31c8e6cbb502eb5df6cd629b2d2b55b7caa05aac0dc655f2f9e59a1a6de1b13dac869b7b324f5b1c330dc9599bdea31c81fb7f569b536b7089c902f26c7475551fa5f9bd74a136e761354755833076f0229e7207eac26c9f0dc330dd0845c4ba8c198f3bcb3751295a05c2fef45aa1667cd56bdf4794c1d8f518331afd20a6d21edf4a39dadeb6a46abe57a45926ccba729a5dac2bce5ab9cb5e8b9c29ddef93559f304c80af03649a1ab0485704e86ac3991361820c5e644354b16136e982081729219f3f2f97d48e7cfd48f397bd8b226a36c83b78244c0bf4fa62bf4e1603eac8b34a5e08f3d4a0f9375e49b76f2ac87eac5f0e53618896af6ae04c6c64a0462d6b09a0923b101371d0dcaf37dd0add51662b66f010321ae5bb8371cb9c598e64fd522e06c5e1784d4b (by decide +kernel))
    (s 117 (s 94 (k 7 8 13 0x1a9a80d42645aa89d0ba5a5d2f8f42e5780d4283c4663c5809c93c59a9f228d60b318ada3aae5e242342ca9ba44f399c9b372d3fd4fba56a78822e322735366e46331a2dccbd1e333540468580f53bc14f8e2f4cd2cd6579931fbe2f8212c54726c4af16cdee580d4b152cd97c203cd7ea27d64070588f86434a8578cd82e5930f93299a5e992ef25fac174be48ab1543a5f8992cc9d0f525dca8592ee5482697fa950ab548b72eea3ccb521627d6c90a09a5624e1dd6e973ba6c88b0bc4a6dbaca97343cac36ab0c93963b88195626eb02c12e2e894948bd33ae61b5c1f3a52a61b62bd2c84261f0c4b118d3 (by decide +kernel))
    (k 7 9 16 0x4e6d74f11a95da99013b5d3f0f22677ea8a787273cbf343e385896097ee04438248f04cde6cd55d40f1af540f3ee459a4d9c34af0b01a978b2d8e51e9b64685ae4d804c4c5f9439638170214eb42cf317c1e841af591e2fa8d3027aa04db6ab8722fb5aa07169c64898703953ad0b62d6bdcb1e05dc7cb62f90b922b5e0959e47924794ac99ee44f91bf3b563e5eaa0ab36004012b02683d51ee637237b93f14c0735502201ae093efaa54d54ebb371a63cc94ab80e960f03b170d56b235ea8d153c48d3d27eac5c70e695ee4668d7b2f53d5e6fd2418e74fdc81eaa039a5a63cc99ee66fdcb10d7b922e478588f1488ef02ee9f38834c5fa7c8c4d6d22df9c25c96aadca8e33bc09816835c991ab9cebf51bc4e64ac99732f174f11a544ac98758164911a7fa9f71ef6a6a6c1e654d2b21e95726795e163b64264e889f9e38a978135ad960ee7ba7c78a04dc7889f2b122f2a54c0b83b2e5f8902d466be4a35d254c0b3af0b62f8b (by decide +kernel)))
    (s 101 (k 7 9 16 0x4e46be292953e0334ab8cdaeee4daa2bc56195adfc93a177609912d07636590c7ea486c1e7590dbcb372282e6b56a86b3c88d3ae0463aac1b16e319a334c9b0d9a49ed35470348f047bcdf833b8124b94a8c0b1499d802e2cd38cb9604e072a478337c97296531c0ceb62f0b21de58e6780bce292b9732e46b58a99f2741e28729a8771b17a5f8580cd205c96abbcb8e3277e1643e18aa1da6bb73a4bc48861664ce6cb7c0c7c4bbacd90c304877026b58e4738ddcb4ac502f544371bab37eee4ae7c6488873cf142f0791033445bc1711acccfbb092d7244a3c2d8b52e5237d85262dc87713f72c5826af2678a078240bca58b81aae5f8b1cd57d46b0267590dc6aa05c4898f9705cdd2343971928d74ac0b84fdfa22fca1db947912fa9c25c99e52f91ee498e32ac56c7244b4f15e3a560352d064a35e952f90499be4e058d63903c720793320e35521b881634d8982a5f214b31aeb56b9f3ac81f7c9add43ba9c730384a96359cd3a80f9b3f323ce4b1a6c5e1623 (by decide +kernel))
    (s 94 (s 119 (k 7 8 15 0x5466faf96558cdc4f9d8763c4f9f89c50f6278913fc6c7b1e3a98a6a9b26542352f2638c1b0234982412fc6a3749772ca53a5c6558a589e2d5004bf8f87758cd43cb2435db870b99640b07d50456558a8119315a5df52ede29778160913fc7dccb207ea4bbb10b2598a605acd6af1dd62a0464d668b22f4ef895ae0595eaa0cab82695a6732878162a5dc550f02cc9ba408e6c562455c960ab3292f4c87315a2ba1c77303cabc1336ca6499a16f5d0cb23b6f778e26cfbddd52ebc4abc0c944f1db018fe405e8cb28bc12b1ce8cab15a524d8928528970e9499b8d552f552663b71343825765e2cdc983cdf2b7e674685b1311da74899caf926e05881da25e94cb2af476a092bc40f7404cdc6b926fca0595fc9b1f8f8b (by decide +kernel))
    (s 120 (k 7 7 12 0xcdf1c5671503d88e0460ae499824dc798ac5e85d0f93a407d852e57782b6cd133817a795448b71b11d2e7a3f8ca9ba58b8af8e8e2ba49447a9665aa9668e62545b86da12cda8472bf7a22cc0bd1ae5d3a7a38f3426261b7922543f180cb25913c1aa65c4afce335cf1542e0b2cd1d8b88d33c583f40b9e3cfc1ad2b9625a97c3 (by decide +kernel))
    (s 121 (k 7 8 12 0x7483705a8e5e89967cd125cc8b348b7e1be4386a4cece1b6dbe44e3e244fcba7f918f2b21be439892662095e8cf19339976b4a990c0b44cf1ee8ae4cbf4f9499e4331ca4cf23f0cabd186446a389092645996292bc46c90369968c87c352c8685252adf1995ee7a2837e080f257881e64cd15140b8c9f7a03de324ff7a319576a8b978100b2a7c086e345d3e4228930499d299e89e1816267a08933bd795956f97ce9c481ce572a462341b953953965e2b864cec7e3 (by decide +kernel))
    (k 7 9 15 0x4543f4f8f8e4fc4c9ea43364f52066fcd1058243d8bbe65749a178d33a5d0acbc5102ae4bc4527dcb80b6599967340647a96c3c4f2cad90cf21e8f9456ebf1e245c0620cd4b518a804cc9c7b8334cba60101e654e06a50720bc2f8d18a00250e106270be382c66e658bc5385f18168ac7cbcab42e8669aafe7fa9a8bc724364717f9ccb14e244d8bfaa77c44bf1d8cb2dc82e893ee842796498278ad8ea9964b21c8265cfce4956584ee0f9d0655a560e52db9649bf8c54abb05944b13158bfc60382e872a2c19c05f5baadcd967f7aa91fc09d8a272bf7d86b004aa6e25314642ba7b192930335cdaaa9ea6536db22416c4fb2bb75205cdbc13d1ea5ab8502e3c84d96fccab21834ae412ee0abb4b5f19a3bf203979940298630f1c8c4b8cce66fdee44366990e719accc784bf7666e580cd2a360fb2d36cd486a1e64352f86aac5cb2098df92782a39ce9f214b02e95b3a7e8dc1668ec4c4b45d3e2a5aab13b1964af45219674ef7f9f25aa50f0ce508fa39503def7182592e187acab5182d1ee4962e85d0f2b452253a2a2e5ea702f469b40a15ef12d36a6d4ac46e8c8655fa91dc64aaa3cd550b62654e52c71515d2e6a540b90c36817a32cc063be747965588d427af3c9287c1f43626234e6a5efc22d4b01c240ed94bd4f9aeb26dedbe244c4f15c201a6d21c16895ea497a2c770a505d0f8623 (by decide +kernel)))))
    (s 90 (s 121 (k 7 9 16 0x1d43b9264627c44f95c8dcbf3bb971120ebca5d8d53590cd45688caed4eb9d709527d2a4fadb61b48bb53af80dec72e590dc6bb608ebddfe311a08f73add6d93836e8927fbb76a9af86a5e64efcc9df65883594996746a64747cc8b753a21d124d96496a6edc40f354810d5068ba789df991654f12c73a75614b2206231a7696512777a2e5e437ce244d5864452a10d1241cb92504d675bb3cce5ee5c8e63449de8b3790c09fad2ab73bc39be6ef91e275f2f2188c6b7573f73b91e76ab5946c750e654d2b84957160e479933b53ef4b5a6a563ced4c76a8a47dbeca9ca4eb21b8c56ca4cbc576e043ad4b1dbe4f99ae8926113767ca04f725430c39574cd34493089bb7c5c59ac099d789a3a932b89a76e75993f1816ebaa4aa79af2992b2a8d4ab27c42f5982de969c254fd561cd605ca4738cdcff56e157e095ea93371da897919e5cf051204fb99e700d6b782b52aee7c50263bb8a62931a04dab949f7c1897ad476a7c8242f8052e06b3190e558e0814a56b11a043e6a9663882d09dab37cef7c9ac1277c00ef201364e268863583a4266254e437ac46e91e15756f8b9ed34a8c71005c0f173f12c702d46090d0292f2119d634d8b (by decide +kernel))
    (k 7 9 17 0x35712978de2a2ddce5dc568265e6ae9cb19b6793302c69d0def75948ac1677b8c156bb83bd89aada81ce80f7503e8635c8d03fcf049533a71e27cfc4d0d89993959581b1f167be288d93cc623408ea631cddb6e55a99a5769a4ea0b31917e5a29f7953eef9a67293ee2cc0b94c0d46c37cf00c35ab7e70d8b2182e7c894cdf07dd6912a09bce6ad0d335e5355b75a5603c5160a408d5c26cf7e639b2ee0eb21a2a9c188c9e0c7e32a8c79a64898833538d66b6323ce5295aa430191608a8df234da43e1b1679c639e794aed7cfb562c8664d4bc4dde35d8e8aa3c5168f4aa3cad543b80f7261d5e9d439e9720879e88b7ca039d030a94305a58add599f0e0b45b5ccbd61df4bb50390ed647e79244be2529eb804146058d67983aa72b02c481ea7d27aa3791073549e41234ecb1c8f3266434ef4545539d3cbc0b21b8c36831d234f73c33c9e686f4095bc9b8d3b2f73c11455998d83c07431e7996ef07da5ebb482e9eb4dcdea868f0c6b6268a748a03b5057ac6f0e6ab4b07bab5073e181d2b90a582a2b449bb0fee536a5e4cb2cc6a6db3f59a2b72d468a00b6a7e4d635b048de3404ad34503ecb24de7375b3cf275d39aa2c7e59695ead9e4cef9da4e8adc088f197a92c12b437bd28c36891d0d3caf174f0ee94095ae097190c09b1623 (by decide +kernel)))
    (s 86 (k 7 9 15 0x12a5fe75cf9c4f1a62be7b1824486bbd6998e3873ef24be391a6daa94e579ae380305ae5dc02e7f1c4b32673793e39355e96b3647ab2732c058d4b850e24d8be39a78c9e43bb9712635e97d9d56eeb479ccad7059e4498d723c503a722fca7c825829c4b367b9d38d073d3f73b9a1a84adeb74c704fdcc1cc805e9f13ca5679d19562a47c652f03f0d4b7e6d9850e62b34042baa058d6a5a5d6772c38cd0df2a34ac099e61439ca81e8a35a91e728d9be46f0e7a5ead66029c6b04c1e80d3758bcd807e1a56d901c76c8d32667952dca5723aac46e9ea4a873a0e9561d66473cae71329de568bca7235c9df420fc756b85668ac32ac460e35cf58c7254ef8e9795caf579591997093ef57b9c69de5db89730041ca4d4a0ee4c9572d59b8ceb1db978d0af0559b0c711a70311de7c397cabcba7c6e332605b66b224e2facc734c8e6f3a5873bc9506895de66899817b9d03407fab545e35c972b2ac4709639825527278be32b91d8f8b (by decide +kernel))
    (s 82 (k 7 9 16 0x96bb9714e6b4a8993eeeb4ccb8e58e456936dd55bb032597e099d0c6ba94aab73bcc9799495664958ee043aef234c568e558643aef234f19b9789f51a7b912624cbe0fc604f5aad2bc49ad06e34166d96064f1d5133e2f72a056da9d39ae2c09544c11e25327dcb945431aea5aa04aa0ee4c118978ac923fd7878cdcf3ca576aa2a8084c1190d33cd5e4698e62f29b94ca6da81302eb2f785795aaf7204f19b96b9b561ee59245c0f72241ce0fc6eac314d469c0c09d52578916367c7544cf8b62c12548c9d665c86e2f57b2366c93aeeb5456705b178bd5ec8dbb1ea375e19cd104f93907da48be2c0691e14f1275d8ff3f84f783c269b233c781684f46eb07c641254c13c475993e04aadc97cb3ae534eb816c5e0f540f8520f91f6a6303f8b04e9cb7f69c199cc9daa9c0f953272b45fb247817c595304d0c498a064c724952fb247c64c605f1675b2c1ccec91a2275b779d687375a059b785c10598fcb852ae47aed048b328f9950c6a3d5c4ca91605da9d7cbcc69d23988f8b62deb0daa00ff523ca9da8f00fa075a28700f23d26d300f3ee541bf15e88b3af8b648f193c7a17d53af47bd64582544644fc593fe4b8d6c592cf77641eaa75e6954ebdd31e71982f196efc5d17bb483e35f0c09aad17e3f56ebc906b01b4caef45aa54c8b04992d74e07951d7170b07f0e171bb2bd5d345d38d28e3381eb8b65d3f170d8b31d5643 (by decide +kernel))
    (s 78 (k 7 9 16 0x7ce9df235e9f6af91ac3ba5013951bfb531f869cf235d56aadc8e41e093af3f8593b52a79e0b6dbe2dcea0fa1f08ad572b42c4ec90efc983a8d2f4e356a6c8c87314c9c6be2c66b976cc019a34d8e0b17f272b83e86f903d462342c06cb7b48d7e3cab521aaaec6790ee0951c2ab8c877b58582d0835a5fac1f241a91dac5f7b404b72282d724434e0eeb0794dd3c97b963917e5e30966e7cd0be64fbcd76a35a8e131507e1a164bf7c725593a331a358734adcda824ea0bf2d47042c09965d5d59b9138087e8ed3a787765a010b1ae469f10ba2d9ac721dd96a16b5d98a435a8c16fb96607c3aac46bb78456305a175cc145f1dc08964f91d8d73051de2f02b3e8f11af738bf7c70460904e8e3234b5d18d4b30e78bea34c4e95813048836131736733c8cd68f838d74ac723911e8eabe2d8b (by decide +kernel))
    (k 7 9 14 0x56f11e4f274d877943f8809a2c77d4c710f02623bcbabad0ef2ab7d9c17d4ad3d4b77667c36da94f44ff6ae2c098d64a7c7a5386d02e033ac57bf546f02e65e2bde75f178b80c98164a45c0bea8de05f8b35abd36c8d1690d16659d1ea46b027c32ac5209027293acc9096109b2f17148bb7311b0c75c503b738e70589009b26abe1a97890e5dfe74bdb24cf12c28e078842c06d93b7c78f61b6400d046e9e3db34788d39d93ac9653980c503cab106ea5d7384c842b26e4eb2e401aecd33897ad4ab357b643bf8f8b61d674f15a95a73cfc7893ac96400d0afa2f732311c578a079512d67078a079548ccb4db272bf8643b1ba9576da85f9ea3832a9cf39ddf9d9624b5d4913f385c0ca74f1c0f4d4d0b6186d23c19c11f3f3bd96b9ce701260be705f3d13f323e12d4fdf86c352eb2fdeaaf307a3fc104ce73b2fd616c8de6b9ce7e7aa1276b0916f8374d176afcdb362e7e19fe765e361f17aa4fa5847263a4849343f38563e254ef5a176a9b49fe4c42ce77c74bf10a39d17799188d8b (by decide +kernel)))))))))))))
    (s 103 (s 116 (s 99 (k 7 7 12 0x1ed4ae2dc26ea62f9be38bcf8759acbf316e13579c341a25b61bfd296754a8ade80ab52458b31b0ddab86de66bcf865b7cf1ca9694c6b3dbeb4b74c12bde2ff54667cd4ba56669d15bd00d7f953d79f9639458f5aeb28329aa794dbad79f0c8b09ac129279ed54a9762cf6b0e078a817840ebcba52a6254b57c3ddebcf8663 (by decide +kernel))
    (s 89 (k 7 8 15 0x725882b4fe7852be0c96c8c7c61993e30817e362f152ba4d0bd2be0d49a330c8d0664801e515499e6c7a33c8d65582dd2ec76cd8c268ac7b5c2703250ad10670d8b5ac26a2b1ec9e0b9219e74e85de98bc666cd72c7ad6237151988d4245ef5a37549a7415e0e1d3a122f84efc1bd136c36c3a7867ba138add45690f06f58cc92ca64d6b02f86c9eea64e604d866c24f0a4a6ea1340a4f81856131581c3b18658f14f2e05cc93c12c7f281ae4aac056a4dc6134d2740a2a9362e078a158658f45818530e1f2e56d862e1a0ed596e8ebe506e1b4169133ae95a814a7632dac5c968ac786587e503051bc1b9248895d8699bbc0e75e58570b65c70a66cb6d5f17cecae39a6eaf90661ceebe1af3 (by decide +kernel))
    (k 7 9 15 0xea4b74fe319b37f9c59d24f6a5732a00cc26aad8d2b9531e7caa7aa6b29dec9c76305b37a9ea4d33a7b3830330362f09a66528cc9696df1b654b8139ae1aeea416ef51b58f2384d52604d6b64b2693e3ca699bad7980eb20dc788a4582d32e39e18975932fe79bd8baca571ee44a4e568f12bd1eaa793e76a49e1b0fc6bce920a53a4b1f6072a4fc67b7af5573f2af34ae0cc32e75e2572a63ce4b25abc06f2b4a9fe58f2db45f8e528dd9295d798f34cc1fca53d5916030a78ac415e78da04f154895c3323f503c968d2930268ce146ec7a57c5c512c5549c6d121e589ae52bad78dac7327a5ae746c5f8db324001695ea4c09cd7a962f85d6bfc9e5881324eac680996d13c0bcdfe341c237f9f43abcf8a94d79b567b496f8c92bdfcfc331ae786fe77e0f34ca50f3e7662502b2db3dcfbf9c36a53e66358242f7593eaba90179e6bb3b0d86ec5d6b4cc9ea7acd2205640c6f9ec6e3c2783 (by decide +kernel))))
    (s 101 (s 124 (k 7 7 12 0x8364567f809acdfa9f74268953e2b1a02ec5fafaad363e6b25a135cf0a22e8de6809c28c7a6a4f1d3f908b84d5292f10211708de190ce8ed4286b2ae13bed4070d4b1da1df15cb62ce9b50674e57b118d06eaa7b2e5e01942f3ad2982f1c527ccb69d2d2b4e6b62f0b (by decide +kernel))
    (k 7 9 16 0x264094a94c8afe18257a92522f6ca2a5996899f5901d0c2b25a998bec15325a0352759f3c294cb68a509aa4b6e9fe39acf982d9f188dfae2354bfa02639f3a538ad132ec316ea4741a779958d56b574ca9e67cd6a4d13ab214cdfe3964a59847916e6c4121f3c6cea50a9e0ce72758f362d18381763e5335a666f526d9846b2274d778409c294feb5c85e2dc98c5e14a74594df5238138529b16b5c3f7c178750bd2992d52e0b68e15a97a92523c0d8bc2c065b432a4b2e55e3854ba5305a1781d4b87ebc374ed689b2d0e4023a93971749729ce724f942f9252dd225e7277c96ea15a5362d46b4f1f3a3f7a5703ade64ed2b7a0b19291f441e05c66cd6e916592d719f0835ca5739b54861025b25913228192931ca964604d18a1fc6e92ee02c96f4a6a354eaf841be5864386c58291d3307aa426cd645d89c96294aea3526d5a225c96f9d66ab37a1df8a0325a33528b5b821fe413c5cefb2dceebaa77d9694c4681c9207a9c5294cebf1e1615e285e4b4123781d6b21c33781fe729a8d97e129e1664d32020f4cc9edc766ea002b4ccd68a57003564b5bac979dc763c196d0a5bd7267ade82ce1985498178ade82cea42af46cb0d9e82c6e30ce073a90b6baf9365060b02c2f1ef85f8d32e1101f7ad727ea415b9f90384a30ae15be1c2cc9f2b7749be5a80bd49a5387eba52724754d179c917035491c1815a2b40c600b6062364f0ae79c164b54fc20ba2b7aa68bb7382e3215a132dba743c65734dd699a64fd1c9cf320864b48fe0b50bdd30ad6b7523a930b32d72ea6cf4f5cf00ad73178f740b523b1b1663 (by decide +kernel)))
    (s 122 (s 117 (k 7 7 10 0x7b5bb9573583c88b92a63cf81e711ee29e19ed3a6236a4182857d59273f5579953d54da55e4b520f3c41452a361f0fc7ea476ac78f04247a118d6799bc088996f58a05de847ea47f523c811f2e254f9786a35a7299a327a0a6f340b91e1b9ed03b0f954775d181c36ac8b (by decide +kernel))
    (s 125 (k 7 8 14 0x5e61bde5018e4f7922f2712e173dafc6ab8af4a0dcc655ce5b347da871a6833acdcd72b1cc076a27c9d32070e7634e6c932a63973d3203320ad47ca99b5f014c070895ac9c2a18bcc819c2e5957c9ca00dab0c91f6b25daf41c36b159eda5919978d8fc6a3a59399f895391e156331b0e52adeaf9485fca350deaba2f96f235916a9712109178d3e496f9c2e585bcdbe2f332cc6433db6a14c0f4a7de0fa99bc8f1ca0d11ae19d56a5d650f993159439f34267b50f8e85e21febbca1cc2138aef27b62f52abc8bc50735b664f59027eb0dc080c1267b6b28702645d2b64a87b607159ed5a6a5558d623 (by decide +kernel))
    (k 7 9 17 0x290d426f5f5c56993d5533505d3cd9c8355e7059a57bc72950be9ee334c5f23b57a3db5ce4e9714ed43baf0062335c58a70be3aa5eea4e065b7cef92dbe32ac568de8a2b72f82e4b3ac2b450a550b7748b7abd07e01bbf3948576a410802db27852f029b578c5b82d0a01cb681e0f06356a445f2a28332a15f8c176ad390cd38a0ec78a17b009023debc55285ed9f883e8b9f3450668a54e078a1783cafe592f044306056636182d13da4818d5e68b8cd2b43b5c604eab94837abd4b0a5c99f0b0ca97983de54b0662dc7265d932f2783752c79d8d06ea7d5e1435d1788f7840614f50a6afc6a906e2b41bba9973e6d906f15a13451c2f15e665bad8da6866ab9f7c56f7085c19c978b0dc1955c0f148f6032c30acc694c72a7d5e8a5b552a5d56834545be29e15f8e72879ca17a59ae4f9ae7b6195992ccbf1ce50f0cd7840b10bd4b32fc60cc7988dbcd134a22a2a29d31196d64b9ebc16755a0c52b4e573e4f7a1664b4cf1e7e32a64a47258be6b55a7b75317b334991e619974a057981d6676d5ed8f79a2f545281c567b6429e6582af77ac19fafd7e5ba745dd56b8511aac475cfc332cd1432f441bb20b392654c8b2dae78103780736e843468bc1785abdd6bb31c4d77cfd7aa40c8496a9a2f24aacf992fa853d56b3e7ea0ce2b54aa48b82f244b42b872be2833491d6be166923af3fe64b74f25a0df29e283870b7cf893905e684ccb5cd501aaf8c73df21ddce43f5d60534f5356b5e67ce16f2e3373cb6af3aae0cc123aa5799537ace681ef939a75e265c092f103eaf7cfd7023da759ed32cf6d8607c7550392cf9e3f5d29899700a9d8cc6a3 (by decide +kernel))))
    (s 125 (k 7 9 16 0x5e6f343d273e101e64698857a963cdfabbcbd72bd4ba96b555154e321ea56b9003a38391aaddf948f870ade9aad41a15ca7ec341b35ca34435255b05f488fccc59a0d23f314755af3850a29c42f73499e47ebf9442f3c2f14c809a2e30b967699ea70a62179bd3c52552c8eb7a2e3c492b7c81cc8faccbc535bbd6b01d668b35a27075af3aac8bc4cfb0c73db27e668346f2bd48174f91d588d23debaf341b6b2713c02968374fb591f561b4fbf557712151bcd9e13d1799d311ca6d55409fe5e9a0d8ae359576a2399d5b57aa272bd48d54f6cd8f4bac89f5901b9639d0a5230c865c6c916ef4c33238592e3543c506fde754352c191ccd06b9119f973d55415385f2e2b8512c46bceab41cad43baba873b3e9f4aea1cecfa78642b2e6e3871b4e9c2bb1f28d22d64b53d190d6fc616ae398e8e568d6834696943990a50aec6e32ac15c06647f906f02d3f8539e487791f5997a90632e17d60365a64e7eb3aeebc561b63ef32f33830bef01f28b3451789abc6f323ac86cacbf5e2d5e83653ac46bccc78e2d5a1c72e0d25c43a9e460a15d8cd3ab2cf2fd5d2018e69544de0329b821a0b40775b96436efcbc0057858a54a802d03f33d5d58ae6b85c3f651b8a707d4e14cf0b837270addd568939500a02bd5e66b4eebec91f6b7586569ccd4f0bcba7accacbacc7235e7e3 (by decide +kernel))
    (k 7 9 15 0x21d54196d83be40f2a52e15d2c3081654a4fcb1af151bea85ec94678352e5b7992b4c991cd269f2d4056b5a265cd215fdf0d9785a5345a5dd6f838379cfd20f2c4ec956190379cb97fbe8907960923a8c2b5e63904b5e8324f939fd4cae4bbdcf326234c05785f2656b2993d2c2e5418ca3798f2d4056a4e9349065246bca60419950aeeb5e7e31ce1ebde7264e56a8e526a4734af3c2fabb57ae8340fa037aaa962af5f09799ed1bf1489ce5eb953eac57cfa0a7a0d15c2d2fab11af5d799d311daf5e05ff2275efd4f4dabd53da7dcf69ed2a637d0d408f5799d568335879b8d7858a0785ee351b0b03c572ef7c65c6078288c2b5e619e6f2b70b5e4adc3d780cd29a246fc29cc659bbd20d7988d83d298a47a511af3852267b60f1a066158248e8a57c2cc9f960d2af30a9c8374541af71192d71ccd466305e6f879ed95b87aad8e2b9ae542f5ee69c3f15ef95f2d42f37272b70f6bf06377a529ac0b39bcdc2b0fd5ebd79dd72bd5cc95c66e7cad23d4f2b4c7a588d1ac503fc9418c2b71f8ceb (by decide +kernel))))))
    (s 115 (s 116 (s 102 (k 7 7 13 0x3379bbf6b865350f29b77e0c93020b8df55ed28d97ce35e942ef2378375196529966afdae1eaf9cd2a706e35915afa7c7c305861328f0a4ce1c294d0b7665b54fabe3563979526358332225b870bd0bf4f0cb9b53f4a9e0dc692ba670f55b5c312639caf7545d4e87c70b294a2cf30a810f51853b553e1ed5b650f53ea68f9be2fbae1d562592d0afaa95c6fc18656b916d6e3 (by decide +kernel))
    (k 7 9 16 0xa15da8b6f9f860c5294a7ea68fc189e268e1916f4706fc3d4833828dc69b78f694acaf9cd9e2452c32e322f932056a56a7da6ce51f2ee6471a0d12b4a705ab5ecac6e731acd456a263b72e353a5a3f1c49ea8f7a55391619e1b8d144b98fc7b5fa4329976f87a3a936562ee9f1d1f86d6d4fd233529d9fa4b9d1df807d2857a5dacabb2e942b896197a0bc6a974eeb4aa3e19566342cb29952e87d0f9245caf5252ea319b354752e3350fa3c968a5c4523c8b96d4085f02ad494614db2a0189953ce7ce0cc79d2b94e54b9f7fbcc94645ce5c9470dab6cf8319e45bd66b34319bc38660a8cf29457b8349f7f3f82852c8bd52bd49c20cc6d604f153335b8b3e2a129d49ca41ba3752e19718f7420a60f9c528c52e0b6c6aa937194d0382d527858d649b3ec6ad9ea4d0bc182d05b0a3cecee3650077e169902607c837466a5c323c71e128c3339126845952ea30acc75950f9538a4086c94cd6a5833e58602833b39531dae04b8371efe314d9d76890cfb0a30a31ba5db971aba2899e3ccc6cd7659842f6b4a65b50e1b40bcca1ea494a9743d2d28732da7cc6be51a5bd018dd4b6e841a16a364d8c499585ad06d70cab35aa71bf82962946297c38df2946ea5cc694eab (by decide +kernel)))
    (s 125 (s 102 (k 7 8 12 0x7a6b3f78b7dbccbf480d1dbf4ecb77de74e43476b32ed6930bd790e1447b49cc0685aa8047072196688fa742f525c0cdf70db37c5f2019a29dfb327067c58961985552ab0438ba2634e3aae8bcc95e47c9ed62f13e4e14d4e1b4afe4ef0884425e10afdfc922d0b118a45363e4913284b93f24a99397d8dc60a2517b88ca9623aad06cb7afa4dd6f9bbc33272e7d40b74d4ea5a6a30cc5f3903bb79cc2b932e70b1780eaeebc18a7ab945bf11560a2ce50a46fa3e2b1ed7e3 (by decide +kernel))
    (k 7 9 17 0xcd965a4282cec38069385916e9c39d5256b80f0f06c7e3a482a9e2bd5c5f0982ce9d642989d0603679679ab3cafd499ea5aedb203c54d7560b47bea74e559ab5e4dcbbc8b49afde5cdd3234add227e8d4b35b6771ba4bba901f19bcab45a97c8711952c47d5a0e95bbc287d3956e0528705facd305f5663cdae5f28d6877a49338ae1d6e734b998d5206ee5a33e50eee54aace183e132e84179544d0f8bcae182f0b5749d3a0c0655e21505e32b4ccfe480cd6c9e942ba1f2f1e1de45285655d8fc7b5e644e9b569d2429d2556f5e75e0e4464abc32cd763b5ca3a2bf574e75d59ab6d7c9578bd598f4f8a67d39ab1305eaceb21e299e0f7533957635af542be64c7a72bfc3662f758bc4e2580ead066b7aad363ce0cd1ea82f2b05d886580c9b65ba5401df26b62bb1f8f4699ecf5683dad0b35a511b59a9ae17b595834c060f11a1e570ba5dac4be5ebd4e0b51a60b11fa7af421f73222e934951b46598cd4d4af35ead6b42c8604eb3625247b0b5864320360fa162898d10dc66a53f86ed9f6ea427167c4ab4681d2c56eb9512b366d9d4e84a52dc1336ca948d06d9752becee4193a21b8cc70943ed2a60f1ae548e74b7ed7a72f3ad3a0cab42eab (by decide +kernel)))
    (s 128 (k 7 8 14 0xe9b18716fe71cf9f0f6be9287a4e1603406e9e953582428f5b8c46459a42f16e3936e14a71e6096af1ce5af05a8fbdbffc01ea3acd2a177aeac4645ce4c604e159a1dc2ac7d9e49963443444986478e3c573f14863de112785b29865316373828f75af8314c785f8d29c245b8283703f4f4a538d7890ef672095d6fc541c6528e48b8925aa3e2b1e9641c663aae9364d0abcb7de8fd5e0c098b87f00976ed5ecb0f35d8c96d0c5b22a76e4b4c6a384e972aea0929df562fd1d0fab55a0965b2c0943353143ab21ea99ec6b5f66a8a8d4a955b2a302f47e01347450aea3309b654a9a88bde847d5a0d0b (by decide +kernel))
    (s 134 (k 7 9 16 0x2d217c0dfa7b77afbc2f02e186af654a335321b74572cd245f7a2d9643eae96940f1aca94f55a25943bc0e50bf4e44ce6b903351f5253a4b511e8a079911b85fe429060f715a54e8769220ed066e9d38a6c7bfe48b2ee2987466351ba6950b953449168931f57b5c237ad304263c3e1866b7485616a4f547b8a4c7b5a53c5b38551f16efb51a06ed4e95146f02e7237b97baf68b9a8fd27df172b913b552fab5e7e30cdb7c8bc0cdf0fde4bf4c9745438163415b25a84b6cb76fe903ecf2e0564b5db81f67a0da3270a578e665eb5bf32f55507e9d07b4a924a7340bcc47e5fa46693315a07c1596894c99315a33499b53a9a2b514adf82dc0b2da8cf1d96ecd328092bcd176b0af4993f4a932e7e9f49935209743a55e224b57981ba2ca6af755d3ed69903d0f4a051c5e6a43a65cfd3a72a8529fa7d295acf4f8ab7dd7e0a928eccb6d97d1bd2e565cecbe4e9d0e57a52948b8332bed2f312e946b14ab852998d472a43f32e6b15d09d289df9826962fd2724f988de6b298d26093e664ca9c29f7dbc2925de69af733ef6a7ddd99a917fae14c599ed27f9f7c4bb70a0b34a7e5ba7156b8b38540637c20dacc9a6478353dcfbc649fe1471a54fa7e99ee7cc59f645bb13d3e3266a4e868a3407dd0f847b2dcae411d3fa5064591331bb597dd785a67ea4fb816ece86a3ead0b (by decide +kernel))
    (k 7 8 13 0x1ab49767400bd894caf57616ba4d27069b646a4d140fd3ba4cbd1d89aa61bd850674a7b5a3a746b9836aeca5ce144b2491f0e0951f56bcdf2a5c12a721aa40f23e0c090a8b04d381156c4d52094f6bb2e16d5f9ead557395aad3ad647c41ba8b1d25fba93659af35a723a9179d17abe93eea72af56ce078ae0e0a53957a35e7520f561648322a8ee5d49f2579e0f9265d6693149d1d46d7e3 (by decide +kernel))))))
    (s 116 (s 118 (s 102 (k 7 9 16 0x10d322bf96c7cbbc6cd8d9327b17035c95e159a4ce84579a41bd50a8ce856334a179a3ee4370ec5de41b9664bb1c0d33e9f546f55916a5dafa5a885867eb82d8a649965782d2bc169549763926630ad8669f00f85a31ed4ad57c936e6447a97cad5da8cf794c98cab5262c2bcb45f48b0a9f9c1c38d6f97642c3c3b0ddad0ba1da9a4c78982e2de57cf2ae4eb2d5d15c6f34c62cc19de41b986ae6988d0622b1627dab8e1416cd36a31913658419b295316fe70c9b76222cd381a2b01a4d26cd3844e16f2d4c338269b503331b0c16e54d715bac26da69542627fa5ce1356bcd7cac13498eeb1cb579cd26312fe9b73044b4bc5caba5ae062b7963989afa99a094d74019cac0d0b518a41ba9e091751b28b7348f3a2c1c3d50d6a34af6522f54a33495e4463f91a5461598e1a3a8c3b2ed685a532506ec5e7425ca51098ee146c909ae4f3b5312356092bf96c7279260ba508ba25b315b0d0bd851f2d80acc60b62f63a9d48b2a7528e6c34c29f95a8a5ad755e13 (by decide +kernel))
    (s 101 (k 7 9 19 0x69aa7ca45ba931699c58ea5df329b55f152c19e2eddc10d02605a641395348ad604c070350acba572506e5583e78529d4d026a592be46f026c5a8f552bb27c605f5742a901af554bc6b021434a605d19fe54f03c57c605e6b1c81709ac702fa3622d6d5a6528c7048b20c4a9d395ec467e207824abb1c9739f3c5ea93e12d22fe7466145684c96d8d464b7cfd54af15e3a74a197602b31a6533e7b1ccbb839722512e09a579912725472cd975bd3245dc655966e81b265cf3964ab51966d314cb34716659a3b332ca8c2b19a33532c4f2644db355c103d89c96335cfa9a3a802615cf359be78585db810199569963b802d69b640bf9d19343356b6ad7265a72bdc1a5869dc6178cc634cc6da56ba56d354f6384d32f47a9d1678906b9563c26cd6134ceb5c8f154ec7a2a5a3704a9f358e52f0563e8d11a04d51eaa9635ad604eab (by decide +kernel))
    (s 99 (k 7 8 14 0x2b25c5029462d60cd2c7c1c81a74f63e0ea34a565b2a3aca539af72b5c00e546b5813f4a2b7e8e52b7e9f53a95ac0b8d7e5fae506f02f35291bd6bda519176a57fe793a323d4b25b2f5027a7948d657e2a962a67c062fcbdc89efcf123b4566f91a322789226195e4ba068894b8516e4445c5606c5a8d070ac7f4db0a74a663518af4e04c36e9d8f4a06dd3b1e949192dc562c09a33c5a40af6cf9ea06bd562d6bc74e3457eab168331e28e50fb5aa958d1578a67c5026a762d0b (by decide +kernel))
    (s 97 (k 7 8 13 0x1e916fe184ac8da32e0b9a7c7a7cbb7079f2d52e8c644f126994ede3cd569b7ba3191321a8d212a4adcf1295a6d94f8c7844c06c59670e59daf17d285b7382fe976e142afd942d2bf49571a127437cb97a055c81a66f148122b2263dcd20c2a4d72035b28374cb06e705f106eb07c78fa5bba138ac16d960c89b2c17427a7f2ddf59bb0090cc4998d46b2f8d976b72e4addc8b83342d460f8d51e78a446e7e906e3424d4b05f054070fab872a635b24cf03f281c49f295e44619a48b81fcb7db15808ba8cc6aa1376bc397be62c09b2a8cd558f35e1c0b42c2b (by decide +kernel))
    (k 7 9 15 0x65650669906e3ccd2a78201abcb22c5488f48b6304af23fcba5f0f5431a64a8dc94876941daf7733cf52c7b198ff247a56a5b905aa5875182d8040abb6600d3a1864a9486889b2d07b96afe54ab4a5b2d4645864b8556798dc69b589aafd70af778283c0e5f73779ad41e960ab35361f4e62983dd3047bcac30498335a7e3dae15bc69f94a89f7b103f4980afd327a5657f64c608385316c9410857dac26c9f081e34c2b84dc1cd7e361b2e2141af826b65baf3235e976b2ae11ae358256b6989c2c7c3ea772978530c946b89735ee5074a4dc79b5f8e870c5ec7846b06f8fa52b4195ec9418ed6d99ad55b335d1363f666f4025f8f53440af17d8dc1b1d72f415c4bc4c6c5a8d0b1c8f026a668685e2e9e07b67cfacd0e6b1c905ac078b5344f005913ea9f8d52e1c82dcabb5b5838d6a58237b16a3d551a87d5062a953f1c96f5aa3ceb3e7d2f9e0345519169993d8e337c50c16a50e50fe34562d4685853d5d5927e76203357ce0dc79eaa5e39c29ae158d74a1517e2a0c2acb9603cb9c9f7fbc694645b568a57e2bd31f0309ac97a2ac2ba58bcaf8014c304e8f057b11f742e6922f254ba32bfc7e53284d8b8ac6bcb14850def4a331a291f6a95a95ab8d89b59654e3943b4d27de2bd6a773ed54e5cdc6c414d97804a5c5189f39b200fc7a923e56ab88d1292c89dacd781f9f4ae72afe48502861b436d770db17e8e95c6d37c644c16a16a32ac69813 (by decide +kernel))))))
    (s 97 (s 102 (k 7 8 15 0x65ea2c82e1f09fa50987918c2b349b73253b17a5ce65670661363bb80afb454c7b827b2841e1b711ac2ce0cdc7aa6366bd8f6b3182d626ac00911ae331e13850cb97a26c785b39d3531cb24298966340fc145b46342e4b0db873bef25348bd537329b1b609ca91760640cf471b5ab55b873ad478be7a8423ab0127396acceead5e14c685ce448e30e2931e130aeeb24b9f0f35cc86f14b5e09930c1e1359b1cc3c2c312ea42e866963f55e419d27d327b9c26c5f600050c6ed624c198f35cb1d95c784d4b (by decide +kernel))
    (k 7 9 16 0x4dbfdf2bad7d4c7320598709b5784c7832c9895fac132799d950bcae133e13918270bad79591f8d1c714278ce16a94a5af7e10c06c9160ad33c5e0ce5703562952ec66b5ca143e1c2664cb21931c8c556bc8f1c6d53c801302d8b759087d26368b18917c6d53c0604dabaad49d25f6992d0f04e13c182b1cafbcc8d7385d8e0ac743c29b578d104e17f0ece36a130c4983b1de41bb51a4864aa5d250f15b84f077903e46090a608dad5c9e2952fc6c5cd6c9b3aa81f60c99507244c7baaba66b2201efb6899314e4d858f09865465364f42f17d0c6eab27990a9631ee14c26cdf0c3631ac36a95648985f6012a7b062c8613c1a28bae1e488f8ccd9ba913a9331485f04978a7587420560590f77bc2c33851e70a6dfc21393c2ac66371eaa204d54a3010198f7440b8d65340f8be3c5e2ea342909ea83706c85c3ac49e13c1b2c777536ee365f3b8c6e246dd59c98ee03badd4dbdd79ea048135af3a92c8663c2e520992d4ad68176bd460ae6860d1cc9a894ca5b844d4689355b8ff55addda859addc973becb1392d4b0678d0b3acd51953a49b753ca86993c198b715a25c56b8c1b8f3f18642f34c315c265dd7ca6deebcf502421eab5037783e33e0a53b8322b427aa6350824e72d5997ca6345bf82bc19d8e4b31c30b737201e2c85dba365826c28ec81e15b0f552feae6b464fb20cc9ea0c63ce18686e5fb2d46385fd40593342f6b (by decide +kernel)))
    (s 127 (k 7 9 20 0x2e5475525cba5a2380547d5e309a07a279d8fe96efd5af3450a31fa9f9de5787b51515cb326d7c9a2ec7f4d9f73b2551d56834563b8dbd561689b51ef09a15b1d79f8c199adf0e119bc09af14e7b7ab868ea35c785184d538135e3f0198f35481d4ed5a906ec7c2d63cfbc2d63fd6c60cd47558d7794caf7a502ebc0ae03a503c0baf1ab51a8a7cd49f089bb315a67c5ee473406398bcc90efcba7a9c52838833dba5db9cb45981e0a0eef67cc16ce5409407ce9599a24d8078730a22614db6af11be1229565fe64bf2a5604dabdac3207fef179eddbc0e8cf94860b178ad32ee99ed6ca1c0bf9c5fea8ccf9d56c3949f1c9af9499fcb74e52e08ebc76e0d28138acf9ed67b732c584d73d9bdd33da7ceabf2c96af09b358d12c57293da41babccb948b0cf3e74b75f20fd2c330459a261ff004fd2e179913518283e1798579c8175e356695bcdb826cb34a3736f158215ff2d5d902fe62b41a13d4857b215a8dd0735f6456d96e966becf6489816f5ed7d591669068b0b92c5e35ef83b5c55ae53e7c062ca6dd11e8179d560b68ee734dde542932c8ba1b49d2dcf41ba6efa4cdf40abf1f252936b13e5c3c8be541b662ff1ab3e54da4590c168e559f9d79ed7c309a05cfb84d5ee0b6c7e70230c2681e416f02e0307ce9963c09a8c26af7f3acdf3af76a764095a23f2adec58136af55abea70fd5f1b8d32e7226ddf170bcc3f55abeac171eee3f1b124b549101245fc784e70af078e28002ec5f281017c6c6c53582495a98125243d56af6563c4bbea81362d6b71a398e51e443921c2df7b94dd02de890991513b56a6c35e755e13 (by decide +kernel))
    (s 130 (k 7 9 14 0x1290c99f09ea91e2b4c7077e6d739da9ced50fd3c3653bf0bc9fb554d898656f655a626cae3f4966db8061e12072903826319ae36b3ef1b636b9edb60983e783f2dd66f5a43c72cba36221e0b560c2725b2d0a3501775b3c08878cdc26b580f6a86059664e63714c6d1382e25c2a1f23abf56bbe59abe2b3cd5e37ea6af42d698139af546a86d3169a33398d16ea7027ea67c272943e5668c6996f5a33ceae131aeab5af54c38f54aba6de1da46b6395b1d3681354ff11895ca5c645865a85b8651beaad645fadd38cc7881f010bdacab64c8c3b2b2f9e03e551ad6cacb35b5363b6d93cf2ddc072c96f4b598d0f2c964fbc579727f2d0d5a2d785e780d171b9b7e5c20198de399ef4b5a8c09fa80548175182eaa5634b405dab15b2306a9c236fc10b9e4cb070663c27899c14098a66b45323382eada6e065bd0135aeab62d94569b734eb7b2e2896c909b4d04f9702ca6b04c050f5e29decb548f5da84cf99a62b04adf25ed2e383bd663dac15468b01275e1e6b755502d26bdf07e0ec31f2850138379bd961f972a7df03d597e068a1445c1d0c072b5cd392e5206a35ad545bd4d93cac17c1e5d002f52a70137da45bf09d57aeff62b6cb6b5c0f6b42f5287cdfea47da50b5ac0feb0c54dbfc59a8d550f5bc0ea9f22a8b3518532550b7eafde358591fc1abb5d53eeb932c1327a87ad6bfcda6286ba9f2b93c2cc7d95bcdb98db2e2909aaf5ea91e843ee698afd5eb31ed604fab (by decide +kernel))
    (s 94 (k 7 9 17 0xd973e257f8df2b5e6baf3b38adb3973ce590a5e69931a2cc28ab618cd06e05290195e640af2fd56fb4c91ab6619fc0d703834a4dfc635cd3a7c5ee06b98cabeae926469eaef34ca698b722e84872ad7949bee595efd503cacb335d7bd8d473b46bb646bf0f2f0273c2fc4dbc36263906ecb03e3af3fcfe528ab4da35ecfcbe102dc6091753f05e7b929d75cd28df8f17bd2a64bb81a6a9fbe72e34b1ae41b25327a95653b3668b394a7034ecbeac8b4534f1c69ee6cf5a65f0816e331a25f11aeb5b64d315fabd6095bda869c933ce5ee3eaf97d56f7ad4fc0d215af3319a78e09b0c9ccf2f429e000699a46bf9fd5b972eadd79c329d9e60e9cee9ee5a82f348d7f2fd4afeacf6c1d466ce572f00a7dc910d6e1c88dcd946824f860cfc6e9e3cac5fc75e6e9e3f56d916705df2c43cb57f1cade786bcc19e27af2bc280bd55bfafcbe0685dd7691aee91af99e19562b4169732a3cee4b982de395795ced06f038f63c4c300c834c0b718ad2a3a40f6ca549e2cdf834d36f0d89ee772798bd2b2af7207a28b72ee64b1b8c1732f461f25919900f0034fab41a2ba4cb8f3a532e0b432e7418b3049b9971e654cd2694055991731492e7c69a0c404ce161828207f92ee0c06f883326059a4a7e4a8332e031a609f7c097d2893ca24c012ebccd20a0ec7c3f1e264c66f1a61963b52c8ab7481edc16357b262609749971a39345320b36afe3d58225ef545d8e336ce65c26f263535e7b96e02cde49b2248b35ad2bf55bfb2e5c99bd7d5a1743 (by decide +kernel))
    (k 7 7 12 0x372695ca1e041a625a1f08138743cb334b584ec60951d7d538c287a816faa773222e4aa99a69343983331e2c0a4e1e5489c03ad0b51af32cca7a90f5bd7803b1a99a2097ebd5af743d4633533abd5a1e13d4bcd0b0a63357b950a686688c30cb53249dfd5af742f06f9ca75f4903d244b0ae8343e7204c69d0deb (by decide +kernel)))))))
    (s 101 (s 102 (s 118 (k 7 8 12 0x12d5a29c16d9cc6a344fb16dc3315b6432c35a6a70c98fc60b568a705b6731e2a9e32c081d7a1b5708a41bc9586acc4aad7955ae9df4669ae2a833a2d47e3cac964e9464a9f5906725e346cf27c28970679056631553cc49c92a50b475ac16c8febaaccb350672b5657904cc11af06496142ad7d55e66f92bccdf65abbdf04b11a966a9913c187dd0986d524a1afd72ac742715ae44f15fe270b3f588e6b35349d722f05cfb89635a8d8b (by decide +kernel))
    (s 124 (k 7 9 15 0x16a3b4dbb083c0d422eea38bc962bd0c76977c591d8ce9a4d85b189731ead08bc32e5ebbeac561912d870ae3aad6689e4a279f74266b74f57fe4eb8a4c66b7f8e4f546755fd63b7efd17996ff52342715b8d12e89aee259d7c4ab216bb89755d0f866370f2c8de59a1966c619bac1826efc2d399253bcaa774a78b55bad4aeaa37d571cc86a71f683069c990c1fd77953ca69b781f27876a6086b1ff359b2aaaf599a67251b9cc73e4fd65cff225a34180f16af4eeab89fa62ba5f940d56afe198d55aad0bfcc051578de8d5e37d0dc779b2e436fb90dbadc61b7542bc48de17891299246f42aad39de4f357d9314ab7726fb56bb3087f5e0c76e0fcfe74b05ab4e99e2d021b7785f834e785de78e27de54f3ee84c174fd03583a780a1a0cebbca1ef323d5007359bb0e390d1501c052cf9a138543d5febe45c728ee893ae89aad077983c8feb6cb971f10e15ee4a3b593fb7e189b381a138ac46a731fae6bbcc579a0ee4b45439a8ed6aa0635bad1eeb5f0fac81e05f705d4f93124947326da2436d5e75df74e6237d7c9e28f1b99171210d8089d725e65ca4b33e5d57f5e0d8b (by decide +kernel))
    (k 7 9 14 0xe4b5fe2f283bcc02a6150913d0f57f0cb2e0c65f8b1dafa3d92a332e54cf03866afa3c0392f9cab0a0678b395e514e0e0b8343aacebe1ea83836503a77ba623dc521ce48cb318578ea8d49e99ce7efd5b0dad7f5c3dcb90c35ce15509331ab54c3bf0e6370b8cc17928ca77667195ae0ea9463572331b164315d3c97e98abb3c50fe1abc14a8c8a2eab2480f55a8e02b2522eddd14ee6505e1db68b04f3eed9704cc141849548d06c3aaf87aa3900b950b4d73ea03e1830ce265a64e9dab53d48324a94e99f34480dab6194dd591b5f0b6de4f55896c5a972addf4f87008e1c07d649d219b837075bacdf2ae3904ab5dab050d4812a1a4cb21d16492e01ce8b2076a385a6a72c81f525cd924ff6221f0dd26a8da9ba8d0937183445ba824ade84c48630afd641a47994d839d217898c970eca77c83190d722c6389296c5a53 (by decide +kernel))))
    (s 118 (s 119 (k 7 9 17 0x1a408134598582c176a19b25a6589e4c954e24f869d295ab367a5ca5cbe853f9f52acf5558d598d6a19ac42cd8e4aa3d260b87eaf8f570f16729d1d2b566cd2b041be0305bb501309a6ac79ab1f4cc0b352ee6409019ab162cf0b3530d041374f9ae78d46106e58cd93c14bcd458c7e160f8d69a65ab2669909b37e104d62f841356ba6605eaf9d52c5e8d52d5eacf0c425ab41c8ff28232a18fe742e9962735ea84d61d904d026b58cd63d0d5227043962fe24b9e699c69b8162c64811c99d319a47a4f94a7764cd372e95ad342d72b98af24c12be4999c64b243629c97aa7cb2595e0ccd4bb994af8eef35621178a4900fcb7c8cdcbe8b7481fe34ca6669a169926177ca72ec9166acc36947ed3f5c59b309865d0c932905a57d16c58a3ddcbe824947d669d7acd817e39a68912f1444c1322729f3a16a30ac2684dd2e95c293309a3485be74faac5b8e158f91b66cf850182d2bf122ea362c09a25ceaa4de468c0f9535d39f3c48999211561b5e6a8d8b41d56694382ad30b85680fd1eaa5e241ad520784e80bd192943d6ba2c5217a14f33227826a4ac5235a0cabb4ea42fa2ed24b45ad7294ee07c2d89bd3 (by decide +kernel))
    (s 122 (k 7 8 14 0x1cb048922607256bea88b95729abc9691356431c964cb35be589165aaaa0be5400c2af16235e43c70fb5c3363990dd660922e1b5867ce6f11c96b943d124325a2019e4e943e109e288c133e684e17c11711a45d299a9176059ae6a902e43faf12611d8e616f35d2ee48342715da75ce8808bd86b912d46817928d8a6c0132588e6bbc830541935e53e790e09a244e85e197965b0cc148b8a6b3644132ca5322635a8e13e0087de5315e20dc091205c060b17b1d1f678026a35a6bb669cf262240b9d304c9e6f262d311ea8175c82833f2ee68ad017d668b93c40b88dab1594e2b8d598aa1e41972921d56a5828def902f15a23dd1307f7704e16b302e034c8de05d46b4d1f3e29326598c2b (by decide +kernel))
    (k 7 9 16 0xad3a2d0c6992d98658b88310b55b8f55af5bde9fe4c6eabd35ac0982d1392d0cbd753a57b26e169a3aa37a57466d598a2d66866ab0c89c0fd1ca5afd5aac6b74980cc28104755b8d06aab5e13a5f4f4515a9e15aea730e3b4a9d07e36ce5064abc619b3e170550a53a2e4681e545913c0a2b2cd0ec78d550f7ae95e8f2ce558b2e4b096409cd302e1b2382afc6b4d46836cf5ca9c0fb50cc9655a0e1d3ae68582bd280cde9479d385c5772be8f5a6234c8f089b2a109c295e2b4cc9c822a325a0c0aec66385cbe15c6d9027678664f6da4c6c9f39aec314c9d0d540bb04203c968e55a8d0755953449f786351d2c5d29568576589193599adb32361929f720298250d324ad4a2f10664b68f72d4b1491fc79a19245d89f892dab25222bd3257c969954a6449f92530acc759208437a2d91caa24f9c958152be876944896a5a0eab32cb25902e35d650681702cf9ce5c929cac9697725a55d1715a24b42f42e873973c96f80ad3285ce6142766d4eb345f0f73c84668e4b54685b0d32e9c525aecc2b02f54ab1260904e560b469b285ad7850b37e12736ca70188346bfae73e3026b4e16134f4c274e9c69060b408f4c23a63902ef4c25a6233525a9932640eb886e7292020f98cd4a51ee7d29973e13325a43a1a0d948df8a94c8bb736c8173e6a3a541aa7acda28a539491751b734ca3459d741a23021f352e97431297c725b57ca179578e50bd2998dd3a7849ae91b715a95aa499e8cd74f4a1ad0688dea534595af1582120c09d5603 (by decide +kernel))))
    (s 100 (k 7 9 13 0xb4bae0c5646cba7854b65652a6ca65a5331a6a476acaba2c92048bc1265c6995ca539ee72f14b97a669c3ad965215aa8d3a2db35903f281751e00acc84305fca70eb19ad79d115a76592d6a59597dc956b5f0517635ac32191a7b9a2c32099ee2319a1790b08d81e63583c9ae7a50cdb2cc8f30ae193d96caebb18d33adc7590385f61d2e71a49b156053c128ab520cb8ce988ff2279a9a956a41994ff312f5526956a48cd2bb502e35b560bf93a6d43419718367a0299480d9322c623358489302cab1a68325a072017a24cf53c96f777201c2b852864d698a45895c2f051bc53f781ce929993c1e2a9e9dc0e09d756f8aca75d39d9016ca033ad008c534ab5bad9eb4c523588db2a1097046ade111a9cec80b3bdc66a77f2b4d3ac0b553ee77e5719548160362634f0b (by decide +kernel))
    (s 97 (k 7 9 18 0xea09cbc07a897923af0b5db8793f17882451caab33bc52045aec37546f127832498c0629c3ba897c3a4d1218d6bb495730ca233bdc643acaa7fbf803ca701803c131669935f195ea9032ca6e1c6f9572e6580c0b5ce1c41ada62bc9097c1988678a279ef2463cb350029c3b2973c511be4b934cc80b519d7858565980f9f20aeea1423ae248be86c340e435bc13f799f5976e0c3a442fcac534704f9500ac0783460e146311859938404207fae41a952af73351e68509422a689972ad95a795e11180e8bf5caf2badc0b5af2b23f1c2b5f20b30ad3156afc63358fa7a3d724963a1615e3c1cd78b974610c3c203fbcc681f74759adc3e240c745ad6cb09504eb43145ba42bc6e3b1a8d3a2c9a489b77957212703256ef2782e999be52b4da92b1c9d394a52b2609351ca9df2b2be580cb32a65873c94615a2d2ef17d805c3d3205fea2bb4e1f0897f1e77702983b0e6b9ce776099026658a45335f9dc58d69f2817748b25207d96b5b560cb09413aec1f30541d17329a5dc078334c1d1bad264cb14e0f1c56b716331c96b902f078bc9726c9fc95ac09b574b44b8ad61ae4ef71e0d964f49a240acc64305b876a34a8c36e939f2112d7e2a782644db98cd5af8252475bdab92d2681ea70ad4b0dadc22f252a3dc0f91d64fba1711a04880e2bac8d604d1c3b8eb27deb275c6b5c893078588d8b (by decide +kernel))
    (s 124 (s 90 (k 7 8 13 0x2af00469d64e9b28d00b19aadf73778179588d06ea78e42f1add23c22846b53d3980f7367c2ade1019242f2485eacc801635c308de74e5335c2742e6addd6cd2b08016e3c52ee75f142fa66e91af65b13b4ad24a1245ba55b856a59d60a75f54681781637dae9e4c84f1ce9a9683b5055a661d225d28f9bac8753a63347bd92d39ac148f460f0952ce98d68911ab473dc63445f5449a30113add59b8f7aa78a97d474b8e4bc1e2020797755a79e95ca4031e009395963a9841bcc86d576109f2d99c9634d8b (by decide +kernel))
    (s 86 (k 7 9 16 0xf235cef74f1e86e99a1aa025cac345d8f562baaa50500d56c78a79a1b255855ec6e32e7994245585c9d069ee58ed592f12abfcbe656b9957b18a4a81434f73b9b5dee6a90f8ae11afb942e03330ca9cabfa80ef3fdfc869b0d39e67b68d24f3cf92071a55735ee40f942464f460a65f12f91a057c4e175567022b84c00a66635ee58e97ee4998538c0bc5a188df17b05542d46bb4c0570caae43274cc45351c4dd357aabe6c7a361ca4fbd0b0e32a6bb60e147350bcb01aaaad735512e17ebc5e03e18259247fb1959e4392425ba50fcbdd2356bb04864ebc2ff3c5900472795ae44bacdf132cd508ff61552b2ccadb791e8c146b8acf275cc4958666f9d3c32ccf4f093157d17089013718d32add2acbcd7fc382ba5c0ed498140ce84a6d5afaa4add36a74eab46c30da07ab78075acdc5cba13c48ff35fa9b0ea2bbcd0ff225f9124262b359f72525d2c38944c8aef34301f0d4b34b1d986974f1eab52cf30b23f5e3d66f8bb30f2cdcd3c761c26a94b3e684ed7122d3d578a9f142ca9e52c752fd9932d51274eb297b561b6b2e5d57c3faca6a1f22f3140eee4a7bc877b4ca5fb32612fadd34495f54ef2020297c3427159648bc9113a93745a7495b567953c5e3b7438e168acd7d120f9c2d8ad4baae6b0505d3e4113c48ba8ef2add4b1ce9f220635e67cf252af5a675cef379fa1611ee52e72a80d966f25d333e6590daccf4e5902603bce9f20c634d8b (by decide +kernel))
    (k 7 8 12 0x874556091ea0782eb345b9a3e5d5fab0114ad005c8c95f257bab968e7329a6cce9fad77abe9f721817ea6dc39a7a5027cfc58190c0604d8b0594f52cb811d6c5cc68d2a8a547d8ed35788d8531bfcc869334e68588d5cab3600deb379f29a9ce983367bad3eb02ca6a1ffdeb340e46c5cd7b98706ca63748d703ec55709bc9541cabf021c2b48531d558e8b861bac098a3412c732aadea9b285e0590cebdcd9ecb0dc79b298ed6d4eb8d62355b8d3027b9f55ae09026ab4369d356e04758d78a45ee4c755b16e3 (by decide +kernel))))
    (s 127 (k 7 9 13 0x1334b4523000902e479c97711a4455ee74404c0615a4d8eee12699177e572f0b07c6cb48e1569ff004d8b54d9d13ac46ded94c130ca5ecccf9b16890ac3da93961a215ebca475ae103c8616c581301ca42f0382b1f1c53ef0dfefd9ce40ff181362d46b4dd2e794d01a1dd227a1cc992c9c964b048a9d791a1d474a03b1dadab1d168d417c5b4f916a302769d0c463c244b9ac9645ab1d40135af172ee9aa70348a0639d502f234ae5235da49804f1a0d8b6ae15be163dc62dd46b0d72b7b1d8f91824d2c70a9ad8f858f71f8e06993122eddd103c17897701c5c7925b160b1faac797361a03d503d8f73824c04a8fc63cc2bc2f078b266b35ba9a2e95a235ad62b2741d2b272935dd00f164cd62b27419d19374e27dc36b0e14586426683252614d4180f9569c10f8769900baa4781604ed3226b74a9dc807c82efaa04d6be574b9303c3689f35ea81791a0fd6db866698140d4a66ea06bd582e833c916e362eab (by decide +kernel))
    (k 7 9 18 0x372046484db7bc956b9f18d712d0f842ad7d521d96a8a9de787636cc1e8f6cd1f95b270f89a25ad8ba832dd6f30582d455ce6081c1f2569ab627c3e52a6cd1ccf55ac5ceb94b1701f29528d69820b13c1bab9cc615de454140b1ad95899937da07b378e19c6a402c5e235af04b9151a67988d426630dad555c169363bc93bceab5695de51681eb4c16398d604c66c89ac56eaead87ce9ad742e431ef3079283d86f0d72758260e64fd72f8e48d86b0d29dda48b29a07de606d5235c9d7ea00c9f533c99e7942724cc7ca07259ee94d5c3cb25fadf7320198f171e065a8df6fd45f8b0de0fe5c20b3cad79065d5604d6b54eb7c399e56ab04ad30e6772d738775a3df0e6395f3eab3aef305791ac09b8ed27ded207c071ca078131e62369bca7eb01f281794824cb5a6a314eab0fa8291add5c7833c9f21738f793ca693601c167954c935ae0972ea665d0d7571e0cc785b1643 (by decide +kernel))))))))
    (s 119 (s 100 (k 7 9 15 0x1baa1dcf3796a7aaf5e97aa9580db1ad789abec0edfca9d2bb075b8d1289b3d1982a5485ad499a74f75c1c7a134a01b2279804980d96e5b4bb816960a6cd3dca79bd7859af9f07f04bc668566a57e3c795eb5c2e3b19ae977c987e098bb97cac762e15f295e8cc06e9719b232562e15ad6a4e8bd5106be7f01a82f17cf85460595366c6fb74ba5f19d3856a4ed207b4baad36af2ed2a30583c0bca748b6e9f3cecbb4e9f3dd6b1af0bb4e1f6903f964951956d6192481e5ce13b7ddf632ba275ab5550d72689cf538dd6acbf3d4433dfcf5007e16036c675b8c8b9c99703928ad05f66eb0588fcb7514fb35180d13e251f3a538288c0b1af32e789cc9b46b27d8cd76a1307b1c17aa77ba99302dc6b3593a414238409ea54b817c4172bd9c108d402f0d9227b3a938b4aef3a352a8806b9720460352f9004c6b1dba9e2c4624ef02e102fb5d871956ea1c4a13aae24a8ea869f893ac49569588f2b94e5e27dada69b773df69a519c8d547b950eb6c9b773f1275fe646239ce541e82247b950eb32605f5683754ef6a6c0af3f81adabec80bd1aaa882d57bc0b1acd54702acd7cfe0f9c671c6264a0795724099307813137551f05aec60a0be5a87cf0139aa56558ad5bc0fead060aa0aa52a71ac14156b050be15ae86c4d499a9af96a2952f2adf367b1366e3340ef911d7d96b59ab0d04b1ec6659e4066446336c797d97a3dad0b (by decide +kernel))
    (s 94 (s 92 (k 7 9 17 0x15a2b60b2c973038a937c16b5680ca9608076363cad2ef315a84c280e5992e7374f90632afcba526e736418cafeaff2079db00b35dc4fd1b558f16a37706dcc80f34d8c2b63c2699a1545249acd03b0cd28cacec968cc7e5967013055c80ccb273406ca848dec70972e25e8d955bf2406e5c16c9c4b6ae070f964e14598bf4f0b9733c0b76651d42e5f2e0334d8fd676d76f96c7a7f90165cd95091bc84503d1b80c136446ee2c6c34563c003f1f2e042ff0663b4dbd9709b5f2e0574d0b12d47ab6bc314f1d59fe74e538dbd91e50b12dd28403eaeeb74a297751fa9f714f0d736ccb25ccf265956e9a4937bacc9f2df018e5e042e5dab6da634999574ae5c46a1dc664d59e2e97bd0b0ae4c36ccc8ab2533cb8e5e16a4224d19b8326059244bbd1ad45ae6834ba54ac52f42b456dd3320507dcc568732674a0b4c900939291ae50be8262162588dfc99e844cdcb9249b8a782299329dd942a7c3996e942f462bace499ee4dabd1af5a714bde64d0603a18cd26e0e9faa4cff32302ff32b35f4b36e0c9e1cf970be51f35b259334546e0e961c264802cab4563a82ac4b02ae551c0d2db2d9d2c39c8d438cd32c9998d6afca8079b658824e4625f2ae4ab826cf2cb3e52efa58736c897450670a8335badd88d9d261c32c998cd8ca33a53212e4763e2e17d5a9fab56694a26210ac8ec6490ad8e4a97b5e334dbcac8cab34800afcb14d51887c921660b89029864a336e80593852e70ad480ab2674387cf0da5582dbac485327950ac89c22928dc3a7b7d83836182b1e16d5381a128c5209b3d3c5452c30c951964ccc6d9714e812e47c5a93 (by decide +kernel))
    (s 86 (k 7 8 12 0x6d0da8ccbdf3e7f0602588c944e2dd499a8edb1f166ae9b6f47b1eac711c8dd3473262be7966db89f43c6cfc586d32f958e52db9b04b11e8c0b94e5e27872f52723408641389f09818adb3c8d01a04cc82392e0b55b0234e6402dc62ae971ba68ea3848cb6d05097ead374bc29c604c17cf1511f1290b680db665b4d98adb71edcd34db09534531f073e97c93512e6b94a322fca1232f46558a74483395f293269efc0192d77cac6f8297a9a67cc12acb6f94e9739532ac10221a7dc4b3262b528569334542c07437c8ad93c4b5da8dc0eab9586d2cf9f65b9212d86e95c89f2366709020a459a0c9b8d54fbbe6998ad01a5e84f588fab (by decide +kernel))
    (k 7 9 14 0xb480f2d4b528c1417cb11fe454398559f6951c12b2afd40fbbcf3a7faa565cc927c36e490e79b4a9f0d3cf2a483a561595b8cf27936ee33c970f395a57679a4db86d927694ac068bc1c59e2b25c07eb87d9e0a6cd2b9023eac13a78702acf5cc20599fcbaa0580cd7cfe21e0ed0a6aff3a4b344b4f0e60be7a80ac0b01a1c01a1c72e25a58515765e8c922013c41cf2f6c86d02eeff5e1db60b8b119b3d3f540fd503f2b0adc609d00971970f395ddfeb15eef739b711d9e69bab488c36ca629c1cd3758a88cd980f4f91d598cd476d81005e9cf377c2e2ccc46c4e554febc3bbe1447d5b0d317781fa77cddec7626659251949e3dde7985eac4625acda4a335da3346b1b199910965cff224658258b8cd96e605bad74922cd6d278749800463bbc13a788f4795d966ba735f3d40cda1816c35cbdde4932f2fc817a32a6242d1c89e5c66d1d2beac59d248b352a04b1da8c4d1440e6f8aaab04ef82cdf2c702eebead39e658bf55ab536c99fa7ea467cba72a35a1d5bd76580d0b (by decide +kernel))))
    (s 99 (k 7 9 14 0xa9c1318274e57a1d92892bd06f5d0c56d97c0e07a1f4ec915a07826068371da65285e9ce68d6ea24e30583c14e80bc4fbcae9d0b2ad074b2a1dcef5660b99d2256e52b2381e64ef80b7caa0d0b62fcb6cd0db2e0192f64aaaa47b12ed40657a0f86230cb673b9cd74e539025fa88e6b94fa88d6b1dad956701c6c7a259367d2dce6a05e69699301c6c591729c7478c1e678264f035ad8f7509a0784dc66e5da6cf19ecda8e6e06c5e96e331baf9f881313ca689ee3f5139f731a7449d38c0be4f1c4eaa21c6897bfd5c67dcc01609e45b69b49bc823de261b12cd49ba51e4ef71d8cabc7d6dfe0c975674cebbe3891ef57181d333e789cd7186d2bf18188e8bf58ce9e1cdc8532331b1683e2c1363933744d0d66e0020ed023161366f22789738118f81a8c135bbe9bb10204cd9b6d7c9534b6273b97208b6ce541f8989cee7c831e2546b6cf00a71afd58b42e554ee7828d00d83b8e0bc4940e6dd2fe526629a3a81123d1a246bd5604df5754d9b96e302e5612e522df72b89139581d66dd2942ba305ae3224ac5f0971c0cf9a11572b59f849f383f9ed369b98952af8b448325254f12278c0e5285a8d8b41a93 (by decide +kernel))
    (s 96 (s 118 (k 7 8 14 0x3143f80447895e8a7de06c5967ce0b10471934f9eeb0ad125912c56bbe91ae8ed5c7e2068992a542c06c5b0d12c73ef2519a522d32f5e244d122df131c0cab2536ee7ae4078d77a28be0e55b16b943ea69749a56135cb2530c7c8c47396bfcf77800afcb252ee81cf0ab058c28f626c905beb6cd065592a1e4a15f8e86f91cb9e8355acc840b5c65cc168012e4c1d76dd754cd387973f1a271215d1ed352f41826c042bf1e33b5c95de2932e30ac89a650e859570bde55e6b86d86299b21f19137ce37f8d8e5c0f16a44916c344faf9790c342d8b5184d09a49d2cd9d2ab1930304af62d26d963c8f4139bbcabc66cd2b6c9728a54af41c6646b8a57e655a862dcb1553d2956c7c8f8b (by decide +kernel))
    (k 7 9 14 0x6af9c03a9d29245e16794389e0b84f5d0f93dc43fcfe03459e055be4ef43fab03929e4eba01b4ef82e12e73aa1d5b24b3c764d66f89d259285c570b8cab25b6e08b32c9562592e9caa130b15e8216f9c0fe9d0f61f560341d24116f4922cc1d70f9fc09495ab4bfab41e174b094284a1656addc8b2c98a7048712c12cab35be12d360b41c0ce6a100d870995d3ce985ab701a9451ada1f15c16f87487c882d6b25f6e9790d25f6685c17e72582c08b0415864a879d31641683f2c86b9c960f07a0ed486b0708792f4bd4b04ac950ee5072a9186d0561c1c36e9d6a2f608342fab62c4609df07a67113db7163252f3591956699bcf215dc7e341da987d88e20f1ca0f1e1625aa62f8eeea47e9ee4994ad68996ae990e614fb2eba590d6ae43439a579cd93c483b5744ab0ef0e715b8e55130951ca956839183a9d3f0f56789a244951d11674e13216b5c8771583dcbd3db325edc974f7105a5721062362f8b (by decide +kernel)))
    (s 95 (k 7 9 16 0x2664f13d0e0963f975e9953d8e140f7574e8faba481ca69d34cf505341d0deb64b1763fa82e0fb30791a2d60cc25d4e93c192c8fcb252602e0c9647d5b164956511253b9e7a899bd59365b74745369277dd69ce8a2b853cb37a4dd675a7764933757af2b0562ec7b1a2914f759ba5c1ca6c8b4fa2c2913d0d6e29faef7ca324eb9adb3993ae0bf2dd6d56bdab0c95eb81f56c5ad679b1944a2582d53b3e5cac1c031c178b82aa40face2b9591f97a302c73e7f0ecd0ccf0d2b15cacc850c7d7aa50e02fb9591e8cab44e84533fd7560972b6c3e40c5703f44038563a6d93d99b25d56bccbf31db4475a33a76a397ac29e664f7a31f96c58af67cb15e1daa52ac2897eac5c29de031cd82f9f19e1fb38afb249a41120b9381f03916c30da45a74a056391f4029bd7d5a0c474be19440086f8ca2cc09898acd20a5b18578d9325feba1c4f13b244a95cb01e2e40a2393e964990d5a4afb3e381b16c3c60bb1d96ebcc95708d6c99be116eb5b13252642c79afb24c41f8e878aa48fe1441aaade0435d2d57a54ac12359572b6a14c362d9688138015876af415c4b9af113d07e351a93 (by decide +kernel))
    (k 7 8 14 0x1a95f37f1e8b37e337f16c58ede3dc68bc79a9ac9762c06cd313cca2e96e372c99214996d09b8df8f73c2689e33c5a934b71a260e74d5c7b1fd585917d9d3defa4bde7ddd688d07c9c9644db7ca815fd4f5e97499e49e4ce408f32e710e912cafc51255e36dc46c96f42362f1c40b706ae4c59d3c712e335d03b5c655e2c5853e2e3345e4fa701ac5e307d3fae307f2d8b11b25b6d37a2d2c98e3526839cba5723cc890e1b70b12c126f4a27c8ec78c17e209fd92271b17c79ade3c06916095fe5ea23629f166cf4f11bc7f2c964cc0689e2350723527e3 (by decide +kernel)))))))
    (s 122 (s 102 (s 118 (k 7 8 15 0xd5bca84a09e1384f5d5c0c96c1c4ed913f9f55ce4ebde62b94d9ac4b34c011a2f56a32262a6b074a7c42a21460ce92a745ea4a41d408fd44fe7a8aaca9e2f1f491ef4951851aa46235cf151bd4694e8bd5d015e938dd928cdab34e17890a29e1712a3ea11bd6eb74e2dd99f913e9e428eab22c36a9e0373b95603419f28314b07491ef25e262fc1eb978def4258ed9af07cbdf335f2825f56a3f19af5fcaf91acd5ebf666b077ca10688714fd4d9e9cc6b9fa306cb0936b6f9514d6bf2a33e523df68f7caf4723fcfe54e6cd0b8d42b583a2cc6c2837e5fa6dce141867f96b95aeace0ec92adb3ea3cca656a3f198d969ad2aea76522ec753f562ccc6ade271cab7355af068a27984488d472b443956e6ab5e0d29a254e61538047d5c0d0b (by decide +kernel))
    (s 121 (k 7 9 14 0x14dc3e92b4d17ea3be10e5ef4a22d91ad311ce44e45f1a66d5a28913c1c85248ea39194dc2cd44894f06ca3df87916a923de92a30cf00a6d523c5b027f5253aaa2dd7158356d90a3d74b5eb93c3aac4e2a22af91a0cd22df831fa91219a3d9659b905b864798d2d3ca7d95cb562bd7a8d7225d859e2b31a4b45ff7ca735d247bd254614c56ae47e321a4dfc38645bd1723659978eda2b1f8d32a2c4668ff08be7519a58f635a794f534792d334e84dea150bbae0fa9bae9dc9d6d753aec97a9af9c167059cd12f0555c35a6430c864c686779dd6e89f674f45d0b9a569a06bc16cc335786457f5fb44c158c1e4f33a7e67283c4ee810998d1af05b3cad92b5ecfe391c2a1720d75fc583d51a64bafda2ef7bafd13cce9d698b23b6663598b4cb9ce0ff5c3d574ba77ac59d289f35f12acf12433ac4663 (by decide +kernel))
    (s 124 (k 7 9 15 0xc4e2619832f307062379f6669aa9af330591384bacf77af930dc58b7a2d5af83aaca9f968b5455cd384236a894db88b62faaf12f591351e260f84f5d5b283714c1e46caccc2e1617eb8bfd70fa169d57c334ba8b0ebb569f85c2adf0a54f13f5d1b9ff97a73a60a54d38537aeb2b78e647898bd470b17c2c3752f87559175348b562f0a7f923dab44c77c2e936a0cf53e7e29128ca9eafac2a8fabe9b7729aa72afc8e9da8537afb2adf162bc0f13898bde889e2c5781a8c76f9e8953e2c0e29dac1ea9c5e1b62f8252f8755a0d1757277df529cd490ff691fcb467f95af0a89d74cd38b5aa60e757dc9bfa9bee9cf06ea8cccc1eb4f0bfcd115307b0fe71196cc8a468a77bae968a51f75ea7a314b1e023345b791a0cc6ebc9aac36d5fdcfef25e3dafd16863ab15e385346e3e7573fbcf13caff977ce32e5fd66bad7f572f4136d7314f415fb9eb3cfeb8e70a4785f3c8fc3bee6367ba2d2efa5c0d160fd7b2df2ceb5af561686d53d73d1e27af11bf7f044fdfd590ef99ad6ee795666b712e5ff7acde59ad5ae06c37ef73d6ba254f2bd5bd675e0f06b1d987974b1cf9a133c91f54792ac1aa3fad16fae8d09c5779fbc8b8fd5999eec382ca6e8958194daeeac8af05e5cae9fb31cd47d995d1f56f5a0d0b (by decide +kernel))
    (k 7 8 16 0x15ea1eecb94257259c1bfe56f6ee0b5bbe57039198c32536067485ead1e794522f56142986dd3d13960fd4a680c1429f2e9e028e1d3d160ce9c28576494d72f06d4d0b61da893e553e13d511a48b64c661baa509bcd63f905301c2a293fc29e7b966363803c1f2d77d3c051a17d5fedcaa6eeb05c2d7db3cccba4c1466a9c3b9f92e5684fb6ea72905bd7a7fcea787f732e8b2533d3bf275bd33d3c2b5873afa9e2eade586fbce899d69dc9b2c2cbe5f54537c9d028b3f3dd6db2727334cd3a3eae0b7cb92fbb28b3bcdf7c623336e57a3e1ad3fcbed664542c3caff35cdf28c827a7b5258cf9f04f2b6ad56b9157e62fb67039198c864b7831cf2259e64e83050523f85356a2163833c48ba9c7982cd48e1f8d158e2588530563b57ab2713eab22d4b (by decide +kernel)))))
    (s 97 (s 95 (k 7 7 12 0x35215f546ba2c3b240f4951f8c32a41662ca43ece1e429381e2c709853647aa27f8c0b466ea8cf3bac9e8cf3ad364c9c54564b5278c29a253345c863f560e6b5cf264fc18254874c726545c28193a6a7f553d5ff06c3d48531c5186cd09c9ef916e1961f93aa8c2b3182a8654bc87ea079583a8d49f57a9eca77f59a6dcc8baed4ac970f2588d6b (by decide +kernel))
    (s 89 (k 7 9 14 0xcb1421ab87f015ca6f3231409c320b6c1c6f0264dbb668d5f47e1d26813167791bc3347e0df6d148cc6d37b203e11bd49813cac5217e347a13d64e3cc49258a78bf1a336cef7a2febeadced98adc5b103cae4e1b408c03325eaa930ae9255c06837bc9531aef2470ac1eac2b5e4b05b45ca9c5d8f144bd57ac8d96af21e258280aeff7ecdd638078881b95072ab12301b57de7d990c52b92a30fc82bb4de26afbc81fa41cf1307e28beaf21de60e4dfb6f8a8e53b195c8c36e1ec211a82b8a72983c9f82c47704f148e5329ea484262b640d78e0c8779c5d2ca690d26e9ef946723119b35ac06877d5f3f1291cb6ef05d26b95a50be96ca4392c32e56942faa206b64c9fc563d2d928dc2843aac321b5460d32a742615b8d193c29cea404a93c688a476b9e4b367ea07b893fc67ccb685e3596d46d37081ea4f19968e2a104815e0f0b (by decide +kernel))
    (k 7 9 16 0x49b0952f57c33bcf97071db57f92968b961c4717aadcaa36f296bcd2e423121aaad718120ea994a9351d57a59ad51de03541b7026436591ca5afe553e52d7a935185644d949be0d56034d4dbb7322f2953eab9666972139179489c4996d2ef6971812abd2fd56fc212f8791833d501b878af29fa01b15cd9959d28d2b05bc4394be428c49b2a80ae12a5c816d84a97b2c040ce6a8eab2a779fabc9130ce56eab791eef27ce5317c3698cb8401a549a37856bc1de6f32ddcb4db8de58430a9aef337e91b71c917aa72c19c294b90bd89ae6ab2a62ce12d7a97a4ba7e980fefb08ddc3a56bb54d63cd97106e69c044db9faf11aadf872a695ca5af2a057898389c17c8732dc19a97558d745ba56bb258f8334cb734e96e7850ed36ee40ce14ac3953167498bec72dce86f2c4211310662a77d82a74926e030c89fd4a35a60a8ddc0534489fd537a27aa6fc2dab1e65b611483314f1ea42a62913c08b4d47396acb6b8c18d7e3 (by decide +kernel))))
    (s 99 (s 121 (k 7 8 13 0x726a6ba35ac566f06619d489e226b94fa88fd44e959add1ad6888a2ee3e1b25cf8c89c9996d1cb965b4b6d96244cc199af244ee1cb8c95e4cc3305d13f7a9723e1a0eb282492714c2cd7272daeb07f73d3a4d5ac098e4d6e9ca4198e7b98e6495cd072cc1a59674aa5dc6965b6bbe5b64bb962086a0e465cc33a3b3a26b44d746b5a2e3a2cd60e0957a7d2b872f940b9aad6e086199a14c97d08391f0c8b5da85f4f758cf9700860991adf29f5a24650b9168a75ad68aeab5a0fa9daeb76e5add7f2e4e8f9f6b9149b604d1be26479a2f2982d09fabd6b5a4d93a0f46ebc0e6c1d0963d3e32ea9cc1c644ef590dc663 (by decide +kernel))
    (s 118 (k 7 7 13 0x63077e02a51069ab5dc7592a25e43066983905af57181335d3a5390b794b9e35a0f16974f1bc5982ccc8b7cc1f4f276502357904331f97ea942731ae3354ac18272f100b03d3d6876a538c09ba5cf16e0a943972c6b41a26c359ac16b20cca8f36b20cf598d74b211287027159178c1f12ae4331ca64bae44f37a566b800835a16a3 (by decide +kernel))
    (k 7 9 16 0x33247b9f3247e28b766217c986e47e650b5adc01394b37c9a6dc08068c6b15151746ebd4e41b3d4bab53226c817cad1c16b5c2a177ac6f193be140b2b548d357de77cd95eae9b8cc7e782e1e419e55efc4cb027355b514d98175ad76dd2d4a999dc6a30dbc9aefa77e15364b9c17956b7004c1686c85adc18cb205d6fb2d82081334917296ef811b98d09a9c13952bef8a933d5255e8ed5abaa7c3c7b337c97de729fac722cf8f69c7944b8124ff58b386835da97c5eab419ca40f83e9f5352bd481e64ab607a7833518ab9e0a4386fc31ad186e39ba33305f9e666f33f160e0cd460b9f2014870df8645a976a891bce69169b7efa3ed4c5e6ca5ae55c6ab46f22acb9e2cc13bedbe246341ab3ace912f7239a44d14a98df89174ba5222b98e06735d401531bf1399aa7990e645ca40ee1941305ad66321baa314e485bc2dbee0199c2c52140bc16635be968b7308342fcb9565a3b50ee95aceb2a6a916e8296966f0ef2cc1aee897083449d7a58d6390ee45913ccdb7127222424a98df8a45bae07a31c0f5255ed6ca6b9aada2ca835e2e262b22c1657005e26dd6b3190d16b2707eb23949003f76c0f9247996e99d68937f133cf1394ef9ad70bf7aa7d884f13fde6b8bd0685a8e53341b78883f59489734e96d741ea95a6e971e532cc1fe407449660bf22aed5cf81c574ae78911765f2c1aefa7e4a0e12fcca9e2a5ec99bc141b9721169145e85c0e29ca5ce87200a1da6d7369b7cc4b54d71a91317ba5c6832ae96e337ad2d355a55dca2bb5a523dcb4a71c0ea9a25d3f78e56859d178c3722f53e7b9132d6468352f8623 (by decide +kernel))))
    (s 96 (s 118 (k 7 9 14 0x2350427c66b091592d4685d653307319a8b73516e0ccd45b916bb7c18fcb95e2d72595cdd0c703eae5508469a50685ece5508d9b664f01e33e684d3288a539a1233f520146751bd7a16b5cac9ed4429fa90b41b26d5afa3d1996678b5a66930a17b3f15ce8907f5e3e7f163c569b9583cad13eae55082a49e2501a4185422f13d7a17ece14ce6ccb283c684e2b2cd27c2100d320c4c8f301addd580bd5916d5a6d73d0bb520a4b9f208badb4a03ebd0b11c17491da856b15fc4d36a7240badab4c3409c6b4d460b7574f73c2889c069babc444c87eb27d3e14668305eee0baced51282cb6d481e16d5c27122e9546c0eaba8d52d47eb0348a0f07c53eac47aa47908588930db05c2b318d708de0e2deee28ab916a9462168923c13d485853849d71bd92e791684234ca654f5cca6936ca6f9fd53cf5508b303208ccb2b598deb (by decide +kernel))
    (s 121 (k 7 8 13 0x2645ba2f79168ce7492a0e41c635b6d5a49a9ddc68975a610f0b455ad2c49e629a2a8c8745b250b9e5ce85e0b3cb9d3bfd0d689d521bd645c8d23c6f73f1237a568311aa526b9d15ac460a73e84e45e2b8c203d4fe35a74be394470d1515c68017bd460b259284e2b7a1191614d320ca5f1c3ac9ae93f176a138ad12203295cb462f31a23a4ff3b2fad1106a44f10666bc342705a3f943c8ccb22eb2473af6ab5c76a96059aa0cf2e7a853f0b1adab451ce1d335208a11eb199d0d9e27a9d7a36b9149b7a31a45f18166a6a4df0e7735422daff15e89b62321c85add5d5c9e2b9e23c5d3edbc8d068aa7a884cc8d5d48635e1663 (by decide +kernel))
    (s 124 (k 7 9 14 0x22e772067c4f04491fabce22f0ea366bb65b94dd58bf399b08745a251486794a4521e7347d739c30d991674e9247c526fa23dcc6953fac8b49a4df161141ed4e8866302d921df17163b9b30e6976b074ae93446117af22c86039528fae48687e2674e6b34c5176a37a284f5ea50f951ad1427ac6f76bb14bd11d6ba291c8bc4c6b0420d3d10cc64340f25b5c7de92b5d8416f44342c9b6795ae4714c8cf2790e6408bb50ef073c90c86c1caadba395c8cc6093eea7e08b5442fd5a173cd6b473247bef4dd26e95260f7a21a52733a6a9a6e8a2cd69e2e9e791a7a219d7a2f134475f174bd53aeb455d3bd12578baaf590c8b71fe69b82a73acc1ef59923b9e0f45eba660877724e674dab14241f594e0d609d75a3d6459e4174f0eee4a9253efc27992a1321c1799120d663c2d73edd0fac897e182b9f3d73d5fb3e05993c524b25fb314f0cf9a132cda7e2845c485922eb36b14c148ff67f5e247d27d9a138ad124bc791d256f42e121ca48f7662cd7145b96b9de31d0b3a759eafc7ea73cf3236af536bff58acb22dd8623599e30df146ecce799659bd262bd4b0d0998e0b1dae78ed91c64f32cd222dcfd54ace99e5cf3cb9fd4e13a7c8dab44c83c893318d683 (by decide +kernel))
    (k 7 8 15 0x3a99dd4cf25a83cb9ef9ea33c97cba731a67b56a364b24c68ba733c97db7828f399d37529a74ccfc9f3fa8cf25bad519b37533caf9e87c965986f5df33d76a1ef5a2d5af1c1ad4605cac6488cfd4d68793cf535e620b72d56b5e04b5ccb01b660ff3ed7cf81d599df25475a7f3d1728cb7bf5667c4af7533e9fcb42e4b95ea2d3818deae5657a9ad0b31ce33c3be66939bc7aedad732c0669bff8b7cac58a7436422cd30da55b0c5eaf23ab366cb58e67f0d46b5c2b41bd4ee3f56a3c98d01a2a8c8bccad2f8e40783d5364b5ccb7cbad94731acc785a653297bd110106635a235fb4ff822fb6a9c154e4582daa9c0bb5c2dc78d69a2c703a654647f00a74aa3506129c6b54a0823263a654645f2c9e32c1cb9c91c07c36ad4b (by decide +kernel)))))
    (s 95 (s 118 (k 7 8 13 0x119139a89687153ef8194f8237e6d993ed4abc5699c1ae60b81caea58991c2b6398d9bd8eb7a64156bbe757d359be47e218bd8f0b7db98d72c046b58168a27a298d966fc40f5ac47031cc975cbd09eb959b24c729588c299841a8d53800e214685703b2694074a5588d86c960072a68a7dd818d90e583b582ec16b80f86bd4978af19226188d92f798e07ea894e7acd3cbd0c2a37322eab601512bf55af898bc29917eaf5a8fab (by decide +kernel))
    (k 7 9 18 0x95ceeb3740d1d3a491e030db8a15a258e4a670ac0b51a2b45980f072a4bd581f2365ecc8c53bd1517b8ea734ee42cf06c36cad028a7b55aea791ea4e93bbad1783eae6bc64f51aa14f1c1f2c053e9e88e9b674ec99103c64bae74615a29d0dba4d93e0bd3f968a6c51c0d23fc13e42bd3f0cc67904c1def7523fc566315a8de3803b50e01e0981a8fab5ae93ab62be67b993ed369d79f25c2a8dd7e969a6d29b158537524ceb1ce86e885fe70a744cd39b2da2f064a4792f3c9487576aa303e9245ffba2d0af82b370345afce478a2850932e6476bb9e72566c17a5c1dd60f5a33775227a8af99ee6ebdc75227a8a6b4f538327de2c9819d5b7f32b4d1c960ab9ca614dd62bbde5374f0598fcb45cbd1b6e9cfa8e70b6db79f7cd16d62f7a61b2dc4f99cdb7fbd64302d94a68d3d5e7f0626d764db04e29539e6bb4bb94d02f4b81a2c94d75c9138075a8f548f8cf911c3680ef994d45b6b1ce2b6640f878953caf9e47454605e249ac3ecbf5f6639c0c36e248f77439b97c933afab5af128b34c4a4f29b343b56b2628d2691f6b24f87198be32c37aeae12cdd72cdd73edf830d09baa8d53fb3b5e1a178af33498ad533dfd629aa67925b0e0b64c77a4b27cbd1c256b7ace98ede23333335c27af66425b2d9b8dc092d867ce9285ca845f1c6af6958ed39ba39045c579b7af8e42d28fb6dfa9af46f585385ebe2fd4b0d0bc1edb74ef598d0623 (by decide +kernel)))
    (k 7 8 12 0x22b9eb97a2a60b4298cd9bf062dc723ccd5afea474603659f46a2ce6b71c31c80d8ade9cf490391e68f297b9e034fc2dab34e89a3c9e74f72c83252917cf72cf2433a60366a168a2b45eb0a6e3453aed4e790c2c46459e58f09e3c97168923d49a28b0ab9156648e08fe19e748979e55b9e7cb72ce9c24f325dc6925397202988d066981a0dc780f0f062b247973f09ab3ce0f8ba48f722527e3 (by decide +kernel)))))))
    (s 125 (s 102 (s 100 (k 7 9 13 0x84ba5abb8d6ee94c35512f523cb014c0693432b4c29cb8ab4c28435186714c9abb0ea21e0df241268ad8f8b01b14c554f0c89fc5cd3468bb1df68504b918ae2bb315b1b672ffc9d6e3a1d57cbcb7590acd1e070c83732e5baf9486a30a60ed6934aac51ec34060a75758646b132c86a93bd92b465a9755e2a77d3ad027588c8b05b5a232ec00da054aa75a244b5274d8e03b59a072428c29822deb359f13ceb83c76ad11693516c56d982e83373a62350b91745a0a1322c2988f959274dc59ed7a9204b051814a183a93aee4004b52c13a06c60dd74bc32aa33b0a625f16eae7449b0369f72e657e289ae7a92e6a38af14d98a758976b17970e80623aad07c3592d4fd3979562b57a1e94cbb194d64e57d97243d111603bce1cc9953b80d66b57eac39d775bae0da83c29d5abba9376ae5cd924df97ebde7672b12d855743b5039d0cd9e43755abc99bb76a6cacad4e170196494ee03556a516c3bc9951e74259276f32d5a2cebab21daa771523d07ab87407588d0b (by decide +kernel))
    (s 121 (k 7 8 13 0x6367a2e8a32382c68326a242ae359aa172a0df4cf1482a447f59d68e1e32190eee7c50c913c5cace886dccc6f9072acb78bed9aedb986f12e6537fbe50e5db8963971956cb1955b0da77cac860a71b26cf9257833b19d55745c64afb127f542e1b479c1f8a24c466775eaeeb43738a7399795e4b639194d16e892be2ffac94af426eb4311d5683a519a24e8ef96a17016b0df387893bbf06190c8d5d7191248cc6392e390376522eca24eeb552ad469249361b4e629a1248211a25d89833b1ed7e3 (by decide +kernel))
    (s 124 (k 7 8 14 0x2d5a82dbdf69b71aaac94949619c16348df7bac1dadad5433f55bd56e0c49fd663b55bed539a17595a715782d4241ebb6fbb9f0b06ab60f9c972a8492ee1cc49e262bd56359cd4241f79b9ff106ba66ca8ad7f598f3235fbeff5744924b938c90d6b24d977210abf06859d6fb44f23ff35c2ee51fd28bdb24789674d26917fcc5e4585375753a785dac28afd6750b178911674ed429a164a45c1449a8d12f15aad12e35baa17f2e0a85ebf62361983035862ce0b31baa37c571e3aa55ff3f7dac506bf2ca6b9119f7b975cfd4d9dad7268d9fae1b6b9dacd3d2cb9c56eae745b27552e674e4d59964d6d734bcb52a1c9b2dadf41718603ecba8b6ca68b15429aad53fb3e55fbd191ef1fbceacb625d5683 (by decide +kernel))
    (k 7 9 14 0x3d7ef33c01cdb0079c87791f79966339a678042e1aa30ba42658e628cf6555b35a163933c59be4cf42d1c13958bd972b0c8960ce925c328bc4b2a07e36515158afefe4d9c4b2b43d57eb75d390a65c28936212496ef32c03a6172e0ce03a747e342f6ba1fa6c3e00e9d6af1afd2c05b8a6afd19d196f360fb161f4ee358e3ab7791eec68dc6e9e442de706d4f1b1fd6659270e73746b379459fa519a3fac0649d3d3156fd70d32f304b5e05a6e06fa4bb7720ee8939ad4feb32ceb31b2f5156db2eb6bd3dc75f30dfa9dd69ccb856aec2d7aba4eb724e0f4e9cc07cadde0a3305c2b33cac17a155f299d6b74b5765b74c3747d663eac19d68598d9542eab14cf54595af7971e56030f779cbc02b3e5abef38aacef98b395c134878355e8d95950b856ba1e63066bb2c53a1559d74590d9642345d8eea61f12dc5562bf780dbd8681c13af538e383b61997559164a54aaeae349a479548eab41f66ef03f27074903fafac5e65897b5f8d4b (by decide +kernel)))))
    (s 100 (k 7 9 17 0x65d3956ab7722f2ddf2274ac3bde5084cc2ab2bb6b203b27d9aad1e2d5e5590db3635ac3215cd48f55b8cd53bb6548398558bc8de551975aad4b21de4dbb26f27590ec38f14d2959003a9f85a361cf436cf03da40f05a367ca48eb5996a5ed645de4e691e0313e22b44f00d5a26ab13c1779a3aae5f8a979304b11e2a9e809f2f122e6e93a09f093009b5baa539132ab82dc60b0d8ceb82813b53ae958ad871ca46af2e3a1dab9f6feca52ab8eabe2ed528d35ff1ac769b7a125d810ec08e32f94b26f2958d48c4b74a50d00c4655be44fd5749172af2f11a45f152b8212c47d5f2dafef8ab8ce339cdaf555572f6bb5c4e9ba76b74c8766aa69166758916e5d56891be87a4f9d5079b3bc8df0dd1237c1753707588dd4596a2b55d96e913c79dade509dad9e6a2ce0bd491196eb439262b6a84e72d7ce447059a4cb4ae52d78a9df558d60352d06ab579ad5f29138d7059a9ad720b5af81899cd23c4157791a31a27c0c4e535788a3cab8c89fab21b66c6b7de7b223bc89e274ae322789fab419a99666cba52add3a7c0e9d3e032e166ff7d8b2d1c6f62dbda72b01b132491c469c996483abdad0b (by decide +kernel))
    (s 94 (s 92 (k 7 9 17 0xb71926d555fa856abc9d5b8aa170adc82e45d5fd7aa87d7701aca4bed72e402bb21b895af5685c57359643917eaf770e557caccba487714b53a4cd6d469e54bc29cbc538aed9ad9a6ace1a4d246761cda8d595d2db2f14e5e928cc86e5603c19a4d361ff5b3f19ee0ceb999553fcc9cd3003997386c3e734b9957632c82c0d324e942bb11cba5a238266193af4a25c8cfbfad43b129499ab3f573f9499e0c950b4acd3dc26eade4eca1cdc9d285c166986f0961cf3934ae38610d61c93050ee5b65cf3df03641be8db6c25d9e0d066836a2664371917ad056dfeacbaeab864b9be569a76a75a832ae4624c132e09560b4afcac03e5a8141d8c2ba1ba69375a4f4926e1cdc8ab05b77fe4cb327498bdc02d44c574a4de8ee32ae95cbd2d1dc664d59d2cdeaa25c99aaaadd332f5a4ce58ad0723e56be932741c072c4b2505b3c6387305a8de1b82dae02d4674912d86e5d2a50909980d4be53ee1ddc8afac931c8c98a68e57e57d9624b072a7e966943c1e4cd544bc650e6445c8c4b05a64d9864b3f5827c957a5d6779439c1e24266f91291d8f8b (by decide +kernel))
    (k 7 9 15 0x7e568dbaa78f01a4715b293489724cd2ac66257f5a9665a36745fba56e0925c32e57ee978964976f292bccb21a968b05213a6d13c170913c84d7d5d968cf74459a2d45a65d95a62ad305a27dccbc7db3249f29a6cb4ad4f4daa98a54fde8cd69ccd99a9ac173565f5603ccbe7524ccd6e5f633238f962fcbcab94a77cbe8ee7067bcd502ac566fb582fab119ae23cc56ab55b107b8c7357aaf16e1922c3397e8ed685871957c5aa97716fe35cf1cc8c8b5573c5b8245822304c9ab31c9b701ae5c2c25c9e37929de6659a33facd297a24d456cd67cd1265d571984b5556e7ef31666b62fc652e5c1644cd4cb9b794c1f434cb72db6c8c8b12cd5c898ab75f8614fd56cb3de7299bfe889c2c29b3bc9331cef728c27c26cbea72c59ea476c93eaecfde959160352d0769256608ed2838b350cd9e834655d2b8c17d44707f5663a526f6900430540233523d283367a0d19566ae944cb01655ce1066c4c16d305f470092cb658021fadab1d0623ead0b (by decide +kernel)))
    (s 99 (k 7 8 14 0x592543d932a75ba4c216435acb3edf88c282ae572912c4f8f9e0413f8b41bac1733adfc943aa51317a0e0b118d6aae797774d1e0b1274d9e940ba51304f74d8e0be2c33957df41a90dcae0b953ac86e32ca5fa32f43f2ca4db994177e2d12bf771d164307165287e8d12e4cb25dd2fd12374b8c1aeefc8563b8aef8bf323d8966b62f60034188f96c4291d6b0c9a91e89b8ed2e441ce459884e8aef9d77293c288d55c66a4ded4eb88918978a53a5c76341f165582e29d7024a56b70437536eab7f3a580f9653a31a5bdc10c8b01ae78e6d6c934a1a01ae7ca6d748f79fd66a95d972c982ce124c139d66bcb2c72fb35ff92f2322f53a922caf35c71368b73ab583ff3a5a51b3752662301a0d4b (by decide +kernel))
    (k 7 9 15 0x146b77756be0b6ccdf6370eb0791c4ee7e53afd4d7c254fea11e1645a24c32d703e1ea78678bf192a9e27aa80c1e2e8483eb3a7870172c8b157107badac15012e130982e800d4bb58bdc6c17d59d3ac91e14c468375b5ebc2803512293493af0737f2f2b73ea0a39b0599f4f49039cd39a35f518ceb5ac8e9b614eba3fb2dc4bca6c5e77e541645198cb17be6336c92ba383ceb21ad62a2a638523c4f84caf5384c8f2b2ae3227b65d44b0115dab0fab4188d0b05cf3bc4f991bdc51e0f4492e81a91a115659eaf084f95d65cf6bcc71f8f9567c6f7107964ab55b214b11a1ed4c71e21cf91858964972aca1f483bd253bd272ba4a0d0b1180e938ae776f0788e0685325526ac954f349a719f57cbd7a8c438ac9af5785917aaeb0788dd44eb5a1669fae59f2c0164466a35b246846234a0cb2acd20783ccbabccba8de65d5e166321813 (by decide +kernel))))))
    (s 128 (s 95 (k 7 9 16 0x6658bc658bd0c66a502b35d0aa0745118138cbd277b2a2c1f56d97ae99a3e1d2935d8e55e9244b6ebe4d1cc98ada394d4efa23207d0ee929f560924bd13bd139304cdeacebe2b71b15d164bf3e32f45650d57abcac4639c0f48340f6bfbc9826d82b3776705f9e0aedf5235e260f62683529d0cd60f1a624a88f3d29856cb67c30dfc92b98cc9b259334e281387d0440341b0b4582741100c46ab7ca024d4523ff97034663eac8683492674a7635ae92f5ef2a2f29ccbc4946817a3d592feb400717c8d8bde8f595e240f12fab11a0c9295d55a824f4f55ebe1d947380a76a94afcf24e9c156b24970060e86a9960f0b977a8ec982fd61d55068370f5cd16e9d06a77fa5ac929df56bb7d783b26e4f57ef0da45e05d7a74025a2f77fbf4e3360f7a5ac7fb03efc1f9ecb74e0ab5dcd2a7df83a190c471993c8e6765b232d771cd937268b74eb5808623f3c12145becbb904ea36572f7449f3c8667d51bd691c188d29857abaab582e0d95e9eaa51f2a30ef4eeb05bbf0faa94f55e9d0d06d77a2a38e61ba53cf72f0eab47a2d1c299255247a0f7a4e745830182e6d76e016a17eb07d95a517e5a2c0cc6436545c3d9341baa837b9a574a49c3d9382dc99274e804b45ba7055ae57efc190c47d5af3 (by decide +kernel))
    (s 92 (k 7 7 12 0x7a854af5777af794af14b65c3c7b910e5af3187890131595951c9d3d545066b4e7395839a739acccaa5971947b8d093c53191302f168624c2d37ce0e6bce7b83dca85c5c89305a346322775af3e2ce689f2a29c3f17099cc9cae9e4c12e54cbd8dc7aa37eadde63072f950262407f16099374f5785a53 (by decide +kernel))
    (s 89 (k 7 9 14 0x1af1010d5a5af83cd5ebb499794022fab238a810dfd42741aa500109f96d7ca498d11fabc2e946f45c6a04e8a07a1e322b40fc66e7da6cfa59071f1755d2717320a359cd7232e3237997968a735e69f3220d703eac86a36722b8db15fa4159b8190d03d14072415b2a2c93ebe6dfa82c19ce6efbc87729dc2dcff894cd53f58d68b15e7204008689705a0fcb05941faef58330db77917aa2ed46f744922f0299fd0731afd476b8c09144b41a8d183ed60754452389073f57be9bb9cd9aad83c480bd60dd41e2405eba66a9fac6b9cc1ecde160f7182f5a0fab11a2d32724711f5865ce088cd9bcd5c9f342f61e952a911c8d0bfb9c160ce72e5eef1511d1420ddce493602dd00588c89ce44f0ad7a65138d59bad7214bb7725a6c971c2c2d33fa1190c6bcca1721af5bad9cb96e4c321dd1739812b1c73903c8ba2d074b5662341f16bcdf3e4a02f15b1cca7258e19a420342b79c254da9e2de6b363334d57b75c996338ae9375e8c870e2917a669374f0ab2fb2e789762182426036e6a6dd0bd97198064e20a1ac86e335a535c66dcd41994d29ae3e3c7688c6b350486bb71569832bc55a02605d33c5a47c5e51a0271664ea02feb35d3c52e5f8bdd24d9afa4e32182240aecbc2d9595ce6cd96efe3c1bbc460cf542f072f06ebe2ec0d649539248b90e2f97ab45080e10d623a664923a2b5a383470bfae8979a53 (by decide +kernel))
    (k 7 9 18 0xd48f37a2f1e3983e9e942780d80092a64311b8d1ebdaa929c07aacb11e166b491390f5615609524eb8df49ba1d756f895ad39d110c46e361a75dceeb53989f0b0260356f3535b678958e2c0690dc755d67888e190c85353ca40f11ea992c69e0348755b8cd20c29cc936588f0b7a60e120d7ab9da2a290c17a6ecd06bd035ffc48731beaf848577aee7608df57bd1e9d9a7341bf589c10439d5e0bd324bd20051eb13a8cd39953d43d7d5af304ab8b73da15c445bd7ac91f491ef59967495203e9604f13a7b9f89d3c98e35251a4dfab7a78983bdf497bc6f11aa08b11b4140339c9537a6bce1307957acab79cc0c8b7ef8a07d261d3c46947e0f1bf0b02c0113a4e1e07b85670009dafb736217a4c560b847b44b3dbc59ed42e3dfab82cf6d0de99d311ca512bdf8fea7a6c942ee77af0bd3d75e60ce52e942ee701a2179bd32a749e242f41cf73b2579bd71e60d655bc07e60ab78004c4e8a273da2751d678b7a6458539cce40b1bed62feae1349866a589c0be299704c1e7b4f9c30467b478354384f688d47193ee37f56f4dab3da27355efc7c2a88e0aaf77a7c78333da272a62cff2e0cb825392f86f59c4e912b72157aebcc59d0c4e9703d06af35188c6b046f5efe79ed41a1cd462741a47d41b2ccf98ed42f60b9f1645d5683 (by decide +kernel)))))
    (s 134 (s 95 (s 118 (k 7 9 14 0x1a9f015eaa6f1057b1d5265d2b92d06719462641bc5657b0e06a976f836992b798d2b856c37536c41b67d165707810d66b5eb9f793c13635ebad7d9c6ef5f6bb66cab5e94e70d962cd9592b5ed656c4ed3b79ad620b74e3e68b6e7d94ad9569b8942dcd7bb8332b82fd367880ad29928905056d37b264bb361831594853c135a024991907b9336bf1d0eafa83539914a40f1ae95298f37ca40b2acd681f0d0c92049ac769771c81341c347dafc6cacb0ddb9a0d548f2cfee695a0d0ad29a8d5387da04e1f68c9d2913f0469b6d429ed32bf7b2e43b5a57e62361d281e65c1227618244e94ca9aedb2c8de5315fa513fcc96907e8facd90c568f0208ed4127dcc217c104de69f77ad9305d2999381a65abed32496853da6e7d9d4bb34ac13297e781d2c1fb88f6a0becc31324cdeba1fa8e5290c2a37322f8916eabdceaf2578ac08b5572e04aa8380f5a8fab (by decide +kernel))
    (s 117 (k 7 8 14 0x1541264e4ade4cf080cbd0f6b85a399715bb5aa91179a535555cbca36494ef640590dfe0174ef17c0fd62bd0d3fac57a004e2f55c0f8579e30df285e80ad250a645bd6832491026ef4e6f9bbe15ebb2e15ef41ed6a924a7315d3a0d7988ca6bcdb6fff7d0ddde8899122d108bc2459e0d56d34444d56c8598136584dfec6bf24796b8508b24c2c00269cc5681e2b40f81e8b2e16d7440e8b5ac96c6686a922ff2e792d16f75a7361a41acbf500bf2e7c0f4597b59270f0a45b5c29175491e82e15ebc3aa76b4e6aba096c0e8b5e643 (by decide +kernel))
    (k 7 9 19 0x4cddf2a95c96950ce0cd33cad5e6b5bf9f4f75b5bd1f3450bb7f8d29b0e4b3db875c8578cb1f0694c9344bdde9a65782b7cca417a74ca660bbae15042f9d86ac2e7b5d0c72f47b48be558d06ade8376b5e606cf6cf36392d94c650f59b68fbb4d36652ff729b662cdb2bc22d870329a2dc8aef020ed92e61efb2d06e5f192bc09d17b4bc8ce9d7883b51bc2917ca486b7a2adebcd1dac13778116fda24af34e6d9dbecbbc8b722d38122f41eb325a8a2dc8979c570e1533da25f97197ae8367bab35bc96ed6a91a54a735e64a3507a0d5bf6989a0dda4a76cc96f7776f4bb43494a55e62a40f6a5139a06e7e9b6f15e976a95783bb76695c164b64bf48d41eca9dd02f37ac59ca45b8df07c2a53b2857a5168096ed795d0c467b62bc909d125c3dad4ecb0fb5e9855e76544634a66b6c88b99e52f4d06c964b579b5759256fb3fd249a25e6630210c66b2dce2d0c3ad02c69888349be94d6bd49101e8325bb5aa4929cd02f311f97e983d9b8d313d294c669aa5326d9edb485361a8d978319a83529ade81953ba05e623167e93a59e5c0202d41b423cafd367813c7434cca5e992d95dad7975be57b991774ca52cb0250d546a5529af086a30aed42ff3f5343202705a95f2fb5f3e801e43b2df3e7d083df294c4f45adf0be106335135b6ddb05b8169e122dd89d0cd74eb42dd29a085a3ae52bba74f436a68b4712fc7b5993 (by decide +kernel))))
    (s 92 (k 7 8 13 0x10c375af72523e6fea025af5ebcd4be5caf2a67992ebe51a2af35aa9a6eb953227fa901617c2679abbcc9e1694c92bde574baf1869493cf6a9c18694a0f335a0b61b8b14645a9743547b912e4cfca127ab7798c2b9585d3158903792ff2d5cc79f759249b850371ee292a743326aa55cd3a7af14f22cc757b5ba41b8ad26e3ce726cd3d288bc55391f87e2ad1ab0f4acd337e1e6ccc6d2946e48898785604dd38b67a4d1bcc8c6158aa5e1535b28de544bc98ca37ea98c2bc2d29dad29b3d3c56957224ad1478aa65ca9933e533857b5a93 (by decide +kernel))
    (k 7 9 16 0x2d6cf406a0dcc9113855962b45446834514064d46f9ea02b02c76850ed0a41957a3a583fd5eb13a2a3715a2589cd9b918d45459e2e6199b35c94ec13adee96f4e7f5c65130792693492f5e8ecb21f568c2409507b48b0df6f4005d2f9e0435c25588e103c6f84ab526b97a3609dc972d7c298dfae8a14836098520d826c9e50caeb19ad65b6d6cbc2d14d4d9ae4a769cfbe32f565ed643eac09a3e7a013a934e8a04549f9ea06baae104ef3ef5017ddfb59cddef77c2c971adef779cd33e0bfae88921dd4649c3e85cc5779a8986e44c0bfae8bab21ce6ebd3077ad52f7a3785b1c1d868a8df16e2e1775f970b7de1519dd7576a6de0f1966e45ac12f2fab17cfea2a6a9610019a2dcffcf0a45126d82d9e7a4b5826cba7720e4c1fe5efd3c2bdeb5ed70cc76f5f496eee45ad66e0c49fd799860920f9986ff936e24f5986673390c946dc9e965cc53d7a2c930c7697207a34188d79aa60e270e1276baf5210d96af24c964b031398dba13f56bce148f75f14899edd3893e9b75c890a4df855bc59a13f2cb6917654270a45c49a8c2b440ba97354607036ae4c9a90129dcd3a3eac8629ca110a2b4c909b57964923a8c2b5ad152e698e41f2447326296a34f96a02bc2e16bfd69911f95bbc979ea02bd1d269305c911d26b579ea02b5af6b21a0de4f55b0a24e062751be7a80aef6f2c33238a447d5af3facb6cb7f4c676fc67d7b2f971229321c2b51a7cb8512ed4a30aecba4b90411d6f5da4722fcba751ba7f2d435056a4d15e745a53 (by decide +kernel))))
    (k 7 9 16 0x25a4b4ce0cd195aa7ce0e552baf3c6d764e546691cf9c168956c39593c1bc0d7295cb8c99221e9a20918b265c5e64a6093b7925efdbfd364f463565a0f005a8e5496d96b36cff192d33f85e699dbd06ed2f32add3b78376498061524b63d8cf6957c4b536392d04a5346b79254ec34e95f6b650492dd253d1af331caade04d564f6ca5146b7c8d55766ab2592d51e9c66bd3daecb659bc96952d72b35a77a2f3a2c861592db3a08515a3b1386ef33a5340494aec37925cd144ba1f8f6b32609b4ca704d373167d129d6b238aa9deba0d96e9e2ef41a15d4e61f3d5ee89314a1e9e0e13877af4590d79f567b48ed9b1b1e54cba5781b24ce95d15cd8cf6a046e40ab61856993da5ca52ac66a66c3e99327f4cf925853458bed354f9335f9d330b0c0b4cd7776ed5d182e14c35e78341a4dd7bc295ecb414a3de94784cfc7b5d295e35035e8bceaba1aac074bdf4741b44bdc878331d5a93 (by decide +kernel))))))))))))))))

end OMA.W315Endpoint111Case2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 :=
  OMA.W315Endpoint111Case2.closed_to_case OMA.W315Endpoint111Case2.closed_root
