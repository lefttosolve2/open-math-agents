import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H3_R1

-- Credit: @n1stal (PR #175617)
-- This adaptation checks one branch of the original certificate.
/-!
# Physical reflection class 3 on the 349-site board 52286

Each leaf represents a partial coloring. The kernel propagates blue points
from red pairs and red points from nineteen-term progressions. A leaf closes
when a site would need both colors. Independent leaves are checked in parallel
in 512-bit lanes. The nineteen-term forcing circuit splits a row into
lengths ten and nine.

The packed verifier adapts @nijv's merged proof of Green14.W_3_14.R1.H3.R1.H2,
PR 8395. @romius identified this residue board and reported a local verification
in PR 120887. The search tree here was generated independently.
-/

namespace OMA.Green14Packed52286

private def Goal (c : Nat → Bool) :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 18)*d < 349 ∧
    ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → c (a+t.val*d) = b

private def Bit (m i : Nat) := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (a ||| b) i ↔ Bit a i ∨ Bit b i := by
  simp [Bit]
@[simp] private lemma bit_and {a b i} : Bit (a &&& b) i ↔ Bit a i ∧ Bit b i := by
  simp [Bit]
@[simp] private lemma bit_down {a k i} : Bit (a >>> k) i ↔ Bit a (i+k) := by
  simp [Bit, Nat.add_comm]
private lemma bit_up {a k i} : Bit (a <<< k) i ↔ k ≤ i ∧ Bit a (i-k) := by
  simp [Bit]
private def low (n : Nat) := (1 <<< n) - 1
@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  simp [Bit, low, Nat.shiftLeft_eq]

private def joinBits (k a b : Nat) := (a &&& low k) ||| (b <<< k)
private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  simp [joinBits, bit_up, hi, Nat.not_le_of_gt hi]
private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i-k) := by
  simp [joinBits, bit_up, hi, Nat.not_lt_of_ge hi]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n+1, m =>
    let v := tiles n m
    v ||| (v <<< (512 * 2^n))

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2^512) : tiles n m < 2^(512*2^n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles]
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512*(2^n*2) = 512*2^n+512*2^n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2^512) (hj : j < 2^n) (hx : x < 512) :
    Bit (tiles n m) (512*j+x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, bit_or, bit_up]
    by_cases h : j < 2^n
    · have hlt : 512*j+x < 512*2^n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2^n < 2^n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512*2^n ≤ 512*j+x := by omega
      have hzero : ¬ Bit (tiles n m) (512*j+x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512*j+x - 512*2^n = 512*(j-2^n)+x by omega]
      exact ih hh

private def AtBit (j m x : Nat) := Bit m (512*j+x)
private def Fact (c : Nat → Bool) (b : Bool) (j m : Nat) :=
  ∀ x, x < 349 → AtBit j m x → c x = b

private lemma fact_or {c b j a d} (fa : Fact c b j a) (fd : Fact c b j d) :
    Fact c b j (a ||| d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {c b j a d} (fa : Fact c b j a) : Fact c b j (a &&& d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (g m : Nat) := ∀ j x, j < 2^g → 349 ≤ x → x < 512 → ¬ AtBit j m x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma masked_M (g : Nat) : Masked g (tiles g (low 349)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (by decide : low 349 < 2^512) hj hhi).mp h)
  omega

private lemma masked_and_M {g m : Nat} : Masked g (m &&& tiles g (low 349)) :=
  fun j x hj hlo hhi h => masked_M g j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {g a b : Nat} (ha : Masked g a) : Masked g (a &&& b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {g a b : Nat} (ha : Masked g a) (hb : Masked g b) : Masked g (a ||| b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := (m >>> k) &&& M
private def shL1 (M k m : Nat) : Nat := (m <<< k) &&& M
private def shR (M k m : Nat) : Nat :=
  if k ≤ 163 then shR1 M k m else shR1 M (k - 163) (shR1 M 163 m)
private def shL (M k m : Nat) : Nat :=
  if k ≤ 163 then shL1 M k m else shL1 M (k - 163) (shL1 M 163 m)

private lemma masked_shR1 {g k m : Nat} : Masked g (shR1 (tiles g (low 349)) k m) := masked_and_M
private lemma masked_shL1 {g k m : Nat} : Masked g (shL1 (tiles g (low 349)) k m) := masked_and_M
private lemma masked_shR {g k m : Nat} : Masked g (shR (tiles g (low 349)) k m) := by
  unfold shR; split_ifs <;> exact masked_and_M
private lemma masked_shL {g k m : Nat} : Masked g (shL (tiles g (low 349)) k m) := by
  unfold shL; split_ifs <;> exact masked_and_M

private lemma shR1_at {g k m j x : Nat} (hj : j < 2^g) (hx : x < 349) (hk : k ≤ 163)
    (hm : Masked g m) (h : AtBit j (shR1 (tiles g (low 349)) k m) x) :
    x + k < 349 ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512*j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < 349
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {g k m j x : Nat} (hj : j < 2^g) (hx : x < 349) (hk : k ≤ 163)
    (hm : Masked g m) (h : AtBit j (shL1 (tiles g (low 349)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512*j + x - k = 512*j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

private lemma shR_at {g k m j x : Nat} (hj : j < 2^g) (hx : x < 349) (hk : k ≤ 326)
    (hm : Masked g m) (h : AtBit j (shR (tiles g (low 349)) k m) x) :
    x + k < 349 ∧ AtBit j m (x + k) := by
  unfold shR at h
  split_ifs at h with h74
  · exact shR1_at hj hx h74 hm h
  · obtain ⟨h1, hb1⟩ := shR1_at hj hx (by omega) masked_shR1 h
    obtain ⟨h2, hb2⟩ := shR1_at hj h1 (by decide) hm hb1
    exact ⟨by omega, by simpa [AtBit, show x + (k - 163) + 163 = x + k by omega] using hb2⟩

private lemma shL_at {g k m j x : Nat} (hj : j < 2^g) (hx : x < 349) (hk : k ≤ 326)
    (hm : Masked g m) (h : AtBit j (shL (tiles g (low 349)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  unfold shL at h
  split_ifs at h with h74
  · exact shL1_at hj hx h74 hm h
  · obtain ⟨h1, hb1⟩ := shL1_at hj hx (by omega) masked_shL1 h
    obtain ⟨h2, hb2⟩ := shL1_at hj (by omega) (by decide) hm hb1
    exact ⟨by omega, by simpa [AtBit, show x - (k - 163) - 163 = x - k by omega] using hb2⟩

private def force3 (M d r : Nat) : Nat :=
  let r1 := shR M d r
  let r2 := shR M d r1
  (r1 &&& r2) ||| shL M d (r &&& r2) ||| shL M d (shL M d (r &&& r1))

private lemma force3_sound {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2^g) (hn : ¬ Goal c) (hd : 0 < d) (hd' : d ≤ 174)
    (hm : Masked g r) (fr : Fact c true j r) :
    Fact c false j (force3 (tiles g (low 349)) d r) := by
  intro x hx hh
  unfold force3 at hh
  have no3 (a : Nat) (hb : a + 2*d < 349) (h0 : c a = true) (h1 : c (a+d) = true) (h2 : c (a+2*d) = true) : False := by
    apply hn
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    have hv : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
    rcases hv with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨h1, h2⟩ := bit_and.mp h
      obtain ⟨hx1, br1⟩ := shR_at hj hx (by omega) hm h1
      obtain ⟨hx1', br1'⟩ := shR_at hj hx (by omega) masked_shR h2
      obtain ⟨hx2, br2⟩ := shR_at hj hx1' (by omega) hm br1'
      have c1 := fr _ hx1 br1
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x (by omega) hc c1 (by simpa [show x + d + d = x + 2*d by omega] using c2))
    · obtain ⟨hdx, h'⟩ := shL_at hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b0, b2⟩ := bit_and.mp h'
      obtain ⟨hx1, br1⟩ := shR_at hj (by omega) (by omega) masked_shR b2
      obtain ⟨hx2, br2⟩ := shR_at hj hx1 (by omega) hm br1
      have c0 := fr _ (by omega) b0
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true =>
        exact False.elim (no3 (x - d) (by omega) c0
          (by simpa [show x - d + d = x by omega] using hc)
          (by simpa [show x - d + 2*d = x - d + d + d by omega] using c2))
  · obtain ⟨hdx1, h1⟩ := shL_at hj hx (by omega) masked_shL h
    obtain ⟨hdx2, h2⟩ := shL_at hj (by omega) (by omega) (masked_and_left hm) h1
    obtain ⟨b0, b1⟩ := bit_and.mp h2
    obtain ⟨hx1, br1⟩ := shR_at hj (by omega) (by omega) hm b1
    have c0 := fr _ (by omega) b0
    have c1 := fr _ hx1 br1
    cases hc : c x with
    | false => rfl
    | true =>
      exact False.elim (no3 (x - d - d) (by omega) c0 c1
        (by simpa [show x - d - d + 2*d = x by omega] using hc))

private def Need (c : Nat → Bool) (j d n m : Nat) :=
  ∀ a, a < 349 → AtBit j m a → a + (n - 1) * d < 349 ∧ ∃ t < n, c (a + t * d) = true

private def Run (c : Nat → Bool) (j d n m : Nat) :=
  ∀ a, a < 349 → AtBit j m a → a + (n - 1) * d < 349 ∧ ∀ t < n, c (a + t * d) = false

private lemma run1_ok {c j d b} (fb : Fact c false j b) : Run c j d 1 b := by
  intro a ha h
  refine ⟨by simp; omega, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa using fb a ha h

private lemma run_join {c j g d p q m1 m2}
    (hj : j < 2^g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 163) (hm2 : Masked g m2)
    (h1 : Run c j d p m1) (h2 : Run c j d q m2) :
    Run c j d (p + q) (m1 &&& shR1 (tiles g (low 349)) (p * d) m2) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨ha2, bm2⟩ := shR1_at hj ha hpd hm2 b2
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

private lemma st19_need {c j g d} (hj : j < 2^g) (hn : ¬ Goal c) (hd : 0 < d) (hd' : d ≤ 19) :
    Need c j d 19
      (shR1 (tiles g (low 349)) (6*d)
        (shR1 (tiles g (low 349)) (6*d)
          (shR1 (tiles g (low 349)) (6*d) (tiles g (low 349))))) := by
  intro a ha h
  obtain ⟨h1, b1⟩ := shR1_at hj ha (by omega) masked_shR1 h
  obtain ⟨h2, b2⟩ := shR1_at hj h1 (by omega) masked_shR1 b1
  obtain ⟨h3, _⟩ := shR1_at hj h2 (by omega) (masked_M g) b2
  have hbound : a + 18 * d < 349 := by omega
  refine ⟨hbound, ?_⟩
  by_contra! hall
  apply hn
  refine ⟨false, a, d, hd, hbound, ?_⟩
  intro t _
  have hne := hall t.val t.isLt
  cases hc : c (a + t.val * d) with
  | false => rfl
  | true => exact False.elim (hne hc)

private lemma need_or {c j d n m1 m2} (h1 : Need c j d n m1) (h2 : Need c j d n m2) :
    Need c j d n (m1 ||| m2) :=
  fun a ha h => (bit_or.mp h).elim (h1 a ha) (h2 a ha)

private lemma need_left {c j g d p q st r}
    (hj : j < 2^g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 326) (hmr : Masked g r)
    (hs : Need c j d (p + q) st) (hr : Run c j d q r) :
    Need c j d p (st &&& shR (tiles g (low 349)) (p * d) r) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨hb, t, ht, hct⟩ := hs a ha b1
  obtain ⟨ha2, br⟩ := shR_at hj ha hpd hmr b2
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

private lemma need_right {c j g d p q st r}
    (hj : j < 2^g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 326) (hmst : Masked g st)
    (hs : Need c j d (p + q) st) (hr : Run c j d p r) :
    Need c j d q (shL (tiles g (low 349)) (p * d) (st &&& r)) := by
  intro a ha h
  obtain ⟨hpa, hsr⟩ := shL_at hj ha hpd (masked_and_left hmst) h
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

private lemma need_left1 {c j g d p q st r}
    (hj : j < 2^g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 163) (hmr : Masked g r)
    (hs : Need c j d (p + q) st) (hr : Run c j d q r) :
    Need c j d p (st &&& shR1 (tiles g (low 349)) (p * d) r) := by
  have h := need_left hj hp hq (by omega) hmr hs hr
  simpa [shR, hpd] using h

private lemma need_right1 {c j g d p q st r}
    (hj : j < 2^g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 163) (hmst : Masked g st)
    (hs : Need c j d (p + q) st) (hr : Run c j d p r) :
    Need c j d q (shL1 (tiles g (low 349)) (p * d) (st &&& r)) := by
  have h := need_right hj hp hq (by omega) hmst hs hr
  simpa [shL, hpd] using h

private lemma force2_ok {c j g d st b}
    (hj : j < 2^g) (hd : d ≤ 163) (hmst : Masked g st) (hmb : Masked g b)
    (hs : Need c j d 2 st) (fb : Fact c false j b) :
    Fact c true j
      ((st &&& shR1 (tiles g (low 349)) d b) ||| shL1 (tiles g (low 349)) d (st &&& b)) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    have hv : t = 0 ∨ t = 1 := by omega
    rcases hv with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    have hv : t = 0 ∨ t = 1 := by omega
    rcases hv with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

private lemma force3_need_ok {c j g d st b}
    (hj : j < 2^g) (hd : 2 * d ≤ 163) (hmst : Masked g st) (hmb : Masked g b)
    (hs : Need c j d 3 st) (fb : Fact c false j b) :
    Fact c true j
      (((st &&& shR1 (tiles g (low 349)) d b &&& shR1 (tiles g (low 349)) (2 * d) b) |||
        shL1 (tiles g (low 349)) d (st &&& b &&& shR1 (tiles g (low 349)) (2 * d) b)) |||
       shL1 (tiles g (low 349)) (2 * d) (st &&& b &&& shR1 (tiles g (low 349)) d b)) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      have hv : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases hv with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      have hv : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases hv with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    have hv : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hv with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct

private def force19 (M d b : Nat) : Nat :=
  let b1 := b
  let b2 := b1 &&& shR1 M (1*d) b1
  let b3 := b2 &&& shR1 M (2*d) b1
  let b4 := b2 &&& shR1 M (2*d) b2
  let b5 := b3 &&& shR1 M (3*d) b2
  let b9 := b5 &&& shR1 M (5*d) b4
  let b10 := b5 &&& shR1 M (5*d) b5
  let st19 := shR1 M (6*d) (shR1 M (6*d) (shR1 M (6*d) M))
  let l19 := st19 &&& shR M (10*d) b9
  let r19 := shL M (10*d) (st19 &&& b10)
  let st10 := l19
  let l10 := st10 &&& shR1 M (5*d) b5
  let r10 := shL1 M (5*d) (st10 &&& b5)
  let st9 := r19
  let l9 := st9 &&& shR1 M (5*d) b4
  let r9 := shL1 M (5*d) (st9 &&& b5)
  let st5 := l10 ||| r10 ||| l9
  let l5 := st5 &&& shR1 M (3*d) b2
  let r5 := shL1 M (3*d) (st5 &&& b3)
  let st4 := r9
  let l4 := st4 &&& shR1 M (2*d) b2
  let r4 := shL1 M (2*d) (st4 &&& b2)
  let st2 := r5 ||| l4 ||| r4
  let st3 := l5
  let f2 := (st2 &&& shR1 M d b) ||| shL1 M d (st2 &&& b)
  let f3 := (st3 &&& shR1 M d b &&& shR1 M (2*d) b) |||
            shL1 M d (st3 &&& b &&& shR1 M (2*d) b) |||
            shL1 M (2*d) (st3 &&& b &&& shR1 M d b)
  f2 ||| f3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma force19_sound {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2^g) (hn : ¬ Goal c) (hd : 0 < d) (hd' : d ≤ 19)
    (hmb : Masked g b) (fb : Fact c false j b) :
    Fact c true j (force19 (tiles g (low 349)) d b) := by
  let M := tiles g (low 349)
  let b1 := b
  have hr1 : Run c j d 1 b1 := run1_ok fb
  have hm1 : Masked g b1 := hmb
  let b2 := b1 &&& shR1 M (1*d) b1
  have hr2 : Run c j d 2 b2 := run_join (p:=1) (q:=1) hj (by decide) (by decide) (by omega) hm1 hr1 hr1
  have hm2 : Masked g b2 := masked_and_left hm1
  let b3 := b2 &&& shR1 M (2*d) b1
  have hr3 : Run c j d 3 b3 := run_join (p:=2) (q:=1) hj (by decide) (by decide) (by omega) hm1 hr2 hr1
  have hm3 : Masked g b3 := masked_and_left hm2
  let b4 := b2 &&& shR1 M (2*d) b2
  have hr4 : Run c j d 4 b4 := run_join (p:=2) (q:=2) hj (by decide) (by decide) (by omega) hm2 hr2 hr2
  have hm4 : Masked g b4 := masked_and_left hm2
  let b5 := b3 &&& shR1 M (3*d) b2
  have hr5 : Run c j d 5 b5 := run_join (p:=3) (q:=2) hj (by decide) (by decide) (by omega) hm2 hr3 hr2
  have hm5 : Masked g b5 := masked_and_left hm3
  let b9 := b5 &&& shR1 M (5*d) b4
  have hr9 : Run c j d 9 b9 := run_join (p:=5) (q:=4) hj (by decide) (by decide) (by omega) hm4 hr5 hr4
  have hm9 : Masked g b9 := masked_and_left hm5
  let b10 := b5 &&& shR1 M (5*d) b5
  have hr10 : Run c j d 10 b10 := run_join (p:=5) (q:=5) hj (by decide) (by decide) (by omega) hm5 hr5 hr5
  have hm10 : Masked g b10 := masked_and_left hm5
  let st19 := shR1 M (6*d) (shR1 M (6*d) (shR1 M (6*d) M))
  have h19 : Need c j d 19 st19 := st19_need hj hn hd hd'
  have ms19 : Masked g st19 := masked_shR1
  let l19 := st19 &&& shR M (10*d) b9
  have hl19 : Need c j d 10 l19 := need_left (p:=10) (q:=9) hj (by decide) (by decide) (by omega) hm9 h19 hr9
  let r19 := shL M (10*d) (st19 &&& b10)
  have hr19 : Need c j d 9 r19 := need_right (p:=10) (q:=9) hj (by decide) (by decide) (by omega) ms19 h19 hr10
  let st10 := l19
  have h10 : Need c j d 10 st10 := hl19
  have ms10 : Masked g st10 := (masked_and_left ms19)
  let l10 := st10 &&& shR1 M (5*d) b5
  have hl10 : Need c j d 5 l10 := need_left1 (p:=5) (q:=5) hj (by decide) (by decide) (by omega) hm5 h10 hr5
  let r10 := shL1 M (5*d) (st10 &&& b5)
  have hr10 : Need c j d 5 r10 := need_right1 (p:=5) (q:=5) hj (by decide) (by decide) (by omega) ms10 h10 hr5
  let st9 := r19
  have h9 : Need c j d 9 st9 := hr19
  have ms9 : Masked g st9 := masked_shL
  let l9 := st9 &&& shR1 M (5*d) b4
  have hl9 : Need c j d 5 l9 := need_left1 (p:=5) (q:=4) hj (by decide) (by decide) (by omega) hm4 h9 hr4
  let r9 := shL1 M (5*d) (st9 &&& b5)
  have hr9 : Need c j d 4 r9 := need_right1 (p:=5) (q:=4) hj (by decide) (by decide) (by omega) ms9 h9 hr5
  let st5 := l10 ||| r10 ||| l9
  have h5 : Need c j d 5 st5 := need_or (need_or hl10 hr10) hl9
  have ms5 : Masked g st5 := masked_or (masked_or (masked_and_left ms10) masked_shL1) (masked_and_left ms9)
  let l5 := st5 &&& shR1 M (3*d) b2
  have hl5 : Need c j d 3 l5 := need_left1 (p:=3) (q:=2) hj (by decide) (by decide) (by omega) hm2 h5 hr2
  let r5 := shL1 M (3*d) (st5 &&& b3)
  have hr5 : Need c j d 2 r5 := need_right1 (p:=3) (q:=2) hj (by decide) (by decide) (by omega) ms5 h5 hr3
  let st4 := r9
  have h4 : Need c j d 4 st4 := hr9
  have ms4 : Masked g st4 := masked_shL1
  let l4 := st4 &&& shR1 M (2*d) b2
  have hl4 : Need c j d 2 l4 := need_left1 (p:=2) (q:=2) hj (by decide) (by decide) (by omega) hm2 h4 hr2
  let r4 := shL1 M (2*d) (st4 &&& b2)
  have hr4 : Need c j d 2 r4 := need_right1 (p:=2) (q:=2) hj (by decide) (by decide) (by omega) ms4 h4 hr2
  let st2 := r5 ||| l4 ||| r4
  have h2 : Need c j d 2 st2 := (need_or (need_or hr5 hl4) hr4)
  have ms2 : Masked g st2 := (masked_or (masked_or masked_shL1 (masked_and_left ms4)) masked_shL1)
  let st3 := l5
  have h3 : Need c j d 3 st3 := hl5
  have ms3 : Masked g st3 := (masked_and_left ms5)
  exact fact_or (force2_ok hj (by omega) ms2 hmb h2 fb) (force3_need_ok hj (by omega) ms3 hmb h3 fb)

private def gather (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => gather f n ||| f (n+1)

private lemma gather_ok {c b j n f} (h : ∀ d, 0 < d → d ≤ n → Fact c b j (f d)) :
    Fact c b j (gather f n) := by
  induction n with
  | zero => intro x _ hh; simp [gather, AtBit, Bit] at hh
  | succ n ih =>
    exact fact_or (ih (fun d hd hb => h d hd (by omega))) (h (n+1) (by omega) (by omega))

private def State := Nat × Nat
private def Valid (c : Nat → Bool) (j : Nat) (s : State) :=
  Fact c true j s.1 ∧ Fact c false j s.2

private def ValidM (c : Nat → Bool) (g j : Nat) (s : State) :=
  Valid c j s ∧ Masked g s.1 ∧ Masked g s.2

private def step (M : Nat) (s : State) : State :=
  let b := (s.2 ||| gather (fun d => force3 M d s.1) 174) &&& M
  ((s.1 ||| gather (fun d => force19 M d b) 19) &&& M, b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma step_sound {c j g s} (hj : j < 2^g) (hn : ¬ Goal c) (hs : ValidM c g j s) :
    ValidM c g j (step (tiles g (low 349)) s) := by
  unfold step
  let b := (s.2 ||| gather (fun d => force3 (tiles g (low 349)) d s.1) 174) &&& tiles g (low 349)
  have fb : Fact c false j b :=
    fact_and_left (fact_or hs.1.2 (gather_ok (n := 174) fun d hd hb => force3_sound hj hn hd hb hs.2.1 hs.1.1))
  have fr : Fact c true j ((s.1 ||| gather (fun d => force19 (tiles g (low 349)) d b) 19) &&& tiles g (low 349)) :=
    fact_and_left (fact_or hs.1.1 (gather_ok (n := 19) fun d hd hb => force19_sound hj hn hd hb masked_and_M fb))
  exact ⟨⟨fr, fb⟩, masked_and_M, masked_and_M⟩

private def advance (M : Nat) : Nat → State → State
  | 0, s => s
  | n+1, s => advance M n (step M s)

private lemma advance_sound {c j g} (hj : j < 2^g) (hn : ¬ Goal c) (n : Nat) (s : State)
    (hs : ValidM c g j s) : ValidM c g j (advance (tiles g (low 349)) n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih => exact ih _ (step_sound hj hn hs)

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n+1, m =>
    let v := diffuse n m
    v ||| (v >>> (2^n))

private lemma diffuse_bit (n m i) (h : Bit (diffuse n m) i) : ∃ x < 2^n, Bit m (i + x) := by
  induction n generalizing i with
  | zero => exact ⟨0, by decide, by simpa [diffuse] using h⟩
  | succ n ih =>
    rcases bit_or.mp h with h | h
    · obtain ⟨x, hx, hb⟩ := ih _ h
      exact ⟨x, by rw [Nat.pow_succ]; omega, hb⟩
    · obtain ⟨x, hx, hb⟩ := ih _ (bit_down.mp h)
      exact ⟨2^n + x, by rw [Nat.pow_succ]; omega, by simpa [Nat.add_assoc] using hb⟩

private def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := s.1 &&& s.2 &&& M
  let roots := tiles g 1 &&& low (512 * size)
  (diffuse 9 clashes &&& roots) == roots

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma closed_false {c j g n s} (hj : j < 2^g) (hj' : j < n) (hs : Valid c j s) :
    closed g n (tiles g (low 349)) s ≠ true := by
  intro h
  have hh := beq_iff_eq.mp h
  have hroot : Bit (tiles g 1 &&& low (512 * n)) (512 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by omega)⟩
    exact (tile_bit g (m := 1) (x := 0) (by decide) hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := diffuse_bit 9 _ _ (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (by decide : low 349 < 2^512) hj hx).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : State) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def collect : Nat → Nat → State → Block
  | 0, code, s => leaf s code
  | h+1, code, s =>
    if code % 2 = 0 then leaf s (code >>> 1) else
    let p := (code >>> 1) % 512
    let bit := 1 <<< p
    let l := collect h (code >>> 10) (s.1 ||| bit, s.2)
    let r := collect h l.tailCode (s.1, s.2 ||| bit)
    ⟨l.size + r.size, joinBits (512 * l.size) l.red r.red,
      joinBits (512 * l.size) l.blue r.blue, r.tailCode⟩

private lemma set_color {c b p m} (h : Fact c b 0 m) (hp : c p = b) :
    Fact c b 0 (m ||| (1 <<< p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by simpa [AtBit, Bit, Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

private lemma join_left {c b j n a d} (hj : j < n) (h : Fact c b j a) :
    Fact c b j (joinBits (512 * n) a d) :=
  fun x hx hb => h x hx ((join_lo (by omega : 512 * j + x < 512 * n)).mp hb)

private lemma join_right {c b j n a d} (h : Fact c b j d) :
    Fact c b (n + j) (joinBits (512 * n) a d) := by
  intro x hx hb
  have he := (join_hi (by omega : 512 * n ≤ 512 * (n + j) + x)).mp hb
  exact h x hx (by simpa [AtBit, show 512 * (n + j) + x - 512 * n = 512 * j + x by omega] using he)

private lemma collect_cover {c} (h code s) (hs : Valid c 0 s) :
    let z := collect h code s
    ∃ j < z.size, Valid c j (z.red, z.blue) := by
  induction h generalizing code s with
  | zero => exact ⟨0, Nat.zero_lt_succ _, hs⟩
  | succ h ih =>
    simp only [collect]
    split
    · exact ⟨0, Nat.zero_lt_succ _, hs⟩
    · let p := (code >>> 1) % 512
      let l := collect h (code >>> 10) (s.1 ||| (1 <<< p), s.2)
      cases hp : c p with
      | true =>
        obtain ⟨j, hj, hv⟩ := ih (code >>> 10) (s.1 ||| (1 <<< p), s.2) ⟨set_color hs.1 hp, hs.2⟩
        exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left hj hv.1, join_left hj hv.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, s.2 ||| (1 <<< p)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right hv.1, join_right hv.2⟩

private def reject (g rounds height code : Nat) (s : State) : Bool :=
  let z := collect (height + 1) code s
  let M := tiles g (low 349)
  decide (z.size ≤ 2^g) && closed g z.size M (advance M rounds (z.red &&& M, z.blue &&& M))

private def Impossible (s : State) := ∀ c, ¬ Goal c → Valid c 0 s → False

private lemma of_check {g rounds height code : Nat} {s} (h : reject g rounds height code s = true) :
    Impossible s := by
  intro c hn hs
  obtain ⟨j, hj, hv⟩ := collect_cover (height + 1) code s hs
  simp only [reject, Bool.and_eq_true, decide_eq_true_eq] at h
  have hj' := lt_of_lt_of_le hj h.1
  have hvm : ValidM c g j ( (collect (height + 1) code s).red &&& tiles g (low 349),
                            (collect (height + 1) code s).blue &&& tiles g (low 349) ) :=
    ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M, masked_and_M⟩
  exact closed_false hj' hj (advance_sound hj' hn rounds _ hvm).1 h.2

private lemma branch (p : Nat) {r b : Nat}
    (hl : Impossible (r ||| (1 <<< p), b)) (hr : Impossible (r, b ||| (1 <<< p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩

private def SymMask (m : Nat) := ∀ x, x < 349 → Bit m x → Bit m (348 - x)

private lemma goal_reflect {c : Nat → Bool} (h : Goal (fun x => c (348 - x))) : Goal c := by
  obtain ⟨b, a, d, hd, hb, hm⟩ := h
  let L : Nat := if b then 2 else 18
  change a + L * d < 349 at hb
  refine ⟨b, 348 - (a + L * d), d, hd, by change 348 - (a + L * d) + L * d < 349; omega, ?_⟩
  intro t ht
  change t.val ≤ L at ht
  have hL : L ≤ 18 := by cases b <;> decide
  have ht' : L - t.val < 19 := by omega
  have hmul := Nat.mul_le_mul_right d ht
  have hsub := hm ⟨L - t.val, ht'⟩ (by change L - t.val ≤ L; omega)
  have heq : 348 - (a + (L - t.val) * d) = 348 - (a + L * d) + t.val * d := by
    rw [Nat.sub_mul]; omega
  simpa only [heq] using hsub

private lemma sym_branch (u : Nat) {r b : Nat}
    (hr : SymMask r) (hb : SymMask b)
    (h1 : Impossible (r ||| (1 <<< u), b))
    (h2 : Impossible (r, b ||| (1 <<< u) ||| (1 <<< (348 - u)))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hu1 : c u with
  | true => exact h1 c hn ⟨set_color hs.1 hu1, hs.2⟩
  | false =>
    cases hu2 : c (348 - u) with
    | false => exact h2 c hn ⟨hs.1, set_color (set_color hs.2 hu1) hu2⟩
    | true =>
      let c' := fun x => c (348 - x)
      have hn' : ¬ Goal c' := fun hg => hn (goal_reflect hg)
      have hr' : Fact c' true 0 r := fun x hx hbit => by
        simpa [c'] using hs.1 (348 - x) (by omega) (by simpa [AtBit] using hr x hx (by simpa [AtBit] using hbit))
      have hb' : Fact c' false 0 b := fun x hx hbit => by
        simpa [c'] using hs.2 (348 - x) (by omega) (by simpa [AtBit] using hb x hx (by simpa [AtBit] using hbit))
      exact h1 c' hn' ⟨set_color hr' (by simpa [c'] using hu2), hb'⟩

private lemma sym_of_decide {m : Nat}
    (h : ∀ x : Fin 349, m.testBit x.val = true → m.testBit (348 - x.val) = true) :
    SymMask m := fun x hx hb => h ⟨x, hx⟩ hb




private theorem replay (g rounds height code : ℕ) {s : State}
    (ok : reject g rounds height code s = true) : Impossible s := of_check ok


set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem rootBlock : Impossible (0x1000000000000000000000000000000000040000000000000000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 136
    (branch 78
      (replay 8 9 15 0x1b637228e835a939a0b68769427350151ceb5d4b086b4b56040d493ecc8d21e40f2c884dc69734874fcb529483ace90b5066d7f2d5812b4b687c6053025845a9f93247c4ee94717525251c79d918341d6af857dd116a53d9b1874ec6647d43b8e596a28dbf0eb16ae98ccbe2b5c3a4b21d17c4665dd874835e760da949c226af853d0107c4c96643a4795b57501d302a0d3743ca02031d612e64de0b02a8693a57f2d4ad102bba7e4665cd325810748ba9932883744f8c91069f63ce7c528abe3e29b866d131d63496accc3a1013bac0c52d4a66a686a59904cc693e433236d610b998e7c992d68133324f9584c18f2057324266308738f26d89f0d222640c10136cb71732be6fcc74cc6a5831ec0db4ccc1a4e7c8404b70faa0277427c80ae65a9d6748d69820999b63ace964545 (by decide +kernel))
      (replay 9 10 18 0xb596d6442d57520d60c272808808949018344049cc0a202f3a9a1c1664c8bea7746b0fa8b5252315c104d8c54e4949015d460c2262b54d3a4949dd202c087d455043ae8abe9496a12928a74b023141f1202a6831d4d396fac3a8a430476c1a26e3144a444c2fea695f252cc9cb09b4de0d01d64f93b3b49498e72df51ecb55d5a90a107d91f2dca385fcb995a9d8a39ce5a8bf975314949015841da90847c1aa9494d31d750ed484c15b4690352e5a4e62824e4f9d23748a5391de4dc9b021d3ac9f6a599202094ba2b096d41a77461c32477436c6e8c574414723e5a8c56660d6a59b53475a420c73140b51bababe2d4a721391f23ac8f0ee87586ad6b0eeafe89875b064ce1d0a796b06a9a4787b0d49f1534173874b53adf5665452843a40e9585457d4664073a8a74bf2b0861901272c88744eea423ac7c4e880ed51d5f30e39d998351496a24e3bca391f0eb26e5cd13134b325ccc39ce0f8a69875995adf56a54d2b4610609732dc2e616d644cd99351c9b252173076b824dc9b744b529e6e83556d2846443540758dd7057329e769828156d3ba1731935b4a79daf893e1f5354a283eca7a7224e518a796d1272be814dc9293f2834555d4645453040dd6053919130653cb58c1514b50a2b5ab0a0216116129a7496a648b08534ed202c087d4b50afb22768c915f305452b479 (by decide +kernel))
    )
    (branch 124
      (branch 162
        (replay 8 9 16 0xb6bca09d7e5cd2e6809a93ba1cd7960d3323ca22a1730f676bca5348996a6a42dc2dc2bc51dc135a3c96a36d0102d6a6ada666312853900eb404b54e5c1024eb695b2fef28e6a458350100adb7e8084489d6b55f29aefb822722b6a697f2e61125cdad794ee84042e676b5674d4d37e774c1b9b18b027487448347445cd01101284b50db3156d4e4c11331d137e90518bca2311017461d064a31905e55340db4ecc397349c61c7ccf3ae64ec76a264522e661c0af11e6da8ee9c3a99bea18e02be7496a80c52f28cc9c17d5ad0fca2957c1b6374898c929135aa393b665731131f649d8706d843c648aa7494716a3f28c4e76657f77561 (by decide +kernel))
        (branch 212
          (replay 7 8 13 0x43e834535919a402e6a69dae8c3adc872e6927628d5d4c09914e47dc6ad8126661ccc8b984367dceb665d13a6ba8285d16454d8340f2c88bf8356c8afe5a9871915ccc1a9a15f1ce5a915049cb557cdfc3e0aa6e547585dd90416b0e96d3067d430e5fd4737e0b557ca3ada080beb0eb06e88f28df9c18342eb069e5744795831617d54d16177629 (by decide +kernel))
          (branch 176
            (replay 9 9 16 0x16a1e55f1f55ac604dc9e5324948794629ce21d40a482faada21e0b590518c0ac09b620536f1490eb7211f69c87b5a2da2da6444a5e549c6e43c9d6faad619b0906316e5e5229372faada46223e20246224e18e618fb8155b74c75b5a0c32e62e6f2c628a5dd6046fc77422440a2bcdb19261ada8f8fb0b5bca40a796310e6c526e47d973875271ad16b0893eadf8adbba6d9d6e8abe9c8644f281f714a721731f6609028bf864e058a5cd3a634a4f0eba224e4b2452874ed3f2814a6ba238274514b5a27230f14bea16a120c3f0e827320bef18bca16afc8145c105aa4f3aa697d5b95b54703ef0e95edc8e9a05744cc82d5ad06fcd58a5d15b405aadb18bca35416d3ca8f96a3edad06e514a3eb6bea05ac626046299147ddd17508767d79502adae89d62310b6b82462f2b5a735391ad53437ee9a31134c6296605744241452b6a72fa86482b664631665149d14e4a3bba8785acb694d3726a8b516b0b515a193745472e7028404a3c5216b18bcad682d6314523ca1e4628c116a6456b7d47941866658136c1d2f2992eea4e9d806de8d906316e5393322262054e48fcdb9f973427293cea9661d7440e69c1814f2c62a680d25a855034c1613adb9273ee69d99815ad205744043d9133630ee9b33188db8b9987105ae67dc6ad9157d999060503c851535f977439a7748148097302ac0a87b5a1424edb78c62960533 (by decide +kernel))
            (branch 182
              (replay 9 9 18 0x3f28a81d151dd35d41aae09d30e0982a3a4e948c90c73ca322075c0a1822d5bf39e768dfa0516a147814304e79da3e63e65ab7f34a9ae0c1a3a603acc13b631795b90f39e540a834404f294d057e4136e0d40a5a84d85a82d42a89b47c738eb15ef2a1d2244a46082bcdb11e27c5198e1b723c4f9d63c9dae09917441f790518a69024f20a69874b53041152c942e0837e3b47933306b22faa720c1043ca349c738db0c3a2aa6a7680821e284613542245ccf28c8bea6b506a521421848a8354c1b8244815ed388a5f35cdc10a16460d57cb50639aa31426c348a118a0a24496ac38c9023cdb1e412718e5189f12739c2d50f30c1832d6312bc32649c9d96a809123560c715edfabe28c644c38c71ce0b530444ae60afb021548930d5b057d012d40e72e693ab661caf98e17520244a1e9d85789b8c327663b064d82be63a023049b8c53aced4e401da4da4ee8aea94844c1860c357c73ba24ecb5225e514218230e1ab5fccd86a86961d133065a82d48914217528461c66c82d8744c41689ae65aa4e6181864485d61d285bf3adc14e424eba83ac1878366926c794e59151ddf (by decide +kernel))
              (branch 192
                (replay 9 11 19 0x5d5d103a305a2a25974518be66184064863a5e79043a2cccb306a294cc3ba3b6313ade52311d13820769d29a50f1331da8a872cf3a6663bca1d275c1a0e9795dd5cc77408ac62d69dd815068f23ad911f71aa2d4f2a291830c1ccb18a0b4822b43545683b487c18e3a469118c3e0eb60c5136d5f77cb5b82452e696b02b5a0ed37e2b5011d2102cd23571496a2e6746410b522a2b5ad00fbcae99abeefc62915f37041e5910509aa1e716eb589b154416df8998eb57cf99cb2765a8905d10a15d44489d9c16b5157360d1e51d21b61e5917755b4e487c4b2449863ac3e674dc144c0f2275e503ca661331e42898736c4e4ed26d910749da0d6c63029f941a3ca1e42895ac88cd88161f6b4c19189da6fc0b5093b36d5bee899d305a986120a2a2be5aa2612782cc32dc75b7e37e15f7ccf2afe72c8c4815e566d33835c156c1016b60541a087ba222ad6a318143e62d4e9835c12291d236e4b21860d4e48341920512664ec3f20b72192fca2af2ae62e61b623e4ddab0bf97330d3931c1155fd6b15f0ad98e0c76dc79cd692ca296fd7f7cd6b06adc174482ce08b556d9b44c3241b67496ae99058c960d270c3a4e1f73ceef8127664f2c0a7e5f707ccc3c0a7e51587cf3ab6cda2915b0c70ad32293abe2020ad664f2ab63ec3bd7361c31c2b5270c38ad2d4c31012bd3782c5ac15b87e4541a15f8c4c89d215a27d371bf35a13644d735acc76dc24187df90df9e7199462964664b58d263a261f37e457d992bc4167cc93cae332f392cbca61c1a3bb14afe99879c579421842b6448644a1815991ab0c73ca74cb9c1a3a26b4f289b322142b9c0a2022b5f94547441b6eeb223cec18d697f2e660c612d50f1151d227416b3ca519832e720a291a457c9c8a23062b65cd331833b426e455015ac4560d1e4eb7354d (by decide +kernel))
                (replay 6 9 12 0x1825343b4608b52260874ad49c62ab65fc2d6e68734a38dd1cd30675ab60efb7237473c3a938d2809914e42413b439aa38314e73ac87a0222539120aea285990a12024e591535d1 (by decide +kernel))
              )
            )
          )
        )
      )
      (branch 148
        (branch 212
          (replay 8 10 13 0x16b0fa590ed21f16b28efaaea0a12270293b19b0bfb6e72cc9b72faac216b233284fab566e4396ef8628b59df2fe4fb560a7b96f3ae7058fa890cb579e1b535d1005cced79d4d7461d6e4604b08a6981645dd9044b20759b65a8c8a8e314ed241605390dfcd23ee0304e8bee7596ac18dfbca646410b596d32260c112cca267944846647dad657c5ac365cdd19654d028eb683ea6e43a7687382d4639dadfa9a3ee050a8e2d42d462b5734a9a75cb2e8810d9f76643c9d64054d746415d60d (by decide +kernel))
          (branch 200
            (replay 8 10 15 0x4e914b5a181055462815211d6a6840c0efc170e96b28521534b08584b50a6adabac523cba22da8a5f50b5452332ba81f360db77344ea9b0683566abee6b410287d5cca10f2e08a6b9a1cd0af8fb285e530ea6b960c207d2dae08f215e15e1e4dd0ad9b651c7593b05785b46337475b82b98c250b7e04cd5b374e68f2d6c1a05187d0c26a942ee85cc6a95e61c62890cb091f2d629036dc135514942fa80453067695e4d8b70dd06fc7d91331c60cb705ba2649c1ba578a3a264ee0b39d5b06e9da7d4eb8a4b574539 (by decide +kernel))
            (branch 176
              (replay 7 10 16 0x6fcb5604c98eb21e4e46088a9f51753064108aa596dce59938c5e504b3029de4e4a38a15fc15f28e49cfb3057306a8e728490ce985ad5b29a35460b6e51e292058c56d1189828a8908e98b9b5a7cc8fc127266ad96e4edb75fc325878a48ab9a9a5d111316d087631794e8b727690f9d16b49a5f570401f4d5535218c436f14ba27d5f9 (by decide +kernel))
              (branch 224
                (replay 9 11 18 0x13e983102a9a7d4044a3130c999d23aced28e5a80f2a26c9982939333556d0bfc1a8740ed6e40a7be66a8ed9a44d25a8665f70a396a1da5ace97ccd56fe0d13483070ea179a60d29e5abea0afb0651c998bf9f553c6e483460b7e66ced9a5e503b4c58cd2286d97341a6fc2e61ab2667dddf37450c1afacd302c621e51ba39ca31f516b0dd51c09b85ced28eafc1a5a8db0793146b40b52e6818a31d67de1d6e4fa86e8c98790eb0eb1e43dbbe5cc289da1a421e2a90589f04d8d21e55f2d4d51471f60d30437f069b90fa88ac1866e1720d815e52864101f374cf2ae65ac1a3561d330e6e4d58350283e63ca77c76b266ac1adfc621471da5a8db18a0d50c50eb224db2d43ec9953ebca76982e8815f77cc136ca3b5b14ada2417449050b8fbcca6fe310509e515b05a9da639cf8ac2d490ba318844c90ae6dc9348ed6b6050795a706e8aa2887930e0c214460c790a34ecc71d60d5c06203815a71a70578690fa748790af1126dabee58adad60afbca1d23e6734b99b639ab59baad830d21455bf8c4a13548c42e65bbe614d2dc53c748a136d83060cfb3542b69092737456c618693a421756c938af2244f837e8193382c8793676872c79421e739271555b8c42b7348a26d83e6df9d260ceb57c73d348664b996ec181aafb9a7225e51bf0adabe3a26fd4d2ddf306dba20e96fdcd3756b2d4112508508d2069374793160d60539 (by decide +kernel))
                (replay 8 11 18 0x3a6c0b7206a83e94d4857529e3063116d1271bf51ca6808792726c5aab660cdd4e416a4cd5f306a384ccdd142a689c94d1da0b54ed475fd6d09c860a055fcc1876830676c8306a314525a914a314b23040db83489664d55b54f405d10d520245241b188405754528c4d55b403ced5cb25aba30685a831c3971896a768db2256d1d21aa224a14e48146fc1da80ba26b57f01da354a118ad5a0246264864918a020af26657cdb0e8c1a6b55b0db4623b461b363a27d912bfbbe1aa324457189393a44eae6a6b02f289b91f16a49c7448c41aa0b515e6a83ed472d657d2783501745756641b63addd05cd6b057d5b5d5bf3560d06aa2ae885a88a60d356a681ba23f1739060b2d60d4e59940453411266d3929a37e37e37f06b32bfc626b4e9605cd (by decide +kernel))
              )
            )
          )
        )
        (branch 100
          (replay 9 10 17 0x3e96b7e5cd04b2f88fadc877c1bf2247d7c5b90f885cdf10e6c0a7c53b3b40b9a8e76bca0553b4a3be260912e8a722457c5015d406a83bd4d051d275cced05aa8e28e56ced6b4897c4c14e43e29d823c7c4c71ce9d87d518be2a6b3290ada2057740bfbf28a9d25b47742dc8796d7c53909c8ba8224bfc6253c57a728abcadc84e41df18d7f051a1e09b224c724eb9a2af28a2816e85de508fb3626cbfa2a60c1df61d5b7c4894e5d14eced0efb7241a1ab4627690586fe0d6ac9d99b5fddf40a1151d2508815154844eae64626b424e61bba1152664ece95cdf97943a4449ad30643e4841bf47e5183472c0bf9125ba7661c93b3718874b5afcb9a4521df3cadb915877d9996519874c8adf9d3834044b32e69d366c39ecc86acf9b6eb9bba2da356b98b76b6317c54d60428e6e56d047d9983514877490b02dca9ad4856c87b025b41029bae6b025b5990c728a44c146b687da8a44cc16e47c44847c4f2815e44be25b5d16b5393522260e89a9875211215147d9823befa849d9310fc0a8a518bca1e556d6d6b5b951c482fa839cba887bea4855b10f2263ca7c5213042055b50e8e714f3ec874b6b5651cbfa42e89da9d87c56d0c0987356a2861d453041e43487d485e51ad3720adba6d6877518a426b4774ef9d310f3be74de70e9c56e594702b027d5992291273ca775b9332485a953561 (by decide +kernel))
          (branch 106
            (replay 9 10 18 0x5841122662249b0449462d4578eb5840893748a8224dd56ce9057be280a76c082763c93643c4484496a3ca51ada9c9f90146768638ef056c5b8c38351f3b4ad28521021ebabea0fb1ce518af5348a95a14d31c64c7d95a15f13329ea6be214724eba849dad29af88afada1332bd1364c0dd3ec7395f40d3b063a661f68993b24e2bd838a4790769f11f40f2578db13b3b462ada58401366e8fb705479650105ccb68f228c8f09394f3749b8b681731e5273745b5371f6e0a8e4d9da30eb0889860ced3ac6d8a33146930451c6d81449b1e45b42a863870573087a066e8fb30c16ebaa26a69270819ba14d154b096e9d9462da4529d8b693b24e7696a0f28eb2064f8aa1471da4ec4f1a428e3b4692d415431c6dada3ac79304894e5d10c10c18c49381db0eb82484462768608509131f60d7953b07911212116e60c898fa6b42b63b60d1ad0551f60af96e3e94306afe10b8fa77c6dc1a815737953b6047e480844879e313ea2270e902a1d5fdc10ef9da1da39e1d79539021d3ed39745c16640ed2d43a718a430680692bc3a4b57dced3a605095b3a47d0ed1a5738141daaf844ced39c9b9188b9837eef96eafc1a8a8f218e17381476a720adabe6b47d3a5e56054d02b70ea720d24fa4623ea72bfbca2840895cde56043b4808890f211536c90a4ea68272304ed8740af57c62a420ed4843a2b59bf4e51f0e8a72998fca021013ba60a4eb982514e4909da8c43eb0e8909395cc7d794965d15fc2022d4e96053b5841b63054d08a88096a3e80809833ec7916a9dc3a6d8a6816a0aab08a2449d20692d4c10519820a33ec73973404793b5395b5b9 (by decide +kernel))
            (branch 118
              (branch 220
                (replay 9 9 17 0x57d9b2d68a8cd8814ee96a794c326643d4d0a28fb1ce43d4d4058107d8578c117f3020cd9860692d43c96ee097f44d1895a7480c9ba2437068f2bacb2d4a9a9086186398105d54d155011a40938af51d7540489075a2a514638f215b0afc623c8c34843ad0101d6b6a8e21e1df51cc70f62e6154878c661a024496a3060af5b41ec19b1a5f12da6ad4d26c7911262824f0d8a390f29a7d40b996a4dd471274ec69875c105787d9370faa792787407d9373ae1d1a43ad068a3ba282d15a1f1f5730e0c0a1f7706315fde50c1ba21730eb4dc744fb8749660d51da95d4a28618a30c50c70c61ec31c578d24496a1367d81b65adc15cc9b84d87b09b26e6db7e4ec13e1366da4e7d8b99d63cada60a720518c75d4898db2249085d49091335ab985ac4ec1469d9128fa720c726d212265a84ed2111244cfb30451d1894228a27c4cc0efa665bafe9d86188193906d95e17f40de730cc3861a0527663912af96a26628a2d45fc89bba09d4cd4d14516a9d96e0d22244d8510609015145145aa76b998e8785082d4c747c4e80b515e87ab6b9a72026cc747cb50b54845149d4ece73a561 (by decide +kernel))
                (replay 9 12 18 0xad95a5b4e09013a41df704f88f8877d8304d9b63ce818af57c43d3b7047d982b6843cbfa2a14f4cc819830cdbe29d8eea1e0ad97f66cb71cd3e29d9d25ab029c815a3a581734b69470c11f639c6e85b4a3936133066df10c38155b1d65bb022fef2853df14eca38396cd9362bd6d224b54e5610e6839c93afe8747345fcfb2b46953428a5fd4d20d05b4b5374b98738ad1e416abf93328e1f639c6e8b596423386c1baba96d9454f04b26e8e76ac5abe2b98f3aff0e8d2a6a42d49610e718e0bab066396a1b64dc17331c9b16e4dc26cb6c52819820a343c3ace708198e20d08f9d649c87be2bab061869d816ec09752db06836d3b39c53c51d751df5b45b416d8c6032c29db0261a425a91214d3ec9b81b70e8cc9f134e5fcb6c629d824eba9ba4dc778db2fea396a0e735615e47c7393628d4d03c83bf14b0618356d271733524dca797f0fb2d6c19d6a3aea56a0240a39a2066e8fb5ac49c758136ad97f7044dcf2a0d0a6a0d5cdf11f6a793ea0d26e3ec40a83651482c1b52a38ad8406734fb9df964f2ab65fe05087b820fb2241126ea8eadbe29daea10696b40cc718617540c2e6795e743c1733365ad0331c7da9a1f747c86cd49733be87b06a3823156ca79ba3ec8f18724e3ec9b0fb1365183ce6d9ba3ed6b0892d53b5b4c117f2da1ba3ec9d84ecb530629584694e5d1 (by decide +kernel))
              )
              (replay 6 10 12 0x113835472d48948416e90835618331c9b2065ac79315391467e5010b99a918aee816a22a74973285810c54045fc80a4306819b874875014e4c551db9 (by decide +kernel))
            )
          )
        )
      )
    )
  )

theorem checked : OMA.R_Green14_W_3_19_R3_H4_R1_H3_R1.H1 := by
  intro w first last support red134 blue154 blue194 color210
  change Goal w
  by_contra avoid
  have hv : Valid w 0 (0x1000000000000000000000000000000000000000000000000000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    constructor
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x1000000000000000000000000000000000000000000000000000004000000000000000000000000000000001:ℕ).testBit i.val = true → i.val = 0 ∨ i.val = 348 ∨ i.val = 134 := by decide +kernel
      rcases shape ⟨x,hx⟩ (by simpa [AtBit, Bit] using h) with eq | eq | eq
      · simpa [show x = 0 from eq] using first
      · simpa [show x = 348 from eq] using last
      · simpa [show x = 134 from eq] using red134
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0:ℕ).testBit i.val = true → i.val = 174 ∨ (0 < i.val ∧ i.val < 348 ∧ (52286:ℕ).testBit (i.val % 19) = false) ∨ i.val = 154 ∨ i.val = 194 := by decide +kernel
      rcases shape ⟨x,hx⟩ (by simpa [AtBit, Bit] using h) with mid | ⟨pos,lt,off⟩ | eq | eq
      · change x = 174 at mid
        subst x
        cases hm : w 174 with
        | false => rfl
        | true =>
          apply False.elim (avoid ?_)
          refine ⟨true, 0, 174, by decide, by decide, ?_⟩
          intro t ht
          have ct : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by change t.val ≤ 2 at ht; omega
          rcases ct with et | et | et
          · simpa [et] using first
          · simpa [et] using hm
          · simpa [et] using last
      · cases h' : w x with
        | false => rfl
        | true => exact Bool.noConfusion ((support x pos lt h').symm.trans off)
      · simpa [show x = 154 from eq] using blue154
      · simpa [show x = 194 from eq] using blue194
  exact rootBlock w avoid ⟨set_color hv.1 color210, hv.2⟩

end OMA.Green14Packed52286

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H4_R1_H3_R1.H1 := OMA.Green14Packed52286.checked
