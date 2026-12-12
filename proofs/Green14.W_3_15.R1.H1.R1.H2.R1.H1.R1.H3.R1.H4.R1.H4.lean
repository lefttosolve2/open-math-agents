import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1

-- Based on the merged proof of Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H4.
-- Apache-2.0. Bit-parallel propagation by Michael Siebert and the open-math-agents contributors.
-- Extend the board by a red endpoint. Split on the indicated cells and propagate the two
-- progression constraints in parallel until each terminal branch forces both colours at a cell.
namespace EndpointCertificate

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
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
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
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
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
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
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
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
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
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
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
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
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject (N g r0 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let clashes := Nat.land (Nat.land s0.1 s0.2) M0
    let active := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active) active

def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma reject_sound {N : Nat} (hN : N ≤ 218) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : reject N g r0 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  let clashes := Nat.land (Nat.land s0.1 s0.2) M0
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have heq : Nat.land (diffuse 9 clashes) active0 = active0 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j0) := by
    have := ha0
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j0)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj0g hxpow).mp hxm)
  have hct : c x = true := fr0' x hxN hxr
  have hcf : c x = false := fb0' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))

lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217 | hxm
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm


lemma batch (g rounds h tree : Nat) {s : Nat × Nat}
    (ok : reject 218 g rounds h tree s = true := by as_aux_lemma => decide +kernel) : ClosedState 218 s :=
  reject_sound (by decide) ok


set_option maxHeartbeats 200000000 in
set_option maxRecDepth 10000 in
lemma root4 : ClosedState 218 (0x2000000000000000000000000009000000000000000000000000000, 0x22084210806100000000000000000000000000) :=
  (branch 144
(branch 89
(branch 125
(branch 115
(branch 94
(batch 7 6 12 0x44c55192e5273843a627291d693c142bce2899138ccd42bcb9424e19b93d4de4e9f2127082565f094151949c15f0762a323a5199aa5e82a068a20e4cb1652bb1c216f29d5e70cee3212570a6b099b89ba32e1559252329ac2572f3)
(branch 150
(batch 7 8 14 0x9da9413b54d376d52c04e11c21c289c45354150140a5207bb862282cdd3e0a9a6f552ee22e13ad014c83a9ef4538423f535dc151320b0152a76c5080c15119f8a2b2711415019b89bc45053cd01a5849c450109980c7ea62d680a0a79d155953e5e4062633e76b5)
(batch 8 8 15 0x9ac45010e10c1849c2952949baa69b929271d73780a33050af5a8a9c7d3b52a6f1522680a0a709053843060a70a4e6e5c92f07bce60a8acdcb95290544ce194b1463820292ac33f40a52bb276c74de0a103054a4e15a91f31c889054fcdd392269ba0b29024dd75582a232f0a58aa0b3b6285ab84a54445154f52e4e1ee49b166e0afaaaee5e31cc54067705094c9d1fa289b315019d9294166f15ae9f4195163c9764051144d3b264e15a9110132a5386ab114d5063dd3f37628e1266533d)))
(branch 121
(branch 147
(branch 79
(batch 5 6 9 0x156f52bc8c84a95a93464a778af41f56abb1195a853c657a505eab9)
(batch 8 6 14 0x252f53340939fd96f63daac4a5357a81773f2b95f1556a0a9913f8a9154f4cd536be125aec144154f4dbb87f126cd3da9492a324dd4582812d5f418cea71bcbb1554f519b584fe63154266a23292a6e9328e7657b294509fdcd4bb2cd444a7a8cd345863271a7a2b2e30709e5271914f3db2cecf6bd19a13f66ded561c6c14c860b8449b343d5329b86f1fc9355a4a6956822a9357a54e11c289145499c31902e99e4a0e38aa329299d2a51ae57b410952b8acaf4f52954e252f556481294ee0f2c12eccd4987d1ea4de128aa4c8a8937aa0a5299b5f3fac419af52e505589324a4b952892a32b938d7b2f))
(branch 151
(batch 7 7 12 0xcd3d433602718e3adabc9b12a8088caf4b15c90594a5c24d5e1f5ea5c819ef540c156a2bd3b5e9c22320658cc26b6bd1b44657ab53d66a3854aa71056684ed9b0554857d4acd4142db2d496deafa0b3b4da6a2f5c337)
(batch 8 7 14 0x66a1289c9463bd44a6cf351728c9ea3d4458f619a52d7e62cf0f75b63cec1eae1a0a6a4d54194a8a1195ed055e3843869a94a234519a829c27aa3341bb87aac4a79dc7c7a99a708f53c626718f520b7715c335265ea6a16d5553d5e9eae12b87aae563134b8669ea2666a2bc4d8f3f1054da265a9721627f13e5696282b3d4a0939292582824e4b11406caa910515f82a229b36ac48895c2bcd4549364950558d059a1729f5957a1354961288af45067a92a6a4f409f95d26952967b6588b35c337)))
(branch 103
(branch 151
(batch 6 6 13 0x15b553d4669ea21ecd4d85e99a5b05b66ce55e2be028115a1d2bb2b50f18d4a3d4ad4c85e9c5254fa027320a80bdc5e93b26d254d61e829059ca0337119399053d5199c88caf4cd3d61e33602a7)
(batch 8 7 15 0x254176f5a9c4cad3dd1b0b15693f3727e9b8b913f4ddc289a7b251729a9c32d5a8339a4b904dc2696adabf0f668b943cb127d7b1120ea7892b354f9ca6a40480a6ce11c27a8f558a9f358f854d5ea731c63a6c4055e4dc6e7e0a966c04b10bd84a7caab866f051622268384fedaf53a53d2eaec285ea8ace50f5282731370bd43dae50f5a83d4d29b20c9922a7aa4d5a12656abca52e57b2923e2533d3d51987a024f82b32570c251543d1109ead4bd88a7d019b822aa53fab41949b66c458f3b))
(branch 112
(batch 8 7 15 0x13657b14bd2e429ef54960b1b4d41fcbd56a4a07596d542547d7884d9124f96a6ac525ab525a5ec9622151839ce0b370cd27e6e27c92827e7abd3352588a0b370e71f0494ff379aab6a693aac232cd414f519a4664e933384b925294ff0922c78857bc54593a6e4de12935690914d9ca8b194f49e92d0c5112bd0f2a5c9cf62292a0b374fcec4149962a627aa32232c52f412f2d6294e0573cae57a4d6327a8539768182d54ad0f582a324669a1eea6c14fa56ce53f2f)
(batch 7 8 13 0x89a7675de4276a54253e5dba438c794fae4555d62be8a898a727d7224d9a7103e912b90224b641a566e8dabc25b099b9cc1ccb94bced3e096d6e130f2bcbb97b143ad4f41c9b8d9259b824e32eb424f597919296766684964ebb0e22258a8ca4e9da7d7a29d4f3dc39a031f1c64d82a59b0175adaa7a122f53f370c13699a334a508b6694a6f24e7b1d69f80ced5705)))))
(branch 141
(branch 85
(branch 128
(batch 7 6 10 0x1ab1f4fc9e89b3352d4f4f7474dc1ef77ada869b99a276a53acd726c1aea53dedb2d040a6dae53b36a7050a8d568e4167eaf81365ba95af3fb9816f779ea9caa94f47a18aa912b713d5290a56ba66f1d)
(branch 136
(batch 6 6 10 0x5a94aa9b5c3387b9e35351d3b6ba556b0b9cf5e67b9e2b903893e6ba157a28ef743d4a668a7bdd6a14f8ea8a6bbde6ee9)
(batch 8 9 18 0x1d31d354ed1aea385396e49d3daa1af4326b1f53c53d6c0a74292a44b5ea6a5a8e16f5351e86a785be06b73d76bd42b73da3a96f30214a59bab42167a98a322cb19a3b5dda6aa4a0a3a9e7a9aa32ed7a861cdd3b54ca18859ea6f4127aa0a6e8cd1dd22334704fcd66e1c3374668ed7798a3cd428eb7d06a7434dd558ec249281fe9e03990b35adc7c3d9174f6ba8e1af3553bd47a82eabdd3d7f4d8e29fd6c0cf774d826cde6d4ac7c33543476b8f563838b5ca53c4eb03c902349b66af553c96a68cc1413970d3ea6f7)))
(branch 95
(batch 8 7 13 0x1f6b64aac60af540451dea80851dee5e9ead7708d7083a3f536ba6e6f8287ba8e850b633a04a9a8e9ba0e7ba6c1de6e7a9ee1ef132267740857a393d0f7afa8e97a6e8180a663a3142058a74a6c3a56a2d6f762a640f62baf5ae9588b0c43d3b51de27a8474cd6a87d51d1d70bd58e4dd0511da3b5602354e11ea0dead7097aaf202a3837d4c5757e3ac38389baa63a4f5406bf1d1ea1ea92b85113aa0282d1cad7ba4c5697a15b1d355e21264cc4c44e5257e3ad501fd275f8eb85ea15b7aa6e4ded692abe778282829ed3e271d51d057b8428ea549331d0d73367f052b602b7)
(branch 80
(branch 91
(batch 7 8 14 0x2c41fd62a3bd541202d50a7abe79c4deb291093cd0a14f0f1e687c4d297abb40f3ad95f4fd399289f43d4b53d4ef5050eee0750e45d496ee5b9fa15860863da165ed7097a147ba683dd356d3ec04ef05)
(branch 121
(batch 8 6 13 0xb5414d53b443d5f9da5ea3a7af512f7a9ae89a6e20a89bd482a501871f3bb5e0a89913415378484fb5c44d4a6bbd4ff3527a21f5b2e5ea80909414d526b134066e24b474fc4f8de4150197dcc9a9da80a0b376b9011414dedb053b5ee9b0335ea5ca05aa26eed0ed3b9d48120a89d05861ea89b552620a7ab0caf2e50144c7aa0a7d202cd0c3ada1e89bb4f6a9075a267a972816a89b8eaed20444ddb416195b57c829dacf15f89b54768b93d5aa3559f473d825e777aa6275b54ed4995b35cf705ccedaa829db374f86a9da82cdc829aa769ea5b0f53b6275f43c848f587d1d6319)
(batch 8 8 18 0x1275b87bd4789d20a3c1e5af543dab291ea20ea51f4f50dacd1ea0af9945d7aa026766b552647d5b1bc24cde2832587c1cf701e4def54db5c47d36a1a0f011ea928428df251c4a56ba6e14b2f50c56ebea5a5e7b809dd862db3b1476b89b809eea7851cde3d8ba529772d29dea1fe0f530ba3e986770404f6513e8136027b4086d4994acd10129e5f194f8a190196b0d093359f051530fecf7b84fd4fa987726d86d71ae499862a6a3c94a74fbd430dae5dc6461b3e0a13ea72761ccd730e6a27ccf3f9373712f6b8b2b3c9f30d4da3c66120f54bd4e930a9c7daec30a7a9dea9f0a5b2b3e1eed)))
(branch 90
(branch 79
(batch 7 7 14 0xd597a6ef327a27ef3b9a86a3abe4ece39bc744ed474d8eea989bd65471ddc628e9b35c50e3a66a9e024058a07fa793f4beb6d751c9d98aa750dea2be1ea8176880a6cc3499de330526e30ccf809ea093af94acf17f498f74716d3d67e137013d54b5382c1c82892a0305789d27a82e51d4dcdde614ef576c3c4ddef11)
(branch 73
(batch 7 6 14 0xe192a32f11e682bd4e9017d9b5b829aa8ec043ccd58095c2da8ec151144cf3789da74a033711379a0a8e81f5ab013d4b6101339ea52cec679e7138798aa71d29289ebd5318e95a798a3a869bc144c6be9bc7602f701be035f43d376199e15f61c044de031d53cf5828474b2f53150f3a652495472b51d23b4b1ea56a3a6f4ddc307)
(branch 76
(batch 7 7 14 0x1daf54c50102269b99d8b1d35dee7491d35dea107afa8e9bc749ba8f3d80827ae34d99e1ec320241d01789da70b3c35cde7aa021af3d1aef544c37c04c61353852ad706f4dc049e86f385ae2bbd4f6f3)
(batch 8 7 15 0x3b6327b10276b3c83a0243d8623a7ab0cf302d618f6799ea793a6a22271d107404f78ea2282b0c8e876ba50f40505619fcf310141d9a7b9ed52a525a66911414e13d9da0f54f5e6e110135ce7050f614b899ede674c441edea35ce626ed72bbb5861ae89a32f304dd867f1edaef71af05187075ea5480876a247d09582a2276b5c1fe4a718be1123fcdd4723bcc889db0f28e445473b61e23a6699ebe7b20a3f8fa769d454d2f51daeada0a89a3e3b876bcd014166e11db5a8ee3839bd862e50115f8e882a4a7d1ae80c75e276850ccef735c7d7a8afbddd2c326e495ae35dea25ef751d3780bcd4a9b))))
(branch 120
(branch 55
(batch 7 7 14 0x9ea0aa9c3c5e86199ea52f5358e9aa768bbdb54157d3b82a033711d809d2569ae7a82f52a5ccf4f512a529eb059a8bd3b4f58c8f570d1c2aa9ea8ec37a95a54ccf14a4dd0154b0cbd82c1c214a9265ea226b928e8ebd482a3a414f70152889295da2e57a10145b555ab7)
(branch 91
(batch 6 7 13 0x172c38e86521427b138eaa5aaf5032c4d7217289c75057a8a1a6f1d4142e88526c898e9e66a9e602a511252905354a587879808a52153ec53b4529724f8858caf43b51d3561e7aa02ad)
(branch 79
(batch 7 8 13 0x112a592c15012b4089619758a1ea80904c52e43a4f54947a2ea254a22282cb4ed4a8a55e852cdd01569fc6b9ee13661cdd263b55a62a145299e8884ed5392a02a5829371253d52707af82557ae33a482bd66a354bd8c81f4a592c1451e4b072f5c279)
(branch 73
(batch 7 6 11 0x14330ebef707aa3aa750c5f2dd1c76a0a2f4a54163a569e6044d563a6ab3cc380cdc3d6da898bb061d7edb0182c1ca1ab67aa3a11d619d74733cf34ee6e2a73d092adb53759eb058382f4c5a3bad4f0f)
(batch 8 7 15 0x12ab926c5ec4d0127e9bb5cd510f404f5338f34166e3b851dda856b8af9dc7498a7a9ae3b97c13735cff0f8ea2226f0135e0a51d3779a254a14b05162673b40fea58287f76b5cf7202314a5067528fa7f0a58ea15ef5f4d84753701135388eebd3544068ef54c840b14b11056b8a5a6e7d080c14ce4dde626e7f8ed7d362869bc04d710f3fc75113cd12a52f41366bbd49a808d53887726cfa993cb0c385524c91d8084d532e94657a769050a3a6f0f8eba48e905475361374dc75053cc054a1d311414ed3852acf)))))
(branch 130
(branch 55
(batch 7 8 15 0x9b3cd3b54d472dca928e1829b6b9c695147709525ba2433d3b9b84db5c8938e8eaf28f5f0b6a7ea617aa9a4e8f072ee35ea657d539fa762bf7fa38294b14d8adcd4e14cb5c5ae96b72563e09f9fa735351e0ef50b10af9b8e26b8fabd4f86d4d8f52ecf3548f367c642de7e11644b0cb724d9a116498fec752830d52265aa66824d8ea9529dc66907548ff5310a5494ab70cda3b3cf701)
(batch 8 9 15 0xb6bd63a8523228e3ea6c3ea3a930fa8ea7deab103bb0cb749b1441d2661829d8b2f14f51d8b2d4d43ed85ea798c523ad58089bc056e990c383835edac31eca39869793ecb0c58ea9dea0ee6d05899547499864f8b71ecc362cb40b2b14989b57d863cd6e0ff073d4a74f9f496986798a9c1d3e899285365ea1b0ccf18a5ba9c29b2fa99ee02a50afbce5a40435d0792a02eb06193e9b96bd6a68899e9509307724d8707759071e62a7434d53e5babe77928f335e32bd))
(batch 6 7 13 0x9bb142e4ad466825eb54ad89f24c57e0e639aec329e3af533c2942e54a9b8eba42b6bd9ec449a82568ec326dc657ca5abeadb1d3d27a53d1dea5bbcd01)))))))
(branch 137
(branch 157
(branch 115
(batch 6 6 12 0x596324db55254f49e82962b1f789db0f04dd4540a6c26d32b58e87b06292b5d3696e9b1f51915f9a853a148b5b9333d6a828cde9b09b22e7ad525a3cb154b01)
(branch 103
(batch 6 7 7 0x8ca6eed0f35b840bb632f51aa9bc0480879a3af51026ac054eb51aa94aa61da5b538ed3ce6e1aa8ebd58f0f)
(batch 8 8 14 0xbf26eabc3cbb2628ca7a1af3d76bc48ea1e176e117f0aebf70cfd0f6391d0b7cb53f57cf1bfb850f4bbd4aba6f01058bd58e6a85855b7ab1c2c5ea3d6523d58f572f52e282f504bd5deb2914eb93556a14ad725cbd31de210249b5415c977aac46f3b4bd8c8509fc5aa3270a6a9726c2c59a7696a6ae14b2a3a6a9e3319b85b6debfab6c755c136a58e825a5c9b589aa3d822c8e7b19d4eb987bcc15ae123a1635779cb5ea76844a94bd08b56a3a475aaf5788ed1da162f396bd4f1508d512e3551624e3af535d7e0b14b93645a3ab908c95a8b789eaed1ea142f53c52614af11f47945b561e056b55e25fc7602b7)))
(branch 115
(branch 142
(batch 8 8 15 0x2aae131462c045e87d264bd5b94a1e2a5355520654c95e1e4653ec1c28aa5264caf762a2c14a9ebc5ee29462a6ef717af13549b82668ac52f5ef6b45d3c2257a6a98a809013154b4306ab8422d4ae92e60e27ab5354a579840ad45c96b352a44b9264cb146399e24c8b62a96034b20213d3cc0572548429ac5790a33a4c651e45c9aa3d0d62bc6749d144090a6a9330162835926f14056a0ee638ce79a4c74a02cf529da2e4c51415cdec62ba45c89929481629da5acddee9b)
(batch 7 7 13 0x6a84a912e15e8bd948e18884f58b292a6a1bad4b9cc1c1ab097582f58a5ccf46ac95e227af141e529ac3c17a8ccd58af727a4d89b4d53d6a82dd0a4492b3d4d5195ebcc6283da6daa5c4a5102b59685296a294bad59ec04ed))
(branch 103
(batch 7 8 15 0x7bbcc4d826d866adade73714b0fe5d9074f7a9da7b9e61da7bab4f39bca42b4bb9491d7b9114754383a02798a703ce7a56c9c7794bd429daa8ec0507a588ebdcf34066eb514b6a94352d729b86aa85da04dbd572025d7c7f52ae60e1e58ebb32c286b97ad2d378e89baa6e94f4ed94c3c2844a942a731dea8094b799ee162f743cf314b6ac066f19)
(branch 91
(batch 8 7 15 0xad29512f13dc458752855f22e1ef50b931dea224b96681e2859e832a2c978cae57a31cf156bcc769e6295420da3e942d52821aa8b7880c28345d3c55eb65ad77a5b865aad0ad45ce452c1aeb6a591697abbcdea15af53b4f37b81a67af114a6abb4e922af387ca4056a2e6e9fa9456b55e25ad7e52cabca4b914b20c97a7854b54a513d6a9a67ef10a1d7d53a5ad6bf7a83aeea5fd77139499d478a65eb5309ebd696a1bcc2db3da58d53c4eba1d7e1e53d5329e9e95b5f20c9b0b9314f50857a98abfa08f12febf6b7bc742f4cd3a9e66281eea5c754ab94f4ed494d5315e23dd7f11)
(branch 121
(branch 155
(batch 6 6 10 0x23b434d45295a2b66b011355e9018e9da6abac5c95a0ad80d0ce18e8b5cf4ad0b56ac066a4d51d4f6234b27a7685969675b54ed1895ad65a5af66b191578e8d51aa5a9358f8b57bdad729b)
(batch 8 7 16 0xf54d43b6867aa972935423eabab7417a8a5ab41c35761bd6520b1385ea88d2c26a70bd511a5cfd8e5ea5c2be4482ecee7bd7d373f02dd7d13438e82958e49c75412c55a294a9285da50daa2233d5ebc449dea0c3aba861035b49d43a0bd652141475124db0c9faede24fd5f4747a9363792f415c8f512729deb291aef107b379ae35d864bae6964fd3549daab51ea6a849b555a12eb93557a76a6b1904f6bf419387f08cd06eeaf9dca7a5ab6a1856a6a4d58245d2d436393d12a8c9362f6b341474355760d5b3ade6f57e968fcd42ec8b26e3a9ad0d730f))
(branch 142
(batch 8 7 13 0x29e9bbc5070853152e5a8decb0c5809eb4b078deeaeb3a0e9b1524d98a55d4f31cb9172b52aebf07d4baaef17a817e574cd5c1529926de3378087a98b2d1ea62afc7881323ab152e8b2b96b377bdac839ee3c4514f7315d276a0214af778dad160389dd32b522c931bc3a4f516a7a944c53850218a7aa04f12d526314f53c4574ca5d960f14992e3f97dabbd43c4d598c069616a5fc1c78cdc3d56a1dde241d7f57008e337aa04f13fa5c529e2ab87897337b5bdd375f)
(batch 7 8 11 0x1aa4ca72f54247a87abc6726b8a2c1d3d06d54932529429cbd5ab292a678a52464a14a4958487ad4c7ab545aa4af10f5a99ab350d5bbca61eed08b7893756c658bf3c517536b805d2f4fb3d62bc67311)))))))
(branch 131
(branch 115
(batch 7 7 12 0x10f27ebe70cf4628c5968775ec149296d0a54d9264fc965a18b0f9ed0427ad54dd8a0fad598a031d02049380c167e9b85cb54a538413f5f385ab1118b299e84949545d1c45a9c27a92a2e8e4bb849f5ed4c07952c052914abd5654782820e8ed52967a51ca3ca4315734196825d024c8544eea3a65c2c518a89133012023166e6aa963b43)
(branch 103
(batch 0 2 0 0x0)
(branch 161
(batch 6 7 11 0x62a5cb51166193e5dc141769f30e0ad503fa0e1e2f4d50cd50a0353828a1295390c528495406b252c142057e12dafa6e972b90543d3e52c7427b415552d41a6e1626297a972fc838ed1d86eb)
(batch 8 8 14 0x7f6ad44e13c47a898a0d054453d6a9055e892bc5c29ba4c26d6a045b0d8af1889aa2f426c8b25c6f6284feda9b92a02c309fb360262a7e0a414449023c8e22527892582975aac51059bb8420aa10572846f9ba2c82a3a977192516d4960a24a80c151d939bd370bd82a3a974991d5049e8972650f8e9e2c5097494955fb868ec3092cfd3d0bd928d52f67b0f3c92e509512822f582494f32751c0672aa9d47aaada80860db4cd2f64b3f82a7dd753))))
(branch 135
(branch 121
(batch 8 7 16 0x1364faecab05e9ab3145d1c0cd4168e4fa6e120cd5897a6ad1caccbe635b0829aa60d565e09755a6d191196a89b5ccbcc72de829e84b5aa76c64a92de8e03fd1d1d93aec2b667a393e9b0ee4b8ad9dc974fbac28e8b0206827725dd69f6a8971e5620974fbae6a136bb8eae45898605ca04b69b1fd2e63875c756e16e3fd05479396f2faae8614f3d49cb70fe03ca4ecf2520cee0a925d6d2e0fec149d4ed524a5052fad85bd6d276091630d27a1b1c5665e9e8aea7ad52de820c11e5aa12f6f36d9e6a50e3ab9a5893ab2ad99ca70c6970be1aa792a4a52deb6c7143529aa668b13567a1e4978eae676f5)
(branch 157
(batch 7 6 14 0x1fe86f540450c51d27a1a9eab7ac1435e7a0b18fa86f52bf194ddda127ada870182893d6c9729daa06aa9d4af50edad94f1914ae94056e2f4a53d4d54dc49d569bc05311ae6aa6f19498b70f5829aaa74f882c041e35d62c7dceeb)
(branch 113
(batch 8 7 14 0x53bd63a8082db2575cdcf550e0a4de2220b250bd45cdc4e44a927259ba4eeb14382bd49bc05861aa7abac2f5d61873fbad4e4bc14033ded8666a6e0a8ecdd3f5318a14355bd4f18e829d437ac7511405aa0b99a98aadc457a314969d6668555254a99a5ebae6a0679bbac9f628f51ea80a4aab4dd4c29c9f758f50674f89f3cbaea74382d1c2e68613e079499deb6a9badaa0cda6a4f5b8096d1d7250b6b0293b3cdc5b58a5443bb164a80d6c17a77758f54d98649d0e0b2f)
(branch 117
(branch 169
(batch 7 7 12 0x6f4dc14b74452f17a76a0a931475589f51cb7a185ba964a29c3caac5396793a7ca530c2b7274fa8f43828a8d9d5b5b43556e355054fd0e5e08960aae3af509ea966a09b73d0d2f28e73a4e9b99b150813b8e655a9e0b01052a4abd3356ee9)
(batch 8 7 15 0x44505078ba6223a65276d1c22c976aa6e1056abd5013ba5241405fa09ddead54a526141077a0c6706d54fcbc12697b39294166e049a9cb76a972f540480a4a8898b0906adce4a9887ab563e9bd468e0ed7aa0ac1446be04b87749bd5aa94d6c3b4d584a0b3797882c05cf4b0f5768749eb1d1eb055b81e52ef5618157272ddea80c14c306755bb68e41401e7075b3b92e9f2ddead501e4fe9f2ddeab9978b6bc42941e6be5ecd5e214b6d82b15cf43))
(batch 5 7 8 0x789562adae1827f4bbd42b4b52c499295eacf141a387ab3d47475e305)))))
(branch 123
(batch 7 8 14 0x56cc327c8fa6e26f27adaf4a98c3101619ae2dac39bd6d6b97c144de4f1d1da8290505694a61cd505809af370bd8cae6b623b6b9389b8ab26e0a5c9e35b5ac6182aed6adb0e6a26a82d6e5e15705a6c063ef31299781424ba032f39b0d4782854d0680c159ecb)
(branch 143
(branch 128
(batch 7 6 17 0x2d4f52e4cd26d022d40f6832beb69da843c8b6418de49d193da543c5373b96a9b1056688cae6765aa5daa097adad44da32d512a4d92f056196e0b54db55053d43560a7a9f426daaad1eaa2a6b2d4c86f3343dbc4b9354136d54159b3715ba2a6aa6a6f2d52826e7ecd12730cf29695b351276a9ea49e0a09b6ac159a56a5b4714a829ab4d55bcc30d6a30e0a2761373b82a5a9adb54a2763ea6daae7)
(batch 7 8 14 0x969370505eaeda1a234738425e8e70a2276b0d2f7593b73c2419a4baacb716e276a9aacb730dead72edc7052829a84dcdcf19284f66e5cad4979d8ab719ce2d6c3066a245593678c96b6d74654549cad89b1ecce3b96e16e51a4f73378d5061b8cd5b5ab69b4b83d9ae61d6d061375b50cb75dc50d8266c9d56f51362c4bd2ddc617ae33563224e6729c97334b77acee0af3))
(branch 147
(branch 121
(branch 140
(batch 5 7 7 0x3547a9aaad4f455af42ecaf4983ca4c378f649d1e7b010eb9b98e558ab5ea9b05)
(branch 113
(batch 3 5 5 0x101788b59bcecab)
(batch 8 7 15 0x2e6aaaed0dea92aace704f95683bf852d2caf827d02a113ea52d432af45ea569761296a1a8e52d8e5585ce96142936acfd9af592c15154447886694b615542967b1d0aabc63a4be0b73a5860ae4d51ab3d29652c335273b6a852b351da2c140b59ed2d3b8e91d56bc48ea0a23aa7a5aaece23aa73ac5963a16a52c767ab08608fb0514a5ac754e1825ac76af4b27a1aaa123ab55395b3b9b86abc4b539c0ee9f6aaaa24d37093c194e2e55729d074b5a8b5d5557565e31d05dad4cd4f877738cd4766e1153ea4c95176773d5aa11355565e30519a0b7b3dac5a94aa71fe3a20b5d3353da3aae8701)))
(batch 7 8 14 0xc52941453ba963a8ab9c1835d3368e51cab504834fa5e2656e304b7186739e2770819b9e210acd55a9d15809370b739d026ab1452841aa59a62cfc0ab52b5cc5b09e44dce13d6ba559aac109327ec2bd9289b98a53942b7354952d6e70bb3e99a6aa7c3e87d17d286b6cd6a84e67f5f4ee6e9304a9bcda669064f8609b4cd538b0a9b3b39d26ab8cc1412aab6b9e311))
(batch 8 9 15 0x15b0b1135595aa952e5ea5ec6426b3792a321625cc65297aa84e713631e320a926ebf5b054d6d3bafb1c2b67d63c642552556d0225dab437a8bb03d8dea37ad6d371194dd473b71c14a8859e3ad525537608c75287735c146f5adb1d37378d50c331cfa6a86ad1cc766c1499294415024c94b2d10566a5b375088cae4829022b7052059a4a972c30f5828add34f58c85ca3281566760da3e8eb5b0adc159a5ca0536d51aa56a652e11263840a263a50cb94da9450d36d5739052646b932a30adcb412e7635cf6cd82a6a177434de3a811434ddc61fcaf5694739d374da32d504dd54818e83cb54a5ac89b9aae56b01)))))))))
(branch 79
(branch 113
(branch 133
(branch 159
(batch 8 8 14 0x96a0a2c49932475c16aa952e419a754152a5cc646684dad63a334af82c04788b516a56b26022d573311556487496ac30f13a6aaa0a5abd838bd08ea6abd2d586f105adae3a64cb66219a10a21bfd7a8d3263218680c1cb782a0c314535ff0706f5cb1d464d810761555fea2af55efb20a7d84aa02cd3144658ab72e5fe2e415b016698a3edfe162fb405195ca8e762025ca2c831acc55780e2c529a349520c469e6b91dd86970335365692a3350146d9e8e08d66ae466972ad1194059a61a552eab)
(branch 131
(batch 6 6 11 0xc91194b69a25acd32492a5abd0eb5ec15064152514d2f63278a0b7b4b6e62ab1d16b6696a62aaaabcb496a83054bd1c75882b0cbd4588ed0480b2464cb46199280c152e29a82d3df743)
(branch 152
(batch 7 7 13 0x32453e1e276a7bec7f8d77de1d93154b451d4f78a5a4b5fe454ff64c7408555c059279884c3d3258b3451e027883cab43fcd756936ab1f592a696215580c74cd4cad464a12969e2c51123b8d77d81e5ae44bed925a88a9e5e23ec87c552d464f15c845b5d4726aa3baca387890c6d1c47943ae43fdaea3a255626a790854d4f2f14b506bd)
(batch 8 7 14 0x3244059288cb433593250fb9292574af46294f4bd869da1220d9a334d75ec14426327d8a3c65016685b603355044d603474ee5a0c384a8f1919a968cd9dc060a9707db165a25b018e81f74f97d560a19a62c164a3ece9464835e863ac42aaab5c962cd2dc3a59ab517241b1435df678906bd3d8adae6ff41466a0b0119a82a0274d0c3350580ced2f4d25a82864a0acdaa84d50597b363219a82d1c66a0b0fa197a4143360a568891f4835ed1d0f92bac5cc2ab4d469925357aff2b6b3bae3205eabeb7193ec2da5ed5e32748fb929e67621e2af3b8cbcc1925eb5cb9a7bee8715))))
(branch 135
(branch 121
(batch 6 6 10 0x3569b191eb2d1eb51ad8c78dcbcaaab29aaa219aab1cd1b26eb73707aaed0e1aa8b4b89ab54cd07956aaef5988bb0bb7a99a8730e2a2ed3743)
(branch 151
(batch 6 6 12 0x8cbfc0c5406b7057fa251d3d492ace9b81174d2f6329bbfcf5adc5441482d6e0228f5b9286ad9e32eb2327aa9a9a94d5463a26b013d5ab3116a0a145cc4f53adaa3d4186f5b3bae0b43)
(batch 8 7 17 0x3c811ab92ed8a8a9375346de34f3350905ec952d4d44d57a6acf68eeb17afb2829b8bdb0d093d6a619b011d7253d414f2575d4d5b1eac5a384550745b0cf516741d866497aeb0b6bac4b56d1ddd6f5b3aec156977aa9a8387aa4abb32cc92f5d747a1c149ba0e20f4f1d683cf537a382f67aeb02f6d6f13d51683cdea619653a0aeb026e6eb5618cb588ad2249b55972f5a1c742eb679e86a98b0913d5366375ad830cb92f517530bd3160a3352e8ad6cadcc66eff)))
(branch 141
(batch 8 8 15 0xb79f835ca7b2ced931d27697b5424ab74d85bbd5016b95b0b74d8b7324bd6bcfc0d75b9ae7f4f448405af2f3d86b9add70544507232a385a96e25e9db26e71d13f51cf6d58093f51ca3dfc1254053657ade7e75dce0a0d5416032fad90551e0e6f0f5415352d4bd6b813575d562282af482aec5cb142b6eb82b265efb13579a3a14182b0c26cad2e63a35c9b9a86193735adbce7e334bd0d730d7a5496e468c316d56586bd3c94116e5ebce7f0519217a62c1482b267f1d0f35e90982c4512202c90c58e85ed658666c160f37)
(branch 131
(branch 142
(batch 5 5 7 0x5553662b2462c1482882dec82b2c8b62cdc15ac975861992eb4b8c922e6f43)
(branch 161
(batch 5 6 8 0x202325017598a4dd4c25dd69b9365dd1c2f58afb)
(branch 136
(batch 7 7 11 0x2a5865cb54cd3a4fb08d3360a1367d64899416b67db140c341a2eb6a98af2e6f607d1ad16c33fcaf62af412a6acb52e9b9e27da0a4dcfb0bd419f6a99285ae5b593fc0fa9b7fb247f81f6a2ff64bec2e4ff3d9967da5d8b33)
(batch 8 8 14 0x2d5375327b1929a12b4d031a9d6b8c972a9af62afb4b4316aa8c88cc56b6b6d046293d13d4cd06b6354c50af62c56a6117535ecdc14d96aaacd649376a85355ac9057a6ee2aa86056daabee9a3ed5b2e682c58accc1f4c5a6ab609b5ac04aa8eb3ecd7326db2517a3edfe1bd8653d6d4d99ac5a9856602832da0de8d26eb226d516692517a8092b6d75d4c5456d554adaab4d8085dd6c2db3f56cdf5562bfd1999845d6cff02358b6d2f6b20b8d44fb6d2f5fe09ba8aab013159b539b925334ff4044dd5580a4a1af25a9d444fdfe99c642674d4b5fe66b168f05))))
(branch 151
(batch 8 7 13 0x5347b0f73fadbfc8c8bd232b53da8c8b1aa1af5b4ee0a9882ee0b4d56c3dc77adc64534bd8ccc422eb7157f9d62b69dc149d85dc16b7014c43fc7ba6cbbad86bacf4d56e762f66319799bc35d3b8282dd364597a62c15fe7982f6b6b5a76ff988cb050d5d175b08cada6290f0f3b8acdc535fe26aff4c4d75e9ea6299215b53bfceb0a6c64465ae7b3e8eb1d67f16d9f8b3aedd69b4ab24f516da68fa04d2aa7e7b6bb1462853bfc1c47d22516d79f84d4e2d7225d6bd82862b24b909507d6bc94b95ebae22fb)
(branch 153
(branch 127
(batch 8 6 17 0x56d2e55c14a68970cd50aacb70674d96e5d825d865b9774d033aeeda8d055a8b35435b82ac21574720a8e9564168e6aa6d4d0bb8296b3507d82a3ab7aac0415b8a9d77708adfe76ad8a175a5c35d2a7aa2aaba0a5b3d05ad2e4dcb4ab8ecc48a83d505bba7ea75d85560a56a6ca964935455055e8534bd9fa5ad762bec17a62c14a9c55f61575560ab5cfc2de0a62862c155257a243e95a8ea0a0279f6b6b757c55365ad5b4545b60a8ad5d5737)
(batch 6 7 11 0x2d65a9bc74ad8234a155d6c56cab09badcdd135961a3a59e77050c52ae4a18a974946b98b37adc441af3526e2a13f7984dbcd7662bd4bd17aeb8299217ad73ac2e69f3b3ce22fb))
(branch 155
(branch 127
(batch 8 7 16 0xbd32516cd08d2a5865b99a5e884c458b051ea4a9726695a06754b34f5234ad1eab9459f662a5c4d45b60b5116182d955526a142cd2360a5ed6d6b09cb360a0a166dc66a5ec65164b462c748d056ac24c9e735adaa65b410cc5b6d6e0a5ae3a6d4d82aa8d8284688ce256136b34bd9ad6d5617a6285e98b61a9c15f73f26a2a69db25196a96a276d54d5ea0b55b98b6b8e9354757b310af6282f6f7350674d9566689cb3516405710cd558c9aac8645d866b3f444559325c4b8d5e6a5ea22afad862c1416ec92d67e57a6cfb15a82856af66a8ba982dd6d4dd5c5697a7316d316ba18c472cf35ababe7715)
(batch 6 7 11 0x9acee2abd18a2d4c52f5ae7a8c93145e862912bd45b5cf59fa2a2247315f159dc141af053d58e5a888b5d7af3))
(batch 8 9 19 0xb72fe5daaf514fc1ec1427b1ac7d54b24b78281525b98a979fc15eb4f095354c5a69d612ac58a96796cf4454eb53a9e18b1556ceb4d53fb393f454c56bbec0afb385c9eedebb1763d9ae6f1d204699d2a2554e5caeccdb39aeab05ed9ed6fba681ec67559f767ad84b52b6735c57c555bab82e69a46a6c6b1470829f54e5cd36cebb1619aa8aa69ae234416ce339b54eab1619aa8aa69bca6bee7e12abb354cd1aa66855b34d5b3a9c0d67d82addd65854d56d3f057b34b72e4d67d85c9ad8b7f0c96698a5cb5d2f1904ba8444af444b24b92aea697b358c8bd0715ab5cf54d5f731))))))))
(branch 131
(branch 133
(branch 146
(batch 6 6 11 0xa1324bd0bda9c14a89ae172a9d46ce98ab24cd4b5064ea2bec20e8e384bd106a55ca36f70a3c6c498e7536284ce5b11384cd2f572e7)
(branch 150
(batch 7 7 17 0x536aaf1405feacd5c3c4b9b2a62aca83670eb3fc2aaff499d64d9f695404316b2a697ab905eae6c2aaa0e663fc446e2a6ae4ad518f1041af4c5b8a3ab961cfd1b101a285298a5abfd450a35654562bc4146ff30de311aa8173453157af18c85563aa6bfd4505ca0d655ebc66347009b3aae5cf1d5360343)
(branch 142
(batch 5 6 8 0x3fd010ff32eaa62a02c918b0517614339c6cff6287327ea5a86a30468f27574a6d72e7)
(branch 130
(batch 6 6 10 0x838ca02d70c799857986a17899acb1e22d4af305c2126af28c78b0e7e1bc49d334fd86f13ee9a294d730c78ada8b5e99ac5)
(batch 8 8 15 0x28c2873fa6c642f5d227f115cb9c186a52d5062f499bfdae464fb1f68b5043c5c228afb39d7a713358a5654d504fb0aab0cc93054a0789ff5552d356a8331471508cf5341cd1aa6b1407d298d6ff30d8abd0e73c5d275146748733fd5ecd083678aca8afb3acff2969a27ec366a852a0a2d0d337d9d67315e63857bc4c715799a7eff35a8c5e84da346f4aa4c3c4855e8fb6782b8a3553c592835688c9f6ff3c4998b178a84cd6593f4cd4709fa674d0ad53686cf5281e4fb6d0534e76d3cab56228c835ebec186a1cfe9ab28b2ac34750d7b1914f3fceb8cd057315)))))
(branch 153
(branch 115
(batch 7 8 12 0x414505532367a20b4b555537f80a6a513d4b6236d4152a80bfd76c5039d4dfe3fe7e0c57f9c33d416ee282aa8c55456b9e88d82bfd76304bd7599aa70a0a0daa18b115d9461f675c454151e5a3ae4ab9)
(branch 136
(batch 7 7 15 0x17afb7fb5ccb07da9852bc45ebeceb6ba8e1e34765c9410a5a8a6a7ab69b48d57b842db254f49e96a469cdc29b01f6a246db60a03ead6a3719e8bfd856d96bfdf6384f165866dc5771525a99a9b32d8613d7095b27aa8a5b715fdfefb30d2ec517632c4f54d92a5a8318b4b788cb25aeb4b8a68a7b165aff12d5ab3c3165a92af5f6b9)
(branch 127
(batch 8 7 17 0x2bd8b37105b6a7a969374b5411655b66eaac15eaa6a6d1b27aaa96d26eb6aaa60b8413260b16db050c9416db1506493270a5431a9d8b3da9a5a324c52d45a98aa725ab9a682b4af64c54f541482b1c2e55e3aa5abd418a0ab4f5385054b44154d4a94e0591260b6d4f44693c56a7b41535c2c50c58aa0abd49bec1eb515542c2b6b14eaa8d35f6a301075b64cf555568419f682af4c1538fb2a32d5cbac828b6b15e22da9ed6c5b58b5512d6285cdb4c58aa0a2948dadd35f6bb)
(batch 7 10 14 0x14226d8e6ad640d64dd666ec51f63ecf51377a8e17dd56b2cf09b95b5556d1bd377aa6d86009240db51aaf2d536c50c5b6bd5f61f64da842f5f6a775852a4aaab8492aaaeb0c5b6a4e2969e18aaadb64b4d3d4aa8ba8935515524c06da8d14a57a36cd65d4c2a266bd5965d86aaab5150dd747))))
(branch 161
(batch 7 9 14 0x9b2e61e9bb0cafba4c90a52b592619066a8d553bac4dcafbd501618a10b14d8e6f50bd5b58a1ea9b35c193b6b14f59fa4cc9a0d02314f55b4e7537d88d0669875b7aa023054f530d729e3747355d705031d7e3a5460a04949c152d2e5f627ad507353c1460c75d6e7)
(branch 141
(branch 97
(batch 6 8 11 0x4dd365c996f51556598ac91374d86f1f49b7aad4093afd55619c893a7807d49bd5375f9f89fa727d14acb05b526779f8bd5048ec5ad83dc9362d066f0504994c9b9f955a3ab6ff)
(batch 8 8 13 0x2ab5f6584dd3665d45ea629c347020a37a6ebf55a3a6f1d1c282a3a75b9c0716294e7a4f49ed868e09e94ecb4b9f81be8f3d416b61433d7dbfc2be0a8e9d612afb19610596d95f74f1016295a7d8fb4a8fb53cfc3160b5b7fdcc20ad726cdeaf82ab5f9cc161e19a9b7381cd4f3d0c6498385273f4e53d7abfc62a4a2a2ff538509365398b39398b6c94f5029abcff9fa72c549c15f614f053fca5d1c7084e53d70bedea08d759c27fce60a2aac98ea4d9753))
(branch 125
(batch 8 8 15 0x629775b7f850c14c503145357833a34a6a85769529e7effb9860b84af9ba4c5ca6e82983414b2825a3eb14ad2f4d65954d2f4bb49a56e65ccfd377fa8c9e84f6227f8bd11a5ebfce745a9c929fe7a8bd73a0c27ac549462a06221112544fb88368fa38dc70ec53d5fe939f817b71498e6ff0e6236a2e10bd2da5eb862325064ab4498e6c52f5fe98c545498aa88c1126754f55170bd66e32415e7d648579af6d62a4c2a2c549831b155522d4eff2f408b31bfd4ec717b544498e60b2e1a8916c507362aa22bd517f9f6da5ecde0b53)
(batch 7 9 12 0x54c2b4bd709aa1aaada9c9b49870ce5554f6a74730c2e53623a82aa4465925c97aff1aa5ea0a415ff5b418419ab051077320a0eec94d8df530771aca120d5aff39d2606b20dfec9414b939d460e9445528cabe708d582d6d873f1e2828a2dcc82a3a2b4b932d4614d65c151d49d2dfeaf841596a318c60a4c4feaa1fecb35e0a24de287d6c508fa6097a878c139a9ea727))))))
(branch 125
(branch 130
(branch 94
(batch 7 7 13 0x424712128909f9c4a6d71823e9124bd3f4edfe277154fd4327ea19f44edfea19068905b9fa4daf19030a94ee8a8584a53e92a389074f63a321b4a514a3eb5e3635d1225e9f87124c83a794cada7e0823ea66a2771531902955558493371c52641a25fec5)
(branch 150
(batch 7 7 15 0xcf3045d996ff1027f9aeb516a5d982951763fd9653c9b638135376d50d82a51d6449ae305362ed1b31c6bcdd4a09ba9b5d6b251567f84be869735c54526ff039a54d7b69fe70841b854b3712a99a6d8204dd4d023989b79cdd336782a29ad6de69daa73718252d3cadcfc9bccd8e18f3f5dbd4112bb25f1b53c102498e6c14fc9e52cddc22d4a514d5854b01052e4c586e33f498a55195199cddfec5)
(branch 70
(batch 8 8 14 0x14a55aecc709aaac812969e7f8ee5387fb064e3acff1277095e7fb0632cb0b0a950260ada26c4d8899b97653a0439edb1b7093f25ea68a6abc4d8999cc24a4d5ec114697aab84204a66094d80820ec24d94d44844d36675524a942ce4dd354b3b7fb1413657aed021d693aece6558b6b04bb7f81ceafa2aecc10bb79bfcab10699b1e32628515827320429cff5d9834d0739bada051a6c05fec531d4aa113f5d996266cf6383fce2976287f98e590814194e8b4ec1ccba42a854af5)
(branch 62
(batch 8 7 13 0x496a613685d4cf60fe8cad5fed71368c84ecff3dc6424b333da6d6aa70d685829a94f51eaff58b2c5782ea9d4a4b8a54545796a4ba4d3320c4d9121af3f3da2a1169b3d54e29d155354b5340829e5ad4daf4d8d8715849925c12e52cde2238933550499b9331275b97975586775d1261ccaaa02a324e5e53d5599899d564e27eb52be774d7fb149783149b738ef3f4bd0239e363cc99a7ee77f91b15599bfc26c14536f30cc4b24a6352cbc464f233cfd4e3ccaf15b8c8adc669a9fbfe4ebb0c53d92e24e629273169e9ba66530ff99a6d4a133afa7693a95eac7)
(branch 54
(branch 166
(batch 7 6 12 0x7fb2c9b29c7f9366b87726c4da372552a848909b6b829e3280cbc6bd3ce6424d73843261270a771949c8926d561823a8d27099319233017fa5429dae709124d94a54cb6a4ae18d84da94890287032f4ee027304da96aaa7ccc1dd4a464a52852a8094e930af99a0dfec5)
(batch 8 7 12 0x294a6a11c49b038abcc1a78af30536c51c28904da9e5e7bbd49982129539d0c7a99660cce9e2247aa776193aac2d4c19d82b6934acbe3299832cd729d832f4cc60cedea0e649de42b72f4ed4b614cc608a37562bfc1ae4db0460936a52264a808579834f384295829b1124daacff4a8284a7528a540870d6d337f956c1093294816084db054e7fad5ea14a7ad4c6095e93070b9d828a83b89a311445d12459529cc1cc930499254b61a9bfd8b37))
(batch 6 7 9 0x2d636294af449ae950d7608ff31d4b01084a9caf4ac646491211b2ae873f8c8a580a8416d40912d7a994a09352d3d197f98ec5))))))
(branch 138
(branch 115
(batch 7 6 11 0x18b614645fea69b0bd41d3c4c54f8594f46854dff3553a3253d5562ccc09b529ccf3508496169b4cd8a0bd3167a7315f9ea33333cd4f3b0ff13341a95424cd4f1ff3d4ed8a20d7b271355783050649a95421ccff5383fe833315e49d4d3b6283fe7e57d4d3737)
(branch 155
(batch 5 7 8 0x9daa73d153aaa762e68a6baf42b57a2b74199a762bed63043054ac54ec56857a0d8abda9bfccf)
(branch 147
(batch 7 7 13 0x1250ad3d58ea2b045e8f156942af24aa1ae499a4a8c852b1c8cd142ed4a56a32b905da95722954f61a196b3c67b4d0ad9f8bd9ecd446525638c1a28aed9d7214d8ca7ac153cec9e82ff4d999275b093ad89356ecf3b578aececada674d6083cecf4d5555b9fbfc5869e0931cd5aa7906a50e6d72b2a6ae58214745173a2d3cb9ced33578c52b4b92d62e6aaf353e7f0b)
(branch 159
(batch 7 6 11 0x53c56e6280cd42db4d28e9ec50d7a694d4994eadc6492a7a2768d35c2b53d6bcd44eece6ba6de603adde9f4d54c14e63e5d7ba6d5454d5b9ea9f350b6d3e9aa0863d36aac57fccc3cc79a2cbb17a56a8d727f883286a98c52dabc2f6aa21de69d80a759a7a2e86b909dbcd73673fd2e0286868b5c9557f94d3b17259dfe0e2ad2e50ea315aa1a6d8f0b)
(batch 8 10 14 0x31cb9b3bd4058ae411a8b5ccd54dc3a5caca6aa6b5e9f0b0c7a7813673c39ae025ca6b9399278735d4b4f8584f66a62a9cc753c18aa79e98c304bd17a8b6b82f69a793055b0799e8ba98b3db3d4d4e931ae2326bdbd1657a8dfe0b51e4e611a8b63a9ca6860d04bd022d4e4a9736f5ed363259e6aff79cec5c98a18e6bb144d97ab9af8b909520cf21cc835cb5e1656d550a12369a9ad3c27aa15384dd369f7714f26daebba6a7913b5355a1274f8595553d8ac12bdff33)))))
(branch 122
(branch 127
(batch 7 8 11 0x1f44d952a513b56a5c499e73f13b7993b49a66c11515555b6093f51a6618b5b3054f2dab28f3adc6676304bb096a7ab532daf1ba9b8454cbb46cda15556cdb1b9f8ada7e99b1cc54b94f54ca9828a1ca9a6649ab6aa1773f9ec6d2d52cd4234c1ada6e4dea625e9da4c9d92fadbce3341)
(batch 8 8 12 0x27ead67ccc3aa6a55496cd6668da872f07935e9ead95b93933266b99f8c1a2cec54ccf56a5aa182e4ad4dca7679cc2e4734dd0ccb978ae8576876f968566df2d6096d306a3372b72713749a9e770f09b5882954e96c6c1cc9b1434da96b270cdd8226c5655ae12c48d5c9270d79ba4ec726e0c3d9e872f4dd9eb90ad6385b6868d5ccfe6a30429c9b588a543d83370ad2c4a5b68f62b2794d48d2954ec70aca6d4a7091a0792366ecf4fe6ab99d82348956a1ec72ec93827a5d53c9d560f2ad639275c96b049b861ead5766ec115b9bcfe82f3))
(branch 98
(branch 115
(batch 7 6 10 0x13b42c99c441767714e360834d8a70b15e7094a41972bd9fcd44dd33888e129e2e6671129ea560a762fe93161a99ff0b1c27fa23332673b9fcb42233f7089ba67114ece646c5d888aa6e1499073f4cdff3d)
(branch 127
(branch 158
(batch 7 8 13 0x8495e8315e70976930579b47d46d924c824d5e5d9462bd06e124e9da1e7d44d34535c2889375190615b546e3114d6660833ec45090d74994e41af417689a8b86a73f02e2bba2622939b9061c41f67ea315a8370a1e972d62836b9ba765ac16c8318c9239d4c4b6e3332ce9b9ae53cee22126a78d89dd4d420a139a9c0a66d1dc676594e9329aa9a0e1ea5)
(batch 8 8 14 0x43cc23aa0c71024e335ba6919569b411a71499065c85ccfc9faaa8ca0c3aa4d2ebd136b084cd2a67a786d80824d2a419d42034d2f6a6499092bd066daa8e9a0843a0d3b0875da6c7746851a355a0e687019e9e5d80d341cc6d80ab56150a9453435d4a930531deaa80870c6501a6a8e5e2ee1cede49d4e360226dea3b9acf4d0d624ca352d3e762df4d17709328c0a7773aa0d4ad788a034f9980b9bb9d507332162de8590675a9ae699d55192c2a6c067e29654565a9a4c4454aa30b0d4ee2a8cce6f2d))
(branch 133
(batch 7 6 11 0x16d9fa4b3b29aa28a6cbeaa28a812968624ca39f893d6d4d07d0de89a698252ae55392b8493972638a559cd731e5a2132f4ed4f18e3b9e24a97249d06a59a89a94a53d277898e612242547d4b91a41912b9a6829906a52bd3b0a514d8e5789da9e5320c3a8db195ccd67ebd)
(branch 112
(batch 7 7 13 0x56a966e2b53d8dc240a56bcb54d99a4a9f8a7aa93f2ec4fdae7bc6ca79e860a5a9b16d96d3c2e2939f9120a72ca94e73d9bc442df559f89b94e9b0a756d6d4d3992d25ab6c966614b45a185297b450b996d3c8914b095192d5353525a9aa7ea6bc49ac6e332f018ea6d73dd360cf6d4b69e4b48926e6e3dc28f27379e82b72556a7b3784a1e0a3a6cb53516ba6893d3526999339fbc49fab6a6d16333b)
(batch 7 7 12 0x494873e91a4f41f54b6d46c736b852cf6135303e936a5b6a7a4480b33d53a94e73b1092e54635e661379689720d376bd841ccbbada7e052a0daf6199937173339ad3c39864a941af3f53c6e122968b3d24a9e841b1dae5789ba66835ca26a627e5293f2965b4f0529ceb73d17249a2676bd)))))
(branch 94
(branch 146
(batch 7 6 13 0x79254ad15b35224b97999235c950ab3698210ac16494aad0f355a25c309143938a6ab69fb868204a8daab2e5c33f172cf9a93f2cab3945ada7f279d85456f56de66f97c64324a556860ab4952255614645ab58e2b519225730b00f2e14a8e3370eb3854e6baae7a1c24acdcee4dcfa1c2a744833c6d9ba0c2b73741a6679a257311)
(branch 154
(branch 92
(batch 7 6 13 0x14d446aa83216a30999d4953d8da0eaa91b4cf4186142d554b84ce2285a0d4a0e2cf3a55544474a5d1a5303a8da3c9454bd0e162174113f85cb48d849c2ad22220c67a344191a23483678a922c833d9d43aa16a529820cf246c2d5b6110ba1885a2c839f9521e6a9216952c3333d8f350d9e5745d13f3fcbb2d1e52f19)
(batch 8 6 14 0x9ba36413fe7a27e693fc33d5e1a5ff4f29442d5e8491b4fd0b24dfe758939b9ddd29521e1557594aff425d2177208d2ff424a51c2529fe10f1c4f2737580a99ce1e792add63da1482959e822e969da7eff4243c47397a769fa667b33e32a7039a9c93a984fd2eff29616678c91e4ff23450e164699ee9042906691e59331848ada76a5bfd432b71b042b85567fcfc399fe156e13fcaf4a81a5fe751447fb85069707984b3e32ad))
(batch 7 7 15 0x60912ff14d305ff1950d111454de1212f8caaa7570871060d96324cd062cae19b9d45180e76fa6ced2f4fcd649a55fe1128352821e7e3fd314ee336542412f39a4c83b59ff4513f535fe4aa8b55146399313c50663a9616ad1552d483536324a89588b5c295517f9c222419f553a94a44aa44bc89aab8622262ad04fee3312955ab0c2497a7f11858e74bc27e8385a5f6b14d51bfe32b9)))
(batch 8 8 15 0x33c18e7953a943265e3244ed8264cdc67c6c64867b266a79aae12024d826f3264f3b4bc2e67e6795f33e37358cb84978cf305c29a8cf4bd922e4c7528c1a0c2c1af4d4094a296024d54d2b450cda15b3350d9e29a7b33e5e609e6093b3d340f76fa6982d709367982a6a9e7719709ce172a5324ad14bb2b854d3a61654d33033a94faa7133a6ae429ad799a6f5914e5c9369ed140fad79e8399f4c12e5373b888ad3fc4d5fee9295112369a9fee119e4082b66acf2767fa6a973ddc2528cf1829a99e2a68370d3c4fdce60a6e22b91c28881f6c311099cd632e15cb5e5ab5))))))
(branch 101
(branch 135
(batch 8 7 16 0x28f4d4f50b21642e4a7ab841eaff4154e0e12a2adbd58a3fdd33b9b89ebfece07fb151a3cbd4e9a7829e8d70bd41c2a775a4e9dbc4709ea82cdc7a882ced4e3b898cee6e75c6c70898a9b4f8da9615c236327ab1c1d2989ea7931486a710560cdd5b9d82629e95d4e3bd2d2723274a633b75bfee693105496ce8c862bc6163fe367a8a3bd5059bb0ca39720a52359eb946cc72c4418f24694a0faa52341e676939369320d8e0f246ae4a540846ced478db84609630509a9e5c2678214793695b3510a46c746792f052caadea8585cc75d343)
(branch 141
(batch 8 6 15 0x31bfee75353d4325e1da829575b079295057fa1655d3c1dced416b72f6191142e66216ed325052ae86d71fe768ed3fd5657c54dff551da568ff414ed7a9e582099d3dea80c154ac70ab828529eac311d9699b7f0ab829923a505678c3a6d3e021870b414416be2830b415574f92875bfcaac067a17ba7982c34cc82b3e3252c6f067558ff404f56bb0eb618292d05190c98ec04f5136a79d680a327ac1687470cf061b3e6a7a9e4a5768c32ac51cc37aa941e4777ab042bd2530ddacf82a2337)
(branch 133
(batch 7 9 13 0x7fd354aed182e93c44c425d92a6b15e3010fa5094d62c1414f49d4a5d95e60c145094b2d06f52982c715a44a0a28e89284d729e2eab7d3e8e59d4f93d04f296aaddb250cd2768a93b20ee6e17f84b54d70b15e28289330c2ac44bfd87470aba7ccc53d574317350e5e9992d12b51a3cc4146873855a51d4f55a5ddb19)
(batch 7 7 13 0x8ca86418b99832550ea705444b9125829da56bc4b383b91d2a6b9ab7055299a52d5b01082b0eb71993845662c93d53741452862b24a5416022ac314d7b9c54eb8c8ab7a89a8fa56bc52d0ad7ac6662119bd95f159ba8c1d6a6dce3280a9e9885895af1414254c53358e2c4ad6b91b1937898ab4c10f2b10c5b0942a59ba4e76ff))))
(branch 107
(branch 133
(branch 140
(batch 6 6 12 0x296ed454c12f47697a3cd6b7f0e130d824ccf363c9501096ad54d334bdb9a0c2c2b2d1d4f50dda66899a86a7bb4ad8aaac16b4da3a4a15a5ec5420c975ecd5e6809feb91433cd72eb)
(batch 8 7 14 0x768ed55d04768eb286a3a9f1b14a50b1c379d650d4f52e3663a6e0a3dcf329e9b5a815f534d95aeb6483cd6ab9415061da79a54a12e44a99a17a735697293bac1e6ad53e831555c949aa3a18216b2f31cc179a9e7b55e0a16d8294af3136b9d1c1bd4b573fe5a156cd2959301083475fe20c3fd867914f61c6dda0979e52a254ab46e6a92bb441bad0115a5e9ff5564876aad3b50c9da876f0ab99a96b3a76ff0c52b4bd84a0224a3daacff0a5639568976d1e5b31))
(branch 141
(branch 85
(batch 7 6 15 0xed17a76aa505186e1172a9a8ea785ca9f1944d3416ac98e9da26b5b2aa16a4aa6d55a7ab7335cdfe56de626af34ee6f3120a20a9b13756dda82a2586556662b6ff2b682c95e609b5ac7466c14c980cfc10592a0353649473ceb6eb0c9808a3c64255134128e9acddda70819a9ba3bac6497a8911275a9e0b43)
(batch 8 8 15 0x20a4d880b24929eb0539d0f0f475cd2f13d464a693d0b98cd34ebb7dcd7f9d8535054dc06b627aa51db1949573414406b616b19b7853973194065e7ba595505456b1d11d5b94b5580a637316a1eab5708f1415375b9f89a9da52a85051425a9595445acf5829b4466ef3050cf45e9db19a38535fe88cb541203190ff7aa0305a7876d1c2d6ab013dd05a187fc652541414a5abfcff010295ff3d80a3292a0a9b080c149ea62ff3fd3c76a0b43a581377752cf519076c64e19e88ec05193d6aa92d1d330ed8ccbcde16a1e3353b66280bfd090a54fc26e5f013bc16b61daa1074a94c52d63b0116b114166ec3))
(branch 117
(batch 5 6 9 0x8cae4788a564892b24b72f47ab0519828f354e2327)
(branch 121
(branch 157
(batch 6 7 9 0x3c414b0178c540f6b578c442dcc17fa4a63a87051825a8a31277ab052582a23370fa6096d5347f972c15a94d4555a08b53bfd7b19)
(batch 8 7 12 0x136f12ac5ac04568adcd4adcc496cf55656c4756b014c4c14da96ff4648c91982a8618305ad94b09b82d6c82860dce9b194c5fe49501464ad045936a5808b52964ac37890122a08b52c760292bc417b35a5c65732f05b946f582a2211d80a0a892b498c64595da828bbdb63a2b5199abfe961ff770e69ed6d114d911135a5935446b60ad9aa0a9ed6cadaef339fbfd57371359b85ac7478a960230480bc4c729b198284650544d34a1c54203659ba873f1094654e98a029f9ed5727))
(batch 6 8 11 0x9ba6c295e29b957114646297a7a80f3554b60298a0c1d57b8ea23374d826e9bbdadf31a58215da9b23b010a98ebd556ff)))))
(branch 83
(branch 121
(batch 7 8 12 0x2ed1a41b542ed1a0bac16ac140b96094b27a5a764dad4174ad8eaace71aa05ad5536d51ff0513b52e0a6a974ad60813b46a2d72d523ab54159e2d44d8c14596f1d1aa2d63b3d08b8eab54b372828da1e1729b3fc5c8b94d98e8dc3e5e4148cbfc1ec736a87b63c3e763fc304e699a6c0baa160a62ab1367fa2c55823ab5416aa55b05371b14a16a7902ea967aa1608475353c9ad9e2af65544a198cee6ef5)
(batch 7 9 11 0x8ea6ae752c38505236b6f50adc3c50d0dd24cd43808ed415732b70f7a83ca950573826ddb5b10a60d0cff099c7505a7a8701105ad8ff414a7aaa7fd6c82cde66f5559271b02f6a73d87887a32cd7f816ea120e8f0f28e1ab5f2ac3990655c964e54d275061f057a807d334e6b718266aae0a26cab73c0686eb))
(branch 77
(branch 116
(batch 7 8 14 0xc58099b8773a828783b662e75068e0f2b53c478a2cbb1db4b0ed7f876bfe3223b3f7896caa8cd3b50eab6181fe755a91a40adc16a62bfd6f0f0ed98b9d270b076b1d262ac528ab63a3aff3c51118a52c05871b067b9c24b4d4756e768ed73867b9e8a8100eaa55bd361e73a3ab91579aa8e73889305daab858a38add1d0f84bb4cf15b76c2c85b9d018d83b5ce1cf358da825cc2def43)
(branch 122
(batch 8 8 15 0x19e49b560a5cd9c2ddd6077528474d4608f2776796ef30dac35c87690eeb5598f0f4cc2de0a30f5357e1e1db194168f1b20a8dbdc2b6529ab5f2ae0aa382636b55d571d04cdb6af0510526542c12db517f82861282d6c183934feb68e8ad9b676ff276ad93149c3c084d6d428296c8e01836d40d6c8e5b22c7387b3c1433f5458660ccde6304f30d5529831d0ed55c240c33cb055b87a7f6d11a286c14c5565293e3737)
(batch 7 7 14 0x46c46dc20b946cd6166abc461821d1b35534e185a769bbfc829fe29ab951616f720a18252ad4cd12dabab406db6cd51d9fb1505858989d6e74161e1726abcd057b91d8d8314a52ee66ff0ff47505bbc6c4fcb76295b0b23a1b51d10549cfd8a67b9e9e1578ea0af709a9fe8d4f5aa2d4294f25ab563a66860bfccf56a0af31596a9558e98b1b4566f01)))
(batch 6 10 12 0xab82bd4c50c57a82bc8ef555a96ff0adb548d9a8b53563a0b7b5a969abfd5a828c333cb906b5ba32ff13f5bd6c938154475687695d432760ab656dfeab7abcce9))))))))
(branch 99
(branch 125
(branch 115
(batch 8 7 16 0xa304bae62626aff5dba4bf45404cd7b3544506e9519625584c485c952a44a8d7ecd2030522a469350994967f15054ecaacc962ac941444c67c6d0b45882a8c9aa3285a2c8aa0a839fce59aa105caed1a082a5b337f99a8354b14468172cf40cd5050759a841cfe0a4cce51166854b3488a0d012ed8a272cd0bb46b162a28d31455252a5929b1432988d42d160b3ccd0e3fbcd561fc49616cd234e65c88ac4d0114339a66bb6294640482a2a425014b63e9ba86669cc62a2b1328d36a5)
(branch 121
(branch 82
(batch 8 6 17 0xc6770eea912a448938ff1556893c55722b5eb6511622b5917214d5a87a1815b59bfcc67608ad849637812ca62faf5721bc4756a2c11d5aa32ac584a61dd5a5ca1e7e21c09523ab4dea327eab93c2c49d2a2b50e0ad43c9c56c2d4617256c2d16b124e8594d19426b0b32912bd3d5727b023a2c87225723fd274ed5a50c9a9723bd7caf894cfe2a82ccdea8d00c67956d966a29699bfd3708b9ba775f50d1a20a7a9ec1fc631ec73afc264ea7)
(branch 86
(batch 8 6 13 0x13faac2c44c0444cff67822c972e89fc4d19b2cec44cff4bca5620ff44a344fcba7f88ca5c8b60ac682f513b7f842e7e9bd16126baf419a896496325041c9ce62f52e5891a0734ce4eff55846d7cacd0d0b45820d465dc9c1bc8751976559162268b64c2c7a85191641bfcfa5c83122c8343a367f150ad9cd324693156d434dd3f5e84c91a8710f44e969f91a836790b04191643b2499b2cfc695048d50e2b35)
(branch 94
(batch 7 6 12 0x8ca5cab09dbfc15f3eced171508d7fcd6321193e9ae8b92a9c27e717184fe4f6542e6203068b3b4d54d7f8536767b30612a78ca54469192cb354548aa354e5489fc54444ca455194264e7b5189a952654549d9439ac652eb92168c84ecf7091334ee32a1c548d5395289)
(batch 7 8 16 0x9fa6ed749c162d79f99f2519258d5424e9d9f5ff19029d27a5a76ff8ca34565629aa8214ea1a6ab90f613b50d9e9fa2d4233c975c94153ac4a32a42871550aad1a11545a84872344fecaaca540f3334dc608f245ceebaa73ebd446952519322bf3f085a233f3da2a42d434bae43d50538835c5497518fe4dd3f57d16a15884467e7aa54a942c1619fc54be7aa8556cd))))
(branch 103
(branch 161
(batch 7 7 11 0x4d55ae9008ebb46ae54a083a7c4c39ced5b15026d769cae4ab172b14681a4871cc791551a5d56844d1abb2b42849b2b51b1552bd4528c908b64b3466a2aa54d85ca2d0e06b8aa6e262ecad1155c8aca9aa514a8aab66266c3ce70b)
(branch 153
(batch 7 7 14 0x7aab495039d3d550ad4aa962a82842a84a72b59a07fab4e62fa344e52a5095b357aaac285ea7f87aac256cfe261eaad3369e14255bd5131ea56a9e1552e55a7a99e6a15533bd6a2142f5554ad96bfc176a17ac151a142cd8ca0c1febb4e5ea18c735299204954305445925503daa60b1b668295ea46aeccd968318e68d3d49a8438c73f8abfc39c2d5a9b)
(batch 8 7 15 0x106ad213350a7a6e8d555731517601c61273559768d26d355684dd065295a9b96bd49a853af4ad26e36555019f93f4184555a9b39bfc9b94a5d90120c5291a9b23e4d9cd4e04f4699a9b21d4305092a6d5a26c0caa592a6aad4152d8fc2c14ea62529abd69e13f859fead2544452a09aa369eff56aa633438bd3d429cada9819d5a5caee9ea5cd414e8d7a83891aad2f45691a50ae66b29445060b0cfc16c7f5299339a9821e165b9da9ead27e8d096a366a096d2d3746bd65288a0ccd15a15b0b66a653713)))
(branch 85
(batch 8 9 14 0x1ad1f04d9eca592846b0673331372661073f4cd5225ea2cd80829d9a6bcfcc111f4da6a99a964a1af2d305eb5304fc5fb9aec22a9fa9b6f8cced4f5193522b31414f513f49eb6bfade2deafc550546d545095a20c4d55a509ac5f468835493657d6d416774f99bfc4d61266866ccc5e90f4fd9a6bd4c669336bcec4cd362f512a592c4421252ab5012df4d26d318f8cd4c52517e8095a2025095acd21e7f5b043ab64e0849ad2e8a94aad9de0d46044a1e1298af49b04bcd48ab255a08729ab49b529cccd0a54393666cfe8608aab6ab6f101669fe0a6873fd5a2027b17d7e334ad4dcfc2a325b3c9e670b)
(branch 133
(branch 94
(batch 7 7 13 0x49c2958a56911295120f2a539aec399762e4730e68921d5a0ff3990ead4c8c921cad35c568b0d2cae0aea08eead3267f1302bd0e1e7352a2c5688735e8605694d0f4339a5c2958a0732892eff0ee1433991d2a1e52e4fd434ed16a5568955f82867323a949da5d7227e3c97c0a67952ab50e09897e7e93a54f6a3)
(batch 8 7 16 0x8b12a4482567e7b9d81d52a44cc532a3051cfcf683aa42df134fd438a8454893ab354692936ad0f60852657ea3669370509728c8713f1ccde3fd3f43a2e2a12eb90adaac251515a27ead83a2d9a1074fd4265b3441dae9582ac40ea8090eff4d97622c87a1811f59c461dab50e8aa7e3baec584ad9d8ad04ca86c256c567e62a2c2cf3f43a6e2610f1f3fc43d0c59d0f331fe9b398b924e9fa7614d151dd0ead09fa1c6f6294d0ef3f52ca6a969f9bd3b13fb3afe87569159c93f52c161b7cb6674d80bfc37a529db2546a5))
(branch 127
(branch 153
(batch 8 7 13 0x7d46af4224c6730b12f9152a51217d4a872aaa6a9e53e6a256be1aef5414bd326a23d5055356f0af4f57c2b58a46d567e3145955583ab42b6ee405526291aa506bbd5425c95ab196a8c11aad8a93515b1504bcd6c2416da988afa0a8d4d6ab3f2aa82d440c66915d2e98a0f2d5ea0c19ac90f296a94a6b15467b0ea43a0a1552b6836d57c404f63187d21d5a10e953051b1503199d7629e67404b0aaa8098d5b3516d57d1a5b501a7c1419c53a78a6a2761405312a755319053dcb54a9b)
(branch 169
(batch 7 7 13 0x26ca93340c69b8aab414cfe438ad4b5014599627ebb4d88b0ad45915415364fd8a404ad9aa9c35d7256a0e89a027f029d01b9cfd774c636bb31856b2c9b11553a6b3139a9410ebb22cc17aa2a2b68aab47a95b3139ac443883a9cad052ab57653cd51627e45ab45867e98a245b55515d4f0702a55531cfd3553a5d062b6ad29ce6bd)
(branch 88
(batch 6 7 11 0x4ec3d50e8aaec9714a22b190aef59da2ca88f5233159da0e0b929cf77307a97d42568f55c9194e54f3b22a7ac4e7e32cb929c5967ead0ad53c564ea3)
(batch 8 8 15 0x4640a79fb35470523450418d4689cfcaf829e7ea38ccec51c9e2aad01e55b4f555016291a93815a6f21ee73f5d8f511a3d4c69b14b53e5a051d3edaaaa36529f89b1fc4b69ebb4555ba0b1407f5d917832b8879f8c63d4ad40696ad8569ea579d81766743d3d3f061d16679c93687cec3f98d1b3589a94012e8362d169f294fca58569a487295765393f45cd408a95d5b658ca6b3b8980c68db9d944fecaa7c4ca8a96031a9ee7659fc9c29e9722aa756ced46bd))))
(batch 5 8 9 0x29438dae8fa1ebd0951524a96319284a5649af05)))))))
(branch 131
(branch 133
(batch 7 8 16 0xf12ba2cff05c942c39f852c051d3244b5e2ad415464046598af1499bc6485ec4c07717c794054ac50a52b8dead96a8c0794b4ea7b6295a9b089a957a02f54a571be5b13568bd5ca2c202791d4809dd4a708de9378d2c649aa355365e8bd5c9c2bf12d64a0a27e80c14d52f52d03ec4c9b5fb24324a5899134fcde4dab5e21ab01474c927ead35dfe97)
(branch 113
(batch 4 6 7 0x5da0d52bd01eea68daa603051371d)
(branch 101
(batch 4 6 7 0x13270d2c29f2d4e5261270570c6d27)
(batch 8 8 15 0x4b428537051e27aa5a2e62282a0c82819246db6eeaba8cb696db7aeea79e65a4b50511af535506ff0834b86b942f53a44bbfeb60a141bd4e917274c4497094cb5ea6abfd362029ca6e0a05091b2d94bd4bd143055db0c285ea74a228e820dea74ca51d4d896c45762a70f4b499a869bbd43c9d2127435d9931d4459e064ab4c65e98a70d2c17a8352e5a7a80f2a549d2d8a1297acb6a2bb0a5a59c28b096ca4e17a9aa0bb969aa4e5c23555af1326968e94b14a96a3ac3324e14ba6c56c65ff1311d4d8c905dd3693a5abebb7f857d365c846a6e0af53a40ee235394d8de45c1453e5b297aa85871b))))
(branch 137
(branch 121
(branch 86
(branch 65
(batch 6 7 13 0x3d56f41469933f17a6785ea5ccf2e9921eb410556ef2d7fa6ecf23b3123a5e9925ba5ca097a648b78ecfc7ab04d74b057a196e8aaae17a9f95c6f234b74c6968b)
(batch 8 7 14 0x115085b24b79fa6e9706b67a2a1bd4352c2dcfde21bd42135504ee2fa1e1ebb135a58595195bcd74b96812e5a7a8f53596598a2a9715b96a634bab94b9388d276564a585a6ab2ab6972169da96c99f88ea6a6b08d67cee6ea31ea3d50b4054a16e85cfeca2af6542cabc5478a1621635add12469433f3784051585b244b616f1052d85553d6ca8d2d86ba02993c45bc766e2c44ecd671935294b15c98c438fa7a83ebd4baa1a349ba7ea5822d1676b74b84d6ab6b135505eb4b2633b131acc542dd1d44d0e1e8b))
(branch 83
(batch 6 6 11 0x22d0f0b138676f50a17ab5446676a090f465371378cd066a6a94b296a0c3e4abd0cf5c867ced35505377a94a1578ca1f3b50e2a6aa3414b31a5a6e3d42ab6f7aa634b4dc45d0e1f1d)
(batch 8 7 14 0x19aa319a5eaa40c94bb35525897a3d5824fe2a950955e94a23aa580885c5466c0414a41a973f4ac959214b44c748b788a98cb5c19a5ea0d52458bd3c4e7518459ce7890b0acaab0b78a2e3a77528234b635bd4106359e5094fd7a214812359b350bd9fc54858bd449c61825b7ac747aa2a42d4a66a2d2eb90c992a6a27ea1a2e2a80896d6cbb27ebac541875b96a2b290751758646cd48aac5ea08b42daf150c39691af552849916a5305aaa1)))
(branch 127
(branch 159
(branch 150
(batch 7 7 14 0xf5b7a5d0b16faa965b084bb5cc99da16a30c535e9638616931ae2aab0dbe968091d8593b42d5a8b02b96c6f3583d51aa918a5197c16d4ad743888ac25b4986f2945f4584458a7a97a8917256942cf41aec31353629aa10ec5b28c5238f53169656a022ab4b8e99211162a2423b3c316234b4185954aad404c94744458b0b3852e9b)
(batch 7 6 14 0xb6ab6a7ce62aa299204dab4832ed9e8d2c4143559cac2d51465daf4e19ac6470ada9d809b70dd6ab534ee2a09b56c2c15a9b859575d5775315a64cee8a2dc98aaa56c2c2b616b6d2c2b4d5296e2554e94ca6e3af10baaed397a9d2628e9314f58e86b99241c659a2333b1062958a548831ad1a45632bb42c3d4c5555e274a6d5b41))
(branch 157
(batch 8 7 14 0xc596b5c70845a1ef55292608d8cbd43552d3d4d74b43d9e4644c8952a6c535d7b2d3566229e54d4f45dd62a46487c554ebb0bd8c80d68d56c64a17a8ad0b8b14bebf8896bcb6628aa8c56a1e7a856a326f093a7c3e2a1472d2b662cb033a35ea6a862a343565b314544b58a7ad2d76648aeb14f52ea22a60db58a74a3429e8d4c58b2d87878a94236da56d15a0a6b0f04b4bea514b4f18d8a9732467b555a9b)
(branch 153
(batch 7 7 12 0xa125c4488911d529dc97314a5ab616a30a13d58235e16ada36930499bc28506cf2973196849d2d3178aec03a8f25f62a634b03d59e83406eea106294b1dbb8cf294e1b7860eaeb79d55a294adbf8bbc769e97969929b)
(branch 167
(batch 7 6 15 0x39cf103165385476d6b28316528e870a2c7f26c3f831622334daec1fd8a9352ddc3a62223ae9b2835a8c9bb5b3e972d54c285ea22a7aca43c5eb1db6807d45a95e2f570a33390111199fd7649cb58a4a4285165dcb5ea09b62c74d523af52b582464c58a88a9eaad1d2cd126c5add0426e1e678e73a41724d942c360ce6968a8a121c8d24d15658f5284e908d49b16b735)
(batch 8 7 18 0x62a6ea32d39c3d66a9cab70f1558e9ea23b6f18a7f25c6a98a7a95a38536404d70c5aa837ab6166ba8c6ba4c0ad299fde2444be7aaec8e8444ea5f0bebb18d8a0c588d55721d47f568266ab1d80a6d4b770ad2ed1d749ea06ad55ea56dad6141b3e5a554476ef1b16d7a87adb63ac19c9390d7356fab8cb44e6de4e616a8c766202965a9b629d226cc3136778d94e6bddd6f59c050a96ab778d87ac74bd2aab3ab582adce66b4b)))))
(branch 122
(batch 8 8 17 0x26c8b5bab42048d15a46d2d062b44695a4d83fa948d5da865acf08d8aa5a52a726784da4c4d926f12fc4d82c4a52b91a1f48d4d8575fd0c3e91ac508d62a9d265bc3c29ca52a51b399d829536d53166ae110f304b18a85fadac559e7e305aa1464694a3048d296d6b926d8608d4dae4a92b45d936a50b5a768b8ac3cc10459833753d57b5a76975b8ad26ce90935d8baa720f277a19835303ca96873b4dc3d9f1d)
(batch 8 9 14 0x26f2914352e626a95a09b61ae54b1d2ca24c18abf4652656d6e73a2e2b3b262314a9cc45eb265a22e2a15998826ca3aaa9489abcb51522d5a04d9d54ab98e8d50d5384a5033a1daa5ba6e5ac50bb629725faf40f2a52265a2fe2a17e872e4a54592e04391a3ac552eb74dab4295164d8bf2b662595590975e94b555cc767f0b056b552d27ecd85812e4ccfd5af109952b0c2b61626d6ed50ad859c65bb241159ba9e9b6284ca6c51936b952b9c14a9b73b3e3b01))))
(branch 113
(branch 121
(branch 135
(batch 6 7 11 0x1310bd336627ad6c56dea10ba69f64a2b4cd2f663470acaaa98aa28b24e36adcdc92c9c172569cd2e162734983d50e8945576454c311a58bd4439727aab51743)
(batch 8 8 19 0x4fc15ad7334c364a3343043dfe8f1b119a6a2a9fa633b1159388c85355943a268619a56b24f198cbc30531458cd498d7334f682d1e1617a98a4a9305cd363292a632f49e7621eb6405058d8619af0520a6b9eb1b277279f8468466767b5191661cbc284ad2e65f0b1159da17272dc8f730d78585eae422b0b4255ac951a0a15b0b3c501415322e632324a3a5e9aa4e85c0446c649fc15426f0cd64a3a4761288a0b3720c2363240480c168e0b12b65a78cc67e97))
(batch 7 7 10 0x5d96e58bd67e8ac147a882c95379792520af5153016187acbeb60b926deac3a1c3c4d8ad6489b4bcc32dc5485bd3d6225586f582a231b087af4ad5c98602fe8ea35caf4c598861d0ab91924c97aad8e8cd09754866854b367e9782896b349956b2426c9712f438eade030b))
(branch 141
(branch 101
(batch 7 6 12 0x266f552c147ab85012628c8d7829470a7a960b53235ea12b0974826ea6a580aac1aeab4668e8fc2cff011aa987bd5c2768ff3d5050428fa3cac4ab7a98b0f405824143865a1c27d3160a0ff1663a8519c795587fc3c1660a7f99c6f46bd43147d82c054a93)
(branch 128
(batch 6 8 11 0x10515650a0a7990552b343fdaa79ab44a885b5cc526d4a67cb42a59a5154ec90ab415af4d13753a9e4d89ba86a5286a72b42b4a596a6e9b5599226c2ae9e44ccd7f1d)
(branch 122
(batch 7 8 12 0x5b986bb0ff30d4a1e66192aa5828f3129414a596b0d42d724c43d4a24ca507d4994b0f28414a931eeb68d79a9c4150f4396e08d70c3d264dc9b9af05142ff0a58291b0f26e5c91b1d61a6c3847d49afc7984750aa72fca12b5824b426dda8e95ac14c6a6136ed3fd1a2b75312b053fc1db0fa1a6e2caa3cde3a556668f9fe9b08fbb4f38788f9428d4754f828937fa9d4aab)
(batch 7 6 10 0x3849b8fa6ec50a735e32ff061956898c94a12ac3286282ad5584a936c382a964a30c859feab98bb47391f13644d0c93112955589b2558617a76aace70ed3354e5d85eb5d87197fba476a5a20aa520b3f92814eed7fa0b4b11653957478c8a8a2cab233054466ef3))))
(branch 121
(branch 83
(batch 8 7 16 0x99a76a5bfc3060a12eed2f41ecfa5e983059dc6424ea582a128ca2a56c944bc12e3dac4f33b8c956998a50f64b89da5c25c93358f75f97a671920c1f52614a7d3d8a941c3cab10f9d92f07b1ad773baf90699a36b6126972342848dafcec8b19e054d6d26469ac09693adced2e2768b52c140733ca4d825295657e132716b4ed1655c3e6ef5097c1449d4b1da594b0a5324ab56a3b27a188eb3c8eaaca508b8ecbe6f01)
(batch 8 6 16 0x2ae3aad23a82850b055611655ab4a0a861ef5156264c94148ea1610566cfe4eab011293938ff1da585ce5e772244149797dde1612f82a5b0b4ceb61129303bcb5270b2168b216aba1a96023fc15af1978a33c4ad9d957154249aaaa8aa5b0b98824d153e91542d4224d3f4aac4bd2a44c52a2f4a14549593a7eab11142d2a4ede2a58a3c2c52d272724e85a560a42c8b30d422544ac9cf555a9422a52b2493aae16ad9283d52f094148298284c9d119b854bb46090b454a9769f422556548ab4548aae47d20d2e45af49d92f42cbd458ff42d1555ab632d7))
(branch 133
(branch 128
(batch 6 8 14 0x15ad5055ceab75699f1d0ad6aa0b1f20a6aa3abf043a9408e932b72966273a1a6c93628c54757ee735ccb)
(batch 8 7 14 0x8d4b56e734d8f64c498cb546f10bd3846a9c24996e9b789fe01c26998a559256bb45c9c2f11aa5e95aa6a6a0e145a7f1508ab25468976d0c58662055a6ddb4713f1db315db841db6126e8f3bb3ccd7f192320a3a86718ac642b3435044a95a8b8a89309b879e44d833a6665558c382a541e556ad52c94225265683ca54ad649338c8950974aac48996855a554b3176b5c15695768c52b53112d98bb63e314a314656bc5051154c5622622af0951a66ab4555aed8c84aaac14a9555b5cbb2fc14a939474155ab64acb))
(batch 8 8 16 0x2958b052e4968d70bad455fa7c766212d78992739574f026cf32d52b5e02ff23218b371624dd4f56dae14a3cb055b2ed8ae14c5ea7480ced7528b12945496252a361e19d569328c559da5898253453cce5dc54314cec1468b135c3151a76aeee61db732ad1551c647695a0ab56bb632a9829562a354e5a1657a9f61f317f82c4c18e88d2c4c11e4504f215c6746a967622a52a355697bd68699a3ecb1058086aa0b010675284b506bb0a54dd2c1adeaaba78abadb5dfec3))))))))
(branch 69
(branch 131
(branch 115
(branch 125
(batch 5 6 9 0x53860a9e7f5318a5399a0af8aa0aa13142959aa7a9ce462a0abb)
(batch 8 7 14 0x1250b6c14ea8793d53b14314bf82c0426d8a18b293fd3d53878b149b18b3db584757a4b51547586e925288a3a80afc4f6a60df6b08d29499aabae3a294af29e02c59b91d27a88880ade9ba04d58eb14cd0bd2fe3a80a8e97132ec4750120d5e334bd31435602bfa58bf019a6f2bd7e5ea0eaa80d4cc59f857a4c57aa623aaf4984957b5351afe8f0b082a3abb6284a50562aec295d262c758653892a3a82aec23aa76297f13a58afab3050c3828a9315d31d9b81c33d628eca14949ba389b29c51c5b60aaf3aa1e2945b60a9ebad4ec528a92afea71b))
(branch 103
(batch 7 6 13 0x1aa82942878474ff3ba6ccb0d578a5a6f4dc3fd430520b0f61c6c305360cd3d5fe829d4839ca1efb0a699a10152cb5195ca0e168ea0a7a852aaacd09cae6b31504e572a58a82ed1ab92c5eb2914211aaf2c4bb7ac15f743)
(branch 133
(branch 95
(batch 7 8 13 0x142568ad5e9632d0aab84d52f62611d7091d555ab1315aa3378e12f4d54383c62643931555c2ad4051d49cfc475454fd5f1b16b8eb0c6a8ad2f4f715ae1474d749875af44c57af12e5462f54131496ae51b5542f52d92a3af73548aa5a31555107315ebc587472ee1d31d4084c65af14568e0bd35663470f1a395ae1439313841aa7097d5e43ab4bb0e194b5c2aaa9ab5e3134752743)
(branch 125
(batch 6 6 10 0x17a830ad5eb8c1febd294e121d5a41a8cbb0a521d7a6685eab45b58a5c81aeeebd56a1d5e2eebd6b8083bbabe8a6ba9ebd2e57743)
(branch 75
(batch 7 7 12 0x56b84314b97096256c5429ab9a395a80b547f9d2bd0bd629860d59f97aad51c17ab9a3b0e2af1474172d52946ab342b68a8eb155e4fc252a52658b41404a3bfc80d5d8647430d06b92b4d75ecb423b4361838d2a750338beaccfeb68eb0d8a2f4c36b871986af2960305)
(batch 8 8 13 0x5095ae305290f4378aec788355428114d78a0aa5a18a6a5aa10a562972f1a3b0c6182e4ffa6a8ed517256b8430dfebd8c87fab4b951c28caf5e85ca958715176d578a0a832a61aa0b941bac3160ae3b9d1c4188caaad5414c571cfc4659a62c4d5e20a2db4d4167296a3b3f08d534d5386321558ad35e21ef19b9d1d860b93fd9b4d0e362c152d0e16695a78a5b47519bc709aa40531515e21fe9887fa0d135eaeca32e42be269894a0a58988ebb5e946c596a0b4b))))
(branch 127
(branch 155
(batch 7 6 11 0xad7da3a89b04455053d51da9a26cb1c689882d4d1365866b8cb93a8e332cb98e846a9c0ff5fa9a8c57d969338d5ab11c620d5f898a9b8c71c4c466267598c465c69357b547d9053ed524151929dc68984195aa9a331315aeb3ed46bd0ee115bdaa739404b5c7626335052e5193a50127aaa9015560a66b8eb6c3)
(batch 7 7 17 0x465534144060a8cb8c8297a15a9320c1c2a52c493234bd568aaaf506a7a99ae51976fb070a7a41a9cd7a9d2c27ae16586b95ae10b153b34bd7d852b2c2371aa114f0135e0a09346c14a511a9b0d580a3a829dc5c94212a50b2cd7a38cba993635505ad9bd871b29ea5abe0e98edad4b4b95f0bb2367ea5384708a5ab4c3a09762ecc394bd415b5f5db544b5454f53156a72aaaf5e217656b563313))
(branch 97
(branch 136
(batch 6 8 9 0x2b6bf0c58e85e98b554e5e20bdaa98a6bbc67f131254f5d662c3c555474182358a5ebc4e9a982fed71d2aa62bc48eba62737)
(branch 142
(batch 7 7 12 0x145529d2172f5316d71351ceb1c638e6e136a99bd5f316361c7013d6870506f54d8a5c8173471bd3651d4af5609c66bc3c01526f62bded6afcde26a39550f79b846cdd553a68b6b0b13887b9bcaad1d52555264dd4c74aaa49d7e361ea9351e86bf)
(batch 8 8 13 0x5da94bf0a55d87187b141437acb68e87ae428e8d7a9e23c61ea113da38a1bd6aa28ea90a3a3672c535de23161ee13a462809537b1672e3a99766bad6155afb2cbf315010aa9dc6fbba02e30a131501ad82f6b2b6b142b2c537d550171d4e6e38d6b023ce5ef5f0ef3f2fc6f0c55e96d564f587a03370cb26e72295ae80d4e3656d7757cbbabea52be5fa4c5f8d6eb0972849521f6b43aeee3049aa4a5a98b6aa4a535c9bafc068705)))
(batch 6 7 12 0x5fb8410f6ab16a629c0b2a7629af05446b60492ca34a16590510f299962a70f53b14ad70bac7ad0c142a72f4c56a82f58aeb18b1d35e0ae3))))))
(branch 137
(branch 115
(branch 95
(batch 6 7 12 0x6acee6204fafb344962a60a9df6759e2c901fd37154c5aa1d68113b8aa62a7b566b011321d6813558b1d031676f18aa030b11d9b8ed1ab1d3146ac0676f7)
(batch 8 7 14 0x10b22a035ced5364dbd5ecd13164898b25354657a609251825e993373ce2aa7053cd57a618c32f6724d51d9b814b8ebfcf14da94464835398685af46697ab7988fb30e2a28285a6a8ea94ed2dca760ba426a6529d826196e53ca73063a032ced1a9ea62c9052d2d3d9ab05ab010c98a853cf49e8a78ad053b87840af42734f4de2ac91d47597a52832cf49ea6f1546592a77d84b5e26ad3c23a6a9e33b4dd37317b829e78a6eb296cec4694a09b52a34eb40cd42355e53b549da6e30e9e5394f0998a9d652cdcd54dc7602c5))
(branch 127
(branch 138
(branch 155
(batch 7 7 13 0xa5029c6b4699d5ac914a6491ac1196b10a17a9c6c30cd2b5926a9621aa58927579d97b1902f54efb406a629cc323ab9b5aaf5f025c8d35a6dea554a0a3a5ebc57205135b555a584ad4edaeb70af2b926bd8a995d96032d4293589ab7bb88fb809af35)
(branch 167
(batch 7 7 15 0x28319bda76a70a72deaa0b92f54e5293656adde28ca0caa8a70bb9dae5e35f0b75d9c62ae5baecc34d996282949c25557b392a73d0b9bdcd46a97b3b53c3c43d0e4ed4e176a7af8c39aa842e56e5394a5e885a32b926c4da16b7046ca4bdbd9c2a7aa82e6164db0d42970ad26d7630ead6592efb)
(branch 159
(batch 7 6 12 0x27ad7056c2ca7719af5506ba5eae2cf5b9a90135ebeaac642beb7b38bb7a826dc3555945ed8572294bd2aa0bdb0d7d775353955585aef102deaf6757e321ea8d1199cb3410e5bd9e168cabeadaa8cd2b4334adbdd555b6bd042ee6a13956d5411aa0ab53d5d9733552853ab45055a53c641539ca9d1a9b42d9213656a72bb25c464ad9ca9d620b8d855556c2d3d46429d5a6bcd57afb)
(batch 7 6 11 0x1673ed4143c2b56eb7acf5b064a1f3d0fbb3ce70f5305ba36ce59cb75c9f611af32ecad0bd3255a879e6fb4054e02dd4b3dbad05af5f0ad26ebe07d5ba6c56b5c4da34cb878d70d7afc05923255f43c176ed8cb5d4226c5f35d2f57))))
(branch 96
(batch 7 7 14 0x14ad72b456ba415a97749192b5af350141aaa6d1ab98c99253942d5276a0a5a0adaaa76aea72a70a7add05f69a80a736cd4fea51e6d5508fb14b53ea256d042ab3f53d4b56a76adcd52ef505b9f5ea5e94b26d5a85826d4a136a55bba53554531879012b5931d11d7a89ba76f513614a9b74d0535879316484994abb09921d36296f32ee6af532cc908d4de8a9aab542ed)
(branch 152
(batch 8 7 12 0x5ba644cb24b12aea597226e5cd545cad6afd2c26ca78dd4de20a59ddae4db0d2e1966bd7d92a513bb284deca5d96ead78856a5c5d9ae56cedd22b44b6ca2aab2bc49756ba4e38e8a72b4b115a0caadaa834a9cad2a632e99aaf41e264a94a1142b90afbc576051b2a6d925bab6024ddc6d505eacaad8c85bbc5191e2ad051294994d576a115a5396ec96b96554c2a7654aa8ac92940aebb2b6ca4dd4b9a935a9a8596ed)
(branch 159
(branch 125
(batch 6 7 10 0xf3b3aa687042d4aad3b9ae5c8858f67715c5095a589e6975790103f3d8c6c94d456ac456b854ecd04bd5572595352350b5685c95a5742d462b57609318c5756977353254e1133d465aebd)
(branch 80
(batch 6 6 12 0x8326ef30aaa0d867a9e613779b0ca59a8f358b345c8af2e5e6539861e6c3338c32e50656b5453aec21765568ad4f5aac909bbd5e627a8cb5ca75d95a2a592ed)
(branch 107
(batch 5 7 12 0x16f4b52aecc30c32de7aed04ca156e554b75694a4a95280b245e9db194d423296aa58697)
(batch 8 7 14 0x70bc67ab90a58e9ab012a270bd44bc6423ac3046db5659caedea2e4f54d430735505eb398c99216557d92cd3d52d0c9b2abf1d4d60367021d76f1528a9aecc34c8d5234e10bac754a16ea55ebc42f58679a5d722c4106b96a96319324bd718a51925c857cfac92e4a59eb542dd4a5c9931d1195caf420daa5897a649c2cd5391d2329a92e12f41adacaf5085cb4773792e1766f25deae13255b551865ea6a30cbd4685ddb414b4b5b859deaa29ee9b61c7414aad29e3abd78847475549325c81d5371d52b0c2330b41af52ee9))))
(branch 173
(batch 7 8 14 0x15e5bb2541384066a6682835b986f521e152d79ebb435e7a14b9cbd53b3b5e215a4d8576a6f54f56e1c3394f54e1417aba6761533d6baee1e29c29dc2a0bd4d77d8a714ebb35c5d9ae53af66aa5046ce682949da6483d6829ac64fb0e9619f66bd2c7dced9a1f683324d713d6bbb4126fb569066bcd57a97)
(batch 8 7 14 0x3855ad71e65b976f52a2216771c2d72deaab906504bd3e165baa6f1235d216f1d14b5b9c2f17ace40bb2de52e905bd2dd2b6ab63a9685da9cb72725ddb49691a14ebb7090f25c835bd3deb411ae167a5bd61e29cf57d846b0cbb50853af4bb74cd415d72569ae2ec44b5cad2e61e385921365d94ef55082f696a72a6f553df73d1ea186d73d4e90b741a5a6ba8ca13f8225ae508eec3498bd7d878b0d360bd9ebec5cbc4ed15ae93d54f37))))))
(branch 133
(branch 171
(batch 6 6 9 0x3ccd7404ed0ad7998a71871cfd3b52e0276b24628ad2f49da82f35c8bec55aa719db1927e19a56b5c96b8c06bbed0d7ab9799d235dda97)
(branch 159
(branch 123
(batch 6 6 10 0x3c52d56ca7adc5c98a1365ccb5413a45cc6586970ad5ebec1da70ab4d59881bd5b610356e36137d6d4396a325b56112db0af43163a56b848eae6a6bf)
(branch 91
(batch 7 7 13 0x8e8c38a52aaa5af5d31d4555a76bc4d5232969aa25c2f54a83222061969d46f568b2cb51546a6de2c523214a88cb4ad474bd788bd79ae42c66256898bb4c506d1c4963bab4bd78862bc478c742648778ab5d6334d547602bf)
(batch 8 7 15 0x464f11e262d2c5686295a4dbc4b95dbec6a9da0b2aa6aaa4dc22f62af12caacaaad5098d95e2ed56afc38d920a58ebc4ed61879ae40932955b1d355e2749dabb1d2c3a59f62e4c530cf101324752aede276d2c628c5026a955a3149b2b62af12e576fb43d9c286aa5c85565ac547420d8a3b9d2bd789da126f13b40ad2f6a7550e12f6a72d3b42f6aaa1c75e224df7774057e15abd2c20ad5ed4d43aa888a875517b535865a17ae92b63af118b0105eae48e3b866d55c6f31d2b0bb55e97)))
(batch 7 8 12 0xdef1324b70f13ecbf56a726b83dafc4757e62bc48ea5a6aae6623b4193714d58a1aea55ccb405e95d4aad96bec4c65a9aafd19a1dbc0979cba5e215aaaaf4c97d8fb6083a4f15bce44b992465ee80cd525ad85158a5686295b87a1d54c3ba42df0e2dc2b4c55ba5eea314adbfcec0a1d6535c3a1d5a14aad15a975ea7264bee2b4f)))
(branch 121
(branch 159
(batch 7 6 15 0x2dde31d32535057cd592d503b56e652b44f56e5494a4a95b1b648a92dc225865ba94ad78b5c55428d2a35d5b35648c92f5e2e3276f50b12dc4f5595552ebd098d7dee5da963a1ae5bc762ab90c9b29aa5c9ea6b866b8cd71ab2d186a5cde6a38c9bbd47aae682a10b95193d49415daf3bb7856b24bd282469aeaf49843d9d76fb)
(branch 155
(batch 7 7 12 0x5bbd43bbecb91da7aa3aa70bdb29aa036a9d5a5cb54bd9a8b7053ae54a6a9655ebc63a30cb776cc435d9219a5295ad73d56e5397a14ef5081235ab414d572eb0b115f9eb54bd142ed0a16acd51d5387ab8cd709aa35aa52ae45291aa1619012e48e8b94bbd48d2f44bbb56ec1)
(batch 8 8 16 0x355925cd7e77311292de7a0a79aa7af560a6208d14a9aa3b673baec529aa0793d94b1d98a9c15d4e972dd72176d502b48d9aa1d7611d454d25296246d7c1b5aa8aa1c9a95d4e3d5152d71d5bae686056582f522a2baac9ab15989eab953e1e770f0d59e85bbd4d796a321eaa79d8619765b94e29d726bd2eee1aa8eae4e39880d5234a553ae61ebb1aa0bdb2ae4d58ca8206acc41f56e6acf54eb987cee2b57)))
(branch 91
(branch 136
(batch 5 5 8 0x17eeb3a41539eb14276a574c75e25f829c892667a4bb1592f7)
(branch 142
(batch 7 7 14 0x2942beeb295154edaead098dad3b8aae4e905dddea6b581876b9b973153ad1a137a9a86b5c5414f299bbac286bb29ce9a9cfde20d76b4b88ad4d6b3ac3842c4b256a4c7550c99a9cfd7e2cb3f0a0d5d438a982bf17e8d25e76f5056bc4eb9baae18ac94c875cdc3ae6e9f95af14b43159299a983b936f1035a4dd6c90a556b56be0ad78b5677011e21e353097a7acf3b9f97e13b78a5b5346e62f7)
(batch 7 7 10 0x15b2b57ef518a5697e0b3ab67ef53dd366bbc4568a9ab5e29b82355a87b55ea08956bc5ae7489b2b44dc3c971ee3c61e56afce935e76ed09bb15d622ad72da9eb15e2748ad20d154dcaaafceb27256a6e977a8ad20def29)))
(branch 97
(batch 8 7 15 0x2fc971196bbdcc943c9b9aa142d774a7a54d1b4dcd57b9ea14a50bd4d787887c95e22fce935c548d564bdcf51eb0f0f5879ee6ba866aed1378a89ca5ca505297f77aaa7357273377aa1243cf5769d220c9b35def290a55c86bd7e6218b3750c15d2ec100b28db8b15439b85ecbfb8cde7f537a85fbc55f05fd5ea737052b5cc50d754936f14def73f7b82e4c526e2a60cdc988af573dc629aa52852cdd574c937136998ad4c6a84da95e21e2a56b826e9b52bc62a60d7e031d1ae18abf070cf52578a5a8ed3c06ba958a41dcde21727498af14b52e062bc67b535fcfc3163a6bcddef11)
(batch 7 8 14 0x4c4caad0cb5697e6bbc4c515a64898afdee0a59bab4f7325965d898b24bd2fdae4561eed092cfc4dcc59ea4ac92c5397d9ef110a7315f63ed0f7a82b4a762bec4e4ad4bbd4d794a361658ea2a9fb5d677881e2ad5fcc4f52f5eee105fa9dea315e20ad98afdeed51e27a93d00a75cd867ed77daf4e9354b7bc62232cbf06aafeaebb3c4f7056d14d5ab9eec917ad70f15f9766bc3dda87)))))))
(branch 125
(branch 155
(branch 121
(batch 7 6 12 0x1564dd4467866a94c133d360b17ab045e99a4db3ea36f4d44154e33ca73983bb34ad4dd7c14acd2f5fe6b8bd15d720b91dc834bbfc5f678c92f43fd7a7a8bd9ab3cc12caa553d2caf8f50b7a95ea9b608b908d5c9624dbd49aaf4848a52c48d7aa9d9f3b0ad6486497b254145eb054e0891ceee6bc2453c155608d5c962f50b17ac159f43)
(branch 115
(batch 6 6 12 0x60992af1565794ecd05f57b14ff15657833d06af1d65794a66aad422f4c109aa4b3d84a2ac919301538cf19a64a9d3624c1270580992a762d4c1d68ab2676a3)
(branch 85
(batch 7 7 11 0x236c27ac5414d5a6ba723d535235397196128e76ff11a14e5c9af8326ae30a50b9a7cfe6a0d7bdd6d3f9285569eb98ad4d7a27a9529cb906715d2a5c852a7f3d53d4ca9b8d9b1119a539127a9ae35d460cd53dde8614280b34bd71829ca16683252aeb225c652c9429d9a295826bc04336726bbd6a705)
(branch 103
(batch 7 6 11 0xbd2bc112c95e8c9669eaa705866ab93d515419922f50f404c909b8ace5fe053b364ac93d429dd6a79fe7ace452c060b53177b0ada7a8a1064d4ca79288d80bac0cd2356197abe0345060d7746abd0658bd60b43)
(batch 8 6 13 0x36b1446832cf40732ca967b152258a9299b3b05854ac564838e4a9ad6dae24a112a735ebf5b053b24d79ec5676bd2c20af284a7b0d4cc5649620af2958a14ec53e8892859ac90773acaf2258a1c4c518aaf6baf65f05054e2b3556822a82a9d3649d4d820a7a9c557220d012b59a0e324deb0f33428c7594a54e2acb9a936ad58888cf42b4a14051b1509b4be030564826b538aab4c9135454104699aa2a63a99050a59e85110465569d33507d56a3526a7057529d68aa8d7aff)))))
(branch 135
(branch 121
(batch 6 7 12 0x87294a704a9734d8ca4a53a62bd3d42e5ea17756a1d760cf7faf4a0a6af54c54f4b022aad5da1c9b33ece14a8715f98af51553846b3c5ea6a8aa9c3d515b3a1d7343115a69153fe62456873b)
(branch 161
(batch 7 7 13 0x196a52ba4dead7176539e216dacd9d9f2f4d4384ab6b90e42421e126ba63254d4cf0536cea7ae5319aaaa975e86b9c2934d4c96281cd0e070ab4a6875599f6735d4a2f4a50ad558a5276a7aac2aebb355eb5ccf0ab6ba5e2b0b)
(batch 8 8 13 0x3fc0899eb5c92b857a7a86b94f3d1775d982f57f87fa9d9f530cf4252535cf53feb6536e60ffa69d6bd06bc957a17ad7859ff5b3d5c62f40e7255393516da6c950ee10eb9abfc70bd429deacfa9cbc3fcf5b3824b09a9c2ce114ecf0ad5399e98bfc19f3554dfef54982f5fed729c7ab3d074b04d54b5309aaf4c9a9bfd299ea6229cff029eada9582e17a99229ca51f452b858a0aee12acc942c9eca55a4f54f5cc1874acd67b535ea4daf3b)))
(branch 157
(branch 121
(batch 6 8 10 0x29ab95ec64cf2162e45cbd59e8a8232b97ab3d2e9fd9c4555a14aff6099a5c8b98590b5eb5ce70b933e4a9894d3d63216267dbd67119b78b1296bf151830522a2973514db3c563222b679eaf5fea7)
(branch 107
(batch 7 7 11 0x294a70935f94f2505394b6182ca4b946413f49875a7f6d94b151982b24232c551a0ae1087558ae4c525080a95155591594d3c5bedb2f49c2c2b4a56097a4665e14ab902ba94c98aab5464c40899eaf54e56a4ea6ff)
(batch 8 8 14 0x13118a65a4c5b4b952d0c4544569f43115a7a4e1654dfead153335fe2ae0b0100a539d3686c94e60a8c817a64d353f57e3232662a308ab25019ed4dfea71058c8b9464a77f8b6ca4adc65154f525115465fea76480a565a4ea64655353bfc8a87fc54a543a7f0b568c90a553864a9ea6ff14e2fca7294af3fd9229cbf55c1603670c5829921099aaf46295ac94e50519f25858a580bdc314c95397e334cf2bcbd324c522a92a7aa72fce61d68d053bfd92cd2944aaf546e7)))
(branch 133
(branch 159
(batch 8 8 15 0x31421d8abb16d709fe5e82f6aa878aab417a70ab6aa98a5421d4a669ff010b94d8cf02aa3f40b169ee71dd5e18a5ed3d3117aff5d873d3d56830cd2ecbe679360b98085cb350510abd41b3c2b50157a4cab4b8b914abd334c50b99a9c2bf0296dac55da025e870bc41c57aab05e95671bbacf1556a4d0e17ec92b5ef430bd334be7f8ff21c43db55a3fc8780ab600ca475cab501528be870ad649de86a3043b366217a4705f50e2b770cd29a1d724542e411edf4357a5c2ad9b67568294b967a5c874dbcc7f819b4379abd2e5597ae3)
(branch 151
(batch 7 10 13 0x146a50e366972f32fc529e614b4339aec56d4a294cf399e2718bd7f85e97262a94bf33c5c9430cb7b52aed0f6709aaf4e6172cd80857ae44d5555cb350579880afcc549a5c628cf4c55b64972f70b93258a79857b259a24ac924ae156812e2fa4c7badb1456c6457c944b83da5e9ab90b99acc57a05bd8b43b6c14ff2e54ad7)
(batch 7 7 14 0x569aebd33c534bd35d4a14a6ba4abd49a0a6792964dbcbba9a172bd0b935d7b312da6690e558832b41e5d278a629507943ae4d75ea966a4a42952962db501829415342e4ad94ddc19a5caae721565ea9a94ab50e26a94af5ae5652964e1e2a17266cd408366973393270f150a566c159f4f)))
(branch 151
(branch 121
(batch 8 7 12 0x1825c94ef5404234ff2957614aff5158235d9a162cd305eb0517a5685ecd4a55ca0b2526a1ff35a581fea735d7a56cd453bd637310cfb6a9a17664d34c153814bb69b54ec17f9ae09529d62c133dea162c1534c95681054e5799f4b4d41c2af3fd5a5c8936b8794d54f4d297315ec644159e528bb2f97226c14a737ab3c930cd3d59e20abb33e7e87b385f24c7a92a80972cf4b856b241eac14fcae2b4c1334bd49abdae02f4a53269b6f84c942368a71c154f43)
(branch 161
(batch 7 6 13 0xa5649ae56c95294642954e4956d29c2ea53b16db2951592294735d859d87b6aeec97185f2daa7294b69298499a5b54ac9514a29aebb49c140cd5092a53b2545829eacf0d7b6849abc0caa529d9e73a29c701)
(branch 81
(batch 6 6 14 0x314b93fd0539c4158a07752a0a84b15311ff195e852b151a20ae315553bfd9ac905355b78b14f65c8c533592499fed714a295fead029d9b05649cf01)
(branch 113
(batch 6 6 11 0x334bb2b42ab3505ce333f53c15ae105a9bfd76bd24a15b54d0eeb4fc62b5e0a5d875a1d36036b34f70521c1ee0aff4c54ec9)
(branch 73
(batch 8 7 15 0xa2b142bca76289f8652fe4aa7d4dae1dcd75daf4528af294a695e52b5d8a8c835d4ac5464fa2fd9a2ec0bf3f57b5c54daebf5e8a132c952ed621b42f4a562a32d7334f51934553c1429e4a0af53c6d4f829ea065284a7b08a1a795e7ac16a6cf0bf4688ca561275875a02af628c529c98a4a8cb259ae71050a556b34bd5399639d762b7350a78caf5ae2eccb1dc5e95a54b5ca6a0a5e858b34bd17aadaaa9ea6ff)
(batch 8 8 13 0x15a5eb5c6b95ce717a438bf738bd39e62bb0c55355ef70c5262e7afa52a68cd534ad4c55570888c941e45135cc998aab355e86bd342b6a6b85353d9ce43d5410e3db269b0182a9c6697a202952e51a70901415367ab3c39d7e6b9ee0c17fa941f58a4147abfd4a669054d57ad70e12f5fead10552c054e414ff4c4415362b4bd294ff6b85cdc273a1cff0bd296da0c5709fe81aac154f3f5d8a529c4054e5cd8480a0a9b3d59e63))))))
(batch 8 8 13 0x2fd1103694a9292687568d713f3ad4e6bcd49e94ecd88818d76d73dc6b9ee49d3c3ac639fa9e0b531768282bebbabe86a9c15ee20b77080a6e0b532ee1017595f05a9a4d4ecf0ad5382f414b3f5ddea5e98d76d70a533cbd9a88d334ad4f49abd42ef359e91256af4c611aad304b10a2bd49a9ea6ff1193d5352629eddd4e6b833e0aa11265dab43d57667ae46089295d5e55b5e7ef3015ef382c96be334c53ac0ff64a9eef3d02fd2abd9acc45e9354e60b25a98bb3143fc8724a9eb257a6299aa70bb1c23859abf1761770557b1466a9ee693057cd50566bce7ee7))))))
(branch 113
(branch 141
(branch 121
(batch 6 6 10 0x8caaa878425aa7ac653d60d1c2c4a161858bd4bd4754e15a5ed449adae63371921054d9529acdd86b99764155f3f)
(batch 8 7 14 0x58d55ea3161280846aa4a1075a35426f828c188cdc4de2211a50cdcf71bc77062943593bcfcd78284de0a5ebc4f587ddc09b94ed5b5d555b7a8555935121e9b9558cb56024fd5b2b76d0bf9f9d629cc36bc64536034f0af14223854daca13bb0dd737828bd414c188cbc286aaab453c05266284cbd5091370161850b0cbf29c9b9eb094642fe3a8cc04f76a8f1029dd755315e27bcf6222028c9ec23a7aac57e5485f9f4c55788d1014651a7d1d6a150d4e9382d1c4154d8ca9e87897a9ebf20ac32f5ae9f856c3d05324bd3c456857d55aa142cd354f661c068f0b))
(branch 133
(branch 159
(batch 7 7 13 0x20a64a32082b257eeb0c92f51d78841aa60ac31e2f34042f586ffb39dc0af2ad9b01aaa6205ebc6622b602bf05091acdaa8cd7f859d9aff30e3254e62ab33d1c6484b4ea46992c36282bd9aa6957197f88ab0de68287faac535052fdaa55abe0297)
(branch 163
(batch 7 7 14 0x2aab9286aaab72d29acd3c4c52f5050abaa8285865fd340a1a2a124da6c6406d4bae4cd2fe9b556a8a6d55438e8eb3342add611aeb35ccd4b4f6bf19aaf82c0415ec16a9920b9a699b5535d56152bf0af82b5454b24ad0c98285c92b55668aab254156aacc095251af5d60cd35d567b2f5e725025e32b94b4ad2acbf6a864cb58a4b59a4b4c90a12b61e5fb546a992cd808c5788ab2fcb90759aa1d7b31)
(batch 8 8 15 0x56c3fe1e79d9d570bdb9b5c35eb72553c0cd23552c335c75abe0a3255a5154d6ac04648b5c3c5ebc46299ac96185ebc4c951835602569936735d7f3102b556f1a797e0f332512c32fd0f3ac6a84d61ebd30cb978a0a43d052ade6182d54160287b390510164a0b2f1870f20abf15a5e905a7aadae32505156618b99a9351385cb0cab0b9618b9559363f3c8d545435573354150f6719261972475353554d80a0b4f4b887956c11e715011ac39ab550580a2a74a5eaf43)))
(branch 135
(branch 161
(batch 7 7 12 0x30cf53ac25dea1d4304eb25deab16187acdc2e5ea6a8f598d1cd755c740a1b6afdd6424d73d52640421d01b3850db66eeb0991748db6ab3156183aea6f54251d0c97588761a8418d2a5eb5c7aa3557050ad8e856d0535475ea0875da8e53c251da682c4ab285865dbd4a70a721d7664972ad26abd9885ca1c173594d6aec32ce3548d56936bb043b54bd98a9e2af3)
(batch 8 8 16 0x2f46497b054f42e48d55bd4d501f5525e962eb82880c15197f9057a853bd417aa6c654eff3adab2f014f4d7f9ead58c8f51d67aa4d8b4705ec451d3d4354bd53c95d6316b612d5fbae020bd75a9c47505325d6a785b60aeb509d220a5ebadaeab26c0c55e85099c6f49447b6c1462c75d620aa12ae2ac39b8eb4d54d20a75850882a848eeb61cdc08754bad15618c36ac065e4d496a6a0d75dd6d3597c053d054b0daa0b6a85d6c38295b3ad153a57b377fd4c1734d6a9ea172d53d66223a7adb5554d48ea6aa3cc66ef3))
(batch 8 8 15 0x1aa8ab24a12a450825d066ba850161992554eb58c148aa0abd0f5588a16a88d8292935450a0a649eab120a0eb051323ab344d23506a908350abd862c450a64af2b52627af52829a8852653506d50ac67a139a0a048cac5721356bae4e988b345dd9a142aab34f5a393580a345891aad5589aa2a989d2ab26b194157b5b097508f560a621eb414c632f31866a854b0c2a586589934d11950d873f82892a0ac388896a0a6f22a3ad0182cdc2be324142c60b35464a70d78294256a642b542af9bd6dfe20af72ede72f))))
(branch 101
(branch 135
(batch 7 6 11 0x1625291ab916252c75ea12552bacf52c452c760acf02cbd60a67875c14cf1eb47092c15d67aa9e369489d9d6c52b42b5d6a184c5eaad9db841d6597aa32b133de293046c054a7a83bbd5625d8e11ea7094a8d162a15682b66ea7a7aa56bbfc1ea528ff3d68f4f1837a9d68299f378d8a5414a3841a959e33e0a8d88d067a392ee15cbd5010a92c63a22ab13e9056282b3157ad1ccf1729746bc686c3)
(branch 141
(batch 8 7 14 0x648637fd4c3257e7fa4c2db3c1ea64cbc1933156cde52bfea61ea192a5a7a0aff0ed3d505adcbd86d70af2fd86498c3378202648df053b6bec3ad8c91925895b53d5f61bfe6240414fafae71d80b246b8c33fc08d3b9cd875b809eb05528c9014b0161d3d4208d3b8caa5a1c142969f1d67bdc24e0a142569623b4c133d86ff8c833e9f539285fa4ccf12667c64f5a1862c7449c147a98ac315253942cf0a7a86aac75922b75323a67d0e0aa580d1c35c6199ec97687594ac3147aa9871d33c47686c935e0a33e2337)
(batch 7 8 12 0x6b95aed3245360a52c0452a6e64a02cf098a8449987056b8a533cc304b91b4d52db6023251956d0c56e028c864c648ed4e6e0f52b5e264cf456a5a82905a580d7b0d6d4b05afc0454cad78a9696cc4182d7a589899f4b13121d5a649bd471903acae49ac63222a930a149a94a36b91964cde76ff)))
(branch 107
(branch 133
(branch 128
(batch 6 7 12 0x324c32ac0b93aaac25556c9aaa0acd14f55a3a29a112ab8ed1d572e4ff968ab12d335566096e97bae0a2dcab87a944b53252a0a10fa1c6d92c5)
(batch 8 7 16 0xeb5ecd4ed254a5055d34bf2ed1576c3c55d2d55050926bf26ca57682ddd70f05dbb61e6496e5fd0c43ddac328ef38d8e12f4c3294f35c8759db473dc286a9d1d4b769eebf0aad1d920a0a96eb4307952d4dda7b85cd1de6ad14b4f55c9461879d2e5ea787097abf284a55c852cec2a692afdda294ed50c142ed92d4e5a3ceab4753d5629a9ad0e1e475550c925c83a9cb50f7fcc426d4a17ea1295d630c2ddd621e9b52d0c52d3cf38d9472955b50d4f06697aeba38eb5fa9f5355c143cd6e6497a3b4a9285861425eb0dfe3b4262b0d1d4b55ddaa10bb76992ad5584ba86bd051d432062a975ebcceb3fd7319))
(branch 141
(branch 97
(batch 7 7 14 0x18a993048e9fe10a3ac74ed174c52fd12a92f45eae44a9123b505bba8e2f41ff3d76a221b60a951fef5adaac3b83fcda994147d4a5ea0da3b9c49b13f42aa5da1b45d62a8429eadbd41eb5b78a5b317f8a7bd61e25b5b8280ff4fa98a7ddcef059283fe5a8ea7b470f12ae3b4f56c53c5358ab6cbe9656d4f9cc1602050c945b2aeef0551d0fa1874c04ed3cd054466ea5)
(batch 8 8 12 0x192c5384495c298a9eab10f7aa022ad0f404f553adc43dea92a029b16eff087bd4f7405567f876c3d014144067e7aa0aabb998c14eeb2960a43c474ed87a0af120a12576d4e1e9b892bb547414e6eb5b816f6f7ac7414eed75ab7530a0d4dda8ec2452c042031da385f9ea95284a722501a9c1557430c99fa32304a51ee8e7b88ccbc5e9934b5389fa8e82b0464880b267f734d880bc5055b898a0abd0639aa9414a6f60a6c4251164a0ab79b8a3c053d4c5191019fdcc4757215257b9cdd56f3))
(batch 7 9 12 0x5ec95da82a4c3d5e20b7ad927254dea72f26e2ff371e29bdcc16f016497a62d6d273b0a529ea625ebf7682a725789eaed25e8e92f9bc156e2bea99ea8ebb4a99eb0555d0c595194a5353487aa7ab73049a96eb98e8a0c542b5825c8a71e4975ec64829eb3715a78853af4c12e4ad8ccc6761254555a80a32c90ff3bb049ba32bd029e028abc54a4557ab997bcc4b835bd51914b471532f50e96c3)))
(branch 128
(branch 95
(batch 7 7 11 0x56e8e9b942aba9986eb14e439aa415560f729ee71d5b80cab7236e64fe0aab49862c7423b472dcf74d12f82d6c2658b3761c6ce70b72ace7a387396e9b336a63546aa8e73abccd49823acd758c51d6cdadadce7098a7f1d3356e73d3d4653d2f0515034d3365ee951d870b)
(branch 133
(batch 7 7 13 0x186f152d355919f35325050b9679933f04b5d6c5335920e9a6c3cf1528969e25c55a478e94d2b5aa3ad2f4fe0ab7096a0b3f79d5c4b5554159a8eaaf4706ab3c469aa52b0c5294d5681d55a2b54b878eadde2131a9b15ce30cb739e0b4f)
(branch 141
(batch 7 8 12 0x8d5b8a7a8e9bade3a9dd0ca38b2a0a8ea94c19b8a7a942bef7a1c16da74b0c25e98bc4d541586ff0a16a9ea82a3a5951d2dd05324caf319e6482b4a5648b79bdcc53d4a649ab435582ddd77314757dd619aeb5586691aeb67d0c46aa6a1d3e0a979fe3242848d5c982d54142aac133d31afc75e6a7)
(batch 8 7 14 0x564a547572cf092b255a82a3aa79d83bb3c1ea8e94b6f67cdc22a97a6ab28293775d1c35572f711a02b6bf155354b3b64882a94c9608469aac9414325598aa9a8e8c182cec829ab4b4ba9e86f3020acf2948d2dc2b63a82a6cc9a99354158737759652b48ca3a9aae43559e414d56096559e3aa706ab0ebe2b56e1eed5474b716f054d86798246c142ad831d53dac0975cb559e5b85091a64982d51830553cede6ff02dd360c553d4cb7829873719e234a75b95661d0dd70f))))
(branch 116
(batch 8 8 14 0x1191355ecdd1d75bfc738ad8aa4a66852bc63a0ea4696e1d420d771503ba0d9e618c312e3aae69f1d5281d63a8356bc686262bd234cd0f12e56e7385c9e2c354e7e0972de9ef13b6871d1532ad4376aec10eab2e66a07523686b95b9daad5fc2c858a7abec333d1d2b5ee0abadaf4ed33c7f857e6f1d444ff55a4c11a8ecdd5743539ce3ad0b1318eb9c2bf099b9eec35fc6c1feadc6d4e858bd05e972b798c2ced0eb5e9da85d4d7e474eb3fe6e053a2483b7a94f51257591d3ad6e05ca956e025adcb967a963af14dc2c4ed4e10ebf2de167abb6870f)
(branch 122
(branch 141
(batch 7 8 12 0x20a87a76b73dd4708d79814b5b3b9ef0507bc760a769e76d61cdc3de764a5055ba5e4c58627f4f50cb904cbad864996f373de3a0ab82d6e8ebf3fc8290f416b643d05a790f7f8a3c3c82cdc8e876c3d425baacff498a114a55942c1235052dde6a7)
(batch 8 8 16 0x5052e1ce0a5c82c60acf0c1828b7d45059da9cc304994a5b9dd82678cf464b72b48eae50619f1915ab703b96f6560a7e678cfa3a6c2dd196794747582a7b585959e2cb4b5454f199dbfe6ef33dc13b51d275b0b76783b68e50aac872dd7e18a932acb733d4f53050bb68ec314733d860addae6f050a55b9625cb3d36558143477696246a3aab0a176b0c3895ab75fd0dd610ebb0b1474ee4391acf11ab70c35295a5b8c32ac33d1a5ba957212f6b0b1b58b930cb14bb3cb58aadad4367add362d667ae4b7052d956d7f83eadd1d4d6d623b3128676c153cdde70f))
(batch 8 7 17 0x5ba9e869bbac2dde2829ce16f0539d4f1b3dc4156e6181733546b0cb7789ce141534f25cadc0b946cd5867096ef11055b986f7a1c2c2b505759e20336b6a1c167ec92b4a196e08370d0c6698657d868e2b6c350daaed53ce7061af42de9f4d9f8575c34330c4d54da1946b92627082157a9761a0e8e087b3c5576042d355570a9ea2898bb54d2e62b4356bc6160a6a6b314ede284c2c3c65e9d8e12de1664885a76f127685aaddaeb28e35417335a7a86bd85943768b3d0dd6c3878c314f8d8c355896a4aa6b850917b450ab76cc4a1ae68e145789734356c2deebf3fcf3))))))))))
(branch 74
(branch 159
(branch 121
(branch 113
(branch 75
(batch 7 6 14 0x22aad3491a07146a0ab52e58650d1f6a87ac4d0558a6caaa3e19ac92c62644c05baab252d89b0cd7ad9ec96851b26263d5154163f3b20afb0ad6484b5556a96d5e11589d55870b080a16c96681ed929b42e2a6aa0aab)
(batch 8 7 13 0x13d4cad464ac4bb338f5192a9334b91f682aecee2d4de9b082ac4ce931ae414b549a4e187052f4ff3b8d724e82a4c859df0e08fa6e8f3549c0ef5547cb70b37837a6c0e26baf4b6937d88fc2cfb2167d9dcd741abc2f5f62d4c96b90b2e67d8aab34b92f4f7274dcf737882b54c92f4eea30af82882c7cff3ed371fe3daa426eff33a366a1fe6bccc82c7c192676bbed360589b4ce2fb5c57a183343355f1faaab74785817df68fd54456837350e4eab))
(branch 107
(batch 8 6 13 0x2f4930349ac572b59215a9e877548f6c97f972a31355c935988cd80866a22a950ec21318ab84a9449351da92b855a1156496b4d0695a8693c913652c43ed5b8d9ee7a2aa5712582d2d4393aac222b55c9fe0a97fbb4f54169622b31109445c33d41556089ad5052d956878db0c5883d963052d414a6399926fb7f9023ed058d878a37250871a47b5a95658c14558f715043bfe2a84ab59225b311159ea5a82aac81111414b73710555a6f1b6183daac132b53d925a0c6d9a9b)
(branch 125
(branch 85
(batch 6 6 10 0x338bebb3342948d669933d08d4384d52e93af44e6aa92a22cd1c34db984292e8144536b90b91a4cd42ca393936069669762ee166d438239ac9b21d2ead)
(batch 8 7 13 0x3fcb905ea23655ca168310e2d4ce93056cdcee738b94383350554a1c5c95a58cdc9e10232a942daaad362a1bc792048d9aa22b91727fa0a7aac52e9b0a533d0e2224697ab910b4f57af124e46bfd0605f16d02384de2aacf7fa5c4459ae724d36af113788af26dce14a294ee514a5566cef113556835a350b26e2ab908d9aa36f513556846d05eaa6a7aff4382fbfcb38589b4a55c8be871de4ebb05967a7717a97127670ef557f856af57204d4aa449dc5756b24b915b56af66ea3))
(batch 7 8 13 0x7091a0f6cd88ad411a871dd76f108d3566aa699a2ae473dc57d3564a5a78ab2325ab1314d4d65b1f08d354939367faae6b3756c04097b2d86ceac87084dd9dfe099b3a6d27a2c4e8247c4d626d5157b6ac2ff9696d58430e36419762376d4b45ee8ab0ab2d54dc7e0a0ff61a5c18735a59d630e0aa326a2364b9fec32c60a1fec35aa6e6ef5))))
(branch 113
(branch 133
(batch 8 7 14 0x464c92d507265051923797a464c92d4bd415062f5f67703fe9b196a97a8281ff4d8ca0ad5378bd7d8a6c65052c2bd41abc1dc4d95e6f3aa0a3ace90772d97b1941506c3020b193db25d6126bd0c97d9e2126f15ed564e3c5054668e0f6cd0669eeaa82b5602bf0a6c64758eb19b01bdd54668cd46875d54e98f80ff66d9e9ab0a363267a39013c4fb0fbaad345cc564eab017b579f466a869b194160219a7b0cd8ca5aaa82cb2d5559a7580a8d05648751ed620356aaada9b192d9d275415861f680b34c33255697)
(branch 130
(batch 8 7 12 0x25aaf15e3dafc046c1d066729dfebb07db5d465386d146d73ad260a362a32b51f6bb1193d9193ec80a327d9ee9aa77fb243ed261f69b1ae75a4c4dbfc976487b5dac47d97612e3dd4d433edae4d8d729dd6232465f74d14e6baedfeab1065d8932aca741dd62bcab1ec7db15ae192a32ec2bcab338a32ad0619ca75dc65febd232136773dd921425a9bcaf075cddfe16a9b8f87fbad4277418419dd760ff3dd6c7faac0db1f41cff5aa6d1b6b8b5c1d1f3fc162ff6ba7254d929b2ad2ec3)
(branch 127
(branch 85
(batch 6 7 10 0x28eb3cec9ea6e25df628f3507d9ee9a42b25398cb34bd093d367ab2935a78536cf3b8c933aa82f6d7b0d6e6e019d06c966c668315)
(batch 8 7 13 0xbb0adabe325096a12f472ed1b3503aa763da8cc36698a2b44da3262a8c27b4d4db0c4daec26c2349ba6becf60d2669ec4695a9b31a9e2ac907b539524d8579d54d8c8632e2a6c65373e98a29a7b50829b4729ee719046d9d4f010a131632979db541767b25cfb35deab10774d83b8ceb528c3e91abb418de1f54e26a833d5150bb26e2ac9a084066a9b3ac07d31b2537539b86289b8aa02c97da6496a6a0fb419762ee6aaf28e322ed3711aa9851a3553aaa6afb1f61f6832ed5e3ecbb53c662abd))
(batch 1 6 1 0x119))))
(branch 133
(branch 128
(batch 6 7 10 0x2c2a517e51b2499b28b3bfc3fecf454ecc95a8ada86b0d14b0cee0b2d14f7d9565f99e6ad341557fd35f6055afd0a5184d9265599df745649aacd)
(branch 125
(branch 93
(batch 7 7 14 0x439cf6d06717d0e5780f27719e9ee952af40894cd54e7628ff294555fe89106438eead5ecb42f4ab738555fe52a642f94aab2f4ce2bd9e0ab17d4a6704f15c6717eaa53d6b8cabd2651811c67a9b9d3605f5e9625b19e559325697a1b46752a0c568ab0650ecb6b1368be15a6d19d4a17d7a9343c54aa841936e721c4190eab84a4f05)
(batch 7 7 12 0x124e73aabc0aa33a04aba68204a555ba49973b344b4cd5cb3c57840cd5d2222a32bd72444e921556bd08297a66a4d7e17a66afcff518cd55b2411957bfcb9668af28e2a828a355ce47f852b3c43af55e05291d06299fecf4d97e17a7095ebf2aaff49825ca512eff2baf4c93854620c8750c3350f3315599a5c2987f99a6b4b9065fa8d56ad))
(branch 116
(batch 6 8 10 0x119555410a1a35867399a2f4334cf2f5ff1989815ebb3ad06bd8fcd419b077398655c54585560836199aab9c8ab5688caee26ed)
(branch 131
(batch 7 7 13 0xbe9b0f149ce4325aa13196b552e7fb0c22649cb5e2057936752665a82a4dcebb096b24de4ba8c51986354bd28cc3455069c8889ab2d4554d5dae425b314d89b618b9518a32bd2613196a0a9b384c320aeb28d921aa5ebc45ec542068b054180c93558b712665af112650dd693c1576bf145499462ecbf26c59559aaa62079185768324d7b2d7885dac4c912641af62aad)
(batch 8 7 13 0x43936f117612d3abc50541d0c96b0c3565aa309aa1d766194621ce13dcf13fc35576e71027fb0cc94d832502558a7aab3350dcf050a33d85dd9ce728c1c367a6d1d4355bb43ace1aa935a785597b35a1bc4534bd619e20dec3558ab4d94d5cbdd7f19146051cb52e4b4d55fb242fe5aad7b8b92fdd60d52f506c50c94d8bd0bd93c552d49afc173670d52f58a83438ee454d55faede23544b6c2b28bb78cc408798a4cbb78ab5db13)))))
(branch 97
(batch 8 6 16 0x3fc759fe5d8832edcf0716d0bb46e0eff47dce1766487faecc921c6a9be0b0747dd68986a9fec90d53fd924dc4deec503dc4dda8d85ea0e0e41ceb46e0a41c062abf1351b54e1416b6c92adeebf20e20c05bcef4b9ca0cbb89a6f351139aa9a41d76a3cb5fe1fe96c4ceb12d8395673aee2246cff10e3bc4ddae917e8391f3fd06354873fd071078d9ff055d87f9dab500ee4bd6e6b137f9c276c65059cbd413655c45ee0c618c995a9929b13596aec8aaadfe0bd96bfc03d9dd6a50cd5feed384769727fbde2608755bb5071fe9bbd636142f526cff10e4daae0ad7)
(branch 85
(branch 125
(batch 8 7 16 0x28d530519ec6d64b34bd16564cec2159292a660bbccd0a51b240db5f42ab66b1917a465155d8295195daf427aa55dc544cdd2cd9aa76e70ad6683494a6717d766b873a4cd725cbb519060d7aacd4ada9eaa8afcf555a6c5666ff05fa9f355ea5a19a19c7953946c90cd1ecb17f81e48931af4cd21c7ba9b5c0c6ff54dae53aeca9866bfd539997a839e8bb7489dccd731766ba6e2f4c918cbb53d4e4b111195d835c54d7f3536c94468b9d4cff9a88d26e870106d2eee6a1c669a35c53e9aa1c065a10a53b24bb35d7b05)
(batch 6 6 9 0x26b011016b9d2ff05fb5d0182870d1d3b4063e20a74cddfeeb0a1b9e0a286ed74a227f8a0d6c54dda13753829fe636b8d728705356031b))
(branch 117
(branch 81
(batch 7 6 10 0x414bf3ec6b9f689a0e9ba4c415ea80b3c8285cc251141482cddf61475f977052e60e80b9c20b01a996539c5958aaf97b2d14d595555858b050e73259a0c9a6adac582d4e0e39c5720e6f1dc6297aa72edf6ff)
(branch 73
(batch 7 7 13 0x1057fc04f50ad3fd825e8196ce5320c7fcdc80b9d5e20a739ff331ff275dbec11ac58288d202c520dfe405ce046db5cec53ec0ce8d57d8a7d88d20cfb414d5a6bfd115dc1c11b05629f660817a337f99e2f51a2dbed07568cd39d0580a9c2dafb41e0a64883c14ed78a6ed71ea7da2313)
(batch 8 7 15 0x64aa4588c910ced5494732637331f673a9c20a73bec2a7057da3e5660f433fd0e538f6083c15cea7088911839f6f135457df6ff4398e66bb1ae1ae5d9c2637d89799a324bb82bec193254f5f7110a7a1c059e20b074dc83854e0f554f5f60c7079bccdfe20b010bb7da0e2ed35326866373a6c5da027d8bb26ca788c4c4063e838b97d899bed5e09b88bed0100668d57cddf705678bd08d465aa82aecc526c9eaaa1aa82d460eada6f337f81530583ccd7e83)))
(branch 141
(branch 93
(batch 8 7 16 0x6bc1409baaaa2afbec5b5e20a52387ea70a56ba1df7533180cd1a64878a9c2fad4c9219f6871ae11af511d4e7b06aa34c9238669b89bfc04dadb056bd55f62aafb35e672f1013ed0544d0ecf11313d7fc1c2d50543bd477a585ce9aafc1df641d7e93021c7b7fc4c635383fd4b5aa0a871edaeed0ee3d93641482c7c7fa0b071fe2a6b9bfd0943905088cf5122aa9ebfcdb534dbecc641418b05b6a7b070628af4693705b69119ebed26e7)
(batch 7 7 11 0xc94055582a9c568cd3154e5ebfc4399a0a964b35053fc2be0b0153853bfd5acf1c217ecd43b9c5556d829c2155a9a4c19d9231526a709eb14c999b5dfe222cd19305678e1334b573888bec3edea5aa020a9b154f3d64864aaad53ed5aff16a64cee269b))
(branch 125
(branch 103
(batch 7 6 14 0x4b9051554060b53a598c2b5ea155a9a97397fa2313079318633fc3354d3756ccc0bbaa6ff4457256cd4c6414e720a7fa35115784ba22669ce46ae41ceb946a22af15e4bab5054da0c26d9280815e8d5a992a73342355e5abd4bd409117895a106809dca719d330e1464d21dc6746ab5fe930f154d0e73888a1d72899febb)
(branch 115
(batch 7 7 14 0x2bcb92958a514ff82cb40c651a6c26d468107b51bfd4e3344994666d157ec90ff2e57a1027fccc19a8940a4cb926a82c055e8306343a9e4d8a9926af26ca5a284f453af6afa1d3199ae6630afa233d4c56d5550799a0c224c6a3088d554f20b6d0b997e233d62a4dfe11196b1572bb)
(branch 127
(branch 93
(batch 7 7 12 0x14a2fa0ca754c536ee14a4da0f335ccce5187d0809e51a3ea6c5eeaaafaa6a50793eaf41e54a675398c0b13694b6705b19d4b531985297b5b09e99d4b535ad062f6a9ae68399c54d7333d445f59cc68705293667838be16536b14bd2c4a90a9a0c795299dae20c5f04496d8a17d6731a94b50be0da711dac50e93)
(batch 8 7 15 0xb660a4c14f96a7aa51c24cad54d6295a1655b555529c2a698d8258ccc998464657097a839825a91aad4982258a93046d4eaabd41862a4e02af080a5c1f50152992c12b4608791ed924699c64ad4c63344f58a1e54a5899a0e19e9957ad70c15a97a46ab4a698a66c0526a703cd353d24d8a569721bc7720c6baaa1dcd7498aec5088cb58a0c6d755666b9528771ec27aa7214232a7a6964f6b51c231ab40af6566a9a62a0b0120aa96481a52ead3257aa3))
(batch 6 7 10 0x1e2c9053a8d92070afdaf25060a9dc2f5406a61255f8d7b697ae178a4c55435eaa9328d7a4cc6b9e25c98c35d72a3709015544054e0cea70ced71aeaf49818edad75dd4e0b2f))))
(branch 137
(branch 103
(batch 6 6 9 0xad2ca9d8f64d976e904bbfd363fd761aa3566b194de72f50ad4da5a9b992f7232161469ab194b4b59a99301)
(batch 8 8 16 0xc92ec5f9e2ed1ee7a8648bf5dbb457d7ef76a9ae808444bebb2fcf735de2931ae1c2b93d8bd324d62b4c535d2616ae135476b24bd538a70c9538ed4b5ae5b0c9314be6f062b24bd35856b247b6b87b53a5e761aac51aa7aa7b391ab0114a5891a6aab4628630499eb15013554e96b25360aacb53daf84dd7c26d0699a099c4d5aa5e85891c15ab1354669b0c5a0aa6830b14d98a2c5725496de22f4b15a8ad0d55ca0cc50f5b398a9b4682ca35114f59287056a1d6a0879ebb5524b58ad706aa82a9bc462ad4ed18a7a9da03f3696c164b67b6aa350e15357c86f14c821de2c54648d5ea9d76ff))
(batch 5 7 9 0x10e31ae5cf07414f51518384d5e2a52f5416b83160a9e96196adb0773849b5ebeff))))))))))
(branch 59
(branch 121
(branch 107
(batch 6 6 11 0x44dda52b0c52b0452dfe66a5cbd17a4cdfea5b245055a5cbc414aaf669413fd8238d7afb0adcbd8614a4bb0cc15894657875abd7b05)
(branch 113
(batch 7 8 13 0x99aa60a8db0ca3146bd33449e1ebb15e61857af4c97d820d52c315ebd3369a890a2cdd2f8ca869394349d3726f2d848ada872f061cdd2d5095787cd42b71350a1e5dd04fb0bba0ac5ea5eb040c14dcdd432bc50d730b6a9053d4af588abc7c3de0a1ef053fd373310599cdd8623eaf04da17574de5ac33259a97)
(branch 125
(batch 8 7 11 0xaf5e9922bcf560a9c2b54e30460a9e4e2cf2f85a3e4d4a5105bba9eb67313350d2f39a4e14ac92c4bd56bc426acf5792dbb8a78788ca034d07353d6c06382c654f4b9787a94f5b4f555998bd1314f57a2baa69e47b60a9ca699a60abe4eff052a35762edce579052b22860a9eb04adabe7f95e39af45deb6bb53c6c065234e67fab52625ab1101399fead46d36070d94f282b04294cf649595050560a6cbd5384d54a14abd84a5a66ab54737)
(branch 122
(batch 8 7 16 0x56d1f44cff0af6199e0ff53d6d1f50d2e56c33cc39ba5e99983670c39bcc4adace89d0caba8aaeab71f9ac644d6262040af899775ba5a868fcd63218261d2d1b3ae6ea109bd96969a8d59e92f3ad4305cd0e5e7fa6c9a8f74b678a1a3ed546d770f10f5d98218252942c329c4dac66e26b5b8f89bb0ccf2ec33c6099eb1294e69ba1c146185ca6cc344d2d136af4b9761aa89d6c514d5ad89bb5c7c6a9fe3567a898b156d9c132794d82c499204b69b61cdd8341)
(batch 7 7 14 0x8d9ad753d1d6504f14654667814c63758d6792bd2ebd06acd44b9ae3278ab43554657b341454dcbc52a9d0b6486095f45052d1f3db9e6b5d0af286273d23f4d1426481b66ac173857d2d2e03694d4abb46a9c28d92514518f2c952826ea1a6e127fb252e15f453fd9ead6a83fe5ac92859a235273fceb4de0b01)))))
(branch 133
(branch 93
(batch 8 7 15 0xc30eb098cb5e2c912d75972e7073cb60e749f6a55358a7516a3c5625293120f1b425ce871f63c4fb5ab3c1d614375a62f143c7d8a294cf2b602126875f83ad13a5cb496cc54383a9ad50d741ce9758a520e2873541dd698b15131437594ae97882ba94cf0cf57a1214b092bd2739d149890744d3196bc5f6bd0a1c1dd693a1212f64bad7e659ae1438399e50e9a29aa533d0739d15f705041a85ae35dd6899d210f8dc946ba8673ba441b2d4a14f5fc6473ba51335e62ed)
(branch 87
(batch 8 8 16 0x17aa317a20ac383936c50bd7894230d2ee319a62bec8c9053545e862c65d6838c5529f65d43878a9492b84719f683c1474bb43c63ed537855e0acb2e5130f15eba59e08d709866a9bc3ac6d6a99a8712540b3cbdaaa0c769f67594a44c8338cded71023eccb0fb41c1e72670eb5e99e2327d9e2bd3843ae32d52e899b8489b54a33785e9aa70841af4cf7dd551912d5e9ab137f87f9d2fb1f6f1528bf1bc973ac75a1ca576ab44147fa0aeb9a9054c8204c35acd505678c3186a1c1ccf6a81ccff66a0cc31f682a8d4b01)
(branch 81
(batch 8 7 14 0x17e5cb54e71024253252b347f9022a9723fc814465a3ac7da945f3caf44c52e52a0e415c67d86930c7699a719e28904cb35ab310f17699aeb5f83c54a7520a790ff4ca0a4d628eb4c4295e2c53fc47d2f50dd67fb8d7ac90972fdaa14b2d25a64b3498a9ad53a8a29fe1f6ff62cb4d54c85fbacc382c0444de282a322c305839f7390d23ad0725ac92fcfb5e8bd17a70b241857a70bec0f5e27d9e54a38470a94de2f470996839bc50cf13fdc25e94afb0f170afd26ad)
(branch 95
(batch 7 6 13 0x202c308fd05273790e5ea0c13c555aa4c2b52641986809db4d18619276b0d06202d52f480ad4ed1e40aaad7090e5ebc527310a97182f64ee34c5061a499385267b0709daa93d8571c2a941bac1aaf7415926b9da8087097b1320ce34bcf697)
(batch 8 8 15 0x192b51056b9924c61eb10ff70a62839e276ab43850554a9496876a64c91c67b5a8c95692d3254a415624cc265da35d624bd333dcc487a0aa526641507076584652d41a0239d9a87ae40e6c9809d2ad67a6c38e0a50852902cd2f45e9e52d1d652c2471c1482ce506098a65fe25af73b50eb514a839c7056b8cb354e313141dfe9b6487faa43ad4d97a86abb8ca53a602c3058b8cf607fad4a57da0c355727d9d29b0bd2b4b9418b94dc4d9e2e4ad0b582b2456972cf1da8299ea56584252d7fa0438505629c6315fec920e8ca2739099a872d7b9d214b96cc5da82b5c5c9fe71aae74c058697)))))
(branch 115
(batch 8 7 14 0x26e2675bfc75c144dc1c60946fb08fbacf7898839fec3628a3083a9d7b09053d4d37928a73fd8b117db245c8a1aa6a775c3c2042e6267da366a0a929dd67dcd41d7354bd872d62833d37356a860bfc14ec1aea5aeb28c3ad077fb0e0b011014463e83a0a26b014150f41e860a7a1c16a6043baca59a92782a231f0a7cb58aa0a0b07998494e6c11094164a80bac8394a47d2f7581423f3154a67d4c4c57a628eb82cbca1c1ce62964f457d9433ed0730c50e0f05082bed827689ebed4a83c2636bb)
(branch 103
(branch 93
(batch 6 6 14 0xe9a99aa63a1a3f6775c3d1b1437ac1d13026d45758e72fb3a0e50deafb0e983a1e8993344df711)
(branch 125
(batch 7 7 14 0x3244daa61829b7ac3c57d5a2c4ad7a91b66cd42ef3553a0e5dc419362269b2bece83d4c113b3cd56a608879e57a93a584d5271326e9e0c17a89b96a6b539b92d3d54d4d666ff0e144e4a20c935e85ac3cc966c446095e2bcce17a933fc9b6484ddfe932bc46a6e022aaaf08d57a94ff26c2bdfe46a850705)
(batch 8 8 15 0x1db0f32456874bfc6095e1ff4b50ce956bd6320bdd4cb98fbd61e0af46ded4b8099335193111ea0b3d2e26ff41e328285a9733347c3d4ff2e626970f55ca0a9b41825d2d4dd4b9a8d54b636ff41602c3029daa5cc3dea21f43809fe12f7ac3d011eb059b90144626eb107789fe263373d4899135abfc7ac1d5a41cff41889bfd0722711648a72bcff25c99a86c91ea7fa0e838280ad97a6dea136f53ae0b4314b7fc4e1ecb)))
(branch 97
(branch 93
(batch 5 6 7 0x3ae5e3564f090e941c1d0123e1c675a0d5f8389b0a16bd2e3705)
(branch 128
(batch 7 6 10 0x46c9ba96898c54d51326a359d737508ada971331489a36a6b5632204995a93313762bad131d6a352c5aa6d92ff02f74d62a6d077f87fd6c136ffadcbc83d0c1435b555feacccdc61ff270a6aab077fccc71d0c968af71cddd63acaf15f839aeff132234bf1bd522d9427b0afc1cd77fa963705)
(batch 8 7 13 0x1eaff07aa843d6269729f1b7fa0f190f58d8379431b83825d362dd6c9babd072ab1b71c147a91905ecddd28cabdfe768ff888e31d6a1c1c75c9c7abfe0a1d7072b675884d6ceb9b8127354b696e989883cb666ff0af9989bbfc71c1dd68fc16aa8326223e93a5ee3082b2e6e71ccc6a99671c4dee18b2f0a930633051c64ce0aa1a6f07759074dd2f04dd6ceb9ba4ee301373782b155571ccc2a5c676c4dfec9032ea62a6a7ccd1396c45ee7a913425da07aa5a9b83ccc098bb4ff2d4d697137f8ada86e382826662ff445070929829b5aa0e52c14a12fe36d7)))
(branch 127
(branch 81
(batch 7 6 14 0x4ce7a8c84da0b534b4bd83b8c5358a5559a35d2656884b3484c159202034d2a9a46184b34a7a02c518a1c2cd314aeaf5289688ccb55b654bc97b257afb0d79697a64824e6abd7d8bd52c6a87b26d926597b5398896b24f51eae12f60f13155b38aaa972f0e956a024b58a0c6c510962b8d93539b8bd404154bd62b264eeb)
(branch 87
(batch 6 7 9 0x232829f6e3153659c64b9377599c2b6e36ac0415df67584dbee662944ca6e26ad1c6658316a6a52f444b8df620e9bccdd683)
(batch 8 7 15 0x24c0f2c149cbd1b0e12958a7accc16b3d41592e31539ba5e0a99d6c564cddc60c6d78d85894b0f324ed2a6ad8981ea52c576b91a339e58241a94b5052995136b91a5aac4236fb7088db84c1295ea7696aad49b2c56a1e2a501182c92364d99d0f105648ce03360a94c94da1e7301ee0ac9304ad31ccc608cd314c12f61e334b53055a30602937d8973eccb3346ac04294b1609da6a8fb66ab4659414d5830f0ed4db24bd89826ebd879e4879f6871f69b9523558215387cd4f2931073ed7a8087dd358b33758a120ab109ba6c99a6f053e9f666b2426eeb3061e64af5c6a7)))
(batch 8 7 13 0x294648652b4bd5f95eeb1f6768f73ed926bb2c06ad0e1eeb84a02054eb673449d6bd7d8424a57dd4c14afba198d33065d0cd72fcfb318e6eb82aec43cbb3eceb05b75c157a2330143c5dbadaa10554976eb304539365d9d70164b8c06753a6df6758eb5d8cb119659f6c91d6bb16775c066642505404414f164a026bbecbb5187b9f675af4cd09b324c5a684daa4a32ecbd759eb05719ec7a866c944de126baf4305ae7a8f59ba8b053c5f6324d708cb260afb7b90f2aa82bed011f6bb8d87db043d6b70510f7ab55c615243d5ac935418ac97daf47d826ea6fb43cd78281e35b87b5dda6aaedd693)))))))
(branch 169
(branch 133
(branch 131
(batch 8 8 14 0x16256bc4fb24e6bc1470c9441892d2c5895ae117ad7499d6bf33c3c4fb8a95535e0a33c87928a5bec6794acb17a272aaa4acf266a5a1c3354a6f7d8ed060399e46f82b5c3ee4a74a0c5e95abf49abc998e617ba7a1d0671823e87398ad78b859697070ad4c5aa99219333828aaadb154151a2fcb51f682b5c5d6aa82ce42fe0b01a683864b4b1925f9cf1b1ceaf041b3c6f57992fb66878d54649e2830ea43a5c4c5aa92d2c4552539bed5a9b1920eb2b8f6bf3c5c2115649bd9e454cd325ce17f01314c982882b245f8a1b3ce741abc9e39d7aa3)
(branch 113
(batch 7 6 13 0x674d97e51956c921c21d56579febd03ed06af2ad7a1aefb3fd013dd3426cd5809f6c1041abcab43857af4ff93c5410eab87825abf82c041aec9558ab28caf8297b25a390f5564eeb05597f016a882905aa95701649414b561555018985acb5055890125a7f9d682a02c90b9326027da3eab09b21eaa5cac47697)
(branch 125
(branch 77
(batch 6 7 8 0xcf19ebb454338b65dddc5599e2acaab3ce6971053698a5790533d76e7082d3ce6d70b92ed9e5594d183254c5ae4f)
(batch 8 8 14 0xa7b5ce6af0cf21ca51ce9e14a733855a6ba5c2e4c12f69e384a53fd5a17733eab4f35c52ab51f57a0c5a8d75887319d4a1ee733fd5a35ce11834f3dd7e53cbf35d5e93067a2b4f418fe4994f7f8a7abc58cc4415061d840a0c3b5ea2453d5e7f8a7abcad41b3c15a732394f1063284199c652b65a84d9c76a5438609cc44926bd29444a0daebb04c48ebb8f82bd4a4b819331c3aaabdc259b352030512e66972267552ed5f15a78334da57976931ed7e25a89454294a77706f2950e14b2d4247939a5c43ce6d73dd5aab))
(branch 128
(batch 7 7 14 0x25aa543b3c4b50e93aac970b3a1ccf5dc4c47c974159e6a992558ce3a68e0c57599f2d73864a5c8712ecf15ad523ea3992ab1aa62b9ca69d70513a6c0675dc155629536d704dcc4b96a9d696875d160a2ad9a2aaeb12d334a344dd6c9354f6bf)
(branch 137
(batch 7 7 14 0x17a73b140c596a2a87789dabb33c2b852ae5ce3d99ea30f174ab46495a21c93b984395af1324789be2a67878b24455e2e121ccf4bb2c3841ab2d5dbc50e3fc648ad324ed9d9bc8733d2e325ce9b0a0c564a98864a4f153b53116198cb5e225a76cc438662ad7b8a321dd6bf0418f6ed5d9d61dabf3fd26d7)
(batch 8 7 14 0x17e559932720a55d1c19cbb739e287873bb4cfa1853d4aab22af165ba44d83390e98a0c989927394a439c29b0a557a8de23249725acf25b312b425b316495aed65857af4294af558ab39d3665bb5d31f10f2adda055afcf220d762ac2ed055069e4da0c37a4d4aed09b558ab3984daad265fbae4a02acf679a692e2d4a52bc14157a964aab4b506ed8f80795faadda831da7fa4c7b9fe20c534991ed6a9b0bb418e6ab25c2ed06bf24ddb2d19274d5662d7))))))
(branch 125
(branch 130
(branch 128
(batch 6 6 12 0x739768725c9326ccf07373a9c29ac933d4e2ce8729d7629c9b60bfc5a94e60b5c1ff4d4d824dae9b29d820a73fd374d28a7fcb576a5052cb54d6b9d6ab)
(batch 8 7 15 0x29cc657af473aed390631ec934d97a52a0e7184d926eb17e6b9ee53a0e7b64838dd6873fd763adcf6d01fcc6b1758b160829cc649b054a83821d4a67c7d76053936a524e6ec12ecf79cbd49b9567197e182931eca50bf225c2849cc87538a53ad360c149bd4e305e9e4a5498eb7185ea4ce72f6b867a1c18293295ae1124da1e132f5da0e304eb738cf9cc94398d73ac305c29bb686b9ec93a78eb738bb26d33044b9d7649a0eaf29dfe2bdc609b60cbd0716d648abacbac55c24325365fb864b55))
(branch 115
(batch 7 7 13 0xbd20e334c549abccf23699866c544f60e98a2a60a9ccf498eb45419a6383a628aa9ccf4d906c913196823e9b3387fa9f2d4f582c5889d6029ebeff9ea9e9acce2a1127598e12bb26a324bb2fcc18a8eb08d20536439d735628cf2965b01)
(branch 136
(branch 85
(batch 6 6 14 0x70af414d0e3397aa510f298e6970976680c9539ec97208c92cb367a4d5d253d1faa887c7e4b4d0cd2e4af9a93715018daf3b9ea4aeb)
(batch 8 7 14 0x1c6d714a224a59e9d68aa4ac902f513252fd2d399c6176bd7582f52587afc3264a6697aa7071d6e6a17ae31ce4ad73dcbc0a92950e4c8f73d04b98e672d62841d555e6582967acd052cf5aec52f40827b1cc8926c2d4f63694a7d2a67ac95382257a14f4f65a33a0d4ad701ccb246cf58a5de2aa75dbfc306daa6a4a9e833abc66ce4a705b628cf0f18ad7019cb32d6baedfe06d33a136d19a294cd9d9c2a6c9426cce5f94e3981654e73528539b4892950f3d6488732414a75cf66a848c11e48964a9ca5abc838e63d8a7318ced70836baed7a93))
(branch 127
(branch 93
(batch 6 7 9 0x1d69ea5b0f03d477354b59f1345460853e9b2d4f48dbd54a3157ad7019d366321e2a0653150e7329a9e91b7a8c18a98d4a13d8d98d7aa7)
(batch 8 7 13 0x162528a549bd40979998d4ac514ac909bab4e60ad31cd4e14188741c3388399d6a83498c120e4b982ad2c449bd52d4db3c26e8399cd75286f294e11c28322a83a355a10f355a89b9bc8d35d62cb1826b9622c4673061e18c304cf3199c3c9cd5a294e1669921e4c926c64ad4b1039ab54a58992c18a8424f6c9294294c939864d3480a94c131a6c0ec579e8c7076293d2b46b95a2d8d72b4c6935ea9c24c9b7a8678a53850739b2c70a4c9b33870883b3d1a7326e1bc52ece83a1c7646a4c135469bd9e9b568679269ccdc9bccce103aab4cd7094a5ec1d06af))
(batch 6 7 12 0x24a0165367b92a9d925687b06353a6e1f2f0ad0c18795a9b20caf7ab3c49429cb71335c538cf305eb0f9da4c9b829d93259d8539cc2b59e496a2237775d54d8fcd61eab)))))
(branch 113
(branch 130
(batch 7 9 17 0x21cc32ac970ab61d344bc835d92e186975a82d58a9b32c19caf62a02eb9b8d77abfc26cbb2adae849ea4b442526ae85ea4cab30eda29cc3a8cdc6ba4aaa98b354e42a2bb0bb55a25394397d4b56d61d0dd62daa1bacff4269a0c561bacab18696c052f0f1af1f1d67f87fb155e80c54759513156d2f5fe3ac1ee8354a1c23506af057db58a15eeb31a5c25e023ca6d8707)
(batch 8 6 16 0x1010a6b14a6c9e2a8484cc1d132c43167a49d3d8ab26821fc832c4d51553149b8ab244d5d626cc58acec75af66e064b16e33744d4d9686b93d314a6a0d153050ebb04cbd535609d68a93d2c4cea6a6c1d7374f515535869713d64860b54c94550e3ad15305324f69a454eb5ea9e1eff20e7581768729c4394f879ebfc1f54e62bdc7bc7c7fa0e51a0c0a731bfd373764862b2462d349ea5a89a3e9bb0c3dd9218ac97fced2e12d4f4f6c35f8f13fc29e4a2f67aeb1e27faec3fd8a0c697619629b87c446ba1e0bdb174775c3e4a3566e8fa2aab))
(branch 141
(branch 131
(batch 7 6 13 0x64a6c18c7329d963d9863d415acb9ebc4e749838596f53143167ac90e17aad49eb9d36ff0e75397e11b3935d960a9aa9bc3257e3791a2fd521928794d425e8e75aa1caf619330c57fd347fa02b6a353705)
(branch 107
(batch 7 6 14 0x8994e7b10e318decb03dbd40c67f3c942a52f5fe10f318a51ecfeff7683d61e633fe0abb0609765ac14c93180bb4c94af19889ea961e63039a64f1989bc31b25fe3da6c1e61e43d0e3797e0549bddac9037c150f3f9e437ad4bf4db0c7a8eb14d37a6ddaad80ce7b3ae7a98bb6128083d65a7309b31a947b0a198e8eeb09b3ae4a80d360a26a31eb7bb69a82c7e22ab)
(batch 8 7 15 0xf587843d865dbd60b1f53d110f53a55675887bd5013fc50deb0543d1c16c674c4eb62876cc4cf74b9c829fe3fd9e414ff75905ad8ab2b44c4a555b2476c4deecb101758b8c15ea738ab30cf544d3115b61c05eebf10573864957053b4cf0ed3ae0b253fd96026c7b9eb250f62bfd093dc67bb62616a5ebfc3b4e77f956bb0ab33ddb0f26a76ab5d20f17f9da55ab50504d54af1415fe23f0555aec44dd6adc3dea03c5aa9b89bfc286eba6c1446aae02a7)))
(branch 137
(branch 127
(batch 8 6 14 0x97076b5e96839ec3554e314e1195070cfa5a0c314c9336026ba9cf6a326e9a9c21da969ec9341dae518ed16270bc55a0ed454b633a9c2a59e83a8d92cb07392f2d6199e354cf5789a9c2b59c82358ae717262982d54b4cf8080de7919e7a96b144062a6283ccf4d5318d533a9c29e62ed648ed3c52d0b1235965a98267821a1c671bd92324cf4b96467ba55a39c9710e4b9d2cf56c7a97515ac18aa9e1e9b1151ea8a8b5324f14d9154d5062caf120e5b674380f64752e632d4f405ad865b313fbb41db3196a0dae04316d0f0f1e2d53254ebb)
(batch 7 8 12 0x794db3e1ef5053c3dea2a253bd46b97ef749ceceb01ab019dcc515518969aa67a2a1ab3133c40c566b0113249993074d829d8b0175b9c326623a5866b9ce21ea721e5db3c4db0dea2fde213135d867b0c967b2deeed1ae12d619eccb7b8f70b7a7b5573a6ccb839d711))
(branch 117
(batch 8 6 14 0xce9321cbf305921ec8729d760bf29d435dd445f94ec17ac141825da1c67cdc21d563d9860e62baacc376afc1cd56678bf304bb82a9deb0f1359bbfc6795673811d9eff2ace79b82acc64dd8618655a364f055f85598a5f9822ae4f050c182bfd4f0104dcce3794e93073538ce37aae0a2ec9b07ac1686ab09da86bf4393676876aed566301be6e9b29e0a5e9da9387b5c8789ec3d86146c91e33300fe6351b2d9250851af4e13262b377f829c9393851b258a31602ff029a4e6e99850b050e4b97e57b0e0a1cca310139a9c20aa72be6628e3fc14a79b94c20b013266e9b50dcf07)
(batch 7 8 13 0x809ee83820b073d97d5754d80bdeb64044148fc0556f712eff0f541501a89eeaac1d06087adc45ae2029735c324977f8ff82c1d360cea506094b354194f0120a2029ba79aeff5dccc648c99d81ecc3b0a9ac91ae14661956d728683adbd60a2ac76a0a4f5931f8882ede29b85dd6e0af51e25a993317f9373c4b6a9aaac160ecb)))))))
(branch 49
(branch 121
(branch 125
(batch 8 6 14 0x9b59c7fa668fa860c1b3a6e5e9726a4db9c0b141536f560cdc3d4ffb38a584a5a8d85353d52bfce30fec117e4e73aec60a66aaa362aa8d9c6c197882b066ed70b96b8bd4ba4e9b86bbfcb914b97a5d378486bced4b96a8c0f539b3d6a235764541e3319aa2abd19e277154c57a5288aaf4a556d744656a5ed342ee864cc5ecedfe324bd71dd4f24dcff0f65e9774d092cbd2750d76a51675be769ba96a1a5e1249cf509dd7d2f50ce7b39cc59c7ad2c7acccf63d519a095d414bd5365eff24e1eb2799a5ea1b8c133412c5eb376085ecc47fa627acce36a7)
(branch 113
(batch 7 7 13 0x20a8720d52c332423586b50bb2d96a4d9067b2bc0f587a1d76324b525e9da666f266830b17ac3c7a8cf374d82db54a0a02b520d5ec112721d7655c47d3d9db5c339af674d878a0a8cd9c9b2ed5f15030613435d8f68da9c212ad2d4a7234304f74b666c323ed51093d582b14d8d60d79da66a730cf697)
(branch 107
(batch 6 6 12 0x226a1bc42b4b92bde227aff15757e7af13d68216aff968c1494f582cec9d93126260cedfea1a6c064cc53db9a6e7610592a029b29e8f1b082a6ca39d909415d737)
(batch 8 7 14 0x167a5b3d0e3fd2f13192354c98ca5b1f12f370cf28c97898d5419762371f152286c16788dc3d763056a870a1a3e24abd022bccf20b1f6a9fe97052a664bb3d83374dbd44d5558084da322d675a2a8d1aaad9a9355289db569b018f86096b4b1d6a3135465469714b296cf4b873bad5e83282464f139e760cf73cd541a1a6e2610975a0c6b0f589a129b06aa6d2e2fa8e6eb903c54a535aa64c7c57a12e75d8c927a46b3d6a11a6494a9b33cb503ca6d92974dd5a192d51ce39c976ad0d376089b4dd4b2824ba1e2669ea6e6ec121e6aaedeaa7))))
(branch 137
(branch 127
(batch 8 8 13 0x14a0cfb2cdc2e4c5b2d2eaa1529b25ca364cb539053dde96aba0f3d0739f75faa861b5d0f14afb08d3055a16ad7406a226cd52f4adaadee6e136cf1cf0f2b50108d2d6cebb8b525d8339a5cd415a64b2d1a7d9ea29daa73864bb41bc97518e165d5c32546d50c951b9e620fb56af4c90c94066e4b898ab50143cc935eca73d5e2b3b0f735d464989b3d52e136c5538136c532cb909bafcceea6708cceeceaf0af62997578a856d2d1b4ce0e10f46cd4749732d1f687bd42be325cc544554a70ab58341)
(batch 7 7 12 0xa77d89bbee2a2968dc3cc92373d83b9c8ca6e7a97221e56bd4f76781ef5f64cc42b5eacf768fb11b3d8eb3dcfb5f8a746cf762b250f26ea18b92056a6aa970173cd47595e0bd9bbed9e61852d8b073eceb0a5a6f3d7db3c4de7ac36487b9f6cf9c9af11192078b2d933143cd77685fb54fb0f59b9aae113d78832ca76497ef7769f7310abc3cd7788f176c552607953b24356024062aa343dcf3b))
(branch 141
(batch 8 7 16 0x39cab0f53a68e0ed74c3d05739478081daeb55d1d2f39c21f7751d4b439cec3105a39cecf8fa6c648759eb0f0cf5368705a3b2c50d9e26aa5a8682a7abb73898d7deefb28697a7627b0f0af75c168ee31059d8bb4148f8ed4168eaba19fe1da969eb474150f61b5c4b53d5d9861ceafd0d470afb0ccfa1a669b16150e8e67a4c2caacac34773ae6af829ff071f626c70a0acb2bd821f6e16781c282cdcf79da5ecb262fbb987aa6c82a031f2227fb5c39cffaa8ffa68f53fd31afbed079990f4dc5553775c1478a6e28f4d4de0b3b7182033d6bd1c73a8f074bd5f0cf2bd96719ae3b505405363fcdd877b)
(branch 125
(branch 115
(batch 7 6 12 0x1465ddfcbf4bc2cf35445d666955405115c875c15119b8bad5507545ff3313d7f85ea8e12183052d4b9808c14244c65e83bfc51ae5774b115648ab99cec20f41565729aa0a28aeb42484b243ae6a82c0482c1ecf43)
(branch 103
(batch 6 6 11 0x6095b372eceb1374bd4e83d2c3c65e1367acdd2f82d0c3dece26b67193252ef3d88abe9b8c9272f53ae0a0a7bbcf555126a8cddfe105aad9e5f33)
(branch 127
(batch 7 10 17 0x16729c0ad404c9a6a96a7b387957c6b975051e1cf2d752d01b3d34eb9ea633b41c051c669b3bb38296c12ee8307064c1ea24c50784a8ee629a55d9dc727053c669a75a6205d98355bbdcd4a17b4d12eb394f5535c5ecc54629dc72f029ecac1a591541d4618255dadc737064a9eee8a826d828aa9eaa988aaa9e0e0f5b2d454129a5055f8aa0f554c6f733)
(batch 7 6 12 0x3ae7b330d73de7a92857e2b3d334c51c74db3cec539ae29cd743d0e518d72ece30e3aa9aeeb9786ba1f3b4dd56bd0a29cd4d3aece8787ac3d0924e87d747ad444669b6755851c64aab5d09212ad43e5ee104966ec9404d73aece718649c7674390106bac5d6e34de5e534809926be3d5705))))
(branch 113
(batch 7 7 14 0x21f0115693828f6b96a5e0e27a27a8faf69a9bbde771103263f3b4cdee2771f8a9474bc2da8797e3dd62b2578de4b897a1a6ec383c142ecaba084dc1c12d4dd352f57aa84059255d544168f3722a55d06f62122cec98ad0453ace32515046a9c871aa64dbecf4db9833abcde0164ce57aeecf4d3ad56304c54bc6453864b05578a95e2bcab758abc545e9922bcabb29aaebbdcde76ff)
(branch 117
(batch 8 8 13 0x30d96ff43c444ff93851d5e830ab5f9970f0ff6597f2761d9c4be12809ce0c53868e97c250161c7c39c9ea5aff18a73c15470711943d960bd39e3e6b2fccb2ceff2127fcdd473b20255498aab47838a8c15111cea3851d7ee70b941b0e2307b3857d55ff330739da6acbd3b84841556d751cc34bce73561e32d01414d79387a846592875fa02559af0528e25d9e2bb2f7889719ce935d566ac3ce7b3857b545656d62b9e0f43)
(batch 8 9 14 0x1054d6022d66b851d9f3735d1f41aac3d60a4ddaea38a1a6f0580a6dee035d2ef51aeed4dcddfe20d053fc35e5a64a0a20a96a5dfe9ba6e0e2630113155bfc564ff82a225f855e7aaaa8eff4c5ce51ce73fd1178c1d77331192ce6bcddfe0ff8aa0a7aa7b37878495ef0538443d4e6b85d9aeffb390ee6414c91ae9b8b52acc998a32ff47d4619e4984568e6733d56454cf7894e2ac1566767bd60b0fa1a0ecb)))))))
(branch 179
(branch 29
(branch 121
(branch 87
(batch 7 6 13 0x875da9c37839d6d4b53956f50bb9385e9aab94193673c4c14e939d88aaeca793a6617b5b334112bd9397715126c1a0867a1d6210ebb24c5147949b3e5e20c732332f73bec30e9a6697a2333b49d130ce9390f410872dcbe2a1f6671bc6aa1d82e30ab52c4cd57419389da8315295f61c6fb3c65ed7)
(branch 96
(batch 7 7 12 0x38cb961a1c44ce343aec82b5c1ccf227afb1c67daf4b5414f53d864aec1626d7f8f56a9ec7f974266fb39a0417a653d8813c87d9cceb739563221ef50ff3dbedc2a706d4388ca6ed52d5c64f4439264c962b57a89eb24f54ddae0de9bbd60a9b)
(batch 7 7 15 0x4f47f972759367a9ae4cd1f5497a5aaac43cf67d9563ed7aa70ff2a4f6cf071a1d524d8fb5062685aec42d564ed4d4d82e536ab3399e518bd1ea1cccf294eb5e992550d74c5929b07aa32ed534aa4d9ed4e1c24d97a9eae443d366738c7689929576649c24f57aa702b62a9b649725e89b2ae165ab5eea7913604dae4e343b0c1edf6a74282e5367d95a71a1c39a5e93a9d76324bd1ed4709)))
(branch 97
(batch 8 7 13 0x17f0504b68e974de128083ae6ae715671c151199c7c64a0aa39c6080cb6a3050e996d1c1d72da3976e799825cf5405aa71c168707020d9e9721dd61d682a1dc70f20e0ab93a0a6f41dc6ff1da1aaed0875cc066a0d796c1e221466795f377fc4c6b888a0aa9172b51d66099ea120276aad0e1573111143bad0110f075f829682e9192529ab010ab80cb5050bf35e4ea3bb4de38d1f41c28f2d83af41ce6b011199aba43a4d755bb52f0b)
(branch 113
(branch 133
(batch 6 6 9 0xa1b2433883a6d924392ecb24e6b90118280b5d2675858bad3b4b85ebad013ed0ebf0a6a232da3a9e3ae4e0fb6ba4f150ceeb1925ca5cf2ab)
(batch 8 7 14 0x3d82a4c53dcf59258bec1d6c94e455b5df70544c2ed0e5060e1194b5564655e7da1c809924d5197d864a6d56a7062bed418a89b3ed82d79d8bd2ac2bd565ec544d816d325ed6d3b49b0426cceeb9b85569b5b11553cec0f6c15395e5db549d9aabd276ad880a831557aae4eff0eb4262226eeb21e192a72ee122f73757d6dfe4163e15f053fe0f47062af5f60af2ecc13adf6bd2765da22519f6c97f8af0af8aa4c871ecfb0a72ecaf7dd34202aa95e5dbed0eeb828466b675bfd05405ab2f))
(branch 137
(batch 8 8 17 0xfb1f676a1c172fb19296bc41bc9721d5aed658649f67897c2e56a789f6875dc2c8585dc2c10711096d55070b4ed2e5dae456cddf626ab92ee026a8ad355ea176d576b3c1bc15a7f41dae4399f4b6583066a969f6870fb9ab3c21e0e08783cb6829ad2d7616a8799c3390ead216c912d2c4d543aec64a5a43d2d326969d8f59bb3d360cfa5a1c67b2c4999e9b0f13ed0ebb5782b4be3da0ed72bccf51bfc05ecd572837d935498b94d833c4399eebb59264da0d5e1355e9723f0d59da6b0132546e7)
(branch 161
(batch 7 6 12 0x4bc355569783d60a9365c3c21eabaf99e0c943a1e7328e5e19f0119e97cdc9daae0afb19f071ae17af1093568b9515095dbed0e20c969063c4833ed0eb93ac1d30741a1e9b02957243a0df64d4a5748b929602976783a5366b99e671966ba5c78a1c4389acce9efb55c2c20b0153876ba6160ab75c150942c14e55c15d701053b0509a2b25f60b95da1741514b6c160ee7)
(branch 153
(batch 7 7 15 0x2630125a0d55397e871ecab82a22eb13d53e228281ed2ecf15a9c86bcf53588a5a8a9014e60aab3c6760f53db84bd3c65e2229abace153d3b1414d53b8ca22b908357cddcefb0f5828f12eceba382e5063dbac9328cfb73c1c4c57e839d6808831413ed558aa5a80a5c39d2d43aec1bd5a96a6d7223283bac51d5983cc5e20ed989d7191da65ba44c65aa0b5c0a52e62b75a7bec415d6669ae7dc05570b)
(batch 8 7 13 0x47cab1013fd9e55d2d2f01927b53d2d377f8e13246ba4cff97bec20ee7202ab1077fa0c405ce405573b7592651c4160e5352d3557233a1c41cb94383d90eeb1d69ba3a9e17a76a1e4ebf0873ad7e12d535728719c439d6bf8f843bae4eab043d973174a325f8878087faec7fd2c5d97f2783a4e1624ec929c3fe4eab07f649414d53b8fa0ee71ff2f22a7f93b4550e29a93bfd3b5388a92585a0b278390b11953bfe5e73a4df773)))))))
(branch 121
(branch 113
(batch 7 7 11 0x21305282f5046aee0a147090cebb3dd342ad7a12750daeab0bd49956a708d53aecf228693bec5b05059a8735e664cd4393aad5f1504f59258b5c874d837a6c93bed5e0d5236329b3ed260b6875d812f7d9cd369321d4ec1)
(branch 107
(batch 7 7 14 0x1c33d049e82ab57c547899255bac9b9fe78cc449d338aa6e85864b361282d54305361064dbc53788a162be0aa504ce4f151415353d93a866955844aad06495318584166ec12ad0b4d84c53d93aacf6286ab619e41ad463d98713)
(batch 8 8 13 0xeb578f64399e61a0c2955a08d60a1e2a9b99a42daa9b06ac14ab3fd0f21e1830f8f9fe55a1c1e4a533cc1378cf374d86721c43c7fad50e9b18251cde260e689ad40d693126409e583372ec75b54ab53bd41ea82aecab43849d566709393a6673899927275e976af8a849abcab3fc5595e1438aaed0eb9a6850c5320d5e874dd9e0935eabc4986b26c2be4e938a90e24d9ef119f3724e324bd12f57b3c93c568a33e6e731c27aaad4e0b17aa6c73abcbb13649873a4ce60ae9e526f59ba9d82fb)))
(branch 113
(branch 133
(batch 6 6 11 0xc319228f076197a5fa4cd720a648ce414c92c5ae9b096c1d92a39aaa30ff35ceb33a4e0d79da8715286eb4b4f2ab02a506eb6199619b2d49d5687)
(batch 8 7 16 0x23eeb3dd0707a9d74387a3e83c141ecd5559e27d855bdc454eb43bed923d4f73ae0b3b0ab9b93d0b14d97a0af7599c6f55875af4ab49cdd0705ebed5e2ab355355727ad833c54578ceeb03ae32675590e5183799cc921cd52ad376b0ab5684daad9279115558f251b5c4f5194381eccf1955aee7608d4dc545da0ed508cced5e51af626ff0bf2adee83a1e465137f9073acff82b0c15e7590e3daf5f61eab13254d0a38cc54578a32bdf60bb57c5632bd7f88cbfdaa0bb57c54f53ec5d8c92edf6aad345d8176fb58a6d0e4998657bae0b2f))
(branch 137
(branch 127
(batch 7 7 15 0x3250f24c3066abb30ca31960bb33d062b391461925d86aaecbdb299f2d12d5d94649bd60e0d54b57256a6c0c583d955f96a6a60aec0663daecad968c960b2d0e07aaee83074d49a9ea83ce55e0f15293285cb5356bd2c0cecb33d2624d461fcf70ce931066495acf4dcdc4d9960cf5aa4c3799e9b1acfb5684b59ecb64896a2a4b56a64896bd51a875d9460f11ee5b4b28daf3b)
(batch 7 7 13 0x1932d7bc44ed19607b6a9730f284bb7a9f60b97da0cc988b3c5d9465c9e20a364a83272ec67ccf170b0334bd5ca8e1683888cddf614653a6efb30d923ae1ee71f6768c911a649e2ed19653b85260decb2ec872e4d78587b9eb3744432536ed1f70b678f56a9cf3b))
(branch 97
(batch 7 6 12 0x2ae16e93d50f3fc7b9d6147859ee837490543deb1f11f82a12859fe42cf73fd9287b2c0ab7bc2e620ab82c9dd687afc20d7e829fe5043fe82a2c9d2d106535454b5ee7f9d34785826daabf39e660872edd705096ae5070ba1c1c7b80f296cc5db0b13185bdd562972d41dfed7)
(branch 133
(branch 81
(batch 5 7 7 0x7d8bf84b2420c7b3ad7e7db9c554c9668b90b95e9d6f13fe5b07)
(batch 8 7 15 0xeb309728717ae98f8294d54b50eb983876a5b312e5aebb0d52e4e73d8debf32c0ed989d747749965352d3b5276baac12d3edce7f26c20ea5419097d9ae875d8fb1ce439f70f10674d1c585da7db5d57432321475c99a76cc4eb32ce9115aabec76898bb52d3caaa7db5d560e93ed568741c3a5574733c3c60ec9096c9531769f6d74d883898b3de233d726ba0c0f1989ae5ca0cfb96a1c759ae7daad77330cd325f63a4871ce74c1c4bdfefb5d8bb3ec2edf67310770bc426d553390e52aac3b66283bfd96156fb1c2a19f6e7055c65c24dbdc2665ebc4d570c1d7e93))
(branch 125
(batch 8 8 13 0x232eb0bd448f675c44136ab24c55c9592064c66b73328c4255a15b3d3d6d617b253ca4dc232455993454dcd782cec324bb3ace60c13ae4ac91456497705498849aea324cf72f05dd7705a18ad27a3cc4505998aa9e3354163e1367ac1424c9b99c4482a0e6e09eb2667119d955105aaccd0f137432ee5ecf057c9c5555f2f2733b2ec9da5e93a0f734981fcf6d724ceb2aa9ec1d152ed46ff05ea8caf9b8ab2e66621251cbd3b14653cdcff649432e5091414d63f452125ccbc75bfd76e7)
(batch 7 7 15 0xd533e0b0713d4142ae0a56992939d83d60a9dccd9e3d4ab24c499e255c161e032a6d7633bd4a335dfe3c50583b2c0d751cf555926ed4461e26e938494728e9b84db3e86f514e10f7aa9d9e419ae5f9572782826c87a1c3c519273710ed797896a6657c160e2131f1465f825ad599a86bb266bf82c1dce04d556e924d0665cdc51c1dfeeb))))))))
(branch 113
(batch 8 8 15 0x3dd0743c156c97b9e33b0eb7889ea6ec1535ee43e0f472b675a3626eeb3dd1f9d98683c143ee9e9d8a0a6b15534a2aaa15efba6d6c92cee4e22af1ab86497a10541b0cc92f6ab3983820a5ed564aeb1d6f141e8f0b0a6aae4e11559676a6c9c498de558f74721c51d561574749d0e5f8c90543cfba794f43e260b52c60a9b0de8aaaca317a55abc499561aa5ea0a932ad5e4ecaeeb9b9474cc99bec414bd519373783bfc415ae2128ca7b4755d27aa9475d892d1d33212939277d9af4d44a3e47cab9ae7949e2a21d1915d8ca7b475555b24e8ca3e6f06aa6e3e93a0c4f4f5a39414d5478fa4f0f3ed82f3)
(branch 121
(batch 8 9 16 0x52d9e75abcc305053587c7d0e4ed417ba6c8da1e558cf30451d5b5c8bb2ad4e0a560a1d1b2ad370f8f83054f3b06ad5e829dc7e26f51525a842e4b4747c51e4e8fa163b23e5490b47c7687558fe5391b42cab21620aaaa831f88a7b5b3991b1414163e7aa7a93aad133d85b2ac7b5183db84089a0d6e3e99884a1727a58a0c968eab088cf55657bc50614188a0b1f155a38ab888a3c960b1b3fc4c5254f636f14db5c2a68228cab24c3c526558e6a79388a9ea7fddc4f5cf5f49e660937aa4a6bd6c29e32929774d5165e17cd710b57a0c93033d5ef149a9e96fb)
(branch 97
(batch 7 7 12 0x3dc42e4e7ba1e216873de9ecb14f768a7bfdce938c57bc4c42d137691915f89a8f317b9ce49d4775afc041abeab0b3ae4e43e3646d0b2cb315568e44e7a2b6a7c15553fca7b9c3feab4799c1c1eaab26dfe8381db315faacff10707858f73fe2629f0541d0f09ed0505adaac1ed055597eaa8ff87a6e36d7)
(branch 137
(batch 8 7 17 0xc94d9768abb426ef53ddc23ddda9313b43d377a9ee7d89bb2c2b66e5dbd5da19a9ebed0732622cf13775833e6a88abca37d849afca709bbadf683a8d9287b9c8c9f6093a0e8374abca32d57a5f94f738a7a4efb3dd920cf2f506af03acae73a0d7aa32ed722fcbb788bf2edda1074f41ca31465dae428cf798a0ebf6ac2c839351ae455353ed827f19caf5d87ba6ecf2bc17eaebb0ce19f377d996ad49819e1ee10ce78a943c54a7d0875d99e8d0873c54a70ab419d5ac917620ebb78992d50cf568875d992ed4d9070f6d720eaf39d46ff)
(branch 81
(batch 7 7 10 0x97bed070a53260f0b1f683855bedaeff11f41e163adf625e9bbed0764b9c42d7e7d8fb33c5599f0b2167db9d061d6ff56878d54a3a6685bfc85b3c85b9e0e1d7056babc28e97c7ce7758ab39c35e5e39e6eeb7d80f6c95f9071f32c73bee163fe0f09)
(branch 153
(batch 7 7 15 0x3dce70f5829fe3fdae1db3114b4c54f41b5e16ab41c8894d26c835659e192cf9795d2ad4d7f83fd56d733c0d739a25564199e53b2442ccf70a4cf220acf0af9b9ae83bfc35d07a7c2eaa33c579565ca0dcefb0cf8288899f5f4bcd77d86bc45057b90583841c1c7b9ae20e0f4f85b2c464d7a7867ae4e77d9e247e0a7a84d5cefb055d3df6d77f89eb9c8a9aa78c2d051553ece6a5bfe0ebb)
(batch 8 7 13 0x1118fd1ce70f73b547558aba1d470eb5eba4d715b439d60f2ed415aeab06bbb5562ab4775abe3e1e2eb01e5daaacc556d75f84154a876588283c662bda3a9ebb32c24e8739e8aa3abe0f0b087a8eeb32d4e0ed4ee367b99e7a9fecb9b90f3fe9e0bba79e27fcbc559ff2746c19f3d88888bfccfaa84db24bd384cf2bc7abfcf3370a764976e77d85eba4a3862c166e7f9ceeb2ecbf42c1eb05979da1ee8c9eb053b67620b377582773733a9452ab4bb7f876c9c3b64e7bc9417687a7c6616cb0ff1fe794164e7b92753d2f73beee693))))))))))))
(branch 94
(branch 92
(branch 75
(branch 125
(batch 8 7 13 0x9fbcc70a163850b085d967e386a6ff4a442ea68790711aa8438f68328d8a03e9246170ab4d743d4b2d0679ce1e5691142c734cc99c6450c73859c2ad2a70f558428f2ff0f243c2d4627699d9d4b0f2a30445536150cca56cfde619e859b442c63aaa144fd4385911319526513f2a6167399f4f04b15c5d858c634ab4b095a42d3f21463a19531941cd47984ecf2ad35c15b3f79a366a2a6ff628a6cfcf38c82067e8315339c3cd7059627612aca60d6ab44bce1715)
(batch 8 7 15 0x96b5c51e120a9cf6230f15320d359bbfdd247daeeb3dc4d5d607978afc35e6a8ed0dd225b0f00bb433b865175473541bc4ad35e3e03e90a832b57ef135cff8cc2c419ae26a7712d4fde2830839f8851e242a94ef1d858f613d9fbdc42d3f7fa0c27e5785826b31456766b7fab54642c4a5358795b0975c4c4750f4cd864b50f1414b68e87c4484862a874796b9c52d0654e6e51e5aff75857a0c3de328e9e214a8335e5ac323aa0a3296819486e73ba8e170711170a3285a2a3189ea631d4d4a1adf1922250d4b8e9d6084baecf4b56c84d0e6a7745442d0635cfe26f3))
(branch 81
(batch 8 7 12 0x10b0ff17d567bb8c78c4c7f87fa171338de2ad14a44ca3cc54d96a2a08cc56270b2adfe831ce12d78a0c92b9e17070ca3d83ac2c3a9ec9e216791d55afb20e758629e4859eebf2f8465ce85bec7d94a4fe2a75bfc17f0b39dd678883bad0b7fd1d063ec3ad567d8575fc2cf10eb7da32076319e62aff56877216216f1899c6ff424f70749cf4185c1e3a26b313ad3d10b98a2a9e9eef122b1907b78a2a9fb8c8ca2a9fa1222a7b53bede685)
(branch 82
(batch 6 7 8 0x7320c47506f316e16e8379b9cfb1fe79863384a97d8feab152c307fb5c70933548e6fb0299d46d85a0d5687)
(branch 70
(batch 8 7 13 0x79adc2250785888a25077d883bfd0b39dd63cd6e5fa0c7d90711144bec225f68f8ee8cbcd5e38d6e7b28e0eaf720ef143d0ec30ad9a93f4d5fe70a224fdce2a7131f626b0973a0e8893741cfb7fa0dd61f6ff1f6879edc6033e6afb10f9aa22eb27a0c87887a0511899f67b79a9c1154d4ea4195b0b3dc22337ada7e2ab1535bfc12733c5489418f6f371885b8c50cff9aa229ebadd22233f3ac5790b1521688a244dc38dd6a7cd44dd43aac549f0f00bdd36aa6793c54339ec8927bcc7fab5f6ab)
(batch 6 6 10 0x799f6e18c89ba7ea9d541e6a60f3537dc3c3ee82f388c944c5e65583dc4ce341d0b1d03caadfe232832ade607b578f2f3445f715)))))
(branch 98
(branch 81
(branch 125
(batch 7 7 14 0x3c9cd4e2347b43b244250a14f3f14a4ba7e75ab4f238885649374fd134181ae6e53937708e6eb0de57c1c4194e8707331a5c5f46bfc7083ba4c215c275929849ec1dd26a51e292a0a87648438ef053fc24f052fa4aa529d772f15e0ae2fa4c7b05f1c526af20e7e1927b14a057b0a9592990551e54a7fa12933b93f3fc49ab52e1ec286792654a770eead0611e4ee0e13fcf33f20f2d2faed0f0b)
(branch 127
(batch 7 7 12 0x26f151373ccc592e329c27e837194f19053d943a8a62fa341fc6f9b8ee2994f53758bb998a5a5a5f85c1c8aa0e8593d4b5075d9314550b41841e9646a1c8520c4290f31648418d6a7a0e56cb4262ad35cec5552d9fc2d2e4c49fa2b3b4d63313)
(batch 7 8 12 0x20d131190f19db24ad27f1d8991371bdc475c675c1414f37759760429d57eeb0a19e576f161c1c10ef14144b5e3130439de5b07a59c61d683a34850b095e0e71cfc1c47978a4c758f138c656487bc4ce938e3a7b0f72fa4a4c926775f8499dc358ee56873648f7126772fd6c78c4d2e0e34655e9894a25a3ca94e13bbc4438ae043dedc74759d27278c93c4e356c21e3f433bbad070b)))
(branch 75
(batch 8 8 13 0x23283899aeff10623af73c483899ec12641cddfe077619070939e3e6b854c7faa6891d91d3bb0c2bcbe53a4e0e2b6c315e93126a782852e0ee742626eb03fe3b072fcd76186ba0e774fd261ae3bb0c0f13dcef391fed761883cfc6b97e773a5265fad8619dc4c5e2e91fed70a19867775c7d060c3789d61fe83a4ea63b02f9067561cfe270b073a9ce6015cfa99538eaff2ce9fc2c53a0a216812a452e5ea744e5225a82cbe6e424264f2457fb5c54c54e6aa58adaa73d84bfd2f53c3d260a8d4e6e89a669fbfc3a8103559f9d6161033f73abd06fb)
(branch 83
(batch 8 8 15 0x11f73c151315e43a67070e73c5d28ca0e11143887789358ccfe26ff09ec4e52499439a8851e44cd76e7838439262dc936ac3e12029d0d7649c1e0a27a469270f13f47527077fbac738384f201e8765d3c9dc6539a94439533182b90f5339bfc06d9fa0e877f87922a75a64e6e75d8f6455134640991e67a9ba96a6999d64cd539fbfd0605b3c992324f615ea656a1e3b18c32ac26ba3256cfc548f215543cd7a9a14ae2bd1aff0d708182a12105b0995ae6d2b67e20a7952cbd26fb)
(branch 82
(batch 8 7 13 0x448859ce8989abc7320a7390b789056b8e71fc87838859ce730209e5259780f25d929dc6539a1df627aa9bfc54dfe649537d89f99616871ec42cad2fbc626bb1053fd131371be0e73a26af44b0c7f8bb0c33bc6c15ef12fc2ceb838c90798395af189839a247906543c4c264899681965e773397c4dcca1ff132989ba24beaf7da4c35cbb7f88fc2461bfd057586b85de975305bd4de33f5dbfceb898ff040aed0e6b9ce5bc4c515d6102bb78c7e164f41e6a6d719d270679f82ea1eee0ce3c9ddaf0b13f7f9534fe8ae726e0392d8ab45125a2c9cd785899d9c8973abdf683)
(branch 76
(batch 7 7 12 0xeb08742dd61154c50ee335dfe21c20ce31e50e20d262a68339bfdf6bb0fb3ad05438831ec7da0e82a1cd720aeb5daa45d9c62629ba0ae37f9056b9374250575807d42a0dc649bfceb89adc7fa0e5f9060ee3ec1ce320c5b555839c60ac3)
(branch 73
(branch 84
(batch 6 7 11 0x1130ef0f10b57987072ebc430d0b8c97675820ebb2e97c7720de26bbfc2ec2ecee448e2eb838af20dc70500833f41cbeff3ad0e6b90b4442f95a41cfc82bac51617070839fa0ec927e44b5d5efb)
(branch 87
(batch 8 7 13 0x11313f8c9274fe26f1020e8e6bb8d3775c144964e0b0cfe2282a05ae1c55a1ae56c566e1ae084995af2d44d6c64a6e6b82fb5c35d03259fc165e1c48328a08371d567f2735e16fb15b8c92f041d9eb7277d8b3c553f22a9fade263acad9d6e344c3382b91a894bd5afb9bbfc42df624afb648811f424a817d9b57e1c2890fb2f99d1a0eb3edfe71a24de23ae323a2edfe85c4c0fb53829f7253c896a8b0b1e48d0515e30b569ae8eafc3383acfd5375882cfd537183b7d9bce307)
(batch 6 7 9 0x216236e17dafc216fb5f9fe0877fa16fb20d768911338dfe1fe21616b72167fc1ce37890b5f8e1097bad0e83819dff3f8aaedf671)))
(batch 0 2 0 0x0)))))))
(branch 86
(branch 125
(branch 138
(batch 7 7 12 0x53c4cd749c14553c9ce65592ec10449cc8d93abc20dc64b9566bcfc596324684fd4f5506353ac2690a34ed3f34c6407d318c54e2c28ccfd3341a369a584b0d36a606352d849da7e58c649da7e0d35326f454fec29ea366aff15e7f8a324d454ce4ea182675593a6affb0ca410e0f28755a949325c176a543926578834bd4c7602babce2931468992697226499468712e57a0e7f0b)
(branch 146
(batch 5 6 8 0x42a3613b60a155642d129328c44867a4ca728cc61e697a249794aa310a9d9e693708c92ae1709)
(branch 154
(batch 7 6 13 0x1a52e49c4cc654bfc2ec834c926034cfd06ff44d2e1565da1c43a8c41a5c7724d4b0b19e75a340f246bfef218c8d10689c2dd225c859a49312e990a324e16c998c24e12360e2e19f810649abdfe39a359e3cc1526d2bd262ef4b56d06ff034b84ff53aad2f19)
(batch 7 7 12 0x10689d3d4b8cbfcf342c4992e25e7fd2d3b8cb84949fe27eff4c61625285a4c7fa35c216585aa7314a56d1537f825d46ff97a52e1564eb55046b3e52978a325c419824b93f89a0e93859370af3852f3f7983aa5c4eecb194dd2f13b4994641a6ee110689c2c4193d5555e33c895dd4dff451260973a9e454d674fec3094180ee4ba6e3b30a4c832828921dc2a5))))
(branch 131
(batch 7 7 12 0x849c31b0d5759c71d041c7576cf0e1418aaa7e935384188d20e2699bc5760aaacb1d75d2d5317733519c6ff052a1de21064391a3bbc5765f92e13f41bc4418f11ac839fabc2bc7d07d308e2e17895374afc295e277498937188ab25193c4aa94a98cb5470b)
(branch 113
(batch 6 7 11 0x2ad0f055bae3a06b5b90e57843cc5263b15f3f85bc478bdc9b854aecab87885a8cab29c2629e9e57655c3c2dcaf7585191a694753f55cde2aff)
(batch 8 9 15 0x891b49f8d54bb8478abd26126f13dd470b1ee758f700bba5eaae13ecfde21454b6c27d7ba4c9f946eb85c4c24c97558bb3b889bb442dd689cd52584885aadee27abb0e142e66ab7fb5c7f81fc8389bfe1e1264394b137880aaa0e66a9c75359bbfdd62ec932fca297e8307749c4c49841aec7ba4e26f18591304bc75354ec41aee2616541c75d6ff276f709fa0dfe5f8529267778c2d460792254f0926646d3353a321071d4d66eff12e43a6a24c8d28cbe0a343c7c3b41c2d56e90609d7094992e7f84254e49a7e4ba1556f3))))
(branch 116
(branch 83
(batch 8 6 15 0x5ac45071c675ca42d5c62355606346d95537d8a9aaafb14aaa91aeb14aab418e36bbfc2ace37f8e314b899d6ff1fefb41d14294f25a81ce86892955614a8c9febb89bb414aab6b8719d68335c235c68d8d799aadfe156d784889c451911989b9df639c14b1b9ea2671a32ff13d7d9ce42a33095dcd42ed35295f643c4dd2faaa1efb156f78891376c9441d023e8759c6ff4251341d3239cff04fd076b9b8a1bc4ff678f6eb0ff738f2bb1fee3054e1f3d41dd61073acf30f3c48d71a4ca19feab428899ceff3c4226b750e1eeb24c1e5d6a1aad4a236759c6ff13771bdc7fc4e6b1d)
(branch 95
(batch 7 7 13 0x4fd4625ca32acf1147256189775c2c619d685c1c6190b18685ca5374b81955f0b498c38d89371844c2d56d7055bb49284ba8cab7689fd153178d1c49d3f98d56160969d6a988b0c1475540c2e0e83084beceb96a4a858ab76c3c157334ed1b4ddee156eb878eb25c832242dd3228e855192731858516868108328c20d475540c2d1b0af85a4e0f1d)
(batch 7 7 15 0x87906ff085a0dfe0ce41bfd6a7da1e932651d08d7f9ee3fe3a8590b92aac2167fc3c8da25766181ff13528a9c2cff4f52d41aec226ff5d9c68582635389a662a7139fa0eff09acc5fe839c70b41ad53229685bfd0714a50d53153859febb41c3d260a999616a53ac879fe8582a67aff054a0d4385a36ed52a255613585852e16ff5a90b52b0ceb23a889fe85aad2ed7)))
(branch 140
(branch 95
(batch 7 6 14 0x20ae302bd92fb829c243dda35c324839fabc7785a4ca9106648ee216f13b47761844e1682a05f69720e354f1859c6040b9c9f0b44d06a307ba4c8d858a324e0e41c9f9e249a0e2aca32bd3f30e8f0b262e344d0609da6a9370beced8784fe0ae313b415f685aadae7111b578415aef712e54bb586125708e2af7d8c95386695e6bc15c610a73beced0937dc2c71a166490b6bc155689)
(branch 107
(batch 7 7 13 0xf33dc899e6ff0a0a9aaf9fef38abec1ecab799c60639fcbd410f631cedf7050a5c1d154fc777fa6e13b4bdf685b8d5e225520ff19696f325e9d831ced3f13f82cbdfefb5389d91282beced27eff0e2f342d56931e6097a4e7efb0a7a970b3bb0dfe14e7fbecf342d5697)
(branch 83
(branch 125
(batch 8 6 13 0x7faecf31ce7f9093fd3b0f24095335799353fe1e9721c177053fce13cd0a8d0a5bfc1cde7094fe6a92897b3d074fcc98283cd0f4fd0b352629fcedc293049c564e8fa360c69f9a418d3f93c55fe3fc7faec93324f38289fc165e145534f649d9c27e4930526c943e767d12f5d8f67984ed4579c1443d9a89cd425e9dbce0a56d3f9abfce14687fcd4ad9c20e6ff384c657bcc50d4b9aa5f0f499c489a1228b150a2c9d5e84d35e651415e73a2bcd3f43ce79da5e2be79d14a1a829fa5f090c6425e73b828933cd3f08324d0a79d34399e607331bcd273b0637995549cbdfe89)
(batch 5 6 9 0x11b79d153b3343ec4c6488d2769f90a8a9f5765592f4ee62ff))
(batch 5 7 8 0x1e67f90e07157d160aab097a7e9dbfd0b578c32ac3ed0679abe0a93))))
(branch 146
(branch 113
(batch 7 7 11 0x3dcfb13b3ad0e5596f0532457a2282bcc15efb8581f4f2a72bd3f7989db5c44a1e55bcd07053d4e1eeb075cbd52858d79dbee223345785bcdd474495351c7d53bac51e17070559f6716b87d35e7625ea9b5c7da247d75cfe0a930a3bae0a889e61f7114148328f0b20a7dbccfaa3)
(batch 8 7 15 0x1052869ab9d111261c26344b2422497c9ceb1264095671828a9bad13888439132f70d54979532ae230f2121e4e11c2579c5260a53c95e84c9c849563ca6ee115e8daa512f30fb20a7dc6d764184467e98bed133cc8290b55854df675c151142cca8303caae167bd3c7741c859d629caf7d93f27a57bec79a0a97bacc39b9f526d7083759560ab6bc2c2adaef7216558ab2bd926b91138427e6d5793b42d5355b5ce2fb498eb14775a168332546bf))
(batch 8 7 13 0x44c28661c751183baced2ac16ab779986444ed3dc5b94ef38d830e969dc4d1b2edfe1c2f742556d70a9a95c224d5211aff093aacff799cf15385115381ae65215571139d7efb0799ff0f3c62a1ff157d828dc31d0a3b0e3a9789928c8e9931385853507473260ef14243c61664bec85bb57e0a78ec1ced06192d55c2dda83885aad3779861a169716ec92ec3ce2a61a3a85aac42d56b57fb5c2961614b0b0ff538ff42d56718a95270bec93854e4eff53a161feb54cb8d1331)))))))
(branch 159
(branch 128
(branch 142
(batch 8 7 15 0x53c136f19d89b1e2bb0bb26d32c9106b77f83a94a9b324b567c4c50d9273841afd4344de2106c533c50eaab71ce67a4c5bb266e26c830c564a0b077fbac4154e226b75f857ccf1ec8ec919267c14bf2d5360b778a0aff0b553b24cf5d82de0a5a992a70cf5a992ad192c549c6c324cf3b85955b2d5556e28ccf4b94d4b50517651927558383269f4b4b50550d55105314b5a1946e703dd3d2e3bb3d3653d5528c2cac54ca0aaab242e546b75fc2c4094a5a856cb41dd5af18984bab42d55a4db3e6e1464dad4f16bbcc29e8dbfc44bcdae214b53246b9d2cd4d90b05b96465829d28d2157eab)
(branch 130
(batch 8 7 15 0x1764d94eff7d89b759e6c912f7f9cea52dc1367b64b8c3eceb538a10d250a141f46932a65761565bbac55a657e8d1d61a5760555bbad7e03388f735bb8cfa0ff83bad1b1d67fcbd8a26cff52d341c65fd151a1f74518a71d3dfe42cfb528f338deb2d16e7d9e609367a84c50b7759f6bf4083253626d26af2fcb70935b992a78d84194649bec325f675a9ca6b15fe0ff3da169726c937187b12f0b0da2e83d9946d38d5ea107d9ed0e4187b46afd56cd)
(batch 7 7 14 0x26dfead35c3cd0b5a8ff42c519063ee1625de6ada28a59e90baab3444dfe85b14136ff569ae17e53d843cd2e3684990665a28933aab59a2270b62d945093656c944b5e60c94d97e2c28d5c94a14aff6bcb56a10b3ed32ff12652b9d8a1728d3245a8e36489733d1af356cd42adc652841c9b20d76f13258a13641bc4cd85847ce364b35e74d)))
(branch 131
(branch 115
(batch 7 8 12 0x30ca320e8ecd04c8a9a6cc366b148daa8cd102bf30cc58cc144d9aa7084990675d4cc31f65dcce2254d1b3ee533d1fe2b2875c8b957826c8728d76b924c5ca0e1609921c9362a5282aedf60b55caed872d04d9864988db0cbbb6c158a9897216d55536c30b951906aac2dd31d)
(branch 133
(batch 6 8 11 0x11901bd2641ab5e21c2fb4659b45046b8d866a8cd628cd28b4d8cc14314bfaa9d31d03dd86a2d6d13628d58c8d59885d936d556825d8a5ab0d61355732d)
(branch 127
(batch 7 8 17 0x1872d1c75b1336190575a0c828519874d09726d8653a2651cf52d6280fa9bb6b14a77194d50b241f6a330ce35a8e330e0a20ac37ace435506718fb192106d53250e9b38d4e3254649ab42c5f66182bf5b4db0d1b3ec30cfb7aac67a282fb44cc396b5c618fb4cdea13d56a9a41bc4f56a8506bf134cc53e52a0bee5a18b6d0fa3ed063554f1982aec151afad626829d2415d71d)
(batch 7 7 14 0x1053264a2f864b14de538c941bac20af55d94f1b0eb82b8c28ef14b5ea2726bbd5c24f5254b45fbac3c67b138881255b4fa9b2ed8af13d45d906315aaeb049bd6be3797f1b12e4189720ea6e382857d36f53a46497e449d241bac5f81bd3705136bf7a89b74c6c1063d936f55a91a4bae63ac3))))
(branch 125
(branch 86
(batch 5 7 11 0x4940a9a1c9323576f57fa16e10929ea7fa1d275d99a64bcc70926cf)
(branch 158
(batch 6 6 11 0x126d708729deae1314c90106a57aaeccd7f9c3352266b9fe324d766820d26a521c438308924c9f54e519ec0faa7106bb24dfe66b9d8b110e7629eb29)
(batch 8 8 15 0xff3cc7988cb9cff25e7fb25553cc39eaaa582829dfebb0465ce7fa9d760c6e75fc151b6d051a1c8d5ca326289731537829ea2ac18a9347dce53c6ce3338a720a25e7b929f424e4aa1648a110b4cd05579115cb9c415355195e64bfc10ea182a22739334155e33aad060b112f46e0aaf7aa6c234468f74514143c9622b908d9572582a85e614192c442c5eaff325aecd18a1c30b33d050b93a4ff5a9ea62a1c556228ca0ae75d8668b12edea9b092c159a5aa85e63d409320ea6c588a327abfc88bcdaf2d)))
(branch 133
(batch 7 8 15 0x4b506f10acbc412ea52dde3558e99a0ad4b906f714af19681135596bc58a2c32d19216f311925bab63af15f9db13186828a6b550541992898ed135a7ccc76c4d4d19a56dda89d057e5cc646195a14af11e2aaafc2e54b43061a6d4b138e9196683351d55afc618a2aad7f5b2331376ba411a55cd632788c33341f56e41c660a0324eec362bc65ae3)
(branch 137
(branch 121
(batch 6 7 10 0x24ab53345056178bb424d92ad0a509b25d6b552363a66ae492b8c30d36568b3cec3392e5bc756a2349688db0e6eed15e61b5542f5)
(branch 127
(batch 8 7 15 0x7aa8412ec51ac77a5c7420d2ec91da3b46b24e968db5c041c659b354f51d9c89333d5a6491d585ae0b525e5ad7324ed0ed6b993193d43b48d3252ead9da8c11af53150e5b87aadd4214b43926b509ebc4c943b143d56ea12f8629d2569da7aa1c14aed3d51d74add060ed5aa1c21c895291d3b56e0beb54ca0c27ac52b5e250a4dae1c2f535411a7b6a9921edc33d0c53d4f71d53aec25c8d9a93217196aec969773b7ab8c11164932c5142d59e8b2a22c50b8acb6743aee5a062bd4dad50877ab84cf5684f6e2c30773ddd25da94ad3542cb67545ea9ea62b533c10cf76199e973263a9b)
(batch 7 8 13 0x78c743b5864f52d3b6a62e59f5b062b265a568b93549b24e3a35cbf76cec2fdc23ac2348920de2bb24c112f15d9da6ad7c2ed065b91b1ed7e16a774d810a74dc536f125cbf3b6bec38e856a5ab70d55dbb42376d5aa5a78c7676f5)))
(branch 127
(batch 7 7 13 0x186e946c29f33465761071975a9c0ab8ea0c9b58539759ea2844cd5b61a6de7371376199a2cb3713d4dd310b2d3e629eaad861074f5dcce3a8c8a5aec2d696c30879eaac4dc6636d715b136c54e66e5b43554f671aa14eb13556a0d553aed1a29d937320aab053b568e649ae9704d576f54151a18683083539ec9706750aad9b5b8ca7ae3)
(batch 8 9 15 0x9eb5c969378eba44dcab6bc941e29b2e4ab5864af318650d5b759ee334eb30e3616e49807dc1c766e8fa6c9bafd871b05b97f5b4dd46a19264185b986bf29e36eb0c33563e56c66986335aa30cd54bc7c1dd865acdd36f37a8c31aaeb3d4465068ebdc39d3623ee73d5761ea9297e8fa1c474ef376188ecdce729d271b629194944996e61bd45b82dd06bb1564b906f761a8e16d7aade771f3346681629b4b9865b8b730d071f4ddea19b5156d3b92bcc29d267988d11af52fd6e2fd8630c93334f31869b9bc6c1f48d5b8ee53badc705)))))))
(branch 141
(branch 169
(branch 131
(batch 8 7 14 0x629925fabca7067a34c613d6498d4ecb082a3aa3afcf618a5b4bf7a973292da928a12fe030543b0c187018287d98aff1eb293567a0e9aa9cf0b09cb9cfbaaa024cd397a95517baace56d92c159a2fc0eac5404d743d8685bc418b01829aaffa6843b54cf09ebfcc606a98c699ebfd0e3fb243fd9e859bd5a1314f5feb51feaab2455586bf8ea6c828c96294e50862bfc4ca52e7384d53267a1fef520a7aa9c7aa84e94685a9bc1feb598b2c64b147aa9ce98e81fefb70b2cc51e25ab544759653b255a93)
(branch 83
(batch 7 6 14 0xf523a6b9da7fd3416b1d324fb7f8f56a9cf3102ede258bfcc93ece7989129b1133d9ceeb0c6cb1f61dae93ecad32464c05363fd053ec9b65b3c3259e1e25abfe620ed7a9d30f3fd01414e7758cf6586690182b3c234ad3359ec939df693)
(branch 107
(batch 7 7 14 0x1ea874c8f503fcf51d8ee7d5aa1c6552818dfe474ff21c6f788ff7da9512bb044cde891dd4a5f889314f543b0c3850b4387ac3c4c8eaa694b01618c3087cf501619733250f31a940b7a1d76b5326e6a5cc414abb98bedfe9b014b254dbb51d3791d3b43d51d3b4ce9b42874a029b284f543815580a7a6f8ea941be3af53b512ab)
(batch 8 7 15 0x14a629ea8290580aec0f550a4d6e3a4f547501618f13d4143777aadd77131ce1317fb9e2602ad47adc163e873fd137a90b2167fd1c3b59e899fe98b9dd2029556f58fa9f050cd82a3b4780a6c41586559c2082b0def01a68f51057aa034744ce7758bb4047bc4c9b98afc1d2ab0e97fb3cce758cf2b461a0a7a91252aac8081dd4b318e8a58285abfdea56a4deecb08fc14a64a505678bb3ac2957667ba505738829eaab1056595a7aa4deefb))))
(branch 59
(branch 73
(batch 8 7 13 0x4756ac30b5295865d832a963a226512d5dae909a9eb13405864a56e30d053b441e0a76bd576a1186e30769e713474e13d5762970f3fd6ead1862631d5a9ea414fb5295a0ff4756a829f74f83b2c23b077390739d1d619f630d96c508eb3c506beff11d74b9e2615b133eeb62b51d65833d3153bec98ab6cb97861c74e111d4156e97986eb56c32cc53a586a51f67487dcd55a2aae98e91d30e02cf9b816aed475d280a6c2d63acb23a7aa0282cdc3fd965bc3c4159e7fbee9f7b)
(branch 77
(batch 8 9 14 0xcd3fc5699acf0a56699ef30c56a8ff5899e1eccf18cf35283ab0c3fd8699186d51fe43bac6ab3c1ea80cdd8667972a52dbc45c8f6718a53b51d11d6294b0526e74c448ec042eebf0761865c4c4c63a1ea80a95ae83b0dfe1fe52d4ac338d071ee16b50fb6795e33d7632c56b3e26858d74dde620b1f35c811f4a51af071ea839ed866f0f366a0a44dda1ea414f53aca44059a7aa04799aeed618e33d5070756199f136aa847da0a758bb839da132cd052c74cd5cb3e2647444d4352ba5373148e9ff3105ca95764766f07618a8cdde6e7)
(batch 8 8 15 0x38e0a7aa8456e3ef31293b542d706f82c0444c7a85091af547626b902dad54a50b5d861114166ec3355c6b71e689879c4d42839f662841e26a16185b986a1235c6af21620a7ab8d135b9c23dcf5414a693229a8d82a1701619cebf20a0a525b0ccf18c529b431c1c3d4e98e99e56cdd1a20b012b4cf1f6a535d32cb216619d2226f1414de799f62e5ce44c858f55c9d2b539cf34387db3c3d4f389a02b9112e30cf899c6b707dabcad2e59e61c1c83b9d1a19e6198a81234618b7578af30d1b05226ed50aec031c151a5ab3d96354b7718355727b798879ceb71727ab5576a7)))
(branch 189
(branch 49
(batch 8 7 16 0x475ee9b4ec43d053dce74d96e26d571f0999cecd4d89b55bec67d1c23eb79da8e87b8c24cab9d97f47e8ecb1966195611d44aac875292f3fc7f94d2d4ab294c9b9a1f3b101aaa3347156eb4db5c35d564983d5566199d362dcc316ee37588ea4cb71eaab9884151d44aac931018e9da9b1367dab59f3718a1cea3b0ce357d0e65833e3b373fc4151d3fd934728ee74dc1c51d0f719ae04dc05931d0ad64bcc3255afb0fb4c9926abfe621e71f44c2b53737082ccd9afb6791d414ff39e0ea7)
(branch 73
(batch 7 6 12 0x55ba4315eb370a15b98611d4db0dd239d3762c4c4dd9a508c933d37568e762beca3a6e829f687b8c3a4f58e8cf5687a9f6e1445053ad2f33e6ecb0c93b4cf9b8a113751dd6d5324cf1eaf387a0a18b137387abcd0518a66b9df6a7)
(batch 8 8 13 0x3ed9e3da6c5560a35cf7a7874d3e8e197059b8bf7a9f6ab0cf6589db3c5299220e7b23a7f6786aab50e334d9ce5bc4c225ae28ef53ec4c52564b5d363d4f633cc953bcca782fa8473887d1ca687838c5475076582d9da872aca56b8829ec7aa6289a64829ea8d41d7e20b4f29f4714f8ebdc28ea7aad4a87b5c324bf43e8e99c1d36c306a9929b4387ad1cf7414a3c1d860c943ab6a3a6c7b798789ea82a9b4f4dd6ee3)))
(batch 8 8 14 0xb93d50ebb2ac5b926126e72dcbf1323ea188ec04f52ac415eab0a031fa38cf47c9e9fe82b1450e3a67ba5ce57c9dc7ccf7ba6c6192650e027a87a9124dd0e0a5cd5f51deecb21e41475c3e8e1e69b7b8b5354f54156ee314367a5e11366a6cc5738559375f7bbec71a264d87fd4426de67fd36e6879561866f26caba38439564dc3d0130d47a1b5c7d9ce414c318ae7141475ce4144b5055da3a64b9eee9b1f615e8eb15ce93a19fe1cf4309326e4aa1d6561a38619ce9b1054d8e70c573a0a875d8c961d0ebf07))))
(branch 123
(branch 169
(branch 125
(batch 4 6 6 0xd74049e9cec517ef533c809eb05)
(batch 8 8 15 0xafa1c1925fd5e3a739ab3189a8cad97e18aff414f57184753d62942c90bf9d8174659ea3ac564a72a389806f25d8b0544ceec320ae3056e670544d86bf808a538c57e6a7f9da96c4d067b0d7296025344de0f1361827a74a963a9a84f51d4ba6499a3f4d26f2d62b0e222034d4c4a50649bd4649c4dfe09771b0cff15d5b54d41ce33fd87010c383bd43d4ca80849c05fea582814a98cb4f1809d31d1870567b2c3b4a56ba3a35e3e7188fa0cbf32e0a14b0509bc75054185a94b310893d94b0565ccc7ab8e02ab1da12dada8ccb33e2618b1d4160e0a58ea0e89bc450d466bcb6630b))
(branch 59
(branch 133
(batch 6 6 9 0x82a3b0720e25b07629db610739e34f8e9dae92260c5adcbdfe82973190a1a0e5a8ca0a7d97f2523a9693529f1d788a7c743c63a50e5aa55c94344dab31)
(batch 8 7 16 0x6b98a5cc4501414ff101789fe7b2326b9fe8287fb5d378e89b852d6e0aff80a6c0b9a0d7cff6183fcbf61d6ccf3d9310ff7a9aa768294755cad4f18eb0ce72028e95acf4dc4c4654364857e6f1d0f14dd8a928535e30144d378e8f54950182ccc80d0d860b9afa6f1323a89a02b52b50520b436782d4a58e9eb377fb2c12e9b9ea80c16662b73712d4153761862a0a7b64ccdfe1363da0b5b5365ee30c3097b0dc67bad8202f1529c6c34d84dd4b1d35572f3192829ce1012b526b54159e325c6fb))
(branch 49
(batch 8 7 16 0x5397ee305fb0d8a539c7130b96b85ca0262a5dc65f86ab8c11d529aab91aac532626a30809928ead4d5899c6a71c28e9c6bf98cec14783dee6e26f1d1375063b7b0e73558a5fcee2604dd4b138e9aab935de606abfd6b3714761a0c088b1505bdb0cd599a5dc69b1064d80ad4ad71ae9b1acbfb396b8f8f53550571aac59e3a23b376791d33dfe40438e3f053fc325ff319d905a1b2c3865e7384dccd9e136cfa1a76fb)
(branch 189
(batch 8 7 17 0x8d35c56cf685843cf51d2e4a12fe2618a8ea66a39ee0e14aab6bb0c324cf8998614b33558c5156899131d3db2c33c2cea7bc63a8ca0a83b0cad998262f18ebfd3b4dccf89a6c29b075050557d191e24dc4d867386ba944166707464a394b31135a7a831385a0c1e2e9324ad89a161d31d2b4f565a4c42cab4a666899ce4999efb1fe829114169a44e6251d0583b8c2951d4d90608955bc51924a8ca6dae2334d4c5c6f3)
(batch 8 9 15 0x17f0b619967f0cb35d0a448af35ca65288979835ccd861c6433faac267056195625b3313352912ab092c2ced999bdae02e54aab9899f3316a6199f138e8cf5682e54ac333de69b09b85885871c14d583ccd867390b26cc37988e9da73a2556074aae66c344c92874aac6f4dc2c82956859fecb52a0c26c1eaab4d97ec341c475053d556cb0c955bee66136d53fe26052b2ce93ed566accc1fec561c4d0679856d3361aacb70cb559069b44dc67b0899373320d867995626c83859052624ed337a9d31d324679fead659c61c24db3df693)))))
(branch 150
(branch 131
(branch 133
(batch 7 7 11 0xe330c499c661d1c2b4c5356e267c4c2e4fba8a8ea0ccc25d864d9ce26d9e5050f43266a285dd15434cde2a385dae4bf739fe176b94c51d35c24d8a6a96affa593c17661c14d5508a3294d55c8a324d5a09ba2becff287015a8315e27fb0c5198ae70a32edce7d906809aea544830d8aabbc59677)
(batch 8 8 15 0xff80aaaa3a6c0d74db15e2136f1828b6b14f535c832e65273d9c415ea2e5ce11141586832b2294b93bb9cce7faec1ea62bfc5c862c74c97f99e7ba59114a4748f594d6d1d3fd860c53d586679cf292aa629d31116d7f9d23555b410e73fd37218e72d4545fe7ad9e971d4d84dbd43bc7454696a0a52ff444cf5dc4c16fb8abf4b7f847696a0bfc30e0b33b399ecb13606bccd2ec514380c14b561962505290abb14c65dad73351d377f9336ab8c99a5214f99ca5fea083fcb999a86bb738f53fe0afb))
(branch 152
(batch 7 9 17 0x49a031343c6a9c20a3b8d9301192f1354f70b0992b425c4b9464d889a6d5a7521c7db2b1592708fb7a85dbd44ed8b13296a9c2ca9a76e36a8a39af0b0d59db8c719af534ce9aff1fe47daa2c4d571885ab4a5354f53fceef304db9c2654af10755b94ab917f0b809130bb328ee4d912d72d4d52266bab4c504cc4d8ae90a8d2e26cb7fa1e03fcef015295ad779861957433cc1ae9bb0cbb99bfdeb1d)
(branch 103
(batch 6 7 10 0x18689889bfd5b0111d3fde2cb0a5bfe260a17fc4d9a1365dc4dda65ba45a8cd414f32ed42202af4d8126ff4be02775291117631835aec7b89aa699ad572101586a6ff235293855afb)
(branch 166
(batch 6 8 11 0x1256b8a3d15e2718c32b4c514382b8ca580c2c35e4a809d30f1434edc66b86bc94ad464a1a8a71c04eef3082b8cbb32ea63b85dcec326765a98a6ab8d4b53ca5b2e32ff)
(branch 173
(batch 8 7 13 0x2e4ad70bec324c362856b85f6829da26a82d16030b05ca8e85b8cfb32cb70f1ea12f61bd5361aacd568ad404f56bbcc7a89ac04f13b6164a50b5ba22384ed2de761db8d43ea679c4c3ee22187013d47aaecfb82856bed0505dab61e89bd5c210571b3430e0af52b5e642d1335cab1aef376a2407721daa708e15bbd50189844b14d785855c159630c78b5de610697972d732c659dc8098b050979dd96629730b3cdf6a5)
(batch 7 9 13 0x3cd133fc7f8fa44b0c5d8ff1fe80aee265587fa029b2ade640616d70d70ef017f84bbfc26d4f54c897fa22f11124db9e2611378a2616c513735dfe39cff26cbb1365d9aee130e260bb70c4c176031f35e16b91fe4047f9567aaedae2eca584054677a783bc4512ff628ab26c870d72edfe5598d72fb))))))
(branch 87
(branch 131
(batch 8 9 16 0x4a42edce3c48764c44325fe73a9462865a95fe949292330b32cfb06320d86e30fb7f99e709cf4ba2b3424cbb5699a8c81070b56bc69a172eb2ecf132444ce17fab67ad50c51f5e27d8acbed19406172503ea8e5dbc4bf618789f7531337da6f297fbd4386aa619ea1378098aeb64824d8a6aa6c5f98aeb2ec41c2dcf1d2a649986041afcc573bacf5334cb18ac33fe661eabb0636286346aa621c771ac8361bae8624c8318acb1ab251e301858cf2ec24a73a04a9bfd9a2a6ff39d1a8324df60ff4052ec30c54052e7d9768724c30d9a831472ee3280a35c705)
(branch 137
(batch 7 8 14 0x8cbb511049c9df67886aab4d776c2c0f57dce5355049726c7bbd8cd3b4f5abbcc1f733aface167a09da8925ca7a585068a7aa7a94d2c97abbfc11d80b15ce6a9da1aa78a86a0c7d4b7982fdda6a9de16eb23a1f6b930c3295a44a4c065a2c45f647602222fb9ba6d9a465da529aacf)
(branch 125
(batch 7 7 11 0x7a99ae11e6589c23cdea97314273051269b9ce7fb258a1339cc65014692f7abac287453fe3250e0209b559733306553a4c44572f366843c949356b3c1ed12439e64987fb15062247b21c9309bbfd8a83a986299a4cdfe833cceea5)
(batch 8 8 14 0x14a71c940bb33512e3799d70523e0539c68d828f13255a8729438e0acd475e7010f38c9194ed9615a192c518b05808315071d74bac23a82b0c8375b2e6e0b19da6a4d5ea629ab190bb0b721c8d509574d25e77051ea4b8ee20305315d656cddc6ff0a58e8a57681568374bb4d51aac519662c163e0d562a0ca3b8cb90e320e9abf32ce735c7695b9a8d53b65e82830e6af14169e2b735065b3ceb3ce6b43a28e37f9de3214ad7052ba55664855aa7411ed7eed0a3b8dd676c164a13551592c533471850d9b2f47e8a93a9f0514f999053c6871d20a78a96030b))))
(branch 168
(branch 169
(branch 125
(batch 7 7 12 0x19241c6299ae7419d6a70c97f9ce1c6c93fce7759129b1c220b2514f0114ec5649ec192c52b5d639ce13fe621ea8d2b60e9311a66866c05263253626c538ee9321d5acf111669ea82aac494ff24e0e33482a4b07648cd738e15d84059a9755864b34e112566c159e67)
(branch 131
(batch 7 6 13 0x80c144a5ea82992a0a6ce70474c99ebfe961fe7acf464b34ad1ff1d4dc4c18b053254620aa3738739dc6f0e74158a5fa1d86101508eec335ca73252618a92b246198a8089bb0d930528e43afc4060aa29aae721bac43cc962a4a325aa03eb258aeb04bccd3761c060ae308ea7aff33e962669330cff82882b24ad9b8a0a6e82bfc30e0a7fbd4cecb05ac76626a925a08cd73839d7e71c060b0b)
(batch 7 7 13 0x295af2544c35d0f38ccb7491d988719d665ba4ed9b89eb14ed04dbb5d2cf10f5dd6d3147626ff052b254d92838d92cd7f84c86520536294c53b8fa56b263a73c043ae2698a3e1d7139b8235da6abac30d4a6787bd45b5d68f82accabf3fc9b12f3fecee30a726dd671a174314a66cdc61c7e0214e5f9c617ecd1f4c5196a52abaced9285dbfc24d4e5599630cbf29e1eeb47c1febb30d3665a95eb05)))
(branch 59
(branch 51
(batch 8 7 15 0xb90e75cb0d3726ccb33e0f33026d731d8088eb0dea76c4c4150f979864450583b8c0c3829eb37948f51ce87cd53d0c924d9676cde26226718415c6c9ad9ec4160eaf8afb0dae1ea76b0e6e9b99bfc4be0aa69da6a9ce132cd74830dae71cbc9aa83131af337fc2c2fe16499fe42cff099c15fe49c1d92314cd738ad3fccd67bec25e9bb0ccd25e9bb55c604bcbc7fcdd36c32dcbb7a8f57d87a99a973eca56b88999ae743d19494d504b9128dadbd572f3)
(branch 42
(branch 121
(batch 6 6 11 0x49519404649733106aae4c9518ad2e56e538c96bbac26ead416022b5f6cf172a51256688d5688d475ea3fc23586e329e0a89)
(branch 125
(batch 6 6 9 0x3360ac93843259b0b10564849bd4cd5898aff0c966864b3475b154e5fb9c08d3354e50a4d6a4db3c23493679c2ad)
(batch 8 6 13 0x2529b9cf074142ddaa4760288861cdc80a9c6297f0f82824d8a66a9c64a028eb0e0eeb082a4dd620a83bad8620a8ed0d0767b2c2d62273a3a4760223ac37a9db1309ba0eadc16028e8a541dae30c3160293064a0b67659353b5059b8c94760f4b101adccdd60cf74bb487bd53d202989eb1d89bfc3fd9a6a8cb82a3a1ce5fc74b517f058088d3555a11a7fb35d23a4d776c2c334b56b9ea3d61e6a8c5648c95360209bbad1ac32669b81273750b344d9f5d6c9024d8b2f759ff0f085a5ecd6492f15b99bfd0761c060ae3)))
(batch 8 9 14 0x3b51d2528eb0c1d7138ec05110404f5a1a6e814a4d5759c70502ecc3adc7e0a26a8eae60224ebb56dc60b988b351d3b4f58983b4f589d2c82a02eb9bbcc4657226a8e88573ae60232d0182879b34979d666c15c6768f36ac2c7590525ed6afa663ae6e8e8a6c94325c70520b1d356164459e3343acbb88cf466c145c98b1d73c1c26e0e10199d6dd6474cb859e620a97d6dc656ca7ab74b6b8a0c742d66a989eb4b080c14c9a5a16799c72719673cbc3cc9330e964d9c6315960cd8098b0575cdeceff)))
(branch 179
(branch 51
(batch 7 8 13 0x21e97a6eff41c809ea8e99e769414d50f7f876bfccb9bc4c23af589882a536d4f60e76ccc1eb2947626829c61c7053b61f4304c956e9232ff669aa8ea0a02ad36a5a0ba513465da1d28cbfc09b52aadd25fa32ed4149f0b19a8e826eff8cc15c611ab919a46b8c1ec8d5da9c8ea6dea26ab90ab3d99ea107b23576a7476020b955936a523a896bbcc648a2b34ff83956384b92b449956cd3fd9efb)
(branch 33
(batch 8 8 15 0x32ca71865392641cde0a8fa22eb0e78e91d7a9db130749aeed1da202cd3b57f4532d5694935475730b0c375a1673888b0ccf1119eb9c73c75722167a9970594c1c12ecd4762223a41ae416ab98ea0a75a9e0241475a6f1325c49d134690ea77a893085ad5728729c499bca59d685a0c9712585a028c9ea44aadaef310b3cc85c059a1ec87234977a8872030b47c25d870782b8c17262c75ce8c898c742626526d6b353d6963143159282b2ca73cc8cb8e4e4c68e2330b56e5e14ad729c32596769eb1326ce3053c04c582bae6eff)
(branch 49
(batch 7 8 13 0x1c66a95661c3c16ab98890f7abcc3acf38c8eb7199617e877ac1438d0e5b94e17e5bbad2730ccd82905738eb44e3b01053bcccba584c63a7ad2ced89bfc4cd0619aeb1063e98a46912876186497eeb39d463ad2639ccd474bf4d8325ff4b65c1c15ae19785cb34c5739fe314cd3fe0e5388d3344699aa71729b14e43ab59efb)
(branch 39
(branch 61
(batch 6 7 13 0x41c23ac56a9573342c83936b908385873c2cf555972bf1ea419264cc8324cff83b2c559724ccc5648f587bec7a98a315350c58e9ea9ad2dfe5cc4c1569b7abcc19aab324834396ee3)
(batch 8 7 15 0xab204325464d91246883afd8604291246bce267fa16a35b889234f3559ac41cd65f9073fd963fdf61967d94a855583260e529ae79a05366f06abad4219afb1f6ff3550b51864bb4c51e67ab3441d9279b543254679bfd3642cfb216619e67da6c8955838a6c3161e56992eb225c687083a3ebf759f61d7053ed567f8eb79873a0ebf61830ce2eb050aacc33a97c315fe4095689438c33fcd537806f85aac655aba4b91d661b143fcdecb52a0c14eeb628ab08385a26ff74830e0f133cc3ce26eb2adea3d45094e44b34c521f3d1c2ad7d875a0c6b718156f58e95a64a148120d9693))
(batch 8 8 15 0x83a6c519ec930c344d3649b9c558c332cab3fd0b3ed26d7055b35f61d6c37a8ff10f61bd4f3325360f34059a7aa0ac30a166b25c63b479956859f6cd1eac36b87ab5471c1471a26ff3ece76286aa8ccf56a1c26685b0ce72f83ad56c30358e2cd2b5d6e3438ab38d061733342cf6bf202829fe1ae5fa1c7b24e1608352b5d1f3d5e629a75c14f52b5c633450bd4ed15b1d89adc7f883133739edd6106335ceeb24ccf7d8931fea38cd979edc610a439ac832248e8fa769ede6a7)))))
(branch 189
(branch 51
(batch 8 7 14 0x13789a770f26671c1435cbf76c2c13649c4c26e2649bd54a354f547662ff052aac9b5c94e6bbcc649c2fb2268582ed1d89996937f8ff415c67d9137388d29c4db5de6890ed749133ed7256897bed4e65b3c266a397cf65d899b9c3d50599a16c338ccb1cefb4194e38c3fd33a7ab6afa8ec34dc1c6ba6e7f905314d54c5c68f8e3082a6e6eff9989b11d7fcc4cf899334ec26e669d9c71f0c946676d719b137992f266cf7d89b3ec619ff331ea82d1e0e63)
(branch 39
(batch 7 7 13 0x29c7397f114dcc30cd88ba46198a4650720f3726e9db8dd7050e935e1689bb48284de0a769ab0f44dd638e624cd4783bd43251d518c94762644cc3474c94d883b251d65862c150f71855a8c55a1c619c69b6bbfc39d9a47ca77a852a0c14a8322616ab1194dbfdae22282a25c6f3087859fe1573729cd77588d12f7a99ae141512192a30cd51c2e0e20c4dd9a62badce056cdd265c90e55b359efb)
(batch 7 7 11 0x186eb38c4ddea718e38fc151311f4ddd689862badce71c0433d4e10e9b105809eaa78f8836b8892dca771bcc14ee335ceb9d88eabf334d53b89864a9c8ec4ce335e6220a7aa3453936ed9bbfc7fa5e0b96698ae735dd610e53b34ad67bec738739fe8d538eb30d0e26e7fa528ec4c619ff33192fb07da9cb966b9d4707)))
(batch 7 8 13 0x3b453b54e323b014441eb434061e30ccb8f8eb71c148fa1e5389da9c2d54e8fa32b9809196b830d130543c87cc5c6f326221ecb38c414c5355c6799d7191ab319d898a9e96ff01959a62972e775882b0cbf0c52e5cebb12e5f9ceeb999970714e5c9c2739fe1925fa1c20cb966b9cad35dd620b434ce0e08d3354e4dd2c82d0c94ab59efb)))))
(branch 131
(batch 7 9 12 0xa0aab1d4155349420a6ac2d0626dc71f2167f9ce8e83c4e762c451d9e88ec2c65987932ee8313061bd65219ebb8e8e9858c53ecc3202e382d0c85861bd43169aff8280b538537539ebfd05a0a32172cf02958b3d416a6a7bfdf618b6d282a9cf5cf33)
(branch 125
(batch 6 8 12 0x5caacc91c27acc41e72f42cf53fd055d992049907537f8e721682d7420dff3dbbaed8a0f57fb5c7fd9d96a50e1445723fe0a9e95acf)
(branch 133
(batch 8 7 15 0x44cc314f55b5c44cab76afccb0c3a39aee308352a62156ff10655a946f1565f9ed363a4c52fd0e20c9b21cb72fd12534ed0ed74c452e14acb678f11065f9af1932c2fddb25055c65da78ba4232ff3c69ac527d9c4d835d4abb26e8671861a26bf3145b830e02a533c2963b31a1a26f13569e30cd71c72529a82c065e998970936b9c72f4cce77f9dc7f889bc4ff62852c74a0bb478a82ff748475e335416021daa533e4b53)
(batch 7 8 13 0x1c30520ae332c14f4db9e3a0bb5bca51d7a99e76c4c20b4dad835e327aa629304bacf19a694d98b8e762cf5b0ed8cb3c314f14667a9c84991a4bb3e6a1d29b738e9316834f89835e7b1340405d9f5c75b80c143153d899c74139e66ff0b52e63e2628cb5ce37f825e76ff828a191f4bd4709753d9eb70544dea1ff0523ef54bca553426e8689c7602f3))))))))))))))))
(branch 159
(branch 89
(branch 141
(branch 85
(branch 128
(batch 8 7 14 0x535410c0cdd4151ca5a6f3d2834570b34336831535451cce02fb1c674dbed9a17f4729cb7758a5033a6ea6cd0674da74b728f3d6b879d05530b7b59e613a42d6cd7a394b3d2a6a097e51e32cd93c145059a049adee6bf47e0a679ab3b0d73ad3b828a2a0aa0c9d3b1528292abf0b5afa8223f414de8a8290536a6c2a495a2aeb19669410a79da6e9396e3353f054e81b4cd4fcdcb723282bac9ba3282b5e7a095638cecd4f5ab1106b5b92626d3d09da3afca52225296e5dca7aa9112dca54167b736b829e7b050cd2b927358b7b3682f333c0fc374d9d65f9d35f9b85ba6c35e0a5bd4c4dcb74dd7e871d)
(branch 125
(batch 7 7 13 0x2bf114144f5d62fc9eb84414d51ed9a354e15fa6c3553d7099a5f33d1c0cecfa7833a0b4733d3626d5ac711975a9c51dc282c9c26d260aecd888cd8281ed9a9ba39250b9334cf1f20a9299a26270b352a2fa4e4ef3)
(batch 8 7 16 0x495434de3ae9464aa853c64b92544aa2c6ba586d22c852567a0c39bcd49ac65d2ed0769ec384b73d9e33d08f99c8b1eca7a9a7614238bb4814f96e0f6bf3ae8f2508b538a11c42eea73d9b49f76a8f196b8d71529d2f4f109135c17d86999a9533d0b5214916b93a67c641aea718c9ba999f434dc19f3751d5229453d4e871d74c144aaaa3b5350bd2562a9aaab11476628285bd35350f69393ea796e19d37054564a28e4d96f050691ece14a9729bc467af3)))
(branch 95
(branch 91
(batch 7 7 13 0x47489a4abd116ad09db5cd6a396b71851e7a92875a4f47ada442267a92b5de305094a4d5a7084cb5d4728e9e82647b9eb5c1ee4e07bb8a467b472fd6cafa5f1329e56e8eafc960a244b1264b5a04a9495138ebd46693a5154d4bdc24c87a9ae7b03a9ed52cd0a92650b3d2760a03bbac9182a7682314c12b478a82829229d13740a64a08852760aa98e8a0c153d4762301)
(batch 7 8 13 0x3ea3af50adb5deae11477d9aebd15b7ac04386021235524ae140529022d5a8eb84de23ae12bbd60e1bc4745744cfa4ab841f4955db558e0912fc14f540409b80b55eac79790538480a0ae33ec8e9c25793707a3a4c0ee93067adcbd07828b5c15070a983837c15c6e915f9bbc449526f58e8f52824f51d23ab6a32afc9653074468e3d4789eb1d4441375b9e8266b7357ac15aec3))
(branch 125
(branch 151
(batch 8 6 14 0x70d4d36671196a96d4650113649bcc7b339c25f1455553d808bd51c40505aaa7ab9bcc4f60a7aa02e13d85ed739eac30927b01151233557aa02d527a15b3297d8a6689ece5551554e6b6bdc4cf306d9e99b013bc140c5d560a79c4ceebd499054f424e0a9a9ea425196ad6d3f270cd19a2d45b80b552620b5540519202829119e8d51013d95b55527058c88cce66b136797a16c9318c19cf61d8b631c153ea7)
(branch 103
(batch 7 8 13 0x10913d404ee2b9ab114540cd80a6cafaf89ca7b132bc19b7780a72e12be50a029b3bc1415c7726de6093bbc2515568770bbcf60a56a2a9b4fcd4829298c88cc153514a20a9adec2b66a92ddc2952280d4cc67789844481669ec631d209d334c6811eca58289d354cd1ee22774db1c0ee33c16a620a5b19d263d89ea4d194d47b15b9ace42333d808a2c06bf1189a9c2b5d28299b47)
(branch 79
(batch 7 7 12 0x27a8cd1c5553d4aa4a539072fe4f4c5afebdc960e9b29c122bd2dc9e8f0520a27b6b27b01415364149524a2bd2a3eaf4c518a5ea022ef374046e494ef4b20a80aee4ef327a26d3da3827ac54da4e6f11)
(branch 121
(branch 163
(batch 6 6 11 0x15c7b24c19a5722e7a92926e117b92a7a27a92af4cd31824a952daf4ae0b65758866ded254f5264f4f72704ce467a294cd24ef69b)
(branch 99
(batch 5 6 10 0x99296021fa267723c122f558932265165720a0d59aa835b899bc7b)
(branch 147
(batch 8 8 13 0x49af41a5133352647c935ccf66712540892a6a8156626354cd8084957a66a52a6a05353d85897b6b19a5ea0419b314f57b35478f513d4969a4f66b0924b0113d53ed7154a526570bd498f51550d2a8c953749c1492866a4e0b013b815182c95312da4c0ca4f498194ae933db340e15695c76bb47d7c1ea82a4c992748a9aa82a55822d705126b9c5444d5b415d9354f52521257d61a0c4c27aaad65418aa129515192982a0c157a1c282a4cbd13a42551262a8bd51540526d50c9ae693afafe7b5059a6f)
(batch 6 7 11 0x18acd44d268289b24c4d926d51f831527110a524d9aa13bddc8286718c5b19a8293d2689d7c9e99a8993d444932234f18b13495c218b119a95cb7abe0cd82d7c9ea0a109404ced566dad366f))))
(batch 6 8 11 0x4f49e9eab14640716ab14ce17a5b19cd553838a026723d360b533b34bf0509ea6cce53c442024acf4bfc949e93d6a92566a6ccee127b27)))))
(branch 120
(branch 128
(batch 6 6 10 0x5b54d1276acf4315ea89a4e26e3bb15274f5e61594ecf54d35d6e0de7d2459f0502a54ad74dde62942635f4ee26d54156e093b9c9cb715574a0a5ba7aaccdd9f1d)
(branch 136
(batch 6 6 9 0x5553d2dc16de6c51776196e35cb79e85e8b776a3b55049dde6f3d79c4c2a29f5e8acb0cd79eba519)
(branch 121
(batch 5 8 9 0x1272dc2be7b24e4e24d5b5ba7b13061c953d5b82467a3bb0e6ee309ecddc6d7)
(batch 8 7 17 0x2b84552570a0a0a93852a38db5137699ebe1c2ad464df0727a414e14f46f83a3271d1c0899dd07afa4e0a3b457e0e2b2bbdbe6f0506f49c4c768afb8e0a89a467215f71cde3a23a7695c82dddae1db253a53da3b0c4947aa2a92cec2db4b92d1d3d708a7095aa94e1bc2f6caa9abea3a54a79cc1d5b0afb0cbb83ab63ad2753870adaafc1ce349e8e6bc9406f49c1d35a99ae20e6bd2e8f3d09338cee1599e8eee3bbcde0a9f2722bf711be3a2267aa74619394953d0f75b629ea9113a10a4ec95ea5e98a9f11329deb1d13771b5e0ab709ba955223aa5619360a54ea3aa799c4963a9ea449ea9e9ba7e4ecf))))
(branch 90
(branch 155
(batch 6 7 11 0x3a51d76821ba4719d217ae33a6ee2f49505b3b8cf7bafce4afc744fb5e0ac3127a0aa226b519e861a3c9327d8a26c4f6ee479271388824e9f24d9b05035a7c4999c6f6695b45159c6ad2aac7602f3)
(branch 131
(batch 7 7 12 0x4041bd5fa394a2770140c148cbb44f50537a96e1092d1cce3b82560a76d7c9f0ed8cd1c4960b1d37b0c13b76d04ce3b88e8eb3852a3864a8099c339ac92a027782857a26ed47525406964f50520ac32a4d52f4276e14157a7a90561a542635f8ea7713404de93)
(batch 8 8 15 0x2aa6bc4c89889bcc0b67b799864fb5c4f98679b8e7a29cc327cd70b6a9c9f97986ed8c94727cd71bcc309f24e4e7189f13f2726daef39291335c255ae52af40ee4d96daec32729a8bd12f3bdb6322a252af64a26cd7031b5c713494a4da14c318652a3e7a9f74c14709e68e8272b0a7b27799ae7b2942045f29e70a8e7b33a4c35d272b66ba8f2503491e4e6ba54f69f0a12547726c9f2db0c1029f8ca9e0af513b4bcf624e8224e8e6b8cd2dad747419b733da3b2724f3d2260cd4a902d74f91d4cd04a08709edae1eeb74b7989b28f0524e4dcbc4f5360cd71d551f14b3dcf64ef36a882aaa9ea3eb9c9d9f01)))
(branch 130
(branch 55
(branch 128
(batch 8 7 15 0x2549d3342beb9a749b19a15f5ccf7274ea05e60e22ca748909b3853a3e99aa14983d64e4d9c27b4ab5426f1d5b5aa0c19ea3af39393b4bdc211d93bcd020af93cf52a1c2c754a64a0a5e31c4f56193c545fd7b5ce4e639ede6a509b3d5aa4e8164f29b49c93bcd9a709769f24e4dd1349d2a70a3a4dc8eba4e1529132c2b9c9c9b4dd9acf1362248b04d2259a3ea054a038cb3712e67b3ba7b1d4e87d275421dd3207766a2cb99ed52b7)
(batch 8 8 14 0x1dc13a5ec953eb751c23b3761a5ea3cf430e6e18f3b5451d14a4eade4a187379ebcc8e97a2335f5ad861c2a9c943052a92d453d4fa8e02738b8c95293afb0c57d1c57ce192ceddb071628ca3ead95113e5dd6d1308fbcc935096208e7b4fb364e09d1b44da5526c18384944ece5275f5ad861872508b61a4f5b0d530d425893b30dc29307b9c9e6950a9b68bb24ea24e6b7136382c64a85274a39e610cee3d8939ed3f5b2b679a3b131e71f5bbd42ecbd9398e03ba2d524abb4bd1c71d61893a26c351caf187370a554c749b6789b56c2948f271dc26e8e61c1c71cdd3ee9))
(branch 80
(branch 79
(batch 7 6 13 0x16e77808cc16f4f7aa0e15f93bd4d74a9c616e6bdcd0750e0251cd70776b9ea6d57c61c1e4b4d2a6a79ae368a52dc244af2e94a3696cd7b98d73a6973d1410ce3ba729b0cee18094e1ec53a4d358c95f102f528f0735e4acd02da147b6b95f3860e2bcf51c30716cd740bb43a4e36183bb0c9b49ebe334e327a9135de737)
(branch 91
(batch 7 7 13 0xda3d8d7538ce09e7b19d3af5137aa92f14f53a26adce5ea76810e96c3275ae4dd13494f511c9ba4a7696de67733c548e3489ae1ae799227726c30d2279a4c11ca77a9ecda07779b0d333d0772d83e932af9de9a04896455176be774ea7b01)
(batch 8 7 14 0x9cbd4ed1766bc645dcf50107b1ddda5283d8ef774bd376b89d0753b95f38cf65d0af9b4e34da9672c314a2becd294b13b8338ee9b0674d8a93b96d869382648ed7176a3a3eafc9cf6f3079cdcee9e97f09cc4d5f3b8b6c717c15189d7cee338b727122a77a8ed2a6afce4bb51e0e09b6399a57e6e670fa66a9c4d8336bf372a5e67780a4c26d3d8989e9ee4e1366d15e52986ed02397522127239ec9b3aa75d2cf)))
(branch 155
(batch 7 8 12 0x23c671dc0ee9f71ba4930d78e89ea321598eaca774f6036b2028cd7dd6b704e94a7757d3e80a3acf19e5b8b0aa2a0add5f92849c9c61a128ea3e770c15bcf58a18b6509357f0b1d2dd510b726eef4180823b415464ae313d93a3aa88cda0c053ef3)
(branch 175
(batch 7 7 14 0x202b69013bc64499865b94ea38555ea9333cb730c9f938336ab19506035b0cd33e025d83bb16bda4c44a32cfaa83dc06b608e49cbccf5380cf4dc76028c91c775bc4c4f96f430aac7676938ee16155603274f92761c1c5a561405ea1615460e53bd452ba53e4758612781a38772a327798a52b6719dd1929d6f25)
(batch 8 8 14 0xa5c4e4e6b9ec52cf624e09b33cf5c65b41d274730c3b893dcd5b799c20aaa9daebd0bd538ee931aec38c8808a738c539ae88a02473d893a9d27739e8539275589cbc4753d938338ee53a9495027a44f6478ee2272f4754723a75d2cf1d27a854e4a53d441dd2766c04e92550207b80964892542a31d506027aa7a415295b0a8b364f011af3d88901136358c633cee27b274754f14a88af48ee9a5840c9429cd760c044457a4f49b52ba435ca760bd4b69f06bc05199d91d97813e48af5af2518b1918a528fb012323cd1d629ae14a770629dd0271c7452cf47d80dccb61dc458d649c4e96b7)))))
(batch 7 8 11 0x10770952c305bc969a02b93ee1669ab4d80bcc1da66bcce94f9c33515faa93b2dd71768b74bd357089796e618aacd5476795551cb79d861cd5c2ed84849986e1089d7d4761a76ed83866d3452edaa687adb53d5365ee133e0319)))))))
(branch 137
(branch 151
(branch 125
(batch 7 7 16 0x1254042dd6daaa2bcc275e620b393cc4660abb26b016a8ad4657a930bb19c17dada62a0e2eaa5ed5b9c8b0dee02d5499c2077b0acebb79c9c17a7095ede273053cd0107edede65ea752697010305b0a7b535bc415554f5354e973017097a0a182a021f4b6d52f5265da9c79a020bec1672a2ded3a46424eb7553cc409269ac05aa16c9a9fa9ec04354b603ea4daa5b5ace54ecf)
(branch 95
(batch 6 7 12 0x5b95ae141430cb731cd5adbf40ee5ba4d16ed1260c324e129d26263bf5163db5c545197a9fb1d05eceec745a7620a40a2c9b5b8e13dc044060a416222bbac35ddabb)
(branch 75
(batch 7 8 12 0x8296e720f582cd51120a7eb5d163f4f562c3860a7eb5c875b0ed3846bad8384edaad9c7a9db5b47676047b3cec316020ea40bd46b709db5b968638c7adcee0ab727a8c8aaa7b390bd8ca7ad78291916f8ccee3a20a8ca75da8084ec144053982d6c5b9db3b7aa4c5c9ea4d89a85beb7359cbd463c04adcf60a202acac36f55cc718363d6e5af3)
(branch 90
(batch 6 5 10 0xb0a323a4eb3cd3a6ac1407b338de812e5e619daa67c043848eb0c475da9333cee09379c14e19383b4e13d902cf24d4ef5)
(branch 130
(batch 7 7 13 0xb0936bb067b08ef530a74993d80976d50f549880a4d4e4d87d404f32ec26deaa53bb1c0ef61939ae2037b3ac29cf65b9d6474e82b7554047793a4d11202b76a86794a671dc136471dd9f013ccb707bb0b5c5b8ce3b88c9c2671ddae2de022dccf23a742de02d550d7c406f6406b60ce9302ad84bd3b9016aaec405aab0d6e4e23a80ab69d3556e0bbb0ded3b3d58e6f)
(batch 7 7 12 0x6bbb4f31c215b63d64adadb417993b1aa9396e18f5b60d6f709bd359cbd45f5e66b8b6aab3b56e72fd0a0d6d8e19e378f62ba941bcc7adcd45c93a63addc3011862dc936b99e5d8b7a72f540413b397aae456cdec77085b8de4989356e72f503f6aab6d05029ac05ab19))))))
(branch 157
(branch 103
(batch 6 6 11 0x16e31c1d5aa3dce5c2f53b5012c209d3d8cf396a9db1903eac4a52d8fd466029c8099295aa58bccb68f26d8efb08c8f6fb47672b5)
(branch 91
(batch 8 8 14 0x8b096bcd463c5166b1ec82a9c3c5fa1eaf18e81964af12843cd428ebd425a9eca1e25f23a789ee3e1ab0523d2c3c4ed416aab38f310145bc480c16b61eae13b5058f8f18e9bc768bd384ed788385ea75444f11eaad00db7f258d741adbcced0b954dc2334c58895b5860b019694546456a33013c40b8d5551bf92c6b63bd63a1fae14451d2f4ed5ec3d50178a3aa291d12c631ad8f058fa5c24a8ebd41aaf53c51d27a2d014987691d37a8c9707b7699e3ebf)
(branch 121
(batch 7 7 13 0x1721e2570bd3d9260e1969fa7b24ccf5fb095ad707095d16498de5847a9be0a2942b8deb7a2c9378b1c264de16d45b54aefb0de2b8638cb612b41fa70dfec218ee17ad05265e9612def50e1b09eb5f5883857a6f0fc7d9e263a4e625b5010bfbd58e2a2c7b79e2938e88eaf478a82aa95e3e97)
(batch 8 9 15 0x839f6639e32501f58e5b6a9f64b86731cdf392be1bd8ebb40454dfad706f63863b5e5a4942d85dafcae37b1c52e730714131e5a977a89d080b54b6afa9df609756bf416cbb638adacaad4bcb409556d960e17ebf95c6f63c9420ea52b64a9682d95dfad778b8425c3c5af5fad82fea66abee031105ed46326285ec642257ad75152e0c7379075ab84d5058982e1639aabf013a3eb04ae25b1dc2977a8f50ad6b9eae13545fa322e2e12d29cb55eac72f5e31d23a1425d8675ad7c6f8385747413dc28b2ed7e078c1d5b314b44c519839eb1d4b8585314652e5fa7470a320aee15fbc5aeed))))
(branch 103
(branch 125
(batch 7 7 14 0x4f4549fa70cb45867a3a5010814d89b809067eb1e5a1fb614e4e15464b532c35f46440539a8b02b089ca02a73d8246c35357d6201de6250a02a54558ed54dc7b7982763223c7b256a6f70d580aa69ca9cbfac33770cd424b6563a6e12afd2baaaa7ab0cd5650f3b2aab251354f5553bc7cb2aceaa955a79379ecb43560319bb8202a73ddfb31496bf11)
(branch 90
(batch 6 6 9 0x1018e892d2c355455dc064ef327253a4e127a9c0453ce6965d8e129e3af509a9ecf3af85c93b1d1353cd1d3da3e96f7)
(branch 80
(batch 7 7 11 0x15b07ba5ce5c2f5424b0bcc1edeb01101a5cdc1b4ad2969d7a85beab4b2eddb191619392d49d357983ba4c6f2c5761ecc735453a4f539c80ce7b4e9d4a508cbb50249d3a8312d3b89b63aec244814a86f09bac9ed3b397492d048ce4817a87d26cf75307a9ee4e4db546ac660305)
(batch 8 7 14 0x202d518e18e5c922f53dc7ba746a898b55fa7b8a73d4f74ed7e971d0817aa0213b4b7bcd423c8129506244a514a47c9cc75d847a94950bba9abc4088152a0e721528ca3cc78e849d22831bd3a275454755331d362729d1274e925355e60f74b049ea29d3da0c5b9ca0409d3dd866a8c8b0aca58525a9a73270f7192dd068ea444f5351bd2d496be8eac5ea18e40a0c9b25a9e8c74d84db1e3aa50f68e92d475d2a93560305))))
(branch 91
(branch 175
(branch 136
(batch 7 7 12 0x8eae4d73dd0112d8089b9b9aa22c7b4dcd541c1426c8b629654f63a4f522116a56b823a8b52845c74915eae525354f2f11256b8274b28b13c1f4d719516fd0dd262b83c6973d7b806628a75164dbdc9315cd580afcad88ebdd7e4f5610c1c051635d6e5a4766e97)
(batch 8 8 14 0x1e2d72b40b8d6e62bf1132d19a6b923197ea2ceb07aa86c209345a965eeb7311125698b2d093448ee56c9462a6de29bbcc0f1b6bdcb2849bc6a3250c0bc64abacc43c42a56978c95ef3da588b0d532a9c9b1ea27916405253c92e93bd880bc5d71d14375af656c0cd4f4cf7b49813b3d6ba4e962038badd864e354f12b6f51366bab6e91e279cf403b8d69dad8f6892847893a936bd8475ab6a082e35b4e94b41b0c065a1ae5fdec17e23dedaf5b07b6ba9c26de67681dc7b48a74a56b8938ebc48eb564b05))
(branch 169
(batch 7 7 14 0x2b6fdaa83857e8b56cc52d0bf7897b2511f26e96758c34c80f69d4490248916354f34b7093d3ac8b5e8264e17aa7a1c2fd92d2ceb5f85fbdc7bdec385fa9b4bc7420ce15c9d29289ea4483628b9244835e8990678f9c2274d52f51331091266e25eb143167af725a1369d7ec04eb5f8556eeadcb45553dbd97ebfc742827566a5b0105c4c6fd8fa6d2f11)
(batch 7 8 14 0x5552526292d2c13a6bafd4b7e84b58b4b7bc441ae8b9b906a5a3f0511f4b8056aa68325474ae49bc5163c45e98a82851b1c4c95af1284b9a0a0c0f596d058e9708fc15413c52e9bad8f1415d69b8969ac3c64a98ac29ec447aa7aa8845bdc937889c9acb94dd2f1d096d6dea15156d2d35bd58e5c81de4ab9126c52c298a4aad78d0696f3)))
(branch 121
(branch 125
(branch 160
(batch 7 7 17 0x1ab25a29dcde1031f22a17a66c7e6a15a5e8f266c5527615a55915558527651618f9be4e0ee571bd8f7b06687ab1dfa629c2d52f49337d6c3c4d5ad9260bdb096517a709ea66d85277b93a6f5f06297c576384b2a4ee1aa7aa4a7725d261253baf45964e1aa671dd5192a4c82a4a88c7ef777)
(batch 7 7 13 0x28a9ec9d374e431cdebbcb417bb0cf52593d7c0b2cb53dbbcdd6757d2617b250bd8fa5cc7bd8afc96b7112b61eac7025e227aa759a9ba4c568404dea5639721ea992baec988adb09729baf6ca050ce63ef5425012127aa7a8084aa03550a31e6c2ac95c3b91e5eaec7090219b615547ad7cce4f4f5404ee93bdc9d3707aac280a635b5ecde2bb1dab35))
(branch 75
(batch 7 7 12 0x24c4c97a6f0195267bcdcc78e832cdc26aacbd4ae49b1cbd9685bcbd4e98e5cc7449896504ae1c293b78653d4b163a6e1c29d5ecb4d74b0ed24cbd98a0a1ea9ec74594f73849eac36f4e898c755944541bbcb6968b12d475028882dd6d869b)
(branch 155
(batch 6 8 12 0xee6b47c57077bb84d4af872caaaa7b771014f4b5bbc75267b82b48115c8f24eef1d4d6de2dab2acf354745563b6f37d2d83)
(branch 55
(batch 7 6 14 0xada6ca94042971d7ea0a92bc41ab05506f64d54105ed9541066d0602d55460a5a892d45654f5e293a586a9eb4107ad05016ac14202d5829a4416f7455dc9c3f66296ab68ed5c3d561506b61c24c92afd2b452dfa56c75e21777b56c3d5018ea6a24ef5a0d2e0ac7)
(branch 165
(batch 8 6 17 0x8f13d07749d864e6bd7cc71270f67730ebe17ede479aa63a0c35e7a3b40a9b4aa27776861a74a52b5ae49c741dc93585ae445ee14ad7a8d7c1dd7215d8a24d5b419288894ac513a52b5c2b4a53ba22c7968afa94d50d756d44356bf3d077499815f6b74198849a836524b514f64ef10f53dada49c938f6161a8c952d3bd7d3525a9ab1e0a0be3ba4e8102e8aa933bb54b90709ac7e49b1c204edb09aa57a0a841e25f6b9115041ec9347d7e4eb5)
(batch 7 8 13 0x1416a9726708f82b1c25a93638fc7a95c08940c951d2b849d266723a62a6a3f18a5e95dd60f778b14619af3518705ada0c40511584ce6b91e24c3d532498d719a769277bb09aa6703d91d768fa080ce3baeef7270c31ec93338eed7828d5584619ab0515c1ee671def64983ba4daa2bd054205745926d703b64af756d056197a5d9dd271160f73dd6cbb3391e0b3aee3aa52f44b54a5ed6cd53b91de35f))))))
(branch 142
(batch 7 8 12 0x7ba6e4de0a4dd377b01bdeb053c58e05f9d52e6095c15248afcae7b12e5fa2dee0e14597e576bd2c12751102515374bbdc7ec141bcee9b824daefd4f42a64af72cbc42060e3d4937889b99c4f14a7abc5ee2045b18d2e9bbd83c6a27705b59d19ba8929daf1098bf52e54936b93b9754f5251259ec657ef713a2a5191e32509924d5252bf452927053b816deeb9275054bb5e975f)
(branch 156
(batch 6 8 11 0x296f53dca5862bc5197ec440dac74dc638c7419bcd7050b0a85fa7a835e9641a6e4b89b52ca5bd4de9312e37d6e0a27af14155b05dd172d4bbde2353)
(batch 8 8 14 0x16d3725c076bc4ee6064f5f92a6e8fc1438497769fa0aee15fcd43c4bf92849bc49752cbfbbc4445a6a2127ecd52e9ba0e19cc71bc1fb5f9398f5b47c93aef4b828f11fa2baef4b56e228325a1947598878cc5fa1c23ad8552152195436141c22d5270afe4a24aa592eb98c97713a3f41273d939162949392bc6b60e1adcb52e1273d093529432514b2d3bd7e0a2c3191425fbf4b502764a65466be2b83b8ce9315d420bf25dfb5fad8e13a4385425acc42853b2546696ed11649407bb0a85c2fd4653a748a13a58f059a8495e37756e22d7))))))))
(branch 125
(branch 136
(branch 151
(batch 8 7 14 0x1614f44f68a989c25f0d59ea32067a74cdb0dcd53928671ec9f33d729b13d4f93d5fa4aeb0ad9269d75a625c9254b4336c34529c4b5355158a9d25ab9708afdcc9d95e4587953936b96785299b416ac042f892a5a6ad6d315cc6acf496ae5ce5e93d2f54ebb2ea9a9726a8356cf3b8c8d51ab599e8d51ab3d98ce433cb956dfa4b4fd13ebd2ee4db541eeef611cea394f5370849d6c4f9cf53758e12f56965c53d7c1edc207767a6dfb73a289307b4e8d50589ec9f5cdcdfa5ea9e7755)
(branch 155
(branch 121
(batch 7 7 12 0x62cb44a9c34d514414b618b598f882b153149a6c3f4c549d3c335fa628e15e849b1509514cd33d3624e9f3d2ca3f6523f41a4ee2bb367a28aacbf5052ef3d2f44f4c5acb363f630259dd9e2fa70cf531334c5a7d6c0ae3bbf59e0c5849c33dbb8b2bf5354f44f565bbcb69f4b)
(branch 85
(batch 6 6 12 0x9e99a6789eb35092e66a1eeb91311b8ae8919b3d7e84797af73341012b93f533ccf4274952f53e4ba25c363172668b9335520bd4fcb5c34f05f19dce13c6724ea69b0673367a0cd7b99d375f)
(batch 8 7 15 0x57a557a449054f58a4d880a7ae1213254c696932c6989c2a73dc24b35849634968a0f7339264fb15c22c745385290ca63cc5fa0b2a02e162a4c4da9ef758e5a1268093ee14267ae70ee4f69613f3d40428afd7388e8315c295ce2ba2c294bd2593e27dd2928b533602775789f125488b54953e630e94f54a5c87b963311064fae5fa1227754841bf4a90ef5f66892a7a66a44a77092c328f27499a0cd4f496fd418a6af0ae4f4652bebbbf49ecd4968bb1826274a7a4f92ed763a7824a9d8292a66a4458831d8cf31503364a77b199536cf)))
(branch 143
(branch 85
(batch 7 8 13 0x2e6a7553cc1ab55a38677387399ed619ea69b13d26d4a1ce9126d017ea3214a5e99ce7708a399ce72c44b8cee104649b4ab54ce4b9633bb38bd2e4e77b89abdd470d53f4ca8326a98a029728ea98674a92f3d0d54b98e33a6c2ba8f1966d8c12ae70956a9ce9b3391e106d53354eeb)
(batch 8 7 16 0x4f5314642e4e1244f6384a52447b3b870952d520a66b1c32a9c97630b963d3c20a9d5dcf6af19a12a7b63cec19a3cb547763a6c24a4a9728f639253b83e96c651dd4e4dac43dcb93ae6a8c853d6358555405c275cd4b18d52e66a62d14849d7254e89109d35602e1067d3d062f853d9e9528cf658ae498a02a512a514d514a6acc6020b131a447b19d729b7e818aa53aec68313652aee7ae727a16326ccf473d92e0b962af682262fd28d051c252cf5ce39c929dc5ca5d62f30b97ea0a3f420dfa828e19ad84255c3551c33db185c94a62a0c97a78b1176809dcbf19d3753))
(batch 7 8 12 0x4ab544ec2f57319a3cb47581e4676aa6ceb0ce17a630d5b197a673cb8573a3838696b09464d9193848cd34f3479dc9492925a3829dd64dd7ce1062d8d4f290eba3c967a07499d72bb0b9a3ad71996b9c46676a9827c5719d2b3b39ca3a77199684d93d51e32d52f4e19895351c0a54ad55614668f3b57c2cf4757e969da6c5e9755cc5d716b9d2c8ba3b864a93))))
(branch 138
(branch 103
(batch 6 7 10 0x26ae70b9334e79a94f632bc47cec355ce9b139405364c456a6e5216d58ea7095153104f94c57b0d3e6b37)
(branch 115
(batch 8 6 15 0x1aa5ecec2057a82d0424d5b3503a9e74f63a760c73da448b62a94262d54a57615d5f9473b13d586130514a2033b05aceedb316a95620262ced035915a62d0480a63358f85b2ed269b1264a42336394d1502415354a66e9dabc5560a9e8d5ac961948232bd408ae63a0c1255fa32815e9ec17b053397eab17655a7c20ac5408bf558c52b65293488356feb0ab73115b55404316c280c142b976e9080bcdaa55cf54a14fb5aed5b17b3b1273705da06b649ca55f27)
(branch 121
(batch 8 8 16 0x1aacd1464cb142958a4d852b14cd20298a6daa19b735ee8267136102389facd081669469b6a81b5aa9b58a5c0f54999c47a08264bd8fd056529aa097a933785e94b5502f70b41b5cc54fac8296c30113249b160a6a8d59e9631314054a5ed9458d3147b546a8ce935059a0795c898d657a8f2642f4ae2547112a5e94a6aa025d2d88e6f08f356be529326318e17c4703711dc66f528a0b8cb95e82bae65c9bdaa7b51811d2a5ca4a24b47079254bd5ca7a56d64518f2cd2b93d4c4a0c9471584b9afa3d6219c2f5e2479aa5b079318de0f33d2b89ed842e52b6bb3aed3f27)
(batch 6 7 12 0x93aec4dafca395a5faacaaa02029ec3194f5aa28b194f45e99b61b9c9e8e19b4704dc0519232975868f63136b1cdc06e33d8e8f275584ed1e2c347559ab274dc126c5b0d4d3f05))))
(branch 143
(branch 103
(batch 7 8 13 0x41494a0afd3d44060b191ea8ca03351aa27a92b86529a844c24f510151cce3b91ee182856c2535029522771edc3051bd8c12ae12e4cd9a82b4f2fd848465ce913cc52852d4d22799dc48a3e0b4f20a20305464829eeee798fd3d44894f05a9abc82836b550906ab84db05254791c29d7389e1ea92ac423c9d204b1aa6bb70c14334d59ac6466a0b013ba6c9a9fa8c9ce04ea54797eb9d373b)
(branch 121
(batch 7 8 14 0x1fb591ecd512d39d4a284b56a8354eec53da8c969394ed476ab34028cae811be4ecd24eb926daa4b533410b1668a3c949edad3b938f51ea628de16356ccec53da64ab0c548820dfa913d942a524e7aac4e79492d135b0a8ab68f6a52acd5808c53d4af26d4f1564e97a2c29d6281edaa677a89d2f4c5578b1354ab66c9e8305)
(branch 115
(branch 140
(batch 7 6 11 0xc7849c30501ee4f478289ca0b6b20ab6d1e76386521024ab866ad514125b474f43d90a41cd5aa04f6c66717ed66d20e0aab09ea8ae12e6c641682b582568a9eb8493c168e0ad4b922122f7b092ae19a82fd227b25c48a8e76bd)
(batch 8 7 12 0xbfa2d8c252915e9295ca733b01ed32c5b08b0d0547929255584ed05611519298a910495372d6aaec4ccf5c212db0aec939275d892dceab4152c149ea4a27b634193dac85fbf4d5415250992f5fa6aa4aad948e124e70cb505a09253f425545555fa0dee192ab6764f492a6c4944f60a92d864e8908292b6d2f64a4965a24a81a28bd9eb868f091619692d93ab207b4ab842b5c22c32d8283da75eea514a4d8255c29b5f97275aae6a0894db545ddc2849d62c3735ac6ad764e9d0e16282760a9ba9cb470870cb5322fd56ada092515d5064aa2a6a56a54a326a6a9c2bf14aaec167701))
(batch 7 9 15 0xa3c64bf0bd9295a555259d819cdf672aa15c6681c49566a3daa670de33a5ec7478c82b4d533afc1aa66d55670f347b192f3b80b8429ecd419360ce9b49e8e2a6bb8536329ea4ab0c9d3b26ce1a399c33bdc2f4cd488dea3a5ec705))))
(branch 140
(branch 103
(batch 6 7 11 0x29caad2c21281829c29a92625a9ab857294abc1edc209ed54a4356127aa05353ba6c0ce45b554d53a533b)
(branch 151
(branch 94
(batch 6 5 12 0x4b48ba3976e109348813b05489ec19e0a9329e8e28c935d856d4724ca73eb5491125a39aab94fc9c4f9261027b24eaaaf0d5499727194f3b)
(batch 8 7 16 0x51c5f85f9f43b94e6549a4475a7cbb135205d6a394193884aed474d859cce819d812cce31c9d3b16d4e1d755404aa89edad554eea29487a99a67ada032714d4a82fdb5ea98a4e29a7522d9a4a4af470cd9d8be4e5ea9726a4f8a112b016690184a9d26d51253564e7592724e84a4c2db47849d6d5829279482e52f5b29c9cac676e70f751c378ad92daa1ee9d3ddad62354b9254255726a8964dd1c4e9aa4acd53e58426e8ead93a5ddb4a70f6629aa29ab505a99d4e51b555d3e82aa544ee9aaeb15354e8f796a7d02e1))
(branch 115
(batch 7 7 15 0x3f5aa3ae4b4110551503292533b059e5ad5496122cf254f5c282d1c6a849522f720d0104b3baec48976ada7d023f419dc2d5275260f73d13a3ed852513a274c72ad225fa38584b9d1c934e97b051eefd1ee20a93a883daf68f25a087ba0b6156d479484e97e51d7a7b27c579dc9d35)
(batch 8 8 16 0x6ad8dc305062a9dc22d76105b53b542f4cdb087099a676a85dd8563730fa5eae624abd3853a274538f65e9f5aa17b73a2a7e0b2709db0a52ada8e2b6cd4142729549501afa8e671c280afc8299a16acd80a9daa4140ae53b568e94d2d7a20aa71c2ad58947053696d5a3b849ca8f0583823e4a24abd5b45b6ad1c37a8e0b9d356d92a6b47a5a556f5d43781e43e8db25a68aaaf65a9ad2e8eb7ac42f4d5a3902b7a8c5cc5e8bd49d6d01092d857b4717db0ab6b3819d029d2f6e6a793c153f3b15b24d4766ace13da3b565224caa84f91e472e6671bc5f28283b1d1e0aab))))
(branch 132
(branch 147
(branch 115
(batch 7 8 13 0xbd4f9c3351052e4d52fcf62f53f3b26a6acbc1064b56ca45853d5ea0a928ab1d292af66a0b996a0b614d53d4954af715b4d5554955a13a5ec16c2202d54f5052e7255fd1c2025ea649f378ce405253b852c14bd41aec2549d9e8ad25aaaa553713a56c05aa3543557f3551e4a2acd54a5fa93)
(branch 151
(batch 6 6 9 0x4b602e13cc79a4ca39c279ca424aa52f6c2b3ae42f66a093b2dcde617349aa2f351ca7929254d602d5)
(branch 157
(batch 7 7 11 0x2b2f33840f22cb55406e6e10e12f4b192bce969302fccd80d852619a8f099b2a8292b8de694925829bc24a8f7997f040aff05b0c9512494bfa4af3b2809e2da3ca719dab5517a23c16ee6936a9572570d1cb0ace58455c14d55382ff05b0c968e2c32d4945f56116cc592c16b69f)
(batch 8 7 16 0x495aa24ad529ee608f929ab614f808f19ee76192d8d57052aa9280ae33d56e6adc950149811e9f36c953db0a521619e96192d8d56e11012666a2829ab344d4c53b8deaad649a96252cf6c64044a66e9e9375e96c35525137355614958a791654e95e951c2cd2b8912526aa6e7949459cdebba6ecd2f46f4b095336ca2b83559b01a0dcd260a5929a49f3554105cb55252bac4204ae4f8dea31aa5893f05044d95aabd0d5a08a51f4bdb2a7a955d85fee2b2cb535082d857fb9d54103053780cd2f6c30536dcc1ecbdb0d2d1f2506fb1ae607b52962cd2f51eb5cf68ef3))))
(batch 7 7 15 0x7726d62f31633cc9370ddc0e1b1b3eee15b4fd8de7351e74d17a3a53d415ce94d4c738e72ca2552617b655154d0cdccd568ee19dc1c15ae175a76386e602f4cd40d854aa3b871604fb560a94d1cf30eecf3dc79a0a94bf4a99aab4cd40ce37d1d365293e14347948bf26c2fc9b45d1c9f3dd02e136851d36f33844d849a6e8e53b558a3cc4152638424c6f26d7667bcecee70e180a9d5f2f))
(batch 7 8 12 0x3ac0d5279c38ba585b4a96a9c26f153b699dd70528e9c84abc42548160ce45fca4162f1416daa697b4770822eca94ab5ab3b0499e696588b152e8e51824dc33904793a9338e733b5442a6b1a3ce335536385d6386774782a7c5152957a624a67628e94cec2a294db68eeb2ee0ae7))))))
(branch 131
(branch 157
(batch 8 9 15 0x15c4aa328091d20b293554f5f07897b258283855382c95da24a4951f058e84ec16026f0a7255612f60a22355495aa494de4140fb314056b1d3c407621a3c931ae9611e6ad2c6f829e325709451024e8414ce81254796a8df518ca7cbf1da514ed4c5293146a98a82a9c8297e40c063a9680af4745a04a51bc6aa52a9a8e17b4723a81a2b864a1165c92a53ac46aa0a9f8cb9c4656a4b88c92c4f11d5e9bc9700f2a78cd7c6f4063a17a6f57cf14064a4ba7e0ae3)
(branch 117
(branch 115
(batch 8 7 15 0xed416dec1d053d0c8dadab1114b41420d4e19d275f05195e96282aac1526750a52f67a5fa0a19d268b9b88b2329329cb7d0e8a1418cc154b14e49a2d3b1d093608d52e68e04f98c9326daa3b57383a084ae0ca3a3ae18881d68e49880a56225eb8451e82a8a0305a9c94a08a1c056d4c4202c5a5cde3a27431ae495889832e23069576c46332d27a76ad65645c6c74527a92b563a0d58e9bc6720e8e60e831f1da24c9eb54bd3b66250845922409264f60b1d6285fc74c1cf50530ab6d16324748ca3a629514660a811425ca3241bb6864c53da981da5edd505a0d1e4b29)
(branch 79
(batch 7 7 12 0x13d404de4180a7a9d2e627120d015ac7424d4782a221e2829bc20a6f6a9e34b06324e975370c9417a3ec14cd474444ef4b24a4157a1412f64b0537a0293a9c9c282a6bb51d419051da82a0cb9256bf19)
(batch 8 7 15 0x671bc4a94e9293d0a982c949537906d511d82af429680ad63a92905296829e32537b842fe6e20b371314f51915d7e0accf519829bc572fe6f1db1849ca98285055192854a4e6f058e9bc92afea620a769053b51e3b52763037a560b390e3378ce09d2bafd1e27a6f4980e2e3829bc6708ca7b0537a4c8f9bc76be4653708c95dda82874cdd0516d4f63e415271926e8cd0e3b6309382a522053d13137aa42fd3d2b89d42d0e3b5f4188e9bc0de33afe4a19e3a8b23a9292578a0e8ec3)))
(batch 5 8 10 0x578ea5d176b09b8e862c7426c6f137378e86f8f88e9be4ac31019b84f5e2a8a037b92a7e0b53)))
(branch 143
(branch 117
(batch 7 7 11 0x673b519384464bf8ea8e07748afdc2c309576b9c0de2bc756a788c55143c56a629022fe8b1d7389b9e31d04b3b8ce378772558ae75285fb9ce114170b3424481668bf7384dd05e71d55c04136ab14a58bc5e623ae709ba09ce5faae023363311)
(branch 128
(branch 85
(batch 6 7 9 0x1362dc9b82b04d506f7e9369520aa6a82075338be37d042baacc766e96d8d36cd096c74d51c3416696ead)
(batch 8 8 17 0x19a4ed043de0a4b84156e7b90537dcc829ee6696e78cdc978e93720a7710566a5c4d56b9ba8daa12e5199a6f51c9918a8299ab70b54c8f1414cd5bdae8208ea6a6f16d4104749a811f4de3bd64636aa8c0f31d5056ef70d5b5c15ce9b20a4d545475ce4d44d55973d546bc149acb41469b6ad06b67b01bed68f828136d5294df053b86f17c3c54a770eea320a11d37b54b951a6dcebb1aa3853525c1635ecf64dbf6ab591455563a6a8aea37399a11d37c9cd71361e2629366f529aae709d739e2b711d5b9aa978281eb27829bc3d505379cec50e725d023db5439d464bade833b))
(branch 113
(batch 7 7 13 0x3f5056adac8e8355365d8bb26cee5b9bc5b1625ba5e0af30056fd4a936671bc9782817c9719e7b057985ca331d3cc0f12c52a50b5d1d9ec16d6ab0ab3d4fd8ea32798772dc18d6e970334b9bc0f337a5cd79eaac2fdee6b9ee0ac3028c975caddfa798d71bc9705f19dae4baac2a31d1ea6297eda112ab92ade0b3b)
(batch 8 7 16 0x27627673d653d2c5e25584e957414d420cce2ad6e19c53d065b9475b4eec23b9372acb74dc940674d9133720c95b5cf430cb70ee5b9bc2465207940b563ae73c4336b21bcb716ea31dc8ecf6d7374d848936e70df275d86f0f14db9c585733799c1bce74dade76c52c2588b720d421365bd6d35a081bed7414a48393bd60a25c3b4cd5496eab07ea549719cb755c145ad56416b64bcdc24aab7b8b75882dd0a4aaae7af108ea3c26d6ef1b982c25f4e9375b5ac30cf64dc141729b2da55ce0951fb9cc316c1f86773dae6e1eef1414e741b1622f3))))
(branch 147
(branch 117
(branch 136
(batch 7 6 12 0xcd4946189fa98adaa64faacf16b8c30b730cabadafc55b5e330500ce91b0a7d9a29c9f5a816acd49d9de65b82f8ee4ec15ce0c69d0ada74eeb723d7e282cd12a82a2433526085a2b3505c192b190952459a4eafc4659a4ed1db3a9d5701)
(batch 8 8 15 0xf12ac2dd4e0b724e96d554e4aaa88327cb7a1bd5370f19e89e9e437d1d6e50d3761ba42068a49a6e13e49d053779827c93b9bccb7019c77506d69379cdc49d4e0a38d7e78943132f1297377385b8cf672fce309319e0a06749ab59a5f9c6910898296ea755c0418aaee0e864b54527aae9435ae8b1d2c32f2c28ea8aaed05c213a8ea043551d539ae478de067adb54d79781237d97ad6c557dce9309cd6cde56d3720c9119d26c32760e2a0a4c814e95b50e8a254a756daa9f0809bed639d2653aac8096726e6b93f4b49858b5c813149d0274ba40dae6f1d13a9f3546aaad4e1aab8a7c2ba6748c0539adade0b19))
(branch 121
(branch 122
(batch 6 7 11 0x1c7412d69da9694c244f5255da7641851d02b2d84b1a585464b6753ca8849903515060252d6b37b54a5ca63b05093266822963aa5a0ab5)
(branch 128
(batch 8 7 18 0x4ddce024d6a5299b715a67aac96956492bc43bc14564f1416eeb596d233726e78a82126c73dd9c264933c863a4cf127cd615b5d414f148d0e3a15d82d846691d415354896b3788d2c3567a31cd58e84fb56862e51d1058ad0ce31726a9c6a55a852b8d055080ef05a2c75cebb1413c5c623af150505b38f111d1e31544d9c19a7b23b415a9e2e3aacec23b3db5888a7d6522a7ea0a66d051db98a0bf44b622f73353d4142de7b1d27a18f1d48d2e6e4f5550cda085055b1d9ba0a15d8adcd379edac3353e01ba7dee49a44bbd063b4bb3896ae602bab6cb4b4153d48c7686172b3a3a66d05c6ab)
(batch 6 7 12 0x2529ad2d1522a0cd2b858af4cd889157ea4ed6505294d696ab14af10504cef751cf62822999c5f498a89c412f49d860a5a66ea3c2696586772505f19d564ed372ae12e3)))
(batch 0 5 0 0x0)))
(batch 7 8 12 0x80ac60776196ef5ada3b051627080ef6735d36f53160a0c752b844dcd5ce0a1d2d6b01252129a1b5e4a6296750e03052aa4d67a5be760ef4b26ceb5be86e712582b8e3a35c5298f0115b14ad731e03050ad99c14b5b71b5e02b512d7a82b64b40b34c72e49b80a5c2ec67cec7e936518799ed6daa63b9e2af3)))))))
(branch 99
(branch 137
(branch 121
(branch 65
(batch 8 7 14 0x6295b2d1422b4b7648b72e57a4990e15a62cb4d3410f554b0c5058a7a9428d0438aea97ea0a044a1d52930fd4451d4495d8a19efd2f572036a866a8eaa4b97a867cd4992f4873254156815c897ea02a916e44b1492a3ab90fda0a6a82a840ff9ca858630571595015463a476b212d50ade82f512d78878af4b78e9354751a4b53564ab4d74b17a568e392892ab4b778a0a505354745ea6a648de5bd94618de1ea80a232d494af6fa5a2c172a33784d55b154949a8ad224debd35892a6aad1659aa9651af4496236f2b83566aad0ad9aa8450a359efb)
(branch 75
(branch 142
(batch 6 7 9 0x2a527014ec8b29685ade4c50116e52c2c296164696ef145ab4202f15295a0f156d556714b31858a886b56d54bdcc676e3098aaaa571814d4a35cc55585816f55569ae76b9)
(batch 8 7 14 0x5654a5ec2cb17da82fd1725e9fb3510baca82f10beaab7b15a295f664d961615b0b216fb2b2f19d8b9284ad9a82f4ad859277b17b56cd45cb86831511558952528b1080cd5417ea0b4b2cab7cec498d75b6b85f13542e027edd42cb0b217597da020a5b2c066a584b742e828b569414d405fcace55b9aa821fa70ced62a17a82b4a5aa830d425694a5bada630b08d42cb1aa87edce633b0b1296aa8b71cb44392d505353b8932b42b5317ea5a82cecb9ade569153f505bda2dae10b7ea2d720ac9c32d4d541ad9adeb2f))
(branch 125
(branch 81
(batch 7 6 10 0x1faa10ad3784058a569bc775d82b4c53296c6295a6f85a9456e7298a163152742eb22b495266ca3f4c514262972653d4ada08576e6adc0456cc45097256d866b1508d354579d87ecc5392c32d056b2662b0ab315858ff22a7eb248126682282fd4962289)
(batch 7 7 13 0x8d1ea46a84a08549bc16c6f8ac2eb2101369bc4b9aab44694a0652265aa5629151595062b313d4a0cb5250b64c501122576a93252cd55a870de0919aa82571bc92a6a8ab255a5081425721dfb415885ea2252b143567725b7856cd4508a12b90e2b4a537b142948e3ba357614ac52aa2caa54d6c2a0ab2ad0fdaca6a15a57bf82962b653f511bb8ad14256a942b54a8722ab1bdcc6168b))
(branch 155
(batch 6 7 10 0x1432d4751ecf062d665a28c62a4e3a9a9ac3b8b2a73052031d358c34451d11ecf23a932dddc8084996ee30a52dd1649b160a5b5ea1eb659a862c063b1b)
(branch 165
(batch 8 7 14 0x116ad9ac052514192830e6b39504da0bb1ac9346ce48581ad274fa0c9ca0c958a495411fa4698b396bc14b2a82505352b2a085b5719ccd559504daf5508a0a3511202a314123d2645946a1628a141415cb6358a580a0aa3282b7a028b131405416491a936bcb416e8b23c931bd8b1d0d65c82b4d6c52e42958a6acc5764746b06f62814e3a6f12d2556aed1e2e5011423154a56c9411a5756885a94ad6288e94aad80cb47e95a15b0b9d82b2baa961635ae4d78e822616ada0cc5164942d94a14aa944a3c92a5a8e92d4951d2d92558b5d26f1)
(branch 55
(batch 8 7 13 0x2629aa2c2f4ad8a88f22e0219b152f4adaaa4ae3141546768d8176a1b3cbc80c7452c95c62733b13952849d9e5e2964ae3628a091b39176459266d047cd52f5294226aa15d96ee31414952f5d8d61c652cbd16c5b9c14ad852aed3b42dc6276272a0d6d3b20365b9b160a0a380851cbcc535d6c4692647aec0ef5585ae68b05dab7733d4be08d62d6d1f3b50cb41424794afd476162b44955a771255697c6290b56a3d7606bb3ab4474ef7b0c91d91f3b458a92952608eb3a2c5dcec18c472943b45dedc6f1)
(branch 185
(batch 8 7 14 0xa10ee2b84156e58a846697ac90629eb2d2b8f53156e8d35a8c58a5e1aec92b8c55b9353248d50a2c2962a12654af5016b9fa276a3035a1c579a880cd4fda8a2d5a24c8f35c2354a54b160a1c3153f424c87adcb414a9321e72b08ef0515a7e95b9683b916c324c8707fd4539aaac24e561545ea8d82cd48a9fa23c7a98a8733e5a23c62a72a8a1e0a272f538c45926d72bcec112571dc875191e21c571fa56b242b98a46a05162a4e13146bbf4359ea8d1b5274150814ac52b5768725e0c51ae6299cda6b23c899d8875da4c978c52e4ad9da2de25b)
(batch 7 8 11 0x1254b53552a2d3b22ae327625b010aed7458cf21d1ead0ee234b12951e202a52c5ae10e47a9447a8d8b05057568ad71897d543bc2cf553cb0a6b432da59421d1ac5a7cee5a0fdaacbcaca9eb0cb47ad442a28d30deaa7cd4595517a98b2582856c54fd494314f5468db0529e9dcb682a1))))))))
(branch 127
(branch 125
(branch 150
(batch 7 7 14 0x16554c2b4c6cf0a9286a602f55b6535aa4a51535317cb3c2d0ebb0809af77998ad6a97a15b615553910e62c4443c061642c5892ead057b7b5e76a302b5aa58c66de11c8314d760b9b095b5350c56d5428b671f55a5c82f4a5b2ab6aa2b672f12ceb0aab11406168b0335d8ce29a6620377319550535685b17d7699a1daa16c16d01549d411a333b90ead031cd55a2da0c2daed9e9b)
(batch 8 6 15 0x21c14a6adc54e22b43a9a2c20b41bd8a8c1515a9a6c88856aaa82ded6d56e83334ec2875314342d5b6580821d5ad52c4bd0d53e97a0de8b56c2c54d39bed0c06756d4d5d5c4876a833d4d6564a6e2a88cc4ad9365d85eae4316cb5588a628ca022e215b71adabb1900af4f43ab5aa52c042f4d78ca02146459065721c14a631d499458bd419414391a3156d84b085e9328b21d5a13656942a52c4bdb2cc62a08badc151508722c8db0ab4f509b85856d1aa705143ab420d9ea16a82c28b8aab66d58c667335))
(branch 65
(branch 77
(batch 7 7 12 0x18b5b02b55343bc5aa8886aab593314143b96e2e4ad678c50338dab762c44c915a629d25b5eb410957496d62c15772d1322f8266a64717d6e3152654d9e2ded530cb71d28087a9d3719c8ad35662cf09c9ddea62a4e971d0ad284bb6783a51a6ab3e32828f504c8ea8297dd24baa42359e3aae58735)
(batch 7 8 14 0x9aa0b3314e67817ad749aa426af5509ae5c9ad874b15b6285bd554f2327a91974ce4c58e82f5d2405414458aa9132b7062a1cb7a9ab44147ad06da62a845195b19968316a6bd0f14657a62c744c97b150bd6295ad5988b0c145e9871925a30ca1096a354256b3e72f59aaec5ba3220ae935cb90c32dee2f5a591916ebb968c9056adcfda9af46316e7ea66621195eaec415424bb0e6a8b))
(branch 77
(branch 75
(batch 7 7 11 0x4147aa0a7729c809fa569933105055a46bc62a283554060b330a5808ea56cd45bdea33d0b2de0207585a944e50152cd55a0313adc49564cb45699e10a408569d4819694b711d253c16971d1552b68280887978556def515367a165bc0414142cbe875299ead202c9968828468eb056796ee91d25c8569d551679335bd544b55567d0e3b9b)
(branch 165
(batch 7 6 12 0x5deaaada760a1aaf198ce4314c3ad83d51a569ab3909336c04c58c9fb350e9789353259e2e4ad296e2054ba6cb6782c74b088ea225f21d8a3c55ab389abd4d509d96c629aaf143aec236721395c50ef16aab42ab7178c76de6482e31d505e2a533cc90679dea638616a180833dd339111629d23a60abb18a528a550c04c9029bc46b438c6678cf80ab6cb2d)
(batch 7 8 13 0xb716f018d9770512f80976f108298e365da340c53c8da46add772d13ac92a229e0259d615d8e923ac51c2272aaae4da33e3b1946836cb446a164999c2a6f53165a46aec1264ca94c596c05426484bd1b190d51c32fae91af108d4448891a5193287628b0b55ea21dd32d052c165e9a849a865b01326e65b)))
(branch 81
(branch 55
(batch 7 6 13 0x8cc2c628e11357ab3d428e9936725c277397498a809922e28ccecc92f55a42cc58ec1c9da16505195d82c458c66766b2ed0b3255a42c2333b5e9c2649ac4667685a2d2a2b411956ac4c99d9ad3315a8cc2c7a95abb5097c23b073584b5c2b92b6160c35097cb92b5765311d0c69735870ae616127193f450c2d1677)
(batch 7 7 13 0x20a64c75351ae5c98a3263a7ad940c55965ae13554264c0420e2fa02a19685f8cc2c6b91d6294e1ae8eb14e90bb538b16b8bd3858b194682768d7eb5d923f428270cb5ea35dfa62a244b5eacf4141acae2f90f155096c82a3a7a87735e5a0c58c8937eb5c5f9d84450162cb4414c570b5c4291a630936285e962ad968236736f8c99211a31526e12c5af3b3582025f628ee1dc5f56cb462c661697))
(batch 8 8 16 0x142d71426b142359bd0b0ee14a775c8be15c5f509051ac576bd2c474ee6b8d72e4574584c63a7785a5c2b48d50885ab4be0952860a15af53a5198ece4216ad78a333105095a6d8ccd404736a54a535c56a3470a84ae378bf2da585c98aa92b4628456328d568cc14af546511222113314b51152bc58a5697c1154b4c578a944b54a89464b6d74382ba2aa771946af4c91c28ca2d4ebb0d62d8771acce5d888c64384d701474bb628a10a152bc50517b1912d474ae2848ca34222c596a2a8ebc4b6bb6b94e93)))))
(branch 133
(branch 125
(branch 77
(batch 6 7 9 0x1614c5772d14a202a556ce429a240cd7618798d4e731508d294b6438ee454244ee22a5b43ce55a27280a94811d53315a40aeca6cf)
(branch 103
(batch 4 7 9 0x8096c0aaa6b15bda1c5ea2a53569728f)
(branch 69
(batch 7 7 13 0x1192844b535294eead0295328acc55ac9048d56320651e477b0a94079bfa94a63bcc5195691105855559662a529ab572bd15a4894a272a12b45689cab51566cc59220b194c4ad0915694a8292a5cce5626f16156aaa0329b66aad2949d1199aa22bd3f6620a57883c4f2a55eab50196880cb4ba0eead07eab4ee2f97f29ac67287)
(batch 7 8 13 0x15ad5234c92642b4a92d97e2325696d7a22ad504d62aadbdafcbd15ac529466870bf1ad9a8a8ad0972455a889926b15a775e8a1224a56a856c550505559abf8a95ac90b9b095ab1033593314057e62a64b095aa5064cec997ea0a276fd4154a2c4818ace4de0fd2997ab920a17d7a1425f6ac647718a891aa8a97a56535162fd50429c550152ab50ea3))))
(branch 120
(branch 77
(batch 6 7 13 0x2963a0b6bb0bb969aa8702fcb5760db2d06d96a3672b762898a5a8eadd5b4b20a0b39ad5a5298a430ad31486314ad2351d359d44e58b055b9c215a9cadce143a5c6a8d5439fa8e992bf)
(batch 8 7 14 0x3858a5c84cb555a1bc9695a478a52b45e95a8f2db147716252ae412dacab5aa2c32d8284a95ab18aafd0ebb25c4b80ef1d4b90ebd0259dd2efd5cb0c38c88afcadaa8fd80a322fc7097ab98a895176a129405729a9576c517a2b3555854a5b858afd0ead0a55d8b156816c4724a94ad5eae46494b01968fd3541bd8a7e9c6a517e21cdead18a56adc5295ac902e4ad96d2c975296ebd9882955a4bb8c5697a5b811e62bd4ed4ab91554c55abf8ea2c5292e17a48aa4b70791be0e71a942dcbd35a5d8a1f46a9c248a84bd4757e93))
(batch 8 8 17 0x4bc140a322d5a54dc65a1424ad960a9aa3ac914a5c98a56a020d54d6aaab941adce451c04e13785894aad4069614b310cf2dd37010b7043a94755899ea322e72ad02f8b2754d87520512103395eb1412a56ce562e34b80974dade8250b160a1bc9b08f67850e5a754dc05920bd3852e2028eb84d51c33137a8c445c29b1c236a6a12ae10ea4b5c2989556a95b5566aa180870c043ecc470a2445ac63a935fbf519)))
(branch 151
(branch 120
(batch 7 7 13 0x5b87735c5498abf82aec35d767186a98abb5fa4ca70d7498ae438ee0a13b95abb38cde5388e2b43f5926aa4cbd3857e8b0a16b972970776aa0a708c95381ae7256a3ab7324c31dca74b8d503a4c582d6ebb39325014748e1aa64a1d7e9b)
(branch 122
(batch 7 7 13 0x9b70c6470cd44156e4989b6ad048c936ad043afd364b4972fc1faa13157e4b56e9b708a0a4d352942047d3593662ade0a050cd63282a6d9f010a726e8219f3515b4dcb5420c35091b6d5741755098b5b5198305b9ad834bd6c87235372d708294de1dc8b50b0c62a8c155529b4b65ba6c314d656d369709749a9e0b392aaa895d555511be0a0b3c16a2aca6c8c919538b74dced2e2c57f1d)
(batch 8 6 13 0x9b0a526d6e5fc1426d9e1dcd718a4aaec08d1bceeb16196e8b1ae9729c4b8444ea40aa4bb678359394046db991d6e9b82ba403ba84976bd6ca8ab71945856a0229d9212ec36bdcc416b656c2db515552ea72a2d79dc65460de2aa6ba4e7705718ada4d7e0a582d9c3a60b1d2b5011c267d54c905094a6733e728099249dccad90115588c65056790170867ce51d5b8a764a5c6a8aaadaa164850c04c949afd36fd)))
(branch 157
(branch 103
(batch 6 7 12 0x13611abb26c6d50ce5c2f5046a6e3a2342c32d46aec46ce45693613551d3d5506b16d464dd449346c75eb19324fb)
(branch 125
(batch 4 5 9 0x64a6ca31461675b66719495926ba7305)
(branch 91
(batch 7 7 13 0x2840da9b6a91ac5082a3a6b6291f23a4151d62a5d3611d4da5dc6fd02728d2ecda8ea6ca305197d76719be0ae913607d358dea324d4213650cb52e03a8da97a0a6c4b51a0a1235364736aec4d84e8da9b24ca3508de04736a6c6b4692f3982859d1f4d8def12345c536499c6974663af5)
(batch 7 7 13 0x97629aefd19214ac535c46562e914af55d852bd4d7232e951c14163254660a6b9c218a8cc1462a5c6f8e88ec95196489c9766d3045f976b12948c8a716c9715c6f9c836afc8f06d5f9bd76e111e0b64ba9c8f1bc9b709aa0c1709ab553157f1d7a81b51ea1294a90677a97e9b35c2feaa0d5acac29cbd4d7968bf1bc2fcd7589526d08f58a964b051255558a5fc4411eb1718f54d9195fc75e293))))
(branch 103
(branch 142
(batch 7 7 10 0x56a6c465464d88d5b977051198097229c2dcfae9064c054e0754b92dd29b24c23d5a5c85bba53753a5bf414eb12b51914e4655a489ad4608f56c657629c306a2a55643badc0faa74996f190b7296aaac89ca941d47eb7a58aaa9559c1a5d36f5)
(batch 8 7 17 0x6193630cbb06d9c9772d27542f53240174bb4a9dd52c30dea313a16f39469869b74805d236daa15dcb5ea1432d7d82365da3c83618a923536e940430e720589433947906c374850a3e367d811ae99cb0d361393688346a84589424a9064dba4fb5da03779a846906106f551a025b13553bec2a4a58088d2047574864bee4a245ea3a40c19aba52531a442965a9ac04da13aa741a6c2c4a94782352d47bd4fb508773d4e92727488d1dd426d4d8e9048bd51a23536a141aeea70506196305748262a74dc0430cbb20c9b2760ae9119538326caa72e5364b4bd5dbeeef11))
(branch 97
(branch 169
(batch 7 8 14 0x27256e4e11a5092b3935c839a86f20d7620c3785d96d0e9525d520ea9720c8d4dc142e44dc75114b8a520ca10474deb1458871d536e914ad782992fd1d2050a9536e3828529d29b0a526dc6b98e81ddfaa56b86bc94e95dbc45d8709354b54212d509dc9b52aec24d525d8de142e99a88f2849b5454a0379b542a941ce60a08b3b9064ddc4304a92953637c163af5)
(batch 7 7 13 0x1aefd05b542bb9682dd43392ed2d4ce8209b469066b0a1ac9525b936bb052d1a379066b1525092abbacce5d21d250ce42ee4a99a3741718a5c951b465af050976b9762352d2f6721d26bc1492a6274d2dfa5c836976a10a5ce561556de99c15eb35))
(batch 5 7 11 0xe15c6f6fd8fa6cbb3a4e30709dc835d936f508fa6dfa315e311))))))))
(branch 113
(branch 133
(batch 8 7 14 0x61cb5294748e8b930c9f968c34a5e2971362c4c34152e2e4b15f8529729726c6295a5cadde31f17a212a30bd5c9ec9b4163e0bd51ae505193090c92c55a15aa3528b12f5724ddb652554172a52f5fa8a852c245cac4c92f45297a64c56aaa393bec6482b52d51c552e8e8162b98ea5c0f6b95eafdfa14a66bcc22d4ab127c2959a5c93e2b4cd15a8b15a9b648a32fcb95ec54335925894b097d82b4b95eafde33105cafd7a414b100df3b5f8955ea8d9241562cd08a9ed7ab919a82a6c0f635cd57a58a0a9f7dc6410564b36369aa5a0f35295a66a5cc9414bf8e852992a32fc932de4f01)
(branch 121
(batch 8 8 16 0x414146476b84fcc676459771513e08d1bd464f85ca0682c512e4fd0c20ca36b95928d7266cd62afb173968cd2c47b14a2e4951dcf6478de204d60b93dd0535b9a8c837d85052aa34967601727b1be82a3b9bec06fbfd05462e74192cec838aa3b2724a15a66c5454c960216e5b08f27e9e5bc044f94a15252a3cc52d9ae37c960a2c44055a548f62a562455053d51a6b17a5291a565739a9628b082ab29a9adae9f7d9412c45298b0547535404afab6c182354262a2c6b82a029f2dc2859a2c4cd84a3a82a4e6f1b)
(batch 8 9 15 0x17f5509baacbcb78dc04465fa09b40ba519839e28db0c92892af5154593609ba9c94e91371d177196188ca4b5f25c4b8dea318a74a328e8295e35f1bd193164a9f9d853af41f4de06d35a357a4da7c4792a3886f5888d5093623552c30a94f85fd1c07d9d9bd3f1953cf626a4aac41af3746936a52a42a6729a89ba354a4fa8586f50a2aa59a8ec041712cd554a11d9b84dd362f923194758a8d1294e54d36a02a17aade3609b137199d85f14226e333b4ba4a26e6e09b245d31d41add538f84ce77194b43e87d07b5283da96828ccee0e4d8a584c946b9363dc6df705)))
(branch 125
(branch 121
(branch 141
(batch 7 7 12 0x14f35c2c4d6334548da8d1e5728f3141ea629ae9e2027aa2a829ae4e11af514a2f8d646b14296022c47aa2a8d35ab4294ee2fc150e2c42a562f5212bd4148d47aec10ea5274cd5c95952d5a1ea56d650538853d4abb057a3b5c5d95a1954a87628952e45c9eb392b45062a18a50c16534f19f3746a2c1188aa0a6694d424489a94d5a4d50520a3895246a848904d6b2712362a80ab4d6ab)
(branch 146
(batch 6 6 10 0x29a94b145594617741b3c9c2b75f82a9a58e6a20a9f2c53514d52a0abb04391f05b9d1e4e9dc2419b5f316c61624fb5c8908741b166711)
(branch 147
(batch 7 8 11 0x27c5095a4ad8d731064aa8cb287b5cd7baa9074712a80880a52a5b3a0abb2aa27e862cb6b146b9af755a385190ec5284ad0629426b4f8de0bec52b50f67415771504c956cd2970ab088a9fa96d654b28d5a26aa59eca35c8a0a02a32ec0ee7b80a942ac872952aad0fd46962528989ed7a2c2a0d9d598aae6ab0b)
(branch 138
(batch 8 7 14 0xa394db5554c42b2b0c250e668cd4ec56612adaa84a88ea32c2328aa9f546b900ea5343a555a448a50611b54a2b5168728c56ac573590565628b28d722768b28c875682fa8c7b21d12cd98c2c2aaaccc6161ae4399b59a185199b41628b12f4a52342f54666962b919a16dbbc2e6246a8428dae7f99ac5b08acace8709ab5ccd35842d35b394d0eab159248accc446d556d2aa6aa31fe355414d59a0c5a0b36ce5666283569295649697256856d851b351466b97211151ab2d73fd05359593384f9aca314d0e0b941a7c87334f6c5a78a52c42c68251a35eb33)
(batch 6 6 12 0x1faa533413b3da554a7f807b2fa8d4aac87b66cce9e15935a7ca3294cd9bb15310a52358a0c52b50f090b97e95b31859eb29)))))
(branch 65
(branch 127
(batch 7 8 12 0x4542f60a7aca4d5176253190b2dbcc7435ad7b2d040466b1495bacb505a7a622aa314953d97aa78ad5595453e02282c5aac1455a6aa198acd8acccb58f65553518b050bb828a6c1556648b0cb5555357b19b19194542c2cd8aa9c559ea8aca68727)
(branch 115
(batch 8 8 17 0x2e59f110cfa9c548aa2282a6c0668726ed61414151166a12405374f15a4461298856bf44b4fd56c2515314a11117eae6b22860a2a2b0cd51166a1ea64442860a0a12250eab2b5fa8cc25352320e98ccd5115597a56b348c821d1afd88846c45192f66ab9b1c7c12da7c45196297a31417b639a8a18299319046aae322354f5c98b11056d0632284ad9a98b1566ccc82a6a1ec56cd43dca6b63a4aaa523a4ad9ac2494c642ad42629395dc16c64668727)
(batch 8 7 13 0x495315eb5c31896b90956a883ba49553d7215dae262bd43d4c2f6c299829e127a8d783c9533456a7052120473d8da9b092a9ebe99b5c05f99c659ae98886bc6421c5f8cc7c9b0a78cccc47d3629d9a26d0ea79af5382aac2e45691ae99982b5eb338c8ad8480a1a9c7dd30953cf529c494aba987a91e3e3d6669b027497472edeaa7c660a13666a9c27dfa66ae42e5fa26dab1f13a23211d36a766826e8ecd2f43dc649f0474da9e955ccce22cf)))
(branch 81
(branch 133
(branch 138
(batch 7 7 16 0x15b1fe2c2addee6b1949c5c81bd7e5cdee83550bd294c9446aaad82fb24a0ae25ed5426c872955a8bba83252a568c94591c89ac85555b28843a96b2ad4fcc446531584b24093159d755cafe26219a59206da5e9c47f99a5640f6cd6494a5eacb7598a22b3864b36329509d9bd624f97ab92accc64a52aca622eeb2d55fe4d82f972bb102b2ab3554397502b50f7fac9657fa2e7343)
(branch 147
(batch 6 7 9 0x14b2d0a562972fd0f70517282c1c9c97214ac516252ae612504912960b551aa112ad4e452a7dfb31155a0a8a17252bf4ad9a862d860a09aa958a872ad050952f8ee5fa66c701)
(batch 8 7 16 0x9f2f44059a2f44a8ea5297b635ccc45e85c92aff172bd62d540bd404c988b3666062d9ec7110b9889ab3b9682f573114069a175b1887244cd15643ab6cead8cdbd856bfccd9c835a54c54fa5c314bd489920d6c54f9ee6a028aa89c57e91b6a03334260b190ad9d9314d89acc50e276b3d154d416122e45f54a88cc42e4bf35088e4561a28fd98ab2a6c2480901464ba2027b44cb43366a96814a87b68f74b7ece6c71f2121225f12238c24ff62a321f4bd2b4fd9888c95abd3f57329)))
(branch 127
(batch 8 7 14 0x314b903dccd7211a3a8f7550751ed555293eb90f70162cb42c72996a0a09f5e9626acb4111c4cb6ce0d596a249f17ee74754456ca6771925a0f6a72e69a4b6869885dd960e51cbb17ab94a46aa0b0107b828809edaa1ed6228e5f5ea9e332703da9d4f9d955105a3d84aaac3412c2aac24aaa3218b41445195c919b6cb48ccd42b53533505b0c04283194d4bd2acc6e604d4f777b0d3c1619ac0529a794d5055f586aa554c6663231940429d025eca480cd68715)
(branch 115
(batch 8 8 16 0x1371515b51d5a0cab92fcf6063a3d05254486b5054717ea39ee320bf2b6e26b0bf3786f18d762b9353585e99abf2843790ead84dce2b274444d89390e4dd05474d6e617298bf424f2531915b5d055951d1226c77528ab21c9b10e5c936634b89126c11e4e4dafc51d195eae4f620a7b325252b44891217e5ca44f65295c4255a5c87b18d36970c9318b6879dc7c4d41eca12545590ead3266aa0a8f1947d250558f74f4ac459a465115c89ac54648c946c6561037d1cc98cc94a52e67733)
(batch 7 7 13 0x14d726bc441ee33271192f9154664a05098a5f48c7c9b324d78288903c8cb1f2fae4d788883a3cc518a6b9c4954cc629ac0d6b935e67114fcec0cd2fafc4659aa135c08e2fa457e509af3b828fd1011ec5f669aebf08fb34be6b892b5ebe19a7b046522573dafc5f35e76958889106f48c24874655aab))))
(branch 49
(branch 161
(batch 6 7 11 0x267194242955a4d84686495b313d50f152631967826d7256c245c9371973ca4535294d494bd63629d014d5298c8ad15a5c94e8b4062aff)
(branch 153
(batch 7 8 11 0x2b4294be2354eff33c5c90e0faa77fa7c153252b5921eb054f87a91a56ba4244c9669ab1104fc65eb0567829e82809018ac15fe9b048a762349188c644659280afcad66874c544e842b2448a02a766853b35d31119b054d88c936cd2fc896b90519b154c5feab)
(batch 7 8 13 0x4960e448495eaa782a7ce733c5552d5c94e0cf5c94f1b9abfc4159209cc1531a59d31b7f87ac144060a9a81b60a66c264a3a4cd98c6d9e19ee9335050cd415ce64c968e9b1366b84960a9b8d97eab1ea7f888d966a80874c54f52f414ee956cd6621d33142462937053d4d792aec0cf5694a77438439d2cf07e99b11405523f4cd5c874c24a0b355ae70f54059f054d89b041603634dafd571f)))
(branch 153
(batch 7 8 12 0xcf1727a8adbfe0a20aff4aa7c0ad8aa5616203111198290b80a8412e878c88aa1e16ad6684d55b1544410e4ac555b0b143057f840616d510b80a4a8cc1424a8cc151542d233510b43c457e11166bfd19495aeab08742e028ca4a4c50104ed1d7e1227b66aac82a7c8899a569112b5018593e876a80a156a1d4b1512ad515af5177053359e2ac27d4a55844602aba7c15fe9b)
(batch 7 7 12 0x10e4dc6c43814a56a862b1b678244ad55c6410ead285564dc25cf290d5334bd9a858ae4a526c425aa91172bd10956a728794855aec4c4cd67a6c29516aa815b7f45d6672878ac2c33ea60ad5e858ab4b92f66b0b8c89ca62a6a6b0b0b92567280d4e2a08aae4ad58c2e521aa52a530b10ecf4d90b464e91358ca02cd08b21d5a045cd562ad66a02202b3cd54d4ac5556ff))))))
(branch 133
(branch 131
(batch 8 9 17 0x6aafcff0b15f8ff27d365305f2fc4b602aab24389c24a852d555a989724c4b92fe86ed2b85f18a5086b6495c2b4ea122bd131555928c91aad358a65c86b3da5dfe18a2024abfd2e6b14c472e53e18a5cca4629733b20a5f8ad64c9c70cc43849564927475314655a5cbb415564a32ad35894a32b929bfcdea317a12d80a94913851d2b878a9505384de25aff14b7fc052e04ac64fd285928e8a180b84474e180a6d7e930a6c65da4b5fa8e93127c0a64fa55db193c52ec3)
(branch 143
(batch 7 7 13 0x2fc14a80b9cf13858a23ae15fa6c2ac9b8097ebb09aab43d936136755694a1ac9b5cc748ec16020754badca509b3dafc8ec144d86a94b31475ce6484cafc4db24ab21eaa14b1d4d5393245fdc65b017e82bb251d76a8cc3)
(batch 8 9 16 0x9316e6a9c249a6c709354f95a8ebfc09f56c7519a594d4d427e6a70a5ec50ad294b9298294eee72dcc951c74cd46d370104d52363475265187090e1c29521ca6ab03d8de9517d9256a3a5ca8c3880554ab848937ced928ea4c2584c5c25f4ed4656d6c84a620b943c549570a3b437684892aab1aa9b47421d761dae155a3b4317a4aa4de2088a1dc266aac089558ab649325f8e837aacc92664e73a8c96896b843b8d670c76c64764e66a4c9a8c9384990fd3db9e4e24f050e162cb4d509aa464e9d095285c2fd262cd49d6e02bf)))
(branch 141
(branch 121
(batch 6 7 11 0x2a258c9d27050a149c04c311ea59168094b92894d6c56d4a58c950182815295a0b355952c3d8cd8aa3b01029b35054389aa0b5b5052a56c955608ea24ad358c69f22e6ed7)
(batch 8 7 13 0x1c29b829cf1f0c58fa9e6b8e75fa0f33029a849b838354e19da3af55fa4c4d4edaf9925f9cf4328608d8cd0dfe8289b35c475fe9ba3e6bccc539ae09f9aa9dfe4dd0dd25555b3a49b24d7e414141a2b362282882ccd438eba602ab0a592aab105a595719296b915b3e957251054fcddda0a91192a512ab6b91eed26c235562ad5b6b817a46a3acf58a3e6e0ab43b5e3f05748ed4143b50556d1d749bc15f4793f05475d337838ed0b1235aeadbfc0be439375b6b8aa9427783813a50b5d0e479374b8f8aaa4aa156cdf05050a6c8f35c9f829398ecddeac3))
(branch 121
(batch 8 7 18 0x52c1739dcb66212eb10959899aab0b627c930ad4ba8cb198cee2a19b018e8a5c0402e6da972254a7b28eb60a53d9262b5935b989eaa1c565e0958884a91293b581ed41aaa86b3bf466ace35947154b444c744fc1602ab4ec112ab14a54bc6034b9394b22a162a7c169652d569351c28c9313e64961324f709ada86a5cbd3392b5c7a8ad24ca3062aa5265682e4adaca6a62e0d3e6b8087393e6b2e6220898ea6a49b5d5737)
(batch 7 8 13 0x41a3a0f18ebd42529b475ea1371d45662d77f8ff0a9829065ca32649ec415fe3d4e920a74bfd2e4166e9b838953144a98a70c643d90ebf05f5698a0ad2fa0d322fdc24397228c8752c045592d115475016baace7a7882c04f5adbfc889157f8575fc1d7733)))))))
(branch 94
(branch 113
(branch 133
(branch 140
(batch 7 6 13 0x1dc6182e5527b30c93a3afc17e9322e8e839f6af0ff3ecee3254783a8c1d2a9458618af475f851cbefb0eeff5187f927071dd5e831fe2bcff7484b60eff2bdf69f00af47cd5d25c92af14168eab23a628bf2ac8327d722e48357855907157f8419f60ab7)
(branch 152
(batch 7 7 13 0x2fc2e64e16eb9a7a3a898b944852a8cab4a45c57d51c9c2bae49f7d8b728e5bafcfb49c5bc4e820835c94a58aac22572bf16f1396bf42949f4182a54a835b91e10b1d2dd560918eadc246fab2c9c0b5bac76daadd1c16f1d48916b95f89aafcb997879aca8ea0cb71774996e8eafe26f116e09695e0ea33c45c9feb74185cc1df616eb93355617758de2933240f641a45e2b73ed7f15)
(batch 8 7 13 0x49df678bf424cb7789f71523e8991393cb42263ea4c835791644e3a475133c42acbf8ea45fa16f13057a4cbf2de267dd0455ce62b550fd3c45bc4d7e02bbacaf5fbc461c143c6725bc4d0624f1512757bc40ae49a8cbf48849d22a38a9e32915e4fc15f6c508397f297da3a9c9614e65a2ac830ab8fcd4bf0f623ebf2dd06559164fcb41ed7e106b789c75e217e7dd041ed7e7d827d46fb838835bd862ab9053d46fb2fe4e8f841956f19c84fc6d1f828832ac55a3c7d8a57897241ab65251cb704fc1cb7a085bc7de2830af78883a08b7a1aaabf033db6822e56ea1aae3ae9)))
(branch 127
(branch 140
(batch 8 7 15 0x829465393e066ae62a8b1aca355dac273515563a9a85554f1d4d5ae1875f35cb729ca35dc4c5390522caba38829d2ab51c1bd16558ab5a906c3156a3976b1948a79786720c539069f14ebb16298aae6b5b09520c9f9682bd2a4f94e66a7b4d8aa6a82bec44cb11bd76538071305aa97d9cb67dabc11ad72da9cb149851df62da3c2460e979626f12a932dca7518fb1077da544b53538a344d5aeb91f6a74f8e91c4c124402f8ac434797347339aeb10d7389724a8829626753a7d573b)
(batch 7 7 13 0x13d9cac20bbb0ba65b0504887144ea2c58289ba86a30b789a6ea1ce422ca329d1ab174846858983659bba4a1cf44f4e916574d0e6f395455555811ed72ddd20c0b1b43b2aaae99baacc998c7427b2d3255a4b57215a5cbec41cdc46b352f0a37d9770594816f5f4194ec92acfb4d420d6e16ebb5a9171314e45cbc20d8a18a5ba0ebe53853aca4f9c5f65a841ade5a3ecab9ba8e6315))
(branch 121
(batch 7 8 12 0x8d84fbec0ee8b6196f370f67d9761eca39dc7c0bb37c7eda2831b9b9071d6283ee36d711b6b844aad1b5bc74112b78e99a619af410d79da3a35d8b3992c144154606b51adc46abe760af92c14f14c5160a891d5e47b5c49ade3612a449dd7713020e7b052ac7d84abec24d5f13629723164b4109f7dcc5ae282ab033d9e8208d55ae531669315667a24a4a9734151bee4e106f10a327c8362c156f15)
(branch 130
(branch 140
(batch 8 8 14 0x13f070915593e47bdc2f906fb13e11b38a7c4f94e1c47d14e58a4c1c4b13ea7cdb2f2adf62ecab3eec6d70a8adc5f94e23c112c3b5afd56f799a0f1d083a369f2ae8e41d1b3ed5e27c1169f20cbbafc1d1f06f4fc6d8616e4f9868528e30c8e986bf3d9c41ee6f61a545ba8e1565bbf6826196b57e6e8948d141dcd72debe97846a9c54b0c5daddd31301f4df135b9561af1b4f815e5b6b8146c537a44d783a4c449ae48adc2bcde9f12a5b9aeab7e83da9c672bc9f0a7499564fb5df73b)
(branch 146
(branch 160
(batch 7 7 13 0x2275b06f839ee6bcec27ca71be76632ac27e76fb0eb4094a0c327ceea551c4ed571f44aa435d3e0ba771ec9da5a0ee91759766f11f61a0d4a40819c773c9069111214775a7644c1ca994713489bd26c502d48b539568127449a95ae1ae956199a51d1375cd4244eb2ed5b8989d244898d84ed12a52463eb7)
(batch 8 7 14 0x499c4591aeb70b72c8de7db140f7629be760dec5a393bafce43f63a07d5a9c4936b92244c8982452b077e9bcab9cac4062d3eeb7dd1d5f2de3635c46daea9a3ac32dc8ed1e3e57cafb5c6b8d7758549ec6f5dcbc1f49135cf63ac244debb97ade2751020b5dd609f8db5c55c7ce25280278a69137c1dd6c3037c1dd64fd1d2f057c1cd74993f3b628489af3b20e6bab652b0c1a6769f2766baadfa0bf3da45133ac3167ba3c6d6f61))
(branch 116
(batch 7 8 11 0x37a94a0a7c35d4e116bf177071bd8615e75d1c296be37cec37b0c9ab5d3e14a7719cd70ce378ee9f9bc6c17c836b8ce0529527741aec5db5c2faad86112ab1ec3db5cbb2b2835bc7c11ad72ed4e1ae5da3c5d9ae8b12daf8a56b8bb3ba0d860771bd12bb13b8ea8cb893a09d4691dae1bd767b2828ea0d6f13)
(batch 7 8 12 0xf11c458b5c91294c313e27e5ea3bac554d7a8a7261c4c2ed371bd869d89535df625e714dc2826fb682a6af37bae6f078e8c32fc8f2bc2be0e930b0cee0e4bdf69f09d75adc759ae126671329ca3a7727d87378d84196e8d9467b2ecfb4ee3e1bcd70a0a726f489766bb0c5f92657cbc2449d23448a8d393d8eb28d2641ade26c5))))
(batch 6 8 12 0x5cc9d569120e15e5cafccd2c63209f7dc651597bf42beb79da321195b8aaaa731083226d71951d571f2331308923e3f3b7e85acbb61a77193260f1d)))))
(branch 137
(branch 95
(branch 133
(branch 142
(batch 6 7 14 0xb90655cc45412ba0e759e3553dc5756d7bc642a6bbd55357e9e3310a9cc60ebb8708b53eddde25b5ee93088d55317e9e21e3554c5d6b7)
(batch 8 7 14 0x4644145751bec78927225317ec443da222e5fa75cd488a328a8c57e9e2931125c9e275adc5183f4eda9cc60e3b47682f8ce23410b97ecd4931e288bad0e4b53122228d1198a4eed4d51926a88baeee075888b97ea0a8ca8cf15ba0c0971ee8345849e23c4fd0931ec917e9f711aa89d3dc1352ba3ec2a2a8c5866afb8c8ed0ca22c83759267da745bbc662c902e4fd9aa5ced1dc8cbdd4601726d258a6fb9aa2d0e4b56e1fb2741cf704b4dafb84a32d53b454dc2097b09d5311f4082298e28717e628b8a83ed8470d5410d0e3e81b6c298a1caaae27d258be8b2be5a2c2aa92d2f8cbc526ad))
(branch 151
(batch 7 6 11 0x1162d8b9172fd415ae78d6d1b47416e8b1ed921315554e8b7ea8c4cc570f12054e51b24d73d84eb5cb0aa20be2dd4512c90a7649af112b448b5526fb0d74e96e44505086578ae5bb2412557aab6f88a0ad71525bc74f62dd46eb)
(batch 7 8 16 0x5cbf42149123f1d5c98a475ee769ec98a220f6c518ca382aa6eb08b829250b7a3e7b88d3ce17e85492ebb9ec8b768466c27ea4b4b1fa7688ca5cfd0812e52e4993aeda5cd5114143888ca4aed1777b9fb1154a0a8b6b82e4f73c4f6574944992e126d73ddfa78d7e3a4151d8db0c0e1445af2d11135dc33109aa0b616b94f1919222270a3c9d6b9ef2549883cc4ad12efb24af747424b1d7badd473b)))
(branch 92
(branch 125
(batch 8 6 14 0x26a7ea2a8888aa6a92b5cb0a5d5ef329c2329a95dfe439ae495e622aff047888889b47b43896495350c5d556f88cbcff1619ac54c6d753a168b0444a65698e6a14a9aa23558590b8c82aab0cb47e93c2c92a4ef31bc4d61687578894654e0a798aab15085d555f2d7fa0c25e16979157f82b92e43c2d060831e5552b8555652bcc54152a2b0b22aff09729dc32f568424f60b095e834f8ac9c988fd4d6128aa5c8fc95e6a3)
(branch 120
(batch 7 8 13 0x4b84bd54ee9ebcc75077aaadc3b5221fe79a2285a3a9d478f310e26296a3a7715c96294b70b4bb0c23ca5618478eec34895a5b89ec45151415b8b2adc7785cc5e6079aaa5c286972a4d6b70428eaa908554a16a53b8318ae971bd1ec38ea2c49d1f79842cae83a7485a1c2628ed46169707e294ae42e0e15c854ba2d862aa52c2c988ad358828b5ba0ca7)
(batch 7 8 13 0xff13b7fab47b1313de767fc747ea229c898bf4e1568555fb318ec2c629fa7083b6be97b5d160d77f9c2fd4443f6de8f9ef1da59551168385b0c15aed476765b9ee2cf1d02bab6aaed8581ae16914edfe3fc1619ac2cffaabb50610b3fe0e770d788a6a870ff4ea3c92a6a475fa859110fdaa91688bb50b4ea0ca30ff42e726b9160951e465aaa6aed418fd3dc3ddff4b0ffb8c2e3a9761c64f3)))
(branch 116
(branch 142
(batch 7 7 14 0x1359b96f42dfea319e859fe14688bfd76216813fd86831fe23c11ac1aeb02176ff06f7fa168bb8dbc28cbb7fd967208f46d0b28b0e820ee8b08d1bd868f27481ac88150422e6e8d1bc1febb42d02835bc14829fea98b70b14c5fe40c66163d95f06bbfd05b7a3e232ff315ef4b167062d7555b8adaff8cc2d869716e5380eea545adc2968b7fa9c85a3d7608d12e16971dd86f1)
(branch 86
(batch 5 7 10 0xa08529466afb3c41523ca1d760691554645ac5319a9197ebfcaa962ed)
(branch 156
(batch 7 6 11 0x20d4afd052a5cb122d865b858a3c0b143aa51e6f14e43a165bbc5762a4a52ec3597652a3c2eea5aaac29ac2c28ca54793acf2dd07052ca22c970a8a25528caeca320e0a2765dd965a047ac481306db1917641c166aff)
(branch 107
(batch 6 6 14 0x10526e8290521e360369775f5a94b054444154a83478fd2a447903350adcb51f05096a2ea7114bb0c2ecc38289d5a92f2f1378297641adc25e3212f192d66a2a6b2d85319687d23d0526a53c6576ff)
(batch 8 7 17 0xeb5653a4790252c147d9d71111940a228291e789115ab0cbda622063288843a328f9ac2c2060a85adc30e6254d652a6b2bee5aff216538495068724a771be0a10e3bc2c2c30542519859861ed6e831be8a027a0c6f0a344632226a6b0ced0e24ea32a59f0520a16aed61c1cfb10e465412a28cac33582a224151976c2d1e0cf224a54382394e7b14e47a1c47b0cf20b143aa4df051114150e20ac347ad63616e9aac30514f1911147855632b0cbd354ed535950e20d6f2d7f80f6a93151e4652a5bc4410b2dcef4199a5e13b43aa4b796c15e2bb)))))
(branch 98
(branch 140
(batch 8 8 13 0xf72ec8ea2212f1d445ee78b0c05b20daabb889f66196f4f5512ee3a09729eaa385aefb0539b622bb30e6aff051aedfe3d9168d8d51ff5d14e5d94649d54324d7be86b94f118d8937fd45f60fb2edc35578cbc11b55515517f95519212f11a2922545fe6abf5461fe51d6d3312651a5cd7141516ceadaa2aaa9df73b0a30bb4392f679a9e210e4ba8cc4ae2f11676065e9abecb7aaa825544b9414450e20d6f67a283fe5e9abec4d546f72dc4bbc6bb0b)
(branch 120
(batch 8 7 15 0x5796ef3a795a083c2d7679cee732d14e5b9074e50b08d49ab4f396885abdfb4110753e2241c5ba0ea7c44ad96aa22231f385070bb4396e539064bd3cada0852c1422d6e2df1142ca5619774f165859870709321e167eab6735502dde661847b0c3eaeca720cb76ad6420e91274976196f398285d9e641b0c22c931ec8347d5e5d94e5bd4c5dd7e2214e5dc4488d445b9764b94f393ce5f3d1e64e4f352841916a0bcc0ae8b418d64bc2d6e15a9ea1c8323c2450643c2c85c1d763fd4f31)
(branch 125
(batch 7 7 13 0x1af41544282d551892d051b57a6e044d65413dc6daef3044c2421c9735ca79ec16a215582a24ad0d556c26832f05da1cafa0c2c09344cbe7aff0d55186aaed0e4b892a7b2f53b8443810b96a25768723e7fa6e6babc858ff42e5a97a5eaa5385d9ae9328c830af6b87b538c935c43aeca7a8cbc6bbce7b11)
(branch 75
(batch 6 7 10 0x44427b114c5fea30c388a168e8a9b0ca99470b08361a9e44c45fa3f442d8610baa9d47d20d47117fcb44b5414769e9c91305)
(branch 130
(batch 7 8 14 0x1acdf07489aec32dca703552341544872c90738864994f6a30d76196e153619468729cb7a7a0c1be0e5b94e9b9ae8b22415e7b2ed1e519260226ab5f3d9868f8d88f236af24dae24c8b20d6e09d35adc1ad6f1b28e6ef3057946449bcb7206724f42de362de6ef354c4f53a8dcbea235c8d96e9bbcd531ae11d4e9acbb24d6e2dc5796e812745bb570a8941e82eb)
(batch 7 7 15 0x2dd0b081a0826b515966235e7b1b13a41d1612177450d641adc4f47baab5e2213d75a8c9e947119bbcd0706b475111e685a3d3751bdc2b6a228c2be82496a3454dde64e40895ba0d5e47d061611d329129323ca728e22fd028e172d47421c43a3c5f29d7641cf62223ca727a8aa8c8347662ff))))))
(branch 86
(batch 8 8 15 0x2dc9323de6c925c0b68528d1e7892d4c4d7151b2a2a84898c25ab3508aa3c449e2775d92e146419272757a6e24daf4179843aec93176f129ccf021d16499dd7622c9353946d597870d854525a24e62a0bf401decaa543aee5af112d84b5414b614c4cf25c2ff53bbc24f747cd428c6b4789aa3d2e28c6b20c8f43c542bd153552619e8725caf9ac66162ec5d92e5384bc2e63153853506bcb6760bb28dc3559781e4551a54e4bdc4d70934392ee19ac65fefb0ed384de232f15d88cdc5650c998a333b23a8b08d78aedfe1e3154752d0aaa96ff648a0d2d77310b8bfcf1aa80853595dfea34b94141c661707)
(branch 107
(branch 140
(batch 6 8 10 0x414f7025ceeedb0d7cfd1159a93524d1b22d864d4b1474c324d76ff11d7fadc24df612653aec49bedfe031d554e5dbee372f053c551a10e3dad5da24c5390538527613fdf73b)
(batch 8 7 12 0xc90f65d9265456161c142f727828c12c56184bcc4e6a2ff2367d9d60f6971e479abc57de67fd851b1122244586e11f629c545268d137afa5eb782825d1ec325a8296f5316f5f1f72f8885456f052a288bccf73863a4155138430d6a5d861976b55491b5b9c3117fa243ee5e708afad5863edfa26b15384fd7f9e616aed12ef342422d925abfcfd1fe8892f7e9e6fb44cc43d9415463630c934e8714784bc24c7bb0bccfaaf29d922dcf311ec32ed6a038a760ac301ece3052b6a5a3d41b0bcd06022dc282a9cca930bb24ca7276c32f014d262ba3ec28dbcdf725))
(batch 7 8 14 0x49503194d49aa331154c98a329abfc13b519285853b5f8c85464b534984653a8ddde22444222709eec298a8238513250438f711a296fb0c66764d4274f6459272509d3c4f649cf4414fd49a245bcf64389a80aa2d9c6fb515560a938dc665e455114bd19233317fb240caa51159892f4d632ff19896bb)))))))
(branch 125
(branch 121
(branch 146
(batch 7 7 15 0xb0a4422523512964e2eea3d45af051464bd357ea8e5444de969eb84b126270aa3351464995f2f2df3b1c2479565199f475688324c2b5269f15aab1617e8af2adc27b6b89f24c4ed26a3b54c913e57946e10af27d222bd135162c2427ca3b098a51e6217251b14fda0c542bc9f0388f255d853ed72e6662836352c27e66ad9779eb5c4fb166f11)
(branch 92
(batch 7 7 12 0x5855103da8c44aac83ba841a8e4f311319a810aa32b66b3193a8b090ab9b9ae1ec2fa9eab0418f665b0abc4d5454ba9ea38fc442c49f5689399aab2549727e8288825cd729aac55c9c8b0a0ccca644b36c212e530586168b4b9ae1ae93916ab25eb2b10b0a449755b36622b3411314ba4eaaab54715)
(batch 8 7 12 0x126a8c16124dd2d88a3413f3788b8488896c451b469117084fdae4e952228a9111358abfd2a8d888888cf6361c62a9555cc4255e2b081ee0aaf8f86b95f418d93704fc1507278491b25a8fd8537044a0c9357976958882953e3c48157840a22af2951295041a055e3fd77618a88dc1457c547090624c6b20e6f0904a9069f6b977119e8889dd1520a849aa7fc9c84a233751b144c52a41aceb093d0306d69328e7b3725a98a7a8384851956fd8f898cd54525424e6b3d8d8d70de3591ea30ff35e627103c4df595794a0f152d64d73fe621af5922e7a9515e98855d8449cff98a827522d469ea0e2aad)))
(branch 81
(branch 138
(branch 92
(batch 7 6 13 0x48ced47135a39074faaaa7c4405721e9b290815fd044fcb6c65068e2836351d65088d8e0e2c7415968f75988a6ac347083a395a5f69e0794bcd53f678c9414453151d27aac2c29a9acb529a7a8e1355353f678c919aa93555662ff)
(batch 8 8 12 0x2c3192548ca620e2ab2052ac91ce8590b39c39d56479c6320812b8f70b2162227395d273daad2a51ce749d3b92a443888ca04464fb09335ce1c48121e760a19c5359ecc420592204715a963197fa9c9d841d861604f9f6224948348c25aa06b1c48313741d855588a7c20ec294d3c2fc65fec501ab194bc24af08e41a95ce11e692448703c8d69155a5471057144ea2aece838584ac65295840611e6ca9aa56eb310a6b1042eea9f989c41a6323c8e231a9dfead))
(branch 146
(branch 136
(batch 7 8 14 0x9bd8c870b943909384eb1729f8385dcf64fd142ad3ee10173192f90e7b27e8a17dc3612beb0cc66747052a3cae498f62e4c5439470abb197ef74888f21d9217367173074f84e9ed4f3b06b1dd3a1d7475f817d0e3dd1d720cd424e13db254f2f)
(batch 8 7 11 0x5851e949733b070b26524c4e14ee8229e8ee70a72e67628ee709f9d9cf45708539c4cd244b9192409565cb843e92ad53dc64568a8ab77f73a8e15a64b9d4794853a1c70d1cd53ae5e51c326b694aca193655168ee758c648ab23eb6324ad948a291f07a38408f6c953b86770905fc9ceb7390949d615565eb182fd2252c9c94bac3558a47981584c5b1c268e0e2c523c3dcde6a8e703dd868ef75f91e9103da9ce262b267705))
(branch 140
(branch 75
(batch 7 5 13 0x5f5f92acd02fb552a47b8413b7ea6ae742d7270ab4568408af0b26aab4a8be62843ced2f12f51d3b1adfa9ab9c358bf0b5ca44244d54a84aa6b0b4bc3e94c6b4ed729f0694f95a575515c52215c6b06b3e8f29f24572254be3854eff091204b93345f858b917481738b943805deab1196d8e9674c2dfe83)
(branch 61
(batch 7 7 13 0x2124d42b9ee73aace2910a2a0a91558554083dd22ab2066ac935410e9d6493e1ad2225e9da8e9d354bec50ab82823a44c966815d7e91848c92442ba6aab205c227daa9510209184c2d8a73a0c40870a34144cd386de9d12a20a6557a0592a71452f83889e3588ee710f1148894a8e9ab9d0b25aa7c45067093328e88a6a8591c0828788a0d3eb9)
(batch 7 7 16 0x5da8eff42c0794a90a4895e8ebf0aac453585842d063a95d33a392f3fe4eb9192499fea705f4982e53e43cb42fd2223d3e43c14e19d8111b1a82a396561a2ccd314a54d172334b92fcb61616757d639ec9c58e529d82fe2427e2258d8e8f2d1615cc2dfe25aff4a4b90bfafc83a29fe0c7453fd4e5c945cf07)))
(branch 143
(batch 7 6 13 0x12a5fc450520c135b995c8720e22b92b40fd4bab4b9506121275dba60a3a66ae70b99885ccb95566a7e95c41c655c94e878884a97256bf42e4ad7ed1429e8ac58484e9aac582cec3d8ae49c222849dd927b17687629d21ed7214b09568cd2940a5b0bf5227495b2905298a83b09d3090a6a6aa2d855562c4412335294ee43820efafd4b61288cc49894d51612b0a22c8911aa88396ae6c70b)
(branch 136
(batch 7 6 12 0x9aa16e90a6a8b0b3fe9e9b8ff9eb14709d298afca3ae43fd474a94742c9f1fe07d4fbfd2e9513d4fa9e831334fcdd8a4c4e13ad7e08390f75384eb310fa42e0e9ba9e9f03aa7e169ba8f555ccb40ff9aa8b474a97225cb91813fe8e13f475cab77329eaa176a72b653d541ed4e62d1e7b2f)
(batch 8 7 15 0x1fe12f09295051fa20e127fd852270b14438974182ba94977eab42955ae917e4b9fa4d4a507095d4afd56ae42e483064a458a5cca4ad4b6c255561a084a9735514aad05f5c95a4a90652d8e6206aa46536114a94a8ae982826f5b9aa82a8b9cff51c9ac2c09348ca52d3b92d20d5a748569072d5c8b9141629730b3d8ff83d84256c6314952b4835282765ec5254f73d10b7e885d05659685cafc5c9d30b4bcff9a85fae4a76acc61327))))))
(branch 65
(branch 133
(batch 7 7 14 0x3b8ae43a952708cbfd279a89d2060aaf27c122ff8ca4e0872bdfe98cb40d5b8afb313065a252a1cc5199ac2494bf696ad1297ea228c977998b1a52fd988409573547e1250cb1a1298adb197f8aaac24a5352fabe4ee921298a3288b3445519446aa5683f11c4b1ec74c1ce749c8aa32cd25a8aa3288a1d5e112872bc2228ca1d9a74ccd6322d5644497286223094c65a7ea4f4b3a53eb9)
(branch 127
(batch 7 7 12 0x1053a53d099ae6c2aa8a9a7cb0a7b3362cb4b18b92b4d7a18c52b66a3153504acd55f0d527d8b719ec46669493598c54b79614f4222955d93f4d1d25692a4fd1ec63a5050bb29ec6e794a6319053cf632969195862a14f3d3a6528284a52db0a7b0915e2aeb6a39764f54e4fc64a3a7a119a6cf62a9abc6c727)
(branch 115
(batch 7 6 11 0x74a7aad2e449cfd8485456384ba4c582c7c4a5350ad7ed4d47848426a6af83c944252740933a38828b19bcc9a2abcb994857ba50549c828b0a8a6aa9d9b332e68219ab0922a7973339ac645681124b6690ea72b5aa1058cabc84a32a73350211984a245661293ab55715)
(branch 130
(batch 6 8 11 0x4951953ccc4ea666a8116631c49d92b5c4f525546228ac26a69f10e10319579d6038a766617799c6454e3f5557d14eb23e92c254ecf119999ae06721e3f090e949612a70a592b5ea6ab)
(batch 8 7 13 0xab43c24b90ad7e8fd9284e902e92e6328ab3c4c428b1966a9e66495194b42e6628ca4b332625c86bcf4a5a7a74cde5a18b091d23cae45ca12af152d792d4d3e066c66c74724a9e83f5129549444ba43354e225af3da9cdc27a873354e1fb314953d225ae7488cb34b93ac19b3db1cdc5cd9c3f66292a329eb5ebe4c519042d156107b5390f678cb349285f21e32e9a3ccd562aab93a42969f5c9d3370a713e2bcdc875cbf492a7a28a6ab363219b6153c0f64fd1ecf195c91974ccd9f11)))))
(branch 73
(branch 146
(batch 8 7 14 0xc518b0915afd464d70616a75151e12181b0a37478c91946c17f6d5d60e162aec666747948792bef72c34b0a7a3ade302bfd8427efaaf86ad57136799c6406699d4e5fd1ee7099db84356132f0a8c9d5e0afd464e7148871294b08a8b364e5286384b254e1aa53d1c48a8f27016c4957a049127ec21aa67a0cec2fe8f0962894cbc13f417e8304823698cc584d4daf0503e8f2e129676758652247d1e41e52a0c13c9f4890ce3ca5666e12a47099a71648589c458aa52f464e10e24f931335520ca951e5c3536b8989c49da8e6bc64a9842b24912bd7735e66e15f89d05390e2b9af5357afd8b11)
(branch 140
(batch 8 8 14 0x27697afc4bd7ec92ecff51c2ae0a7fa6616ae1414d55fdb424f055784ee0e438aeaf64a8e5553541427e0a8aa6b3b26a82db52f3fdae42c10ee10ab195626acd5553699f6d569c4088bfca68917d5e0bec95f844a1c3fd82789c2af56a545781f52ed54d5c2162979ac8b7f81b6ef3317799b850949c94abc668cd3853599a973b2770519a93a132f64845bfc0712dac5aa9ab853e02dd1cabb0c14ff0ce2dcbc11232bfe5f434cdaea7)
(branch 98
(batch 8 7 14 0x1fee15841055d97f6d1c220b6141d5e5d9c6530b13d4a94e0af38d8429d2f93a6ea3d444a94f41828bf4f5e31b10b51dc2579ae7f835d5f052ea9aa8a6bafc2fe5b5520a9686bcb60e1ae9f2bcbfaad6c27dc241cbb51dff3d38816d4abb014c5a6744abc1fe5f41c775d9af3d2fd2a1336ba7e6e1929eb841af3d97a7d4f1110b578bf13b88a527fabce29b86bc153e1e240abcd717657bfc0677f95e2faecc935e233d4a93d3fc5d0ff38a7d4f15)
(batch 8 7 13 0x192a70eb2bca9539ae70854e6ed796c442228d3854f090d788c541fe9f53870b24bb35e1278827d4e979af51075a7d4e6bcd4e1888c11099ac4488bfc609fe4d622d78aa5425efd8893d709350f2225567f8cb113852a10b8aa227d01e557116b88564a546b911589c57e032b5dfa27cb59a9c3111117e8444cad73266b09013e41889e4c67e8fa448ff35ce31553cc406d5391a70a6f350853554e3fd2f988959e8e14c66b27848385315b5fb298582c4bf989c4a708d1c6c298bfc5fc2c17e879895e7faceaca5411b61a6ae29acf62aad))))
(branch 49
(branch 85
(branch 161
(batch 6 6 11 0x11b0bbb86328d9d6e745414ee18ca2a29d27849d24541b54e7392e93ab572425af290225af1b538bf29dcf0512e27b15416661614c67a669171546c4d59a45c254eff)
(batch 8 8 15 0x5464a8a8b1c967b0913d6bbdc445ae12ad75d8495c2ad1c28924a8f2e68e0da6bcd54f1b15a5c91214a674794e4b85cd84e79dc7c6688cb351e758226771124aa3a761aa33a54f74f632e112acd539250e129e7675b245f5f8224978cb84eb5680be9194925709aa12ee19ac65150ce7b8f757d19135516324ee4b47488f725c9dc64894fc4572042cd525a3c6423c652fe4a1fb4127cb198813f3bb3cd44ed3f258c895113539ec45ae27b0504fa54a79e9d298c442c35f9eaaa98c55ff33))
(branch 93
(batch 8 7 14 0x7fab4d715a1aa9aab6320cf94ab62a888a52124265e2126acd5cead06d29652d792835e332f3fcbe870d5929fe9f12582a2a1af058d9aa78a3254c892961227a99cbe220c54d67a98c451542551465fe3544251144a0e8cbfc8d9fee949d3e10e4735c35e5f4345a5470810f3d88c24e1a9a4e08b3e90f097380fb53464897087d1948950e12872132703c9135388a0a84b5e5e0da44cf4425119e8328d252d85119aaa20ad1966a8b98c6c1779ed463694a621635855f3e90e44cf62b33465fea7)
(batch 8 8 14 0x32511254a90ee6ba669f1250585731197a3747172cf4f8d75f84b5729f7b84f612e7064cf5318489f82a1c3067ad71514267aaaa62ff06bcf66a9481f50e529133d18b5ce7a4d6aad797c448283e9e4384823e98ac90e1328f2ad20a1c2652051197b5e132509fb0aaa58509929fe2b49598c554e0226132553c14538a727c4d573196bcbc08cc1592a78da5ecf19e4a427cadbbcd435e5e94a6a4bd354fc648c93598a531553bfe868b)))
(branch 161
(batch 7 9 12 0x22b5b56bfcd71152b9ef530d78292d0b025e6b0b5cb3c15e1673846dcec54f91e6baec20ad78d815b354fa531b05692a5ccce6b197384b97c5c88aae41194aa7d721671584eb956a5e6a252ad52a1e16085d362a94898c55194fae44d6328489721e2aad35dfeab)
(batch 8 9 14 0x11157a443dd7211ab95f888ae51259cf78c9194a81bc6792d1ce721c2f8e73d9254c622951474d52588897858a3c44506aab0c2d358a915125a3c449da8ee710b439cf358cae52204d4eab13dec31113185a223fec31512d88a2b250e79aa8e28b477ba77194f873c54738851bc9121c9770c6425c8f21d7252c2c12e43cc53d8abfd5a0b0cd525a3c644d63227c8d1fb3146572232b19284b6c29aae42950e47c953da9896cc45657598ac2b917247c968f11016246cb6c2b94f622ff6baac5584abfd4733c74c2d1e10788a2a4460aff3853ebb)))))))
(branch 131
(branch 133
(branch 65
(batch 8 6 13 0xed0b1abde345474275d605761a74e21da7595ce7519453c4fd54cc43c66228aaf30e327f9453c5059382068ac315358e8b1f49c889031d5fa5228b2947c54d297ea33311395160aa0a9aaac9c27e0a8cc751ee91fa16798bf511518fd141456621fa88cc65b471d31d5f8103294b5fa0a5b1cc4e95063aa373861c9d1f3a5157882168ebf0b0a5aa6e15daa3475458cae41734105c9fee77e89f21ecf31519e20b998c551d3c51f4a57e5b5312632702b90ebf98a82fd2631da588ecc5290ff8ea52e73c5d216da5bfce94c4b947632ad)
(branch 92
(batch 7 6 12 0xa69f476323dc11162bdca69f968f7464be23c8b10e458969125c2052e45c757ec31ec7b9da15c4b01a486ff3ba7c17c533c8fb1d1eca1a065a1171d1d423a691d2769d51e571414b5194c68e8e9ed7e0ad94a72fd4644a5614c5fa8ccb44c5fe3dc75cea3)
(branch 86
(batch 7 6 10 0x5f57a624a4f124e8ed540ca87458f148cc428aaa9c5e27bc657e094b851db6afd2e932828c91915c6b4a8be25b5529623a6b7381aee3555965b31145534d625a6bb6c65fe4c4989d3414b43fe8a8ac6652a3)
(batch 8 7 14 0x4750525cadb0cbb093c15194c546465311458ca62a3739313fd2e0ee2f8a71961a544f8358beaf4981e27fa7ca6bb7392e24f051317e9fe88cb423d927fc74122573fe524652d4aab647a5d4623a29845ce6b65f09f2984fcb45d14cee2fa5586c50a645825a3c972328b12935a324652938916988534aa443a425ca747b6c7586075ca4aec9444205118eba411e669233b386c28e838b251d948478ae2f8f7474768b1923a9484895c244ae45a747b3892a3f4ed0769d5869547cc5464a52725293bc4579c22aae1648f148c640e2917e9db311414c58a28a717bc7526bf))))
(branch 93
(batch 7 7 12 0x94cec474d6ff50d330530a62fbfd8a6b8255fe8fafa4c62893ba51e6bb0c125828529de36c56187fa9d2920a0c3acc163e1ff614f62a4164ac509f514c61dc57b14a361c6666095acc6d1905f05f31ab50e519093ad4f2918a7494f1da1b9c0adc164eff7495a4951d7388c9054648f749e2c320a30e328aa4ae73fe6683)
(branch 117
(branch 146
(batch 7 6 12 0x832b422682bf1925f9871115388a830514605494747a0aaac35f84ab0d6ae105ca8ca72fe7661c9c28e8e568948fa56a8e3ae717e0e149b24c3849ce4e42a69315348b0ca394d845198609d489bc8149893a3d060ac5)
(batch 8 8 16 0x20ae7629d25350c13982b9c8294d8a5cb0cd7050d2ae982a7c1873d9482a6aa7b30e0abf0a6a709cc14af62a4c0e1a3bb57e04b53d38d8e522a506bf0a1ca506a717284a8dce1daa39dc7c10653c15d235cbf2e65a2e51f54861afdc3110bf1ac5ca7d8612d5562282b0d0635d2620aaaa0d4e09f749731151c9c20d3e1473102233d5493b45448a3111549c26527662c35f83597ec309d205860915fa0ac30de8b3887fb0e6eaf04e4e26f4de0a930bf948829bc93324e27f8933fe6ea36287fa8c4dd4641b9c51906bf146935683867a9898ae71317f9aa9f13982a4d4f1d))
(batch 7 7 14 0x10562ca5fe505ce2fc831ce5f8152e998c642db315163296b348cd9d074703162a92c14e7aad6cf63b505019e0a4baf88cbb50508bada8e9f37a3ce74744166e20a2bf0539e728ea2cee2bca6c5027d3123cdeed7892573ae42da9eca4e9a3847916e98eafc22e0a54b5e36c3))))
(branch 107
(branch 121
(batch 8 7 13 0x106af2dc82a2241870c45054a858eaa4d555a0c45155c95aab13b52c957f883445156484f4b18ea36ff065a09625752d4d4969faa0a6a654a9153f5414b5124b67b1123612b3526b3d93c25573113e2bc9f2de360a635a4d3a24c47a36af648a1c9d1b0709ee12415114269e4467a951154250a45ab4b95584ce22828e184aacb29ee41696ad9d6932364444251148ae4ad55a7c82a2e6e0e22b6ab1ee228aa3c0d7115581edc3119ea556a3ac584ab29eb09ed4784d2c4de2282882d853d55c7d0725)
(batch 7 7 16 0x14330c23c8961cdc955594375c6ca19062a69350c839282a2749127123d560a7749433ad2a50d1f44aacc75301b5564f9c64a27e324a88f0791c51e1c4874494aab046d453747916992541c45bada7dd2c38dc1412d11e419131d74aac20e62bb999054644f8ada3c77a5b0cada628c9154140e23196319539b453c768699aae36ff3f44dc35a7a9ba4aab88a32f7))
(branch 116
(branch 141
(batch 7 8 11 0x2ace761c2424ec34785aa3c770e79999d2b05057c1576135adaac39d5b5dc1666a71055591d61afc4742d6afa3e3a4fc1587371199a97e24e8708eb9d7610eeb55a9cc315661afe0a4d439ca72ae0abb055a1dce2ae0a9f053d660b1d848319164f856a2e3a14c6333aadff43)
(branch 133
(branch 143
(batch 8 7 15 0x23ac509ca3a6b1ddfa17252a72fdbeb9c4e4ad76a3b412d456c644a91e097a7a3e3a5fc144758a1639cbf5ce5a82ad4584bb682426322ec52aba9c85d9dcbf464ab9a9fa09929497c8ca5714c561a2d8de2224bf5842c2bb52c9c294b7b6c74a0c260a831e21355cce439e534b465055185c907352325296f1d26aad5588eb9c5166a8e96e28b0547502832ad774305860b27479194148ca3d060b541a64a35f94b20c7690620e325da1d055588ca0cfd5051d4152ec3)
(batch 7 6 12 0x4793a8311e5ca8e4e9482dd06ab28cc31862dc25d86f15cd3e3a2225bc74530f14b91e23c978eb0c8b07bc74e2ad95aa3040a5cab618ab6690e12ec326b094a6b68ea0e324d455a525cab4a2855986519068194855973713c66a1164bbc4b798c7686bf))
(batch 6 7 15 0x8f8e8445571d7b8f716b7ba0aab8f844c74c327aa7a3aff5dccc5f827d0640a9ca0afe3a1e255c7403378a0d5f52cab0ab1731995683b2a7a99947378e84fa0e22a77f855c763eeb)))
(branch 140
(branch 95
(branch 141
(batch 4 6 6 0x50cc314fa1926a3986f1)
(branch 133
(branch 123
(batch 6 6 11 0x14c2cf1d299f4c54b916c30952e5862b84d5234f4745f3da8c475454d4e24a842bc451d1d2f8a2a6a5f359867109e2f8a695b3a4c70935255265c94d4d58743)
(batch 8 7 13 0x1074303559a832bd1d3da8c15d5e585869982adc212a5f23ce257a8c4492a389c29364824d9a438891c5869d1111c59a618aac450eab1618aa6a0975350238d3d31446aab94185862ab942455b855aed0be4d50e08747ae4e126a8ea229199817c57a3a6ab90915bc741b572874180ba8321e8e9d23c910ea408ba0a62dd1eb608896c4ba3d6ca296a4289688a0cfa26a42a0d722e63a976184e95e7125457a0c1c47770ab498a6a70a440fa4297ece38c7526f1))
(batch 5 7 12 0x4f35a448355c1402a9bcd6ab828048aaca3b5afe71494f66b8ea8ef7)))
(batch 5 8 10 0x829eec309751830cbb43d2de282841bc63e7bc2c26e9ea3de2828e73fd4f1b))
(batch 7 8 13 0x414f756c5195ef34ec7891d30c2bcde186939bd1e73bccf182a12bb030ca773c157623c7b0c34795f0579c6c16eaf41805d43aa73178a0cf35d840894a0e0afd6182ea22835f90503b8ae5ba0d920ae915f84392283186772e52efd51c2c0774aaec4b506bf788b08ae830518ee41c75861072d85afe12eb))))))))
(branch 84
(branch 137
(branch 103
(branch 125
(batch 8 7 15 0x1353555a7715a5d9423f50564a6c3f4d597a229304e9ff053d809ec94e9aa331626a98d361fe5dc1501202ad498b912d4d5727fa0abb3543fd5a6aa2282a4c4e972192fd445050f82ecadb2cb5fe9b43d9c7ea228284066aad49cdc4d55a42cb13553544536f7032bf572102652447b135408ea52b350501d6a73982ac5365680cecd829c23fd5ab549a5c4441ed929d3fcd50b13259a4e9aa5698d3604653d4ab25015ac44e10654059a1539ca6a97c04c915357e029ccf56b0519a3256a56c941194068a652b592fd11256b5526a7)
(branch 116
(batch 7 7 11 0x9784d9d48d8e83b5865dbfc76bde6a5883ac76231923a59501474ad51888a3a56a5d363b5772d0438ee4ba45865d8872ec5dbb4811fe61a341ff39618815d9dd42048a347d40a8d4e0777fa366f11d7fa5c25d1d9ca75364e51d2ed1f05)
(batch 8 7 14 0x24c8d5a88eadc8f205398283d9271d88846a3c819abacfd1929b05abfe5a9b92f04b9d53649d1442e8afd2161ac9b7fcb5920ff35a4c9b08f519361d64dda68ac909bafc64032cddd66b029ecb37759c28f3fd2611a7ba3ca751ad63a3ac9b1362d50e46cb48ec6498adb4b0bb96bfc3cc9ba59d612647bad6b379aab40ff3de3a79b0ceb10e3ba0276a3abb5a86187ea6d2e5dc45711db3b1764dc7476cd632070c752e771febb4046a8952943f4f652c74ad4ba6e5ab9)))
(branch 121
(branch 75
(batch 8 7 16 0xacd54554fd514cd5cc443f6aa80a6e7dcd45ba030502949b1f56ae3809410ea21c9b1f56b013c55a085d94c4ac33b1c656d05920eaad70870acaa09ad6f014459a38d872d28a5c8a0b341fe771acd796b260235cc378a0b2f14a0b7569fe9b937012e59a294b561c740e3b2a82c94465a9a8a50b9708e32e54a88a6ac32c4444a55c9c6b77e861b5c0baa55cbc63b311393b65a4e66a15b96a849b38c9ac7d86f5)
(branch 91
(batch 7 6 13 0x96ab5256496ad73d4e308d82828e7645a3b01495ae7a91c789166f0529dc47458d64951d1acdeb90d63b8235eb052caa0a0afd9c9da21c9328e5a30e620b976d050592a846b95a5c8b9284d7a587ea0ae31da8eae616092bb5728942cf52b51683)
(branch 87
(batch 8 7 16 0xf1494fb0d57a852c95f6bb2e482b8c1edf682a8278c7c415762edf607b7da0b351f73b18a80a0b418f888b142b592282f15dbecb992a1c968649362aaf1414df2f47c2ecc9809eb2d3bd5c4790e0fd2edc6569727723c1e26aa16a0b14f538d1e932d85c95abb378479728714c1a4b6298ce937d8595414395ac914162d2cc32f601ddeeaac543c2cb938d063d43c50647b14b93dc9c3148e648314ad9aa4ac92b9f60a57e95ac905b478cefb498336c271a4d06d7)
(branch 93
(batch 7 8 12 0x1c7053d47a8f138d3982d74495e2ad0f192bb408d37ae5e31d12d468f5314b90892b64a1daad3b85c95b2518b2d4dbc4b6415250a5ae95af10b28eaf14d8d647cb5f63d42caa0bc5f7253b44e58a929e2809f705b3a1c4c52d43abe25ac52b43fd05354f16286acb5ea56a6c809ea829dcdf572027d9ea8294271816a992366b0156882bd5da35480a22283056ab14a138e5b27)
(branch 81
(batch 7 7 15 0x7da4ebe62c9c16cad64844cb51a495628eb5c9b906f70ad6495c5c9f682a02314b9355ea3ec628f547505b9bae6e0d529536c57b95a6f1920969ecff4ddeaa1325864055a5c9dc5284b542f50832848926e725065ac52b462c9462cc5aa2b426cad649f6c5a28ad25a3d936c53edfe494112d5295fa56bed413b57287)
(batch 7 7 14 0x4b5122e4c535d0638e6e10544b14a13d45c9acde142fd41424a3abb4a578ae425ef152b5c25aa59ed42f53b92d3c47705064af14b5ee7aa0a2e4f1339bc719e207d98a4af14154a5b11f3bcdd360d692c441db253f62297a62f11595965a107411e2a09929b7ea6a11292bc4c988b1478878cb5128db5c03f4b78906216f14d896b54f144a3705096d660a9abd50ec3))))))
(branch 133
(branch 142
(batch 8 7 14 0xb5324709da64d55190b39bc99385925d84ca0c975bc040eea578a0a0753bbc4099b29dcf725de2a56199a07578aed6ee9057146326aa989bcb5838c9465ee2aac926274a0a88b0c2951ea34bb14234ae3792e5b8ed28cc30ee8c91951874aaaed5d8d530d366f2bc0893dd0678dc632b73a898aaa6f06f61bc41beaa9770ae4386aa989727881c3317e9e2c32b85c6dea9d54324e1a99fb318385751952ede30de2326a7317b8c5afea9a0a9daef550ad78a0b430eb3f499a99e29dcc56ebf)
(branch 140
(batch 7 7 13 0x51456c2fd164bd55db2f155649da3b5865dcd42e6aa1c6c930c30d7e5cbb66a6adc42e4ff9a8585735505f97783aacbd2d17e5d95a5ccd5da4d58a1727dcb43b5729c97656cd5aa870b7b0ace0fb6a96f113265a0d543d9e6a5846a97217ef1354b95d927550872eecf3576cec5f97625cbf05f9ddd67da729d649865d4aab8d6e2fdda1f755515ab05)
(branch 150
(batch 8 9 14 0x11e439424197eed1ab3903aafcfb20d720c935622c52e5fa10eed29475061a26e2c51c207570bb5726ad842e5c35978d542ecc5b3ac22fc4b9555f9feb08ee71d943b92eb56485aaec43ae42ee7baaa0a668889ed6abf708e317266afd6f01176176877d9865b92e3ed7e3258a18a5b986acce5fa5056503dad57e5db845d5c6c91c6b780941384d5315e331058567a29728d809e22c280bf457936f164843cc443d85aa0ff5ac044389321e02bb07545a0278afdc2ad)
(batch 8 7 14 0xe90c54b97e2fc20cbf3b6e249d4e4e1da972fcb597d540ee43d9e5efb02fd6e649d60217f2709ba296f01585fa2c24eeaab9768b73f4e30aa9e2b75f9c701078a94ed51576e915578b160b411274bd8a324315aa0de43b5572a37d812237b5577aab14e91d2aacbce382ce474aaa15afb0872757e7186aa1d73553a5fa3f4e309d38e72c50ed5d89761ba60a14156856d6159e8345295fa82b26033505554164c059a19301354ad3366a788384de43ae4c31551955970962bf0504ca990f6459d57e6aaddfb31))))
(branch 151
(branch 125
(batch 8 7 14 0x9b62c0488b5c0665f26d0ebb08da1d769c893538d710543aecf57fac4404f622c789ec6308b538555357eae51b3dc057e24aad2fdae0f6a70a743ae4bf51841406d24a6d6a529f4495e2ad19a1d76e10873d9360d63b97e7b26d5e21c27aaadbe66385053f5167b5384f58a53a1d760711959aa70953167af1274629365389ea9cc526e364ec14ad4984f60aa2bfd46c9056a4cee314ad4cd0e22c9309344ab41fa8ca0a6d4994645b243245b1b50e20a6716d260be9321d46315173953813eca0f137a4cbe87027a1d267703343a9d76d5)
(branch 75
(batch 7 8 16 0x808ed38572829ec7ea027a896a32ed3f5721fa4056196a32d77fcec414d75087e9e28297d8a5547a9727714c2f1ae25a7fb5cc52fcf12e5550f16b972e17e878afce98287f9ddea8badb0c8e8bf061d865af50c37ea3af1708cd30c74ce4a547501828386de9d51415556cfb053f4f631586f16488ea0a08e7b21d8ac930dfe9b)
(branch 95
(batch 8 7 15 0x76a0a9d1c21c27d3140449333d3ed550127ac57890e0abb0fa0da969fb017082193b053f5929b0789c647aa89ec15553c41e33155536fd12d4d6aa8ebd5c227aa2aaacd3c4e3019b554f5c67721dd607daa98b3d475e30518afd648eb04abc6aa50b24555415082a2b4dddc35578a32bb769ec385fa27af1033d6de2fd64a3a56dae7ab0c556664055535d1603c4867b22eaa6bd6d865381c2f53b4f645ae4eb5184051a2348613d42a444051a7ed54a89f4ce7b202aaa8dc6b7)
(branch 55
(batch 7 6 13 0xee9b038516fd082c75368dba48d89b8ebd4ee3390ec309a9aa76c650e1da770b69b47d2950e3ba6c354ff3c50ec582815a6297d0eff25a8eb2602bb0fd439fe464fd5c9191c26a862c154b392b45cc75ea05dcb5057fb847fb2602a3078aee0a236c37a8769ab193c46b5c95ab7)
(branch 175
(batch 7 7 13 0xeec329ce31e31d3243263214ac3324bb17664a9c1234150a3244adeaa2251d16e4394e1e28730ce329cb6bb7488729c14e7b6491d8b051196a89b7086296f518298630cb7026ceec378d641673ba6d87518ebd43c5860774590ec32d96e64b5c5aa0a14f055d9c611d3da9cd709e9ed4ee30b726dd60f6b77191d9226c43aedc301)
(batch 8 8 13 0x21c38e0a1db19415febb0709aaaaa85fa828aabf4aa97671c151d7485467305465550d649a1deac310571b244650e10ed53b5760e336c0592a70b73d91607b5a9923250ea74d90105bc14e19c8b78cbd546029eab197aa1c4987ea0a9321c7b53827a7b829fea771b244593626c50a0b5b1c282bd4cec31c21ec14b5d3ba4ee9829da405fe1aa3d9c70510e3dbfd4ebb0a314a4396abb56dfe1fac94980f13bb86b6fd61b5cb773))))))
(branch 157
(branch 91
(batch 7 7 14 0x5aa9c50972d53242851f7e88ed707d7a8f50972263aed5ca0abf04751aa77a8475e276b5c82825a893dad4a57fba41395460a8ca36366a83e9ec8d4b4ff11b3dbb542f523846bd4de3b55abb080cb4f53d92e25a8ca3692a720fa46aed014b6be7b09c9f52d3d8bea304651a911f4f6bf24c0fabf3da5e0ae3)
(branch 127
(batch 7 7 12 0x14ecd19bb3b54d71190ed3563282db5771b1c65ca026295a6496f13337c1c64bdc0c5c4da565808c9b0a5d462ca5c56162ebea78789eb711eb3919301b3a1c043438f77323a97075d8c521c629925b0a580a32fb0b60e156d84478d6690d68d318c549a5c2c48d47916528b53b51943926bb6bcb435d761e2c52ec2edaeb5529621772d464f13f5aa465114059331)
(batch 8 8 15 0x25c272d52b54efb3b49c9daf509cb55f6f714f01016b1d384df073dc97568a2ac30124a829aafb06ab348d2326d2b5f683d7d4e29dc6c925a7e81e30792bf52d29e0a25d0729e3a24426d4e83b24f524a88a72fb20ef16ab141fa76a5a92aca8ed7d9224a8ea3cf170b5c20a76d7e0e80857d1f053b5ea37aec07b7da758a12d5554562a6dfa26cfb089465f6a72edaa0f17a9d2bb2da96878b14a17e8fd8cb2428aaaadb19538a30fd64a9c96aed8a2b2bb4e5ead58286aab4505ae56ae44791941d725687a91d4e25ab56b892bc4b95faedda87)))
(branch 127
(branch 142
(branch 93
(batch 6 7 10 0x41cd729c0f6a735de33d14a6b98a7adcc546eb6714a27af17a9013c55a14ad72b6626284da94f574a64234b58382fa0d6e0be83056cc5e28b0be936b9d4272a8bd4c58396e1397a98a749ed4f05)
(batch 8 8 14 0x6b95ac94143159218ac90c9358be972b9ae16c2de0a5a992629ec635386badcb52b45a92ec549d2c1ae321e3314dd194d5ae01bc5713ee28b41bdc17d2e7bb14770ee5053146405f7ba0e321265b4bdc4ea1d2774c8999eb5e96078d2dae8b2dc938db0c4cdd219d076281eee92e5194c4ee33b0de218a9301dc5f3a98b718cbdc62a9d061d47b875788629d55f8ca0ac34b80a3512c47d7ab0c4c53288b156a0ad2d47b53c04a0b15929b))
(branch 154
(batch 7 8 14 0x1f6b912d7a856a1e3215b3d926fb15b1ed197d906a70e93d6de7d858d2e32a366852cee4b85c60b4b41ba43a65a8ca6c4bae42752d7a9fa2e2f54655b82a8587393140877da8e5b010c5405197d849c643f54ab91f6c55185ac44ed3f586d711a56880ae36f595839680da3da1e3288b54e15382fa0c872228cb14ad3b5aebb)
(branch 152
(batch 6 6 11 0x444192fb14b64b151988cf4324b08c588d4c80d0696355f62bf11088e16beab84cad6034109b2b561446be15b5f43d94172b588a02e15dcb40b8b56726bcb4f1a9852d5b61b5e82fd)
(batch 8 8 15 0x82a8b411053f6829b52c7d81365ddb603055868235e7a2973d029df7113d67a0c6a71f6c3cf4e982d4c53d06731b08084bb14e9b2c441eb3d585655be7264862a4e0209315ddb61404e16bd4e9618b0118b5335df61c2d73a4c50e9b485a9d3614f4d7316235f0e93148f4389ec44e13b5ae0e1509ae88cf4e9107015bd4d76080b14b6ac2d7b28629d2c37bd2c2960216a56dd43c4ed5ca0361af98a16f45748b916a56c05c220f050d75a98b010e180ab441e0a4cba6dabb18a5d86b97761b98c52ecb9176e1808355c36199bee832d))))
(branch 97
(branch 142
(batch 8 6 15 0x8f9bc1ef31045bddeb75496968dafc555fa7a9e21e2f53a9ee0f745946bf05bd54ca5aa5c9b70ae411f829bc974dba43d4ae1366f2fe0e17e45bf50526d2e2fc8b7bb141eebf0749948952bc49745976d71ee78a0a5655108d99c7778aa24b9d3711e29bc65ea2a2f53dc1da529dd160eea54dbc43b5064d826dee8941cde144ee1127b9ad6f191ee3b8a54d89b74a5d720df05107a8bd483bf422c8326e32f70fd3de964da5d8a1257bd2c565517ac6c4c5eefd1eeed5f85299c5725c1dde28cbf47b8ae14a49bc4b93bd2d072edaf5f)
(branch 154
(batch 7 7 13 0x4f592c52fe96a9a6f113b435d3776c642ab113857e0d74b97ee104bb5cbf709d298d7eb60889ed0e70ae42feaa9ea62748a1385735335696fd2aa4e5c676871aec71ce5d21c72d2458b051d2b0a0a3850521d195d81b5425bce346e0a8cdde72f5)
(branch 136
(batch 7 7 11 0x1ed254c415b929f5e22dddb5505bd55fa768bb70ae424b3d43856d2e8b7ea0e0a5916832fee33d7bb144960a106871dd76e90fd1fb2d495168db5c043d2d072d6284653da5b15926ba4a2aa5945dae33d5558af1096aede28dba60a09b43b24164814d9e29703e8f6c564afc4b52e7897eb935dfb77)
(batch 8 7 15 0xe915535c835c8bb5099220ea135d7f251aa7b9373551b1eeb9afc648fa3604378b14a138d923c4e35d8a8c7ea61e2c5af86285098a74bc4afb8d775996841eb676d555f0c93b5e21db558d83bd54c971843bc4e308397ec5789c6c9a9d464a07771adced07edc67aa8b247492676d563205bb8e4a99bf4ed09d6295b49d337e892a25da24ae356d3374a0c38dd2314e99691a0dea11dddabba0852ba46a83a976a11771b7a9d21edc759050a6d0e2860e4b91b2948da4dea46dd271d4e7305))))
(batch 8 8 15 0x3f4065216829e9ac5d68a8d9edd61069323692aec75a368097692a9dea1ec22c7b53a66eb5f81edd67eccc3d57680cb40bba0aa2891f6ab250239ec775dc6dc6125719f4ed1c63ecb5d3050d707b5fae45c9af197e9d27b8a72fc0f745329555f9d30535dd63c50135d7711075c054e5f842916bf0e13b8b52354e6baede2082a9cbf35eaeeb9b8a720daa4ccf53dd7214e5f8df013d4569eabb8dc7474a4a23e53d2c6b822c7b5fb854eeb08fbc5ea404f1569d26baee3a0757eafc5f8195fabf5c9d27b098afd9aeb0815aaee2353))))))))
(branch 141
(branch 113
(batch 8 8 16 0x4fcbc202c95397641c11932913550f51c563474059aa749840676afc1c1ed9a75a9d3e13e499dd8614a499dc2b33d33b2419c77459264dce44d912096a13b8219debe9f9b8929f47a8a69ea5980a343d8fa5f82feaa7b75a9c11a77618f5046d551f9d95ebb23892a027b5fa242eeeb9b88d4e5ea036cdee34d2745c55525a349caaa29d3eeb8c83e9ec27cd63d8eeeb2be02272f513e35bac20285245d6a79867b24e7aa15bc14504c966814b51515593bcdcaf15e50ade0af30b7828c9405052dd7f0b)
(branch 121
(batch 8 8 12 0x105026dcecd8885ce4e7b176618c3739dc73a7666a6e0a28282a6cbb2dcab8089b0debb30c61addeb1f0544ee9b6194d111559426496ecd4160201b4b67719e0a9b62cdc4d95647511336627aa4a029936ab66d048e8a511f1d55d2c297655059ac98082369a8eb3416a9b2ad9a58c466ed702e662cd88856d4f9cb345644e64f5509393d3d5ec582828eab136cf1cec566c44ad4168a13966977054c5ea49c2829b2ad9b4724e12655c9d9ab6c164afb)
(branch 97
(branch 107
(batch 6 7 11 0x9b8c88cbb4f515c474f52d84356de28c9dca19da7a8f58c97e961438eba51955bfc21c8b7a8a3a2e3b07)
(batch 8 8 13 0x39dd3050def505dc7e0a78873c7456539738e71cf1f53cfa8ec150b335d2049ce49f9ba3f057aa6c4e6de94894a0ac5ad87aa0a871dd1d4d83ea730504e6b75f82a851d27ab90aabb6321db552b33d56e0a8eba4de3b54127262ca41dd3d5d84dab35b9c85667abb2b33962c141c6da1376d7487529572aac75ce3b4e903bd6d164998a1397399cf54d80ed26774fc14273057a97227c8b74c766f070ea43a3a2b6e939d3747c1f4871ee32c9137564ba37c760a03c4f73d82b25471e282ca43260b250e94d898aab0b51d171d838131709be0e3b96ea3c75eabf))
(branch 73
(branch 131
(batch 7 6 11 0x141929aa8720aa725282817e3b057399214740539476970527a82a3a7db24252f19ea8a8eb9d5ec51fe8290e4d8ed1e264b143d60a8ea6c76a86964144a5ea82a7aff7d90502fc15424f58aff25331475cebb)
(batch 8 7 14 0x7fa1682c04f50cf809eb3707099262c050e7a867c04f59b9054ddce9b0c57a82de0262c166ea7092b85760eee121ccd20a6ab241b48d8292abb5082460b2739cff07b82905738272e7a8c15119e99a7fabd8a21ccf3843567a6699e384d54050e3bbfce7569053d4809d61d6d56295e5884be0a6d64cf421daa6499ead0d506558a440e3555163292b244dc060a1aa58c65017f827b15ce4f4c92726496b1914564c04c588b354efb))
(branch 161
(batch 8 7 15 0xcd19e73ca45d9f65387d94ebb748bb1775794e2c4c94d976fb678bf5b8c50c618d2afb23aa710ebf14e0a79cbad8a5f9d28ea6dce5541769573873aeccd508c6fb13a4a887758bf8eba557050a782876a1d0515f1d08fa7253d4e0a8e874c748eb24c69b73c1c21d275d810e9bbbbeca767843d4d561d6a75b864b3cb719e5baec4d9aeab8ec0423ad726d05558324d54154efb1ce26a6a8c982a9ccf7da6c80a3a748cd4651d6baacc6ff074afc9b55809b66c660a8eb9c415768ec1ced1d666a0a136e78eba452d4a55c04a70b)
(branch 153
(branch 85
(batch 6 7 11 0x1557599aa7c1428ebf4dc9b0bf9bc760a7fba456e7ad723a14188b5d9a475d28288ea224328f055fc0420a87bb82fe0b552eccd7388cc1525a39ae0ff6bb3466b545dc14c6fb)
(batch 8 6 15 0x20ae720a7390539ce129afc9f1cea70e75f99e4f94efb0bf64a031f1ce3fc3fd8a3d572354e7384ff56a1c6a841489236eeb7cf5fe3fdeaa77d8ff0ed416dee74ee0e0879ebfdae0af7da3ee721620aaf7388cae5db070d54151d73a9cd729aec28e6ba7c87105a395acf0bbcf60a889ae44505a3835e2280cf42ef51a9c15fe0e16bcf5553565e15b194f5254146495aa70a8c951982d1d9e088a0ac943b3cd76698df601f687b6d1d1d5ac1441487839aee1066a7b0143a16c95f88298e6e9b))
(batch 7 8 14 0x3fe7af12ad77731118083a4f543a6ca7828a77384dc15571f15e4dc1c415d619b014153626cff27a4da0ae715a3690539e3e27a56924f522d2523a1c35536709ea775d89aa4a9ea7c10152cf5febb6b80ce9b35e22cd495055584f622d502c4ca5a9929b88b35251014e6aa92c144bdaaf535c4467a9a9ea18a64977518293d66bfd4efb)))))))
(branch 133
(branch 140
(branch 113
(batch 6 6 12 0x2c5293247d8bf2022aa7b5f8a155adc8341dd7050ea64830d7eeb8282850638c159b3525213b66b26032d0ab20dd6d5)
(branch 125
(batch 7 7 16 0xb93fc20d72d54c4678b180ea5320d7363a7ab7115582e4eaab1065ca34cf2c4c9b0805f73aad07637f9aacd08324c26a71baa72ab3559b051aa2e4c9172d5095bec144b851d5711415ce678679dd922e5aacd99d144459a1fe106ab1573966c45ce19b354459e588b8d2cb10b3a1d0651bfc10e83b182f9d4831ed46b914641b35ab2d)
(branch 95
(batch 8 7 17 0x20aaaa6a94a0c29eed4150629aec8b1da94a0a7b8a7abca2bac9b99a86c908775a3a11d3da3c9d0bb76a0a9599ac420b432d4a6b7037a0d021d6c5414cd64820cfb053356e7681c51144bb572a30a791d2eb4158572ed0a7d551d7689162bc4ea0ea5cbb4e93c466a450e314f147652254831c60ac316e107552aacd15b2e51d9a92a5d11d01c56f1d4eeeab92bcc321eaa20d2a8901d9d45d66a835c8aaa0d9a2e56e2e50f4f7685bc743b6ce3356e73dd419a83739d3430a0dfd35536cea18174be41d0dce50d5b5bbae0a1358ed3c66d8c82b0deeab)
(batch 8 6 14 0x76a1c759fe678419fec543d2cf725cab029a8343b54c37883a90335474ff7b856cd4cd1ce559871d74882b9e020759ab0c43b54475ab053fcc90c99aa3a7399a82c0426b458299a18a818eba6869b098a8a8762855cd51d8099a76a0a09767a6c66a3aab16e669d276a0a83a183ad93013b546025d22ed55ba5871f10523a82a4d8a5c86a992836684c52a93076a5a934a9d28e88124e0a5cb9c2e5aa08796a9ad514d5cbb52a74a0a835d8973c476a0a8eba429a831bdda3b44b9069898b1d7bae5862e40dec35cc7555013e7521ee2ed5c98b2d0b99da82a6963451870518a82ca54707))))
(branch 128
(branch 142
(batch 8 7 12 0x82b14519d2e70c5414c95199e55a5c4b9568285bba42e56e64b34225d2ab418e7324992dd471f1d2829260ff55592c511a64ab45a9ceb951c1c528c9628b5324386e32d33d5a04da5c83b8cb4a5906c916eab668938289909baa867a6de371415d34307b11ea3aaa3e0a7dae0a8328dce26c8328d3214f82931709a413270a8c83b38629c2829ee9f456483a69e8f8755ca8d6e15ca316e0beb739d461ce5bd56676716e66d3d56bf)
(branch 143
(batch 7 7 12 0x4d4a2a5a9adc4a2a5a17f2d9aaac96d34a2c142657e2fd9252a0a6696e1274c57efd414414ce52b3557530875d9560b7a2d054d097a6a22a0a6c2c341a2a5aa6aad9a08357936f15160af3082b84cd9694f4166b430f3a0864aab117e864bf66aa68cd2e453572a596866a5aa2c9e0aa3)
(batch 7 8 13 0xb97ea8c3f546bf0cd418cd2954628a66bccff628b52a61c2a3ad98b454ec4d8875a93a62cc4194f6cd5f8b926c49b160f2d14a6482b66a875d8b0b355607b3bb1466d3c528ee43a5abb19aab798324eecd1fac526a550e16698a7fcb54653e0a26b610fd33557530cd3b91e5c956a35f8a0b2470a8282d14282b8d2d05499472d838fd05719d56cd041a8cbf2ad6196b245fcd5c727)))
(branch 116
(batch 8 7 13 0xfb04cb0dfa1554197eed041afd86fd0bf5154661c160e0a55c962a3415f606196e995fcc4fb71c9c1f74566945768bb078a55775930c9397741829053c4509e2146b9a7d84c37e855d1d35019d575920d4752962fd988107615ccd41565ccd6fa71bed4d52e731f02deaaa35f986739e226c5557e78cc478a0aaad0d563c4a1b0cb703ad557eed02aa755fb34a5988e72fcb7a1aad0614c29ee7be839e9ea330caba0c7cf110726ca5519060654da95e2186755f875136a555cc44b9ce5fd5410a3aafeaaa5861a94cf2ac41a5cb778829556f198809b40e16e37d9cd0d731d)
(branch 113
(batch 7 7 14 0xbf619924fcb41aaa32c4bf2adf64d425cab96ce63e0912e5f6d52acb72c4cd1625bafe520d56297e5cbec04aa5daa55d667258c7eaa1064bb54b10a55cbec5bbc4335725b962ab16e4d4b1ca6b65cafe62fd1594aa8305)
(branch 131
(batch 8 7 13 0x3ee52fd19b4514151906ed0565063abb586041bb4ea9fa29292ed4a0da876acb47d9fa94a9a7891109328cc388a7cfd4e44ed4a619fe24cc3acb2461ca65ac5051987397ea0a314419f682ce4f115930de32d938519872d888a32fcc58ed541727db36222e4c530c0f69530dc25553213661a5562bf7e85f987415640d543a0ca35c9865fc4458e82ac986f1968bf28c4a57e830834b58614ae72d4e1518755fae63b31)
(branch 125
(branch 130
(batch 2 5 3 0x49d3b41)
(branch 150
(batch 6 7 11 0x2b20b9519e6fd9399a70c7d111277881e6a5a2c44f1354ac9c20e73a906a354e2220de2b93dd541aab97e89f2ec21cf76aa0c20c756aa8e22041a6d0e756687eb8421cab4d977110cd55a8d7f31)
(batch 8 8 13 0xad17266825cf320d9b611064e99ab94c66b110f328e6a2e421d7e6781a46552a8cbf6288d0653db54cf146a55cd3e522e421d729b1394d59aab0aca1d5e832fc355726294aa38f8b9026d0eb93d83550eb9335060876aae5471f1725ec51a82314b915761acd8e7327aa82ee8b4b9cef3048a1c21cbe419edaaa327c2441b5221ed64836a84893641b559a7baac04a9d4a69155851ab5c2bf03dd56914aac662fd)))
(batch 6 7 12 0x6190e64a0ce70b8cc5616a82c35961ce5314b92d12f5564894a0c8882ba0e52c35f88373bf41aa834392d05d3b90615a834b5aa875d875936755fbc43c68305)))))))
(branch 131
(branch 113
(batch 7 8 14 0x232c319a20d6309b9dec675d7d86324325f666a7e761d6c9101a99472a6c975abe314fb05d8f68f26c8e7db26769f0f141abec3928978fc1466a0a3252912e4195b1635054d3bbac9b9bc158607b50b3505324bb6a812a97619aafd19a6484f587635b66e5dc1562ff)
(branch 125
(batch 8 8 15 0x31546a0c142e54620c5ca8e5219aa320cbb82b9c2db3b3fe0a6681f6767f93f05648204bba29ff0518a1267faecc551e0b292e4539067fb3494b25ce3253b3fc4f99293252829fe831fe126eb3fe0abb6ac643fce71063566747669764f83249327cff628aa98d7e9d0a3d16669cb360a2c6a354d33041b354e628a720ea62ee66e72669f065a9a66939e8a3b9cd50934fa8e5d83fcb95dccdce6ab165b110c99e8a73160a2ea4eb24c52e4e10d5759eb05082905b9aedaa2db29415922b5c293a3848afce124c13b334e423e669f4d87eca5462524ec14e11413aab526c90a5a4d5a66b567725)
(branch 117
(branch 146
(batch 7 7 12 0x504833c4474e13b68278dcc2b5da3b4d566911499c251d2c419aa3241bdaac549c14aaa825055588a3a474ed56e52bf06f828438de9b649c2192cd0ad64a8c51993054f80f12460ac51d94241476a0a91474a66f618ed04a9ec871db2488a0a0ecde9109115cf645c757f5305cd274b6a8de70828d6b4b1bd3e06947a1c10e8f51d2c9311d499bd9254d7f3b)
(branch 142
(batch 8 7 14 0x1ec64a029b8e941abc5d82149980a6ec96295aa30d52d50658a9c2b59254c2b5fea9a8e02060e970164bfcd5418ff53a7cbf19a5f93b1634c65280831d8e6ebf080a62637fab5460215926351ab4204c641afe8610131a6d8ae707704e66e9122cd66f8286f5a86f1ddce2a6a322c6b20c4181da75204e241ad6524a6a76d1d2518988dc8b28d4335cdd7ec304086f4e4e21fe6b9bc1451c058a28d5a106c96b82a2553bb9d4e93)
(batch 8 7 15 0x7497e61c14d5534ed041b0d39ad85c5873d515519b8c34cc6a8419cf75546673d0bf668e730e0b450a7829aa13f3d739db5f888b8a86ff09330dff37a6830cb6d8e6e99c145f9869b9fe30d72eda0859dfeed5142b4a76a992768de931ce76878bb45f9cf053d9262ec9f6acce7719051c65da6a82aabf769ab116181473b5fc642b733a0a8e9dd141ec8720c35506b988cf5cf1f0142b561c6561515da6a98a15b1f543739860e730eb77562c660a0c56192630cc564c6408fa0e32bf4dc324c5359075f61842b15fe142ed41420dda6aae449992c573d8c73864b9c64b0e3343173539e9eb29)))
(batch 7 8 15 0x17ec588a327f8c52e52d4f422282b15931f252b09114a6628287eca505a2c642a3254a511a99fe4a5cf5b3d8f14642a26f9e9458c951192a8c95413a529a9c149b8439ab3d0c927d8b2d4145fc95e2335054b5d31113796bfd360ed4b62294a0a7a8e9a3b0c3b65278972bf2c228a5ca7b11354ed09557c142e65aa2a0b3b8c8c32e40c6b943c44d541482cee3e4c4c520a619731994b9c2c32d73bfd7733))))
(branch 143
(branch 128
(branch 117
(batch 6 6 11 0xbf08720d9a20cbf8eaac3b99a1571d325359b93578823d92c52d4106ad6491acda0bcc33556539765fb848885ac453b92a6a287190b8ad547372acf18eb3c5f83255b372ac518a64d95641afe3ae7)
(branch 125
(batch 7 7 14 0x10528aa304d572a9a1c7ea0a9b31850535749eec541506192fd414a52e546e717226a82a823d99d7e17f35335115041ed7e5dc145fb9c5c93624a9aa0af79d8bf7398e6617666c14e74186694b0517ee751aac21d9282a220a59aa0abb10eab73888b350546851b14f631462c145698a5ca8c19c9755992cda0bcc3f4cd79a0acf)
(batch 7 7 15 0x70c155d1417497e3a4bf789462fca35c8bf55c7428c87528b92fce98e852a1e6a828bf70cb41af41056a5e82829cf3b518f141419ab53c50552c74c9081649334139c66a0acf4d841946c533cf6504c939c3251e1dd72a31e3055d8545558e91aa39928886ba0b342d63a7e91d7b811a6536d059a04536d0536b941556f3)))
(branch 125
(branch 121
(batch 6 9 8 0xf6954d8cafd28a0ce43b9d3692b34141418f6875788751b14354bb7aa4a1aaf524f255b6a239c7b888335464d95ec517393c968305)
(batch 8 7 12 0xd505750564cccc69b0752b5aa334a12b592465112b58a0eb115ca8c16d5f977054d91106aa7b114150ebb998d53247b98b1133505014f3d43b562282aed0617329504c94d4759722e5fa66c444659a5d94b0551b9c1ee895c97e4d866ae4bb326660ce439ee2c28d3f4cd73ae50606539dfab91cebf518419c36b0f711176e92235505fd76762db53a885fd765224f472ed533368325828cd354c920b27051906b96a8fd8286aa0c38cdb0566d1c18d9a5d848afcbb33497519051117eae506e78caac70870c151107eae53d27abb88a5a58c74972b0a3256dde6a3a6a6634ee66cf))
(branch 130
(batch 8 7 15 0x4d812a4193cf6e755b0c252c33547b2ec1c56a12ed54dea29b79bd42fc830a0c766e9b39cbb6189d0379ddaa05b3bb5511274438ef2961a6c788a0c9e4abb020d0e1867726cde7b6a86f9ba8de614605d3da1d761aaa0a1cf74d9cef39db1414b1d07b20d56c399ba426cee1dd764b88325cbb578324834b84bbccc94ddac41aed8624a8cb34c3079a54892458666a5d5625c8933425cabb1bcc7ba393d0be41aec3548d41aad6e2bc97255255043a5194968e7baac0beab3d92e1ed4211a7b5fade76e3)
(batch 7 8 14 0xc5aeaab7138c2e57e4184757223a6b26c8355c643b5ae8e88eb5cbf55d041ac8355937377b87e99aab155558ab78827655a26aaed33682b91564d9e210e41aac9ba6d4b25036a0d861fa3da8cf76489b1ede219a0f76316d0e9b73b15e623c87324f139d76156b9335d711))))
(branch 140
(branch 125
(branch 103
(batch 7 7 13 0xa71aa88a6b312bc3b9294d4d5c08c9355359894f431458299a073aedd70533449b5466b25423552956888b347ea0a5a99a2b44f335aa935380d54dd9e8f114a4444f72f0f69799b35026e8f672baf788a529798d73331aaff)
(branch 115
(batch 8 7 13 0x4e60abb0ff5dcbc2549b29daa07fa527d75c15762ad7e26aa715ad517eab6693535443c4572a320a7b856dff0520b2927ac951ec683126829ee5d87fc14c94a482aee5e9ad0c24c20d8a5f9ee8a07182a2264a0c56b540b0cd5113a9ed7e50906ab6682ee0a812749f1414393ed518a66a9c0baaf6295a5399a930cd1113dafe0a6aaadd6276b888135652fd0b8dd6622eeb8d865a57c2ce7b7ea168b1119b410d533412241b3556518f64fd9e2297cd57333)
(branch 106
(batch 8 7 14 0x4147a826d4ecd82a4c0278cea766c15272704e60a9ea8ea7499c60a8a7b5f53c1546ff1d60c52f95a934386492a93066b24bf5b938873fc934b8314beff10ecd10eb9a38439fe6306d4f821cda9f3fcc69b0b0aaa6d7a9fe648414dac919d9a93192a353810ea79ea6c0b92f94ea343bfc6056d43926eb14f275dcbc4f8c62f8f626c892220ea9b3dd1c17d42932b50e26c5f27cad4b81b59ac9136c52b46693e64b8c1053292acd3f4f656a8c54569bf85ca7c06f953db26cf3353cec4ecb95dd0e09694c8388ae4b6a4a41c168e414cd2e64eab)
(batch 8 8 14 0x88a6acd2ec3894249c2fe929ee67475f96a283272357705262a299a29ca2d049f9d8b55047b5592549c1272729e76a3a7e0a414b0a7a29d434e60b277f8829fa629ec3360aff20a494c50a7939d70594a4c2aaa89ecff1264fbae0ae397b24275260715594ecd3f666066d464af549c066b8edb51575557a8a793cbc93aac5f547998a738d9207b53b8cab66cee0a10e4997c538a72edc649c14f520a559ae0ca38a4c4e60a7b53b35feb1))))
(branch 153
(batch 7 8 11 0x2ac445051eeb641413cea11a4f4188e9aca192850bb52a7b55afc41b5c15db5a8f6753e3a16abf12a4756a4e99aab25a9ea3b37888545ea88cdcbf23aab82a6c12e7b26d8627c9723d5628e7b30deae3)
(branch 123
(batch 5 7 8 0x16ef530c26e4bb0d3625f0516d4e60b41041a2d86335563dcd6b6ff)
(branch 127
(branch 113
(batch 7 6 13 0x27a9cadd4182a6a94cdc516d69c8ab414d54e49cbf6823f652055ac5fb293564e9a90597d6c535562baa2901a6c14d51d64fcd4334b16b993299b9055365f431ea82853c1482d04b659c2dd265193675082a3d1abb20a9f6a829cf6cd07b479364acb45d9ae8d5881f56e53c152d648b116f053f409ad9cceb93d91e4e4d7389674ab35560ead535c6b9aa9ab34c9139adc145391e6bac52f3b)
(batch 7 7 13 0x4191d0c5a6a4cab14d499568315664a0a415aa1aa82b15275b12953828d8ac9354ab3a5064754119a9e9aa82b1527630e9ad926c39b847505404b53154e332ac82a3a628c5324cf4d98c2aca766972629aa83046c151d74b0e86eb))
(batch 6 7 12 0x1d2628e96187395608788a0c9161d6d7e0d54998b5b2fc83538a714e5fd455d0a7b599f4d0a7a888329ed3294be870523ab3ab62aca70b78eb5ee60a75b99e649571da1c04e3)))))
(branch 136
(branch 125
(branch 146
(batch 8 8 16 0x2ec9b2fdc34729c648c93354e6ba4c3558a2e462b56e6a333c5d9925f82e49b4f8f6e10f6c9176cf1aef35a870aec6b83dae4d709b5cb853133ad4988979ef7d5cb54da2beab070b3eeeafd8c314aba9a5ed79e93b28af316126d725fb865a31427a7b62b244ed5664afcb94e814e7b21d365fd1d0116558d6147815e59809ec9143aac5892655b3c21cf624c515615a4c22a93a7b53b246450e20c8755b5c11e6db085c9ed0e0ca588f7613bbcd9b332c6106cd356664f50538458ccd99aaea60c94d92733678c535c6b936338ee67b35e737)
(branch 151
(batch 7 6 15 0xf643afc9727cf70eb2e5ce6b8ff1af019ea62bb26a6a81b53643b5505aa80b5248ba87235aa36aec7fb1446b367aa725a9a8315fe63054576ff31c067b330956689ea62c90d73267a80b354e0a79d9af553fc15b2faedfe3fd9a4b5ae64cf58a931fa968385fab93547e9aa4b44fbf57373aa8fd10e0f64fbf4cd5c9327fdce6205f21c8953b542eed7998c5b9bfe7aa3)
(batch 8 9 17 0x9bbf453dfac501eccab92c5fb311ff3d018aa380dbe9e19af31725fb9c147615c87b5fb84738cd798cd7f87faac43aec9f069294759d9cea31ed720ffbbd842ad9a8287b5fd4c06552b16d2b781ed5789b3cee022acbb334c533dd34f08726c51959438f6d55c97e0f75653ed5156bf2c43db3dfa66cc4087a9dc5fe1ceff38576066a0d8aff6b8cd80cf66613651825c671dee35328c51a7d2627c2253ea3799aa12682a0c9b27dcec51ce4f89f39d4628d3355ae4cf08328dce4f95667ba66f2d)))
(batch 8 7 15 0x61afc830ab047906cd55b25ae055dcd558ea8cb99ce835fc044b40ab96b5e9e20e6eadba49688306bad65b4f3150556e0235c1aeb596ba49eb9e62bb999d6ff12d5584d9571d4955b5f847506ab9b81ac8355cdc11241a5ab53f49555ab7310f14dd3655c95aef7020e5ac57f8b50a0c9d56328ee4db341dc9b3493ec59b82ab3755bf40f7335576b9baab1d020dfef72ac195569db369e31533066aaed6f79b9372aeb72d12a6689bccc256faaa986a096efd141195724ab355625535648f762cc426d0626e9b4ed6a09b619726d5583dca6669b53b93c95aef3))
(branch 128
(batch 8 8 14 0x2d42aed34f4140beab20ee65ac064a3d9f6992d4e6e17355a0c936b90523c6499e9b96ea339c832ae86146834f441537532e3330ab419362dd4f6b082a6ca36495641d3428d6a08d20d4eb56692f28d92146c9146b562d0dfeeb20a2dca30224cf5a9077151d2cab9b85681ae9655ae51e4d8eb62cdc628b5314ad66d0dfe39e5e09366aac66a5aa5bfc26d6b2f3c5aef314a6295624aab0a5a0d3e0cea53fd56b925cc56b8d71164d832d94b549556b906f4db166ef7)
(batch 7 8 13 0x286b75f98a4dde7273dc17e61bc67a9bba414a96cc54161a6e3c44f546419864cd57377593710552e860b5a5a0a4ddc4b19ba62f32edea27af11e2e94c427af14c5eb3713d44852cc5414ddd2ab0b5b4931106f1a7aec28c9ba6c835a8f7045bdd72f100ca837ba9572ab98bcdaeff)))))))))
(branch 113
(branch 141
(batch 6 8 12 0x3ec1ae53bd59a09d1b5aefb4ec1ed2aeb649870516b5cd5b2b2b97dbcc828f310a05336a84ce4a8e2314a114ae93bc15867dcdd0b)
(batch 8 9 14 0x18b0502adae9dc05ee0bb80a872d7fa6f1d035906565415ca7ad7799926a896a0b0150d614f5412e280a82b0cdc9ba7b317f85dc0531080ad5aef31015ad7e5f151314d9d61375b2ac9d9d6649ea1aeeb3d65efb30e0a1c63a14f5b2e6adbeceb171142619728b28633823713615c59aabadcdc047b35567d9b68e4b8c52e5ae1727b2ec2c59a5c8b93351a0d305334b136aacfb53cedff190cd2e6622c73105cd04f1988ad80d9e3a7d8ff3acc355c042a8495669866755d1c162ff6698a18ae925446c14b961a5e330b))
(branch 141
(branch 155
(batch 6 7 11 0x414d774905455f67ad0c33d360b929aacad26c3c48d5c96a6b305ae305eaf3119748b7ba4d78293616f8296de610547ba5eac3)
(branch 161
(batch 7 8 11 0x3fe0ae70ad678adab53d738c515aacd6c3858b3d8489eb9c64a4a50a9c176e17394ec58296129cff8abec0ab73c24ff53867976e77d84d94f053b433df682b9c2ad4eff31986e905da3e0a7dbd47d9615bd5b828a722c1b632464318a614d9a6d5caadfe232ff0ef053d586d7)
(batch 8 8 15 0x24c136ad67842536953d5314953d5d856a2acf2ed7204ac567a56cc427b55bb936105356da9bbfc2482bd45daa24593d6abfd4e1fe8f26c4d95a2ecc53bb9c26d1a18762c14cf9e9057a8cf324b156a9c26e0a2ecc53b93d07782b15252b64e2b4eb414f549c82bfd4f73499513d49797baaabe20b6dadc646055182c94bdaef3d998772bc9b22aad17662cf4255254f45ce4abfa84b95dc9de6fb092c15562b53d20a6496aa77d824b77649febf87fc5556fb998ad972fb1f655cc42deadb160b257984f5e67aa0a5b1369e820a9b36cf5567ad6d86d7)))
(branch 133
(batch 8 9 13 0x2551ac578c648cba40eb3b9fe43d9e0239c21256aac46906ff33632091206e2e78eba48c81727574c75cf014dd0c52841abd6a4d9053f428e2a55ab59226ca30ff368af26e0a528b0bce4ea15d81d34573abc8cc248ca2a5844d8ee41c454aff07f95e52ac2772b6aa20c59d4b80a0af3a7c9d8a0626cf6328e5b554c54f0acac343b3a62a3c54b38a1b3d6a5198b1922a7e9460531ac7b629faf3a790656c9d72fb)
(branch 125
(branch 138
(batch 8 8 15 0x33c57a4e7fa844cd9e468a51b48d7f9e6b911a79b5c739fe79a0ac51424a8d71ac22c931ad02af628998d6f328cd55c99e294af08d7f8ff33ece798fdacae4e9046b9d425caec565e6829fe585591ff0599b14a74f02a69382b14b99b8c0aef590299e7615ca021fec56bd3e665666274a6c11aab828a6b15ff192025c85cbcc324d52e60333ac9fe22cab116ff24d62282b90d2388ea3c8498d7676296aff39c20d4ac9519d2ad1e60d2c509162c45feaca028c8f13547f9e2c53cc6292a539613cd42bb938b5ae2b0a8e6f3d)
(branch 147
(batch 5 8 8 0x5694737354930a36a95b7fb141edaa7f9e6b90774a97212aff2e5e6bb)
(branch 140
(batch 8 8 16 0x4aa8e9a53dcd61a3ab6c51fe5c9ae3fc6a9c2b94b862bfcf533d31498605c2add8428d8aff2b653a02d5a1cbc1b49d8295a384f70931edc273a761615d5c2579ee8a9d14ef1628c53acf55d8bbb032f12f3d92f5d56b2d2543da7436ab420c7b62b9d7214ee12853b14e4ec1e52a4698c831023ca76a31ed727a94770d9caf8b4e3d8170cf40da4ddb577709d72f6a85160a6a825526e15aa845dd6a275c27aa9c0d54aa4c8770ab425cf659c7b5890e978aec44e11776a9eab109b3aecf2f31896abb1141ae59f33)
(batch 8 10 12 0x3153a70d4c32479569363694ed515b7989ebcd8a13daf972e73cd4a06d4d9d282d4cf367cdc2d5d22e6b3c042eb452c34f3fe0333082a4d5e5194b376285c6b667cdc59c5293a3a93b59d7751d869f335c81b493a9ddc9d163c08c931612315af3d038ad5d6709ae0e19ebc4d52758a147b3ac26d27573339282ed0e54d737fa9cd70a75d9e25a8a77f85d96a636aa6c147557fa8a6b83fe032db088d4d8adaceff0b3e05fe931c2d59eb14276665de5a46846a9d334dae65f11))))
(batch 7 8 15 0x55c65ae7f84b69f015dccc4752fa1826d831d035aaca393ae4c59b89baad1d3c4314b978c5466c447883fe5a46c544dc756a9b88d5051d52cada3aa5cbc20d5652cd63dc9d721071d016d1b1582a96ff2e48ea4f3760c042741b53d629731178842696b90955c99a829b4ad559375093d26c3dcf69da67115ac95ae26f270ff6bc75eaf300ab56937017fc7686938649533ce2327425ae50e32eb)))))))))
(branch 154
(branch 89
(branch 141
(branch 123
(branch 137
(batch 6 6 13 0x2b452e524dd9e498a5a6ec379bb452cf63bb8496bd426e7f52cca8c8ee8eabe047b86df4b4dc88a335f798afc759eb50b154d5afb0a9af62254c7aa4a98d7cafcde3abf)
(branch 125
(batch 7 7 15 0x24f053844659a0cd2b57f19a3aa61ea19cf54659a141ada157f478288f04654733d8e2204ad1e3291709cd275eaac24d39829c32f09b9baeea989ec451910519b1948a4ae1a383db35199c83b91e49b855acf20a8c81424a9b49d82cf5192b40e64dd1e6e92a32c570a62939ea4640f2959e8958ca4ae104aa44719ec9d7a9f)
(branch 130
(batch 8 7 15 0x61aa6004e4d3d99ea6aba88bbb0cf350a5ed70a1565865fb8ca38f330cab2fdaeaf8ab30dc22a24dd5f276b2c351ca58cd2f54b798584b69f2acbfa3b5ce219b4730c2b7475597761842cf4cd0daa51dd3ed757d4325127799c22fc5666e4de3ef34e5864dd3ec507319c4a94e3dc7dae9c82ae3e22c7b1feeed761abe2c46b95b92aae8e4f539978566b6ab019b61545577fa3c9412aa12dd0d3ef52b627c9161848b0c9327e2255849d1cc307b4893ea3b15c227d4b53461d0dae10b5f139adcbc4f9626193b692adea0a1d7d3761d8c67ab7473ce8b19)
(batch 7 8 11 0x4894af39bb146193e9ba3ee135c2d2bd9bc7458d534c5ae08566cf46b99a8ecddd228ed728e9babecd8caac2c73735c336c6a289bb5e7abd748cf384c31c2f303ca7d9a6b8cd35e6223c9327cf3a2cde3218737055a6f3d4ab5e3eb511d9b91fa9abe255451192329335d7a0febd3151d06715d7a629cd873717a4de3a70cf68ebf))))
(branch 125
(branch 151
(batch 8 8 14 0x1c35b09ca4eb656e7a09d33526b156cbd151ada7eab05082a4eb679c249eaaa1aaf50d54dc2413ebd88a0aeb2ee8c93ee1b681aa70a6e336d1517aa235504faf4cf88d857205ec450549bacf5ad884af4e113d88bacae5ad615a55b2d6add564f4717a33e8e87898af4e12629b2bd3e0cf47226f31c29f828b6d1c79d6d6b84cdc87a7233451e329e891aab3cbb8285cb3ccd0a13393ef5425aa44c4f50949cf29f0426227939aed7a3d5314f47a87a9eeb713155466bead9617aabde6a7)
(branch 155
(batch 7 6 12 0xcd4140ee4d8ca9143d624f5aa0e6b156b3c1254ec14bd4899a19b0533cd54d84a82c54182a2363a3a467a2c73d3355aab0bcada9ed1e4a62895038e8e732bd7ae904a9e57a28e9570cf62251ca385667b6384abe57b3cafa8ebd3160a9f11333455926334c589a9619b639ed96222c73d09ba3b555b848cd828ad49cb926c17ab1cf55b84a229527a9398a4dc153ef3)
(branch 163
(branch 158
(batch 7 7 12 0xce8493e7309124ce24fbac026a64ce5eaad22282b0c9c93a9cc53ad3f05093445d6669ead50ad2f4a516acdb1936cf0954d85ee8291939aa314d57a9415955b3559af32a61fc8b0789a4ce2b8bdb486592a92d8e829155867499415a4d52c69556de617a79585195053ee1)
(batch 7 8 15 0x24ab110967d2ce917209327d7ae9aaa322ac0a75ed8d571924d9b11127588cd26d9e5b56154448875d85534e4b1d04b1d6cdb25067b1c641cc58bd4eb49d3a5e99b5555829ce71926d273ac2c59662bd53f05105b68bf5b57f141b6abf05928246c6cd52c2c68299d564993f6d8c819c9fb193b050bbc64ad55926cd2fec227c93adb8435632938f524b275543563eaaa6c7ad6d9a142cd49e0af3))
(batch 7 7 15 0x255aa7b44c1d73d8899f53082ddd9e79c7c8fabe4c50944d19056c4ea71f679e6c704ab54ab05e99b51b9894ae6d598878d96aa0fe49d94385262f6264a8fe6f15ca73567a2a33d4fd2c1ea9f828ad0ad89ab3318ad7de727))))
(branch 122
(branch 135
(batch 7 8 11 0x58c829053c539b6d0cb6a7a82c7c226936a913799da51c24ebea3d0c82c4d1f6189551ca9c7ccb55b1c4145460b535de3e05292b053fa3f53618c397b5c44e76558b19e682c7e8e13d4c4f649dcd139793ea7)
(batch 8 8 17 0x1474bc1e75ba685597f5b15743a3c641633db982c686adb868e2c4538cd09d3db844e92af1545af5325a428f65899a5856d56cb0aa31f554669966bd0ea6585815a44e90ad716134b04cb9ed1c8f96256d1f026a157e585c266996b1a38a3d6c5556194aa31fa9c9d5649de608166dcc0f29d2eccda9d6c0a7545d7739dab73d1c26b8af850b36c2b6c94b4cf6fe49eb6122cd32d560f233aad5f24e558f2b4d6d4f474f8285c2274734cb5d8629d5b0b16bab6b08d7a8cf5392b658d5b29e9aa5c665f051e64bcc33cdc28c893bcca8aaa9caa61e751adcbc8fb0e0a49d7f13))
(branch 120
(batch 8 8 16 0x4dc7185c986e39b9ae51e3f3d09f759ae718bf1565fb5ce10bf6ba777f928e117e35c9174aaccfa18b9ab64eeb29f244b084fd6cd74e848a8f5b2b6d79e8c351d7f25938458fe3a4a11163fcf6eed70c371bcc618a129c349da4e8a1529c248d85419289135c0f27f5eb0c93a953b7489eba4e362a7e6e49cd702867a8502a8e63da852abf6baaccf8fc140ebb1cf63e126bd30d1d719635a63223a71c951f46452ebf315383567aeb4ec1d649cf54b62bcc17b815c67a20aacddc17b6371a334733b0c6184f6c6f330d0571a324f6769f20a8eb3e6e2a676c7ca716f4f60aa585fa0a7fa9b0daf0f)
(branch 121
(batch 8 8 16 0x4f49ed0424ebeb0a7aa5c4c4dd3d4a9ae28b6b57e271919a849864f861ad63e898c51376193e12754b349d09d66af6a2711ae13a696299b412464a0ac9c587370a52e89bb0d6a4fb141fc7b608ded79e84e85392b471264a94f2f57922bd33c23e6e6ba3ec31ae30cc535e6e9f8cc14a5a5e8987699a9f44e6e4653d4dc27c779bb0c9bb344f4de3d88f9bd2f4dd860de3dcf5320ff371dd274fb5e0aa109b82892a3e6b93a9619a5727c6193e8cc146690b099b8cd41482c9519a3aac296afc653d31e26718336c64f4cd84a5eb78acdbd6382b8d4b2ca2c6a5c45515ab166e4242d6c71f2224dd3d84b8e8f0f)
(branch 130
(branch 113
(batch 6 8 8 0x2c44957a9f2c6bbb0c22eee0eebba22c34f8bd0759e49b9bd7a9fa3937169b6a6e58d7356e7ad70c34fd165ee9)
(branch 116
(batch 8 7 13 0x996b83a943619bb0c939ae5068615e6bd866e9526ec509f6bab635e2635d190d75599f43a382b2c367a4430cee67a7cd79bbb46b84fb5e32153546c31356d732fe4e2129dd0d252fe8e30c3f90a0af294c3a8ddcee2b709516329f9baf432ee667ab630ccf489ae1875b053aff51b9ced3e0564c62ea959ec34ec1fd86d70431fd8655955545599da7e6e09156ee72701cd3f09b1cdc4886096285244b0a84da4dd5b2fd32d797849d2cbf03f8e6a5679269135c5c6aab186bdc6965c66e24e6be1ec2b4a7c2d285245ae84aae8f3d)
(batch 7 7 13 0x137a393ee128e161a993e7155b5c24cd79bc643bc4c4e9423ad134dd2611970d1d56619190c38c95f3729c774f826d5661c7c22c8526c9d24556147585626d4a81dd22c327c54d56a393e9bd85432514b2976997a6ea3c641c2994a942284912655628e954f83863e84a84b161cf5aeed)))
(batch 7 8 14 0x11d9bb0c9f2f427a9baf5d2ab0e9a384dd32c52f586bf08121495a18b18c85a63a6b81834733cc67335d5ae90d7a59d3191594293238858a46324acf66e8789782153f3d35d552b5d219e61ddd6b4ee27371266199f0f070b5d5b44e5e1af6b9b82b6f3379d8559c2d7a3c6542ed)))))))
(branch 137
(branch 115
(branch 123
(batch 8 8 15 0x8323dc20ee4796c8b11647b849b5881234b26e528cbb4a1a97254994aad3cc14a3da7481adc0427b01a5856571808ad74a634b9b840a94ad0a5c2c04a7c668b1d0a7d2e3a11701a9a3204b98c5f40a6c3869eada967b10154dc28b4e83a9029b22c4da228cbce6e27b110489174ba2a6f1d1170113a08b25a04751ed1e9b52b141c2b7d6d4324632424849e52d12a4892e47c64384960ea3c92d1e4a4ae8b5688f22de652ca5cdca5d163abd)
(branch 156
(batch 8 9 13 0x29f5b52d8b1114a5e834a74adadea514abd2dea9a4c969042b68110252cb4da1a4811ed3a56c9d48a6c5bd3b1962c148fa9e82ab68c8232815cb54a510211194aa4e14984152b165a23e12705a7b14a14940d5addee5f194ebec0eb5b08b5894a49d3e2a09d22dab5b70ab41043db0852cb95282e4ea40b1454d6f478f6a54dcb519369aa0829b0554894a4bd3705464ada5e8cb144649bad88cb14a17088c9ec819db553a15b70a4c184ea678af22daa63a955b01)
(branch 135
(batch 7 7 12 0x59d4f0a524e9f054040cf0509299e0a93a7a5e3b50167a6c3565e0ee23d8a9329ea6020ebf3d46496a747e86eb17a14a8f22c9309d389833d13a9b8282bf3d2b5ab7580a3a76d2c5460a8c87694f8c937095c867b0f5d5be033b)
(branch 147
(batch 8 6 14 0xa8a969e444c1585c305070d6d6b4ec2453c1ac7b24e9eb097e9d828b0c957a910bdb0893a796122a49beed6494315262227b67d3e96f301c36bb08f6a59685a9c2385ab6b20a355c25ad853a126adc14d53844a96b2d0ebb5ab649a757f01018238a75c36b82857d3b054244de0a84dac5ae0a929ab4b79809549ad4c1b5ab6070d6cf7614ec144993a1ed5ed5151b09aaa580cf429f6b56c93126af8a83549d245c2931aa63a96025ad7108324df680b8612ad)
(branch 138
(batch 7 7 11 0x232d5afcec122bd8cd3c355199da5e17a81504c11025ea8296bee9e9eb1423f534dcd54da321c240ad4a5968b503c9165d5090ad52967b0102d6d69b9ba7a9dc742947524ee25884c6beb3ced4f1314895ea0dfcba0ea935a893354a58092d0eb714a48cd0612ad)
(batch 8 7 15 0x20af30bf8296a56c0452d37296031d1c219e9d24c3a59e60bb4a53569e294d51aa56e5e9baf4125ada05362ceb7a9656c53d6fadd7632475e94ab9275e6119498eaed162d5142a52f40771beb6d52f5f6e1568e14be030929e0cf88d3ce1465f629e08b23c93adb86128fbed5a088b3e9f1929e2973753e22c5798a0a234f82a3a10252b14ad05056126b0c88a32c54e95b5849b5284ea6e9333d5ae12daa08755c95b7094126d4a56c9340ad6032d))))))
(branch 103
(branch 135
(batch 7 6 14 0xbdcbd4b0917a8476a2f542696143093d5f635603530476a2f53f50113b19a583d4f2bba19679783d63a9b9db1c1fb4b9ea0254c3555123a034b32deb270fb9783b49d5c9ec3b6522327bb79ab5fa5a8605c9ea7b2de1e760d59ebec1ecfb31bd6a6a71fa296f354ca8a1280cbdf68c84055197ded4b4d909465010ad26c5f498de990ff1d9d88ebf59737)
(branch 155
(batch 7 8 14 0x97d45f6fd14274c24829fa1ab09544529d24acb5f68301c27f94dad2f02ba94b10f296d4cff157d8bfa5f0976858bde324c44e8ca2a2914b49d2bd55faad1fa848fd0937ecbcd525f097da32f305ee8aa5c65ee7ec7414b529aafd4b5f615152cf2fd414a14b5365a905354fd4567a2bc911e4d545470cb4455aaa115170ad55a2d4ad4b5153563301)
(branch 123
(batch 7 8 11 0x13a0f69d07ba5ca672f53b5010a9a3e0223c888b6c051f1d3ce96b5049d2d5a0f74b3cd3a4051d5a82b6534b418479c481040a54912b49da5a0ca1a2c648083d6a7392a701b389354cb5816c573fbd6ff2907ad4c07f96d4deaa12dce69efb)
(branch 147
(batch 6 6 13 0x2c279ad607b41d6cadaa6bb52dc22b67b9cbd4b5a72e905454f32d553974a0207b41d4424c6f5da5e0473fa04f6a129420c107539c91c9c99cf69d25a4eac5ea0b19493af54067b0514b2b602b5)
(batch 8 7 13 0x8f82a121772da99e63f5074f105a9cbc545d22a3534059396d7c1432fa29290fd334f52d9aa4ece501a9bec82880a943d69e54d4f1eb3b96854cdb2f53e0aa11bc8ca0f0e25a9cd6d532a29c8a12b4f513b394565223c4ea04838c83fa8456ac42b6c3530816a9622c2a1a9aee5b4f7db1c97906554a2cbd3b7d8adaa6fb20b4f20e12464406335f20ca9bee2a1ea8296a41e1c3d6b61eb530af40dec9d97bee72a72527da323ccb547ade07b4ebd44093b052d43d9e613a6abce33093f54e41441436bd5423edfa9d1e43d5421ea8ed44799eb193283f962fb4151d74cb58f4b)))))
(branch 151
(branch 121
(batch 7 7 14 0x1268aa9eafded2d2be2c35157d45bda86584c7a7c141275f759ae53ad424c77b394e096bbb7857516a8ded8f0f17a5c82e62b6103d68a9d498569ea8ca4d164dd9ef69705ea5ede8f8fe3bcdc87a8a04e97aa7b0dee4e9ba9eb3bec272fb6a882bacb96b8fb5397b0eb4997b6f232b930d2e4b54125d8f5b)
(branch 97
(batch 7 8 11 0x115546f6d709126cdac713d87a5aa2aaa09d5fa32d784bb42aa97ad854542d78286ad54d75f89ed4e1efd0b59686aafd0f7ea0b0105beb72d4b9aa63a8a5055132e1e25e3a41496ade82882dbeb69743e72f5)
(batch 8 7 15 0x176176e9939ea53d4c3ee7287a74d712d4e53a4b5272e5f6554f51ea80c14b514efb24ebfa99052fedee10d750a1e1ae87a84b5275325fbb45bd530ee6bba60a43df63edfa3ed7ebd0d73acbb6588ca767212d74a5cd72d4bf12e7ad141eb6f5865aa291984a74555315f896aa2d7828285166f25e133717e7a96754c3d6a6eb4e941544eb9bc3dda0a0a62d75fa1e43e125dbb4eb1d64f541465aeaa848d6ceb9c8775dc144b527aaa1efb5e8a7bf4f5638fb0f5465f70f2d47dc048793943dea5d9d67685dbf5f63d61224ebf43cfb1f7390eeb580a640eebb43df67eaf5aa93)))
(branch 97
(branch 155
(batch 7 6 12 0x1aebd4b4968cb3842d74b8c97ed784bb51d43d01196a582f6324657f1d404a1b583a65aed4042028cd16d71dafbdc1428c96deeb3ade2334b03bd2d424bbdc84a022b9ef2708cb85116294280cb6d6f3)
(branch 147
(batch 7 7 12 0x889e6f70e196a7a79c042968f31dd216c23dd265d7ec22bee93ce9e296f39e85aa3d3d27603052022c2fd3cd019680f649d7e7a6731c274de33813a67afd6d2665296ad9de0aa127a79c3c404f7a989112a50b556b10140bdcf6bf)
(branch 135
(batch 5 8 10 0x2535f54c94a96a9894d2ddb77050cf60a05fc96a65ca3294d2ddad7058942f55de96c7)
(batch 8 8 14 0x11957c274a14584652e6ba028b07aa036f45d6dc208b8ca035f79cb47988cbcd1daface3d6a63d4a1080dbe7ab52624c44c5014f5175f8ea22bf2bf194e8f50bd8c8284eeb3c6450cc45faef254f5dad73ce534b0948e131ed6f596874bdcf51ef5f2d47aa96a2afc7bc663a828a58a5c64aec72228cbdde61fa7aa0b77031e0a77bbd2c232f53f5056384ec65ee832d45e9ee74a327a81169d96bd4254d23a895264757a93b054441eae13abf6ee979cd3c17782d6d53a8863c162a9c88ea0353275ee080d4dee6b96c808de9b17e4b8f54044ab5c809e6f731c3a8de79a5cb75b03852ea17e9ee80b2e5b1f))))
(branch 121
(branch 155
(batch 7 7 12 0x2d6a5c44ed25b01276a5af42b54b4658a7e9da4c9195e95c202848ae5b938f72127bd147ea0249824e7ae184c9ed613d82a3284dadd74117250a6207f70bee127694b28416aa0dad3aa5c9d098080a74e97ae184d2c84d1470cb632d516a0c2af6334b26dee7e852d27190b4b8632c54065a262a09be1f1d)
(branch 147
(batch 8 7 13 0x1ec7f24c2f6b5c242c299c1ad66abd424d5a5086ad8573157d95c7a8274792bb85017d9425a93d53c18e937a8f5a7a629edae820a17a98b2908f24e7ac39ea20294bd6ce6f2ca573d8a0cf54f59c84a8294a623867afb0b5cf5297aa62a115a9ec049ead5ab4b1017d8bdaa2fbb0931584f5a28ad4c4f5183b4af61eb2d2b49d4c8fb5ecb95ed86823d50113d80a822e61e794b49ea0256a4ab527a1f7614f62a4f5ea3ed4b80a85ab5f)
(batch 8 8 15 0x28b5f02f632e1c291917b3d4063a2d519a293d59d1994d2c09cd9cdf5ba09670d54e4de3dd6df63548325c7bd6e5b1f0d553853baebe4f4f5060a4c7b6a97b194c4b781827b18dead52e54e3b8829aa769dd1994d9e9605cb56bf199d8a8a5223af5b7a334b0f59ca3298d0d8f0f0849eafb43f0a1293db141029d6a97a9c82e57a6aa0e2b190b9a5a2ab508c9edab0f53850d2cfb08324e32265f65763911465ef4f)))
(batch 7 8 14 0x8f82a9739474232ad848ed4b51d4e5ea3d5fa970285c2f53a65a8ca0ac709cca70efb1da06ad55c205732ac415ed75576c255a829156b8b4ac2ad17f70870d84b150cc4d57ea3a1425ab54bf41603370f5588fd3d5aa1299ea32d73d5db0f))))))
(branch 135
(branch 157
(branch 125
(batch 8 8 14 0x1e33d15aaaa7a8cac4bf23201186f3d3998d192e68e1539ea32a72e4f64dd474f5194f84ab1d37232a71734727a232a766d7c5a66e405193168e12acd14a6696aa7afa4c8ca962967a9f6ac449b9aa13d464f53da9c6acde9631cbd0a14c54a3d57278b552a4f54f4dd110a16acc425e631f6689ecdca726e048cf4766753888cdcfe954fbcc295aa9499a2f4398aac6572b129495334f514b8ca7a2333d9499a7ad1d4e2c46692a9b1363992aad3d42aab1b9abea5c658e07f1cec6ad0731fec73d3354b60e6ecf)
(batch 7 8 16 0x19d569125562fd4767a1e33d8293d759ce3c5110a5a8c14cd79c7c27e0ab896207b63bccb1a780cbbfd5e7b514e63a1e77f3564e23b51565053c63e0aea55aaf332e62f523a7a8f14dcd505cbc5ae9b9aaab27dd60f549b1c459263793f3713e6a812c913394ebd3ccf5e60bd34972f173c649ba868f89ea0b4373a22679ab01))
(branch 125
(branch 151
(batch 7 6 14 0x14709f0939ea55d753127370a73d9d6b90f554ce61dc88a7a92d4dd620298dce4e1dc2a3253b92e4aa6eeb29c40531426e7270339c59a7aa9a5f49b544c5c65548480ff476ac249d98dce4e9bbcc0f5539cd476a83366e9ba58a8bd6a6cf)
(branch 103
(batch 6 7 11 0xf1319cc9b27a15ad50676a9e33d9889ec459b633d40f53dc95194c58e3d52953d2c84931426ee5dc446ef4b1aa26c7327a1ce526d58c240a33d1de22cdb1cdc2867aaaa4b53)
(branch 121
(batch 8 8 14 0x95334a88849e26acf68f270f6354668cd5c9ee8f4f12a929729f14a295095e84f53f094c43d8ce18e339ec5f18d4e294ff270bd339aa264bd3550a5cd1c5c9eb1f4a84792b414c43d9414c5aa559fca0a1288cdc92892c46ca6a819cf6478fed5988a7ae537496834711e3b8fe4bc7d9b6313e098b561278c9d4a355ea5c89f0f15e98a7ec9c9b89b9ab093c64ea7a62a50a0aa3276abd424e6f25daa5e93eb93c87f01edaa7f24e120499e64ad5a0c9d9b4b)
(batch 7 7 13 0x719ebad314241195ca134714f5c9d7535897eab1d6097668ce0cd33ae69e02e8966747b363202899d6a719ed1c0959eb36c606699e8eb9a792575d4d56131529735f12aab4f8eb1c54f3140e6b14642c4d52f8cd339c68e0538e33db1c94b953ea6ab04f6a6734a838d2b47758488ce398f271a554a11958d1d4b5ca7d7b11))))
(branch 161
(branch 115
(batch 5 6 9 0x205d719414564c12752d8298a25a9b4f54a2ad5b01)
(branch 103
(batch 5 4 8 0x12250974bec71012c4f17a83f4f555ac63acb2ec9b)
(batch 8 8 15 0x5049751deaeb0f555841bd47aaadd678862b8c38d72fd4645882fe8f41495d6a58b165bd4018cfe9d7ab2ca0c9431dc679af80ce9d7aa325caac7ab2e8ef161c7416f6b94eeb55813a7f78b5ce3af87ab2c928f514192badc680824a673c682f565aae8e14754ce3a0bd454ce3295d7011473adc661996272a0d1deb254f82c5eaeb0cb7a813f6392badc69bd045053a71c065f051ea504d747d1929d5620d3eed0c1bae820a75e9264fd2c9b3acc38c89f0675c9862629766a0a14a9b5de6dc6172718e3ab9dc1aaeb2725fb683acba40b0c9f2ad2a2049f47572970a397d565db1deaf3)))
(branch 165
(batch 7 8 15 0x1058092ec312582a7d190d59290523a1fd5192a6230672f505d3fc05564053e3563220b014951961d9c4658632e1254cc34be0a30e033704a94b3d2760a56b9c2e49fa7853a4dd661825dd76f030e825054f6f36c945397d5be82b28c49d725a8a631d2cb270639ec770a8c958e932a27f07b2ad8e5c87b6a896a7afd3deaf3)
(branch 169
(batch 7 7 14 0x4942e4d7789eb1f4dc2c7059bc049ba7a61a4a13eb90c52e67a06f1ec8b58ae63ac3788545573d7a9278087aaac4953755a6c07ea54f6671bc978fa02d70b6bc64ac382dec26d4f4faec5ea0a10592c9cf54f5864f9ce2a305424f51563c5050f1829daab272a8b0deb25039afd3d24ec38282a2c0a549d8295652cf4ad73c06ce20a930f19282daf161957252cf2f829aae324a5049161c066eeb)
(batch 8 8 15 0x14f06f9ba9f673d41868b9293d29a84c64f51eb25b381866788aa2a0a63250499e517193d69e1fd4159c1fe7a33acee39382625f7ab54b926e5e05cc9daa8e99c33662f539c8e9ce9b8fdec8089779888a52e340473911475c67acc45ea0a798ab13e49bc42adaa5e9e6a7b3c9427ae7789ea809962226730dc71fa39051da82878b5480a83053b68e20a9e9bd4779c9437d5e6e0388be934b9ce3f8e73b89f39cf35cdbc1dc9704a9e4c69f1fdead5019d2a938298680b8c5e8a8a833d82a0279cde5eeb))))))
(branch 143
(branch 125
(branch 103
(batch 7 6 14 0x464809014a99a82848b844a8f2b9334488a9abd2b0506f1e52a56c06a2fd00f36373a543cac662564b15c8142d53394f636682550139b9d3654d5f1513a7a8708b18e6e14ecf533d9c88a32cd6a9190cd4ee329d5889d465ce28a6a93b730d5274ee39dee5f3917213639a54b9172e107099b6da38e1a7dad5b8c8b0a74a5102952c60a08f295c24dc1479256032d)
(branch 115
(batch 8 7 14 0x15a5eb84355425693a5e8aad3d721ec91172b125536fd3ac13b016297a8881c2bf2552f50c05fa82813b0162b84bd7bd146a9fa528478ceab56856a95ee2549d05ed664a80a44a0a02a517a4054a70a0c565615754ac582c9c6a8fd519620d2d5232b14bd3a405ef39161708759c2bf16158cf656e82506a60f66f1decea5808a3ac6a786297a9723eb6e18ccb4566c608f56ac4ab17558e62bd7586a97f6315698aa6a78d59ddd4c54d8acac29ed8c0a1b1cc5012a8f2fd04a99c7936a6c828f280ac29eb154a49d5958d5353e5b15)
(batch 8 7 15 0x589732d0cd9c9390b133672334b196d8e8e7b812748ab4d533afc39bde02e1454232bd4e515a3848d8d479e80e2915ed1d7e1365a92a4f5615062a8cd1c0ae3aa56333966880cec9e8b195c19b63b0ae531a3a03153c8404d54ab84cd4c44068eeb4e8bd405ef111517aa76464b08f5a896b58683274b68e04e8ce9139ac727aa896b841bc674e92207f4ea457f2780c1428d4a1727ad1e9e93813b1933ce4fd4b5270939de022148322a7e9e5721dd367aa8c2962b3d09740a62cd6a90522a4550593d1c9ca8b5b07a99b394568e93d3e82f312d51602a39ee56e7216780d153915e96d6de72f)))
(branch 157
(batch 6 7 11 0x4766efd1156bc14eb4041edae9391d378bd4b84bb563214588a0363574284b580b566e82bcc27278d9e029bb3c585515282d6c3454e4274fd4d95a354a551d6505808708e6bf08f56a95d6e7)
(branch 117
(batch 7 7 13 0x2f573411414bc6f15d6a7884dcbcf10ee379c2122772558ae75281c2ad73afd5639c04ed85c23a932796296a9725a7389d4b5158c92d7aa540f296b858a4e84ccb49d5a87923d2d0993bad49db1afd8701)
(branch 101
(batch 2 4 2 0x20305)
(branch 121
(branch 93
(batch 6 6 8 0x51d2724ecf1ec3d60a3ba4f8720a788f5a3aae4050520b63939bc829452e43c4ee91254428f212d3cb85029b0d5acc9e02e7)
(branch 85
(batch 7 8 13 0x23aa79860974a9eec34744ab36c7110c32e6ae93c541415ebdcb9053d5b33a5682cd88a32d73d43dd862b6b1bdc466c7154b5ae7a82867a7adae4e73c141199ca2b6349cfd26cce1cf154e5274b5861eb2724ec382856c9c9b0ea3fb0def01)
(batch 8 7 13 0x3866e4bc05aa6b8889fa974157a202d54dd9e0ef371bc7ba0d862549d7394558c96a3297ace829dc579ea82a9c4e92d2760a5c96a78b5cf7051bf5727083dd3ae1254a5629114169e61b9cf75b0c36ba8e105a3daf0e1e20f22e56b5b978d551c046bc14de3f50110196ad416d86f79b9011fa829ee13b2d464103011bc96a0a4bb19b6b6c34b836ce4829ee3f49d1720f6b54e4f7b19b6b6c3146cf09bd8d5b0adadd15ee145adbde5a9c8b1ab6f788840a562a4b4f782b15ce9b)))
(batch 5 7 9 0x12d829eec31e23dc35d557eaacf18880ce4baadee2ae5ad72ee0b53))))))
(branch 147
(branch 125
(branch 138
(batch 7 6 11 0x11e49ab42c7614f68e51d56586030505eae4cdb1a8e2824fb153133427ec22ba79ac96166ae69e3c41c678af52a62a9c4c9c70120266b567af30b53557e5696356d4798882a4e6e4c42d4ad49882c256252ba43a54a48b169e58411ed5b1a02a526f0917a9babe7ae7)
(branch 115
(batch 6 7 10 0x172bd11e4191c9f3844051e4fb542adfa5684fba57a92a02f715a495aa4c53d94d1c405254895e93058ab65252841d3d725e8a7a55aabb)
(batch 8 9 18 0x9e9fc0fed5aaa4dc2ad0b3ac7379e8c9a54a12f45eab4c5709aa9f18a6a97f010b5cf40e3554955a5fa9ed570a0a2aa9ea4b0520266b5556555254fd1c28ed5aaa629eace049cf6d73704e9e495629512564a2547980b55c213ac5254b9334a8a972514270cf47083853ac54046aa542560299334255aa52ae6aa12ae14067a335438506ad1d9b31b283f8a095dc6950cd2ba0c9e98a66cdc2f4ae0ae8f6aae69e2833d12a3cab4419aac50f24aaec6a9eab94fbcc2e6ada8f250b4d1ee6adcc4acaceadc05ab2f)))
(branch 117
(batch 7 7 16 0x494295732fd3a3a45c9d35b9684e93217ec35ad4cf13cce707f5faac3c8c32b53d5a83aa74995f8c12b4bf55d9c5596ae315a748f339cbf0abd4d6b5fa7ac34e8ab2d4c326583378e873cf4386a62c2e139eb72d8ac0419661dccbf4e8b097e9d4b4b0c56b60e755d6c2bb53b9ac26d3c415641d84bf80a764a0b52965b019b9019ec14f5)
(batch 8 7 15 0x202132bf14792a02abadc440b5a7e97090a77e91142488b36d6a5d05562ade2126674242c65a7073784d2c82cee4a20b3b2ad151110fd9b9aa59d25125acb9e3b85416965d9dc215565a89d132f123a8aaaee645430daa4cbc478a2aabb38cf1324e9822ad4a6056b1d9b85abc4a52ae0b3d0ab8a93760ab60214ab5095274f61722f9ec4f69eb399c7f33682ab4dc9b911455e24556b3b718b3d2c52e9e53d2f5049f829414f50552c141669e4ae3388147882dae9a5054b20cff4f55c25eaf3)))
(branch 151
(branch 138
(batch 6 7 11 0x9e817d16d509b24c816ad6dce1af5b968c782c041e48107956c260212ac3639ae35435612b6ac7013b4bd5cc64b190502960aa114ab56bc0531466b6e3)
(branch 125
(branch 140
(batch 6 7 10 0x3cc2b76d70a9e3d4cd5c8b1718a6ab76d53c536daa7e1dab392d6a7ab639cbd33d475c8f37185cab74f2b74d02bb854fb9d1dab2d080a4cf34b94f4b)
(batch 8 8 15 0x5ea0b4740429d5db9b840814db8581aeaa25ece156856b3e03373cc26de667ae416d4dd2e0279a8ed526e98a9e24a9b53c334c54dcdcb9136d54f6120e1b6b15311aa67b342836da7ac29884fdadd6bda282d2c5b6a6c314bd335d2ad9734f968b0d153d039cc68a70bf4eb0bbd85c2a2cb6021733117a9ec245ed152d17a5b4b996d3d7609f5e99f5109d2e696e11aa5e961097409324eb15c22c2e1193a7b3c75a9e4f92ebd5ccb531aa81d7556a9c76d51425ad512db699ac5add3e7311))
(batch 7 8 14 0x35d094de0b19058d875b88a3ae329e4d95b7094a5cd4b0f5add45378283555b4b7384e97d55449845dce964dcdc1d677a5a8a96d0dce25b435cd3752d6b018e84766f0135c4ea6e0a7a5a75373c827502f52ed42286b926f4b09ba75861026d274ad6a97a794b86ad8dcf090c34a94b56d3a56dc65b47a98a6a93b4d80ce40e74e902c12866e4a8b0cdce350d5b0e130ceb5a98a8180cb632f3)))
(branch 138
(batch 7 7 12 0x101066b55059d931bd8cd4d8c0ac30575d1c0b0ae53d5ed1d018885c5d2b0d1d0182aac38e76a39d29e8c54056182a7c19b2d7483a6c6b9336c298a0227cd54c5014da7a25ae956b3cb09d240480ac363074e2585b1d1c88ac34f9696398a7ae7)
(branch 136
(batch 8 8 15 0x6a9621e70562a629ec24f73a44f6125c5555c89e97aa574d2c5e841aad9a2ef5b0bd3353da999e6a82f60a17b793cad2aa9b49ea0d3e17b054f5e763848679ce9d334426ee9d89127ec679a033da5c9545051995724a9d2384e718a5eba4cd0ab5e98ab91ee5ca0e8e3842bc9b4a9c24c94b6d12a0e295579c252af46297a12abd5796ae90bd748bbd545e98ae9a785b4ff4b4d831af5c6b94f884c14cd79862ae6032d)
(batch 7 9 14 0x13e55d4457581a3ac6b10b195d5a57563179b1d6d3e15a9f2f424d5acda380a10f55a4da4f0f5d58ea6e10194fead0da9b70b5419aa1b1813a71829429f9e850c1414359b1a8eb1162d54d8cd01374b58cca7f244dab1568bcafb63179acdfd69a9b3c4ea960cf51e967b9b5369e97a14b58b3c7ba8ebd56b9c256c658d363067fa595d738790a31e55a71cec1fc79b1a6d3ef3)))))))))
(branch 79
(branch 113
(branch 141
(branch 155
(batch 7 8 12 0x16f7aa9b2f444fb0c588bdc79c2488ba4798a6aa32f988555731d7885c98a7da6250bce121e27d9e4668eec505ecbd3d7d8c51e5e62f5e29504aaf5e2e9888c729c579860d7309fd7a950791b56257a8261a843f846a2c7f4d87f508e61cc4b10ca13bb1422dae538e619632d867729eeee982a9429ab0b5c23542e9829f715)
(batch 7 7 13 0xc592a960a7dd7c4e5ea446620d78cbcc07badcf5aea2c140f6d729e9af5b9898aecf704ad457a0f6bd17a62c16b6d705d6b731889316aa0a7aa9df72f042453d0d7f529d705446be06ba54f55898b050d74ac442f45098b053c5ae7a80c64d5397662c14d584a940e631a560a5c80f311498f6bd53badf747111a39e64c577b98415ea75d1e870f))
(branch 135
(branch 155
(batch 7 6 11 0x2c5050cd30d2a5c856b34c32e4b2ab1ea5c9fefb07161b2c2029b8298a8e92f23a79a6ed60f2f32232d4bcff7d884bfd0565a940f28b58e5e1064ddade67d8f5156ff25efb58cc42accbb18a0bfcf140531978fb9e850556ff4c59a40455d4e0b15)
(branch 161
(branch 152
(batch 7 7 15 0x1fa7d9372f17a55a5eff3cc6698a7a85c9e479a17638ea021325e97222cb9799e42e5e67fa845697210b5caf4bb3c8ab50a1cc921679a5c8581e4875caade7638ad9c22de65296214ef310e61c2c9b136a53c814e16cd2c52e3ed92c7079285fa7a9f6356d27fd1cba99563e7a19a5dc55e757)
(batch 7 6 12 0x424286e2a0bd5011053d68284a0325474405fe1675cc247d95665bd6d23fc4f5aa7fa163fe9ab932e328ea5c3fe320ff4742adfe79d8ecf3d022d73577fc6682105acb0c2959661bfe031514e5c91d84a0a28258c1465c75ea354ab4164a0775cbfc338ef670ab7fa9e3212a47b0c2548f61bfc3c82d4a596d9d57b694eacc1602eb))
(branch 153
(batch 7 6 11 0x4464a80d3c2ee029ebfc20a95216a253e5af520212dacaa2f54069e0f38ed9e7a315551e280a22a8d3c79bee4aa529e80865cf63a1631d336329702eaa182b0cff8098a2034f05cbccfb88a0367066972f34becf639ea3315)
(batch 8 7 12 0xb988aa3671ff0105cef2b988d3c111b3bae7b1d1097d8446c6fb20a7dddd4a12b053edd7250d57f9ea66853617673352f1908e9fab98583cae41fb6385c96ea0fb88d8e7a01e57250d8dfb0b66cc4465427f9ea42c44501b9c9465cf4a1528a0bfcb1cf5018a81dd7280888ae5192eec0c04b3677585555388a94406ceeb3d5f632cb903b88ebd5c9970b0875cbcca71670f13f6d3471de16111a3a9df7730a8d9e167d80f2735ed1d5153dae632f))))
(branch 133
(branch 151
(batch 6 7 10 0x1feb1c6492a95310abd8cd701e4d68db1ae6321af6398c5432cb9a09634b42e5af154c4eb8ca4a6f28afb)
(batch 8 7 17 0x22b4f55c3aeaf2504b57aab22ad7316ce3c4b3c54eb22a75b5c50884a54b9336ce62a5eaf1905ec5632fb022d72978ca2a4b515010f635cc54eb8ca3aab05c92b638abeece0ab0795592eb98ad05053ee9e17275a020bd3350e4d25466972eb559090589870531612668777fd6c82c0430ce62b8d666bac202531ad1a66962b94bc6415eb57595725abd0c1d3018e9f6989053a4809fe66cb4f119b090c596a12075a2a12c57489520d9a35c62ab6a6c24cd82a5c33613318c80cdbcd06c7054040a541af4cd82bac09558a94eb828b18cc2417b637dbf64b47))
(branch 151
(batch 7 8 14 0xb1bccff3ec10599b24b97dbad312b62c75b9b8adcddfe4ccff06bccd2db68d7a7d6c808bd6b8a79e573770c52e4c9bbd15f63ee6208d6483ca7aaaaf4adaed2a1aebd5cbedd7111924dcff3cd4a75c740a52b4b58088cb2ec6472eee628288d8c24ec6294bd2e4ad082d06c6b4a85175b9b8508bd5388c9e4b55c8b1b5cde18a5c9ec8719c5a95e6f4d9775b799d715)
(branch 155
(batch 7 8 13 0x9dae4c50d25c858d06b95ea942e4b1024a556227b11416c6a584c949da7a7493b829931501ae7697628b0ad3535ce9a3142aeb619b6317255d6cc5848cd96a5e32196a54c63a0af55ae4c52f44198aa300d2831cd4b6388a021012851ac32f6330502960ac52ae2250a82b082e9aaa12548d8cb34203579d9f6adcf62aff)
(branch 153
(batch 7 8 13 0x36a1c8352b5d0559c31d2a8085292abd3cd5e041a958a9ea02f3325ae1e4bd25422379586ceac8f2f35cc5410552c95193ae2347061a3b010829f68352c96222b6cd324f330e32f71728080795cc469e80bec142972ee03053340bd7d92e5cc46eeabad22ef5b07bada5c5697211f7735eb6ab18afba0cf62a2fe55cf5550f780cb63aff)
(batch 7 8 15 0xeb5c98a808b7d9d4f55e2b2d1420d5276ce66ce52d5c92d5a94759d8a98850836b548d2557211aab6697a56d4d62d9e2a254cd03cb355624cab3682aad4852747905c91d3955939aa9b4f639a9dd612aeb1d6cd2e496bd4bd17ab394315172d7ab850a5411a6bab92d455aeb912a5cb152f19)))))))
(branch 125
(branch 138
(branch 158
(batch 8 7 15 0xa750ca1d8d5d5d4254a7b1853d8d8b67093c3d3c17a17b47b4acea7d357518a5ed0dfe2c7470bd7fd0e630f10144480b54f1b38bd58c156794eeeaad759630a15d8955e8a12f4f229ca1316c62855f777f86292b7d3ccff6bccca68e73cc235425697aabb08bd78814f67a6ced332c35b58dfe12218a912954f636ac9c58cb1d4d432c64598c935385599645d0dae1aa5ed8c2d30958d4ec517a759417fac2ad1266587354d6353867db55b848414e7436ba868e20a5e94f5b0ffad94f633ce4f1b1019d95b58dfe146419fdce28f638daa737)
(branch 155
(batch 6 7 11 0x584146ff5c818aa37fc04b15055a14788ae4c54dd9c29526222b0cb5362e2b098b2d80c145288d5796a5c8a531412b094b5625a8cf5797253a7867a955ae9)
(branch 147
(batch 6 6 11 0x63ab27fab52d0ad7383cca320d5b63accc4514b9a0850b542b6d61aaad576b2f318f05808cb12daca0ac50835647979962b908379962202a3284b152ab6c217a5cbce621595cac30b17663b9dd34f)
(branch 135
(batch 6 7 12 0xf3a7ae41e6b9a78f31417f8294bb80af2ffa7cb47996350dfe75c66ce950ada7859e86a728ea7a86937fac409356dce8e2b4952e4a7a18fd2f4ad24e9e0ad63bcd630a7a1c9563d0eb331)
(branch 141
(batch 6 8 10 0x1758c85e956d7b0d0d53031a9e870512615aeb8cd7c1423cb06adb08d716162a6e0a24c4cc93508b1a86a1a698a29d7b05093b6ba63347)
(branch 153
(batch 7 7 14 0x15e7fab42b6028280ad51ae4bd15aa1babfd05a3abeb3d0c2d4ad12a5d94a56dd45160a799ce4a95aaf80850b1cff0799ce73a2abc888b1a03057f9aa0d2a5b0ab32d6284ee5b110b51e52d163bea5a9588d9c5a8f29695a14a5ecb4a11e4ad58d841fab15096a46ce4578f296d65734f15a0c5254adb3abe8a50d2d35e8e4b4a2ac2baabc58d83b09615d5e66aae4a2c169f19)
(batch 7 7 12 0xb3c04809e61636d9cb274f0a6d8e0aa19430e7b1d6c28d724a98b4724c5c98ab19625ea9ece0f293a7c645cca356987a7cc4a68b085caaca38c90763a1aa64e45860a5c97db385cd870e05eae6c69798d0e9e078e2431712c0d0c2b56361b18314bdb1d854582c640ea4594c3cab495a1926028d8d7ab92b547310bb2b6625cba68f0b)))))))
(branch 141
(branch 121
(batch 6 6 11 0x49c20b5f99a94cf4c429525b995a98a334b2622eec73d56c98a3224ea7af93d3d6b72f25ea58b1cc511088dad6362cf55b528aca6d9f37)
(branch 73
(batch 7 6 13 0x33cd53d4bd10967ab4c51ea1eb470a1939dd4a578f6758e10eeeb15a9b0d6af67a5426c7710956b9ebe16a56a12cf3ae8e3154793c9423dfe75814b05adbfe4ecb14582947849ea15e4dc14e113657b3f0737049d93053696a3d4ff0829dd22a5628eb678d539ccf2d4c95684a9e4254c588a949e9478295aeb0e97594a1113ca94eb9e95aff1437fc657aa7)
(branch 153
(batch 6 6 12 0xb902d6c662df6ee87c44ad49456c56d7c2b5ef477086bcbdd7191fe555254d8eb0a7759c35f51e320a8a9cc57fdde7b050d55c98a415d6286e13fc9cc154af5)
(branch 161
(batch 7 7 11 0x4dc849d7473dc7b86a95b69a3b3c7b9d226e8e7582f5d656d7d4727a4d95aa584b9c56c53bac5c9195e98a5d45eba54bad829d16bd9ec2452bd6ee1694dc24eba3bfc0ee4d94e73af850b859e7586bd6ca7314cb7f853a6c4d89b5d94c65936479ae5398c50b3c325367abae8f05)
(batch 8 7 13 0x3d426e0a569eb77a3a9456b3ceb02f4ad45a9e5e57d2fa89ef310ada8a62282b0c1484b3ceba38cf51e1f25035d7b2f53822d4a3da9cf7bb90943d9e4bdd6212b094f77a3cf414f3d52a6217662c16b605ea9d4ae79b88ca7ad7294a74de8e4f4a7053af5d25c937372b59e1116b94f2f17a29dd667ba47a8f5adc14136cf849052f4ada38ad51e1f2514e22253af4f597abe7bcc44259e4bd0f3b83ae5f5b51dae2c675c441457a6aa0a75ddc889ea8499e75d1c4254a67a632f53cf6a673)))))
(branch 140
(branch 135
(batch 8 8 13 0x1425cd8c08f6320d7b0b24c849aa2e5fe708d57aa9c11f47399e64999613db1d1eee25ea3a867324d4e111356c74724c3567a1ab47a581cd7b7397a9cf7310d5a5a5e13a96d9e6651d4bbba8610f4b51e1228eb928ea18799064ea1e96d5989470aaccd732f2c497acf437a83567a126d5a5a9e76cf03554e93a5ac69785c95acf056a7a736aa9e86eb12d5a9620424e1b39cd9ed53fc20d2a58b1d5a62856b859622c6283dd9e5e0abb3a9f3350d2a5304d17499a864261695b39cc1746167a162f415cf2d5274ffa5a0d7297)
(branch 151
(batch 8 7 12 0x1eb394cc32dc264ab425dc2c50f6999d6d70f599a9c41562568eb5d8202e1a6cb58a2b4a72552d5ebfc4cdc214e4bb858a5d99e3844cdc2c54c56a29cff08553cc57af10eb5684ece5c219eadce47f9af4b25de6a187592ee101b6c256a5dc20b51d6ef6167d0e5a15a4eb84f33ac4b7061ea75e054fb392dbbb3e6629c5de87090975199f2d169b399f335eae4254b92065a2e4f24e53309b99b8496a664cd62f50b979c259e28e8b9880e7679992664ab41e54699ae5d6d5)
(batch 8 9 15 0x25aa3b14c725ab91725a98aa71265cc35d47875fd63a3ab69728f31146eb0bd4b6ce162d71625a841ae4955e8b962d8e8e35c106a1a557a629fe2f4cb314836b8830c4ae36396a13675cd1c42505b1a960b184af4c5a6d3d2e1634192b092f2b8a8e1734778d2e622874f67c2c0bda29cd8a6b82b5962ce955eb84315c25eb5cb38b13853a96ae68e15618ae1a7972e74eeb60a182d144ec28b6788cb68e11141af45de5ad5a7ae415af75a829e6d55a560a2b5aa2b46a95a5cad65a0829cce2b516238ab4bbb2cb94eb848284eae6cebb8b14152da38b0d1deef56789d2e4ad415d733)))
(branch 135
(branch 150
(batch 7 6 11 0xb4c45510b970d64f54044452a6582958aff8085a6cf335ccbc8487fbd5964d88f5cac41d6ff849ea2da7ad065e15b09075d1e82f55883aeceff3860343080d4e82ac963222b156501a6d3c2e622ac870ab612809ea7f858d7311424f54054a15360d637a9735109b58c25114059f37)
(branch 146
(branch 117
(batch 5 8 7 0xef770bd53937471725e839d4cab2a664864d4e129556b843555a5c815b51b3d4d372f)
(branch 103
(batch 6 6 13 0xa72842a7094392a70895658e1425424bc95399dc2adc20b570a55092c4e63850943ab43850643a12b913a4a9e297829c95a8bc5620da8b20cbb50bd41b57256853638ad589633c4f53252a9b)
(batch 8 6 13 0x4245e96a7726cb90b96a9c2f5058e97474bdc217353cbd4725ead6a94358c4255abd858c72c6a1d95377995158c859e74b136b1a97473dcc43b84ea128718d4e2ca99d4c282ac9b5721e562f5087a994ea3a6c32d624aaa6ad70884d4c9b4f62249c438e64db1c59ed353858989e32702ecee7353898ab69679131a1ac6262795545d9eaaca84f193a5425ef153a6e9b05cd9e6617278d9d7614d8e29cbba1a1c88cf5e6a5)))
(batch 7 7 12 0xb69fe67a6d3d424eb0ff53cc41625cbd495aa8a19e93d10b5cd3e1253d3d056a5479ae6aa9b862bfe7b090a59dee699c054a2c6fd05692abd7981ec835cc2dfa356034b0bb79cf41ea4edcd4e65cbe623d5d727)))
(branch 146
(branch 133
(batch 6 7 12 0x99a4f6126684a6c7e9273b93621224efd2d4e649ac44255a49d7274af4db310a0c9d5a414b3a8f33282ac8a182a0327b0821273569376350cb1ccc4e95b276385cd6da5cc6a6a509da96a9c26cecf)
(branch 132
(batch 8 7 16 0x1e74b0bd75862b24bd888bb708a167d4c324795694e1c46d1e536d50a5ae5aa136d55883cab57a29ccb2f4386c6b4858b24793cc83192e15384ab84795eab4829e6f51c25e5635643cd7592254ad5e94b58cacd6d8a3ced33d04a8f2ad31c3cae4c553a6d4a09d5695f4b0e1c9a7a8097f0e77715e39e1ea215a57a4c83a5d4c9da96f3082d453a9e97a2c4a52f6b2568836ad8d9f370c73ccd57aa7a0bd2b5e74b58e620bda5bcc6a9e6f50d53854628ec679ab4799c280cf54b27)
(batch 6 7 10 0x2bd2b819ecdceb0a533ec6f709529d4a29ac529c6794b3d70947758bd0c52f6c29ea95ae5c8529d6b53543de9a678b1d34cf9d8c76b95351d63759b53733)))
(branch 136
(branch 151
(batch 7 7 12 0x14a5aa9c026cb4ee815293acb05ad2e6267b5433d6a5d856ceb6bccc679d7519e83caf4bb324b5356629525a29c5294e989d6bd10952b2c52a6ea6e902752d709ff73aa82f54639b84ff0e651c26b61454b4a6bd2344cd7a9687fa4ca33a9dc39a66a74f44cd1a9b52b1496a6617a52a8c28d334b85ea5c8d5294c4b4a6cfa78fd3ad3333d36b9)
(batch 7 8 14 0x51d3631547a7cec1c252b2c12e539d8ea276a525d4607529af44ab3ece5de96b90e74b882db40ea5320c7751ace82de45deeb6152b169f33049946970f7579fe518ff1fe51963828a3a59ee75529dc9b628ff17a6295e7fd3c2bd7acf748c525553035ba69f5b04ed4779a5a949b1d23a69e4db3d7337))
(batch 8 8 14 0x2e4c50f16292a770bd7498a5cd3c2b76182820ec3052e4ad3a6aa10651abd2d80a942b44aaf483284bb32c14274d8d4a56ae5fb310bd748c7355ea1fb3d3d5421e66ad3d721fb0110b7486ac0482ba6b74f0b1aa874a8e6e2b2a38087fc06b63ccff2e506ad18e6a9e6f51c22f5ce1c295798f3628b12ecbd3a4ad315fe80cf54a2ecc7085d8cf32b54ab908592ae9a78419b55a1e5729eaf463bd44f4ada5ab6ff1ea1926d5686d2b572d598c24eb)))))))
(branch 122
(branch 141
(branch 155
(batch 7 6 11 0x2ac2b2f3538e1b7c3cc303ad54a15589ea85e66a82147958a4ca1aac05d39a84ab53bcc4292ac382829a9c0da797095676811eb36f79a6c4a8f2c387b0456686162938291a0cbc1c3c2ef3d56e0ae961814cda2ea9c286b2aaa7aa8c3c14ea1608c105d50b16a261c15e6a5)
(batch 7 7 12 0x564c32328284abfd05619366f276a9aac51c7fa0b19608a9bfe62cb14e619e618e93a4c39926a73ccc3829053fc3060a3fe6679a9c82b5d575b02854e6bcbe322ecd725e9eb2de20d7a8d4c5d92614aa724d966bc9c24d9614e65d36332f82dcc3fd4f0f0172e960aadfe156d719623ccbaf81b51ec155d1c2854af7828266c33b6be2850520a17238a1d563cb068e8f1de1f43))
(branch 135
(branch 161
(batch 7 7 15 0x67a6c2b863a2cab478ee08b438eeb91cd36f30989e40f242aad82b125c3b92f2f10a368f3597081415a4f2c196d9ccd23298cbd3d7f820d3aa52ac558ab6082d2ff5068e6709d41a5c7752cb60a1576755c172799796213ac382dbc5765e2ad2f1e6621046d1c479aca0b3767b2c608f33b967638a38876192ac13cd1e31d96bb1721533cceeb914733aad360f33baec354ae1da6a9e57661d5d1eeb)
(batch 7 8 13 0x26260aacbb2622629b20c41936cdb5cdc0a6c15d841582a899f251416099ea8c9c4f52ec32ce415393c68e1e29719c8f61d3d973354c4153d082a9d161595cb3d37377993d3054d4c43cab2e11319bb3c47a6e4de4f0520b3365cec2c478c16ce23e76eb))
(batch 6 7 12 0x29505ad84c69e9b982ab2ec6794f3b93bcceb0c14b5e67b94f3ccbb262cb7fc74758173099b9e5054d8b926c8b53855b0414f5b97bcc14f056092e9682ad83571394b4de46a4ca365cedfe35def19)))
(branch 140
(branch 101
(branch 135
(batch 5 7 8 0x12a790a16698a9319a83025d3ae14f58af1029d26ff30e969d82e5c267d5cff29e86eb)
(batch 8 9 14 0xaab0c0c715b18318f2c1a58bfbb462a0ac10d7c185191b05b1c566e75d0c31cd729ee6314cd2b4de0f315115b1a84f19b8c5334ad3ad4612b1510560946ab284eba191546cec15715425458299a20c50c50c7955b35225894735d4f08797bfc48a128f0da5590e3aae543150aba396350d1597cc41872f4e99a5ca664bd42977682e65e29f2f50a62ed097a8ea7974752352ec578c2c18f5b29dda789d66b835ca755ddc538de93286c37f97f19b4305856982d0d5b8abb435e0a235fe66ba41db6156e2af1a388d0afb199e2866d33c67b0e12ed3c66f1b))
(branch 107
(branch 117
(batch 6 6 11 0x46a5cd6a1ae4798972ac832e4cd9988299a8323cab16241ae6860e641ae6e608d798799ce86b997c2d1b)
(batch 8 7 15 0x30460845c546325c5ca020d6b94052e3de62404b960d2e5e010abd84da52e60d2d6b9b829d156097a62c1446a8c2e5638acf44dcc1a5cb676f321225ef35c85ca96c580850b34bd2e5060ff5a97a8305d61884cbde699a5aa19feb94052e4148308f20d3af73a45a97aff13b0125eb960858d4341897a96a1bb5730998897bcd330ab39d1c999e74f16256a4c769fe79dfc7fd0c19a74d1d567fa0c1415cd43b7935e62664d50d9a58ae62b0b060b0caba381827ba5822cd6b929c29cf660d2e5ef3b9852d827ba0af328e7bb0e6e15b2516f7f80dab966bfc2e40dab9a3a6e4376a3e2aab1ee82b0e871b))
(branch 155
(batch 6 8 10 0x212a58b956c1e696a2936adb05fe56d2f52cf702ea2c9b20d4ec162bcc05139ab64d8b91cc9b60a9cc3798733348f15b82b0dd31b)
(branch 83
(batch 7 7 12 0x304a5a5e999154bccfa183d91b7552d330a19a67617641b06964249b4ac3c4593614b3dbfd09ad884982bb87cbd8af31ce7f95f4bce779a860c10735a58347849ee7fd0c9374c6c15ae13fe1e06099b679dbfdd2eb)
(batch 8 8 13 0xff39dd65dc3cf3067d5dd70b055d72cf85821c7941946cf1cf0f3fdd67bab421e10f0f8a9ff67798f3739eec508a9cee90e7a29fe93272b1a0c78a2a1d315a3b0c8acce1642cc321699c061e25f5539c455ce43a6687a5ec579897bcd0f42ceb0c133de610b5c9fe47d5ce7758cf7bab43fc8355d0f7991b7387090246b05eec509520ce7182ff041c54f273aae160cf769823056b7f20a2d309a3867b9dee20a46b05fe9519a84c96361567fc2d1b75ba6869b)))))
(branch 116
(branch 141
(batch 8 8 13 0x5e95b3fd5684d045ebc4e7105b990b414559da829cf5b5cd3725147559260236b70575d4c3fd052aeb6c36b860850b0cc14698a2347921424d426d0499b536490c130c49d86a136a3d4b05105a3aad973d1824d876a6e0a2b426e128abb40bb306d3094d8206d3610ab5a67b0917aeb539612adaf05a3820aa561d2cab052b0dae2d260a9cd755ddc26ca760d1c29536e77f833dce9b7bd0c61835c735699eab30e122bcd7049d3b36cf54a57b2c609426b91e28429597773b8c10a5bba3c564ba4694aa10c129596779eb0e0b37)
(batch 7 7 13 0xcf0cba9a7b05142234ab049d4a9ec1596eb888a1bae3aff3dc060d6ceb82d74fd2b64e0a5a7bc4e78e82969b49e228aad40c561d3c9b8aa4ef1039d4d638ab9e621366b8de32cee49d065cc8353d1f052e42e4b5334eb3068e1096099f0552e9eab09cb3d31a9b9e4a06b9b54a41ce5092e4828ed3f5366baac12ab967a6255b9c30536106eb3055a055972517eb3dcf1d456870b))
(branch 128
(branch 133
(batch 7 7 13 0x3fceb0e7629fa10e51b9c28d4a55dd6c956a0b2519e33ceb3fd5a33c7592d678eb55ab5471d1d67fa0a54c43d9e75d5c758acb3eaf4b18f2f4164a1d667d5ce78e814aad7383ccc5fb251cf1d29b05a7a6c3164e8e8f115a12ef1a78cf93a8dfacb01dd3b4b5aa5a064a756b253f43ae4f2d4a82e5e6b53f47eb265e3ac9d1d7274b60ad7)
(branch 135
(batch 7 7 12 0xa6254871fe3c90ea54d98206710eee8731cc161ccc136e130cff998e716a4a9fe73a6c3842ad6a60c149d92a9dd623d2d0832ae4ae73fd5b434dc1fe41dce0a1e54f9d9861734f09761c14e19984f5fe7e95a790182aba94ef2d7fc1686cb)
(branch 147
(batch 7 8 16 0x56c1725a9ac8313a294b91ad6a50b0531a58ad454b92d482b055616b4b4143c677154c48aaadae2b4558b92b4ab848d74b0e60a72e6228ed3c2d63b3d0698eab69623aa595aa755b044189eae4ad358489726b9db3e6ef309555aec8aab6cb1ae15b7fa34a9b5c9d2a6a78285ab5e3a13a5ac767a32d5aeb)
(batch 8 8 16 0x1370add3c3c5733d2b69b8a94b3ae3ad702d48ba7c76964da9c52dd65cc26c52a6ec58290565ceceb25ea5a0b3396809b52b5de75b0136c5829cf7da79ae2ee5b3313d739ae53e0a65860b5ccb96cec161bbcf55615aab32ceb26e5a09b2848352b2c65a76c527653936c182d0d378a84c69f4b0eb96d0c1af4b14af139c5c69755a7977a18ad75ccc5cc7960cde3aff12d475ae055cb51d99a5ed70629866bc76969dab652e4b3750de6f7))))
(branch 107
(branch 146
(batch 7 8 13 0x285378489b0334a76355c9d5b88bcc799da7e83dc4daa6fd296f33dcc5562a250ac32716193a9414a831068fb0956f724eed15e41bf60b0b192058d373749de64dcf73c5861429ba1a9452d86c18293784c6c15a0ab4a95b5550592ed85953127a89830b4bcf1143a3c6c2f6168d85ac2d1b4d9c60a0ab85ab41830b27b1b4ac1612eb)
(batch 7 8 12 0x22af30ab8a83c6971d455e6286a13c676ff05cd2e3a31cff2e4b0aea7e8fd334ad25456aea4aae686ab8ac2c4450905ed2e1288a9cf7559112ac4a96a55bb45c92a56bcc56bf6167891175c9c2b6b9a970b17385cbdda1862eab7d0d57417f853dcde6157117b82d536f71422b6a179c25159b8a5aa6adbfde31b))
(batch 7 9 13 0x619c2564e1137709869524ec1314a58d8a73049d1e30f24e53c6dd70514b50e1f090a8b3ece1dd4f2629b30e86fd21e2060a2c455c14c967815b6755a9f0f9892724e15727989727b05c95a58aad05a0b05db0b))))))))
(branch 99
(branch 137
(branch 152
(branch 101
(batch 5 7 9 0x12a8724efb46450b8409d3cc661e8aa3a50d5356849d2c45cedfaff)
(branch 112
(batch 7 7 11 0x14b15d52e3222c52aed730f1e616ba5b0d3b1166190614abb3b8a5b0c874dae61e2ed7efd14352cbf7e82d6fd87d0c30dfb4bba83f69697c3d160c34be1e5fbf6a204db0e1efd4ec0418a9b87a3209346d8b194e90f045a14838aa968dc657a1764dae5faff)
(batch 7 8 12 0x9ba96c333c9ba96a98425472785bec1270b5fa1e284bf6a89b10e4d906fb6789b52d86fd28aa89013f50fa5941ad847c7676f315b8aa1e26df6a582e6a34b4edfaff1534bd866782b6a393c2df652d2721e8ccbde6274b12f50f3edfe470a2e1c8ca1f7b0d584d6e5e2eca79da865166e1173b0cf8acdc84c9df63543cce78aaa293ab49bc76022f4e73ec10ead73845ab5f68ec6ca8a869dc3dff65)))
(branch 138
(branch 116
(batch 5 6 10 0x41a34b1042d4d8660854d7648a548d35d630547458818ca7a2d62116a12451afb568a7a3536e7)
(branch 128
(batch 8 6 14 0x132d529e679ce61a84b914353c29eadb8542f354ce762cb406941cb58a324c5539731d0b92861ea09370d5385426497f2f45bf41c64dd4d4f87a6e7d821c9365d4c2ec8b6284590eff65d3c32cca4ad8423ca1619e6e305d994a7bedfeb919e2842669ea1bedfe619ce9b96847936c939e3aa50fb67812d67a674fbb9168729418c8b4394aa30b8d3d53648a7a840d775a7b250e53c30b3c870eaa152a6dce087a7a6c22e9e9995b53c0ae29a1c7fa7cb54a0c645d0d4f4c83fa94cfa9bedfe0d58ca822ec8b969f74f15b3594f50cbc459767dd0de6ad)
(branch 140
(batch 8 8 13 0x273775bdff434dc1e68d2e4ad9785897a70bfc22d5a70bce869bd74060b16bb4179853bccfb0a12358a7daec3790e3ed764dab445a0dff5b05da5a60b144990ecb10ead7f82b6c2bd0712855a0a635ab456cb5622c32d5ea1c0a12450ead22c9b25b9c11b75b8cec2350e334d52345092246ab50625a8d355362b48f58b3df60bd1228d5382451a8321d46c502354e8b5eae43ed0647850b550e21c6b2ea7da0c96a8d1a1f68d45ab5e74f)
(batch 8 8 14 0x1345d50a1620a87cbc4a51a11b39878264812ba848d9688d7dd3de61423cd1aad0ad45936a5738e750d4f7f852ce4859cefb384416b2ada860c184a34e743c195172d3ec20c652848d4598296d069ef311d4da9e61e5affbcb14040a948d9cb3df609b2ed42a519e14f54e5b390a7cb672655297afb7f94f49de600a5509b69f2967bec14645d0d5359c2a78796a834f7dbfc25a52a9f4129e96a3645ce5f6e701423491b877dcb69e1ce7dd3d2f50e82f356a0b61))))
(branch 96
(branch 121
(batch 7 6 11 0x232c30d69739c8d024cf246b14f54a87aa3a8b39d72a508322e0a354831acf53153a18a811ea629070f8e88da96d75ea9c24e0a7a89cc15095288724d3a1163bc14b94651a1c67a8ee9306d7aa2e5aa1080d2d06085a84e7629018ea94bd2aaa7a3516ad)
(batch 8 8 15 0x1228d25c24dae489b4a174b0c9b32c738a7274a58298a6a8e733d5b0105a54e58b84d54989c93687b845fb5482a4e5e2852d43c2b2a8a761e2aaacc3d014e4db2f354832b41e54b1d6784a91e4dc3c5293a4da5c4e60aa10a54d91e26ca517440a74754bc743a8438e51f0ba3aa75c28361bd42448792eb908b3b8d649a8450b5d8614a5694e49c3c8d285961429d01dd26a55092f2d16931572508c52853b0f0cf2952f1d09ca5ca152ab456a3536ff))
(branch 103
(branch 122
(branch 93
(batch 7 6 13 0x4d94343133569fa14a9b2b4a12349587a0b51046ab4a17da1e15a50d4d4f41c2406aa6dc2795295a0fea53844195c384da2eb0d4201dc6b20c72551b6c34f08f93cdb390839c82b88e2ad3ec2ff4688f08f569e4a10870392d9dc8f56847ae4a12ea343fa55632d)
(batch 8 9 15 0x96a8d1a61a0c14283a884bae4a120c3c8468eaa141ab65a0ad23543510da0311551aa1569632d35d2c0d6ad508272969ad1a15b2d4cd6240d3e329bcec19aa14089d0baa8a9d094b51a08715491a8a5a8d1d55afb24c1c2fd2b43f5c29d8792f43e1252e7214246ae450ab54b03ab0d72e1969394b42852d2b6720468eab9206732db7d2c09da5b848d5c95b0f12dad8545c30fa9c7c1fa96b848d5c95b3741894a3297d54acc3d3908d4beaa0b91c4a161a761e56d4487cb6662025c9d4404f2a5266a5a72a8a363a9b))
(branch 128
(batch 6 7 10 0x52cb4d53f47ea9c26e16204136fb32a9483968bb26e1eb912f649f6136fb25d4b858285f73949d4b213191770f6aab452d5a0794da5ca18a30991d686a7a6e965dab65b1d)
(batch 8 7 14 0x2948d02648da89c50e53e128cab4151a7c255a0d54ec64ad2454e8305469f0956882ce64a13a6aa048d2b63288a6c798fb5e90f08d56a6cf31361948d7daec26c9d70aa2445f6384819682749b28d456146a0dfa39c0855891b517e9ce26c8570d563a2b6a7b9cfb0fd2b536102cd2b48d41d5612106fb08f79846bec88a7506bd162ad8cae47d899a364da360a8487e9fea31515ebec9b41825562bd0a92c52a4dc140f2955ec6496a857607fa3632cd0835e87da451a11aa196c1420ca92c60afd9c8a7a9658cb4fd8e894bec176b18c942234b17dbfca8c255ae9)))
(branch 82
(branch 128
(batch 7 6 14 0xc93ed0509b50850aec9b64a0a1429b709972f09342d2e14ecb2ee0a15352d4f96a66a89e5360a99fd76659372d50831a8c9b7dbfc43d056b905478974d812e47936651dd32fd50b0c01c23362d2cff2d4d9f68598649b9c08b26d8a56ce5274cdce7ea9612785a8cf322df626c32936c38290b13923ca182932c321c4d98a50b8497bcc10e368ea56a6c8b62b9e5b5b)
(branch 122
(batch 8 7 13 0x3f6a2ff3cce1b4821ea2a0bfcf346ae430cff11e6291b392a2f3bc843c7c8fb0c1426d8610f4dcbdc28e8a5cb416fa1ce4ad96a1e9b15a8b7f943151a5a870f4dd5b79a5c11e916a843d6de629ea1cb51b25b4b14e56ab7397fa82fb13607ec3ed2e1355261c29b9788b2352d116ada5e6d79853e5a4b4a6a89fa7f0ad969fa1fc29866bb369e68b0ee7ea5a93029ab6661fc6749a6dfe025ab739829b45d82b73936cb60a8d1764dbf4a5a6eadbcd86a1)
(batch 8 7 15 0x11123e6bbf4db05127859e6fb43ce7079d460a8889326dce22c9b53df60ff4da9efb151445e6a094f26d517fc151d236e1222445f670c241414d9273982a22e7bcb140fb506c30b3fcf37eab430ce79c9161254e4da62a4c9b30d9a4e55138c9b0c526e7271d5561468f396814d76ff39cc338eee116ff324f3085ce54b45aea4bd0b3cea3257e838d4f555e6c52b4878ad7990b7d9cf2584a8442c9b73862d45e61e70f05e9fe509c26d96a6f617ea3a1332edfefb39d1d0d796bf622b9)))
(branch 173
(batch 7 8 15 0x5eba4f59cc144e95b193f43eca13167218a4dc150104dba4c52f60a272c52b6024b24dce25ae940409d708eb3950bd43d501509d2fd61824cc32b6327ace4fd405ff4f18685a7225af57084e98a56c05cf1f0ad405cf0905098a93829c235cb9405861870185807ee4d6f25c05c256a1c0b72d3a89cc14e17a8969fae15cb0c2b602c94d8a12e4ad2027a972569ade72f)
(batch 7 7 13 0xa77aa4c2deb97085ae96a1b85ea82b0ce703848db7ae4ad4587adbe767d870c6686f321e1eaf332414262a4e7661b84df37058bd4d7316de16db7c3d39a588d2c44b58ae109d4b5c24692d58bd4586defda182e4e9314adb7b0f2da987dbd43edeab935ca1314589f6ad0348eac37a98a56a6e66ff23a5c9e66b98a5f94e5683a58670bf4e71d262a1e56bfd36172f3859972f)))))))
(branch 141
(branch 122
(branch 152
(batch 6 7 11 0x97afcfb43c879f614e66c3cfb13b53a6f59b2bcca1a5ea5c743a4b19bbb426e9da8a3ee11f60ab49aa6cba58cb56e5eff)
(batch 8 7 15 0x43d0508f82a1e6ba54b90b171858d54c504691cc579bfeb71915658bec82882ccd56978b10d74ac15871f08f0934ec14ad4741e526ff589da718ad29de620a4aac5861e6d550848afe9314e4dcdc769fe215374319643d1d4d856686e15f8f353832e86ff3cd5a7955b043861e7f9f60fba9aaa30cf39b8e1a184daae3f0fac8619e67dae72550c9c8f2588bbca55ba1aa2ffa58a72c28d2c43ecd7369861ae79a8f795853b25026ea333559871f0b149951619e7378282c305a88a184cde5ea5))
(branch 125
(batch 8 8 15 0x84b9c568a12b515588952b57a528cf29536087569435b0952b62a679c49b55bfc35cff0ff5092acf295564787fa54f619acf3550520aff4dccc678912b59a6b882d1c4463eafa8ecf4d89b7f8a51d214e4d95b258489b5cb3c2b29b66c5419a82a9d4a33572569d2ff1724d95a19b118f85694ee97fcc6a619acf046a9d9eff0a57f9cf0917757c22d5aab7fc5686631414a851d37888ada8f05b0a958a19a4254b2550866c457219b119889bd655a3362a19eb929c51dfe6bc1632f3022e823db36628a905445254dc66cc54ae3)
(batch 8 8 15 0x12741429682d1d377990b4bc29e5e4be6ea5bcca5bfcbf43e62d702c6a1315265dd6d7e0a18298aa599acb0b12accd6594e2ad37437f98656d4702455658bfd1b434c43fd5611e55ac62a1c4b96194799b5dda0931edfe9ba9c234b929e5e4166ed779c642ed7e4d98630d054544660acb76c7c28f0552ab68ca5e57d0f4be629bb8c14f37559ce0c14daace7a1899254916582f68f5b30cd7091939ae61c94e30e32adae61c7c619c665cde0a08d335235b32c4d9960cd4895b1947415a9b29dda5eb0556509cf43065a866b96956bb4bd55cc5fee9)))
(branch 125
(branch 103
(branch 153
(batch 8 7 12 0x29f1166ba44b6c2ad1612b59b250953d8e6244ad3c856a7456d3ca741c640f641d3e229295a254b0a9f2d8a89d08d6697a4ea0c58aee32b91519296115ab10bb50972568ad58cb6322a3635563ef505cb36227a9d247d254460a2b4f54144163ecda8a323a4b93d4ad20b1f14f66c64f24151120a888d5334a7c1632552330b22282c953a3c4bbd843ac44335d212aa57adfc7a8b09d62a0cd3ad3e22b92b65a9b)
(branch 143
(batch 7 8 13 0x15a46ba4cd415377b05cc3ce9acac280826dfab9334f54147ac3ea23d5019687aaac9b264a70b933616ad15a46a0a2560212a74bf4bd78d1415a4ab34f55591b3914e0957ed6536809eb0f1367aa0a789d2296032db19cc6a8509d2ab2b59a415ea39d11235723f4e914256a0acd0a182bd44068a4aae6a683)
(batch 8 7 16 0xe719454465fe2aca713141ab4b1a6d19669622d292d9ea608322de72505e9aa56972ff79c6410ed579cc69612d7ace456856ac417a8ba599b817fc65591ab01021d5a4aa949bba99a3550b116b1085a2d2a669622c4f35d19a58d8ce6a5cc6870f08e4794e1398ca2a87a16b94595a23219a5ec64f5539194555a1d2ad4dbfc3d52a8c866c64f5539314654356898c5488a62cd465370f39cec4552a56a3222a8cae5e74f14a2454e2c55a08166d4d36172589aa136b909b5ca0cf34065b638890933442506ad2e44a99a9b106f5878b94253140474a02b0cb474d0e2b37)))
(branch 152
(branch 147
(batch 7 6 13 0x78af4cd0a73d8a0ab42b49552bf4cd52e160952b61679bf5560e614afd8fc05ce1fb590a52ac3695ab17e8aca95e25ec2c42dfae73cd8c1ecab79879a647132475519060a35e95ae774c2484a161ed0ba59fe9d)
(branch 143
(batch 6 7 11 0x43c43ec60d566c3e22ab0e60ea569cd62172569cd7a056aac9b0a14659b4739d8e1e2e6b1ab775a2c2c2f4a5286c60ab1d5425c97a589cea2e71cf15)
(batch 8 8 16 0x2b51552c119459463d9376384a2a05e9cec7090b979a8715ba8a3a5d1c04a9ece725b182fe5285d8ce31631cd5aa7bceea0569aa87a3a9ef3a5838cad43c556558c1cdaa71b354b0ad3985694a8b2b93615c39936336325fd8d5619b6304e95ad52f4a77f17f589565e8194dab15c814455baac55a23c77529cd0ea5c2c8aa96ffa1c3c14715466eaa582fe13634554b85850d62733cc2fcad39b54568b1ab51911556d644db34e70b02fe52d511556d0ce60e69579a9e1f3b0e98886ab354b79826cad8aa226b1fd4b58dcf37)))
(branch 138
(batch 8 8 15 0x1ff4342537058a354ab926f613a4167849aef38582c516ff1fe22e1f0ba189ca8650e12234d52c6eb5f1aa58858a2e1f4d0a779d9d5b058e1d174f9dc6438e7639d9b1f0234ad73ba501519c62bb0179c9c4d8ab2330b3cdae08752bcd722034f7fccc8c879a333b7fa3e109a3d4e6e19a02e50e79a969f11b6b149dc647fac501878a39ce79d3c50ece79858db68ed7088dd4d739cf35fe9f3b2c28096140412aa54058a5694375a7bfc2dab0ac6162c377161bad3dfeb99983a501519c679d764f2d)
(branch 82
(branch 143
(batch 6 7 10 0x18a5cc44f518b05404405ce080a54a155c14066ab6c278d8d570b39855c142e4ad0a63b95b0143c2c10e3bab60282b9d475b)
(batch 8 7 15 0x4ee974753c28de65ca03372c20b9315464dbfeef3304a9e6f55084eeab0b3fd7280c3c105b6ccd3b4de2287a124255a42d4225a3c8aa9e54658c45095c9eb290f37a8f305d9e7057a8f362de40f6f3b3ae61213978ae50585885a8d053f451856a8d39859c75b8090540482d6ec3270a13c5e60bf3903d917639ca66d706582cecaca8280c3c41602404fd3c9052acb0a02a338d3b2785866d8c5a547536c73352c99cee222c4a138c59d052991f6326c03b9cc53b4a1c57858b9acf77a3c3c6a89b739e7370519c6b1289aa808ad404a1acc9e1325))
(branch 75
(branch 143
(batch 6 8 8 0x4ac14d5272658fd2f5730b1114a95a267057aaac968a31337aaae0a12d5ea8c3f4e6cd858464ad43a0c56a8c3d90e41ae5cf5b)
(branch 140
(batch 8 7 14 0x2c4ad84a5a7352c2c4cd2b4b920a7f99a9d9c8bd2c4ff3365a29a5e856af4cd414e76338cf3a29430629cd4db3a0b6384d1c2b47b20d9a0735897a6ab34285aa58883669365c9ae9d041b36227acb68f330ff3ce960f20f3b9a9dff112e739a38ff42c399feb1058a9dfe85aac7f8cda38ff43b56862c67fa96558e358d1c2b4a76a85597b6385963430d5a5a86f3a6c3cc1a6679a9a18d7f06695aff589ab83267050b1357074d09639b06829e75b0d579d2e8e0f629b094b4e7631390f239b36c696ccece4e45d6675b39e9f3b)
(batch 7 8 14 0x2557a58ba420d7ab914f5cb141ff3b4dd8a99da4a094258820d7ab988885ae5fa15a55bcd412c5ea80c3d5b0399c6121066bc44f12450905b50ead38b5482b9d8a42d095085e963090794b4bf5ec4572172bd749eb29)))
(batch 7 7 14 0x12a6ac64296b9048af52a10248a55560912fa8d7223c9558c64b1c968f0b088d8e8e4454e4ed6238d192320e388d3d3a53af57212ad58088caacb17a841d8d4b3cd5392c3c0bd5ca0262c469eaa85eae4f59482562287b34f592ccc2c4212b1859e7254aac217f0b1c65fa4ab13d5721e2a3628bf3fdd3270b18282fe16bd5c9564d8b1355eb1f))))))
(branch 133
(branch 143
(batch 7 8 13 0x21d36c535c19eb92845299ef10875298ae75d92e0e75c9ec1e54a43d5a82b3d3609b294ad7e866c64ad3053176b2c96a329882860b5b4c5fa80b5d5673049d0e52b9cc92ad5a0f148aac232cd2b5569720aa56582457a97628fd4b40f1adc9d227b26d7ea311d4b89b8782b6b996a5c2850196a1e82a62fd6bb0c17a58d557221cbd039ae68e65c3e6217251af5e260a0ae3)
(branch 113
(batch 7 7 14 0x8e972bd1054b87b41497a3a1e2e65ef30a1c3e5a8c8f1938a58ec0428e87c151121ec9528c910f8291d64a96025f86bc15fb2524e172cd87a325cd5b97856a1c24c8793af4a3a5ea1852a1c2b2795297a588872c542735c847d1d4365c3dfa29449d0f56b24bf808c3028c875c942f37ea3aa5324c5043a95725f87551af5e331)
(branch 146
(batch 7 7 13 0xcf8e887a1ce756867b2541157ac99ea5b9d394dc043cd4a588f312a4d95aa5305920a5c1586a50a5c154af350822e73051da7ea0a954cd190fd39a1e9382634b504c28b5290ead21e0ce43a95fa99a6d56d706093a51c9d33808b193a87a66d7768bd7eafc24d4228f0f093ab5574128450a1ea558893cc44c52756d0505465dacb)
(batch 8 9 15 0x669db273f41e7731565fd1c2fcabb7d0d5b8a84a95aab2fe4f410bf7ed2c61850d0c5eae4e665c3c1728779896b9d3609da4d6315099ac55a619154cce36d05eac4874bae415747828ad09d2f46b4b942b997bcdae13649ccc5c89dcce2aa6895499639885eae51d7889b73d9c4be12488f139d475b1aa5e895262849731576d0d7e15606b95a48dbd5715a182b6b66bcec55d0eae35e8e2c65eed65c644652f84a628e8a1055a45aa7ecc64e24f0515b96a0aa5127558294ab9392e950339163ba941d52a97b9cbd866497efd6b8fd2959653415b0929a56a6dab190a533d36023ceb2d67956ad314cb51c768701))))
(branch 143
(batch 7 7 10 0x2d751828bfaceb5d459ef5098bf676cb0ab067aac7bb5a0c29a870aca1e9b6b70a6deac3012da7c048382ba42b60214252c046295a4acb62a2329567aee66e71761964a9ed15829920b17ac1443bf410f0f7ea0a9b0832860a98a2abb61825e668ac1676e3)
(branch 127
(batch 8 8 15 0x52e768782634b8799f194752f7a87b8081ee0a25e5e55c66b6046dce334b2035b05c94e7b15a519264554e4154b4b9ae323c57598cedaef302ecaba8a9e3a23a8a887a6d1d455862ac96c551139d0f5dd3c4da0b5b80ccc0e960a029b8ea2a276a5c648b2ac8c919a59190b929e334b4591555b5de7432a208d2b556c1058a549d2848d31582284cd314b18aa4c536e6a7a8e3211958c554b1158ca8d53988162c1af876946b1234569631507146b35571914b1c2c18ca2b2f01c556937a88b2ac934054a15658c662a14a932ac28526b1093589567998c3e86cb)
(branch 135
(branch 113
(batch 7 6 12 0x92a03114143c64a7aa022549b8294d455424944792582bd40f6bb2744d91ea582c06662ec9b2e686c314a9ba8630c9b9886194b014953150d772f119495310aca96864166e98dad2f458b903ba55421e54392a951945415a52d0d0f315dbcccb)
(batch 8 8 15 0x3d4305ea8aa4a874db5c404f56b839e027aa952d4569ebb0c1a588d2850514a1e5563db04a5cc5ea24c8310541867a0c30d8267aa298a2e9614b98a0d56f59bbcc11649a9c14e8b9bbd5e66bcec2948e81e48760d2c307032f565c2256729b7a81c2574592643d2ca589322d1ef52ade60e14dbd4385e7151593c92acf0d505690a693ca9c9312643bd5e7315d852936c32ace780d0c09d60a4cab295ea80852bd40b17ac66d3430f553d26060aad7e58bd4b9a1d1d2f0f598a66a78f51ea73a18fd46496a3aa6a622fe58c6423f0614ab1254df3716343b4a4ef549cedc2cb))
(batch 7 9 12 0x41414b050f652c7696294955d96b4554b4750555c040a5b1c9452c0488a133155a76a5b5c13180ab435b5ca7b586294e2accf8ec04f5a5882bd67737115649113c484cdd1d45676e31ea8a852c0452d2d1545823a64a96027a852bd50182d3cf652c2135b8cbd52e097b9c6410236c06334b56c04b99602a5284adadc55ae09552c0498c6525029602a7bc52d8aa3282aedc72f))))))))
(branch 94
(branch 116
(branch 137
(branch 86
(batch 6 7 10 0xeb3fc84887679fe52a62e7131426ee7b88b28d7222d53294cf4c5ce949fefb049916ff988424f743a8cbb0551b5fe8b5885dbfd8319)
(branch 142
(batch 5 5 8 0x47ac632cf12d46672c14c424ca7608a367bdcfd)
(branch 156
(batch 6 7 10 0xa33f447840a3cde4a861a9475a5446a9c22dfe9715ee36b860d4c529821775357994bbaceb0bfce341c143fc8145858a5c3dd468f2eca5a0d9e39cff1ee7fd158319)
(batch 8 7 14 0x15199a5ae73f415e6593a6e71c145a8a554c7757aa271c2c52e5a99bfc2a6a5bad5e06f75abca51c657a0c46dc6a7bd8ff1058d84de37053fd2d47b0caf1c653bad6a3fcf72130503bd2c8b61cb52e212972bca70b184cc632d71416b94151551439510a7a8a66a571850551b9d4ca8aa75f4cd4b3b884b5d275155108393a8b6102aa0d02771fe75b8ef633c54e166794a42ccfb3867d4d1b19e8f3ba1c42d2a47c9cff29df60a71dcc371c150b2168f262ff5a8ff2367fcc44391e41b3e32bb))))
(branch 125
(branch 93
(batch 7 6 13 0x51c2171f465115795b450b156c240e6813c63e7fa1209529ce7a0c24ff3c6361063c9dc4a9c74725e3b9c6a788a940e6a74bc7788897d163eeb04652b0b7892f7587fcbd19848ad14ea508f29cada9bfe37311fe1fe71a0ca71061ce85a54ee539c681529d727)
(batch 7 8 14 0xeb338e68d2140c667528f23d866c45093fd2e8f1119984ce32634ba547f88f0a52e6667904ab352e75cb4f788937495274661242616a308f49b3c147115c82f91ea324e624b84cce6ab25ca375afc2a72d9b9338584a9dc2554aaf9382c6a9c7e8a96a671117b58e6252a6651a4f0b25a7fc642ae3293c268e831314b91614645cc54a6795e29498ae222dcf1b848a723607345a5ccf28dfeb12be32ad))
(branch 141
(batch 7 8 14 0x46439cff55ab43fd5673aec82884aac5395661c14ff9e8ff2ae624c4c32ae32d726233c6f06f39ceea535e0a0a53052ae7619d60d78298c29cd782a175355c7c14abb739561fe829cc14ae782aec294eb8295a294ad45aad4e1770b30c61a348b3fc1ce0a52916ab6bd0c35d8615aab3ae120479fd4ac33ae0b3724e254d729c3b94e25e6f6ba960a9b86194f377bb8c51c51eb6a1a6f091374cc15d6bf)
(branch 133
(branch 95
(batch 7 7 12 0x2c61278c6435e22a8a1325296a29e2334c335c83426325ca3a30e3e970a392a5293851551b9a0d1d8fbac1171d20e96438b916378c7d1d0e735d16558ab28ea3257e91d51dd61475594685264ad8480438aa653dad506990835aa4c21d065cab45690623ce32e6e284a8e4f31)
(batch 8 6 15 0x22d53a18a592a66495295a84790655c960a2ac8308d47906c14c42050655a5e32d724a9891d0294a3b1a0e4e8ecc5e2057b5d5152c960a15f47183398cb8c41586789d61828f0a53ad2af15d80bb52d45611de4e6bc140a29950ea53ad76f10af78c65060af9c9dc82a32c30f2a34b81e295398f151506a511e419514e4a9820d4af1b1cc5433ba8dce14614a75a0c529d6bb4a8719d4835cbc41070511e4a906f1528ad4752e54c71bc662fd0eb71ce5571f))
(batch 7 6 12 0x44409755b5c1414794eab52b8e23330e39ba621d6e397a660579769529d82e38c8ab0a74c4f19bbac78a86759c7338ebfc9b89b9fee31ae7197eeb20abb88a132704aaadc6ada7607718252a54a7998419ddc6bb35e0a040a54e352aecd77e9d71f)))))
(branch 140
(branch 113
(batch 7 7 15 0x3dcd733443d1b79ae45c9f73b0a3ced2f5cbc46292a3cd050952e4a797a6eff44c7f879866aadaeff3ee86898b3abc9bbfcfba29c6c2053c4d02f341495a0853bcde3150b3a552f579862be8a29caf8986bc4c8aa7287859e76af5da542ee1ea711eab7f855a9c6195e9535dee8eb04a395d51df6b18a77989b94ef38d85194e29ca37f9f6858a8a728c2748b5fc2ca1a5eb3a6e8db0c51d675ca1de331)
(branch 125
(branch 103
(batch 7 8 13 0x13b5143c4ff8794b57a8a99866d1c89cbe369314b44e1e2be662068a099b559a9d2668fa96af38a0c07338b3452dfef38da5e2875f59cb152e1e8b0d5409630929611aa725ece14f0f24413b39d9d2e5390953e5ef3458f144459e969990b4b9ceaf0ffa5887d2e2621f1399a9d06b9091b39620e34353c8da46262455e286a7c4d7212f49a4612ad)
(branch 152
(batch 7 6 13 0xe72c73b222b0d1c85d0c73c6c7f828ea7b1c4408bb4d7d4f43022cd35f53bce1e01635f53c3e86ff8495b8dcf410f7f9cf5da1c4c22d4e02aab4d745a9eee8587f8f679a9d778785192eb935e9e116a72fcb1822e16a329de284d356ba3d2c43d1b52d161135693a49afc3fd1b498d52b48584a9cda051d1d167992eb900ff3898de643a2c7b24e1e3cc499e747a5a9de32f)
(branch 138
(branch 69
(batch 7 6 13 0x113042d2258d9d5a0e2692c54e12aa7162ad35ecaff2c225483041e269a04b90e4d5caace763b38b3a9cb98781ce91569712b4e35b0ffa1ac6a7049d6e12952e637472ce11d7259d5e5f856ac54e28eb3d0ecb3b163a1afe2bab9879659d9415c626122629ae569736360d7b08739d5a79c4ec34f)
(batch 8 7 14 0x58451c4c55b5c3fccdb08cd3fe7aa70a7ccdce9d9e67f9aeaf2121ab093fece226811133fd1a694254e1cc1768a812455ec50e20875dc4cab28caf3fcd2a286ac4e120ff41d9c2c6ff516cf5b0a1bfebaa2ac31348ab44ed4746c3368e2c743b3bfca3ab745c48849fe812c69a303673fd5a9500914392f63b3c2c2c767a1bfcc4bcd5612af357841bfc3dbcd4e213470a751dfe4b6161ec84a5caf79d9d46b9))
(branch 75
(branch 69
(batch 7 6 12 0xa6a876353d1c6b85cb5cad3992635cb97994f41c2c569ae3fcd731853b5cad498952e41ff4b84a9de72f296a383fd630904ad1daa56b847096285ae68652d4788943070d0dfe6ba9e5e42c931724aaac1aae1a3849d2dfe1c27fd1e763865ea7a6c3c3855b13)
(batch 8 7 15 0x85885a446799ae4ad070cee66384ad9692f848ad73a8c425ae4b5454258a56a26930b1a667b73a16830c486bac62229cb958cf7b0d1e660e13fe234714b709fef305f94f11a3cee1e0739c36399d1cf34ee86266bf0be7fa1e286738499aa735c99a5a84ae65e095a3a960d2709626b99b6328f09539479dc3c25ae1b1a8a9dc7c968a5a9dfeb6a132fa698c6695e899ae2134f35d13498e143d1335e5e384af099cbc97c3dc2a2a9d1335de6266e1079b86664be12a773824e1743053a4e96adcbd0f53dfe77))
(batch 6 8 10 0xf1051522a33b906af28a70a5e9da9c122b128a8dc4497a76e15f897b84849c30f12f70bcd4e95106798254a3c3ec7673cd5651d7e1063aa1d4643c83296f310979cbd4eb9)))))
(branch 98
(batch 8 8 14 0x9120c14641c7ca77986bc2cc347def1115b7b9e20075a3d157ef1ad972c3048bc586849727fa8e161ee8b89a5c46d1348841a268120a89a441e51e419ce95799e24ed6744dfe1c2e73fd130f6418235fe69424e15d8499763dd9d0a12f70a770f2770510a3c94353d450dab940c4d16f35382bd13489ae53bcd5a14f48afc0d597c254ef32262cf139da16ff51c5485a264e822dc25ca9d13116c308f3c87f9e48b2e54e1e547157985d946538bb034a14f2a787bcc14343a0c9751a5ea58835fc2de221ec32eca708b539869b9aef314e5dbfe3629cd52b61331)
(branch 107
(batch 8 6 16 0x58aac8324c1273905fa4e2a714949891538a0c1167320d2225a45d0d1e4b91525d86b985820572122b98ad9c77998a3a1e8f29c3fd0ba1848b35058a8f6ab0f6c38d84debaa5c2424c8b12645ab561a19731589bb42fcab25d1385986f723697899a869bbdc14e5cb8516858d72f44442d03051c25cd352e1264b92f46d1641a9c53abd8223a3da9e26052e268553c24ab9891b44c22d0646a9cab042cf410a8b4b9071353956b906b1751655ab62af3)
(batch 8 8 15 0x99a5a97455470b43c4e52d22d2e8a89cc5546ff0979dd4653a36878e711a3ca9caf0e7578446969d53a0d9e143aea2c187afd0d168d16b50d16ada0e2a28ab7a970928659e721ee1e770ad2154e8b2762162b96b538d7432872f45c552ef310f2b6261438499aab106458ee4bae42b5722acb92b6133105c9c445d1c818aa5b618584ba36c34ec0a34293ac3988b3a3c8722c23c8b3a922c308f3a90a0f6753b916a30a348a5ca794529aa1d2e6251e2a2152e835c83c8eab925d314ac2de2217092c27392258d5b8d98689c560a42c2458611f0b56a5deebf)))))
(branch 98
(branch 152
(batch 7 7 12 0x56c4c519ce05d89b545db8e1f1503ba8c49d4689c2cd729d931103c976e322b1387bfc2fc5fc4e161770f0afc6cf26a87b22c7964a9d3708b8db5de67fc2449ca3a4ea31472f858799773d2fc5d5470b8f9fef1)
(branch 138
(branch 176
(batch 7 8 13 0x237053fc7fcdc41849d76f315e53c6e0a75c7c8f8bb29ca3939726ba6e28dfe3ac53bfc7fa4e1e72739cff2947f9e54f3d15e538a3a9dce5caa71f28a146539276754dfe73cdce613782abc5793745a8c5195e45873abcd7adafe9efb)
(batch 7 8 14 0xb1d045f94628ecea99174f0adabea9bee8270839df60d557d9c53a2de7410a779c24ffa7893bcdc602e51a73a2d2d79d3d539cc4c14657bfdc6848a0a4c51b8ce72b5f737039d4e51cede615ef141576505598d9d60a76aaa68d88b5cd04e1899fe08382a1e28caf2e682f31e624ef357bc482bfdc61136aa6e39d1b38c51b54b34115e245fef10af48ab27115e2367b5054a4dd4784c45f73d))
(branch 130
(branch 75
(batch 6 6 9 0x1091099b9fe0935a6a6d75565f110eba88eb54e820d75148896b5e22246731311342d867d828d22fb1eec342eb71f)
(branch 117
(batch 7 7 12 0x14738c6c1c673a2c7b1cc9329e36fb10b46d5e5390b5f829e37474bdf6286a9c3d3b2a32f27243e82a8d1dc7250938d838b0c545871b4b5c60c31813cd3a715e67b51049a9ca3c0af34192853a4cf330ec3370c0cf6a212643d4e8246d511254ea3693a6e26e4ed454197cf41af415465e245cebf38ef614f530544a543de65ee32467313)
(batch 7 7 13 0x26e8dbcc4cd0f88a3610f88bce4a4b50f46e6ee308323dce14ef3186e72728badc4c236719e67ba8824ae7a8a8288aecc307ba44ee41a8cb278c7c4952225b1349c46d76519c659a08a39c6a9a3613b3346d4e7b12d458499dc73039a9ea6719ed932f88bec49d3b46d5b7984dd866bc6cff42dc626e41c4456cef2729c7f9e63d97621c9322d4f1b7d873c6c3c5070b3ec47d6e3f61)))
(branch 132
(batch 7 8 11 0x15b2d8598679bdc11b35e7ac943c35d16bf97853bce6eeb0e194a2214b978939bc44a7a5f13ad85194eff097a4d5b370ad70c4dd62a311222a55a4eb14744eb64dd4f52cb49bc9ef214b1b06994a3697ab42b5c214eeba8bfc2d32f70bcc58eb697a37119ebec179648f2e12d3117d9ee028e8e97bed3764b847d897a269b96593511478da6e4eafdd725)
(branch 136
(batch 8 7 15 0x1731b1ef2547c4b572064a763ee15397e6b8a7ccd1b09d6490646c7d5efb0709aeadcbd0b13d7fa0c29d7e9e84cd5ed729d4597a4c709065c922a37d98629f2d0c345bdcff89a5c7b85dcf426ef742d46c907ba2d8649bc5c60953db2416741c2d4628b6197bc430e6ef78f8c32161ee539ede6c920cff8980734ad4d4f0f3dc1e6a38f9ef451ee12aa71dc53a1cf764ad253d615a616a0ccc4a88b147459ed4e21d771b099b26ea0cb6156c586829eccd4f554a78ef4bbb95516138d923291baadb6d214ec917664db569a2cbc1d47324d2a4190e226835d84ba546525e9b9dc3da168351cb5f6a5)
(batch 6 7 13 0x45a9e26eb2c22940835292ea32eec21d652a8e731f858eb041946bf7594b0b27a0939ea9cbf0935fa5ca587a3e15e9749ca585bec5195e52b8e52f1))))))
(branch 92
(branch 125
(branch 138
(batch 8 8 13 0x47ccf42cff021d570b3fece42d1667d3c42e9ea994f29eff54ec610f27a099ead0579174f85943133a7cb5fed703351b452cf418fa8608d5794647c9e9e45bcc4b858ce699d9c63558569cd4f4589987fab4c67922d460aaa36685d4e68da671122c519170b5fd1c134f24a8319e55a4dd47021eeb6385ab34f073a3a823ceb2ad559c621c1cd6289ab54e144a387f9e55a630388f363a394e9ba2d46276a9a8f11087459c68982bd1d2751c2d7f31)
(branch 132
(batch 7 8 12 0x3fce710b87a5c22e3694cdd11097a5e226792985d3c33d6229d47296a3afe223ac1959e75da6a32521e28e9392ef3518979cc44d2f4590af353879a15ae46d47558850a329d164a92e6116219e53d2cb14bcc6790a325e1631d055a0b1a2e16a320cab49e9e42c1ee5e1ec6d44e168b0e75698d7f31)
(branch 136
(batch 8 7 15 0xf6f3116878e6236d797a9c8daceab07b79a8c8d856ec6a9aacf3106cf9ba6604bd8e6e85a8d3346e8e0f14cd474735e5e12d4bb5c1d68b5793353c4c99a6e0ebb3d1cf339a8c0a78da2daf2f32d8425b4719d0e11611f46baccf474dc45b5ef620c07b45cc65e799cd4e0296f6834cd2da3a1cf3518d757b8c8fa5a99832a0cbaace10fa3a168b39aaca34b92d08745a8d4a5d421d16a398897085d8ce68b4ccf367d3c268c62a70f2674715387a674f55933858d70a3d4e1e8d94799aadd60a3a5d1cd71170f9882a64594e5e7b42ca328e9998d2ebf)
(batch 7 7 15 0x12741c2c10f67a2848a5a7353c53ecf55a885197f6193a4a19e49d4f5694f6bd86522eb1f028cbf25ef74753eeb5129f4b056a1cd745cbc55947279884b99f5919f512a28b19f250a741887718a1a8ea5c2ce1085afca733cb1b1ca517318782b50e79d6c53e16979e614f4ba0ca767d4422d7e4b820c7b799c29d216799c28b328458a72fcf641b850baacc626fd))))
(branch 120
(batch 6 7 11 0x11b45946f33ad15059dd7114761f3d01753caae9f11147618a9d71f1561cd3943c8375c2c43d1651852a2cbf2ac106873c916a3032a1d7e51a76161faa5045b0e1e85a7485a8e3b31)
(branch 113
(batch 7 8 13 0x14a6ba62c30ce4f53187a5aab14e1170f5048d55bccbf05597f11aa885a3e87a22ab5288b04593b0b446aabf02fc834ea1e165581527b21cca28afc539e49baad170f98bf40cdb1d85317f8eb0619e47f8f297a9d173187963968a70b3a34f25190b45aae8315)
(branch 137
(batch 8 7 13 0x2b531045682d75faaa2133173c2d0f07759e169d8263553dc2d7e9b931065a881692e7922e635529e5f8cf4c69617ed725d170f1390e1a8a22654b816c61b39ae97b0cb586fd025cf645b5d275f9ce042d16bf97b5ce7041b9d4e4b9170f84bac143b0b5e1625c8b45531878977385547796a629751bfc2951e10975a6227a0c15e860a5a5e473d9e66246815c693ccc62a8b5391d1ec4781a4af314bd4e8b4b8a7079146a2b8a82216ad8a2a3146ad29e6246c25cef3)
(batch 7 7 13 0x13743d56eb24afd055d55fa04ed057e558a3a86bf84bacfd92893a744251b22e82ab02ea5c8713abf3285552242916bf1cd56fd09d418972448b28f0955bae630b10b29ec387bfc1170b4251b9883dc45158f88da2e6ef3)))))
(branch 86
(branch 113
(batch 6 8 11 0x1af415840ff3c90ea787885a1d562aa458bed75f87922e27310d77989b9f6ff1277dc2c2adaef3b0823a794bd4e6bbcc97a82fd05fcbd1349e827dc2cba8459e61e9bbfe6315)
(branch 125
(branch 138
(batch 7 7 13 0x459e68dd04053ac5177559dfe2bc9122c38cb69e3fc58d2d7f9aeb19b8a794b2d89831bac41946a5097244c7130af29e2647d134bbcc89a9f0ba0d840ab29e4f41799aa7f93b50d1b161a3a3769504a0a8e3cd473fd3787decc612e5dc4cb4ac73ba982c686ff46d53064d77a1ab73d7f89ebfe36514dc85a268da6f4121689a369bb251731)
(batch 8 8 14 0x10b3851311f44e176101447948a3e2694b3c7090ba0af2b4ab2898833dc15dc313b0a9408bb1aac2c55729709e6978b1a4e45d14ab4a553858e11278595170a3e2731075d44295c329898e133ca089570ab6b484dea2e139dd6679663638424cee319664e0a324cab64b84910030cdd4642966f2c970a9448b3cb19294b53d3d08725d323684718c7342ac44a4e650d4728e3ccff4def74b16273cf45463692cbcc769236a9ab6a391385d0414e6d45b266309))
(batch 7 7 12 0x1fa13193bf6169339c4c5ce85bacf70eb11b55993317692544dfa7b81fb315f898bf652931ccbb0a58e6fd3b662282914c443a62fd14b75c264a7baae161254c6127e845c251b9b9318ab24849ee85852e630b45aade625c42d1b55cc5fed7)))
(branch 74
(branch 113
(batch 8 8 14 0x554d710e6195e539af1b0d730e36a547c43cfb2a90f3dd82668c935d5f0bb47cba39c3c4bdae87955a3c6dd615f7bb250543cfb0c97ba1e9320a648f2eb236879fd4b1107911353cd745a347f15e5398cc17990f21e43e9e9dbcc6b89dac68d54d4f29e7b668731e54afb88887a5e88bad277890f3ed5307987cbd377fc54a389b9f66b9c6a215e631fd4a58a82192cd3ec2c7472a6a3ccd51156637dbacf71ee8787da76733dcc6a588845b5d0b0bb17657b5d3b82857c150f859f6817e98325)
(branch 125
(branch 152
(batch 8 7 14 0x42cff12784a228daad1506ad1e1e22e360f335cc92098e12788498f684c9c6bc4497c7c6ac4dfa5cd4b58d1b54c0673c9ecc664c2439d533ce367fc54082993185cd6339c3c5ce1eb1a9654e3663889c2651757fbc67a13a6abcc12f70995ab0f25e5d99279c44499fe2947925de63cc635d9930912f70bc4eea70ab24daa3562673848b56128d849956e17885d6c6ab46c39d4e2a147a99ec3990e8b28c15473538a3a74be6ba4c8fa8e87aae22244439ae930574892ea308aa2eeaab3c616bf)
(batch 8 8 16 0x19309099d4e226aa16bf0e12fe12156266bf14787a9cf75335622eb10970a2285a8202cb86135346ee6a5087994c9889facf26693a3644d2709135dd71ba882aea646899a1e6bd4c2c7476b9c31b3dd3454d569da662a649d1e3624e5e54dfeeb064b34ff31b3c54e668d88d9ecbb0820104f267b1d4e667b84590636a731a962225ea7147889c31b25e8894e1c3259b811711a3aaca72be367fbac44dae79a1e97111384caa584831b3ce107387bac147a9aad2f75afde204ecc9a98f222e367f98c79992711d67fab2f15390451e361679daa733153a3c6e2273afe2b3d))
(batch 8 8 15 0x1ceeb155759cf053dc42eaa87c9413784a2a889c2a364a1e21ec342dfb311056188dc45e6879da2ae2a758f3049b047b75d4430497bacbf8da67110f360857d5387a6e126a32f75c242831b799ff1589884bcc84bdc7b9390ab40bde0a216619770506185aadfaa50c382b0411342ec2af82848b2428e93a0e16a9a2697c16a22a685aae220ab85c3d3710b5590b57c14c984bae4a0ce8aaacb52751b14155992326269ba3614352e170f4dca9a16c975c2421ea5aae168989320c7b013e96a3a0ece459754354d7efd1168d88b8487eace88c9d3722d154251b55bcc0bb89bf61e5a93d8abfe62d7)))
(batch 8 8 17 0x54d27276aafd14613b0baaa3a87bacf7048aac9daa8ab0834eafc2ae160a99cc8326841c2d3aab2bd7e1575344d4f0575885aac53956eb79861c15ee022d3b0b5faa4a7027696bf85aadfad722693a3675824d5f13161889fa8da1ecd0d751ea251ca9a970f88bac4ee2688cc54e0ab878a308735d164e9225d859cefd30213b2f51ea22aca7055d1d233388bad7efb055d1d2f8794721e1ae87d453a51afc5588dd1d0f3da9e0a2ad0f3ec2174387a2643c274a7879ced2fd46ceb98982e3)))))))
(branch 152
(branch 141
(batch 8 8 18 0x2ecc989926719721934b0899ed7e6ba544bd5f29c956494b879536bbec1d572f366913176e7334b5043b0ca7649cef719261afd8b1107f99e49cf54e3cd2f12661b9c5f9923dce332cbfa6c2c3ceb6a19ae52bfd8af10cb30eee79c94ad0e77f8465cefb35d9a56ba4979e6126a70bb6aa6e66bcccb29a56b861e14a49956cb1961ae7dcf54b286a679aec52c26516f115b55837bc4ab7ba15aec37fbd425ec36b8ad22661b15ee0a789a6eb9315e618a5ad2d532a6f150dfe3dc1eec389b9d372fca9a8685bc5d21975352d431ae658c35fc3deb1d)
(branch 147
(branch 78
(batch 7 8 13 0x3cc9330dd6c50e332c79beec6fd12f709fe79bd4628cb0b1659af0f3c4fb08720d86bf106b97ec2c67996618c35fc4c24d9655986314c913264c4c71b0cab798659874b7f8c92fcab0674190ec385c0430d2a6686d194e31eecb29d921c666b2d5642cab3ad7f11)
(batch 7 8 15 0xab7ec4471956568c3071d06ceab20ce7017522ab61906bf7e830d7e65bf5e30b08385956fb0c38590139d762edf623e85a5421dc68fa16cd55bcc1c69ebc479bd61e404f1858cd8895438d3d42de280854dc2799ce4c99f015699a0bb6a9c279c3deb510658fd3355630d7ee352e227d880d4d4b4f4cd3f45a992cf192f3296e73ee2618a5fc4cd71967d95a2c455b0d7efd1ce679fee93c616f7))
(branch 135
(branch 168
(batch 6 8 9 0x18ae30c3324d562a753d075ab5c239d8b01061afde31d065b0e3a2b52f355f671a767f8c3315e6f5)
(branch 78
(branch 97
(batch 7 7 13 0x42c6589708321dfa78d061638de610ee33dd8c21d061ec8720c6eeb1ea7f9e228ea7c2d1317e65a266bd2ce3bd93c4b89b20c7f65a2626d1f52d1332d8a52c3fbac974457e25c877198c3cd8a7a83f52a973c4a16586f1d506264fd29f0b295ae2844b97250a1c38ac5c63c42d30b339ae50d2efd28ef55f8bda86a5bf47ec06268b)
(batch 7 7 16 0x1ab0b2ac75878b24e12c59623acb6783853725c77a5a5ecb35c3c59680a9f0b33ec6930fb6a87ab2dc214a58b2c58becab7f8f13ed196785c98a5fbc45fbf42aececb85d0ca592f5c99a0da87629eaf3097a8eaeac6fb8882e2b4d9ec747116b3d0c5f9972f858629972f2c5fe2e52f335e6e3033d976f0ff65a2c6599f4b2fdfa3860313))
(batch 8 10 16 0x67bf42ade31d08726d86418f60fd5fb0c9b21de224c67b2cef0b3d53b0ab41bec1ed0185897c2ceee30ab66855b340daab5ca1dc67a84a99a9b62bcc05ca6c8f20cab66c45f612f4764a9ead4d57887099ead8083db2cd53cdea550f16182e6b1a9df614efb78b567a7a8186bf42bd4d5314f344e3a1ea28f7352df66b84abc4d5a1aec1ff4f6bb0c79986528c32168313643bcd2ab90ab58a7a97b8c4ab2c61a8642cc31ed0a71afc50d3b9e89ebfcf3354e1aea97137e8d5314bb2fc44d76226ff65a4c6a9e6990e380b255a8b)))
(branch 126
(batch 7 8 14 0xa9bec52976f31e6e730c7d82fcef633cce354c5fa763e45822d72fb1ae51cf77d9421ee61ac57f25a5c2c2ec657d895659ae71852d2f2accaaabece75c81eea72f2ac41c2ce323e85a96c35fc4447cf779a760e7a79ae53d7e186bf4e8bf7bc2c809af2f4dccba5c746189bbcc9bb3df65084dcd533deefb16f61afe9713)
(batch 8 8 18 0x3bae4b580996749eaff029d76d50c36aa529d7fc6435632132bf26c7714f3a54ab98ec2c9d88ebc6169b83c58a56bccfb8f88eced37898315e7010b6d4df679c442c462bcdfe7dc640f1619569b749f6187255f91d495af0b0ad04f5964da656aff2fe3a8ca526a901a1880cf4bf1925fdb5710b3b15865fc2e2223ad54a64b13a5bdc14766cbe228ca6e09932602404f5b1ab4cd0c9809ea4bdf69d8f83cd9b1109b9ce43ab5930189852c2de345)))))
(branch 103
(branch 128
(branch 86
(batch 7 8 11 0xe12be26fb28c47df689a6c24dc2eb0c97391a3248d11a70ad6262363211a7593745246168f25a8996a10e89bec8f47c1de26cb3cd1ab9043a4df685996ff0ea126752644991e51c9cf75a83a53632d267516a9996a32126eb09b899d68f6487fb2c2ee270b172f328c544aa57bad1b1d)
(branch 142
(batch 6 8 11 0x653c54a9b11a519ee8990b23e93bad133dd6a0a8c4cca8f1d27baad4acb1963c61626de60ba528cb2ece9468ea479372d89ae479a263cceb11aa344d6aa7)
(batch 8 8 14 0xf7368ff3bb2c8f0e13695e14a6d4b5d253a54226879dca56583bc4c1dc3bbc4652a94acb255860a6a11133ed42659dc20626a7077899966557a345c91943c14f0f759865c9c32509365c9c47c4e7a29c9546822649bfcee40a942328f98df6619960da2047b65a5c8f10e3baee26b9043c4df6859864e6a68c89330ceea196ad4539967da5e4bc64c9474c9e161c261ae4cb87855aec1f67b39de6b932c6181dd1ab9979d2af0c35c99670cb63e032c5d4bae48f3280ee6552ae52b2d14ac91965391e0ef2d5ca3626fd)))
(branch 116
(batch 8 8 16 0x39cfb48c4428922888eb1900ab4aaede27dc7d252e2b0c4e16fd2b2488b1065a2830ceea12acbabb1e22a2c323e89a232d3f4f1a29d40cab11751b3685d15689ce5fa914a86520444cb146ee2a88771962278a543c51b36a6c44e728f5288994e910ff89a368cce51b0502729b61c16364141de0abb586262265dbfc28661c6dfe2ee27718cbb42adfa42cfdb89fe0ee4da3f0b1fe0973bd0e16a57889bda52d1374788fbc53689996a5888478eb111feed3c6331d08d8988d8c8e72363aad)
(branch 125
(branch 140
(batch 7 8 13 0x296ff5dcf49d16a509366a8aac6c9d75879976d54149cac5ff6d0a12edaa8293b450ffa59112c48db68afacf334468aaf089c6cff2c4da2851a911921927b18c8b24ce24e52550b340eb670cd2768a63014e4bd9cf6cd356725dc4cf388ae4ad)
(batch 7 8 13 0x14f44c16736d56272d2742d6c2cd888d509d89b84f103d996271123e14b2d236262359a2047b32d85fab906492351829e20ba6aa4464b3424c7b32966220a8c6e2670c15433d13b88a26829ee4d855a555e2d4285770532513095355e30f9e89cc14a52e53a111649c4324f3a8a724e4f74da84b96682adc29510f70ac2b91c2653c5fb2522615389b84911132291ab99c82e51a9138652ad))
(batch 8 8 14 0x4d8ee0bb2b56a87ca52d7fbb4032a6dc32d4bbf4555fa12e5391ef35a95573c44475e60ef4b50c236a1a5a9eb089ba1bfddb1927a15e4da860a2b44ecc39e9730f7e9d6064d450f2867b053dc2a761709224680cae12065a975c8c943e7afd898b9254195c22a2eb1c29b2bde230ce150c146484ed9c565c28ed0d1387bf482a1f0b02754252ce60a889e24895a8ebde4a0f78ea1ef13ac30d437f91346c58cddd7052b632cb))))
(branch 117
(branch 69
(branch 135
(batch 8 7 16 0x2fccb8e92f46dc680cf441482862b0d7e65dce8e979ae32cbf30c0c362a1d7f47b3c9435c5f96371d9ccb978cb9dc641aaa7172ab2fe8e7f93d4667617ee324e5efb1ae6294e2e9621aaab5c862c14416c6ff6597e20ac512a829294152ee31ea07f23cf60acb1ea71afd873705c838d872f3ced2f156455bb64a18655afe3a23ac3415ea1eb059c85caacc319261cf4cb0e3619932f10b61992bf1c65f99653ac63218ac3324619561c6c32760a70c960343071a1d7e6b83bc1526234c5799cf13)
(batch 8 8 13 0x1d3377fa171d444a18cb19a658ad74cdc2c597437f8ad7dc641f6cd32e320d74164b47062c148ca0ae920b01ab82e557254168f43859011ae719f673c651d97ce439d4738e0a7f839eb66bcbe320c5adc164a13982d7c13962c15ce6bcbc5b5554f60a0cd5399693add1df609b29cc52fd0f050a72add27dbfe8618a5f8c32327ab34c54899630d9279c166f1b101415613ed7950c80856c04c5648ad7dd9c2fe0262b9e5e18af357c4160279cbc2fcc5739e71d9b8a70fb325053ce6e3cdaf2f1055f98a505517995ae78d849d9c6598a385729710156b9e7313))
(branch 141
(batch 8 7 19 0x87b8d1f2ac9b11e8fb9cafc4c66bec4991ecb15679b5c559ce2267db9c4db5e5e30ccb938ab26e8e2ad2f30d133ec18a9b32ce3578ff059b8898415cf3751d26c52e4d71476ba6e7daac3ee8e9b9ae9b064cdd26cb082cf51962873a4cf3414b13291aa72fc3ed05325260f6bf85b8c7390ec327dec539470a72fd4782c94d7ad88f2fc24e0a5fb9cd7066d1c9e56a9df60fb302bfa3a1c62b9c55a16d729e862fcd717210f4e526c582b9e27531e61fe799f6c54dd5e658ff49879c3d373ed4e21e82b14fb7391311f99b9d0b5f9430c58c9ce5fc7ccb38c79cdd8677)
(branch 78
(branch 59
(batch 7 7 15 0x324f6af2fc47d8a71847d2546506c95f925465ae17f0580c2c2331f2274b57841b154e46511b28b9314baf3080cbd0f42d92931c67da2614b0544526cb052c05054658a12782c05965cbfc6290647d19405055f9264db9c20b2f326021930156972e1)
(branch 169
(batch 7 7 15 0x5ca02fb49c88882afca738e02a19ae7d8b94f6527ac3c5fc2c30d7e186bf80c7430d7e1726197ef1415011263c4bf61838afd562acc3809fe1e087afd2a8729c6497e82957278886ba02ab24c9b85c94405ce878f625d962032f17f2743cc713)
(batch 8 7 16 0x408ea8321e89a162fcd62985fc2d068732c20d0e21cd6f317e43c0ea535f992954050e21c4741880b8cfeab09564873c04833258a5c880a0a3262697659ec4644457e71a54f54050e0e725e031f49c71c3cf621c5f9c70f10143c9d1f41b0c0bf30e6e71a8665bd61e888719965fcbc30cbf9b99671c9c65d0e0218632cc32fe6e71865d0501a1c3c30d9655821c7f61d9d7f2792820cc362a8671996ff0c3314bf9ba86659c70f4ce32055afccb78c3c32cbf8e98b0105faacf387bd63e1572739c8725c4cd278293373afdf620aaf25cbf0c5808bdc05055fb9c17262b9ece8fbce2663)))
(branch 87
(batch 8 7 16 0xf174bfc08d4a98b67719f61ed4e65882a0e6635c659c6ff0e38293373992fb97848b14d515a629ab459bc646584bcee41a344f5962aa5fc043fd97194699471021dc6fb979674cc4e5c72f8ca560a4edab110e312f21cc930e8630ce35f9dcd78c83b5aeab3250538cbf9291932461afc71a870580c2c2fc3c48d4abcd112728e91a3bb0c21d5ae1808e17d8097b1cbe33390f65586290e771d339419c77b85c7c1e75559d927d838d0e4b9f7670c94b9f682ce44060a6490520a9721ece7dd165e2e4c54051920a80ccc0ada2b1602798c582cbdce32408d5698e0282b9e6f13)
(branch 42
(branch 168
(batch 7 6 14 0x1f68d1f6e966c450519a10e87b8cfb1f7273a60b3d00eea571c442357e5d987279ea9b01172ed2b4659e6768cd3b4f38990f2363e6abd4829e21ae7dc44f50ab38c8f38c159a384cd294156fb88b545da0287c167a54c254cd5597e64c2c23d7e5cc4c5591ef576849b84ed0bf769930b10164a1ef356c94216ab3cdae2270b5683fcee3c5ae47a94ad8085f9970f44deb1d)
(branch 59
(batch 7 8 13 0x15a8e84756ac328ac91925f986e128ae78fc05051ae19274c7ce335d0635e967383c632c347d7f0b1194063efb11d4668639d4e618f141519659f61e719405054a66eff14e65a3a24e0a3857e12f49b2c499e673a9c70afc5614e65ad464afc65a4de30f)
(batch 7 8 13 0x28b19404f635906bf0e73d8d63fd06a725e15653bfcfb8c829df7114063e33616870f339e020f655c65fe2acd72fe168f0c326d0e42d7e42d1e53c3c1d287232bfa19960f1438a2afdcf010f15fa0265c3e3e15b1f2ecbf23288a02e743df62fd1f4642fe1e579b85aa22f33ed0f1e2ed6b98caa892c2c4950f0fb3835d26539c70f9b9054f410ee387c95f753)))
(batch 7 9 15 0x74c4459d2788852bc42d5ff3d8ec053705fd4c2fe3a4159b119386190e55d9c938cd3b4ad2d6ced7415733a493b8e169bc940a35296a5fc747aa347390e64ab6021455ac04f10b580d9ce985c7c809ea62843c15c69b85f972ed0bf93acf058590111b0510553b15ce39c93d1453cdde713))))))
(branch 82
(branch 92
(branch 137
(batch 7 8 12 0x653d46bbfcc302ee032d7f9e68e9d2b51510bb96b84d530dea2d2e17e82a6bb969fae1808bb79c3c09b439ff33889163fc2ecdae11feb0c050b10e04d4da1cff2c263bbc465a12ecb4e8e10bb3392ef31c23865a46a1dfafb23a096a6ceb0144586e7)
(branch 133
(batch 7 7 15 0x13b96c4443bf44393b0c2d8d7555a7643d6c1c74d97c3e5a156518ee43d6e4e2ae3b010879f7553f6223f52d1e72f25a73a8e0225aa32ade31f04790eb5799fa0d73790efd7dc9414f78a2e3a2ae4a3c5fae9)
(batch 8 8 14 0x12f08326c775d8ab61b9c14f97946f13ba9af304de5ae33a5fe7381d5334d9c68706396a66ff39c4cd634b55620c875d9460e343cbcff45d6df6156f12347ea8c478ef4b3ede71108b7d8fd3d4ff71845aade61fecb3ece330c8b0fb404b8bf4a8bd6cf2d116f34a89b05d9fd867f916e31c6f30f338d16fb08b7f9c2cb97c3c419fe4d9414059661a1e4dde71d070bd4f11ea799c6871872f4f61e15678d0dfe1764da1c5da541b5c2788319569521e232d7d814355d04f18ebfdd31b)))
(branch 116
(batch 8 8 13 0x176e73c63e2ee270b1e25584ed7661c7d13739ff0102b8cf637e9015a9f72546c2ad8638c1637ba0d56c33ecb535d9a46c20df661976e71067fa16f162c4420d560ff4dbc4e75d880aed8a20d961ff1b2373711b4dd86f1186e742c3153713b4c74719967d9390ee71abd01197518981dd4fa6a727ec2c4e5fb139286598612a77043b8d5e6d5d826c834b8eec32eec7330f139d76fd8f83fd06fb28c3b91e499fecb0ee7faec65a1689b0e4e18624e73996775dcf63705)
(branch 122
(batch 8 8 13 0xff43c3fe26404b18287fa1d052c61e21cff78a6c7f8406872d87a3646dae43c55c14d53c63e3fdf69520a8782ca346523621e8d9bd62e14752635cb1139898832c5014793940687050931de3646d139cbedfe236ff41556cb22617180cb4898bb32ea30f3ecf12c278c6c80c75fe25b1315189a0241c150f79b141e713474cb0f72563eab96a3609b58d441af2d4ac061e0f76bc6d0f7882028b4193665cdca1a5ca8a7296838cff80ce52e545019bc4cf7062d466f1b0ee7bc7e0ac3)
(branch 128
(branch 98
(batch 7 8 12 0x648caf70ee8727693c144bd059c882a0e4f0b18630cf37b841b0e0b1f13645c4c20a9b32e660ff659267726df621d05858546229b89ddc0cac3828c33ee222a6e74462616f89a773932e1653de61870509b7b8a7bfdf7111f70f0a33fc87265053bc2c859fe1fea9a6cc6829cf13bbcb40cb7fa772d7b882b0c9d87ba7592f38f9e2878f185d344d9cf1d)
(batch 8 9 16 0x25d870544d2d10e87d0cfb18621ec3a19f60fb5d987111927b987251673d92f1382a547ba1693a1e89a3c47832bcdee24e835593604b5c6f73cd0f32c450b08b87896c2d1f43d2755a541c72d859171361829ee34ac3ce11950b5d888aacc30ff195328883dcdaab38c2662651bfd061e689a164d478bb2d5a90b2acbb8eb5c2adf60b232aac1c67799a3ec30f73b7ba5e1273b956a3859c2445fe878f73fe3a0ea9718616b2d7f9c64e9dc4b5fe8f89854d1e4daac2b6933b91e4dbfc44cff3b92ee30ff4192e478ee9d1867d927858c38f9fe23c23d1f7b98c971c6859fe4cd13618ff42d3a77bb9960acb))
(branch 98
(batch 8 10 16 0xcd44e729108f8983ce2779495035105dbfdf611b73ce4bb8983bbee4e11b7393b1338cff2ca3e92d041ce9b7ba0a52d4f798831943de963de6ea9a9e9b093978933de6e8da66777d819a9b8dc15418f8415c60c382a0c874e9b47d9ce3dcb6aa19b053ec30e0a9d3264a44c43dc6ff11b899ae7fa9e2751badbec458f6192e33ecee519361373352cfb41bde7a146c90619973715f9ea6e618c396b8d9273bdcff09dcccff9ea8a15e8dd159a14f79b341fe77a78ff3ce6ea33de5afbb0c444163e20b699288fc2c22c837b81ae79995467bcb5f64aa3f110f33dcc336c96c2f11361ce9b1ddee44de71d)
(batch 7 8 10 0x70c4c7e82acf71f46dc223e8daed0f545c7051ae192325aecd32dee32dfa17661bf4c946c324ab7ba1e2674f4edf6415fee32cc447b864b5ca0bdc64bed9a11e55a366d0b13290655bdc0babb3de2258b8e0a055b2dc271ce561020dc7052ae16216cb30e1f417e8c935de325))))))
(branch 75
(branch 137
(branch 173
(batch 8 7 14 0x26cc339c80d7d0b0e15ccbce31fe61a7242cff30ea27e8c36b9ce1aec92e4bf4e95e29eb7b9d5f3fdee4bce70ad13961bd6aa8cca4739e66498745096b84f33f586b938ece77031587053f6720e17ed5441586e996838cb9315053865a7eb0e023a47398701384ed42c70a02fd518404fb4165f39bd80e18098a7b12d472d7bd4c082a5af53f672c3bb8cd30c2fcc56187aa02c310161d4d3a324c547cb4e37b8753147498a64bdcad3b430e7305040a8b2d62c05ce3d505058986cd9c95b1935dfe1013d5c36f101416a639cf518705b7ce4fd0a713282b0cd79cbfe5e8b)
(branch 151
(batch 6 6 11 0x66ac4c5889c2fb0a8d4d8a8c9d2a2c1456a32f307095a5fd4d37aaa7afd1197d88b5694209b74ded860754db0d8aff079a16ed3f58609d25465aabf5c2b9)
(branch 169
(batch 6 8 12 0x21f053b4f72c2093b0bb47698ac3385ae445923855a1da70a4eaa05cbf5c35587cb45c98a32dd31d)
(branch 69
(batch 7 7 13 0x9cbd6522df61a8bdc7a9ae56972ff0fd3b4ff6bc3c18a7a97e9d1e6b93a42fd6279c66de19af70ed7bcf476a0b552cef59496f5dc272e935d876d7fd2c7e9da3d4b58d7284e97bbb511618fd1ea509eec32e5e6284f530ce935cad296b97fcdc7f84cb0c1958656b848d2c5ea186ff828f330d0b3fc70ae5fb43)
(batch 7 8 12 0xf53dcb0bfce71ae7b95158519afaaa2761f3b088bdcff62aaa18a7bbfd55bb929afd2c6183163b4b7b8c97ecdc57dfe35cf7618b91730b3edce21673bdc3ddd26ba72ff1ce7f8c3b6d7caadde960e97bb0cfb2d661bce6e1eec30b1499864dbfcf30e982b9e86770e17a9ee439054dc999eea1a975f61830d3a579ef4b29661d0c7bcede607ba6d8b4b4ecb9252fb7394b3a61767)))))
(branch 143
(batch 8 9 13 0x20a80aa69b1054d9ef6b1fa829ee12d5cbf4f73d4f63f50520ae94642049561bd488ae556e300b2c3829ef11406a6cb1537e864c15c73b0f56183de0271b248cae6763bbcc404913a58612d7eb0c46586ed5c8d530ce30c561c047e92d619e6b93b855572fd3a501a9c2c156e7354b93dd4610eb941821d5e6ba0cab18a5ca8e16202ab658a99cf3306b9732d25afd58cef0b618f526e82b0cad3246a986b90ad404956497261b5de75b)
(branch 142
(batch 5 7 10 0x78b5cf732e327fccd37088b5e32f30f1b39970b)
(branch 140
(branch 135
(batch 6 7 11 0x2165598630cfb31d1d3d50c7a8f50b130dead5b88c378828eff4edf6cd88a745f82adf69db36227a9972d0b96a95a6286a986952fcb17aa2c619c6172f14041aec35cbb6160c34abd5e74d)
(batch 8 7 14 0xcb999fe61bdc0f741d2d869994b0d7a5d3430deb5b97bcc272d571cec0b9335aa335ce19ab116166b9cf331d1e6608ba3a96ff97853dce79ccc2e5ce6a9fe79cbeb6fb071a55560831d68f454cd4f619ae0afa2aef5704b4eac5619aa66bfc61d3c619e2354f13fe9a829e72f0b166a8b333b83258a6a95b4528ac33fcd70ab749fe0ad49906fb314bf1473fe72e3adb351608162b0c8d0d755b34d504eb0c8b6bbb5730b))
(batch 7 7 13 0x1552e425ac54f66e24555266097abd26e76292f13396a5f530cd559068b5cd6df63fd0b3145c953156f73ccc339e660c35ca8b4785d6c17ee17d9868585ab84c35c8c57fcbe021ce619ff010ff7dcdc3fccd7d8c52e4cd0cd7b9fe82b0eb72f74c447e9e67fa7a05cb865afd315117d82c66ee14e470d0dea2acc33ccff4f41fac33fce14165b0129e9d9e6a1bd69b0f)))))
(branch 128
(batch 6 9 11 0x1c2a798af796ccc11a9cb8cc997c641570561861b1459cf764cec47aec236c6b90b9b1aade71f0bb438cb38dfe1058fa8f3361905648274ab8f94f3370c3c415570b)
(batch 8 10 14 0x2e4a17e9e282c3c78a0b1b0e3619fa708324c338596fd50812b0f6a888a55e670bf57211b61aa305629db1f076ae5e209d61997513c47899ae38282ace3316669dbdc82905335c6f3888415c6f33b617250e317e719865dc6cf34e60a2a2cb46c509e2a8c944b67278d3c5d9868daa22ecf330d1b9cc7e1ef52166a86aae405da2c7e2285b15e60cd2e6c70b768316168db35ee04aaad9b112847b986cb14b46d86c57f85a68f1b05d97f478ddc414ef32ed1b6a98697bfc8d98671811abb50a55e70f7ac6403c523337bc45867689dc65fe2a7270ed3355658c642d56276c9616e9)))))))))))
(branch 99
(branch 174
(branch 137
(branch 127
(branch 153
(branch 77
(batch 7 7 13 0x14b1d0c54c6ef2d2aa11d2fd3dd2608bb9e51d3058a80c1462852c748e98a74a0305a89824e8752dcabade1d46344a9f1d384ad96a5c8e88ab14a98293a314ad2e4bfa3b3133c6796e61a5e5a8323a5683154a67c1433deb1da883a59f1d4ea2a0ea70ae4ad18a7a91d74a265b0f222829314453950422aada7cecc16a97714150d4f969831506356bc4a0c145cc454afb)
(batch 7 5 14 0x20a6ba4c25b4f0e196b5d2e455ce0d53865a8ecc696a300bead78a8d8a224c56bc2c5957a17b291315055131ddd4e4c44c53a96dbd3b53d46fb23a5048d294797da0a0f53169f1d416a2177a58de04a9125fbba9f4b3ecf2a319c14c6744a4c29e674c94654a0e5abb))
(branch 150
(branch 165
(batch 7 6 11 0x30d1a8b6ba028ed9c93082d443c537296292942d5a7aa222026bb0ccb26c628e9316527aa029315a6ba030b60ddc0d770dde165dea33111da8854c04444c18ea029b2edd20a52363a9b136832ed72203654a55acf)
(branch 157
(batch 7 9 13 0x18aa52c4896b9d27a96c2b456c569e678c5098dbd2ead2f8aba5c18aa52d86b4bdbdaea302257ad7989ea29e0ae58dbe86fb5c8e73ec97085a948d8ab5c4ba165f56a2c3ed4a588b153e1e3ed5a1636f0ad2f9bd46cb151629ea0506ceb6ab4df8705e94aadc3cc5e2070dcdae9317c385ae2fa2e1ebb06794afb25dea989720b6f15d8cf22ae729e975696f2ec22ac570d3e1e9b)
(batch 7 6 17 0x2b4e9464386ce313555b567b5ddcb6ac21771542ee74125e4999e11a4c9aa529f6708e185a6c4da5c9332c8aa6206b95b315e963657d90613685c7456856cc62a74a03651ae5cb852e8b1ce4750b4b898af5f6a3b780eed72b52f0b32eaf4321e7d865b86a60cfb7bee874f)))
(branch 148
(batch 6 6 10 0x62cc696a7c3c297312955a8c9d2f129e4d84da349d6084ea6d9e0a54dc3d8a8cc1433cc174a628c98b450f15555a11ac5196ada0846b14b91728b304aa91a4c55545982ad9d8b93ed193169f15)
(branch 151
(batch 8 7 14 0xa7a5c16e9b4b84d89bad946977ace446c545c9ea173414c4918a865d9c3cd7214b156b9154c44c5558a9b55a7aa5d163d51d4c4bc83a4f59ca5eb629662fda88add053123a98d44f2f10ada5d1612f5ba89050a726ccb829eac14c424c9b22d2f5b9c86ba2c22d2e17645bcd1b4153e2b1902760a9b2e6728ab9c22af54c51956d164c43f55a8b5449da9d765451d4c4236868cc55961ea0f152d6ce982ce41c35b295fa82d0470cc423682988add054345c54a8a62a1c75370f)
(batch 7 7 15 0x2337b10f2337bbbd4439d834323a5951d05897b6f8ec652e2171d738b2c55f609bb7daccb8782b50617f4d95b0f0d55694a4c9c28bba9827dc54224ad45996fda0885aa2fd1e231519a8a031da589518a5694b412f4d50d5b7c3c5693626df67382cf413555af106ad0edefb39d163ed83154467731)))))
(branch 151
(branch 121
(branch 93
(batch 6 7 10 0x146509f4871e250a95310f14394ab92cc5095a264a12950571919598a514ab92b4b33b9bc5290e14352ae4a12b4b33b9260a195d16812648d2954f0f)
(batch 8 7 14 0x1059c8f5a0a04414976b94e5998a930e7358de15a7abf47ad652e678a8a5a56a5d4a07d4bbd44549733dea6b0fd456e6d74986f25c7f0a0aa29cd6e0a87bd47aa0b610fe70a0a4166e73d3d661e295284254c582a8cc14c41bd462dc55c73b056c54c1628f15c837b143d58b6f3847f598a8dbdae3f44558a4b9eb051ea1c27ecc6e70f538c5062a4e731939c5860b3b0b362a33670a0a33154094a4145c8fb194b83d677595461ea70c582a3273d3ef68b14a10545543672d8de20a8c816d2645a8683736b8519bd8a1e28c9755a2730517b192b52f0b))
(branch 122
(batch 8 8 14 0x38683054b5152b6678cfa1833d5ba8c1406d50aa29b67ab6e196a2a16f438c84d99705384166775b88b1ddaa0eeb770d6c294b74d98715a0c3c5860a414ce4158220a9743c5bcdd1609b38ca7529665bc16d620aa565896bc50f0a13052625c518ee9b38cb35b8a10774da5d87050974d89712eb306b238ee9b5b83072d4da5d86e1ad9194b42dca54dc14061c14da6bad89d0ada4ca2709026d1d482a1f334da859f3904dc14e1bba2a21eb3d45370a8a6d2f3b4659f1d)
(branch 126
(batch 8 8 14 0x70afd05464414e14dc3c8e9ae13170a76a0a6e1e0e14c5371d0a0d9433d317096d370f42f0e7921e3a682a294143e622ee33091c2415414dd0f528bca0a87a95768584ba1e5be725fc142feaa92b86b647426cbb5557ee19888ea5c475365dc3d374159f510bd2958a0a75ca5e3a3397617b31568328eea5385ae3a4b31bc29542295ae9cdcc1d31da7a5e0a1056197aa7dec9cd6e32142829ae939b8829414c5aabb35caa85caed0ee1131b5c757e26cb32e43a682aaa4a2cca59cc14505315fb544d9ae2ed7e53b861e8b)
(branch 120
(batch 7 7 12 0x1721729b52cc5193a4ad3542ab291ae3857e385373b4647096e499874315aa19c2aad05171508a94b4356d5370c9462835b14e903a91ac55ba6eb6136e92aaa0a5ac58a89cd44e1177a89af25036904a19c8205164d8cf392eef221e9b53e4ac552c1406d9cd554a5e996163151aa3550548d557e0e1294bd8ad55454b44bce58a4c45fc541bdc63ba955b0b)
(batch 7 7 13 0x8ca2c9b2331d093244d629ea8c750f4e424527194588ec550f21f4121f510a5ad92f394db14126a19c9ae254a1459190cf24cd62dc0ce654ea4d169111945b0d662ddc6235330932dd8273c7411ab7a8a830f05ed029d679864684ba7424d223e8ce8d5bce53606d37b5c876584db3cb13146f2f576e9)))))
(branch 157
(branch 135
(batch 8 7 16 0x13107aa960a12d52b148f4c5e6872dccf29c2dea53792d4143c50547b140f152b14e94792dce53d6e67acc0c52f97f055da620c52b4bf150284c552da4be0def553d66bb4c4129a7c55312b95a7aa9de62cdce5ba2ccb0c53f4f508dadc156e25af50bf1d4a59e14a8ac7c2727496f5ba7c15ce9b03157f5594a3a1668ad3de60d52c51e545412c60a2fc5fda48f70cb4a08aadad3961ed2162e18ac75ea5043c6d2a0bd5517e87eaccb77482fdaa8e85bd964db85fa74da4f398853bd59e93)
(branch 155
(batch 7 7 12 0x1fb1508ac75ea7ea62e1131a88f54c6ca4b5c2f30b326d290f3b7cb531849e228c8b26c26df6ad8a8c58eb9c4b51d415662cc519acf51e273a0a9b8f8c523a829e6b30798e8ce9b498973053123b055edc6b70a8bce12385ea8e9facf)
(branch 167
(batch 8 7 13 0x23a1d3392dc1470afc22a96a3a9cb85ea570fd888e314a3d4c54bce4bf82a1c8a846a3af14d8f1459664743160a8e95af14b422b1d96859c760af54badc1839ca85c2cf0ad26d4a14b394560a888a54442b6529cacd9efb0b17a91533c3862a1c2b37a99e5bc3a96284c518a18a8d2c4b68711a45ade0a28c8b23c871252dc54264812b96eb3788c545433c7f5498a5190e2f4b32c51145cb5f6f3079a72c513959ba6523cc117393058b05052b1672f196809b22d6e914e56626d4b059281164d8d6b794d54f30c579dd5258a8a8982c51664dba63ae7)
(batch 8 8 14 0xbf5e94aa30ad7e88abc4fb5e84e536fb1f6fd3d5aa14abb0e32feaacb82a1ca592e25c2eeb64782adc2d9112b5394cd36cf056c2e1278a3a82a2a295154248ea253631505425663c672e704db851d9882ee16f13cc17a52ab58a7195b7a82cdc25bbd471b5cad79a5d4b9687aa5c3d6961e62de3af54b8314b77aa5d836918a3d4f396d6c5556f158285dbd57e14a5f91256a16a3115475398295a9b2cdcf57))))
(branch 133
(batch 8 7 14 0xa56295a2b5e6136c573cb5252521e294b151940428c51bcd016290124daf5b96d2c196ad8a835a3b1928dcf3305297afd4489b0b5c7662f15650596a520a57d8aac965282c24f1a2878cb68618b05044a6e02405f72d25a0a556adcbd98bc68235425aa3adbc5572b6fd10efb9cc7c50424d8b05093828a0c158a56d2de64150128dce06aa0a9373c057e4c5fa1aa5e94b4b262529014ea2a84a8c8ab2df727)
(branch 121
(branch 155
(batch 6 7 12 0x2031d4c44053150e3aa0d941825291ae362ca47a853966569e49d3047e98a8b116968c58c9eb658e84658b0594d2c80a5a678b2dad7729e8218a82dae52fb)
(batch 8 8 16 0x8aab6f51eb57404455173159c15b310a8b3cee47916bb87c743f6623855b4a4add965a1778ecc4386632987d2ca08f54c44142330535ac3414956667a629d0ad44662b2870aef412ef515e529595663d59f2d202889ea20e0ac1a58bb2cb313d4c10f51fd095dc56872725a4b414262d46ee544fb4067305ac896c3ca89012cc14a60d4501bbb165b4b515390f14650f39d177b8e821e60b14b918ab345dec82d6c315ce8c9e34518278a5b4b04694ac52e6722e4ad3168a18aa58abee534f))
(branch 115
(branch 125
(batch 7 6 11 0x93a6696c0449e2a8ca5a14a62c56e22953749c52a26aa12756c55312ce034111548862d3c275d25cd85254083565a92a2a5d56ca4a7a5a99c442a427536cf3141229d67acc59b060a14259c1462a02d556e8229ec549d335285cd3e2339)
(batch 8 8 15 0x1272de725998b0508780a0a10580ade3f410c52b60218ab310559c3ca32b4126c596a0b013c8c5404ad60846ca51d09149b142ce0a5689d2b63a2ccad9698b0135d2c8a8265c2c59684b6d73753d430c596d2e3a8887498b294dd150a0ba6964dd4f09d5998b4b80cb4294b308135926b7166a301d53a911f5666733ef62ce6f39828414048acd270533dee9f3923b4b14b432f640505ad91da1905a5d061e14b5b53d3704ec7dab012b6129b105384c58088ecc61e464e93c4305d280cb48e826c7d5bd6c54eb6c524e0a80ce69e023522e9316f618b6b8e859b16730520a22b1d0775998b05b5c066e8b))
(branch 103
(batch 8 7 16 0x7a9375187ccd4553d374041f74f4cdd253e4a80ce43ec0e94d943735b56180d2e5aa2a4a1d32d0a17ac9e73530fb9c90108382c9c80bf69620c25abba7bee671109143e969c88d4e50f4d8b15d8a5c3c82a2b3720aa9ce4aa9d256a0a3062a20a8a94b6da9d3ca7a2b197dca414f99a729d1824d93a8cd2cbb82882a1ebb21f4b1194c501a5cddfa21e47e972d2321c30f4dccc5de97371534dc48aed064bce5eb1d)
(branch 97
(batch 8 7 15 0x1317ec64f116b56c386d73753c1c2b3306025dd2e5a8c828241b06965dba64e3864a14af509ba0c0452aec1429b7a9d36b998adcb533071d4e4a06d4da85417aa9425b5ba988cdde6e93acc2e8915651a5e82856e9d2544da95eac19cc14609366b84db06723057a1394d871a9e4da35d22864b05355e284ca449572136e982841567254c5fa13b2d3c6021515c686a5cb452a0a87ce42dd164dcddea47c14af1449ea793041532d27566609ac14af14483e982e14e5377a9c68b0e93d531a592e1aa60c048a9824bbd66e4163e3d51f87a6ed71d)
(batch 7 8 11 0x24e059629d3418781373759d060208d4dba43a6533749e7305094d54f54c69617256bc4e9202e30e14b9823062af59b844a6d058f8f13a4f547e1f1d092a6cb36283d61e4b9373facc15a44c7ce178a1e9b0f53a4ad4189b2b66252870bd4e987aee3a3c62353)))))))))
(branch 133
(branch 143
(branch 97
(batch 4 6 6 0x4394b558ab52cc44052e988a54dbf44c61ee3)
(branch 113
(batch 5 6 11 0xb12941933b5364a62c2498af4496130502b50e5ebed0f98bf4b70a55e996f1)
(branch 81
(batch 7 6 12 0x136c935464aac871317694a4b823a84d055a25a89464ad98bb4f155b2c3593b2b9562627eb352e4d876a6c26daa7ec04f6bf19244440481ada62d513666b2512404a3a022ac8751eb70919a5ecc52e04aa4abd84a4464a6cf615c297317ea5a49612ad52bec8097a5b94a9884b54a6acc5e20bf472f4a514a848915ea8280a1c52a025ed35f6c5)
(batch 8 9 14 0xd721c558cd2fc87a9a7267a6c67aec15998b55e2534c129415aab7eac425aa9a5556588256a7090ab98bc55a8282459a84a62ab8cbb5963c4e732c4a50520af15b852d4dce9b62882aac25d5a2c425b534aaae62ed6b850b54b12f4ac99b3905095aab098a554a9b7e95906552ab2244b15655b0992a2226e0b3b14d52892d64cd445059dd145664a82866a0b61a69254e519ada5b4721e14a92867c96b2ad4142960aa110ec584a620ad98a8225ca52b596ab66814b3166a0aab39ccf4dd4df673))))
(branch 146
(branch 95
(batch 7 7 14 0x5590e1ed3615731a19c617b0917a21248a8d333dd34162e384b042ac878489b2ae6651c568e1228293aab20ab138cbd037a45563d83dd1d7a82a8c28cde3d982c993bec4cdf64da76101bbbed7393a0ae713180b84093b852731a5a8e262bd2c4e1978c93851517a70cc686fd)
(branch 101
(batch 6 6 10 0x1fa1273b51cfb50a94c128ea19474ee0a133a6933acc9d431053e8ca56a2a8cd1df6b128e9d94750e1ee1)
(branch 113
(batch 6 7 12 0x454a564d651d2c48eacabd5348284ee7305406b614a58cb69a084a3d62fb60d1d5728e28f0f3ed7a9da9a1e6c91313054a58beeb3270a8a960a20b514c5fb2f)
(branch 107
(batch 7 7 12 0x2b74b45496a324651155a0aa5d1ca5882d34a6d2ec256c9ca197aa5825556bd2c4a697a2ad934354ce603ca7d7a58b04f3222a51094456206d58ab6b315a385893ef34cc668a556ab282aae4efb0c9285c20a170c3cbd9887da04e13241374b7094b94a5ea1528a3d84a8a72a13860afd)
(batch 7 8 15 0x4d89f21cc90cf73a6d5a70c0426d432b6b2a583c99252ab405fa1aad9288a6d9a14a5ed954d14b5926e1210e51a24ad017ac52b4e767b18ada98870a3b3d6e86414a50a51b6b2ad47c2428cab50b3442511528889473b8a839ccc17e0284b549fa6a6e8e29a9883ca9509798a599aec414a5b1a66295123cc7356aac225926aa0a8a81e52264a255a52848ab252b554d414bd62a8e4efb)))))
(branch 140
(branch 151
(batch 6 6 11 0x7fb8498b8c3149570828dc284a54424e151d6c4d90e21e2b43043a5686aaac73176afc76a0a8ab5c1fec57099a286952b4b1049b5ee65fa86872aae1768b156e0acb)
(batch 8 7 15 0xbd3858a79a6915b2cb44755a62cc46b87da02950fb4aa036596a3b6717a56aca4253110976afce10e16299a76a2b4d968ff8ec3c2b68a983094765b57018a95a6d9c5e9c2424cd0ff7097ac5a6870b158205fdff23098ad0c17b655c54d316120a362afccd70d6e5a82d1c2fe1e0a362d355707fa569a386b74796d2d292862fccb8e8d77682b683758a8446db2d5151d41459dc3151156b9c2828bf8eb068e23a8a84096355455da80b5c60d0eaf33))
(branch 128
(batch 7 7 16 0x1c20ada1b24e1668e182c3c35e66051ab5ff4d33e8615aa5d0e62415c64cd7f1d0e196a8a12ac93840cbb597f414cb140386e6935f9c699a0a22fd0bf88d142757e84b56628299e07da4673055142fdab314758327)
(branch 152
(batch 8 9 17 0x12a9314aac8bf1e63b430795e9964acec08ac3e8695b38a1c752da5bfc14b5b0c324d2a5fc45fa0ed0fd4ad0527731da7ed0e2b2f22af30456837352d2a162952b42732d282ad4a8a0dcd6744aac2b69549afd4b7685e9870f142bf05fa5683097ec9c50d3b8a93350d46a589d96c032a54ada1c265a7ea2a731e609b5292b159995a5fe87591435e9aabf07301cedeab3ccce22a1b354b878b12f4a5095b1c25154ce4efb0455925297a8ed0e1e2c4a5454fd17a5894a43cbf8acbc29b0f2fdfa8ac9eb609393c3d96e3)
(batch 6 8 10 0x354bd294a3a5a30484a832d62c549486794ab13c65a3fd2d1fe59e77290b184c9e2a425417e852a5b1521282a832702fa96762c2a5939275fa962c2a582ca58b55))))))
(branch 125
(branch 147
(branch 127
(batch 7 7 12 0x52d0d0117a2f4ab2c67ba6814b82a9de67b1055395aab60c642c2a0a958a8c93b51e5a4169a15651cb68709099ac5ea6aa133104a94e56d05474ede60e6b1a1820a73539ec8ca8682aad824ed432e6a1aacbb968ad4ed475854d50d4715)
(branch 157
(batch 7 6 13 0x4b5eaf3060dad4758d2264c152514738c14ed5496aa7b0b127e4a51a5271d6d4a20a79cb52556c284bf27e0a495ce29de6736085f9e6719b69a1230517359c8ef31258fab6a3b9d67091e6254a55993e2ab0539c73acd4d50c28ee72515a163730f76792a86f38494d49474aaa2e72573a52032a56aaa7799cd8315)
(branch 148
(batch 6 6 12 0x58612ad0b1a4633054c414b059ba2a13a5394b0545414ab18aab452ae6aa425159886083da9cb34ec14fd31632f308ca742850659820e8f5b8cb060a7e8d54161216684d6e2ae7)
(branch 115
(batch 7 6 10 0x202ad96a4b094643a49528612285471595098a4cd7e916094728e51d5691598a3a84c552c142d75551d0182a62165b1cc4405fb552c73707336d0e121635982558291a3c1531192cd8c9092aa98a036b4cd374b62b41)
(batch 8 8 15 0x17d4608d5097ec10de3facc506c283b1817e9160c66662951924a3063363048b0633334fd1c9c89896279a6931a09317e8a394e9d4b451d3a1ea9d4b562b34c63212552d1d4116b29f479684e9224aaacb120547a0acc60e9b4306ad968331848a3c1559083314a72860a4ad053117a4cc55d1c4fa048d8284aa9d9212a53bd42454f0558c658250d4701fc8f56dce82a387f101569c650d66870909fa0992326b2528506671958414a9f99d3e0a1ea8ca9cad262b358b062af3)))))
(branch 143
(branch 157
(batch 7 7 12 0x92c24928a93f41e4655ca8d7a6ac443f4c53d5461ea7eac69a4262b050ad8481136387bf499a2b253a62225cb3073b0936fd213152a2546ab3382aac4a95a0cd6ac45364689b12a0734ab349b6a9631159b3c495222cc324ad51966448e698bf6129c898a94c14262ae7)
(batch 8 7 13 0x8cd8c496c61637ad465aa0c1456d5a50ca499899b5408929a1d3aa945484bf66224a80860d45417accc84a2b3719a5287351c87a89372d828162ad6aa0a50c2653530123534dc264a0b3b193650c24206a6f5418304a1a3a029b03c8e7634dd465a1367ad4519998cd1368ccccd549531888832b49b24a24a835cd1c6aa0a212d5416d6b3159848a182d4e52cf2529688cccd2d445395059a2b72904aa6ea6add042aea617256ca6c616705505373784896a33475062a50422250a12b97eca417311b1983391414453a60cce8a4251906a99b534d884d4d4b7ea33110a9ac74f7eca662e7))
(branch 155
(batch 7 7 13 0x2c7595345096629467a8eb11635b14739d4dfa27d8a51c192cfa8a8f534dc1456414a58d6e0afd3696f0cf79d6505af83060a6aa7d8b3b09b828a12b49b2cdce295e614a5895afd26d9f29056972fd4249b3a59e162fd0a8d1dea8493e3f54d1165391f4758c940b1296b2a97a98b2d79c3c27674ab49b678e940454e129db160a1370921274d4c41536b34cdcf15)
(branch 153
(branch 136
(batch 7 7 13 0x3d93eb992a0abd3544492a82a942e46adb4a5968194f655a953192a744060a8a813ecf1d52a51cb54a6a92d13a96b54cd988cd33c19239b3433592a53d8a54f867b35ab4792a6c8a81e6955298315335728d0d7929454959a33e0b19)
(batch 8 6 13 0x52957414c4b1262a6a82acbcd010a5535eb25074cc64b290079276caf55897b47798c539ccf948cd648a394f67a746782849da8b3c4955667813502ab27d3ac10cf4ea4a60ac68ef582c644659e17a52b148d79931738a7b160a29ec57f8ff4141eab12f68f191417fd0c2e4ff5e9aa146f339cff4154ac519e1434f799ce829fe679689b1d2cf0bd8c94e4f94a232a735d62f318ae714f62c1446a0a4dbfd8315))
(batch 8 7 16 0x28d7298cb4446da1eab1a18a0d0d461475594850edea33ce6315115a0ab2455fe3fe9688808c9cd62f54248ad647aa134da1a6288bce4a119849eab14c4316127ad042b4954592ec1820d7274a05012c59eff0b333d1966a124641eacd3a5022b4ab29682808cb58d0c4457b537f819a4ab54b154bd43d553252127ac64c579d1e5a31445632ff22222315294c5968b1295fa315ab4f15b5897e4dc941aa7ecc5e67fd2e5233d433cc0b1afa9ef37e8a73fe868b074a2ede889e607aac4bf432cc1aaf5446daf3a391126cf567858aceb72d079ab5fa444e91624d97f15aa95b2ccb7ab6f3a7ca6770f)))))
(branch 143
(batch 7 7 14 0x475053d48e90574adc04da9683057a95b78cec098a6d4af58ea22cf3c91d23a52c1482a3a5cc05ce047ac63a8289d294b9474cf41536f515b47501232bb82b9d87330469cc234f6e92ce76cb09bba60a7a9fa12e87a6c8282ed064bc14fd43f17531394c5fa20c4752e7accd3782dad863c4bf4144ddfa82daccb978f10953d4fd26eb7a6884ade2b0532676e3)
(branch 127
(branch 101
(batch 7 7 13 0x4540895196256c55564461f310282ab27cb198bd403cd054af53a69a3a4b198cb61e1ea74aac2c61f313063a23aab1628ecc470931a0aca8e8c7d2c70b369b271da4c4c1708669ea8798ae1a6cbe3212a58aac83097a5ab17881d4955894b2d30556f54045056210f46b84b197c662b43)
(batch 8 7 15 0x13b0a99982ed53334bd4f1d2671503dc750f998474f213b58a96adc3de6f55381fa56d042b5e264cee2a8ea96f30b17a8ab2ec3d4e941a6cc58e82565abd88819ebe4ee5a87d3c4dd062b336bcc40c58e9560972add31d455054dd3c5d860952f53163a2562a88b5e67010419d2898ea2a052972f150531305ea0a37ad2e031d03a90252cb4c17aa03150b9305eae94d862c751508d99897a2c98aae2a84b5d0f79d0c0b1475eb31a5a86058a5cf75b11a87b165e10655d2e4e25c1eea20a74bd0d1660d2daf19))
(branch 135
(branch 113
(batch 8 7 13 0x9ba4a4052525292c26b67aa3b0524b1103d6b680cb52582925406221372509b9289bc96127ac143f69e9b89162a864dc76a69f0cd49602494f58e82953e9b8292519b012331d3d42a60226c1ed53014ac166608f5dac686c324a0c5928c598a3a82a32791ea454f5a094a2c5194b525a6a620a54593eb98ed0d760f596a3b4304b562f54c6866287ad0d2a8bb5892a5ab1163410a1c954b0924b4f0fd52cc4505ea98a0a495316687ac644656325a39eeb6f324aa19554c4f53f511416d6658b6b5cf50f1545ae7ac96b620a8cbd40f2a55387ea9573312b62b6a1c95313ca5abb22de72f)
(branch 101
(batch 6 6 11 0xa93dbd4e9052d3dea9ba4a93aac499622ccf59bcec4652f6280de9f5054a17e932c4ab8ed1c0fa7badcbdea3d48c9ea8ad1c3ccbe8612afd13e25b334dd43b4943938fd4e54398bd676e1)
(branch 157
(batch 6 7 11 0xadb8470d3cf2f519aac823ab12fd0c24c7b2c4b796a3b4f59822d624c63b4f5391d24d3123a98a9e6ef3)
(batch 8 7 16 0x4d9dad704aa3ad7559430a0d0e5a50ca1cbd418cbb4529729bc745494a50c1536f503854b251da8ec64e904da949596870d3c30dae53a9470cc452b3e3af52230125f053caec59829d7a40a54b35d91d23ab33869651c093174867317d623caec8723a92a634b12dad82faacbba188ed469656c49833ca53cc755b23d2e6211c0a992ddcef5b50e5e11d4949320ea2505314ed2c11da7d2d262f8deab93acc0794551d70aa28cd3e6656e82384a509355ac4036a4ebe79a78974b988a0d2ca8a7298a8f4f9382627939d6e5ea712624c98a9d5650ca3a3aa0a636b33c294cfa894d2c6322c63b4b45cddeaf3))))
(branch 147
(branch 113
(batch 5 6 8 0x1152623ca123f5668ac6450d252561280cb414a8d2c66e8a84454b25455933b)
(branch 155
(batch 6 9 10 0x15ab335849b04b382c0480982a684198259c1501bbc648e9095051d415ea424a56b90107ac1583192c709539094140fe918e94b8cc0566ab2133b)
(batch 8 7 13 0xc93dc640f2c180841526c18ca6213f0588d2c51e0a1228ec15154c602ab03c93af52b602505391514ed4b7ac960a06f55d054d060d9529504ba7083ca549d88d2e3220b4b0a8c1696f5a7acc1830149429e0a13a93414b15980be7b53c1583194c696415119d905082d2d668ac6488a0a8ea8213b058c896a562b0102f8ae9588a1244449c26d68ca973129a9888ec0505a5b1623311456672555b5c2cd560255576559906f50538e2732562a0952ba4d66d78491511516655a2b674a8d566d054b1ce55c760343)))
(batch 7 8 16 0xadc153720aada6ed739cc5035cc5a7c9414f4fa8bd60b1d0e322dfaa182b4f19da2cadb8d094b4e7929437ac540cf408f624c2a4963e9ed2f5b7a87e81bc8124cb1849e4fd25eb6f52ed66266f506f50e3abb718a7093599bc976b94f09727c9329ca16b96653cc30d6a392624d66d705312daea745bf69719))))))))
(branch 125
(branch 127
(branch 150
(batch 8 8 14 0x8d98c1fe2617b313d4a3c6d014241ea57b799f0f15a2df135887f14cad528ad5e82276f2395ccf4ac56860d789cc40875293f678a8d789ae4171bb9de265855559d138aab452c06168b09f295318d82c62a88a630b3984158a5321e661514a94a5317a8a94a8b21e26bb21e283153d4e68890f445d26a8a38b988a026342e964ce0a2941b4811d4fecf10167a168707f5290e0fead3d4296029cc159e3320a8095a6389a6c18abda799e1d2bd2a280b3e861315eaec5ea5c4c55a8297acf898e90bd9898b1133d150bd88c166683)
(batch 6 8 11 0x4da9ad5066a9ca513653d54c7052ab112aa12a89a2c9ba1c540c6a7294a982bd488a0a101aac15361015058a0a580d5537053362b330b1355ea264f18982f6fb430ad4dc6e2b31))
(branch 133
(branch 137
(batch 4 6 6 0x109a2a5acf043cc4cfa5a6ccb)
(branch 143
(batch 7 9 14 0x25416282d8c8792a945eae49b111033d3655d864aaa82aeff25a6c26765566224b410ad7ea0b3b1597ecc6a214afd2b42c7679da62952030504452b3155b368a1595297a95052c96b282a025be82a3c247ecc414aad14acb55852aaccf405054db365a73)
(branch 153
(batch 7 7 11 0x23e62bb2ac13e55c9622d713192a2a11166c94495af4755a1c4464a2fc36a23476a86494a5590f116684aa5b313362a4960a9b15aa39110ab88c950709b41d4a4c52d56c545062a1565ec4455c064b674a92d4552535c4b62b3158855c941569b92c44aaa6315668304cd92c1e0a73)
(batch 8 8 16 0xd7458e729105494f619e9b27c1364fc962ab1d9ce73b0438c15e963091415286494b65536120c3a1ed2a5304cfacc9515a1811e4dcb6ff559dc3c21c1624ace55a7e9cccdac843963094c426d722b44acc49b09998b35aa555310256b3315562aad5882e623554c57a829cc55531438889ed315ea0ae39684daac212aca953145a1c23d5a12d569b40caad84a55620da4094acd2c4cb09b98a5445537671094b4dad75584b5518494c84a62b13357a26c96b5d09829cc10ea5478bf23ec61b4a0a622632d88af4c925a9cc15164db8e4b47))))
(branch 115
(branch 137
(batch 7 8 13 0x52c065b0512d3eb1420b3994a4a2b62a24aad080a22a92b6df2d02cd8b1196a4a25aa982ce41334156c54b68324a12533ef71fa2818e0acf9c8989d280a236f20220b018fa234b96847ccead14a56a6280880a831f6296e2a9b1314559256c6c4e652888fe8b)
(batch 8 8 14 0x20b51052a6cab20cb3a3c4466a620e6cd84a7296c5414b32cc62282a7616d4c652aabf498a0a0cf4dcdd3192d4420d3a5e95a15a74b3d317e874a0acf4d9115050559d16122833b4c509213458a90522a80a13414c4405314dd2c0b17ee161280a636396c7c20ca54060a988c53362a94883106cd4543365b3188866a0e4b330fe559164393622aad3143a62a66a0a9b0bb4385699a64c55054dc944453692ae4c71b))
(branch 130
(branch 157
(batch 6 7 10 0x2c6193514550e7ec7d370e356e4a8aa7c14a633f673070c58885b53673163b6aa264936878f8c53d60f33)
(branch 137
(batch 5 8 9 0x1064dd144a50612d2da369b20e734f2a296841cb6733708f1dc8326e8abb)
(batch 8 9 13 0xcf0a77a84dddc33d366d9298b471360fe9ba784dd1c1032540537394b59eb30b31ea4dc24fd948871eaa6d8c9b07380dbe5a0f5a2c242cca126eb2a88f526d0620cf526ca15d8a980cb59f1f071b1462b5c9b888a50e3306c6a8c25079282849bb1c242c4bd26c4193659d8e12565639cc95150b326ec67a9093d49b41a032d678a135c28e67a6e4a8f859c9449506f5a8c25394547a9ae3985451192db577b1cb5573709b9285f8a7c6d1f4da2b010a8b3ca54dc9556628536a3254b40a560c9536cf0cf8f8a8c94a8ab31f2953654aadeb33)))
(branch 136
(batch 8 9 14 0x296a8a8a7ea1e8ac7c929aa24ac926dc639ccc9884a84ab1573334c62a7e84ed2aa5020d723152a748b93894e9e12ad70950f33343d06b929512062d3d733371af65a095969aebd13a5eb2479212a684a8f26ba0c735ecdc2f66f0f1aa5e98b3b92a7c29a8accc4892b394b59a0999ed2acd0afc6c48c559ad5133a3cb423f1b6681073366d1e5aa90953368e095b1b363e5fbf662014e73999ed2a29552cd02449539a6d9a1524ab34a523e66a6d664cd7ed51335faf64a24a4a94e41b35d2ab)
(batch 8 8 14 0x8fa6c0e253136835680e66d38ab5624557e163097aaac0712c55b09285aa5c9d20a556973093a474c3dfa12d22e9eb915b094c4234815cba417a5294d7221ead41838ab4b9204a54da1e2a1cc19256bf4e70915a22a84ab4e73b3a49b0ad26e36137098f89b87a1e4a15b0709b5091a5688d2ecad5889b43c54a28ad0ad7eac612a5a5b1f7a8d506d529020a129aee871521287c9440852a8483a182b5065da3481a8bd626cf))))))
(branch 133
(branch 113
(batch 7 8 13 0x11304593e6d52ac405952a8e6255e261731321d62972f409541cdf2558c1496a6211331a38a39ee4e4c52612f1d44d27049a1cdb3158afc294669ae52d043b91e4aac64b0f24e09bc3d552d49e268ea864163e26cb90fd4757289a94c52b44555ac92fc0f6b95f893afe26bd98bc408726d2ea596a4e89815d2e98cb493c75054959301)
(branch 137
(branch 127
(batch 7 8 16 0xf10c3ab5e273c54296a5569aa5e9c265bf413973a94975c88b0113315ea5dfa88a4dae24ca3658b914b2d88e07f19d4a62b8542bb324021a1c9552932f1989826792e39e2aad0ce43c05372d16f4d9316b84c5ae4d98b2d09b98bc6971d)
(branch 120
(batch 7 7 13 0x25ab94c4bf02b593073790e4c5270bd7e8bd2963ab941c41cde6497a15d4a2950ead3ba8c5e87e97b31050cc65b275f8ee931fa9ca3a8a8c59682a526fd4b51d98806dacab50f1524d62cb2022c3154065a25e520c52b4b72d043cb696a2cc63e2fe0e9b05eafcad4e6aa15ad527256af6628b)
(batch 8 7 15 0x4d89b9ca5a45b1428e4e2b6724e60a02865352d5d314db165b0118aa8a72146c91ae1529326d934b2fe4a0bd2593608b70a4c6fbbd2e62283052dab0804994c5752b860262a5ed32d08b838414a15e67377037b5d2707a5c96ae26c4d870a6e6251d2c1374b98afc2265a988a5b85574d996978f8a50a1298679bd1e1c33133e972d13982896d2dae9326267a8ccb06bcc54549946126658e12f5133196afe4efd)))
(branch 131
(batch 7 8 14 0x494fd03f54acb9298a80c152649546789bc306624163a14656bc4d726ccb2e6520a2bc546578fa5c49e029285052593c14052de60b2593b5ca61e27faf4b95184fbb4fd2b462a03053c5374b020257119ec2629db35926f5186a9daf14551b3f53618a5ea4435e4e98bf46bbb47ec740de99b5d62282e17e9224dc94282e17ec0526bf)
(branch 143
(batch 8 8 13 0x14a70a1cb76297e9b1fa80b5c789ce41412aa596b9c87add360cf879ce96a55051317ea0a9699a9b19aab8092d414494136952265b3155bb5ae04abb5015295b2d4142aa9584876cc5e26682952b254060a3b4b112b05404cd13176a3a80a94ad96aad967307b5f94207398cb5094b893cb44b57a6acc5e239d0914b2a2a5b9cab136bf7e8569fae784cc4be856b9cab1563dafe6267c9c829055c64ea084c94a92d0452936c99889ba68c94759f2d808224ad43aac4c52d1094b6625776a5d96a3)
(branch 128
(batch 7 8 15 0x9549d56a5a5a4952d64bf5050529132516744c9c295564b99b2d709e282b2c92a5a01b662e17ec9426cc9989c2668e16bcb44d9af1da3870cb406d70bf4cd27526658f61fa66a4c385fa7b5182149570bf4ad3355731126c193afca0a9a7f99a19287b84cf09b2252d659aeab0ad518a5384315fa368ab384cf4ad6536e792a3625a972ac02b4ea52dd65a974da8e3b43)
(batch 8 9 16 0x952fc4d82e6cd39a55565fbb4225565c9faa597f1d11da5bfc057498e6952b5565f8b3aac4b57e17f2db9a4d4b7ec9c0e149a961e29424d4aab326c212aab56887956a51ed360589572d09d2c5272736cc57e0abaccb45ed042fc9555c9d4b10e2b5564140ae33995560659cb861e9549a96a57e82952a792240a125663414568ebf08955cb414d4a15a4ad9d5623a935fac408f39dce8e93835c6736a8557050790ce66a626bd1d1b127274a80ae7919d4a955680e633a054a6b852a05314d8b3a95129596807d58b8526335572726d7e4cc258de9c86f0de1bd266d4cd2aa53060aed659cf25))))))
(branch 141
(branch 115
(batch 5 7 9 0x1453fc4d95618a31536bb2ae0b1f02b5418ab14e94d850ce49ca6c2835b9cb160b130ab8fa26bf)
(branch 127
(batch 8 7 15 0x21ee94dd3c0a152cb50580a62d7105749ea10f80a629b56d436b8299ae4dc160ec306694a938093914f072b60505393b8cf5f52d541f6726f2860e202a5a7a4e0acb07ace63a45422c9329dd241ca52a4de56d07384a92ed4214274a3537393145fea28acee0a10f6baec9317649996116d7a8ddc2852682849b2cd7a8b04cf143150a967880a958a0c17a9d351062a4d4a67c061e0931fd4b01202cf50819f012da862a9b969159899313)
(branch 122
(branch 130
(branch 85
(batch 7 7 13 0xcd93ce46b966294b3059c9eaa6d9ca675b053cccb3ad83d8deb315996d6e8e2b6b335e4f250a5659ae10248ce52903da749129672e109293e8f270ce95598cb386661674753d3c1224e9ec7f59896acd4a167590509224dd1d6729534ada9b2d36829a1c204a58095940458e9b2570a6e671f)
(batch 8 7 16 0x294b0a728fa54a740454489cbc5fd1c2fc771beb656e4a89c9c48a3a629527087d386734f5984bd4f8e8959684ab8497c4d7e37acc3b51d3ca9c4da858214765c9497c4c4e59692a02475392da1f4f5284e64a4e59647d7c44e730f2525463abf16632d626f83a4c13ab160856e5e1768d316dacb15b44d1f96a729b52a1c41c92a0e41d2679162529526f65a7c2756604952d23c04da9b2354a4b56209380acd5226c2ce9e83a72934cc4790f1f1362029359d6d420b3a7a26adce52d09cd3d675f056d526f49c1c10f1f4dccd2ac3))
(batch 7 7 13 0x53cb356c2ce521159cd3d1f4bd0170c4cab0e1ad82ce9ead8adb86b2a8bb513076aceb72f9680e18fd653659aad519293941c2cdd34f15755049ceea29cc4c5fea2272a8a4e2624cab74d0e3b0f080d3d26a1a264d90794889a02b397844d368711d87aac2ec89c3e76a38ab226b18ea4dc2bf))
(branch 118
(batch 7 8 11 0x4add55b1f11f4c4954dba41674374c3c25662c904b533679829b55996060d3d3659b0c619362456609555b84dad71c20c637a7c57d264f8de9552982cb92c141414dc95862829f30c4ecc335d66659bc2c4a92cc9b61ba60a09b54c959307)
(batch 7 10 17 0x205114daac26d0f2363acf2f42751d5584dd3d61619152cc0ee479426d2ce4ea7b0cbd0a196a5e0438fa5ba7937395152f54aa20df3993b3e262731315659a834f1024754f33d5f4ea6cc519e12d2f52773a8ab72724e06714d26b32ae9e6b84251d4eaad374792828a9b89b3cbd32c4d9aeab04b51a9b55b0e3e07b93823673134db3c095a0a728d37b0c12b3927ca937af60f05)))))
(branch 137
(branch 127
(branch 152
(batch 7 8 13 0x3c409bb7ab4a5aa2bd78c74659360bd474adb78e1c3bc4e745c5411d569978752d1635d1da8bf40aebd2b5062a251ae4c524ca89c27eac256a2e969d88e96ccf14a7081fd4b715b44058ae1b7862b851da8d2c384d59c9933b4d81fa5b4de1c529c218db6d5c20d857ece6de1ae2da9567586a34b5d83f5623f54a294de438e149a85972d)
(branch 150
(batch 8 8 15 0x1d36f28c50a0c9310635cfe35c23af55b6a377a5a2d3b10115540696e73f92618a56880b9c972b4a1529fc93b491d4048ea1e80a4c4b9276f60874838542f53a6df3909ca851d7a9d35105c95a43418b6273555de9701678e15845c850b85eb3917262d04142f59ca833b8aa6c7aa02101a7c3d8ab39422734bbb8e91ea809d287070bd5427f678b916770bd453e82c58a8a1315390f5508a115174a0256d9d61a5b3d061fa82cec202a89127f29dddaebb1875fd760404da93455c2a1414829beeecb)
(batch 7 8 11 0x11acf2a30515126d43b8bc41624dc15faa19e260ba48a826d5274c14fd5545d82570e8b3053665c547ea0a6b8bdc15153f53605394d170f5dd6e721054d976e90a582b2c475365db1420b013a5365d996a911630f013053665c568b2f)))
(branch 115
(batch 8 8 14 0x16682c3c2ccc59692d56c042fc7098a139629f4b616d4ab382cec19252ab64a0d2ad23e97acccf09cab65e98c540dae12b54a4a824ca59bc441b479528a54996e40b849962cb60210196b3cc525abf296a28409270f0194ee937498a0a29333ce53a06749b1447e970108162849b14b70f96acc8aa7219c5b9692d8f8a89332d14196833d064b0f45419ca9498ff3962a960a9b09b9da4a97a72127150ee4dba4c509b62887a72c549ace0a2730509556c555b08acbd5b311c2126b3136a58283fa6d8a09b4c94b4156cb6028b)
(branch 103
(batch 8 8 16 0xb92b4b3272f515541a5b2940411d47ba4a120d460a596a72f53a4a928567051660e159cb50f7acec43c96a1ef51398780a196a72a52de1e6d7acbdc22728a81025b9ba0e5af5949313a4545fa16e1c29d46ce446d45eb0f4063a40592151101545c32d9bbd4e912f475d27aa02202e93d65b450c129dea2a412e8154a74c174ce60a9b05d54a49ee3297a874aa24e452d45eb1d4bc4b4ef014a61e648f53a47a9d31f09b749ea93d14050a3c8374cb64f3909b74cbe0abb)
(branch 91
(batch 8 7 14 0xdea302e4ca70a5dfa7a8de142f587acc1299ba95660d53150f7894f4052e7aacd264bc94c3eb68b1124c814b1d44bc5c6005d299b652834894af156841bd542bb04e52d50907297a9fa12f47e1e41bf456e5a4e52d9783acb49d19c96893339b5424b506f5010e5a77509924bc05c20529132d62a3ef1326222b42948d5c95a74a1e64831c7d2e4c5c2fd0315323acb4866081954a56bc66e0ea31c7d2f010ad9b85d91d4a8f91f598e187bd63a9b)
(branch 157
(batch 8 9 14 0x20e5498a4dc1453d37708c529e9bacc3a63b1502ce5b392dd6c4e4de1be3b07828cb35c35dc2a13152e1d2b326c504a159b54e187992fd1621f49ba0e4bb84c56586ba6efd1fa12a92bf5c26ac1d1d5986aca5250e162cb44c5c31d5f84b4cec52a416c674dcbf62a0ed5324838c5978bb1fa95364c57af1037ace5a43d1da8853c3cbf08eace1e9b8fc9ccbdaa1f42b8609765796afd0752d3711d2fc7e2bc3dc2f50ad9e29b2fdea7e838dfad7314f532c9b0c94db0462a5c7e84b5e2a0aed554e58a74c560a3c4fd4c62287)
(branch 97
(branch 93
(batch 7 7 11 0x415ae4d9425c81bdae4dc14b97e84dbf52d03fb8c9b96c151d8082849b96a73051724dc75eaa5050bd65282941939053c65e23b394a52f8784154b013a4286a52c63a50bd65b15094a94bd7888ea6d9331)
(branch 77
(batch 7 6 13 0x29441c8aa0f395094af53250f3a4272f53a6520e180c7d4f1eb0f968a910f59a4c256829c942a53264a272e39bc143a60a789013a480d2e5a10159cb5317ec4409770cb4f117ba2c16023d424cb64b897adcb4809ea74c14f19c811c5b52c15920f59c9c70587cbc13752bc6028793725d0f718f10651e54afd22a8d5c854bf4cd74813982a94b23f13778cbdeb1d)
(batch 8 8 13 0xf525c25d52830f18e92d475fa3f50182a1e1071f7aacc96898bf6969b86bbf50f544709fb390e35bd5ba7cb537828a50835094af535cb938ce90c1749ea59a0f059483c5aa8292d70c0482859bd5c220a7738cf156dfb393240e1adce60a25dfad71fa719eb0f978e32cd070e37ecc48913752853d4b2d4bdfa829c30104cacce37eba41433297aa578825ca5a7bc50f7ea0eb90b12948f878de9b906598708feb3a5bd63a8b)))
(batch 8 9 13 0x38cbf03f4c5ada94bf71c14d53846b91f7092ecb02b62af1098aa5c2fd4157e202fd2b43f5e25fcc505070afcc9415fb5b3baec829e22ed7e1315fbf425e5a5fc04555fa7ace4294bb21c3dc21fabf09ca960ae364a6c2cc977484e4bb4aba62a05b4a8fae9ad9ea314bf4b42fcb34558a22abf2ce0228a8eaaabf98bf4183054b67287bd5aa22b0523a3e84dc760298bc45fbf59210fada626bbf4f11056baed7a93)))))))
(branch 113
(branch 143
(batch 6 6 10 0x58c3dfa74b0c0a52e56efd7899287c44534f64d84ba54830a2bf69e9b0a92852a41a2abb6189521d153267621d9705)
(batch 8 9 15 0x24e99b342e57a61a4af108acdd371d1254753607e9f4c566ce47498b1d4553e1523a52540536c3998539ec6286bbf64a0defd8ed8d1503f4df3992a8a88aa28aa664da7e77051860254f6a9668cd61c065a9383db34c32f64a2b611ea52a25daa4c519a9b4f80f6a52cd2a9b2ed8725125406b60c523c9b52c94f54f823cf725618f52949f26cc39bcb60a0c59ba4a8b26c4d89b0fd589367d929064487e9ec8b5cb0c828fd26e4a748f5a1a0e0e95ebf4c5062a960a9b9ba7e3a314e918a4dab72509b929257eb0e5227254c1417a82d4716a6c94a8d0c6b9863f5054dcdc2032d545396bd6e5f0f))
(branch 97
(batch 7 8 11 0x11d052c9752c063a0e98ea2a82c069e9b56c09b76c95ae0ab4180ce7952c9536d7019d4b05334954dcddeb0f07720e0a1362829b544b18ebd419ee14d90e47c161f1f088c3d72107052e6b623e92c142a60a8aa5cc90a8a7305455eb37088a4a7b76812a3cd453952c960a66c3d3707)
(batch 8 9 17 0x20c4b6029b00633ca6e02a54c63ad72035b25a33d1d53c3b69e33ca5adbd41daa978b5e4a222829c3250add34ad92d446b9fe709ea82cb43d4e15fc56030f20a14152c151d33dea0737ac1414af582a4b4d1eacf1eb1da88cf04a95252a1c9b7ac165a12598a2a3865a14d4b0112d5fc15cf1f115495da07d76c94c540441bd60a07d37c146300daa1255c2fd1e2ed0fd0d752bb60a6f2fe4a3841faa1aac15372fe2a0bf92bb4c5888304fab109b1f66224aaa9f64eed129545397a98b058ea4e760a324e5b2720e88a62176588de24ca32c60ef14162b3b7fa3ecb))))))))
(branch 125
(branch 146
(branch 133
(batch 8 7 13 0x39ac6ab111aaabc424834398215e84d159e21e620a29cd128701da1d061d243d152d399dd4abb02feeee10bf88b5e6635c2950e6bc2686296d758e830f01aea5c455e98ccd064594552c4a6ea28aaf38531aaccd2707111969fa84847a4c8398844972569cc266e998822ca6b9116e3528a5568e14c50944a1c5065a98b5d560ad60c24d710529a946bcc57610eab1ec2c67b22e62e30a5a5b312250e6ba4d7f47)
(branch 126
(batch 7 7 12 0x266a5c1c4ce0e9f2b6ab0bb2fd0e989672f0b322c83d54c99da8e116a5c1e82e7042557472ecda4dd1f5982fd2641c1c176652ad5aa516383acdc2038ab50e58da4c967ca484840a6e4dd8aa3c26c2224b30cf2ce6e97c2433d0f1351ea26ba0e41e8305)
(branch 84
(batch 7 7 13 0x23628e8914eeb19313a882fdd74727ca3cb6830514729d16578bf2bc3ae1e8b1c644aec83438e30e35794e5c9af331c70f4f8eb224388cacd244a510799abc0cb7599aa2d7498a2abc27c7ba3cc44393e5c811377a3a1d8aa596843c6752a3c35e66759c42950e4593eb90b3ccd1f43a2557112a217244a1e665f897c3d1606544ccd5e04f9f46552b5cbf2265ae1)
(branch 98
(batch 8 8 14 0x910a72ce5f0927c0af29d3775853a2c9127caf9d8baa2c8389d062ae728e0d74997659cbd1f51e12968a71ce53c4c49b5c9f0935995e2cd3f09a882ce8eeb35c3ae8f2da0c141e53b4993e0bb75a1cb397b841f4895794e1aee304394c77529cd3e212a72bcf61dc1dce69f29c1ccfa38912af2752614e8735c296ee1664497952c24d79b852c261e9f418671cc9103da450e35d0749abc1ed16a702b9c52243a757f11)
(branch 112
(batch 8 8 14 0x93539564fd1c44cdc295264f9564aa0e0fac91e43d8f2529942ad2a4fcf5072babaa254e1564f9e5723243c87591279a8aacaf5fccc0b34fd1e5e0429c56a32839a2592a70915595ebf99d1413741a7cbb1163ca4dae1134728e932ed665f80b32b9e6c244cdd0f55cb441d3e059398f69f4a839d2f57a2c22c8773aec60a0c9da4d5a2973726e9f03d94a609f5923cca41e53e6490749cec10ea5224e631827c5760b2479144113209f5923c9ec32a25172f5385da2444cdd0f06552857563accde76ad35d5612d9dab40952ba0c9f9ba0f63025a3c6726e9341ce727cf22265b4709f75cbd6709)
(batch 4 6 7 0xacaa3478dc145fc550f))))))
(branch 138
(branch 152
(batch 5 9 10 0x53bfc4b8bfa38bb89a0f0b5640674892aab2cec61728b2768f985a3d8eb289bf53d)
(branch 158
(batch 7 8 13 0xaf2cb352b112774126e1229327c9bd851ba0841b8c27e6e8dc24538a7528649cd5f3b8883982ecdd0621d7617643cbb324e641ccd4f1104fa0c939b83c9cc8353d85fe14eeb2bca51171b73b1451e8343)
(batch 8 9 14 0x28689ca42965289c2cff252859fe2872942c4bbfe2761022cf3297e80a68b67ca6862c7294b49741d478589da6f113fc2c5167fd0c21e76fd087b389dc465a12e2c288e1ece57d3e530baaae40af1ccbf99a36e7a09fe0ff4ed2a5fcb44f9ff378884993e912942be6e2c6baa46768982853d5e7114e2767129c9157afc488e288c142bcb3a795b13222b994896a671139c5995e23e8396849acc1cd3f093fe6e53c1499afec250439d1157afc73d6475c16f2c5)))
(branch 150
(branch 133
(batch 7 8 11 0x89a3eaf141568f15057688a949f0a0c261e106972963e88ae42ee8b52cbb8982958abb8fd84056ca54b1f51de228ebf0a54a9074b2ce5de8ea5ae51388d5419a7183da1cd725c8b5fd1d13888a5a0d131cc89aee3f31)
(branch 136
(branch 152
(batch 5 6 8 0x1474dcd7266bb8d77f8b92fe8e898a5d1cab27e6ee116d6168e6b84aaacd79ba26fd)
(batch 8 8 12 0x1af1320c710354f3374f8355264fcdd0622641a95ae5fb8413e972c912951063e8ea1fe75c154525513a8966e90974192a12e8322c209ce6e2b61cc8949cbc4992a718e29f06bd3d374fa26835787b08949abd7e10eaf27c4388719d063b93ea55d84fd1c53e8e24c9fadcbc2568f0f4ec12e89849c25787d294578e612a731f52f09112e14fcdc5dc4d66c500e32ca553eb3628314e64183168e9f2ad6627d4b4fb681eec559ab652cdc4ccf74f855a1c2adeeada2c9752b5ec22ac8700e6954ba7c97b85662ac9f2fdd74729b6f05fa1cab27cb258d6eaab9))
(batch 7 8 13 0x1470ff5d84ba4d7e59c4d1f09f1513852ed533d720934bab6aa7486baa32f899cefd0b15857274a622951311352843a9421d4a49c4ec2ad708ad11356b84e73fe8611349a5e10ead529fe4fac2e162c24127136b95238860d0460d44714a8bb51c15e892a5771f0a943c4dd209357b5c7fa3e1514494a8789ac2bb1fe52a7d8b05)))
(branch 152
(batch 7 8 12 0x236708a39eca724ca3aac51e5e8db868a85c4444d4e59824d0f0b46c29c8745c4d5a1c3330e34383aaac835c9474cd1f46dc285d16222acad84b545c883a95d2a590b2fca594b425ce97acc2fb6373839d1e16ab1061d28325612bb8f812a6725c87559665fc7c12e4fae487aa9766bcbe221ae5dcbccf42e26fd)
(branch 148
(branch 158
(batch 6 8 12 0x24c8dc15134450f4242eca77589344dc2226539af1b2274b09924566192a752a0f458885994f4735e0a1076106b9e5260b2a52b50743b840499654e3bb2483528a74b858d230559c4612c5)
(batch 8 8 13 0x9314a33ca585bf51b44c25c4ba2c8770d5414b0b205fa38843dfaa59da2675ba47584b966bf0f159c4c1d64ba1c17f072cce28b78d568a20c24c7b57c1c10f0b41a9425f1142d5e97097c455e84acdfa14e83abcb312e52b5d133ac578af24cb314749a2d225397614f615b5af1b099b68b326e41d85230982b14156910975594e59c468a212a7a0c3298aaf43cd711142d16bf147194ad47d0f4b887b851152aac2accf87acdfab9))
(branch 143
(batch 7 8 11 0x5555659ced3704250659b14bb82d042f2b6d465e859c2a0883aaa21d8b3b4bce9888445415299e60aee0b45044982bb326a2544c99d821d77518984197687048a55662a295a6aae220c94ab850517659b16133d)
(batch 7 11 14 0x5c9d34503192777539ee879ae43cd762cf42eec59e8ff748a7a8c145462606b86b9d69162e36375114e24ceb6b966569768786b94e62d444f97659b8637093c67a5b40972cedac5a3d3c25dd6b494e12e5994ec53acb9a3d542954e0d75895e4fbac425aec11d6e14a9095148797631b096bd446b94ea91764fb85120f29f5986b9ec930a72ece627d663fd27750b32ec89c6a1f511af3362cf6232f)))))))
(branch 137
(branch 93
(branch 120
(batch 6 7 12 0x75a228714a71896bad313bba409e9762a75c150e12d3ca94e30a596a9e9ca7a2167fa9662b741b142624c5fe9490c3165a948c58a8ff98a3eb7418a54c4eead0878f6c58a875ca4e95b9fe98a9cb3)
(batch 8 10 14 0xd709ecbc2de5a4be7a94bb61f09166758eb858b30feeb4a91207f21c6f40b5ca762820cc523d0e2829ca1e4e14b3924e4e52741c2ec2650a94388e6b94e21c3790ea91270b47a24296ee758eb5499e102eb33e167774821ca797d6c3b8a93146f2a27743badc70515a2a2a0c94c53a63a9da5e03b93947a059ee9106c5106d704bd027737acc7496612f37a94b36b99e294b0a83090eeaf938295c66b91e6f050442e93150271a0d0e8982847d0423d0e8929592fd10510574c767206bc161f394465e1065bb3c4f43f91f4b1bc83bbb5ce3106a8b165a2de2a08f2248396b5ce310e22a96a1dc653b2662ff))
(branch 133
(branch 95
(batch 7 9 13 0x125125a5c1c4a68aeb4b51f04465aeb41eaab095507baabae821d7455064b27038a4d4594a821e3295069e04192787aa98a92d064e5865b1502de5a7b51813a937ed2d4583830f553d96efd0d74e86b994892c4ad7e89693b5578a4c5bbac418f607d3de1eaa20cf13f4eea393809d19527557ed2caad151731)
(branch 113
(batch 6 7 11 0x2d9154a539273055052d43a0c41a2c21c7752878a5a5725a7b05551f98a9507455e28741a8c4c44e52d78c9c7882668315218ed06b7)
(batch 8 9 16 0x529dc83815e0e82a4b3951a0c41d0610793883c15259ca0c4e60f1d25d468f12d5b9164b94b0ca177b0cb41de5b391394c4ef1d52a2a8341c5865a75808675529dd259cb9c55440aaa834747e9751ae416b4b5b916057a5a0e3bc9483c15264bb5c3d96e3248335ceb41c41a5cf1096a5cf141add261e23c56e93a0c4e4c947c1c9751b144752d4b878a5a8335c6b83adae57649e2af498e722a1e25741c1c8704594a8e95d062d92e262ed145545db2573892a625764815de2a50ba97969dd46ad)))
(branch 117
(batch 7 9 15 0x53b14ada0c545b9d31d4e45f82154e4e922b7948b78ecf47180df5162b5d2610ec551821b24d70116a9649aee31fe7a7b5f848b147735d6614e25ca71bd66c573824e1ea767c140915b9173d3a4c51294f56e73ace1e18a932cc9e992b76b93139c16f3d4961e649cf2f3855b09029e62c58a8c592915495465985994f25828a2916bf2e4b329e5307)
(branch 141
(batch 7 8 11 0x829ce8f0f19ca3a08f9ec1e1eb9021b9d0e052a460ae713173bfd1ec5025916e74760a879eebf1ee82893c1441e1eed21eff4786f0a8cf5da83c3cf74597ed723a5050f35d271be0a07b1fc6f6b9d2b57691d7b89ec757e16d556535f1bc21e93839ee8eb0c96a3a4f51d87adde2b3)
(branch 69
(branch 127
(batch 6 8 12 0x4f482a0e414f12dca58de58c1cc174ce4889395853d5c8d7609c72d0539af0543e732f12d4e50f5c9c71511d05b8ae833fae45c95a41c1c8ea9de23f423a9ca94ee4ba0ef139d86649c731)
(branch 123
(batch 6 8 10 0x1aee90b739ddaad1116b85fb5cb739c73ab56664cb4167a5cb5373c4a597e96add665154b83c748899273a775b)
(branch 126
(batch 7 7 11 0x5bc3d0517749ba50705e58b418acdc0de4b95a74acd273b1ae5b8d72b52616f0fa894bbb8b7adcb46ba1e5b9072dcbf8e9929d90735c35d6671ab683b0e0b2523aad852daf571114766eb75f82dd5a5cbb51d78cc44e4de43d665f8d702ce0b51385af0fad8ad1aeaaafe632f)
(batch 8 8 13 0x474386aa18729879ce032accb99e9d30f1ce5bab61264bb4044a95aec396a5e0296a2d761c3e4a083a9d66c5139628599c65292a0c11e8962a45ce30c9c91ad712629c1be0e939cc7462c3dd210741ce50f71c149b9ce12ec50b32958ae79c88739d22648a78e862ab6bf29e5e14f1512f3162ac316e17f3b16f3d0939ece58a748569fcb78eace1e1ce59d151501bce2c39e86fa2849a44ad8ab1487ba60e5154b4e662f1))))
(branch 61
(branch 120
(batch 7 7 16 0x3862b2f47c5064e9e9278291f41e7697a5a2dc12948afce232906a329d076487b96e4bd6c579470729e72c512f446aa8e88ab0e1e4e60eb910f82a3ae911da8a1e9d894a74a309d5cc7488a3a6297e915bacc70859adc772fe3a4be722969ccee0f31)
(batch 8 8 15 0x92c3ea29390f49e0ebf24a98a4e167254c507a5b5c25cb38797eb90a0d2d667189c9ae51b8c10265b082de6f4ece60eb38299216f4152d7e4bc476730f4ecaa8386735587a3a6b9672d5c88ed052f24e35c9756e72a589735e770515b4757e4e52e6bcb4c9628146658eae4d71114769616f1d35e5a2dea297afe62fd0a2c164e27697a4f05023e0b2761a0f4b6b8938544c1ad89d41d9f2741a5f059c93114196a728399e978c19dc163a052d6e0a23b0735c777e8932756eb387ba419293d054b8882ce96a8cf4e98e862c7672948e33a51d071b26228e966c50bf59b5e5af7))
(batch 8 9 14 0x314544b9314a77fcc43f55acf0876287fb152e7499e20c1fe626792d4b91d7bae4eec32fc0e994c9e0a0e724d8b05062a5e5af79c83b5eee7568fd13d5f9e267bde3a24aed053c15cec549c0919c9dd9efd87acc15a7e9e3313dc2b68a7b862c1672212ed989fa08f64bf4e7928fd3de3b071e25c9c65f9ce96a123c4fd39d5b1551909078b152e5fa4c44844c3c2fc978394e25cbf3c56f4b4982460a84c7ca77398c11f0541c860fd44c7d6e6f5981ff2d4252e7194e4dce78a87ea1eb6679eea321e3a42458ae7828e71cf0f7882b457a5d5143d27377eaccb73b)))))))
(branch 113
(branch 133
(batch 8 8 13 0x559733914aa28fd416ae5fca49ca4e13974a832741c1c1af0f28e5fa4f412c5fa35ceb2a3770ebabced071d63ac3ad5641d84b19c9073ae834782c94aba8e0b0b5e0aa57ea4f2d078add0508ec9e8296a8d068787b5f803dc452d44906b9a6bf4f155c7c088a0d472d7f9fa7492709f5c9132d5594749c5b85bae46b8b920c895bba64e083b8c9c8ba3d5420d720ba5b90e6bd9d132d5f81223ca950e8310e20d3ead23e93a3ae928e515154890e49d06bf01e64eb71065356f6351c9fb39d207f20eceb716f478eae5e331)
(branch 127
(batch 7 9 13 0x62cddd65dcb42a28b3161e12b0f75846a565a139545175b4b66e93a0f1112d4e66e4de7a8382870f53a6ee92b4c575887c455114ea8bad771d0c95697226ec510f62887a5abb22d39afcf623150979467d8a862cbd2d25aa349c29d764588351c559331)
(branch 130
(branch 143
(batch 5 8 9 0xee41aec255aeab0f7619ae1af2555976b30c362c5420e669ec1c4de2a28e0f3b)
(batch 8 8 14 0xa523a295374765ec509f35eda35c29d3eeb8e818b479694eeb35c095a8e0427c9588911a8db5d72f0499564f94eeb295d31d9e8b335cc30272a5459bc67628071104de6762acca8a9d26eb05994ad73add2ab9bc3c13e6f2bca36290f21e1bd0f0671bd163bcdd8607143a8caf1be76c5948a709f75d0c0389bd26c57586f30c2e26f62bae733718a9c9d229c6f4dd273b8ec1c6b86691d24440923416bacc35eb610e6ba2c79bb81658655b5c208ca2ca1ea2a57e91d116a8aa4274a54381f4deb32952616693a0b154375853c3c081529be7261b153304fcdd16998afb0e6f27d339dbf60f25))
(batch 8 9 15 0x1373c4558832ade2988ab9bc452d007b2ca9d7262cf5378a8223159e927aa94ab924ee98e81ee225451155ccd2d4a42ce3a6b835e220794496636c46aab955cdce90a0c9ed3257ec3c11d5caac7ba081ed575f1564a8ab78c7c18aa5ad9e32f023d56a5adcb67a07f294b35c9d2ab0c3ada2e6ef703dcf44953eeb23a9391612593b0c9f75c3e2227a94a230f15a4ab24a0cde2a12945b0dfa15f290a3438c56187b4fc55e307))))
(branch 131
(branch 133
(branch 81
(batch 7 8 15 0xc52e4aaafca2c7c3a5454e541415065faab2717e272e94187bd05731d1ce24ea2a0d7e0aebf6281165741bc4bf39d5a39d732912a5c8ed02ba95551729d22dfa10eb98abc48ea2ac94194b4552e107154a5ce0ea389064b0b98aa968b5fcc4028d04e1bab9d4b4781451f394c5415ca0a09147b258a1c25311e4093b283454c54b25b9c7b15d7f25)
(batch 7 7 14 0x11125caf1d92945516bf27c23e4a1054ec94e91059293974abd060e1aac5422345ada83272831d0d72bdd2315553a4af0d74ed4543a2ce3291060ae3f5af6346c9d1e2911277ea2a871d87eab51d35d173115a4e95e036d055e8f28298a75fb255f88eba5311c2439ae57afd2e93))
(branch 141
(batch 8 8 15 0x6ba7ca72fc829ce4f94e5fa2c20ac557d4e931391bc95829e2273056297223c8aa0a416722730592b1421e4a9eae5ce3b5056b8494f28f078a0a8723c9f29b1447b5e1e21f3d05661e719ea8aa088b1ec6f4ac14629731508f22c9394cc4049a458b4182c941265350e52988a1a2d7222e4b1d5fb0c294c39c8499d29e99cad94a6227a74c7414149bad8a14a49a1f2949dd209362d064b0509362a7a13d759870f2b65298bc427d3d8ab84f213982a3a949c5273844aa9731127255a8f1414e9378116f194a3ac53a48ecc4950e1a3c9428ac3474e194a4e15a618f1489c3299e8e1476624152a92a4d7eb3)
(branch 117
(branch 146
(batch 7 8 13 0x26214a56a2cb329e82e74740934eacca74e6830505795a9327d92538af29d09738a751d6627c935a82455e51b0c28c8ba3992e75fb8424ca36486326687b0d7e2667d3153982aa429ca34f97e6186b94e9328eb621f154156727)
(batch 8 8 15 0x12e5fae4414a749986c5073a9cbf70873a9c538f139d665c97ee19da6e12e5fa6f473268731024e6ead94f050c324cb348829b0c9312e49acca778a133d1865190f539619b824e7755324e3156280c553a4e1f057488a8629673d879cec35cca40b387992939da8ea188796a9f15f828629c25387a62935381d2bf315874729c139829fce159a4e6f1d15b6197e5387fa9d5b518c529ce935d262730503cd54829d33749ca4263114f8255e35543d2624c6f82c556727))
(batch 5 9 9 0x2fd551115f9e282a0c0dec5829e20de5fc15293c4e9aad6d0f))))
(branch 143
(branch 133
(batch 7 9 13 0x43bc416152a1e634b10705106d71051094a94b0f14552b9ce62a30f252a2aa305504f1052b9d4b7e96b3141ba4529ce096a1d06a578ab44953139884a97314b5254192512a44a0c737ea0a12a449ccbf15e1130f52dae43a0c43a3c2dc2c74598a9a609128721ea0b5d063b74aac82a5a5fa969880ca871dd06a57892e14b98a4e8347493afc16a78cc50620a78a0c98b9d4a475094b9ddd2a3)
(batch 7 8 14 0x56d7e8782fdfad75580aaa53b849d06a56294f05112a894a127a0aa2a5748529d292d45fa4f51d78c3d773301dd4ae71274a873a94891ec63538cf47ba4d7828e70a50de73ba5765fa1e132e96bc1427b056bbdd86414152892540f7414ac269a82909416b6ed4c435e0a84a22445050a582a3cd754835d1252c1509a193131ba556255052d49ea0af71057bb15671b))
(branch 116
(branch 133
(batch 7 9 12 0x832adda7ed047ea36043d553a8308351ae64e126fda3849d543d9464990609320dae5cd55fb4746e3abf02828352ce63a2ad0520d559491b9888ecc411d78aab454b9d7295fd0c20c2ec9352820576a541c3cb50a5498a0a95315596b4f6b8af22c89049d06af448428f24eb5c4e962fd98a4ca3151a3bad7f25)
(branch 141
(batch 8 8 18 0xff39cbf3c48795641493105bdc3c82aace7ad8ab43c53c14ff21e55aa5ae147759af053dd7e09353c14498c32e622f10af889eebf59cf410f75a4f5b28e30b5b93acc153418eafcadb5e0b2514e0f29f24cab0933393f271dc0e6eb8780f25b39bad3e5d816ce6eb2950e295ce2bd2613d1399ed1ce2eb29556a7071558496a2949c48261b5c28eab7596661926bf82823b0543ce6a77f9ee127a0aa3050a782a34ab39e1343)
(batch 8 8 15 0x4f856d73539ae5fd1d5192a6e1666b95b35cb397c44274ab5fc742ae0a78a9c0a762c16b729222315270378ee9f93acc55afcd782c942dc938e85fd1ca70a533951539ae15639a9cd79e8ee930e6cf82cdc25a92afca712739b3c9f07938acc8e88723aa718d124b51d5f8a3c752d59aae0b43878a1c141393ba8c18b6987a727324e6e93c75feeb016e7375cdd4f7f853d766ba6eff1aef7888d723a7f85a8f3116bcf61f33)))
(branch 146
(batch 8 10 14 0xa89c56693c6c419414b495558932557e11633aac24ea3d45414195705156cd1264f9574b528794b49d0b2cb57e11e459072d10727b3813a4f5fa0c4594e96ab326630b067558a0956b727d9a12d54516535f84994e962ac5d966499570f0a3aaec22ad7f0b039aac930b3499b4599dec21224aaad7e0e29d1cd3f2782856aac5b8730ad85a3a79a1a230f0abb090542e1f1b20b370ad5bcbe12eb12d27417e831cece4b541a3aac25aa090d562ad9a648830c2ab82832a1c0ca8729906ab2dc9fa5a961661966fd)
(batch 6 11 12 0x46c2fcab4a90612b69a3cb414741cb6cf550096d35572785a36957698b09041cb49392b4b3355624e830a5d9c59c7f2741d5415538c768e93a4d7efd10b2ee2242e3aff))))))))))))

end EndpointCertificate

open EndpointCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro r h108 h111 gap h134 h104 h124 h145 h149 h139 h119 h129 h3 h15
  apply closed_to 111 (by decide) [] [134, 104, 124, 145, 149, 139, 119, 129] (by decide)
    (by dsimp only [Bit]; decide +kernel) (by dsimp only [Bit]; decide +kernel)
    root4 r h108 h111 gap _ _ h3 h15
  · intro q hq
    cases hq
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
