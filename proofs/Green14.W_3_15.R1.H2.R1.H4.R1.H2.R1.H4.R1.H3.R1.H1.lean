import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H4.R1.H3.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` blue, the next red cell at `p` and all cells strictly between blue,
has fourteen blue cells `217 - 14d, ..., 217 - d` with `d < 16`.  We add a blue cell `217` and refute the resulting
colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is copied from the merged proof of the
sibling step `Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert; the bridge lemma is
generalized to an arbitrary first red cell `p`, and the certificates below are new.
-/

namespace OMA.W315FirstRed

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
def two15At (M u b d : Nat) : Nat :=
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
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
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
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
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
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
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
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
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
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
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
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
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
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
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
lemma tiles_one_shl218_lt (n : Nat) :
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
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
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
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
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
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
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
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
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
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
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
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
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

lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 ≤ x.val ∧ x.val < p) ∨ x.val = 217 ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = false) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else false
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
        have hct := hap ⟨2, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq217] at hct
        simp [c] at hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 14 * d < 217
      · apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 14 := by omega
        have hct := hap t ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hno
        refine ⟨⟨d, hd16⟩, hd, fun t => ?_⟩
        have ht14 : t.val < 14 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht14)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 14 * d := Nat.mul_lt_mul_of_pos_right ht14 hd
          omega
        have hsub : 217 - (14 - t.val) * d = a + t.val * d := by
          have hmul : (14 - t.val) * d = 14 * d - t.val * d := Nat.sub_mul 14 t.val d
          have htle : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hxp | hxm
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | h217 | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      by_cases h108 : x = 108
      · subst h108; exact hr108
      · exact hmid ⟨x, by omega⟩ (by dsimp only; omega) hhi
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR116 : Nat := 0x2000100800000000000000000000000000
def rootB116 : Nat := 0x20000000000000000000000000ff280000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 116 ∨ x.val ∈ ([107, 133] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 ≤ x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([105, 103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 90
(br 129
(br 106
(br 89
(br 78
(k 7 12 0x15d0458f63fc94d21a63294af49489b28a52ab2bf9283dd642a9bd230f2a59ec047f87f3484ed4d4f4ee37bfd234c9470ff2327aff3d87f0ee3f9c43d8ae378ee9952c842b23fc6f24a3fa6c251a495591e67f8fe57c24f6465150e3211125752138ca54ad1)
(br 87
(k 5 7 0xa521a5e8799ea64378793d81159a6f15d4246c50bcc57142689ed4a7f)
(br 132
(k 5 8 0x1d51ad10f6468cd2b468a34de889fc6697a468894b932bf11a2f4995d91229ad1484eaff)
(br 141
(k 7 10 0x3449ea7289132bb0439333d224929d632ff08b3a932438752649ba1d2eef0754389937843a944390137a657630cff21d2ebf10e4689ed143895d34c443cc043d8ded14d8754044f5fea7c852e0d33d2524de771140479a52d15287fa1c7b2b4a2af5427f)
(k 7 12 0x20c770a54491a4c8892ed366f14d50936465394a511449012bb115da1c4054a10e37aed014c87f19a713bc8693d66c0537750a51a62a15a6f296522b4cd2f51221c712a4a1142a51921edfe7526a5287b7faee4221e872669394c1d4de43c334e2bb1d50f431ee223244867aff142690fea568844a94284772253daf9bc90bbc0d6871be7b0f2fe028b)))))
(br 117
(br 87
(k 5 8 0x136b79295d949dc94a84159aec949babb293db443e868d2468cdcf6136bd14d8c86194b4506b1)
(k 7 11 0xb1465251e492a7492c24494ea1a2f345a1227a92b453a6f0e22469d92a3c13a6fab91eef0b18ca969388b9b8bd1b4549254e9cc88a2e1e24a8ca7413b25466661e49d91a6c92a228b77adc529324da124647724ed14e884ac44dd0ed18f868a44991622b28768a761e2929d424b10f284c443c93a84b451ebb))
(br 138
(br 104
(k 7 12 0x1227b06f3fa944eafc2b6122b55d879deb711e2455221e7b21c439bd3abb12baf83ad3e46094d0d2b3ea1b4d0fa4ed24e214d8c9f4a6a730d17e57cf5060de5bd2c889920ee9d52d7c11e3dd369f239294914a5bccc5bce4438b19d4895b95f52cf5de9b)
(br 69
(k 7 10 0x15ac914ab916e528cd548ad649443bd6e7106f6490f5d8ef23d8626a870838d91e6f5f90509d5fcdc9ba0aef13a5495b0f5b86494a5b9fd5e9109d5f8ad3d94a61a84579452a4a2aaea7cd40d6914255b499b8a2ab499a869dd742ed0a37cf61f11)
(br 84
(k 5 7 0x4251e4bb2c5894a9b236849ee21dde4849bc44fec3246438adaf91b424fe2dc8747a1ebb)
(br 54
(k 6 10 0x2947ba5c2ec7f1d4f29b0f652877a6ccb5b83ba94e264a742ed4a2b52e515494dc442fc3f88357b2cbb4e85faed2e53c7f1475babc10f251c69e8b96ebf2465bbbd36b1)
(k 7 13 0x30caf0de909629b1862471b3dd3612b87a6eb15798c5f87f3debe0ea3d8c723a78a5083588830a5a2aba7190a761e43c1634748d1e2ddde2c61e9d01bd234f87abc1df492bcde9765848d2447a94a1149a7abe97618a3c8d4b11f6f09737a461c4cb2b858a0a0869d3ac8e934f12e3d8fe1e5251c51f5f1925b90d58abca5a6a8d8b116f059588dd3d5f91bbd3677)))))
(br 145
(br 77
(k 7 14 0xbf11225cea8f11213236c94fe484eac308d4795c1d525478bd3f9ec5f8378f87577adc669212a4d11ec6d3a9114051232c8f1feb75d892b0c7b3f9e49e84c97b3d3f9275f89ec85257f8bd77c6c5369220cef9e93d88850a224f5a25254d58da54592bdc2f5424953958a026893d4a4bd0f63bd6f4d90a741d642496225883a9624ec95a24d60309)
(br 93
(k 7 15 0xa52a5222fc90ab4894c9fc8d8f643c6d2f596970da219620712a49d909a258d344eca4589a305378bd344888b9909a2433a86d4c95f2b438a429d1324e9b4515094caf44eb44f68f1214352e4e897274da1634d2655227458912975e9a283)
(k 7 12 0x90a64a1139318f6b11e44cc24809622c6122947b90a74478fe222a9284f2226120bd279ec36a427f4eadc86a423697a2f6124853a15236d3d0937a5c5486b132509cc5e8ad369e456c251e10132ebe435323ac84649224c8e253d9621301484eb4922226475809b432cfe449213aaa4479014487550af52ec3)))
(br 82
(br 166
(k 6 11 0x9d2530d112a1043cee9d15e3b9b6bab4a1a274af8cac445858da64a8cb441167d13426c83a1a1f3d29687ca4fe21f293dc8b5d8cb3bc9910665a442cb441fc571ecda688bb21ecb3b9c53b21)
(br 180
(k 7 9 0x464112cd8ccd4444a13449a235211b6020afae9f563251626882cac4d18c91b1171723622caf8b966021444c8b730c9b289fcbb90cf41c622689213467a08b9cb4511448c326c8b18c871394de3653d3792bce030d)
(br 173
(k 7 10 0x1ae7a4ea44439964d952b109b9fcaf948369fc4da7672d108994939588af15f3968c348d84dd144d97e87ce4da4f44d9134515e87ce5170104d9fd9a2252908b94c3ebb1121a22d9a52d0f9e929136cd2530d0a922e8ba58b787cf4fe525450da2969b6889b45d7468cf53b21)
(k 7 11 0x23694c04949294059a4ec844653766c4446aba444555072166cd49c90146868ca421cdab1ae8af1065b97e4d9fc458eebb66820c9cd4cda19641ce4eeb10db0114b624ee2fc77bec841dd36d14ec94525112969bca6ba07fa5d25559083fc6c68a2c58abe730d))))
(br 75
(br 166
(k 6 7 0x4d47fc34a9163448ea2f53aa128e28ebd4d9492f46d5dac44ea6aa38c32ecad93d478f6750d238a75ff21)
(br 180
(k 7 10 0x82d2535111404891058da4ab136d7488a028d20a152b18c845c9ca3c6e02244b91f6433d1323a8612927522622224b9326021ec6f264751323aaa47ba365798d230d121a3921495fe2866a4d622286fabd)
(k 7 12 0x46d2117e4d8aeca457cd492a1f391599285fc966b098094542622405291326b17e5695e7b9847508364a76426d27a8691b8887590a12a924a5153584a524a54212784cd60211eff9095d4254588af421c5d4d4c9136449be021bc8f1d4898882b68a9e9d4265fe64a76428b)))
(br 68
(k 7 10 0x252831524e5294e894d15351115e9533d47b2c415094044266f11438794251ec3111406aa1098bcd529a591f16ebd1b49eb460a9b1296893916f2922f358092b4a6224043dd7c8348a2c68856477ade57398288b4e465ac63247d271765f96eb1346134d)
(k 6 11 0x26c26c7738a74659769a8bb7fa64568495494eadccb15abb3ba4422cbd4ea843b8831bd3643c4e9326d2f55e0ee9d5d8af43c2bd366d5bac426e38a75760f74249d929bc834d87f0fab12755ed1))))))))
(br 94
(br 71
(br 96
(br 97
(k 4 6 0x14b4b1473fce7372021d49f230ea97)
(k 7 10 0x26e6314e570ea9f0fa15c8098cda12e9bcd4eaa513eff1379a9378489d13a44c1487cc696b720a8ca1a465ea2c5179883ec650507d8ca470d778b10e221c7b36a764a15d1727a98d1ca529eab93d86898d3e4b2324a1b67b0f80a6caf86d3e8808fa4f3184f4384bc9c43d5c9ecdc91831c266f4f9a87b18c809ac38a74a08867e84325e6a755284c49f2343d377f89e9054f535249354f5425b25e8ecb))
(br 145
(br 132
(k 6 11 0x2dc9916e890279053320ceab12569ba842646d4cd75a7a6f01139589a2144bf98c14a2937286724dd4fa0854ecaa6d9cb798bd41d4a2508516889b30c31986970fa7b58a025162325)
(k 7 14 0x75404405219a92ecb2ec9abfc6896250a0290ca45894f4c6a69ea23451321ece23ac34428752258653c855d9e44968249e62888b13451121a1334f92d04595ea53ca7ac64b3116d29f3192c06d250535909014dc7ad1e731b282988a11c6721b4715fa029d1ea5164a1ed76f7))
(br 152
(k 7 12 0x15eb113a21c9baeeea4190f579c49ba1ea5906579e441a6ea384dc3e229916e4d52916e7fa74e21d5291969d3c90f2fc5b9772914b4de6b011fe2ed6e9d4c94b43d01549b454d2946caf1369d3885b986389fc9d4c952a51864dc9b83a9064f099a8851d622a38732d2849d5fe445473fd3254a5c2d8a64dd0f6598645d0f2a68bcd51116f4cd4b87adca592e5fa1eff2194b25c45d113ccde8e89)
(br 82
(br 180
(k 6 10 0x16c9bbdcc30a141868c652149501a5a6e8b0a11c68227aa125671909a20718dd06037d1a24950d4d53d296a79092543429e373da08752262221a92d060363)
(k 7 11 0x6892746e033909b3891243e721949ed8d1b509254f54b4dd3968ca44e6369ed044d54143ea693894d2c5b6374143e7b2113d51eaa5050fae92915e89a2c444a6c64e4448eaa113a939c6820af86ce5a28891913a2759616d0f38a6c51e32f321a92887a8f639ed2e434d))
(br 75
(k 7 12 0x163251099b93720b271fcd48d88da8672848a0a731b808a190d1c92a52495295093d90bfc3e85fac499224a9a28aba8b2584c4442542282afc956217f2714258cde6a48446d2b82a32b1404a1a390d24a44d16222c44cc85117fda493a569a92b88888a1b19a39fe212a11297a857a972584ac6fb4d)
(k 7 10 0x10993d7d4b16288c3c4da32485192aa136f1297ac5c948ea688af589f42be57d049cc145fa969bcd4fa504a0c152948487a6e57c468a1165f91b406969bcd61243d373bc8487d42642ff22e1c57ea5cd42bcfa84c4450a9642450c65119bd1e9a89))))))
(br 78
(br 91
(k 6 10 0x3f42dcccd213cc136a6c0c3314850187aec7f0e244834a25363bc9f759cc4c9120989054e692258213eeb304a9a9aa585f9b4c12e8f554c873138a2c32cfe4f890d14388c331262909b61e26d5e7b)
(br 61
(k 7 10 0x25c4d89b4b93c5386150ceb405214bc3c1926d53852901919b53649c691e4809a249ce2a5599fc239664a87918506119a592d23106a538a7c1ea712c4d141813d073ba3871344809a33d5288326d92af)
(br 67
(k 6 8 0x3d5069f286bf0ff4c87fa9d820c17f9a5428b1120ca30a6506bb0ff14260976861dec18d8ef182ff112a5101abc8ca69b0a14b9019185d203232963e48ca5779fecb)
(br 79
(k 6 10 0x918f2398713facc5998275879232c11e67152841182a53a9311624c8f3091fe91bd442531505d6410f26084b54d2738a964a83075a0d3260860bfce28b)
(k 7 10 0x1d45d15e26d2ec914312152bcd0613d16060d0d1648506ff4b8494e28357852afc8b0692e8e29b32cfe4b0bf419162ccfe1cc9b20c4d921175667fa3859d0c59afdfe182a71829b6483c927388992a6715fa0c87a2c3445324e715988da4e714d9fd4a57)))))
(br 127
(br 96
(k 6 10 0x9b0599d53e32c9b539cc48c9e2d8751194966e87d0d661d5430fb3748d96870e61253a9f5861cc7d4da5c21e57b2a5212e7d1fa4666aa73a9128b)
(br 75
(k 6 10 0x24af74241d5112c6135705f8fb257b925848894594c92a124256645d0cb8a5246529588285064cc652514e928a9419333d909198891917f5514b58df6631b)
(br 89
(k 6 10 0x10909f539cc8b0f23894e2aed11c4a13a8a7125465ee84cdc2627545c3e865fa1c294e215d422335f43ede57d3743c90a63232890f212a123294a12294aed10cd515ee8d8f284c46867f)
(br 82
(k 7 10 0xa70854da7c4f8ae2783cadd768323616d963dd1b15331263115da1c3c9318d91b4d9316185ba3721345319e8c326e227f2324f65214cb71061fc5729e971b9091b236a72dda229cb713653b26221764f8689fc3c952755ba0c3493d3ca9c0aeb741a26628b)
(k 7 11 0xbf20c1fd960a65150d16a70755ba125544a4ff4b8da6c2645ba84fe17e994394e4f818d294f90e3fc6d094d8a727c4d9cc65898a5576485312ed367f28c8c878b730c84aecfe246cb4391b0bb9ac25061234390c98a467f23288a42f74253617e06541a64955bcc51689)))))
(br 134
(br 163
(k 7 11 0x26c328c2bb04f2b921504cd41a9c60adc20290a831b3aa5c0e6419e439906c153879304f743bbc9192e2654a1ec89294b33c93d1673b14a758d852a6c972cdee7f2aaa092e505214054a1d461405662cdee28290accf20854d94493a46eb14b0116e8360a7c4b880a9657598b318c730c666a0de6224b126a5a6830114e3350680cf4f60e641a256eaf)
(br 33
(k 7 11 0xc94443dabc3d52b4aa7c4b94abf0c199a4a2cc8727ca0a5e364f54157e46ef15757c5296f4b9ca8a304d19e93909726cc2a5abe486a76d0ea4492330d16831f28247e023f582305210c13da374111ba0c054a0b3798f75f0f68da5cbf8888d9fc5da1c3d9418da5c133418da7e474f)
(br 189
(k 6 9 0x305de831062dddea717628b11295de87027a64a541afc3d91221c95598bb30c61bdd1b529fc3a91f3bc59906bf8d83091bb4d042fe8b11485ee1ecef60a5c23e831cde65b83ea5cf6af)
(br 20
(k 7 10 0x1fc4c94e22d3e579ec5f94e17f113c8bf4595eeb29e4a9014c8f72bc794facc13e5f9d6d2a29a24d5394f602a5192535354f4308eb458884ccf46580962970359f52e2cc58a0d3e294b729f351d63ed343c90a22cb73ecf54ec1)
(k 6 8 0x831fc22cca30a64195063f8b1404f6950f61fc80a2d4a1ed2e26c404d68b25d827d13e14a7f0f6f74d92e1664bb24a9459d488a46a5859cad21799395063e1d6b710723182888a790a967a79)))))
(br 141
(br 43
(br 95
(k 5 11 0x106890feb307f598345419ea52485315051126288ca4e2809fd361a280a8298a3e9b9fd06a5)
(k 7 14 0x9b294a714b53bbc52d362ec64a969b98841aec56d065a49ec8531406969b528648ba95222a10e29b93da5a95667f0539428b0712da6c428e20ea47d479ec8511406d22a4791c6628352853c80a7b472da969b12753a2c3aa0d82119419cc389fd669f0b32e85298244a2c9b0baa3ace9614ec12249ea32688cd44ace6eaf))
(br 57
(k 7 10 0x7e1fa75a386d0833a8fcba97087539362644c974a39334f4b887599fc4b95526ab343bbc4b8b325cba25ccda3abca78a19e9ea2547d28e88a6aa1b487548421a848499b11405665b49ac24f5608b320c8ba4e9bcd49bc4480b266217f9ed1c4067b272ab37282989524f5411e4fa2132580d3e469f)
(br 50
(k 7 11 0x182ef10e1637d1d47e058c95066314a47e6a8777a5c52897294da419fc3f883162448ea418fd2e2cca514a48d11a7a5d0ebf12e2d91612e459ac64a467f136b13689722d321661e4531c54a7f12e16ca91e54a609d492ac5069f1062ccd626c6094a831629731833512834dc58a5cf6af)
(k 6 8 0x18252a1c404da9704d98d2e1365b26a9743bbc4b8a7a6e9743afc5988b5f8c12cc59a5c8b20925166971828b36a7c5989b31846913371363ea5cf6af))))
(br 148
(br 46
(k 7 11 0x2eca110e9907f41a7c4f92e35898c3d76294fe8b1664f97ef712e4fb040e2a53f962af14e43d2e29c9f3c853c3c7592e9f45898a7d821825992f431ecb7579cc20d6e5383f9071f0f65bc3d3647c41a8499127419669f3c8791369916f1f0d15bc3c1e4a1529d69f4585fa945facdee26c4de2268a2c7b57845a1ea72bc4591941a7c4195e20e3e87a6d8257)
(br 33
(k 7 10 0x7f15e3f92e6598c3f91122299112a525d5e7b1061f883298988c31f45cf69f03aafc98c3d162bc9f418a532cfeb713e579051364b8c14fc8c284eab78f8972bc3493250ade1e7315e5f838afc7b32d4a27ccb649112bc9f2fdee414298f665a944fb244197e51531a5ade3e1eccb0a5cc536c90af3d996a50f64d85f9e4c141880a949b2249545ade1e57)
(k 5 8 0xa51770f23eb7116bf071529fc60a5c4c8f27b9829f0a53d96eaf)))
(br 155
(br 57
(k 7 11 0x29c3ad4e4f2629f20258942444b777911404b127aa14f88925ca712e3da7cc629da3091de1925bc5d01262fd4fb0445853912b33d96eaf08750860a0d3e2465bc7caf1669f53947444b721ea72bd1279)
(k 7 11 0x21c9f1069712e0f69f25e22f713e0bb252ed2f090f6af24a84a221a260c9531b28c19e911153093a835bac9aa7ac117f3180a2c21d82112a2a7a871fe12579314044fb2422662b7445164528248cb79ea120f7314f44395e897a8a54c5fa1d42650e4fc8c4fb245da62b79285fc9484cf62279))
(k 6 10 0x13148c88a428f9de87a5c5b8759131f112ef538eb26291a233d106754f9e42de3e29c53912b787a2c4ad3e1252552e91a7e9e3ac7b48cb78f85bcc45ba851177c244c94e25cb3309622647b2dd12af))))))))
(br 100
(br 78
(br 130
(k 6 10 0x8b0f69b0af26e92eb129a289b0da830b73693e7d2567232c9ba4ac420c9b256b212a6f27e521b48b27e72c12ea2b460966e22b69232cbe93445ab4da5152b31)
(br 126
(k 5 8 0x1ed361eccb90c5457bac2b8de3047b539153acc15ba2c488ad609250ef2975a7c1bc7b8a9d6d1)
(br 138
(k 7 12 0x794a9a222c97afa6c57d4f2534345e422dd2226d620f69b689fc3d82ba9194a2d6e0eeb725d961dca512a2dc7b061a4aaecb3bca4293291d4f6d14dc3c0f68322ecb9093b58832e1f29197173b89b2527b68abc489d620e2e9f)
(k 7 11 0x20c3d87d5ba2c52982465d69f256950af29497658b712980d75d67707b3b8914a8c10c1378f6950f62dc7b759de523acf22023cc53909828b0f67752a6c1bd4a1dcf61bc7b5395ed111626c8b5b8f34a4754b84d9d6460f61ed5ef30f69b0eecb528f31fe22cde4fca5830d))))
(br 134
(br 128
(k 7 10 0x2bd4a8b27c22d4a32d2e2bd667718614ea5305174f14e4b9861dd160f67f1372bbbd661167b2dc59916f357a244c8f61e56e234459d52e3bc3b93e7922c9dc6d4a51d2746d664a53552582494752dca0b36469b)
(br 62
(k 6 9 0x116a71e63ccc24488b2be52196770f68b3aa5c4d89b13e8b2988b2bcf60ea9765a94538779d53616e9b3c84dbbc9f8dc8c16eb14d89126d5e4b8cb0ef48cc69b53916c1)
(br 172
(k 7 10 0x166752e277a25150ea8a9131b166a2ad227e2af7094acc318ae2dccb15226e2af08b25cea2bd1225cb3224c3410ef538f34b93e25c9f7b8a512ba3a9f1557ac43dc8b53850539378753fc6d362955ed1)
(br 40
(k 7 11 0x3b889378a5244953facc2447f59a7c448ea778fe44499ca5454e43ad24f20b66f27c4d4a4cee96919fe36245829b112445213aa36445290eb217b982970fe538a726eaf9fe2a0a7b4c44d1484ea29c9cbbd128b)
(k 7 11 0x22516af16e378a0a6a89295e6294c1948d122a52a2cea9b0f615c57a92909ecfe26c9537acca0891294b3306525260a9f07f4d85b8f69157865abc46cfe9b5289b608459bc388531c4de484d1244f67f598304da3aa94588b13454e8d07b3c91a1eca53f96214a8b1663d9fcea9b09b528a52ccea99129469321eca0c6ccb3aa5f0a3b)))))
(br 126
(br 104
(k 4 6 0x46c3a9128a8897fa6c458b38d83aacdfea7)
(br 96
(k 6 9 0x26c972343da449aa9229e6f14e44abe360ca26caf1f43c44abe5214f297fa2c0d28b252a4a454e9f)
(k 7 13 0xa68b2bc5c83aca68b2be534911b1d457d0fa4a86a5ca56626dd622caf46e2b710ff46d2e226b6184ff4a4b4935334c31b598af4a5d74104bd3ca0a6cb222cb99a89f14a4b9d6770b387a6c43d364b95e15e57598733ba2653011364b95e4553e0cb5f0cb1f0972269f1b09f529178aae43a912ff4591b13e4cae495bfd6721)))
(br 102
(k 7 11 0xaf0eb22532112a55788322ab9106568eb455726b4f83997224653311292ba9453d174dd3e1ed5f1553a2c4443acc4f2454895787f2ba1cd2a7913e15e3e8b112af948ef14a8a9bc9187952a2a9f112af8da6c50501928759886f1fc56a7c3da555d9489ba526f2523abfd1627cb93fc3f87f20c914fca5ee4dc4fae43cc4d9ecf24691329578ff1361d5166f0e69f106428614685744abe36b3)
(br 86
(k 6 8 0x792bd3911657ae4d1272c1252226623fd82f51165789f43caf948f7304af0e68b9b8b8cc47f1169f2be3629caf27645a7d7315)
(br 70
(k 7 13 0x950ff2e4b24aa562c4913fd3613e57c04ff3b83d93659c6da36926a4a877255620f6a72cda33912a6890f166790ee8b136958eeaf3065225cb31012c6969b46459b463625cb30d194a9c60ac5ff5d058cc6364e5317f891116d194bd457e863069650dee52d49878f722cc114e44abc6095e739b84aa6c36a5c8b1fc9da2e9f1317a93622457aeabe3610f27ca7314457315)
(k 7 12 0xb15144496268c6c75889609a329087a2c5392e5293ef7112af9488b252f72be6e22c9714a5392e7f11134516af2324ee9e9f8dc544dc8ba771b16e8998bd44f92a27c60a2e3227caf15e973b8458f25798329182ff4d858d160a4a488962a53ac53b04588eb30632f51127596268c16ba7d)))))))
(br 88
(br 134
(br 96
(k 6 10 0x9b25c25cde8f0d237a0c4789123d5e5392e464bac8d366314e18c379fe5bca53652443ca45396e5f95f39529b41ff294d8329367f96f3952522505ea951065b82da9439a453648d1f13982c9dd69f)
(br 87
(k 5 6 0x14d3da2a1159b9edd6d113736a2a20c7b1bc4898d4acb)
(br 123
(k 6 10 0x125a592ba0d6c25d8620d7e0cb23d4a4b8f7811864dd765f926bb4d26a948aea6a1ed4b299b8a54ad294d63315)
(k 7 10 0x1450acd3cff3908f6189b1a28f27c9c9867f5289b2544dc7c8f4bd6c5d93e7793753d7f231578ca9227cef2fee252d23acc543fd06296a59286893eeb0de5b9a29b5f843a9448cf613d4a8f05b529378a88f1de4f1fe46b76584d8fa4889b20d4a6f077254ca4149536847bacc28716f53d1f3b8654a852c7cff369ed769d))))
(br 78
(br 130
(k 7 9 0x9520c4aa6c139aea94da294b74dafc0ee7b5784a9ecc14788f9188709c96cee8f0daaf5285792a7b0593ba945344a94d3bcc6de6d5bb2c3acde0b71ed4b5d0b75290f3dd24ee1ed2a0ef3badc41857677393e9bcdabb)
(br 138
(k 7 11 0x27c438f323d06bf24687b2c9daec1dc8f5f857a9487a469ba3d9621e8c9dcaecdd764dda34d28620c24a4adf4de9ba5a468b8a4aaf6d53432d4a4acbf5bd766e2ec345361dd768f1767b32c4aade1f29)
(k 7 11 0x1ec27c7baea942e96e12b2960821c866d1dd4a9b0a69b4953d88f608b712a8f918439b4919178795e7752b2c25c43e92a507521e93233b93148d4d369232134d4aaec48d365d90f2134d09f232b2bb29aaf3d87b0779ca6d4ad119632e46528c12528c87b5bbad3e49421ebb312125750960d044b8cb919d7294a931425a2f5)))
(br 158
(br 141
(k 7 12 0x14b30c2eeb22ee6b6928222f351499d90e1fcaf8bd06d2a513e36b0409f36d666e345fe0feba8f771a7c8c346d2608d1848870ba9991a52f517e2bc9f1a28f528c33448f27cbfad84f95e6d6083451e7d24ea7afe47051a22a4d13f9054dd17478bb17e970c66893e732469b859469713ea3e9222e9f22ebf1e6ef418c314acb2ec659fc9f3bc5dafcda4ed051e6a58cb82d1c82c5c31cdd5f15)
(k 7 12 0x27cbb3041b596af15e60ca49486196e5493e29da3378489f60807d31cdcdacb3455e7326292a4648c988ef91c168a949114148bd4c3ad523ac7b68cde1210f659dc1ecfad15786f24a630c73724693a529f60a3c9183ba3d8648d961ee12ff))
(br 166
(br 71
(k 7 10 0x4a44a953251064b8f6254d17a8a1254914de2aaf0d13793e1769715e419edea524af1a25fa0e2af70d12a4959b9330f72712b311274a8711eda3377a8a7c8c68cde4b0906357895608958492b8a9693dcaf12ac10d19bc264a3dc6592aaf0d19bc25ea8d068a93378489d98d5e2929bc25194a5ea3dd09294579ecc19282a597372924dd06f7304398f64dd3b31abe2a7d)
(k 7 12 0x13527cd112e3f97e4f982579743064a6d1068495e2a4fa3050936884a0c65abc457a85d9967b95e7f1ec4a93e8314a689524f9f4295967b8d1849b62b3711f43e5216f1f29e8fb2c5bb46124dd293455e15e4fca58273))
(br 70
(k 7 11 0x1092bc948cb7b95e84a3ca099626f5d7ba12ff08f9194a48ca512a4da5d8625ca91b57e0ff918e69b68c6c478da11e57b2c9b4ab04578d18d937848d11a341426daf5092abcc11499bc251e5a50915f41247498d8af11ec112e6094b1baec144a55e45cc13dc20dee6095f37478cb26c731fcef14b4de4aaf2fc41aba071a49dc5796495b6a3e3715)
(br 174
(k 7 12 0x23e4a068a3ed25b20a20d49b49fe3632d5ea511e57bac4dcc64a9eac10e67b8c19b89ba3c95a6eaf306524d48cca4a4cde37151763fd7e43d37989372523dd0eff29610f59b4c6d4a27c9b13643a52a5608733dc20d7e619354a6329bc6e2a19660abc21d4abf0d18d91557929609ce0a6d)
(k 6 9 0x8f10e399714d495478f746e5323036df536c109ba793e579354a42be6b3747c541a26f4d9095b93e57891d145262b1b0a531abc929499bc251f05)))))))
(br 97
(br 130
(br 96
(k 5 9 0x4bacc4f50e4b8daa113ead0ad4fae44d5fa4d55a4f4da8f11e89)
(br 152
(k 6 10 0x8fbf4658895b9cc939279b85122493a9e53e969b8de6d3c844889adcde128f075a497e2667a2948b7e95ab9)
(k 7 12 0x13714b2925211ea545d2445c343bd36212754f894a3749246ef0fa4795b378a91207f8d9756646c5d90946ceb494bdc44d935435324352a46c29f1b2ed8c8491f5d91b424eb494b87924e9bc242fc6f3a8ff1b5985b889479dc86a2c4f572792928687f38c6d4b411152946d25ec61cc978d8b325c6d8491f3bc91a2a36a3d76236849bcbf0da8f08f36b2c47bbd12a1)))
(br 82
(br 134
(k 6 11 0x404a67f0633f890ca5413aa3c26ea5a256e0d63aae44851177a02892b69ba0277a451e8b04f96c971328b1327f808809fc8988875266831b222a093213e448ff11485e665bdc4f91ec1)
(br 126
(k 6 8 0x1291355c8b9404b19c65207194cc5018d9fc24aa4cd636292774f65275262a487f8b8389fc929d5fe06fa7a2ca7a5cbb0e2809fe3741)
(k 7 15 0x8b117290f73048b4fae4609168f1821164bd064216e8b25c8f0b74592e47c047f9725051f212032912e2dc4f47b067a3fc2a663451ff2111ec1a69d43786f48d361ff1b4baec4f490a027d8d89b1f5fe1b47fa8a9eaa448d74ca1b41b6ba991169147814e028d2533d5c9fca093d2ba8998a52f51828888b3dcc19491127cbf2227f8d89f25c46ca67f5c85cd3d5f45d372231b14b4dd169eb051f15)))
(br 76
(k 7 12 0x4d4b73fc94d2c5f9eb372521fc515093fd364a27a3aa534d3688097e7f21c36a3c144ff1b86c8c479fe9485b9fc8f116ffa696908bb4d04ad9df212fc5663645c061a890f7869237f892bdc2791b399d53e0d64f22d7eb30b4c6d0958d72478489948f3fc7fd34ea1b5764dd1b4a492bfdea0599d6963fd4fa0c6dfa23c88a9abf2c65dc945a545a0a4246e02751e647a2e1a97)
(br 136
(k 7 12 0x12e7d2466d14d9193726ef7598b9266ff2ed2e5d0ff23cb93fa34a788dd3d4d4a64622c9707fb79de5fa1c3dd09ab8ad8da7c8f09f3e87f2244fab6de6911b11f093f9128d9bc5425dee46cf74487bacc1c4cb3fa5c26e765b89545a24d30d)
(br 70
(k 7 12 0x65a36752cc2e4ff23e1217e3693b599fca492e369d4898dcc4918b345a1301172319fa0ea9f13c9747b043c8e2309232cc972260248c971feb34884053e6b0d69160ca41e5494f92a1fd527aa1a404cb0a4c6cf792ae4435ee6111b7ea1a549d52e2e47f89f5c91b869fa7511b3fd0d5482ed2d01435727f1ee1fc738d985662548d9294cd1b7bc35120d69f254fd0d644c358341)
(k 5 8 0xb325c809426d304484c13e8509833756c543fcb790c347f9824b81233d4fb04b325e96fd))))))
(br 91
(br 78
(br 130
(k 7 11 0x5150922465a944f8e2eb06d6588b1cc774c8731b51213349254c21b54926c3692acb38cc41d749458529dc9522a7587752bbd492657691091a52eba487b4a82baa2a92eb536de8f28a849d4daa108f4f89527cf605b949b5364dd0f0df270eb752622fe7224b6fac8a5949b516c1)
(k 7 11 0x659dc21e7727e927b08a9228b5fbacc11826d036c54e248a0222d82306828d0bb32e622624c521a6a2d1243c37c9c1b51ebb75a6412524b594a4dac14d823e426d0ff3be461364f14da190e1e77659313bc1d54d202870e280ca61e775d8992449ca32575491b6520b2751b49b23e6222b5977b0516a5))
(br 93
(k 7 13 0x11e8fca41a32591bfc989423fc509124191e1b536758888f89b284db2919aff1df0d5289e9b4cd0a94064675c35322550d2626894749ec68f829e42455a1de7511f05265120fd949d449d3747c14329fe4788f44a66622530f8a901107311378f89b1dc7d2026587ca50d09b878444ea9495d06ff52a2c29aaccde0a2b53d4c937265ff09)
(br 69
(br 68
(k 6 9 0x10d1068094e5685fc36227522a8687553480ca498a024a5064dd4d505de6566a948690d4c42bc859a990d10c13467a2be4e8f9b8d12bb2718268cf47794893b461b05)
(br 58
(k 7 11 0x65434ad1014c4ad9ba7c262654354b1f14186bbc20d4aff10f0a94d48f98cde2a0fd94a1b270651fa8f4ccddd6bf20a21ea73d85488f56c45298a88fa1f2923ca688366bfc47a3e7fc354ad111e418d1538ff1fa94a0c8f5288aa94ff7792923e0ac1)
(k 6 8 0x7f83c9b6533108f82c541b469869117f8913287d2528323da2a519a8690d3fd1a1e44a5a24a5826d0ef869297f9a54a455294341e46d9ea5286b060aa7)))
(br 101
(k 7 10 0x828ffa689594c3c43c3ea5652485ff230da23e5b1cc9b538534547b10d3fe22829b4fe0e68d294256822546d98c1512790a99ba3e4542a4999ba25de089a6a641b66f0547844a65ff090993684cd14878834aca44acdd12af)
(k 7 12 0x3bc9f1de29c8d23d3ec11434f836b061e579ec8495e1df092bd121fcaf5290506d82ca50d60a0c948733ca124344349e3fcb6a56088f1cc16c868b27319a86a0d3e368ff435a2791ff093a86d21a478957f8ff435de4f060ca505689cca28959484ad1c82c7cef86abd129b)))))
(br 82
(br 121
(br 78
(k 7 10 0xbf94ab30d2b24948fca61b0129a22c9f27b19456b22fc9f0834fa2e7210643afc36915435069f94b044f9961c49f2cd7e52e53210ef2fe4228e5fc85398689cc341ec6f388871ed229cc96b21667f23c478fe20cde43afe52d1)
(br 92
(k 6 9 0x9723c0a68b1e6024f5829f10d26eafcf582bf10d202909833d4f901484c15f9d449460a030d9b84f2964051123ec19ba2c77a5e7aa7)
(k 7 12 0x4d53d5262ac112937b443f8bf9e99a45c68c641ee835f95e4fd2e52166bf344f50bf27e22cd9b994a6a52ac97e2bcbf1d9299091f23e2fe375926f29808b4acc57b2c20dee2ce6ebf888a5a6e329fc378fe9b23ea71363dd06bf688bf0929f2969b9199a93982845c7e52a760c348d9ee2bc4fbdd0626ef72bd964148d9eebf0f645a9da28f)))
(br 148
(k 7 10 0x284c13447eae414d9a6091f52d4368a9c25c6d8d93a0f70d495a229d829b26a4f86d1ef35346860d13fa748b2996f50cf622c689fe36b310e1bd3355ca6555578d8832e4389427d3daec378750e248a74eecb)
(br 136
(k 6 9 0xbb1e4659765fd743bd666594e575773d2b632c549e69a750419bd762988b478a71d5965bc7d3dc34ae87f0f68b9a838a1eca2cc41aeca79e9471165546ceacd)
(br 160
(k 7 12 0xd12a44f637212ba09921d3b5d14ed198bd44869a669721fd1a1a2a72ec9a34453c84909a27b9e868a2c7712e779f446c8f90921344f73d3a88d97f213453b2511e23d360777b93a710fad1304f70d0e26583aaa64a22c9d304a3b2e42274754f44cc9454cc636fd)
(k 6 11 0x3063f0d09d1d58268c644e8897a9fb311661bd7626cb30debb29877a4a9b4793d1d56f1f4f64f489275972126229c750cd8c88928ea74385db34ea3f4cd4cc6cf719aa5a2e421d58335)))))
(k 7 12 0x2cceb45475a2ab924280b34c124a3acf5454cd30652244759674107186b04de3ac35acc2e56675d05010eac19aa344e90d2b47d1d4599d65d5c92912938a748da1a9493a6f07594cd583052369b883454b37b886acc93bad155c886972b33ac0f6359e5673766c442fc39abd9a2748693abf10536952cb4b9294349d27a4861ab927a3293753e1a5646f4eafd66434ad24a4d66e4d63ebf1295fb35d699))))))))
(br 117
(br 94
(br 134
(br 145
(k 7 10 0x18c771322c52e0f631c053619d275143dd443bc6c9d41afc16e418f69d0f639906c1938a4a834f2a21ce93278da7c1324493a608f2735b89f26c6712a44512b7a288729cab073a7a7c4a94130a5e36ef)
(br 136
(k 5 9 0x11b1665cd07271133cc9ba3a8a5bd735a63e998a55a48fb34a7a3e77d163741)
(br 91
(k 5 9 0x2bc8993799bbc7785797f25798ef2be260e6ef99d041c5299ca6693c04a0a6e1ce96c1)
(br 82
(k 7 11 0x94a0caf3bc9f14e0f689578ef43cdc2249e93c149c91f0f727a889cc6d278282be727194c042245fa52cd0cf27a8a72d109d4f93657d3752c9ca9693a5227cd28353b049ca661ec12c63ababcef2fe4a2fc608e29f94897112852fc214713050659a7c5499a4bbbe360e260ce54544e3f41)
(k 7 12 0x2d34923634431ac55e29caf27d833924a496963ce6e2fd2549e0b510af2fe362a3052fe4e4054f34420de6bf9292c899e626ca725e8229c305063ba6c972a260a3f570972ae831b7787b16297162448b12254f82ce4838837988bbcd133dd2d5e53d5745d1f272a2ac71b0fa8d88b544c193927a2c142c55e2ccf37b834a0c7b1cd834b4f93720c22cea4492547cc3411062153ed1106b14057f35)))))
(br 106
(k 7 12 0x3ed3c5b9dc26a8d22e9e1df352dc77c8d36710774e89d152754dcc4539234d96ea11513489d98b4426ca2275324495315391d3457cd56215653937230a7468af4ec9452d3657cd5a3090a12e831a6c971de465b84b94f232de1e2dc38cc4b15792512358ce49184da256f3177c1426c97a4858a5e3e5442dc634d8634bd15de09709798a25df45053a2418d129777cf61f11)
(br 85
(br 136
(k 7 9 0x97779d49aa2426b2f99844d13358491f4bc97bbe8a25e8f8419136f77cd637410278ef45a48978f9451eb1b163094f94577c8c54e7a47c12e6358cbca9838ac693237a884d255d109a1bbc84d4e4b0f)
(br 154
(k 7 13 0x97112b311277125a0a62809452251649482c8c68c4ea2495ee16e892c6124f123808d17ec7c0faa952ce2688d153868c6cf73091b3dd0958a7c28b2f2dea27b8d18d889ac41de96d184bbc202f3030adcee3dc4c834487b0fa4298c4290730a0d62af)
(br 130
(k 6 9 0x5d94e7916e890ef44c048d8952256e524ef91877a25016498491923879de14b394a477d147795f31448732a34b0a592a535d25291d153a7109e838a1c63a4c3c9f0d231bbe46b1)
(br 146
(k 7 11 0x1231deb723611a5b9868e2465b985df410ef9196f310a99d6022dc9196f4130aa4a5a823bd29404a9a3677d054a15da9c3c4dbbd6e54c7b93aef919c43bd362a6779f47726d2e1853ac90873c93a5784f9de832be962768214e8d2541fa7484a369f0f28d93aef919922754ad1)
(k 6 9 0xc911254d1748d6209e57cdc44c8da22dc8ba3ec909da4aa7239887745d53272d12c652f512f5b82bd131726e529931f9c91f2de622a6712dc30b2652fd)))))
(br 78
(br 146
(k 7 12 0x1928ba6cb322f1f0919dd535d8a5325234d9665bc3c1e67b20cc21ed2eaf06149d064b841cf459871419de9620c972127391893a0c399074b10639c8da29f08d599161326114727cc2939c430b4506bf13651cc9295060e230a7a68a0c64945919cd3e13346a6d6e25c5b9cc4ba6d0eef)
(k 7 13 0x5bcf48fd04a0c8c45830d754587a8e59d5327e462a7235bcc45788b5f8b148d3e27ea62de2f292669788dd245fd4cb3aa7472de620c29f0e22dcc2a59dca595e294b75fd4ca0a6e27e971794bf451ca593a463d438a9429e7b459488395f1349c1ed3f23988af0ef2f12f1b08796e4f9cce25886496e7727cc329176176778797e4fc8e921127acdc93cf487a4f318b85b87310e9791cc5df05))
(br 141
(br 57
(k 7 12 0x12312eb347c48c1d69353318ae324875982b90e5d53c3c4388795d3621d4eef09ad0d7309b3454e3a96283054974ea58a5e824d4c982905494f54f52727aa0ad21e68b4f34453e0a49d4f0fab17ad25352cea7bbe469f)
(br 43
(k 7 13 0xa710a4f89bbcd4e8b0af27cefb9833d4c9f5f88b222a998e1e9b21e4cdde2cf0f3bd4e294a90cd2154a43d52775f81b8388c284a4a7e9d6de93d05054fa0c7795e3bd0610eef116af9b889089528894db344c9857eb3)
(br 50
(k 7 9 0x41a472f07e43a2f0f0894b852d0492c8d0eef12e21e1e4449aa228777acc4184d92f3554cf6404852c44451258cd50ebf0b141892bccf61354bac4c6af07b799661d4b141892bcc4bacc24e54cd4ea58a0e821ec3598c9aa0e469f)
(k 7 11 0x5292ebf2469f1e6af15e5f8f34fa2c438bf9985794177a5ca493919b29a9c3cc624a88afc84a0292d045797e4fc15e64043ad24438ee31831a1e930f10ebf20292bbc588ea1d4669846e334869f91a6c1dc3a90f3bd1297318771ad3e51c21682a51df3517e87c450eb3))))
(br 148
(br 57
(k 5 10 0xef51305364bb24b729691c7c4587724664d4e0b0f04d68683458f212f20e634b48c4dc15829f)
(k 7 12 0xa527c132772cc8b5f89b98cb75787ba4f4b48d3f3524a07b21cce9b1ee972229a8995ba2d7e18c899ed5e2fc9752c3c9ef234fd4c13caf0ea9f41967171162bcbf998bf2bc9f105af9535fa1e9b31887aec87a9c52afc458f24bc9ad0d0760a7d064449526caea943dcc252cf29f0c257d379c877a5abc14a89278796687ba6f3530afd6657))
(k 7 10 0x52c5bc8c59883495364b8fc9ac7c50e2291884a0b2309b1f92f25a9c3c48dea44c58a9f23829134148fd2c3a8f558c8e129f2828789ea9e44c8e0a4f44d9d64a544754f48988bbc45c3d91641cc5ea22f394c5fa1ac4592e751debb9284bbbc4252e45afc4a92eaf1fa84cbe6a3bc8f9de224338b1346129543aec87a9c4c88950892a13538788977adce737)))))))
(br 104
(br 106
(br 87
(k 6 9 0x6341a94898a121a91309ec3da9c22e83379253d8c21bc7b106778eeab8aa747790a11943d373bcfa63478ef10d30a7b171365098d06b1)
(br 83
(k 6 9 0x2844650979a145090988d7c8492550a228f10a5095d4f6230f1098bc7c21e3e5089ed442c50a50ce6320ea43cf4a18a850e635d45622ef)
(k 7 12 0x12310af321c771064f2965252591a3c4652550a226f0e248e4b1f2722764a48e2a45622ef013b1977a0c849154ed24ee2343aa6c9d2244253a778f95d12377c550988aac274ce5450927852a15112849d37a1eb315a55821c7b87949379dd3a1bc874d8496a7111dd1ebb)))
(br 100
(k 6 9 0x2ac20d5e9d09f13e8f9e8ab5689b13e8babd3b152521bd2924a8f4d91b0c68f4a55e4a44f51e39ac53e4f4b155bd447c6f23c8fa753623c9d57892a753e47c4788344d5e117398fa248aa7556fd)
(br 88
(br 134
(k 6 9 0x91bd44d94f1f1110c6f541afc9d9274ce2224f5d27693a669bd45ea8f10e246f547911276f54189ca0cf742a7c2524a51b9da7d17418bea6c9ba3cc6af)
(k 7 10 0x2acaf1562ae7a8309f8da144254220d5e0eb099ea3c94a366d13e27ce644443d3731abd1e1df11031a3e6a88abd567d1de13777a2e8357a749ba3e8d843a745386721e7355a3446d3662106478ab23caf3ecde2a5352746c43cfa46aae221f49d15337893c5d5352d4652f5))
(k 6 10 0x4950d23686cd48699a7aca44d466cf6371113546886a124f7a9094ce22ab088ca48f14b9e9d45591ea72764a444a5a73297a95913e2375942cec4de360d73994bd49cc7c99c461aa5))))
(br 119
(br 106
(k 7 12 0x1192767721b1f13aaf2329a8ab8f883579848f83aa6cee2755e4e60a1bca8c8c57ade1a0ef492be2a910751155ba74ee2acb3266b79d8ab2462749ab36329b8f8c92dd5f3112e479365b89b0fa631518ca0d5eb124650c59cdd498aa4a16ea98ca842ac9b25e3615dafcf43aab68a15b458c89b14539adc8a95a868449073d43552ab9193b2bb310b318eba54cf61f11)
(br 100
(k 7 10 0x8f93b5993f1b0ea9dd1446e7b0111e23e764c825e7b510979ed14ea20c244613bd2415697b887315e55a0eba592553b25048e8a8f2e444aac48a0298a74ee163390c18cd150a08f9cc5c4d68b194955f05)
(k 7 11 0x45a14772bc3ba2a1de127510942931404eebb15e19b254353211e2ed3a55c9457c3515529131761b4e6a12be0a0ee898e6ab43622b713a48d1f13647c9ea333b4f88c98d5e83868414de9d0deab2228f2220c6678fc3576b1)))
(br 134
(br 88
(k 7 9 0x1eebb1014d888d9c7aa226341afc7a91120a88c1c5bbd51e246673063e18d5e9509d46e4646de680816e76a3c6c9d24ef74184a5e68987ac9e467b23e48dea7313529452abcf5a89352729390aa59da0d829f)
(br 106
(k 5 7 0x48d1e77061798ef1f14e30abc2468f3b8778f95e9124711)
(br 91
(k 5 8 0x13ef32021d4a52fe92771e6504c191bd492a4623c45afe661372393c44af)
(k 7 11 0xb31768f27caf0af47e6a378753362214b60a828d2370514ba8834d3e0a2bc35b051b350459413cc7e8a0669e4eb4119a8fcd637114f8bf2bc5792ca88cd23475a091b829bc27cbf429458f95f3509f6689da66831ee4ee369f236b35fc453213e10eb35fa444163657a3f012368cc44538695781a4d73509da0e97294fb054af3))))
(br 139
(k 7 10 0x53a14772bc2bcf5468cd4c8cd3054af30a12be26798a13d4e6b715e0834ea369f7aac413b493893552522579422aca72dd5243c112cd37a84af59b541bd6627d6215155bf447a1e20d3e9d3b831aac20ab14fa0c2ac559d4de4face7613efd8f8ab20c41acc2ae6294a541cca8a0d3eb17a84ea0c418fd89a2c2bacd5ec9)
(br 154
(br 79
(k 6 10 0xaf22648e5239adc60941404c14295e46d014663e08fc6cb966d051988bcc48d13559660fafd222cd4188fbf49da52f735b2446d0a8895e27a852be0ab1)
(k 7 12 0xab222cd08dc454abf15623cbf2ae22b711e0c68f5fac498891d3ca4cbcee88a3ed50ee2628b424c1428575e68b28351426223247e9ee84d0442573013042ad926a83f6a27bb24ef491728d8ad335566ac465e444a55f8294993589b95d12c93555eb3))
(k 6 11 0x44436879244c12eca4992942967ab91054467a7eaac4f827dea578ef291ccb9358772449b1569722aad0ab3bbf4eac913a1d4ad2766250a22444a13795ed5)))))))
(br 135
(br 89
(br 85
(br 94
(k 7 10 0xaa711a49e8b10a4e92a1fe88a147fa2309449cc7f8a73c85310a7538873448c287084a24404ff46a74e611285459dc1853610a75528614a8d14e427a94ed4e99c1a43bca66587e73202771ee514f54c5338d95b54d578498d1297)
(br 101
(k 5 7 0x1dc4e8de3246ac8549539cc4e99c4e949354de91a223f59297)
(k 7 12 0xce1bda3052021fa82b4490ae501458d112e45b245cbb6927722a829fa768c925690bb4ce24aef04d2b4cd649aa1346698ca576c86ae4f45c89126905568752771b3ddfa515dac9a4a1427b3114e916484688d44c1448912c968bd4575a212e6f2428508b3787bd7521429365d1497aab5920de22d0aef234ad6a8d1669492132b10990b35db11)))
(br 106
(br 104
(k 5 7 0x215395742950653c445387b41c84ae9422757b2515e5e856d654305)
(br 144
(k 7 10 0x12514abf079528999189964cf4215321333d2851132cde4ed1143bbc12ecd1424caf4ada28538bd5dd44509d69a1166588b509326f11610e4120c998da167a2f465a653aff14d29b2f4e6322234506542cee86136560c652a8450a7657a667aed)
(k 7 11 0xcb27aa51314c8a8abb3d80b248ca2a465425455d4e602ed038bb50a579962e41dc971bd12cb9884ed64ff2a28cbb542574294b9a8a12ed88cac4b8862c8af1fc8da5d0a2849ba631112e3f88accd3110d12cb3784951bac9daa14450eef262779254f4ef8093114298c6418e3692c0480c25fe2243be8a84a5c112efa2a8622bd)))
(br 100
(br 55
(k 6 10 0x2343aa2c971161c4ef4d95d485323b52a652221a31b7a83691a9726495658a72255e73222494957a8952659612ecd09542bb64268bfc4692e4f4fd3b5323b52ab9)
(k 7 11 0x39a5c4c8973a9dc17a754b846c535292a7f3284892a29495429fc46d435ea5dfe17a891127514e7914517affa189928abd338a765d44448bd4b8953f94f1b11aaf3998c2e4894588b53848895246923d4bd4c9cc4a9364c994ce20af52f45cd7c4a9b4122fd5cd24fe1a35d14e449cc4c9944cae55e7b))
(br 94
(br 127
(k 7 11 0xe6a726e9092ba1a5c545094c8ea494a19c50132d3a7714e214733b8a5284953f8bf23684a8497a643ab052e6301c5769e93d3ad4e36085a8c94215a331125609a31928a216a222461216bb111829593d68c2686112975f93d3b60287)
(br 78
(k 5 7 0x1454c505141a2a72f51770904f389a21c602a523242542808bb908c2ed)
(br 57
(k 6 10 0x51492945829317a87529c7f3d9092028543c6ca2a12668a9a5e3d90f1b7ac448ca22b68a18483d56d4247e9798cb69ea28612878d890a22890639089790d715de2284a84888bb90a668aed)
(k 7 10 0x1dc44a5c29ca5368a5a4889579ec668614b9015d92906738d054a5c54176838d14ed3d6228704b98c87929717aa521df253f490a82319215050f1b0a14c5fb295293151509334f58884c99c7f2bc3f92e6324284a1c8ca2284cddda65))))
(k 7 10 0x13d4bd3b90bfc46e02526128c91b21e220fc4f4de4ed0f1b27a9dbfc9d90aec15f019ea9225ca4a56bb88ae4284af44410ebb90c6cca1ea3baed3a50501284a4a2a1bd53115c8fd284f519a2eebb1132c4464a445ead122221d9a1544ca771b76c85fea5)))))
(br 85
(br 145
(br 104
(k 5 7 0x49515077a49490e65dd457b0511b17a9d9c905112bd17da4931276aab184a2af5)
(br 94
(k 7 13 0x4245268b110832552b7689b9ec842ec4a9494d99c429528f31888bb4f54943e94a84c04112839ec847ad24ef1b054ac49d7aa420cef595cc41c4b127a9cc06a629e9898471404b88edbbaa6b1a4c145162222282a24e6ef13d88a0a929514e509809091095464a65906560513b8d253236630c9ba9cdde256ed1133d909212a4538634d87b1d51e5d4733bac69297)
(k 7 10 0x19a6725c3b4eebb20a505ea32cc23b572286ed8890c3b6921e4bb244b17a8ed889cc2871176c84196530d665a94ce14d2e5d8526122e54988bb4e6334888a53bbb642a90976487325cee495058f91504bcf5aa76c84950ed39aa62227596ef)))
(br 138
(k 7 11 0x4444c5de9093d68abc948b7324ed95d247789eb543567aa527b1168a0c2c476c452a12a54d44b109582cc62e12b111de4252439b2c589daaf0f22624a90d162c55f117782be62a4c143b9ea57b24ae9df1168d0c649da534ed888ed2628b8b8ed0f245c4552445a333)
(br 82
(br 153
(k 6 9 0xed3d4524ee7aa2265aa48ca4a4ad25a6929a093d5260226e220eefd3d47ac5c65cae62bd04ecc5ead1)
(br 65
(k 7 11 0x6a93d50ddb21131aea4211f9e8ef05242ed5dbbc769967a8ed7783549b3d334134779ebb642a9067388891c5013b9019e8851e4898893d224755487709e3bd050129b2104f448ee45d219ecc413c77916433c95244c46861db1910a27c952925292ab741232224a99ec8454913011524489ebb4f53cc46a6bd19a2bc88bfe4a27511143ae953317a86f2bc6713c94d760ad1)
(k 7 10 0x6a9db2112eae976ef176a90ed908792262222442a3ce22a47122602bd19ad1111779115e8773be420eea910a888eeef2227a8eed11de576223baf66207125d36751a2a72229ca42892822f6a22f4ef88a434d04292e773a8d12f54e17abb44cc4c743)))
(br 75
(k 7 11 0x326923b6226595e730ed6498c7a9635450988996a9125648a96a8a6d4ddb211962731ba986aa0a6f44431b2686ef14f4f432662ef1972bba8ed578c93b6925154d0851cd6244bb4c9a984d8ee4aac4893fc98b2686324ed089a6c4666bd)
(br 68
(br 166
(k 6 8 0x1cc88aed174848887e9cd96a91961c56e0715bc65aa76bbcaea420e6f5989de7f921768bb262a9262779ce22bd)
(k 7 11 0x2f54327a88842b24bda9a2c5e8f516e57cf5a28312ba085ec84269972b9e91147c88bbc9ec5d21a187a95ec91fa8895e2373d4e5ead11da15c4f648948fd6ebda99cc779a21cd7a1de5488d3f5a222ef5414fd5e9cd6e414f51a33d2f59207354b2d171fad116e64a22bd998bd0d12f48baec448b89d235a2444c90e627add7af50ef344bd5b9172f4d164c14829a25ebf68731))
(k 7 9 0xbd344325114a8c94457a3d5112bda2730bb274b14a8794444eb257a292772f4af13a58bd51168d0c2dceda98b73b6863b642162768ed889cc589db171db214a84652138962ed1763987ac7d093c87358c457b4d))))))
(br 101
(br 94
(br 145
(k 6 9 0x1ea2ecb13ba3c2dcee9d0631ddab211361628298d1e2dcff3f87f0c6775d929274d54bcac2bf394796eef)
(br 153
(k 5 8 0x1364789b8899331192c10774d8854787ac5cef2ed06a50398436a9fa899884199d4ab7)
(k 7 10 0x2225bd047f96f3d25c7f92b3bd6f4d09b29c22536571ee2246d2951592234991de895bcc4989824c54d889fe25c274aebb528224e7173bd6e113111274ea946094a8f13a9713177adec6830a54e9fe5b8773bc236a52b96f315d92e112ff0fea714abb3188921288a422dd113d92f4d111324ff4d94e4b89926c264ee895bcc4e743)))
(br 119
(k 7 9 0x19506bb13d41a3c295238d923415154798c23c9b60831a3d4a4b9232627382b248a91528a8939836a0c44a2a73479234141ad6214b334dc542246d829cd3ab70a51b50610c9ed8cc639858c542c506a55788f1cc2c95236a0d6e266531cd2ed5)
(k 6 10 0x4ca0b2b45c5343d8c75d7a87315e638a84ec8e0a535058bac4105398c75d95839bd62ec91364188d0da992956e18c7f9cc296371758852a464ba643992f2b45daaa9)))
(br 93
(br 94
(br 145
(k 7 13 0xd582d45090ee20a809de5218c3d8b12a4a5439de374908dcf4a2d0dda1a2a71ddab2110e112b70c23288f21aaa90a1c7b0f683278831ea82a1cb73b89b29c7f8aa82901495053d636870ca7f8896aa5cc7531424e8871ed1e0c69792823c867b2527f98d2b2b)
(br 152
(k 6 11 0x14d2a4a4c0468b547a92e0638dd762213a5707ea149b3bcaf1b5292b7f841bbd2b1fb495bccc2549d3d88d9ab5d8887a9df651658d994265063d90e9d5282249939d143bc869d3556f43)
(k 7 12 0xae7fc444f5398dc0492a525262280ccc9292950892d4c94cf6023b6421de46c9e9e6a65788a0c88a4212eff35429c713bd6e1543f3d9cc194d55b8154779e4aeb7528ff23cd54b87d354f683a992914b2512f0911658a1311998514f67324a2dced8483dbb6429d356874d)))
(br 104
(k 6 9 0x2462528b8ac448aa470527a4e84ec9505918f72762ab102249b3d5395a4e81ee7aa7276462462875d88bde2ad5)
(k 7 10 0x1234c9dab71093993731ac44462a91a62d51fe6a972a51115b83b47aa750e4308abb50e731da6358a545b9152865492a256469913a22c778da95da2dca51066915d529da851438ac4436876a0d4aa96ac844cc31cad2146d4a2622762a830ed8d98d6222282cc44188b1dd3aa514288c556eef)))
(br 94
(br 145
(br 57
(k 5 7 0x101a9a243b5498dcbc539ea2730127b2176bfc203534c91b2a63fa49ec156a6515deb7)
(k 7 13 0x3dc2c69220b49496560b1afc9511778a4a570594889112871de2c64a1126380a5ea68f04c68b49484eea99de19e4e2567790c77ccc7f9c8a510129ca428461a4a4221353809ed2e9d153486964845524295cc4496a69721bfc15287a487b21c27475438f667a99013452112e7b21cee13980bb4a4c95de15b28b539c8f54947ad25215499a6720a929294f5414e6023b6427788fa4a5cc71b))
(br 57
(k 7 12 0x284ea5898c9ca524a4c23fd013be7a3d6221019ec8539444c93fc90a52b7a9a243da2215c42511486a67b76877a256e24288a25ff4d057368f63d529516223d44498c3d6ce959ed924852b286637f8468f69d22e77a256f31)
(br 65
(k 7 11 0xce41516a50a57ea0ac114a669fa65112608ef1de284713b8229c5527f1313050a54a2d4a25d110fea5202adbb4cb1b0f6608c14b89728a7b76877b048909e7152a749093154c98a2d1208988d752123246d3d90a4b5352892d4d2eff)
(br 153
(k 7 11 0x4444e8ed5163292a52526227127a8ba93012122a2a53fe4a948ff4a6234d1920c2433f56e444efa28fd948970a943885334a92ba94668c67ab25118d92b7fcc4458ff4b8a9bfcb7218a5112c93fcc6c1)
(k 7 10 0x2724ba7492bfc278a54b9ff4d116184974e92b7fcc44b93925d82222579895d1124b89792cadfe23c9ec6c47d2447a3689222485da7fd341d48911f63339014586725e36a514a1f447a25927fb06a663)))))
(br 100
(k 7 9 0x18c60a2aaf22a60d2454d1ef514a4ea2a455db21043918c626458c14e624631bb6428ba5460860c9636293259991141499cc4e6202ed2222bf45276932527215c5b9de8b0591bbc829397e90511af598842c148dbd54a4e4f527a56c16462762ad1)
(k 7 11 0xef21549df23090c6c8f778889ead17fa94275ea548af7788d15e9d11a2853b2308d479fe4ea949e931ae9312953af5123478e7050fa4ec55a2b10c1a98af948ed909174ad2a778f51eaff02be567382ca5a2b7)))))))
(br 123
(br 89
(br 94
(br 95
(k 7 9 0x4d637111323dc847e9ea344a194a1a344a14ed2486a5221a61a08992262227c8b688891127b22c3d8ae7f50cdc2749089f88994f20c29b275a222c294ae7f50c9424652c94184af358d89b26a6929693a96521dc8b7f8fd0d252c953a71)
(br 51
(k 7 12 0x129057a592f0d0ed48cf69d12a255923243bcd51138aac1a319445218da5219a9525e1a4e9563f09d4352915e969b83099b292750daf9fc28a5153550c6c9d8c9458888714a91c6c9d929451da9ad44c14461aef)
(br 161
(k 7 10 0x13e3fc6432dea32e8a618c1485114b8bb26b4b2bca41fc974f87b26e4b98ca595d5e445df1b14b12e9f3b8971232964a94d2cfe48c3b6934b3da748cabe10a9aa1c9a9fc9a90a8b9ba4626aa125292a6ac11699ac452eff)
(br 40
(k 7 11 0x12528b11031cbd2e4f9113fc2415f35057a0bbd499289bd14cd3d62290c6c2932544521279de214974faac25c66cd64a48e124de22555454f52390bfc4594b3fcee2154b4f86b1d4659dd2e19a4bd047694aa0d2cff0d)
(k 7 11 0x5b6971b4cc1e68e9991ba0868a954718268cd4869eaa287152d06972523613f1b436972723699a4e2bc9fa5ca4a5a364b8877f9de2848d9fe949c4ff230a6cbd358c860a3655cd529a58609ac7b9b830d1d270509d52e0f6af27e97350754ba972923268cdc776f)))))
(br 100
(br 87
(k 7 10 0x4452110a4b8854890d10a4666b1b468852e50daf98c1ee365c85c95d16992428c915485720ec1ed235986bcc1851a4892e1ec489828da5891234922b452cae8d15af522a4bbf6a20ca7b26e57458892359b29)
(k 7 12 0x9f434434fd4c93eb91fa4faac4f84f994ff2ae322e4ab8a876bfcb90ceab90915122fd2e692850ea5589515cb93f9434f85299c45891514ea9749e1a28a433cc14aab979292ad3f3566c442ac42bfcee338ed434ef4b88d1da95252971d4fecb13e21495a5dfe436be0af0d3fd3225c4f90c668c2689647e8913461a344ff4b948446a3491230d3fc42a7d56f5))
(br 118
(br 85
(k 5 6 0x66a14f52b3111133b9ea1dd96ff11b8888da5d96ef)
(br 76
(k 6 9 0x1113bc509eaff15f3b8bb438ff4189d4352e2a23fd768725e6ecb2464de324362290afc84951868bb48e22b9)
(k 7 11 0xb91fc65a62ff2fc98843b2e322e51b88bbc9588cb2d334aea232c71a0933085a2cbe230d043a15fe77879a0d5f658f35fc848889abfd1b5094b2bc84a84849e7115c8a15fa7c22d422851177810d3ea132d218d8a132c44c41cf54265c85fe4543fc4491891aa6228ad257248497bd40eb2f4bb2c99a5e2a4859bc461ac3)))
(br 97
(br 136
(k 6 11 0x49c55aa55d27c55bbcbf2527f9727f156f505fd24ef9187f27cbf17f490a93f91633bbe6f15125a3892d1c558ada5c67448c32f2a290a374fa094753e3211badd4492916528f346da66f0d)
(k 7 12 0x7f8ff9aa8486b2c52cab46e4a949de32c3b9ea1fd974186830aac4dd4b8686b558ab3bd24cb9aa34509961dca5d3c559733d2fe925644c6361423bc6d29a5cd44d542ff7e91b4a5ea1dc3a9de7fb2cf586a645449e9faa132e6a1573d3f42e67a7ea843bb2e4232e1aa5))
(k 7 12 0x1353d48681dd19389533566c442649ecb242494fd436822ecfd1299ab3542252d17a8bb2433d1255d97f5d0bb2a65e2fcf70d2ba2a2aea161a55c775751b9ab362217687057219dd96a5057a366a46d272fc0d30d236d166cde2221a9ad04cb0cd9bc45562bc57b2c888ca4eafc24abf578af65892a6ebf88c35324652108da52bf2e67a66a841ec7f5fabc20d5ecb10d46d7e4d4a2a370d9bc454af3)))))
(br 97
(br 119
(k 7 11 0x17aa576c6476c4488a7b25087588a17688b12a369168788c5417b4b928ab92165bb51210a3bcbccb528768ef574441f4879bb2e2aab22232d212471125e98bb62ab917a4be2215590c444de2267136cb52885136cb13652d3ebd60821e6ecb8ac3419650a94549425ec8e4a26ea54c45489b5ec8e220859ea944dc8e4224531284a49572311132d222a50e11256c451618c8750cde2ad5)
(br 134
(br 79
(k 6 11 0x25ea69dc30af449d374bd5b30c44f50f34a4bd1373b3d4e2a526a76a4226a64d2523151459791193891325419dc1c4d442a94c99d9ea20e7aa557ac1)
(br 69
(k 6 11 0x20e6f2fc4865e8a94f839dc5288d25eed32442a94de1e75f3f91541d7f3b044bfe4238af446d294bce2f520e0d295448fe4ddfe225075f90714a6b0ab37a265f11)
(br 59
(k 7 9 0x1fc994bcafa5e6732c14ed653c3aafe360df5f65849494a49967597a5c3389520e5e25e6732d4a24e5319ccb112588eb2f4bd34a4a366584bd3cfe25d7e32d2110665ac65f1515620e32486824ec83254b9121a0d24df07)
(k 7 11 0x10abf0a55fa0c4192a6f0de9720e52d419d88321c2649a972828ca5ea58892f7a897658a0b2d111969b25ef541d2a1fc871364a8fa975e93c3fd064bc448f52252aab26cde1bd0e254fe29441a6d7e1064497e20c891f92b1126694a3697bd43fd12495375faf52e63))))
(br 144
(k 7 12 0x52afc295964be221fb2f3baacb91fa12ea176bfc4f50a508a6cbcff3bb54648a7aacff76a545f891a6c319234bcee977f84dc8c976a8770ee4bbfd56bd03f69e6f8d8ab9d48d95dfe236774445299288cbc88bfd56444a522ac95c8ad15a41d435fd55aa8b09197e8514aa9a3892a9531b7848ebf0722b439495b10a60a475723292cbdfe192888a31505e90cea45c1c3ea5d562fc64c5464bf5729f)
(br 94
(k 7 13 0x1292220ee3ec45566aa5cc10770e254a7d56285ab23092a6d625089f116bf838bf156770d55fa2d1209f2fe36949aa23292da4777fa84318fe5f9fe3bac43095b46537a2a13114b87f27c2fe4b510ce4b93e544ee45a8422c77508e226ea91c4fe44c454a1fc870fe7fa5c1fe96509074aa7d8335)
(k 7 11 0x5fa0c8b08325c8b232989de5e1067722d7f1b22a4562213ca49dc3bb2c52c465eab12284a624553148cee658ac9bd424f4ad88b5452a461d54265897156a588bfc8394a6083ac544b982fd12f2912eaba488ad445be37312522b66ec19d8456367f915948a525d1541dfa7506d25e367fbb54229456c56229f)))))
(br 121
(br 94
(br 85
(k 6 9 0xed4444f8b13265e0eab147a5ca2935a8a128c8ed4d4610fb3d9088b09e8f88a241c6324ce2211254a3c9aa7e43071194951e4cd472bd2f4f64223e22a5)
(k 7 11 0x4d4e32114b2524a4968a8d94786d0486a8a46d4e46c8da5e4b190fe4b89747b2c52d1e1ab5f52d5e23cb79da888fa52cdd3e4644f94597c345793e650a18ca4a1376f50e429d3544456250a3d2e2231b26a9bc646a8eda48d538c842866a4de2227e9a1a33d4454b255f9ec4f95e4493743468c64afc8447a6f115288f2bc86a7e0e25e8f2bc50a7d2e8b))
(br 104
(k 6 10 0x236a51162950a296230d090a154a284853db544354a6aa6c4352528420e1a66c454a214a16aafc88888c360e608275214a51b9da23251594293788c354a9f)
(br 79
(k 7 11 0x284af4bc948c9631548457c348aa761849b508a5a45412859a21a8d60cd48aa322849ea32c19a8bf90860d2ca8ab285106af86a9495a328aa1a90bb417e56cdd9a276bf9085fcec227510751fd152e5a47b52cde1b11)
(k 7 10 0x4b897aac29eba7695aaf8ab242950a3344bb2622294d5089a26d2277218ab255f0d1217684599b0d88866c1d32454ed1da88c35624548884bcad970d19622d572164a54528b12949b5f94219aab1324d426c354a46d36bf88811f0d4c9aa9745423351445213791947a9596a9))))
(br 85
(br 145
(k 7 12 0x3fc76c84768ed6493566a7c768ed4293d889eaa91da92a2a12a90a5d152a622ef12e3b919425211367ad249e1eb490b1a4a6b0926a2eca99ec84909493191942521125a2a127ad249f2f4794b3349728a668cd88a12511253092e7d0864baa53e4d425e6ab1031a9e7b217f95151412eb1a287723c97296a3250a5a8897a2c45debd)
(br 137
(br 119
(k 5 7 0x11292a575712e0ea774ad1952886cecaf44495af5128f)
(k 7 11 0x89ababc658f60b6a525cdf5f0853354b5292eff1da488abbfcafa0a222e44492e55e2ac990a2c5691225c8941c8ab2642196ff95a5441cee889962151132d1e2248519a7732dfea91924b9110ed989218ab24f626a8b19290a6a5b83a7c3e91e5788f4b8c9242ed2b7111214469aff0f6af44921444af09ea087122435aa6421c4892a6228f5289ac651110a2bc9f9ac860ebd))
(br 153
(k 7 11 0x66a9488992a6a5c2d2aeb265e41c1c25e9741e8233522294b4a5d078884490a5252ec990a2c445da64962334c93190d32d12334c983a54888854457229596a90ea1f5921d488a329292fa69dd62222ff21b2f24288d3512214439534790c57a5f41119428cb54c844d92532c8711528a7a3c38abe0ebd)
(br 65
(k 7 13 0x41ca54bc92a32ff22a1f4cd83a7cb197644925504a09dc54a448da5e5cd5d46d2f4591b4bd5311529194a52f83861116910af4bceeb18ac344489ea2c3b996a952a0e32ced8c8a52246126283a1422e5f1564c846a919494354ee2ec6aa14a99e90d1ab3db9c845d953115291125ea38439bb2e2aef)
(k 7 10 0x256cd2922f63294857cae42076c869f4146636972227a996af825c82bd4791977a248d9512f652257512463229e77cd6222155f32c8c8bd2a69e8f2be42a5076b24cd4f9521aaed909190a31b355df31)))))
(br 101
(br 94
(k 6 9 0x23c7794d2d85314e4798e6e892665382ecc6ff3bd0e47a9477a323fd4e15331cdd1ec10ef29a2697)
(br 119
(k 6 10 0x4451921a9091546448a230d232a1c85064548dc6497c352131a944450d49454c643a90f15418bb09bc55db1b1198aa3c465828ac34c6b124a25e2220e2ad50a53186327a8ca0d1e1aa8694d2ec9)
(k 7 12 0xaeac42bd93151aa2666f64a5c57cde23c970cd2155e4b97741898af3186f2bcff41a941fe5b1bc898c68acdc3d43d6bb416092b3d62b0d5887ab051511531a9c94a5d929513646488a830d0c7214193508f9bc544d91e0de47a0e2b0d5884467b0d4adaaa9)))
(br 93
(br 94
(k 6 8 0x3d8ef528ef1df434b98c21c848fa464aa7b41d1f130d5318bf9b43ba56a990c7b478971328f2a695a1c5153d33921439214b98dff23)
(br 106
(k 6 9 0x2222274b3bc3437a4614937c55214350a4c51548e22a9136479310de47c550e29c8f2fc4797f49444f626c8f1ee46d1)
(k 7 11 0x111484486469511e23e46a911e4bbbc274bf9089088b88cbc41afe1a242832231310e3190622c9b15d86a0e2248c837aaa5fe25e266360998dc44ae831064298ddea5087479fe10ea53d447c554d1fe48d1547bb552194ff0fa8f10e524f68a854d067b7aa75a244c2964a1d62a830ed8d98dde2fc0f6bf4bc88bbe9a838f51de4bee6778aa0c77c4e1ab1)))
(br 94
(br 145
(k 7 11 0xa390e3b4d5514f538854c6d474be4a8f1258d87109f256aa5612f290e292b54c6bf09e1ae520a65b12a2db355264a438da7c23254c6c3ba5e6a5465612e54cf642ff2a2a5a22929aa28eafa93254468aef)
(k 7 12 0x4852923652c9794d24979fe4fa9c4b8ff60c942be366a8449824bc65fe6305fc1cc1236478ee958bf4be4a77a94ae57c971aa86982ef4382babe7f23cbf3fcef2987f9dea525286a32c112519d4abf11b4a477a5f0da092929cef8ca5cc733))
(br 106
(k 6 11 0x11141a4e2953142b4420e1a129419bc4a5067b68925455df4b1291d4418479ff679286fa49dd2b15f9ea9a636889ec45df23)
(k 7 11 0x1212a441c3442a224bd33868aea0c95ccc94a57237ab444fa564cd23778a91070d1237f888d1e1a9f5fbb417f4348d3e48ca9256562bdde25231b043bd83338691b133aebfc15f4b3d94a91a745255d8d9fe2953af51069183ed251e20d234ec54574f656e364ed474d62a99c35a2b1)))))))))
(br 141
(br 96
(br 94
(br 75
(br 164
(k 6 9 0x23c9b41d250d23e86952c3483936fd1e623d8620efd2953f4b1019e8a51f5eb371ea3d501a7a5e32d4f26ddf23)
(k 7 11 0x20e4950753e82fd4f420ea7d05fa27c8f112af82d4c296d22967248c7aa9f47a88511f68a123b69fa690a3451f43289f34a96830d16647832a0d3e27c634cc3ea0e5e13e838f8b307318d4ef3578c327e0e52d197fcd49ba7a2847d28a758c86332c1a54152a6e4a50464ce452d44329123ed161aef))
(br 87
(k 6 9 0x26a6498ca38ba4d6328288918592830ca2525d39d2c3d86345a9651c539133514ec90fea541bcc0d657a59459b88906131a53459a89f21494a54ba2249b11a42a7d92b3)
(br 63
(k 7 12 0xef45c9a88352a7c284c618d4ecb20e5066622e30ccc4d5a252bcc73b98829275295c3090aa2a7d060c29f0da326927325245cef52931295454fa0e9610d526029f202ef91a6c2e89f649fe4c50924ea5bf421c838ca694f943353a864d3c64a86ef3fe8ab329e7a823e97174d89b1ea951367aa3240646834f8830e28ba4e9b0c68ba3d4ac3)
(k 7 11 0xff1fea130c2cdfe77a9c918c620d3765831a2e752c5868f13626e96131515921d66ab326ac39b8abd0c5253701919454c4f528a61937252843466a7e9d5069f1fe478f310a5b1863ccc323d2c4d4a579cdc7a8209d66a0f234ce4348ea850ba31c9d4a64a0d3e8b))))
(br 100
(k 7 12 0x86bd4a723c4159632cc63d62e7f06386a5c4b87f25c86a0a9b29cd2428633cd050fe53c5dea18c454a72261af357a2c234c6274951375798d960d29b063295e6af09b98d5e4bb2e1aef13b348ad429177a87320d5e26a86c7c9b89586bd5869f10d21a653f827e7a469494155a7f25d0a0de3fa9c4a4de976589f25c8b93b869fdea2442252e6f0ad3f4869fb254ecfe9f08244a355eb3)
(br 88
(k 6 8 0x13512e57d4c7a95e631963d4fe0f5ae98c414f5ae9bd5f171ea20e1a1b47a95f0d4da7c8a89714131abd362329babd96ef)
(k 7 13 0x759aa3402b9065d9ed65a215d8fca41075742839975421ce3ed19ac14689de6588ca7c8cbbcf512e578a5d45153fc342bc4195e8b8687f68c15e6a522e86825d96b3468a545c1ff355252eb314aa4a420654191e5c9433d1424160efd2925cab66a9f3a89f2828b856a7e6a5061a8d07ec7d3e174f58b91f32c91bd61b0523e7a88fa327aa0c8a90a9b4fa94fec3))))
(br 102
(br 93
(k 7 11 0x9eca51110a6594288cd56677a942665e7f8ff5989889120e433b265deed1fe838778684eccb446329ba1c7f8870f3115fa9566d507741a460959199c50a5d662a68718e3e1070710e4bacc3185153d31a0cce242634b81c4cf214050f237f8419414b8aeb312e264832bcc5debd)
(br 89
(br 87
(k 6 8 0x15d42ed089909314862e79a945088522d4a29d1ad520e4d830a35da22e8d5386f0ca7b2e6a5a6e5744b24529927688d11a631ed4e11a5295ca29ed12bd)
(br 75
(k 6 8 0xeaed0ff889daab2029092f3bd963fe224d542d523280835d1475909ea0eb2f27cff88b244690a3a94217e405de7fa1c6aa027f9417798d12bd)
(br 51
(k 6 9 0xa74892ac913620d424aaf412f90bb54a32d1129ea16a885444f5649bc888a5285aa34489284224ae4051143a957abf1375088510ecb119a9a854a0de856482625752a0c4054a50a1d7aef)
(k 7 10 0x44475091485fe1ea88a448ba853eed15665a221de8750b547ab245085094f190a14850143c8dfe7788d0ea46b4441a842e90a4c4ea794faf4529da0a285444f5648a16a81d4de6495714f1155d043a94f197f843a14a1778a13557e8b))))
(br 85
(k 7 14 0x53b2441e7298a42ed4a8d512aed2943aa5d5210675459a26f21a5e9320ea8b3454a27a90a63533b441c660f1f232838ee5e88ca7a13d41a2d4ea541c5ec8e4220c22d4aa768bfc4c9063d4bd91868a0e2a1ce0e1d52e9f1925285c9069f1063caf483a55daaf)
(br 101
(k 5 7 0x98abc970972bddea508948caf13243a5dded50899194e3bd2ebd)
(br 77
(br 94
(k 7 11 0xaf3bc3aaa4a117e579de8909777a944f89731877a5e662bc9f0c9329ab2f26a46443a5ea71f089338894bbbd0647caf09731bbc9f39cc417f558089f13f551213a9131941c1c4052e5f854bb4abc053e101289a29f089284c69729e5165e4399ddf23)
(k 7 10 0x44d04296428b84ca0caf20e7348d3e15f1548c91a643b942a577bb421af5378972255e47c889ea6f4a87a9ccaf4f852a464f92e852bddec915e41ca5908af1de1a1bc4194ea5c7d520991d5074b11f2be62225431948dded5))
(k 4 9 0x970436233747c754ba2a9f08322d12af))))))
(br 126
(br 89
(br 100
(k 7 11 0x345210ce3fcec3793e2449dae4ff491273faf43f9fecb0bd29691a88a72b27f68bd44064e318854f8992251549c2951235a14de4548511327418209134140444b466e214712252e18c8325c5467b054dd22af)
(k 7 13 0xff050996bb7fa9420e961528b25c928a5a48e21cd068514aa132e8212f53d2f49828a0a34a0a942154fa4c14fec326e15ecb9e88494b54522852bccb09984a8465cc66a53c4bd3261d2e42ed28213a712644e9e44f8fe5f986622bc449a32f112bf05fcdd13099a92106526ea7a2683090fe4f8af44933317685449acc66e30c9f0e25095e9653d27a09fc42abc42a4ebf52898a5dfebd))
(br 97
(br 75
(k 6 10 0x659427517e83907388aca63493087550a7c4f8ee1073bd05324a4a7d054a649db2126a648cba0c343b8a58097626275548c212f3baec4f8ee2936d479d542bd)
(k 7 12 0xed13ec922f050a91dc9f22a54a2c1211c50a54d050545944ea5dc1ca5852d1ebd2a42f485106a9a0847cf490a029b20277a5a2cea0772e6428b21a908712e6929f0ee98a02a90479c6429886580af50513e434ee292775497b413f8bd034a6c652e4fe2e4a137a2c90a1a3f9dd76a5))
(br 94
(br 82
(k 6 10 0x8325cbb1965583b9fd767124a94c044352550c5fd6d0741c842593ea98ff55820cae7f5d85f913359bcc44f8bf2a7319989f4bc9b2a74f3189b8ca86dcd5b25f312fc5797e4fc1d0741)
(k 7 11 0x213351eb292da4d55384d043fe8641541a984d5125049ba873550c24f5b4a5c908bfa095617f410c2389a27ad2501299292db211473b6db4141c1ca5897a087f5d8974a43f92e55976611365f8838392e549d48f95e2fd062bcbf25a266a07517655a249741d2dfe1124190715e89a1cd44793e3fc9fa5d4ddb31))
(k 7 9 0x282a90bb4593e0a145aeccba0c8432e824f883d0642689171492be2a1073b83b460aab13e32e2e4c4262ff458833ba94cb90bb423d0a157157a8a54555e4061a08926d0aa51fe9790890a02a51069a89b48c542ace64ed07074f8af20c2bd49489eb151ea5788f27e0e2bcf58aaada2c9))))
(br 132
(br 94
(br 145
(br 79
(k 5 9 0x1373fc54d3c5089b58a02688f51b553571eb27186285667f0ea598c697)
(k 7 11 0x44a6c5da9c285014da5c1cc634b8632ecd133acc808b313aab339494052e405495d9dc768bb2ce927f01ed62f5a4a6aa983d6932f17655d3cee495011012a4894baac938f554b2cc68f04b8fe776189d1fc9759afc98a4209ca6cce26d2e5dd4e4a51419d365d8672ec9731d4dda166284c62849ba9a5c508b19295352e628f3444c525a9aee6aff))
(br 89
(k 7 12 0x2260ad11434c47797e57cdc5797e4c5de4144942214338fe7568cd44d53d9bc445c565928d19abfc21d2e12e51406d61cc28a02973193726e97101579de4053f4b1fe77aed3219c7f1069b87f3bc9fa59cc4f49a505194dcc69707f3a93d34aed42ed)
(br 75
(k 7 12 0xa1a6e45cd4769439ad4c43bbca0a424dd433fe6a405351db417798ca4996778ff3b64288a64929de49482d1d11a48630c6ab1fe77aec5fb0e6ab108cccc4ce9e9ec84a2bbdda1194dcc72f27cbf3fc4d83b98d76ef9aa84778831def313e5fa92c3b58225868b54cef47826dde2bddb4116250c14c75b1537f94b54d430bba5bfe6a26aa99a477aa653d5331a2422d0665a65db31)
(k 7 10 0x3d49ca82ed2829cc14a09173460b3d0458ab77d2e7a30cf39bcd42ecf6889fe2a4b11ec55a965d83b9174b7fa266a20c6d11e618ab20cf67926ea5a649388f2bea677855d4e3230d4f9b8c3a5a25db31))))
(br 118
(k 7 10 0x4ba7ca8a82b307fb0d661664bb0d3ea109959abc4395e30c5da665e284439fcbb7fb2c9e880cf6ae889310c6978f84cacd960994ac8c97097b2d114cacd772104cacd5e06f2bc8f58c54378ce57acd9717057a5d564dca12bd665d8852ec438c7150b33997606daaa1d2e99137505125995e4baad96ef)
(k 7 11 0x9a9a3054444b825caf9eae49d59a640ee579a28d9aa2245c599125d8af8ab460aab12188859a64ad0913f91288a366a12ea112f1fe92b30fe4f5131782b0c0f561997158b831c5418cab8aaedde092aae46f5088bbd7655c5491a929a9159ec15a2b109d25e422b55207f5fd24af444a4a429d222ad5994947d112bda2d5)))
(k 6 10 0x50bb429331445aab30ab0a21dccbaca45da1bc48cee916a8f51ea63123a793b9797e7758c3418ca7a5e5f9dd624bcbf6ab449ba229888314265d65112b21da97b898d623b441c4556ef)))))
(br 132
(br 93
(br 94
(br 145
(k 7 12 0x7b2dd3729ed50ee264b14447739a6e13d561364199c7725dab2f136688d53b83bd165607b278771ec634b87b2ac873396f3116f4ba9c7c4465e9b825b56ce95852d33a7d1428b54ee414a4a62f5495370e699d3ea6144f51dd531ee4e8f14509976cc6429589912e6a2dc8f24a2266a8729a26ca26711e5352533a5ea6ff)
(br 89
(k 5 8 0x1da88cdcd503dbb53a3b5119b9ab2f099418c6ef19697a6eff)
(k 7 12 0x23c6886958a5434a749b9061da6547a64275da4848896f538f937354fe20d530ee8cc4d1f4d23e9093523321a3890bfd8677889a3cef0659b9aa559372651f3507555a6f11075264e6274d53389d2acd534adc30d53a5a66ff98a246a8356d65d4463e4ac2e9da9d222ab3565e1d4266267b12b32895284893b8eac3478a1aadde063536c7191dea9d2dfe97)))
(br 89
(k 5 12 0xb932cbf12b65a9607150a224159673a293a445732f26eef196ff14f2fc777684ba649d65a22d5)
(br 119
(k 6 10 0x4ec7d6e61957050b23189518d6225f1320a88d0d569726e4de0a888a10512e53750bb511618a5a6e8f0de9d588774455715)
(k 7 11 0x30e9aff44489a86988ab2652eed12ed51234c8ab3fdda11555b34618515bc1433646992c482abe53d567fa2a91bb656950959365f89b2548f3bd24f5768d54484dcb9222d511147aae56ed8aaa47f8f52b228a860a3fc2263f055593d07f508b3aa6f547854dea8f55d347aa756222aad098a4f538fd35aad1))))
(br 87
(br 89
(k 6 11 0x1721973726e45e96b94cbb4466ae51ceda5905494609a2465271ed133544422d32ed9b87b3b53abd14b4d93a5e88c92b5253a7146851c6f38a4a9d26290bb532d5)
(br 121
(k 6 8 0x242d51624548955a545c9829f11e2653a5c91522556ef222588a99de2548f95ac52e0f641d4c90a234526a485da5ba22ab4491944d82bd)
(k 7 10 0xc6bd0ef5e85eac6a68f0d15887b2dd7a9d1325b8b15e895c55a2d526e5891522e82a756e2c44790627499224e6b777b2c5e9a2122ed2744ccc64cd1e23e26b14b8d50f24d522ed1deb10fa3553ad18a8ed3bc82b4447823697139a88f1edda888692020fe6e3beae731de41a274b5baf512ab)))
(br 147
(br 106
(k 7 12 0xfe4bb0ccb26279b4426e20a9a98e468f6588961905203234d86326aa6bcc808ea44b0d2ebd18622a4bb0c3b586bfa4a221134dd1335535055ea2c1ce46524bda586899a85444de19a6f444fe275110fe405124eaf57eb3)
(br 92
(k 5 7 0x88a7c25d3eed08d26465c14fe16735167053a84bcaddac3)
(k 7 13 0x2c4ed3cc5b962cb24620d4b458f318d2ebd1625b823e2aed6182dc974c962cb30d521eac11423055a5fa56c34f81cd3e5fb0d66182b72c5a217e8b17e9709e9ea9779a7c48cc629a977989722d868f0b73f8525531fb2c9e91295b0c368f660912b7478a6a5c9ab04c32cd3e735ecdc82932265055b89f3456216ecb768349ecb70f68348c4b84dce67b25dda9193748d6ecb29a41582f317e91acd7a9d)))
(br 153
(br 75
(k 7 12 0x444ed222d51864684dcff95b0dda58a54589aa445564843b4d5af97e7fcad86264d565aa40eb2f2fcff619372e490bfc9797e7fa645c9967faadda334a4bb51129e4665ecb6aacc232cb76962ef26e3cd3a6a85592b61d1d5f24a8083bac4891627555d3d1e274d5223375f82c66a88aac292779192388d144d60288b565e13acb0a14391f353b5de2624966aa9c8dfebd)
(br 63
(k 7 11 0x1ea4f5375ec5c6ac545eb041fed1589253b4494ef47d14ff5e83fe6291af5aa9b1622c4d554895cdd235e847ac48ca6ebd77b2c888ed3551260a2a256b94dd173fd2a4dc65ae4d53fd5230423d63150cb9884da448b8abb5de3fc5fcdc9b9aa26e8b7fa246a9ff23136c15eb0c444ed9b8ed5c9117f88d444cb6a8888a176cdc9d35491bfd7ab3)
(k 7 10 0xb73fcf51124d4ff59a642cd159bc443396e618bf2dcab242285dec3448ab26ec32fc26ea161bbe2a13a7fafc9b9fec32ad66ed19a1fe5facdda88b54514d52ad661324dd13313051e0b79ba249d5f9314ddfebd)))
(k 7 11 0x1870535491a5eed18655962405322ad3e53d2f27c979de922c4588ff3ab0d433526a4d4fd618c37f81d5fec32adda2cca49dc3b5871f6ac847985cbcd325890523eed55bbc54cef4e9aa0a1a4c8d1e1d43a9941a5829d5983066b19153508ef58c9447c85e627ca4cdc588ea9ba3c808ea40512d561875242479de892468992347ac5563f490aac224751dd3d90b0dfebd)))))
(br 126
(br 93
(br 94
(br 127
(k 5 8 0x4c4948618718689d89a95079084ed9c89a2c2dc6941d4e634b)
(k 7 11 0x1415281c4eea594844a9557631562de53510ee92a264c5a22961a0775296f4b908ed1dc76acc7e9d0ba089559872952894a62895b9291564ecc60a4045296f512a7312a298bd4d19bc7c598b325ca54c4ca0e2a50e25d16e529de5212cb711252d4138a961a7f0553d8992852e21a94954f5838712a4404f699096202655ba2461a262a3139b96326f51a9946628f))
(k 7 12 0x8f9417a91f9092a54a6411283c7da3051214051f3d495106548f51a517074c855b460ab7097459512a47fa2c47cf5869fe974c8ab25e0ac320e8a8ff2dc992ae62262ff2744c5fe8b9085597315548ff48566ed0a7a3f5161a822acb90b961ca42e50a50bfc94956285ff410ff1eac3a58f51de830d458ab3fcc31fe378b923eab3b9ea8b5485ccad210f5284cba0bfd66a5))
(br 87
(br 89
(k 7 12 0x1174848bcdc4cae42964e2961a29498c1652294ed10152a6b2725242a6b579baf44c95a1bc7b3351268941304d124e9e9a29aa44ca2242266e7304491acd25ebe2346f2f5499bccc1c4913f9374f4731951327948790f2488e2a726619c7b4887b1bce27f052994de19b332ba261a2925466a9110a86a6b011224cc8572c9)
(k 7 13 0x1053b44e85b8833d87b25ea69d1822256f29133a396f0da0849d832982af43453a0715ec1cc1416522c67320eaaccc1ed4e4493a8386b2408344a556e29592cb1925e83caf44e5074553d48c5ca0c85da3249f2541eca538af43d992d14e9012029a9018691390a2c82a5494a6a45e8280a429882a65183d0501485319994128628c86aebd16e828732b73910689a671564b4512ab))
(br 147
(br 97
(k 7 12 0x2ccfe790fe4c5da8b13582b040eea52f5163048b84b88f529dd1f90a2c65accbd3a84f88fc845cd24ee5ea9497196b309f8f9965eb04ff2914a25ca5196b32f4ce2947514a23e7564c84598bd52c051632c27cd21fca55ed2d830d)
(k 7 12 0x32464c34a93444b84baf6528698c1d5414151627d9219c50912224ca8b0cac15e845982bd12e45982c98683b9a2c92f53a8316e1073bd248690d609a2f56487b25c4ea0216e9d2eb057a730952a56e6488f11e893044e9133d89b609fc1cc8360a5d7acb0c19489f1fcbf4e88b3066a0a11c652296714e9fd4a1ea5e9967f048ca448c34fe6705e95cfe3d4de8b1967ab0592b3))
(br 153
(br 69
(br 127
(k 6 9 0x10d345212428919244d3141d563248559cec4854aa1141959372830d94bd42ccc125e4a26aa1166448aad19c8c194841e9f4b5564227537252b8d2e62bd)
(k 7 10 0x8f22e5b8b75eafc3f8773a8a5a0898a0e60d056e48490c54a4acc59bd59220e4dd04978c32de9f4b26a5bafd7b291ea4ee6a25f415287f20e529dc17e69a6d55415b8cd182b711e30cfe23d2fa0a957a1662f5821dcf58ad3c378a52cd493b9417a8b325cc15ecbd930d0f56497b37))
(br 75
(k 6 9 0xeac313ac9065aadda95196a90868c17f9d5862e4559fe85284cb768afa5e7fd4426e869bd96c164acc3a97e7f8bf4bea2196871feab4e90d4dc8f1672f3fd82bd)
(k 7 10 0xa522a5054a68b2490a568b8c1324a0a961a324a51834b949febd26e649294dcc15eb2c549411fe5caa4bd52982c30ff468ff768b9282ff10ac3528a526a0af4b52ca41e47152c3452cdc95bfd7a53d4b1235f17b3712218c6f3c88d60c34b90f52f4f260bfd92b3)))
(k 7 13 0x7786b248f84fc86865251f89aac4bd21768ab172853d592b312f2e529226ff9a84a6928fd44c19091f3047586b0c186528f88f4a54f47cff18659cbc8f91fa48772ce5e551565998667a892f2fc61a3c9f055a266244e42ff45844c04559666128455967214e8ff54cb311a3ab0d82bd)))))
(br 138
(br 93
(br 119
(k 6 11 0xcb2e499c3498a23370cb2869a0ee86d2c479073776a2232c41a853782adc489722a4b9245da529050ce47cdcb95086388b0c26e76d451e52499b2e1a0ea829bd3ab120a589da414ed29677a4a22ab)
(br 118
(k 7 10 0x2ac8cb549ba4295137a88a7aac888eed5908ab11ed515188cdc1e622b9958d52233745aa45c86f2fd3a10e21d164e9c5aab30b3a78a50a53c8a5389dccb9093709dd449d3b9eb4f4bd2221448d277aa5493a46113accbcbf4e9dd630d)
(k 7 9 0x222b72963f97ea51112ad52275a2106a49de1ab10b3434d19d855a9455cd4b7a481dce30d4844eb4632d5186558ab2cd0d528952744eb445f861d44ce4ec3562f516e275625988f2dcab129546ae55d63a4b55a305)))
(br 87
(k 7 11 0x2525cc1422ca786a942522361b4b79a0ab71e622ef38693e4dd2909b3c93b22c7b449223cd1b0d59b2486879c353e23c658c679c35deb108d5b886912f35285291ab311a45bccef6a90d2ac4690d4490d7aacc44bcd924c4a11374a937508d54de63170d52e662ef1aa55c85dacd)
(br 147
(k 7 11 0x354cb1aab33cc5b89b1eab36485092eb36a99c76992284b36a95544cb9142d579a2c9496e14265ca5863ccd1090a92b94a5e68b528f532c79a7d6222e86bd5921923facc9493545a7cd108bb0d1e5ca143456e61a8459b2e0ac1)
(k 7 11 0xa5354f5172868c35086494b0d7ab044a8b38b8d5869a2355de21a6aa6cabb18971566a96e6f086bd592285aa5b9fcbf3bd161de8d116b70fe68837a3277bcc3fb0d16a519632ddeb111a434869fd66214f545b258333))))
(br 147
(br 106
(k 6 9 0x17a5b92e57b2c1fd523cd7a57a6c26c9925d7abb10131a262bde68b13618cbf1bd2e2848093652d426721a793f8444a12b9fcbf142889bd161bc90bcc284f622d4a46c055eb3)
(k 7 11 0x3b4c93445989714d45a7de6bd107908f5689013d47aacd9248d0122ef51074187f22c672bd66575e8889ea52d5e9f41de72902ed32838388352a462950709fa5acc3c890a03714a4cea8c8d7a25c4bab70107541c1d232021bcce3d5161130157acd930d0754f9da11657acd92b9))
(br 87
(k 7 9 0x166c93545e9926a90d14ad53256621ac944c1c2257a1666f2dc328e2a56a87d1726aa8a850b3a287b86a2593010c92961a264a5948991164f566a56a8c919252ca4554b75e84caf59252c3512f3099558b311614753d674b3da8477a65aaed)
(br 93
(k 7 11 0x5b9da95156d108348e0e27a9ac8c31a5dfebd16e1694f506ff52bbc2f69620cab2fc3fd7b23278d109e21dfe98af432dfe26daa5eaccefb78d51febd4b8aba9683132ed12a3bd4a3bd32b7091a5dfebd0ed4a932ab12e295664cb54cf511114b88516341c7d1106777a854a0ef52a0e694456e10a26542ff7687fa15116a89720e7f10d2ae0f1f1574bd4b4bbfd7a8b)
(k 7 11 0xbd27cf30778faac528b36a889aae3e2acf33fd7b510de4f95650876aae3e3fd7a8b06494b0d3553617a6aa6c43b2c7faad2e2523bdaa9b13248d0e5bb2cb31291de5eb5536284c91aa7faf5664bcff558ef65a5ea22e45b94a4459241d7b0d1113b4deab03acbcef4b8a72854a3bd2f5987f2fe0ed51574ba0e55d412ae2157b5559bfd1733))))))))))))
(br 102
(br 100
(br 89
(br 69
(br 85
(k 6 10 0x25f213f41d4ad7fa5e2fe2a2fc484eaff1263acbdfb330911eafd3a87acbcff53c6c3d4de5f94f121afa672f49bac3a8ae4f50d4666629dfe2457ef7)
(br 121
(k 7 11 0xae121af8da932fcbc0e293a78830d593d7e42574ed2075f1294552a5cd3cda55c2b8db4f093909219e8d58ad7dd66f26e9389549486cde9e4344352149942d5af9fc0de8528636435292bea0c852581bbc49865448890ca448e29322aed3684ad0a568ad294ca931023bcca899091549ca5ca44495a1954b0d24293b54feaf)
(br 94
(k 6 11 0x832b875840ce4f736a4cbf2f117a59179b8b9af95f3d96e135819d7370ce3dd7c0a6a19b9724ad3cae7f089529822145c8ca71498f6af09b284ca0e23dcf63dca6932dd02bf12a5290aff)
(br 58
(k 7 10 0x20cd52e4529a43d84492ca537a1457cfe3797e3dd1b7fc442b62286a2a1de951de520aeef21a6f22286bfd4a15abf25290bfdfb03141123294a89541bd41734fa586d4ce6e12a40a4247436be129a2bdcafa33030b7238fe4bccc40cebaf92f217797e434d52e4de93)
(br 139
(k 7 11 0x7f3d419cff032964de36af2062fdeab70af999d68189bcd43f8ce97d2c7796e659485bd2c4cd7f5326681cdd02255350afa7d2c855c94b4ce1a9312f9090121b3b0fe7ebd64e2767a913126b957cbcb79984a4d533a84256526abd5d6112672dc5b8cf2926e9aa86d581850bb45290a819ea4054257a26366f)
(br 40
(br 175
(k 6 9 0x14c675295c3ad213f512494ed339bc2252a9294e7b2424a8769b49512a90ca4ca5152521502194955c85fd2c3d903494ce609be1a93)
(k 7 11 0x2bd122bca13f94e7b0af97a4c768ed368954188352c56afe66b72067ea428d85095e7f24e4a224b71131b998fd46dda6f019e0619c6d5095ea52b8bf2067ecdc4a86d5094f4b3d853c0c4abd56e07b509fc2e95a4854a3d52a893792f266b712e5f9519bcd43d881a4265339bc7b897a9efd868bf3de0690d2d2729))
(k 6 8 0x142578af408a10daaf8d95c50889284ba1de90cbd1b569bc5095e3d64e2fdee24e6f1fb3708937d7e067b1ea12a8929e06b7)))))))
(br 83
(br 87
(k 6 9 0x1c4790529ab193d506a101d9bc7aa0c7ea1e7b8d820cf5724547c8b230cf4273358d8f987c6450bd5aa8d06d499213f4f61ece689)
(br 123
(k 6 9 0xab1458ca524a4ab9aa842967a294958684fc6c4f9ccab9ac4426ea1a7cff94c0c1e5264d51a4a8258f67344af4338e63fe06504892461a09f48c344f9cc48aae6af5)
(k 7 12 0x890f5938ff819fc5097a7aa5c909fa07aa54a16a9fe4e254892461e224918199c0bd5b9fe66222f5126979382367b1117293262a5af455bd61e09129d3c3f6524a62a4a54186a2486a5298bd6067906f3fc5b9fe6617a25deb0d9385ea5e1e2252921a670ef3fd124d5224a9ce06c11061e4de1117aa5455a44ce2ac43e22950c64f8f555a441d6061bdea18c7b5ea24e62548d284f5122ab1fe55af52f1b)))
(br 118
(br 87
(k 7 11 0x878f69305d4d9250cb2149af41fa90a051b4d8614f86549a1432a2421ed58085912649093319e6354858bce50243d1b30a349da329290f27a8acce2e514f70db1510afd9a831d151b10a8993d26b5642a1)
(k 7 11 0x1227ea43511422e4d5498ab8d5af98cab4bc934bccc929394a84a89b2548c3c2ad1750848a1f177a8855e843ea6950835e92a18cfd42a842ae762ad427aa44ce18cf327aab27a79a84f5145448ff4f4eabd4bc6c558f32be79a043fae43397eab49877c65151e655cd54223655cd5ea4d42247f50c657af7))
(br 139
(br 87
(k 6 11 0x50d07379cc879372e4df3950857129509bd3622a48515a1a0f4b4f9fc39936455214f87122a65214f523686a94de8914b3390f3f51522a7e9966e1e48d15a812265222b4b0df33868a7a157293)
(br 63
(k 7 10 0x129354869ab272526abac35513030d58790d998b9355d64cd754c57a1d7311d686d05ea3544493f29819e414abd285d649473818eb2f457dd699bd43aabf0394829a0eeb4cc29c0d7212b0304399a85ab5121e285d62f6520f5a5c9e1ac1)
(k 7 11 0x9b2241726f3c98293102488613c90a9f13e10f40b043793e79498dc2ac9f5e9ea3d636818f546e1e730878f537a5443dea81a44ea1370f2066f44854d4f57ca7d2e5217c6f3be6e55bac1e652474ada972924a7ad4d022eb3955c3d2667)))
(br 146
(br 63
(k 7 11 0x912545ea52a5142428e213e912145ea94a623438a947aa541f9e64a4a6a12a8bd057489d7291275092ad533d44434f3b28eb9d90d889ea12a513ce06294615e9e494875a1f2950886d7c50ca6ae3ac868a124ca65bcce763fdea194850cb3d0ca8d1d64d5424d9857ac11264f91a4a535485422428698c4097286cec23607290d593bccdeaf)
(k 7 11 0x23446cf440c9746afc42885579032bcf29b29e245de29481254bd25240956156855edd4c18783bd2267102c106a9bc9f819294ecbd779e5d61828d1728510a469bd2e27679a52a52342e50a4cd0f469855e93))
(br 153
(br 55
(k 7 12 0x4051345449bbc254fe4bc34289414c4ea2945ba5653030a2a7af94364e4c5118a84ac0c4a92f0d94e1c398751aaad09aae4aa934b8511c483a52a12422b4f50c2930b92995aa194954fe44425607293cd441d4ab42895284e62247a9d52f1b126252a1398931fe4d652a13f8a124cf54bb043f9264bc9b9aa868febe12652c351b2e6762349a93732b04435125d2b652af)
(k 6 10 0x55bdceea1085808bd77a6c7ba4c1ee6098d424d5291e486b045750d4d652f7499fc1fe5220c7f3193608eaf66e869aa226523f17a41cbd26af))
(k 7 11 0x3f607290957ac9c93a1e3e5d64a60623b0f49c94bac93a530333dd4939274843fca6062348375d441f27f3d64e8789f24ca1758754a606c112e28503041c867679a1512214eb1b0b97ca422961a46cc626f5d2050d486524d49a9fc94c0d1b10a44c85e6af)))))))
(br 85
(br 117
(br 139
(k 6 9 0x11f1164daf44c9224abd44e55133819d428b0a133a54de1638fa2cbe0f2f587a4c284953791f2f93e9d)
(k 7 11 0x1262666f4e91f4f8931274f09ed76bea0c7d17210f21dc5fd4d3a13abf0f22fc9f227214ec94c21534852e750f27ba4cfa13abf1418fa9f2112647cbf3acd516bd1011e67a2768a9a8750419726f318793ba4c22677a2a76821072f4dd1f26e15c4ea0e5e8fd0450c533cebe4bd1f2bd3d1613a7722c5292a489533c8934592f7b8774e9be66f9))
(br 123
(br 124
(k 7 11 0x21425e959aa2a8c9c49aa042bc49cbc57bce56918a528a618cd040e2af99a1f3126614f319bcbf4993326a98a329ebb50a910835292a4f53526e9187797d14fa25c952454e17397d1491458770fa970de9112fa2a54798a64653d97a2e6711)
(k 7 9 0x4549887ebb60f530f683c4c30aae3b5eb23131428852267d9a83ec4cb93189f23a8aa1e774acac2670712697408579eb69296824cd070794a916a58884a9174f14a1bcbf83ccd230d0ed4a94e2049ead3113e849a9d4a27cbf475333b6463b44bcce0ebd))
(br 135
(k 7 11 0x7a89d57c544c89cc55da45498bd62e90a544994e2543b4ce53a6c54cce93276460678ba4ca75289ea82909267d28280a42ed0ea3eaa6a74baf426293254e64b885244918a731d7c53a2e3b647753384de67110eaa2d048a9db3904d49a0224c970fa9153cf43784abd44889352cf54f313c88148c5e95c9dccd3a2669d0711f57a10ab940a4d5ef9)
(br 141
(k 7 11 0x7523e57a74508917a89b2755f1723e48e2244522446424ecf58ba54266a13d4af8a8af5284063e8895ea51ea57c561a4f4ad23e57cc420cea13d41bfd4ea590a2c45c57c86622743f66aed83848c5e2a1db3514e285db2191a7c539da908bf14e76a7e4645caf8391729caf12a508ff53a2d4a494b91da951f47fa9d2ebd)
(br 87
(k 7 12 0x2844acf92671740a744294a1f28502abe4855ca04992952644c81264a17692509b8bc5441af49f20229501495e6495333b506454f94c47b25d07899dd3b210bd3e5da21ab92f5152944850a40be526fd)
(k 7 11 0x434f921a7c8815ebf43b93e4c84fc7c92af6a227c44cfa929da4c9dd3a0bebd24c29a86899331f45c8428420e5e56c84de0ea53c85fe0954295a6f3fcaba5e29dfefd7c8254a1244e25b830a4ca1569bc1c4934893a50afe2a1118abe4a793a50d17210de278a89547512590a74ee0ee88c85172f17a5449d2ae8b90bfd2f33))))))
(br 77
(br 87
(br 124
(k 5 6 0x850efa9a047ea2b0d0619e901a2a2a9d04994f334688ba053ad5)
(br 119
(k 5 8 0x12128b0f21e46d2143d13312363d9e6971018d9014650f0c679c868a4a66a14e631e481ca64ac1)
(br 94
(k 6 11 0x11b40d0f065aac84a090a32bf426642878405da6510653bd513310817694e9708bd56022aa611faed41c1c09e25995123e9333090f21a633f4e28087f1293090d4a4fa939294ec1)
(k 7 11 0x2e96f2918c99112f322a4552519582306366a87141c80a2424e4ac140c5c8a8fd46e2e23694a0e6a3b52511b42c06429f0f34ba0e4862a22441a4a8160c3424aa2d3cde4a61e28a7aca47ecd49ac849a9eb3144838ccd1713b2529e2a3f492ca50d099a250692a058303))))
(br 94
(br 78
(k 6 9 0x11b1deeb12e3f8ef2fe365151d0f7258791d22e77c95d76b28a1830f0f70315d30bae4b29107998ef8d8bf1fe4e17e8981845c04474c2ef0ca3bcbf30c95d7551252144ccae3da260219582a5)
(br 141
(k 6 8 0x891032b8993392e22516a508f95d1618d2e43c318f6ef39a9c768eb1ac28a8941995163ac7689553c8ce69f)
(k 7 10 0xc32575a7d2f12575bbc475254c6eb0f0eb2dd1660a044b87b3f8531ec972663be064bcef759cea220677a84970ef7594549575879ccce16f034c49720640ccaa50ae106399753e102bf5bbad163bd352948ea543290230c944aa9d8329038a94fe4b84bc9c4454152c0cce1124ca94f925d164cc27ca53fc9c99a4a29d339a832a2461a0c0d830d)))
(br 91
(k 7 11 0x11123e889eb2712b45d2a7c8254813c93a9377c3c8793e24729778d510f4aca6221ab177abac103298784cd55297790f254ef0ef256526ad45223e4759d48b97e263293f63e77a251643432916408671bd2b296089522e87925779cc8a88d23f65928eb454ea8114e3a9130d1333a91544b54f228b2921b4145c48d223bdd62548187891bbeaa3cc9445460c961e3acc177ccd3b03)
(k 7 11 0x10a509fc12a7f86a4c45a748d92627c45e3649e1a957a84fa44a52543be770d274295de4f92b2981a9c8b8854f86327c8d9164ea0542bf1d63fa1e2044b94449a06c1378609bd161d687a42751fd321164fbd46a89722c7f99a1ef909537a3e4a49d878734fc0d4e13d6092f3310a50c6c90a3a30449c867b0f07f9087f19e4660c0c4d6322763a102939ebaddead))))
(br 73
(br 87
(br 94
(k 7 13 0xfabf0fb2b494853d41ad72485062354e1de17ea70f10b213e8909fa8b1faed0a0bf51676d14909377ea147ebd5135b11622532224224e30d53a94809da194817a8bf20c4a5ea6d4cc1c48a1ea893693732d16062743b4ca810cab9908b91129923ea787cc422471528892e50a435eaf910d53894cd446486d3e072524a9ebd4fa1022664d86bd512c1)
(br 64
(k 7 13 0x90915819de1f46731d7c3e666182712b48518d160909ee6a6abe492b04fa3bc2fd063e912f976cec8a87b2b5163eca4226661eac11353d682f93e9da226890fa388cab91f24d4d590a2aad45bcc1da9a9eb271732110a7ac3e627c838ae4ad8a8ad1ea89094d2d379a9ea7d60c5c909ea5a4ef0ef3e913214b8ef40c6a9722fcd644c866299)
(br 79
(k 6 10 0xb913a5ca1b5f0fd4951581856912c18693a455733b24a5c95a195123eca44a50d448fd4855a4557317)
(br 69
(k 7 11 0x11356bcc90a64b8a6a7c9150f999bf62e40cfd4ccdc26a90954a54486094a8ac84305153693530515909cd5a2b4cb290895685529490a25330d0e2798ad1c532d521a90881cd52198a2a0e28d0f39a9f479a15f2b9)
(k 7 10 0x15a4ca5c1e54ea50712b61a14e3e93338a34ad6a87d21572f90ce15ad59d9e64550d8b93114a6aa8b0f13226441a9d4b217788d224ad1bc4d5827d26250e6a94c5c868892b652a710d5284a66a7398a66066d)))))
(br 91
(br 117
(k 6 11 0x4bd4fa5a1e770eaa28909946192af4952664ce8a22d2a3ebbc43e06778b926e812762e22e89a6eef45ab48b8ee26f17a791797903879252473577a644d49ac5ee61f6461f45cc5e969f)
(br 135
(k 5 8 0xa724a992524c9fc2546d5385e9cc814c99c5e877c8d32793047c88aab47d409174a876a557a9d)
(k 7 14 0x9d8aafc2762a7c9827f22e5e8f99c8c186a460ed4a9e47ca74c14f844a641f3379ca1a7f15a448fa4dd4b32a7c2e55a1f44c57a654f932bf45c9c2766e8688b0daa72469d10d2a3355152591a663e4dd4b0ae8c19a984459946d9b93148cc18fca44488b3e8791cd4e4c64abd07ca2a7f9b915a5c5d3e24b3124a264cf237788b982812b493a74172408db234c93a7f060ccd3a2e55a4ca2d7f03)))
(br 95
(br 69
(k 6 8 0x429949d16945502485aaa10f593a5e40e2e49c7cbdca2c0c8accc32bf66ead1ee7e85590903486624352113529c0c9993581c5e2a454f749df2b9)
(k 7 11 0x13a14d4a60c3452af43b9f28b8f7270bd435fa2f44f9f4993b64213e7d3b4990631b532bd9383bbcc5c93abd99a5c275f213225ca53e4a69d5ec3ca8829a94f243582182812f53a48ca8ab4949aa2661aa50a15e917265029d3fc0c9a8b92961a1f44c4c15690d52ccc40929434da99818a09db3b3cdf2274710534b89a9fe467ccdc28b11476467cae57af7))
(br 83
(k 7 10 0x3bc27cef818ef3e49587903254ef27dee73057909153084f9de734343be5286c84a28b2064c5163bd1f3dc8b0f244a5e1a27c48deeef43ce6bd24e8791f43e06242954bc4a4bd7ba7ce617a9709f47d172715749d3e504bd8fc0c9786d254de25e734fbde1ac10f227cbd2b4e6242ef2f52e24e7b13e7794c3aab516b9)
(k 7 9 0x2561b3b24a5092b2945c4a49d206c1a08651de514586093b033ae2ead1d68188b9d8b0c0ceb9488b22a97115459154ec0c8abdca613b410fa32a2c75c5d5ab924a768897e87b30476a5c194b93da2e4e2e47927435a628b13a39b06060fa459ec3993ac1758509233acfb412467cbb5eebd)))))
(br 117
(br 91
(k 6 10 0x9922e879025ea743c98245cbd4ea7c1224492a3eca4bd4f892c0cbd4e9ec24e2e62f03112bd4f8bf1037a87f2fd7b374c84de5227cef2feab0326e172654f9335faf53a8b)
(k 7 11 0x5e827532bd24a93a6e2f53b0352a0c18c89252204b931c8444c0d424ea2c5089d22d0618d0313a835f84ea6481a268b1354c8f58b9cd5a1033c9828305d1ecca8b2461328941c6c46cd63dcc13f9cc4583293321a289945e3a27a832fe4a9d5e87b91648e363d9ac1ee994a94341c459ecca7f05e93321a2a2a0f70392a75729f))
(br 121
(k 7 11 0x1f4993b48197a3dcf92668daf49ba4a274d54cc0d4a83089819212069917a819457c9452558240e2a9d45adc4e92140c909dc909f6821213ba764a14586bdc948f598a4b030774e913214c92103ba7642ef7683bd427f2663bdda891024cdf23b57a4947ca2b338187b77a7506184304a594841a961a262242a18ad0c836a9fc226266aa6d11789c84e6294ca19438906f52271540a2516af)
(br 91
(k 7 11 0x9f26420d3e6d0654fbe48bc548a932750ea236322347d3fd1f7a91556a9c929f225325609178aa74419de22e6f2628bcd6aa4cd573d42632737a3f454d480bf68222b3310d7ec85352b68aca48fcc69645d15266489338aca486a2a7915a8abf66e89)
(br 95
(k 5 7 0xb998ab41fe2a3550144a845552590845d338aca4de9d07ca2ab93588d99512253212453a9f)
(br 87
(k 6 10 0x5c9aa8a929264ad3554a7f29c4a4de22b374a46f328f545502890a736a2a29d4a448a514153e8a899082ba9c53d27a0a6e897ec6c9b87f121a18e280a24de7b)
(k 7 9 0x9d14221b014494314c449831b13a24f4544cc506bd13a1fcfd9b8c177ab43da6a9283dd15f2274a794cad8aae414cad5c8ef24a4966e94bfcf62b44957a9d036cc5152991556ae53e14c47e824a4759b87519e96c114b4d53e485297f87e99c7ea8a538faf4aea7))))))))))
(br 85
(br 135
(br 104
(br 118
(k 7 11 0x11b2442057a9d099254e63ca7255632f90a5254912847a8813ba76871513a12a8d93af52857612a790cf1b1539ca429d5ec8c2847aa347aa463622aa12f411b395064af54eacc45d2a27499255f220d4aaf)
(k 7 10 0x26498923a0a54a91ea910b77a8989068d10298a557a731324a84aadc4e523468734aaf4f21eaf948a9c2bc3e5317a9e5321eaf948943454eb22a57be48aa3684c8d2abb1394c4a0c8dea474bd3d42057aa511a8e97a7aacdfe17a57a9440a464e51af51ea57c55f29d))
(br 124
(br 87
(k 6 10 0x204c695d0488a6440c5ced25e5044aa66564c5298ba4c8b83c94b3d4ae224f52b1ea52cde3216e9529452a06522334507d6a90a52cf45292aed90d4c9ea320e72b1dd6e1859733)
(br 123
(k 6 9 0x59ca4999964eccb48879186833d071455da2f6824cd972b0a7598ed5e93365c641bcb30d5ac94b3365cc42ff33266a2c8e7a4dc9eccd458c93d085166a52554e48d3299d166311)
(br 78
(k 6 9 0x45e63432664cadc5d9210ef194c8714850b571064ac769dd761dc419bc4199d673b16e16e9929e7a504a576c7c90a021e471988a29c54e24298d14c20bb38c85dabd077a089e8ee6f29c5ba6662f5)
(br 60
(br 177
(k 6 7 0x1f51722e32d327516e4ccfa2dcbf8b8bf4ca4c27b1113d5150b315ea9c9ea66959334ace64f45ed0646ed)
(k 7 11 0x1431321773924c7376cac5981cebaa2d4d272928731075a09da9ea2a13276a0531a2c8c446862cc77254bd27a5362aa2c456e16e889cd97331665692a4049532c222b732d2a61998750a6254bd3396e286671bd96938b8951d4388634192abb4c8a52b456a54294859e9eabd13d9489ea9495214f598865a5e66b353854e233d4e44acac2f6862556f331065052a2657e5ec8ddb75))
(k 7 12 0x132a91cc4ca5c548b70cb999845c9f4993992e9309b25552254b72e4e64bbb4538a9245da12aed29ccbaf8a7040cf63e91bb50612a7aadd3206198a54a51da810c29904a5314e5669327aa1b2e2e10ab3538952351976a46ea67)))))
(br 94
(br 139
(k 6 9 0xf53d9d617c7a99d669d0a1cc53a758398ce9d59adc26ca713340a74a619d66a510210253528508a1409cd66ed13a3c9421019e9eb4b4095d529d61439e99caf424409523cbd66293)
(br 144
(k 6 8 0xaf15e2bd2629441966ff4ec948f90a9ea324da9c4f4c628577090bb4092b1433d918735993d2a52e10657a0448c833393a232838d9c54aed)
(br 149
(k 6 10 0x13109ebd6227d0b34092e5788128576282812853a30c94a083a93acb256624c5fa11a9d285119291115ba0a22b34c67b090774652512f09a093d2c74d0ae4ad7622ed)
(br 128
(k 6 9 0x13d4e5db234a44b8a7a4d0212f41b1c949495d25c8114aa992a74536462ec49a5e4b090a7ce5da2cb395064a12eed054a0cce4b88543c8c54a967b1b)
(k 7 13 0x7d3b492c243ad2629d4a91a1216652c65daa11ea1841d5eb09408fd0fd4252e4950933acceb1097ac8d26528f54256e23e919eb0929b1902fa74919665299caf4089b1dcaf2cc578d92f2576d040f64b90a7d29e7a1265d8f27d29dea3d53d8483d525a085f1ee8a26c859ec8c42acc9ea8a204a91e64a970af8fa4a91a95db11)))))
(br 89
(k 7 10 0x13a32d1130ccc4cc75889ab0909b99c509ea889cc8299bb46a84ea12ed32c6a89176bd4e62944252665c744e92a50b54272933d502214f54891d50bb4cf17097354a55389524442a9452a85da4a4a5126ed4e91d3544abb61321)
(k 7 13 0xf51eb153ac4e95e65a948a8af52bb425d2394a2a15ef54562248d15308d58481e65288a953122292a13234c90945484c44506228a92e3dae4b77684245b94a776ac044ae46ff0775794f1153bd0d2b5dbb6421fa76cec3b62a24d4aaf32ca0a62f58ba5484a224c9aa12699528970ee57a95da0ae99bb41d6124c9db2313348dda5f1da970af4c8b776a9656090d0ddb153ac5799649a962ea9)))))
(br 117
(br 95
(br 78
(k 6 9 0x129264a523a1eab794a830d1ead10993454a8f840d04d17abe48692310a52a0499923419864a24299add161ea92a052325220d3392974909c452a469099da2bd)
(k 7 13 0x3e44de6a91a524ce4abd1364689f489352225ed7d164344468af9485322f5210814c97a14588902997c9e43dd1b888f346e3e5eaa48684c9bd457c89ba5efd9a92f47e428ba0845c845490a489170d135468f2428b712faacd516bd99879c7d111113c95248bd44d516bd689d420d2248c3c98c889ea8fa0d32bb))
(br 79
(k 6 7 0x9d15a214f54ed041358f9214d62275a0ae4216221e48d9d4f7274ba53c4ec943c8e6a70f24eb4646bd)
(br 143
(k 7 11 0x15f45c846a88b1de830d12179c5c12f41a8916f912318c689ddf2bb0b0871a8cd5165462e22e7323624e728b68845bcc79c84294bb0f333a4e73750a712e75889572ae4b94c5099d26226a194c6752d4479c6e82494a734646bd)
(br 151
(k 7 12 0xf5444595267a91988acca09199da232113b4e8a0bcd2608da0acdeb173448c9372831313359c652629459a4c2a495079a8a949d599be761a315515190f79a913a2d06222a2b31d4599a29d7abe492a2e1267922c9d689351333b984499f45d93ad10174f73bccc7a9a2833a8a5285764f12e5d8f519c9aa2d262dc689ea93a8945494d13d53a5fa09334944eb4646bd)
(k 7 9 0x31bdc8b7ca2eb912aa887ac5cf91725292b0d3c8934593d3448b9a3195053ab305492a45c444e9234abd56e48517094bcd2688c34499163cdeef95c88da14506227a90a752ae79a4c529216a915505197ca75674f)))))
(br 123
(br 124
(br 153
(k 6 9 0x94b2d4f03ac461a4f6460a58897aa732e332f0b3ab8715ea22ff0f3256cb4be8226a7d20c529c454b2e32af)
(br 160
(k 7 11 0x4ad2326a2331348caf2dd5c288af2f491a54c214ea52562214ea5254bd17e5796ce2095888ee5fa0c1dc614aabd0225691861949f4812464465e855c88110a510a2268eb11093204773a92a614cd14579322942552699126579968194857cae26fd)
(k 6 8 0x28a4565f19030bf47eca66e55c9bd16335d15325288bcc2524153ace6e1c4499675751488996918cd3c9589ba6b5722265a46324d4932f49e86327cbfa2c4646ed)))
(br 134
(k 7 10 0x3cca51965ea22b316632cf54889917a52c96a21674f3d62369123151326a97a41c5b14b3340a2220f332232548afc514528cb548e333888a52cd23191fa09d57a049912f28902bdb4853da54a17a610c2812ae5fccc5ebf56741)
(br 149
(k 7 12 0x141246d5091d464a48e1283af4990b32b9324f0bd4b8bd32d4a2f64628b1d4cd66ff0910e6a1768455daa15c849646a098491a0ea15ea7c3d94a8aa321ec97a8e514f6f3a0abc2f42f516b33d9232e60e27ca90a592af5e6bf)
(k 7 12 0x9e9418e92394911284718cd148389322d7f33252fd2667e888c1c57a22a5244fd5f91b4648cd4d133cc2d9fa3cd22bf4f83a8fa505029714ea526644e330709e20433a85fe4f9335fc8d7a17a88984a715530ccc913f43087e9cd4248a7c2995aa0830d5c41a46320c2549223b48c984e75791a66ff037998a17e8773f5524cc508bd38bf5161272548afd6735))))
(br 141
(br 145
(k 7 11 0x122f5284245ea977facc555da9f222809230d04c9729ea84cb7f89f3fddb2113d5d8671febb76a22176ed7ab444b86759880ccc9e0ce4bcd441c52cf4ce4bc85fe0d14ec857e1db4523b211da3ea5d3ebd)
(br 140
(k 6 8 0x1a2bd1334857aed09f2f452b45db311a3150d53b4d113a76af4e24cc99af45eb445ebb50707142889224ccd117e718383a92335485fe14248a7c4b92290bfddab3)
(br 160
(k 6 10 0x2644853aaf0ed57af45785faf48b13aaf41a947f8a79fe81a2884cd525514768ed84a03332481d67aff1fea7bb6424bca18a750996ff7eacc4d68a4d49acbdfb31)
(k 7 11 0x173070a5908a55e8f52f5a28315ef317a4e9424887545acc5e8812a4bd15ed152a2a05345ccc4cd162f5a2838387faf4485fe9d25ea799d675504faf5e621a68a0c5fbcd4a1437eaf48b0ed7ea7c7aa67170c246a22d19882be2e68bb62a5149109f9e97f011a2ed17e76bf56737))))
(br 93
(br 144
(br 87
(k 5 6 0x1428b1f3550ed4b93d3b54a2148fa56957cd044e9424c8bd1da7722d4b19)
(br 132
(k 4 7 0xbd4c44bca14452a26aff5ec8c4a97a97)
(br 78
(k 6 8 0x771f265285550951dad1499423b4d15ec8c4c9a26a822e0e715e8bd7689122aa29c5f31912e9194a48c97295da077a29c5f341)
(k 7 11 0xad102a51daa792f3fe82952468a94aa108310681255f20857cd05fa99132132768c3414a8a15e850bb43a91f39a644aaf5a2132f90754cb4450af476a9e4bd1f3fe829533d443e526508a1aa8ff16344dfe971da2b481285fea514a5cd2b53d2a53cff4295a08595bfc9ad3ec6f9a091f53ced14a2652e20df2ff26689c1e328b))))
(k 7 9 0x10d0ab8af99a849176b44a1a3291a6629d330934e92a48b465ef90a112a50cad7a6888aadc54e464ad534baf4d199c247c9552844584195475aaa65a22bc459030d14a408a550af48e85e9845f95f5398a2ad19b8bd17a86a9468d346892f5ecc49ea562f489a1489d445292aaf97be682fd))
(br 87
(br 126
(k 6 9 0x294bd26617a68cc6822048b9f3333466eed1f222a7cadc22a8195d5c8a8aba55f2d19b85e92a5fa948b9514a48d4f65eabbe68293)
(br 144
(k 7 9 0x8b1da5293a831292953af314a93115294f949d54256b927a4d9473ba752e1529708b50902a57692b2269d10a52cf42063eed7cd04294214a5388fa937c8a908322e2aa10fa42897928cb44daa99295db19)
(k 7 13 0x89cd4d104ad72bd4992b4ed5c4d42053b2b4bccc929da3b44d5da68c6451d3776a1a7c8711e6812862e08149be449bb5a34b10d928f976d143b66a8688ca4ced7c89d0957ca4da3572d868c646ac349bbe43e6322de6f2b0e232cb79bc5e6715)))
(br 75
(br 153
(k 7 10 0x3e4486aeb307959b2c1db21446ae838459db5741d724841dd263cbe5974f0ee5e916166b6c86a22f438acc809fb218489911190d448b23290c24ea0f544516f92f54e0ef214ecbc29e2243445c8422d0af94989d2af410f5a0bf49a9579082566b411d6230959890c8d7aff)
(k 6 9 0x3e4f509a903575ec247c9661da51404815ebf41da9d5994f4bc8494f4bc45bfe82b9498d58f9531673d1dd1d41c0eb133eaa41f52653ae57b21))
(k 7 10 0x599f2ab9e62ce9e6f212599f222af98ccbc8494a4a5f2157908aba4dfab32ae4ae42f9a0bfca182f6aaff1a2ed076dbd26103553453b090f53a9da234a15ebf5662de2a4548c838bd4bdaa9d40bf555e9aa8aa760ebf))))))))
(br 95
(br 106
(br 89
(br 80
(k 6 9 0x4b86f57917330ed4b84084d3dbb55e24d551272945c844e95e0f6af76c3c3b61e4a53349e6a203334944e95eed2aa94a2e420ae4dd0e40c9440c5c8b0898b88c9c40ed0325a795d4d4819b9be067f)
(br 78
(k 7 12 0x61206253033e4f301046abe62426ba819154c5f247440e6687c957a7123693a0622f2707992c0cfe2c2809e45361222f4d2073d80a2a92a349291740e0245e135599884a4c424feb787a0414b258c8bd24eaa2f481d550321)
(k 7 9 0x1c44bd1613612811164488b38a6c20489458268fe812261297089848814592ead1254448b9db0f0f3333f91127688c94ed5d8439fc8110e790f21fc891e6666f04d69e71226a317818242f3499bc87bb55ea5)))
(br 69
(k 7 9 0x112a11ea5eadc48932455277c9110ed4cabe42bb16e8491128438d35ee26515868af1329bc9c2666ef77c9550af38c642534b4ba86429315a508ad5b89d126ad081afa66a1099922ad9bade2a2bc555374885cd3e42ad26e8baddf303)
(br 93
(k 6 9 0x2bc99ab492a9490a64b49ee4c61e47c6727449abe420939d90f43a9487a42990833ba75daf9084a4d5a4d9153e4814e848503231065cbe53218c792448112240a666f0389b6a220d2590a654b03)
(br 77
(k 6 9 0x294af09d57c5c939ee2655ef915e15ef92243c93a3fa950222eb7092a2e71a891780a94db0303e9c449a655e22e819fd42bd)
(k 7 11 0x11b3dc768a5c5cfeaf03e5029d5787f3e42064a485330352a0c1f490a652e295ee5792113327087275da274794cc3c76932f7038cad323cd0221e9931abdf20f2990ad3e44ca94fe772467c9128106f2654a50caabcd5e6d8189d1ee207233f8f72667d0aa994ba847c87984840a5c5cbe4fa0e2792423e4e3194cabd7a93)))))
(br 94
(br 73
(br 87
(br 61
(k 6 10 0x18511296711fa8934446880a24d132ca44c8fd3cc34459da1250d4e5ea26a476d3372d25a5a3257b87f84845d5642253174ac48525769eb5387a04a2a129088b265fa4ac76d4e1eb9)
(k 7 12 0x92d4d2b07d959134d09bcce2e95832972fda992b0d74f81cc424a84ccd034092540cfd38acc0e29d7abe454c87c5d039b879166714e85f16c318be2d8fd02214710fa975cd0c44859bd50f425021f5721e44061a89101328d12fa044bae50a1126d18c5f4c9371f3452e4e32f2421e4714e8612429986917256973e572f3))
(br 123
(k 7 11 0x2161a4eb4448e52a108cd0dfe28b194e9c41c4fe0a6814b87d224d14f82fa2c474ca7aa6a9748d424443fa64194fed152cdc256a14b84b8fea112e9d9183cb44711374a4fe45936a10963f86e50d164e85a66e949fda2815984ea644dd293fb454b251434acca9290a256971fe46265f2b9)
(br 75
(k 7 11 0xb6b910d20909449325c892d4d42fd08b4250256d01495422953221484a4a655cc844c9422853a195723fc9d2569aae61229489264a12e5fb330f25c8f5495424349d10ab91729997832a842a8fa4cae4f7270a524aa12e4f210250bb4994e848542ff27495ae6130f)
(k 7 11 0x1a2a514214d4a791023894a7ca741daa53c8a50e2f94ec3c50a1a5c8a12644cc3450ae4aa0f64a566a10a676a5286a94f216691a841ed42b9848b70e3310f5514e268be443d2740ce2a514243d2738acd3a7f0ff10929a043a88184a75663e54f47c508b34086517c7f1c53a3e5734316644ade062741c4beb30ca1eaa1409727b1125c9324eade4e8b))))
(br 89
(br 78
(k 6 9 0x5550321092a05a2eb24e40d279088387841c95d64b07144902484f73acee40c26e6768bad0617468a941d4a529a0414e66ed3f95c908d175a7c495d60ea769c499a12813f8475d6999c433a0516b7)
(k 7 10 0x10a710ca80a243f9251c55e3ad1b55435add16811ee758309a2f711b68bad0a9f08b1feed4490922c848af90bb502970793fa2e3dcaf7687fa36869d486a24af081948af3de1a7f68a947689722d01448571ec1962214cd152ca4459254a5ee84a04fea1))
(br 77
(br 128
(k 6 8 0x5ba2c18d0286a148190d3f89d76a943f90324694cccc2266b74588b275db550a1948a548e360ca818685bbac40d5338a953b25)
(k 7 12 0x1128b11657d4c30868a94ea0f340eab35474fd465131b075a2891cc5ea45c8b3b6aa6890f1db2147481c654a9d030995122a4d10a54288b32a26362243a912d18683dabc5711652a244b9167540909242ed29419c7152b453a8325251c5727d23308688c240c344c90250ca4fe15f53768408815bbac20ce240a953b25))
(br 69
(k 7 11 0x42952508a95b9944d55250a049a8e2445424f84cccd6eb910248421ccd6e9d05c889409fe6309ba05d6875494216b75a1d3a2745ccc44e9722e6625308998c6d3e2244ddd644aa444a644ddd644a756f03)
(k 7 11 0x1210aaa6642af12f1b2362849f2964af7076a750914aaf908204b92764297242af99854a5ca527c5065e9bcc6362741fc9d92a94a0c7e06830993454a1fd420d7252e53e2642a294c34894c90d21a7f68a943c868d5454d06369f052aa4529c452a044f9864a2830d49455541869dc4854b0327d321dc93c0c9f68a7506eb)))))
(br 91
(br 129
(br 69
(k 7 11 0x4888d08acde22755483acdd5a6510d27caaa82ad3aae44cd520da530a6a6b5536ab52645c5cca49a8ad94cdc369669ad544ddd660d04ea554999074144a045149bbac2e48ac34eb3394a741c4812e4a2a75f20e337758a0855aaa051299)
(k 7 11 0x7f0ce2a4369a2a53fcdc278ce0a53c9bc6720d1211aa91124dc1bc34b466f0da8a94fe266514e22824a6ab3380881929dc4a6664a64a849298b9fd3ab312240483448814ea6c34460a049f4895a1827ca053a4248697242502991f22350245d0959a74fe93))
(k 7 13 0xed4e8d242622b3102689669304ec566e30572495159d91588a2c3b89d1f299409a21a49327452c444ebd5662cc9aa4c2e47c994ad09d609d4a0a65271f13259a83110a93283aacc554da4ca4d024ebd517270264fef9498f52043c9823d5027f03fbb6767aa75670f1167990114a4e916695989b09133892c34f2b322e222044ebe50d11692acdeaeb))
(br 118
(br 92
(k 5 8 0x27c22c1ed1557a062e27e6a046c9e6a8aabdf293)
(br 78
(k 7 10 0x68a144b95e7bbcc4ec997c8af3d5a2bb08121576485173cd5e4facc3dc1fccd0f5987f102af0b340c3e2e2bca5043ce33b1d566bb90901204204755d9c4997c81fe4af7040d0cff151257b93726f618accca09254cc85a293)
(k 7 12 0x27c36abab3344598b37c849bdcaf68a947b88a87f8491542418ea6b0c8516345ee93508a11e61e484d5526af10748d42bb4c87bbcc4dc677b90f4cc50c855eb315e7b93b132af7caed4a811164b8971f268bdd4a22d0f08b50bdd660d1116b349a8410148676937ca9576ff)))
(br 121
(br 82
(br 155
(k 6 10 0x689ecb31f24c8889ec5a61a545694c64a88a4da2f71f268901284d159bac1bcfe8b8a89fda24cc1bcfe2a4814ec941fe522764ad14189aa1a4d4f98b9fc9f21a6d25298b452703)
(k 7 11 0x125046943253f9bc759ee40cf73fb4481a4a1dd034c8373dc7f06f92c0da2830fe4c822642af8b91b3dda27b1f29087f2be2e3dda240cf9484819eed14e917242991223cc94819257bb461a931018193346ceb09d24e9f0392857c350304f1fe06434892749357c5c4a50d3f90d498a92053b25378af21a90c6ceb24a8bc0d3213aeb12992bdc16741bae771b1064a494a764a86c0da355))
(br 76
(k 7 11 0x102a59363e526af4244b95f3304fc852e13e972be631b2420e244a6c1b55e9398857a0449a7449ae5f3031698691d42849cdca0875b4a066a40d0d3e68a06d819a33192bdc5c8889021d61a1dcf540d3aa9418f528536eb)
(k 6 12 0x12126e3ec6d0906d2251530460cd502889f2504469073727c0ca292b4de1268836a06811228d26f1192bdc1067aa74850b9419f68210a40a1af71029d928c12ab1b24af7275a2eb)))
(br 124
(br 82
(k 7 11 0x6095e7eaec275764f4632a72957c9c49bdc4188788897acca1a0e76eb28a0f329b59212427eca6870309493a938790f2434b21a935789b13a9314394a6e5381c5c20481a748fa230d419362bc40dfe7123e206221034381a0d7643481976579ee570e29d49a642cc932be4e2cc94932937b857ace1e2528314c671439487f24e6f1581841a44419664a6067f13d435068f91581a75d6d1)
(k 7 11 0x7ea2a3aa4c102505729345c9c504d14994588bdc41966106758f81eceb0d1ee45ae622435450d1599069d7abac3e9321728b298810c12452645906ff1264c4ad22aa2a05173711641a7449945454484a67545ae68703))
(k 6 8 0x4344fc850f21af706d0da5ba1c0c1c5824e86d16c2d9edeed109d3786346c7b7bacc889ee26493102838189313b8d9bd66bb)))))))
(br 135
(br 91
(br 60
(br 89
(k 7 11 0xd123a8aa02691027c9aa3bcf9758276cb173e4fe931a214a6aa1df311266848738b8d513a737786a94439c5df2cb09d9889d809251024ea96821a2516668745df21442e62a3294a870b98aa8a758894b4944e92a6112a4053a6f039a26b61beae1ce96a7948874a46f20317495ab03172448a72254a0c253a12672567f4a9095048ea4a84cc53abd)
(br 129
(br 77
(k 6 8 0x1d47c91a3a93273141ab86f2668a0a725a986522e4ca552614afd5148bc54ea8114a14b2522f1540945455f29d)
(k 7 12 0x224ad1024aa745c93aa713a2a4bd539327315220c6aa257a4a8831dc95928b92562e0c15eabcfa2a48faf495538369d725256954ca4c4947d22ad14a86f528ff5393d1f35d0f9998bd53d144397b2512a40c553a29c5394c6892a40a0d32bb095225521bd4a1ed3a3fc9d0bd449cd4e0e6418ef2514a7cd1532cb))
(br 119
(k 7 10 0x14d4ebd13a4c9cc3d89d24499398951daa526506bb145918831ccee07e7357a6c24a7b9189d1f29b264e62526aa54a526506cb102184ed3284e8c240c752a3e47d17aa73b68a2525ec8ceb928cb55e2a4947d3b5aa93)
(k 7 11 0x2eceb2a6d119613625577112bcbd0876a92a93a984e92abb0e69b0d58087d3b4994aa4c4a9a23555376932832664cb2ceef917a9292a13a4c9fc7b1cd963e4954d8991aa2659630572a91da3b63e84af426cfa8494d505da3e4ff205329549cac4d8448d57c9cd961b4a924abd17240536810c1a589d05bb295f294d93184a552717))))
(br 70
(br 87
(k 6 9 0x1173bc44be48304aca5124ec0c25481c565240d3a9b0819de4a9f69a1f46d0c13ea5652504c112b0926e2e21230cc430aa689252c10c23ebe57a93)
(k 7 11 0x9b132529fc498d139aa481906659263986594ef913665926ef3452214ecb1de3f552930f9345229bb199c2461cd12a9498aaae517344549cd67090bd599362042a68392aa44da5526c101de534b5e8bd398ef115495030311260af53645c39bbc204f68a94b0365826e2e812a45c87c8dce260af5264c43ac041eb173fa0453931504c2bd22ea50e63f94e8e87399ca5669d))
(br 119
(k 6 10 0x52abc48932731a2454c22aaa926433a967a17b2512a528ef41a290915f1d0bb49c96a6810992952217a9b0ea5ea54a5608931a28906134502952955f290a933854a4d5ed5)
(k 7 11 0x5493252c84264ce57be4425524d8f91f244af4e605cbb5297c97a93578bd182d10a52555ef95dd4c29df26886a8eaa9256123d4f92f582b32aaa0899398fe2a4a52645392a529337533840a4c68a24a91aa2ed026888144a5468a955e14a4aca4b922a4f5a207552cf4f5a087a9369392a058303))))
(br 94
(br 73
(br 80
(br 132
(k 5 8 0x1415349b9217f89d204732ec32a5ea72514d9b84e99c732eea6f5)
(k 7 12 0x2aa14e7aa29967f25c2742b9864a3dd32485dabb232948f2338ed0a7530a63092176acd3a27b1d4a459c65ee0c29d14eff60d2c4e83c8da4ec94a64a511309da514495ee60ca4948a6485da9d5d8aa93d4e64b2951477b55964320619c9eb2ec614ced4e9831f077bdcc1a288b86d9299c19ddef724ac194861514f50812992930c9419c7f59bb53a9b))
(br 60
(br 136
(k 6 7 0x1453fc9eb542e4cb9e8b98fcac14f3d42c0c4256619c971f273538b328b291ea8c8caed0832ccca3ecf55f53)
(k 7 12 0x264ed2721dcb392c243d4a2c642060625ea725a58309da1c53b2505ccf48977c7413b457cc650a274cb1dea712e529f2af8f8b3594449669526e2bca72cea6f584d04598af29ce629ca79848bbd43e69e7ad942bcc229ce6899b830accaf0ef40e3ea7949033bc95097295decb07f494a61dcaf30a12b34e9172072542429a9d733112a5291f538954092529dfec1))
(br 70
(k 7 12 0x47c8ba749b05cc24c13f89d3041b4a7094bacc389822e4449726a83d8ce8130489a98de12262a0daca0a6355089a0d4c888f998b547cca4c230460d4cb90f67cb55293eabc7f8891c5aa0b6751c572a7)
(br 75
(k 7 11 0x90a64b91da811324483ba653a2a4448faaf212b340895a7a855cd044c898bd51224b2b24aef07d95cdc2255e59d4d024051d494f918288cac52c85fe5c9447f9aa4e83aa0c3aa9d525051260c645497254c892a4b984857a12b322440ae5da1ec892e4fa65)
(k 7 11 0x549033d196928a92e54e274674ccc44cc842a418430d4deaaf408411966106181a6c408e232cc2770c2f54e81564665cf573411371eb5357867425fe5c9443b4ce1391772138bb419e46659853a0feb30fe33aa6123b47d1848957994146726586727532354af1da4ca74e21ab092bd122758319)))))
(br 89
(br 67
(k 6 8 0x7a9129529414c3ae22a7529e44d87f22268a154e8d102449012e4555418d8ce8176a5c76911309113b4fe444282618dbb4864d8a6acaff0c3113b612a1)
(br 61
(k 6 10 0x33a54204ce18468a04aa29ced344e29d14a22309222a74a842647310f584a04d14e9e41855e3f89d1fca7918a788a345767aa28ee3b4fe24676a747313a6714a769fe961fd36444953d612a1)
(k 7 10 0x83109286d14e9dc224a7a1a5c52884a252a07f3094e953c87f9fc9b1fea74689b0812031b5d9dc7fa9c949aa7fa127f508bb0891d6364f543405fe1763aa04896ac248d9aa425fea724246e020ef1b5092f0a7d067b1b40bb52e63)))
(br 77
(br 80
(k 6 10 0x3b43dcc19492312eed8d832a1c919da7b4ec942a7254e888cf5398dbd4232f513b253bed6496463de220c27b4452176d143b525445ee07bb19fe5222636a5)
(k 7 12 0x579832913244a463d6227681de4219ca977aa65752c6c1d6775488957a044087754c92a329493398bbd03528611125d3045299d0e3ac6710276abcf69d0448eb1b275521f4529943da75822364f525a9c247d063428a63dbb5029711b5393a8d))
(br 93
(br 80
(k 6 9 0x1fc970835295c305093f91b304a9c250651529212ff27a1e6a63bc6d2e6313da9899344edaa829bac993b68a1da9721841bbe96182a6d0d23139a1a6e95a4a7ad4e127b)
(k 7 10 0x318f939a542250e9d13276a94224c63ac3993b433d868d9c14b4331d4ca1c0d0ea71821eceb1aa7fa254e1944ca043acf257528c122499184989a2790f660852cc4d14c8769dcd140954529374bdd61da773d9c53a830891f4861eca61dd53102ef2a68741876a5476932a51fe6aa9cc697))
(k 6 11 0x11129409d46898a74b93c94ddf2313a509314a5113cc0c21c57175113c9cc356be439033bcae831328494a3a877c8d092653a40c4498c3993a7b0e63da84318f68d25d4ecb)))))
(br 106
(br 89
(br 80
(k 6 8 0x266632668745c8ba666f10e273174486f1ec1cd0a8753c6c768ed9d8ed8b8919ec99a4e529d0c248517274de1ec77a954e11a52c5c8ca2e9098c40aba4f53b909eddaaf)
(br 70
(k 6 11 0x731969714a1fc939289530892c0494a7b11379e432cf93d6624953b32d0380a74439314452e8bc248b87ca2e81404930e29d378952749da529330911232715393b1026313a80c5ddaaf)
(k 7 9 0x10949aa4549ea3b50944a549294e46caf76a942123aa06aa2427c9c6329d0908ed8c9c53a2247509d388eb4d8488dbb42a5267aa23094386f13a1963618d5eed262a18b890f5595c2502971174950940840a4c9d1269527a1de4a22444cf62ea580832d264a9bc5292b254262279)))
(br 93
(k 6 10 0x815798c830431da634bcac8893a24d5e29c4aabc8ca75061966f13d4654a4e92aed264f2f91214653a2bc809029d0cb37a948ca64f303)
(k 7 9 0xf93bc7c9de931de425521f2779bc9924d2ecb07b0e69d95a2e1ec8ba0440a644ca95de2349911a37ccc837c8a127a94a343da74a51f252a660618c2628d4acac4a499528a92062b0324219cc63b47e464794cbbc9991912a7976854c6438a344a8fa7931838c64794cbe526af)))
(br 118
(br 89
(k 7 10 0x22291212a115e4b9092bd1a4254281142465f207f4aa8612ff0a61feae88a120f68ba355eb91024ae764acea2862e284811c4418a11c52137cec9092e755da74445ee2055e2423be333b4e880a228c96590955466ef3b8d87f2bd1a18c40a1c19c8b9ed02af11977a422cb218bc6d42a5)
(k 7 12 0x22aef0e67c95314f47e228ca422a68131be4254a92e6020f6b923503171525c91f28b2580a424544499c4c9ed02ef49abc50c9d5088aa9aa19582053a5c9434d0814e899d153750c55de0ee24283a1a568ca75f229aa148446d42d124a9093d4bbbc90a32f94c91b4ac50d0624dfe202774ebe44295e23663508af1438ea3246d4390ced062549d49bbd4abb))
(br 127
(k 6 11 0x92c0c53b2c958a9a6629e7b010cb9e932937c8609443692a9381aec3c93a065cf57699929819e480a429d3786f404a19fd4e14221443c452992bdc37a75a2b3)
(k 7 10 0x499361e596c109332cf2bb19649abc608cb09332cf2b38b9a2651965783a8fe793dc226769489e9be2e68abd661825332ca2d0465a833b1d680ca44f4f2995da040b232cf5365789d94c3bd04a7106a2a65761e48d099a067a3a8a0a06526f1291d4de4ee2ad115e8ac5d669d))))))
(br 140
(br 106
(br 80
(k 7 12 0x115779522964208b3d94a7f81abc10f331daaf9a8af0318c33557ccdde2a42bcef99cd636275171de57ccc5ed33a8837abe6a21d527f818930ef438ef45cde3bd26a97584e9bc6113aa72365798c4595f1308b3f88b2bdda3ac7f0d28b2bd4ea590acc4b89b2cc3bd66a78d844a469b07f45ace06bd)
(br 75
(k 6 10 0xbd1f24257a9911b3ad4e2bcbd32e663ad3284aa4455f218c9357898a1275a4c9d235667115214e76aa63711092aed555987714eaf528cb2f449abd5214e77abc22d062f54ebb07757b2d3321)
(br 70
(k 6 11 0x29c32d473be0614ea93bdd6b70fe2a47797a8b8d89d13a4f22c92996889fe0601be9ea77aaa429dea3e6a26113a7129e818f28dc45d6b3135599de153312ce123e4ef8a899a4c889fe06af)
(k 7 10 0x24cfe3be3647cef81a6c3bcff48e36a7092a123bd16a929606b711b4483aa2c779098192f75a4d520ff33236a73b44450328a2d4a242612427ca065e9c53ab314e43499be488c0c539db215284cce2f912637c853a206f910998af40e29d5e917214caec3e4bd4e8539c54a1bca513386a4d52af))))
(br 94
(br 75
(br 144
(k 5 6 0x9d09da2be44d5258dbb453a26598a72849aa4ac110a52a6576ff)
(k 7 12 0x4cc29d124cd1414dfe3fa8a24e66136659b533548659cd33110937f94b3f8f54d49d14b9abfed299911126a50fa459968aa126e9493a7f894bbc259febb15e933e87f0ff276be57d142bd273353b0422ced59892a6aa114f1124a9ab06ae26a29e22af47c9abfc3fd4e3ebbe8a2bcef99c6c6094b55c284c1abc6c60bfe6a1694cd26732af1b275eb09))
(br 80
(br 141
(k 6 12 0xcf230cb44c7c76bbc19c6d768689da929067322dfe77acc918eebb1253d45d9173560888cd446bbcff5985b2ec4199c15dfe8b52a9c48d4e1e47b9b45b22d129f)
(br 123
(k 7 11 0x23a84c9406db4a7d265dbd41debb346d3351ea21c91a7c3be4a9aa4eae26c3f9de9399ca4689da24c998feb348e4a1fdea9d0a5659763d49ab049aa9526424ed49535112499166d1254f6a29ca1255e6a7f59bfc41d5f3f865182919cd3e24c53acd477f9df45)
(k 7 11 0x5f137849fc4e89322ca5495357f8930feff4d43fbd612bb036a43350daf50a553d163e16652cdc294f22aca429eb349a469d3f87f4a4494ca7a9cd3e294c12ec68a12b332c528a77a832c6790a9e6a557f8bb212933fd292669d0f653d14848a760cd5df03)))
(br 70
(k 7 12 0x3d4275eaaf044abc44a7ca7499661264da6ac194859b042ce4ad14e8d10e268a9ccb222425822bf254d46d68acdfef71ea3d4f268911344c19489f212b322268a9dfe1a260c94f54ec0c29d9641cc14cd3629c4f94e6d4cd671b)
(br 129
(br 78
(k 5 7 0x1553d4a6c94123a0d152590d4c22499909820fe79165a33d)
(k 7 11 0xa5a8c344c8a8add4a425273721a29ca9264e622c889e41ccdac12123994545aa47f9ba7ca890d9e91227c44a94939babc14b219a8a08e27f7a894a9c9894a99246448af46d4b41a2c7c689320a949cdd2992844da41cd130913e2254ec19a8578ff414c4c13454a2a444944539c68aef1320f57cda54e24a29ce2a52a49988852a9c92aa47c93d52a644594e84a2642264a89239ea95a2ff))
(k 7 11 0x869fc14aa8916997f88f9fe714eaec868ed4eabc9a8bb7a93a7fc245396614e5289d5993dda1daa514abb14a60a9e3e242a529c5393ab37f89b2cc60a624c4c152aedde2949d5793148cc120e6096c609b483c853f1b)))))
(br 91
(br 65
(k 7 12 0xef0ed1df1548845c85323bc32dde3b9172152aec5490d4a54aaf13214a9903fa962279304af86844a6486a945488b3454aaf1322628b3054a9f9b8f94a4434ea0c2849fc917aa641235d9492986a963e2341d4be44a64488da459a2266a0cec9986851304458ce9134652a57787abe43451a3aaa4344a91d545918f57ca64688993c8ce068d3696ef45a95ff03)
(k 7 13 0x3d47c9df151964589357ccc688459829b8c1aba7c9babc116917ac7c6888aa2d2260bbe520e260d5c77ccc92a2a496ba7ca453a32c92a6aef24a9a94a4cd75ff0314b2969f81848a2c79305de093225df03116f59b8ef3d44f92977c0d3aeb))
(br 118
(br 93
(k 6 9 0xff1de425217fa84509157789722cb3908f5455f23dd1568a7413af71231b779f22364e438b2dfe830b322dfea190a9420cf77c84eb2c9729a4854aa1778909238da85a299)
(k 7 11 0x4853a9307793b57d173f8714ba4d3b3313e444cb46942284cb52838922689d53a24442b448325c10ad1a8a85fef707f8df210a133bbe7614291122509cc1d522974fc6c2a5ea265ee8a87788390a941de689b52139a663624268acca51524eda2932653aaf))
(br 82
(br 127
(k 7 12 0x9aa9c7b8a781a4c53b2c41820e2250a2c55d0a55d064d542d17b91114e45a44d10d13f916a11435393d68a0c688913447ba84fe1bd167b81acc29d6632c97c45f2244a13be364f4a707ca1493132cb778a75988545a0c1134d45a864229b210de539165a5333528e9d935506465449119721a69214d49bc46d251d3b7ca0e06bb)
(k 7 10 0x28a8aacc8187b906b31eebb488f73ad032bda21ee8190375a0d832915e2bda209f41c0d823ad030713793b77aecc12be8a244c115ed18aa742ed2229c65ccd822bda2266cb1824594e4c852eaeb32bda2252af32e66837b8992ae8f9661de4fd5d1f60a0dd70d))
(k 6 9 0x429ea837582754e8381b04274c120e0629641b45ee344a7434ad304aba8697a75d6b32aea2a4220ccb81a2aaf))))))
(br 145
(br 80
(br 94
(br 79
(k 7 10 0x1091094d5724245cbb52f270a2c45253c98284c0c4a4b93c8539a27360bac1fc5b499259489712eb37f87f2cd7211a6d0da8ea4c9b1da1b51d499374524a68bace6f70f21124dbdcda10944b2cb6112430da9b20dd61952e1d63ac9ba2bdc75a9ce71b)
(br 63
(k 6 11 0x1ff09166f71da848ed5986a9ec949aa93176632ce9e18284aed337fc843b4a8c25ef2b1097f894bd465cf484cd4aa425331764da650214fa2c4509a3c0c92830a6dd624a8eacc92a6deeef)
(k 7 11 0x4e8d546d1f28a8d9ee13b2575bbcce9b13a2667ba1ce606d8dcbc76bbcceb326e4968a4863640ceb8f890a12937f87b2124dd45978f7425fe932faec4d521979038f84490e499cc8da06677f9033dc33baddea705cc2484cac809db2197a3e24218ea695aec929da999251db358d8ed90a12b37f92528b1b3adde97)))
(k 7 10 0xf740ccb2067bacc59a424852981aec959de6581fe133312f1b07f7f91b4f8efaf87aaaf3524aef43bdd664ac848abbfdeeb30de485fed111b90a9446d2168a6576ed077a5c54a9d721bc8d9cc8da06671da485269724e13b333b642819fd66d5))
(br 70
(br 89
(br 63
(k 7 10 0x1090f94e98284ccc7a9112f44ebd5f3270f5214afa4dda0ff3bca725222a71ff095ebdc2dc7a94b5464abd0de92b54f23fc3fc8192af5ee2bf334c5294545b9aa2057b254e8ff12680a9e7faf49ab561303)
(k 7 11 0xef346364e9fe853d429cda21e66bd14a3bcff5b89f3fc9d5e89d6ac0c216e26a86127d7a1a24ea1448bd40d7093453ebd7b84eccd252124ebfc4cdde7faf48494f99b54928bd84a7e067310915f4bd26f746dda49c4d6af0946c7c9df336a849bdc7b8ff998ef8da9c203253d535368ff99c257a97))
(br 91
(k 7 14 0x7cc9c8489926a7ad04d11373549d2f4204d14897536ca5263fc947aa4b098f93d13b2509d3066715779290fe55479344bd2672949c94a6c25ff0309f5e89f444bd0a727d3af57ca0619c13a9b99af426e4a495378ac0ddeeb)
(k 7 12 0x41936659a2a512e3e43dd26ef40d4e4d5150c18a87cbddda9323681b2d3eb9136099d4d26970d5978ff2746c3fcef49bdc4e8ef5c86732dff0329e8f87b2e4d5262a7c6ddeeb5383e8ff271256087f29c0c928610a71da0a22609a2f7092a6a6d182738da6c24a9d13a7f819358db2c345825c8f5107250f593b453a1a2831323bda2738dbad3ebd)))
(br 94
(br 132
(k 6 8 0xb2bb499a7227d1fa0c75251697baaf2b06ada4b9978b94f8bb7fcd48d9727f82ed022cdff4d6aa6b21)
(k 7 11 0x13ab326c2056627536f725e77bac0f3273dc1dea79ae36cb236444f2eb4f9f4225ea49d1b658ff1129d5da643dcc618e9e8f86abe460c3480c6c7cbdc80c865e266b3101a9c6c1674f978b38dc85fe1ec44a4cc10634dc6c505723c8d50f2b949baddea70b97caa64053e4bc810b9a2aa7117b89f202ff202ef8d832a74288caff13d7fc6e42ed))
(k 7 12 0xb32e43dd727d26421a9eb2d825d865b068219729538758cb4093abb4c829df24aaedfea507c9953e27d962367fc84889967f8b9498ff2e532f95d91b404909214e933848ef57cafcbdee9359bb42a4ef24ccb5c86594e0c75f768499b493a42634cbe43d8ed29cc6955d91b1ea65a752513a8dbb4a6c24196a24e8f20cb2184a4d66d5))))
(br 94
(br 117
(k 6 8 0x53c81c7c3f8d15850eb3206495debb12545e5e24ab340c92a3b173f9038f8184cab09a31d495de93)
(br 89
(k 7 12 0x19c871cd5f22345094c0d097f9df3323a22d4a4468a14c4b9164989f24ca74f1e684cac7fb464a29c27e068d9ee532266a6d084cacd12a268cd65e25c769cd3e253614247b889346af357fbf458666a585752e6a4a468c960612579cad3505733b464e24a8ed6c4f52b1e69ab464a184538eda5ee5ac68a04ff51d4d1a3110552991268cd6127f)
(br 93
(k 7 10 0x15110354ea2fd46c3d83fd16551534ae4a653d52609345bf49ac0cf752da44d454e3e5466a8b7e8a786744a4c5466a7b8187aa4c891de3bd033f9ee134d0ff29535458a541935202a53d85f2567f1537ea1281bfd26c1)
(k 7 9 0x1fec11fea50a58d88b1cc93a067bda4529fde69f1fa99a4e494475ff697b833bfe064243d8fe0f6654bc9c4594d84983031ea9291114a14d2f250f629c76d2f74fa4c3064e0ce3fb05ee46c9abdc2950e3dc0d4e0b63fc0d3e54c0ca93212f33fcac9f23684bbd2ecb))))
(br 106
(k 6 9 0x1ee3bd2e2a54eb907b9ecfe3bd0365abc93894a760620e363b55e1de971fe37a2c37abe6622e94bbd272228a93394a2e32c576a229d3e4b033f892a53031295c4de8ba3a92bbdd6b3)
(br 118
(k 7 9 0x27c959de971173bd2715109455deaf1a21ee84aa3157788abbd4a534ef34532bb12517735a895e2ae652af358488ea4a931a28ea228713eb4bcdee3cd1734427b518ba963624c44a569a89abdda28745e2ab3)
(k 7 10 0x599debb256598b368bdc2ec5dcd43dcfe5d983419294512b5dd46221a3512a25d98256bf653030495354bae452b053e0d14d64e4d5ee426067f08981a367b9d64d55d3448ea2eeb2a3031a2f73fa9566f3))))))))))
(br 96
(br 130
(br 129
(br 54
(br 78
(br 132
(k 5 9 0xbf2dc3797e5e94d083becf44997b2522d3e2fd6e4d16e8f)
(br 146
(k 6 8 0x26caea72bf1595754a9f09f919264e49f52af44393e21c29a4d7e2ecbf262b326cdeb113611f6f50848c6443eb32b2def526cde23e87a4c9b1ea2092748a2d7eb7)
(k 7 9 0xbf0bf9b8e277a7c2966e55e7216e52cdcef9e86908d5ba4441a96535d08729452a7d0629475a7cde11b49e734f1378c9374ee535d64a9c14a3ad1f5d9b9199c827d0637934659365bc9f41a944697a8f988aecec2786f2be8393a7e7b17)))
(br 148
(k 7 13 0x2dc952f44189549a944a8509268d5b8932556224c86a729b1269f13627a8326d7643539499bc8b5289b28449a957b252ba4d95d26c1bc4fa86bb3d5284649b41a048913ea127aa55e84393ea514a499bc39b255aa711a43d315e886a9c86a4d4ad127a938934693d073a5c7dfa47d2b14a2957a324654d56d5685094a8f1951b3713e3288d1bca547cf6aec3)
(br 134
(k 6 9 0x29c29ca246adc4e54ec90c94a8c95691ac3037a9cd217f5129c544dec348ac453e7a4f6ba09ba4d8649d4f3d06f53986b19c837b0c61aec0a23b3788f41a9c24cde1bd4e61ac6a2a5)
(br 141
(k 7 13 0x1a3372762957a58c943f4bd294ad8f97623ec3324a8af4bb30856b0cea30c84af45ebf51229c52a7c538de84abc52afd633514a568c92948f2bd7a30d762fd124948ba7c20c6fa1abc56afd6339037d654e14aa74f853a2e8f14e9b94745d06af12311ea553a7d7a10f1f0a5ac9bc37a468b832a96b29f14a9195937a3d8629c51d1741abc45d4a9f14a8b9bc4389b37afd633d)
(br 155
(br 71
(k 7 11 0x2baa8a9c9eaba48ea29332d3911615a9c94517538fd49a7c3a94a24d1ab72a245e7a22d125d88b94e68d448914e68a1287cf526bd0512ba9ca967a1bd5d42456d273917a56aba4689537a133512a272a59e91b2511a30c8eaec3)
(k 7 11 0xbf20c8957a4c15e831399e9e57aa71fa9f045b254e49939424fd4fab498ab216319ae8ad15ab127aa79ca9424d424689356829cdec314246adda22bcc915eb724a9ea629f7e9cc508b7578fd4f8a52f4c35d861a956265))
(k 7 10 0x2b498a9c20d5e09341abd364f443d26c91de87a0d4ebd0a745d0956a7c4e67a4f5762fc833aa944199620c6f538af1bc838488ca0c52a6c52afe4ab11194f54e2128d5b9310df272623be7b236191924e46cc48ca6289106918a72262f3d5e925464aeaa29ccf424e7249531a89194c5129eaf6a68f))))))
(br 126
(br 94
(k 6 9 0x10252a4f374ac5687323d1252cd4a0852c6c68cdea20caa50a5a7d453b2526e47d3714f43b68a714ecb18653a7d4b29056984899b84491b5113e44d2e5225d3a26e4ba2551578a713b253450731)
(br 97
(k 5 6 0x9f13e4ac7d1b29e53cde4babe8f2964c44bcd69e2367ab9)
(k 7 12 0xb90de2df3723d2622d728d14e5cab48b823572931063297f5992a7453ccb13a9f9293d0eb25127370aeaae934fca44fa74de26d4f17223cad2e6839ba7d160ea4e9033d27ab91574fca54ea5125948af126419169f9b88b5c8688d14189320c8b57cdc3791626d4f292e52a22c45aec4da9d4a256137ba9be4f4145c3797f254eadc92a6a949354a55a4a42769bac88ba8c953ac9)))
(br 117
(br 78
(k 7 11 0x17a8d13e47a0c20d020de5baec8f116a59bc644c613231162f49f538a717e2953e83ae88b89f2fc6f23e9f759888308f5b94b37a0c9c4093e17a692e4a513d93847adcbf9bd75163bd0f53ca43797e1928b1929f136bd2089f11e4dadc43d6e6f3244fafcae32477af493a7d0725)
(k 7 10 0x9f09f15e8b7c8bf20d02a512a2e52952974505620deb72c52a1bc3bc9f41a9c8b52c347989f22d4a22e84a248b93747a1e93126af5b8a526e2551f170939bc25628d26e57c9f938af27d4e849372e48f8bab45395e1e4b72ec87a9c92abe6e08353c9ca7c961a26c2255e87a2c579de87a9e52bd))
(br 135
(k 7 14 0x8b94e11e32ce45d45be425d4e45a04d152cf44591712a932cc8b3456e12a8f27a8158a34a8847a9e7217375a091729d622052964ab426d16254811271709b419bd6226ca725226d4a8b6488b14e9294149516575ba74ba9259c9254782256e47d44595268bce66e0f541d0445d073923e9888715d4e107318ba4b514e931294499314ec9433926a714aa8b4652bd)
(br 72
(br 78
(k 6 10 0x16e49acc469269f1264594a22c8117eb921245a3437c9d6e49d92571362ccce5d8c945d7c194de2fca7648a722d4a83)
(k 7 12 0x2c4811164a445a3df222ca7408bf68a9454d2a053d74d194a373d5297414eb7324b10a2c34a861a9e53abb3d4e419c932febb291865d87a9a2835397e49d454b0d0af538bf42431a9d623bc6f093c34de1bd1f5f61ab4116f94f839acd6e1866f16e409171f2fc40859d761a455729f22e1c4b9458b984abd263bc4dabc17e4d195068109777acd628d))
(br 45
(br 180
(k 6 9 0x1e54f2308398c5c5b9628d16220d4a468a7a9c2962e0a53c95e9e9f5ec6c4248b30d1ab912a3d4b94f8955389ad4453cf54708b95a469287953d3d4b0d)
(br 65
(k 6 10 0xb1294954248b29c4aadc2548d588935e8bd2356e8f1621a2952356eef0828c9367a8bd2349d2987514a9d458a52f49d5389d23491af6129f)
(k 7 12 0x1095eac47aa12ad25224e1a24d1ea51366591684a744f8ad61ae44f93d11668c354a30c22d864253f3713e47a9c64986ef186b95692511247cd5291123c90942cf57a08792a12bd0e249a7c3253e5ba2d3a4945896eef32c4b93ec322c30cd153d09ada4a4244fd3e6e24a61a129f5ca4d1a41)))
(k 7 12 0x11ec324c4493a9b13665986970b9438bd478c32949d37aec2f49d8489d4354a2b53d435728b05d9266f52849a753e13a9b2ec935e84ea7c224e649af61225219e6aad13e8d1519289329652234979aaf58623c52a4da2252ad1268d1929d14a2764a2f4c92966e5cd7d164113e8690d27c6f0ba86a2cd152858c950922d1a0a637c950922c45a4a84a7d3a83)))))))
(br 117
(br 94
(br 83
(k 7 10 0x236f348c899e65989c917a5abd0f4995ca7893578938b849abc214a70fa99de8114b48d3e515de7310f3bcf6438ef29691a7ce6a110d46d1713a26e1b274f8a3a2e815791787891d150d21eabca5de83)
(br 69
(k 7 10 0x43c939fc274932f8274d249c9cfe24e1eb31373f89d3e61eb70f3938f3a7893326be2750d46cb60f3939fc9d11b8bb243f85d18c4b0974525e9395d133541a7c448890f67206536ce444d124ad14449294ad74c2102932250aaf)
(k 7 10 0xaf0f541a7c5b93ea11de8da1a27caf0c649c3ea69b0bb5096643ca9906ef4d94c578a5a7ce610e612bc6493541e1a51ca8b26369f418732c4468a67f0731fd1a41a75664e49d1367310a5309cabd021069f4e82ace61a6149c5c112935793e24c7f13e730e69d59892d4d1b4d83fc6c9d0ef27cc273508a12cc8b9de9b04f2ec8b98502af27c4f93d4c52577a750709)))
(br 124
(br 83
(k 7 11 0x1290619b94f948bb1de4fa16474543c91891bd52a10247cf4af8de41c354a56ce41bc86a0cb127d0a2946f13e834989f04f13d3694d1ea55089f11e4ea849e8733685b92658a54a58693a6f047c354a11f0d4fa0deb27)
(k 7 12 0x2e64e49d0a49d3a9f0c650d0624e9f49a9420c3793e935284d97f532cc9f4e84fa75ea27c9505f94e7a86a944f9425793d26d268d9c86496e4fa84319664fa4caf7ec9492a1e4f42cc86a0d3f3b04eacc4fa0e7af59382b5028688d2b4a547a4cb19cc5c13a52cdc4e94b2929e89cbe8a87892a94579ea7f12a56a4e7229420d3e8508d5c96656a4c4ea845689320d4a17eb7106a54ebd64e8b))
(br 119
(k 5 8 0x3242cc838baae5149b2cd928509b2cc4e51a73368ad27592a114a4251a5b88bab592af)
(br 134
(k 6 10 0x10a57a2c0db291164ecde52c6e9e9f0854f8f55989f2947aa54b309f52a0d4e20c4fa4c37acca88a72544ad442faa28393bd44984ace506af8bac424f1722d1a1274aaccbf7a86f22d5eb7)
(br 139
(k 7 12 0x20c20d3e9312613a6f42acc4189ca0d1346849a3498a6f1d4aabc24d2a598b32549a27c4aacd3a27c81254599474fa7506f50af8987312737bd5662e41852a9d21e113256c34b12b0f4794b5c86122cb32566e8d49adc24d5e4f8aec6d6610647a7d4a4e51d4a8b3226598e69f27244c95479399ba4d5a13e41ced3ac9)
(k 6 10 0x93214af0da56bd42b4c2234e614ea523d0a1b4fd234ad25293a4a9311e859d897a9e8b233094955e11e29d4a6d2b5ea9f))))))
(br 135
(br 94
(br 73
(k 7 11 0x2747ac949bc244e94ef90479934f989ea272a0a7aa8a14619bc5c4d94e45867106bb25d3a1664d94cf515f1715a449ea8b0ce4592ea71760ad224c2af468b329c894bc25022bc4f52b4955e852ed1f53)
(k 7 12 0x24a9d2153910e971025283fa84ae5baec95a6e8d8a722422ca7528a727aa1a5d02bba998c958308ce9da995384897539a229d962a70929ca1b457723080ca5f248dde5a541545398b93d27a4e64b7da98ef45d9650cf9125a1bbca28894f49b2829eb450227b414954a4f54391d4d7683109344c90feb732845a9c53a14bb1de424a7a9a5d022ed232dd3ab3))
(br 91
(k 6 9 0xef4eaec779772323e7a94a46a2e2948d77a0c5782e51a4ea2df20af26cc2810c23d51e5ca54204958e8da9d8ba4c2fd3a2e42e94b49cea3fa7542275eab3)
(br 100
(k 6 9 0x40c5c48d5a4ebbc7e95a48d3af91de8bb2c15aa77c836cf48ea544c53d4e55a8106d4e4959d9969d8ba4c4092a24c3f91649c5d5ab3)
(k 7 11 0xbb1362e5774324c4e99613b390db3d49c5c4e9964f48fd0d760852da3cb949a9c8f9371295dd4cc626cf523ea1d0517418a753c9d2529ea82b949a2cd1093378a508d57a0440830a0506cb23a20d3a05b42afc1855e65a3502938b8cb29a9ea4c2967a56a9df247c46abc37aec234decb7784993a6f29c25d021766f4ebd4468934eb2d66b1))))
(br 141
(br 94
(br 139
(k 6 7 0x539cc830a5368737ea7c398737ea3c2c4fd418a715d66af0e641846a045d325661628315141a95867f)
(br 63
(k 6 9 0x28f51286295073d14a186a516747a1d7423461a94aa2cc834e84fa0c27d16f32cc52b0ede29d2514ac380c3427d0657a0e29c84d0e8a0ec6322d1e2948fd0d8735)
(br 87
(k 6 7 0x27cbb0da7ea2c808a74b8975d98c5387e943a298d7683101458459066d53bcc459a2539357e90929e8ab3)
(k 7 11 0xa71069708b106c34b8c3186a293d36945015393c5397607ea0c9f534b8c329ca29fa9745c7c808a765836c8c41925344db535d88354d162944b8509a4892c6df3561a3c284b19a84da9d922125398668d0c61c06460d23ca9c9d142065a1a8a7ea0d133514f8e906c9458c3212459865b2874516661bf52e9f))))
(br 104
(k 6 9 0x3fa9cbf122294b62144a91a20d4b5d3fa7c234fd4f8a545912214a7bd51f538369faa115737ab57613e6f2548d23ead10a4f5ea8fa94fec3)
(br 134
(k 7 10 0x851164e94e29cf2814d44b95e20c9b23ea72bd16a5145a99662729b2fe4a14b01538f512aaf32c3face2eb111f3d4af4d89d2559622e65a55661064ba94529a45694af514aaf45b243fa8a2945686d1bc418da7f52a2e3e2959612eb327cad2a29ca544d53753d173fa95eac3)
(k 7 9 0xf515ac91ea97b0c29c3fb0d4a25453986a5369090a53fb0d1a29c47c244583ad5cb647cfec3568509961d4ad8f84bd0e0ec37ea7c15a737a88ea555e0fef559883106254de529b596284488ad3fbd4af14e2955ecb0fe4a95a7eacd9212acb08f36bd423d4a5086d7aa2c468ba6489f1b49552856cd51d15d1b54b3d7a9fd8717))))
(br 126
(br 93
(k 7 11 0x11f2fc4185786d49d4e4a6f25e578b94a63e8b226a1a9c8fb2c255f268adc1cd4224c47a840e6955cc7df268b0c09345c7ce62a622e4f1f3d85296e49cdca1927293f91349439c9c1b52753478871ecc323c3da7430a4e2249b23c44abea6814b92923f69073509024e98419507948a2cd5124953b271a2479098fd4d06bd)
(br 87
(k 6 9 0xad25455d724a8811a26956a4c45c8b49841a2a934aadc49e2e53b243e48f49a942cd1220c4491d4a4a991b3749d5ce608940a4d2e0954994f2922e5393120da212e9345a264ebd)
(br 147
(br 94
(k 6 7 0x4d54112615a7330d1427d2624d4e13f3561ca44d96629d2e2831712e93458b32dd1729629e6e4ba4ce68912e25c9b3988b27d1741852d1ab75990945c83a2d269d)
(k 7 13 0x4fb0c1f3291f2b961c7c7c9a211a274e6b7116c959847895399d586a10c318695346568b93b59856a045295a1bc614aae4234831bdf29d4f84a95af915a8116e1077ca7d1a30d5a4d4f952ae427c6f2fdf29d458295724953af94b846adc27aa0be4d1568a14ab0c4695a2b4d19b84adccde4ba7ce6930b30fe4ba5586cb))
(k 5 7 0x13e8f892acc83a2d2647d86f91664d55349986bd))))
(br 132
(br 93
(k 6 8 0x474b313aef23a4eadc142ad688ad77b0c286ef4e893abaa5cdcfe1072f47c41bbc9791fa994377d2c20ed23bc409432b308833bd1fa9dbe8abd)
(br 87
(k 7 10 0x2a68108d95ae441836c5d263cc256562e62e9346adc54c9b3bd1a26e1be571d1264da352ab126e1624491f53418fe234235273723e963cc3264192f534091e93ab85b88145d2c24d121848b09a9340a5e8abd)
(k 7 13 0x58bbc619261ec81a289f23cef2d91323cef3faf46191d5b93d27a911724e8f38e9fc11a939b8c313a47a4cde5f9b40da9322d1e659eb354f87f13af509d3fb2d6630c2756ef532e2e0e73d3d49e811e8babab66ec309313739a851ab76884493a8b1122848ea35267326e4793a23c9f13e24eaea111e4fa0ce66d27a2be4bcad3a27cb730c50a4d579b9fd7b27)))
(br 87
(k 6 10 0x2e49526e5c92b3516eef0b97988d2b49549be449d3d528aba6e7f46d74294abab5f2295dea726e5c849ae5231715a5b94ad1)
(br 93
(k 5 7 0xa5246898b9a196ea712b7c856a85dec307f253575696ed1)
(k 7 12 0x3bc5298630df2116f377d5c135499cd3e7c8234ad49cd449be516022cdec35694a93688f90e65982b31d959cd2a7cb0c3cd3e6194213e5fab42b53e5fcacf949a2e8a30c618936884ab0cd1509cc2345fa745fab526254ad26a8d275428b488f32cc56b0c3446893ec3aba1461a2e6885692a8b106f915ad1aba4c3e5164753d8b8ad68a842569561b2cff27)))))))))
(br 100
(br 94
(br 83
(br 129
(k 7 9 0x47d29252a51293e9392d24ed054b0d2368690db58ab95531949fa1162bc6c7ec354b3508b52898a2c93274825749d8c89d3e5372515e878fd13e739b8572bc39a7e364e48fd061a08b33cc44dc95fef5)
(br 126
(k 6 9 0x1371ea50d5f2587f9ee8dbd4c35d0750aa449ea815990d1ea8149a5c4f8ff9989f3989f4188122444bd56621af722c7321a9749d2c3987314a4ea0d36112f55984495b45252a508f4de6a86bd52727)
(br 135
(k 5 6 0x930634dbfc2ce964dc94205664dc40d4d1f4995346c31bfd36f5)
(k 7 11 0x4748ea941067d77d1452cd425d4aa3c944a91218cfa8bbd424f233192e3fce6cb28a9a8a19292a2965145deab313925d4a4dc52d2c52a5e8a1d4632966a47ca5abc86a6a8b9fdeaf3097d1521868a29ea81224435ea95598a512a52c349b92f3524e54d338e9538ca6af5659230e71913e49c7347c7454d1e54e32f524e184739b84919c7313e5ba592f4bc3526f7))))
(br 69
(br 135
(k 5 7 0xb314a8ebf4578811956615c5266681a7537250895782064afd5985722536f5)
(k 7 11 0x112f5034a963a92c042bcaeb30a52ccfe294894055ef309ba7cc69482babc32a7d4a25293166752669494a9d9289f49495274a0a9e4ea961a55c6d15f337ac0c2be9e3d513b98af1ea9f41abe24c4eadc15d4aaf9bbac3a935348469424d92b26d3b258e8ad1033295a9f26d4a5251d29f354945263a207519acdc308ea4dd0d44d05eafd))
(br 62
(k 7 12 0x3a926970779cd2ea120624a7a9cdd6b7145435291ea9acdca09339bcac8694fa29377a9379ad4c4dd537ac3c49502eb2524d5ea4dc95ca64a4861b0349abc8da062524a61e4352981abd2632c3ae6aef4488f14313d8b9df332ba9475a4cfe9b)
(br 139
(k 7 10 0x7aa84276969f1253d53e8313ecb106237353d4953f88d9fd3eb30851866a236eb43cfd7a85299c8f4e90f11b429ea52cf479c9c2164a7a984fe9b15e52c7a9864e4d498c9415e4f9ce6ef58189294b2924a9d07a9fd6e1ea6157cddd64742149b98c9447bd61e93)
(br 146
(k 7 9 0x3ad42b727c4f9261fe854bacc42885498a511e52a14fe46c214d22147b32c3ca99deeb0831ed4b034ea6c1ea9f4187f27c971ea935089f1033fd0a97065a2a844b8fd50bd566145329fc812347fa36851d69494b25d0f7ea753661)
(k 6 10 0xa29ea9a9fc599064eadc598b7878ad3fa4c0ff8ea1b454d43f8817fbd56697059a567f3be6a4347f8b34acfe87bf4efa284adfa7f7aa6c214f55991d0c70d4a53643486bd526af))))))
(br 122
(br 139
(k 7 11 0x5748e95faebac22c9b10a938ec3c2b559448eafd08122dfa49d3352c83758cb24e1e8f2667e827b1540a4e1e112309b439ab422475459254d526fd8188306147a4c1cd264aaddd7370b13e95a21eb327c7d0369fca745a967a4dc5649f52c94818a722697357e8c30c32cca7225fb4b1130f14a598c34f824e6f39ac52b698ec6c4ce9214ba0ab445a95fa08b2be96245624d45a587373fd26370d)
(br 121
(k 6 8 0xf92b415b27465f2eb03ea9e322327d11639ab66f0327a568ad81c6c25e8b578a52548b998af2b453a54b312a4d549568a752a2e364e53515a2d31f4ad06070d)
(br 58
(k 5 9 0x18645cdcad8a8ad75be446c4dd1715569494948f97f357ec0c5148dc555a12e45d242fcd5fab3)
(br 157
(k 7 9 0xc33dc2b672eb3f445a1e24def2b14a568ad8789f75be4879d6455fa7f8ad3f636b30632ce662b499a95164cc49e92a0a2dfa30cb30c35294e8b8d84aa9c5694a53852d053e9330def0d058c94fa116ff0a731a055a2fc99a72a09e49ca2aa58688914f8da1a7fa9dfb03)
(k 7 10 0x22a75986f92724f68a3ddfe7eacc30e2a92c0c294b39989330cfd4b89994e9330c61a7c49d2ab37ba070d05d4d475a1ef90de61ace7a091a9e4f0d4a88dc3458886ac55e48d2753c0cfa26f1546c3e844a2b3745881cdd2353c9d5a3acff1861feb37e87face1f2b0a52b62a75be40faaf2b5027fc0c4ce2a3e425d26a71f64e4dd330fb277b94181c36be63)))))
(br 126
(br 82
(br 69
(k 6 10 0x6193c9722e29687a6c1fe1a1d636c39d9a453a84af22a4e828ab61a930ca4d92613f175391b4e87fa9cea27d2b14ead1fe87a6e5303)
(k 7 11 0xcb30c619d49ec5c8b8a726c61936a12bc86a4e4e43429caf45d27378a92e630a72524d45fca61a9336c0c24c46e7a7f2767632c38a4d039489d1fc276060a65fc35294ba4e4a10694c0d4e252931264a4f30310697038a4e524ee367f6189d1d627606930eb41926619fe2e9f))
(br 86
(k 7 11 0x3e449acc2ccc3102a794c0c24d6686d140e6af40e2e2cc5fc9c9740cea24d0325230c8b2cceb4944c27d2627e06a7a588ba4c45a2e4754222d1757acc0e6933e8eb039bcd45381cd4e8126e53a7d2624c3aa1e9b9bcacc5d660feb30e63fa7c3fd7d861d44e95f591174a52122f491ac751715)
(br 78
(k 5 8 0x8ba2c27dd6458f927c8b22b17499150814dc9606b711727d962530f2769bd3d2508ba79d606a7)
(k 7 10 0x10f49c5d0322c7c916a1091329032fe4a116435868bd2d378aa7c8a836c0c9f041a7e2b174490d0c67d22c9ba4e81c5c26d024593f2509f21e9ba062e45c5526af0812974946ca891da4cdc1274b9484da46930d8a89312ecb07f32abd1d14222f0d498750eb179ba466a194bf26c49c745093552cca20687a9729097a5c35264d45269f4b3aa464ab3))))
(br 134
(br 82
(br 129
(k 7 10 0x45ce451e42a48b19c8932c6826314b909150dab12767215a4d97e3b2769224cb1276833b06724cbfae939506421264599ccb9985393a9b14e29d3ecb0de1b53e93abca457d191252613b3906f94d74fa619370db1929f6953894a9c3be529ca7516f3)
(k 6 10 0x5b32c3fb0c65c5c4592e22d5ef318615e3794e631869f13e974992b2552714e4f25d96f70bf4995e32d2a126a70ff170fec34f91714e498a757bcd1715))
(k 7 11 0x3dc7bbcc658998778de9b2fd232981c944d9035b9035389345d3e3cd17152762ccc30aa937b8550319f526459b60609779abc13f3b3cd26f7a28b30abbe53b9ca4215e63126b327c7fa49a422de6116f357d162aad08d28b270ad618ad53bdd262c44887f3dd666526d962dc24d12a71291264eadc1c4519486799ac5367d1628aaca18e6a54d2794a460695))
(br 138
(br 78
(k 6 9 0x9f22c3cd4e4f93345c844991679be44f97e878932fc6f9990f27d4e4a4102a4c953394c3d1703266879e626f332930f499962fc48a7c5f93f5f0bf13f5d48cdc4a4a545c3e0717)
(k 7 11 0x3f8f2c345c8b25432cc39b861cdd1b4f8f345cf437a2e3e43fb0d174f9170fec34a9034dd1b45a347c8579029381824d034a8f99b9bd6640d1b0fe2950349cde2e3cc8b93e1cdf29326e8d89f43c4dabd0303539454dc4fc6c26f3b4a53ef709da7dee49df27f137378734fc0d862942be93a2a3622f1b2265394b4557bcc0a537ccd0f9bc0d16ad))
(k 6 10 0x5092623d179a83dd869f1ee7fa76b3237174288b07349a9c252937bb0d174a8afd3cff08f3fcc632e5295a54948a72529ab0dee22dd69f085284cb30e3609d419269f75c5d4b1d))))))
(br 95
(br 82
(br 104
(k 6 9 0xf521b03094c0d06f713a24e83868869ea8379bac3f821d17a0bd47cc0c81bcd3a9b06d214f5455ee4c51513779c360693)
(br 139
(k 6 7 0xaf1071b0812c48ca75eb031033d61e3d43f49f034e8f524ef93ccfe9b11557847c561e4648f13f292be0693)
(br 62
(k 7 10 0x3ac4e92ef32ec18e1a1eab14d83d4c69b10a7aa1d7626de6a924a54d063183aa0c5095e49dea63758eb7988790f8aa4e6349be4435624dde613349632434fda0a748a90f16c6d92ac53624a9b21c237254dbfd760929faffa191e799b52703)
(br 55
(k 7 10 0x9eeb3cc7faec49526798f375a7c2bcf5798a9a4af54d8f53fd76a90a0bf5762ec494c6933cdee10691c34f524618ea72575be445454d3b197a9373fdfa2ec8c8672bd1ab12dc4e926f3868eb1d69d1263acb741c345d926fda0816d3a9b09e96d3e14c8f36a4c21d524c4da8d84ea0c9b40aee4b03)
(k 6 7 0xa927c93831bf57620d29152871277a98dd6f90b116e43a75360854ba7c7fa7a6d498830c69724d7703)))))
(br 88
(br 122
(k 7 10 0x4f9948f0ff5988f8bc749aa2e40ceba0c3406345cfe93408eb4f91910d3f93e4352f4159ab43ad1e10618d170c70357a6c54d170d70357a4d0220c18d2532830a0d258ca6d527d2827c841d06060fe9326e2e10e8ba6c37887d4d0343aed521ee933ad3e20c45d06929951904ba0437a0c9a5dd05669d)
(k 6 10 0x283450937b88750419d228d81c945d85dc652620c8c91b330bb3ec3e07150eb4f8a2d25663ad030b348a8a5050b49868a4acc22e8112e7ba1e99acd1a930939bc0e2aad))
(k 7 11 0x454819ee75ab48189d75bd425d2611e7f9d60603a92f2581bf41bd1722e07154e8fd4555a13b03125515274ebadeaf90b35088b4988326c930ea8b81826c8b46c0c0ea7f5992650422d1b2581bf411a3a9fd66075599fc8ca2d2608b9991a8126e8bbe607154e8a12a416717879d622e45c0ceb7ca75eab7)))
(br 135
(br 94
(br 122
(br 75
(k 6 9 0x11b20641a74276567c831946372323622d3aa524a65966504cb2ce9221ccb81a0420c539e6920fb4f9b8751fc832853a930ea3e89d1f4225368b1f2a72592b0799889b92d251d3e4c2ff)
(br 80
(k 6 9 0x918a9aed6e2a70926e9294c81aa6a749a3c918bb2cd6e2ec8b2727ca826149a744988ea4e964dbfc598ff459768b89d29c8f8e89cd4ee31b)
(k 7 11 0x14e8b32c10e45d2429d0f538d8870868b7f91ebb0ff4aacc538a9abca7478a92cca77fa4c5b9315292308b45d532ba963611b53a2cb32371740c3388ca92b745889079504c29357d4d020fa9329c65a945d9267caa429e4645d96b14791d3e481a2eb89f2651232a8711851740e622cd1754c7ec0d03411f229cb324cbba9c653a83)))
(br 146
(br 75
(k 7 12 0x3ec0c282614d86159a1c5d919194535984a984b14d98c18c81cf52b5d93d4ac98a8a84995662143487b30a744e886654dc8c4ac4e89d1947d21d0ca1aa63194d760ca29bbd961fca70d221cca9d4da94464535994e3e88cacca14ea4c4986546481849d3ea6530c32b5d8611e4690a72b11d2fc6450cc625995661a42c496652a610cb3a4a066118d36ff)
(br 80
(k 5 7 0x4d976a517621d664dbfc4789b2ed4a26c3d936651768f13659a756eef)
(k 7 13 0x32c23d5222d4abb1162157665a9c4292b4aacc47842a9c9540a4c23c9d77836a0424d1e40aa477902a5274a648cb72949d328a5065a953aef8c8a514a6501a4653f95d4b1b1430c3535da041c4499868229632294ca9d4d88526c95206a50bb4089b52a75a28308f0fab1498832756e20cb708190995cdd5340a4d5e4ac0c2af40a4c7f9261a4fe5ba7566162ff08f5ba75368d)))
(br 126
(k 7 12 0xad11256db495c24a4c744ae1211b4d1a2213419ba527fdd66222d170b715a939bd053113a94d263a95142659367f8835b82ccad2a4f232cc51d458a13e54e2844b94130cac5044aa5e575384d144d9260bb32a54ad28483129275064a6029b458932b49b3e51740d4ea5)
(k 7 10 0x5044dc9348d3aa127a9ba345da6629e4607f469494ba056626ea2d243e94e0beb3468bb50875214a54bd4d26f70b326e928c8b324c952942cc8b1869250d33a9d154226f5309cd4e9e9308545a6668accf212b39213493451aff))))
(br 88
(k 7 13 0x22f1d23245c7d3295a107030831066f81c653a0948c733149a7c5df29309d49acc45df27793acb1021029b32d1e53459c944dc5d3b0346c544a91929df22753d5360646d4d4747fab49d5989d047c752a11f4d03ea32cb47c7552454a9d353d40849b2d3b1711e408409f69a495414ec0c3e93a8cbe506f5)
(br 91
(k 7 12 0x498b326c8b818f93bd423bc2e94e4e9764dc0d4b151a2579425d88abe50612a8d05ca54a94688aa35031714f4a88ba362af94988d07f4e8957c91aa159844a544ad294abe44984ec54ba206ca2554144a34274a72e832a0d7627536a581bf440823e9a7d7c83a91e40c0c40c5d4a1662551f172944ebe542f5)
(k 7 11 0x9d819a22a23ac0e9af509354941137250ba26d972981bf51d09b24e9e689034653a568631267d2beaca2c286b333142d1143179e8931973322c0c645cf447972ad49c5d1a5445b5069d27a4ec55ea07d95d3caca933312665c5c538a114f034d9761033313d40c0c63658a11e481a2e6d0ae40d1e630a15692e8b49ca5faf9))))
(br 140
(br 94
(br 123
(br 70
(k 6 7 0x47430c58a6cfa2cd370b32c6baff84c948e87fc75866896913657d74fa2ba40ed224cc3abcdc26d1e68bfe1335)
(br 75
(k 7 9 0x850ca17d0b35102f51023290b2513622681a1c779ed763fc9ba4a9e889d16a6af499f43fd262875f2674f259332668509399a9494a671d29e7fcd6a61033523a799d4274813d92685206798bb26cc649a967aa729e4f9fe53c4cd079acbc44a7c1eb37496be8ebfed210d99cbc44a7c2cebe4f9fe7ac3)
(k 6 9 0x9f112438fe9b04fb0cd19a827e535d92a4c3e64a5163a0734991e7514e899ada452899a4c1cd26a77a87d34436a9e6b5314a11ea732c424db379a84986d4794424c9b36a7e4b3d)))
(br 129
(br 122
(k 7 11 0x8f055a6a6affb496c4251722ca747a6a7c9b45043acd51f3304496cafb4825a3c9babe66970fa4582aa4c6e18c4deba204aa935788695d9bda49d126274968f2d840a242bd020eb170eb3747d344ec49cdd1e4ebe4da83)
(br 146
(k 7 12 0x2ed522154e8325d1e26e4692e812dc9ba4d5e1424baec58a529b778b1284977f9f43bcda09313a9f2d8cb2bc9f36cdc2752936bbd063bc47a364ed3cff4ba94589693a823d4e499fe511334b90681b29434de9b09)
(k 7 11 0x4847d0ef53e665a4a0c84579df3341a941d5164cd864ccaf3e8ff187370eaef8487d242570711d51f330fa458894a4948a547cf54e6d50853abc77ccd2e27c8f2949884f9d54a8b0bb23c7598875284aa2d30d11e4088ba3e42aecf54aa71621d6422c55e252a72c44b9d51e2c475779f43a8ca4dd5e0eb1b4ddde194a3a6e22eae7547c250735)))
(br 141
(br 154
(br 75
(k 6 10 0x3fc9e912494b3589770907fd14ca27d128b16220cc61fcb132b0c155021ad0aa7112949f4418833e84fa0d1647cef4cd4e2952f1071f3fd8675)
(k 7 11 0x8915e3fac43a8752247d7a8851d47d77a9c458c64bc7f2bc8b5d91ea911e3bd762ed5e186573fa942146d928852a4894585156952a1473212a294aa93aa7c54a7215eb11523e9feba26c3aa7caf84a344586d3a823caa23dea73538919961d5664f0fa1d54e689cc4d996a93f88b1b48f0b3a39fd76a1))
(k 6 9 0x4192ec322c7d0fa12e820efa9d052f450bb999861fc4ec1e8230d335052ea512e4247d3fc1b47f41a9426d523ec8ddf2528a4cea6f5))
(k 7 10 0x11e24d3a7783be8a51505424d51a7f0659aa4a22481266224db537a899aae9bcd52546abc3fcfa1ecca24c8f0ef48d1e7f9fcea117372742be6753145275022866aef41aec3fe4a2bd2f13f3729618eae99bbc5dbfe6a058913379ada5ea97))))
(br 82
(br 138
(br 70
(k 6 9 0x246067cc94548af7c86f1968f126af818cb77ccc24df20834e9260ca7f57d5c419df3379a2c1fd3e9589332e1a778b124e06c3)
(k 7 12 0x10308b998feef3e4d123d1b1033be36478499f61a9707bbe4d122c50bbd033e8f940d3a1e6a7344c30c68187f2bdde55d4545cce1a831de29ea93460624ccb2bc83868539df0324caf32c1f63655d6386a0ca19a89f083abc0c57996efac87791e8311e93284cb2bcab942499336595f2af3b81cdc658873cd3b41c35f33d))
(br 129
(k 7 12 0x488da0f936a0d1e12e588db4d2b432897b29635d9b95d1b636244a8951a69b5fe27c3ad3ef311e4fbe4974ebd46184f8de9bbcc23ccec34993a30d510de61d756230caf10e948af3bde7334b89994f51137a6a535d14e4a6bab7116688af26aef13db5aa71f53bcd070d)
(k 7 11 0x659860a79aa145894eaf79c344d61af50f329cc30c3498f357996a98e81a29f79a0c6898629d2e3446898c689869f41a4c1f263498419f4a779abc418a9498ef2a666538ef61b2e1a29cc310661aa44cd514188361c35eaf708f27c20673173463a26c852bc4fa6e9304ed3ef328af9428630d15493b42a7d2618d172664ccc68bbe48b94ef357a0e1a1624fa2e13f512a29cbce1a22f0d7ca0deaeb)))
(br 122
(k 7 12 0x4744b897539f4ad6196e8116e4cd8614e08f41a9d6e7d2b40da834fa7606514b775be44789da2e8f2cc4798ca0a2e75a7e1a40c8d9ee759f28b89326c75922af23e068122e5d8af4bcc647aa4fa1d699a830317675a06f9207174e90d1f259a6e53ab44390979a752eb1)
(k 7 11 0x2347bbe4b723a3ac97a2ac416677a068d5b834566f724c48c0c50a06b77c8b32ec277337ca4c2668377b2c4789f425063bc8f9988d48c0d63151292362a3ae3a7c81df33246524cc919bbe51d23a3dd039a89bcd50d09f23e6f0314281bbe2a8d6189aa2a77833bbe06c30f7454eb49a06b311542566455268f9154d4ef81a5d62ad))))
(br 145
(br 94
(br 80
(br 146
(k 6 9 0x1fef73ac14b3389ec347c0c29d1e2cc9b3fc6c7b89b3bdd74509e758ff4a5ee26b3d26e361df1b09b9ebdc1de6139bae8a9f)
(k 7 11 0x267091fe4793b213ac41dee8d9074ae4275a543dd1ea523e12a734f91e213531ee8d985ff451fe186ff7b88f8084fa5e731a297c6c1b4559e9a261a3c83a26ff9093746c7f1453aa3632a7c3aa028f0619d51e688751a576ff84cd423cff26a50c4fd4e731b3ae3a2a7452363f93e53d3747cd441d0612f5))
(br 70
(br 146
(k 7 9 0x1331861fca7a5d6653cd14f87f9de974dc6c689862132b3456646c7cbfd36f713657d4f4f8659364120eae1524ed3c68936a7bbc19d36ff998b323c9b29e4da7cdb030254e64293ad14f840d3aef0da4991b30a7d36eb)
(k 6 10 0x7fccc424c33ac6c848ff61bdceb042cce0675c342a666689861fec37b8a78ef3fc47d3e667d06d47b0e063bca79deb723a9f7592f24e81a369f1014d9868f033a02c34793368bfe1335))
(br 132
(k 7 10 0x506ce95256a09d4203673288dcbc3995a9f23c9793e653a82247a2ecca757fcd45a5574ce6e52497cd6362669ca93652ae3fa67414e89f0eb494ae8af512b26d0aa2875254850f6d21849aa576928a99d4ccb25)
(br 123
(k 6 11 0x9bbfcef12a779767d25e3fe3a3fdeaa709f3fe3a3fdeac32a22743d52a4094a3e89b4e96ed230c7aaccb4a6e661ea4dd243fc9f30cac4dbbe8b25)
(k 7 10 0x4052f3fcef29e7f9de7d25e4d4f57f9dea72ce53cff3aa1a1d4ff9a9450ea4d5fe4fda5eac329e17659d24a4bd40c369a4a6dfe28aa7b2ca28528c74fb4a6ddf2526a26aa0dd64a1869f3fc4d47fa961a53cff7a847d3cef0fa26c98d3d0aff92da4b629cc34d64205332d0eef1518694f92bfe6703)))))
(br 70
(k 7 12 0x1fd6646c9abdd863ad4b1d0b127cb775894a4c095999f6ea26e4ab11333acffa0a4a68adc254a5a690e04ac9c6d479de25c677fcce52c381c3429e9bc0d3e047ccdde59c0c7b96623e06930ef2668f81b2d624ccef13e1674dccddf035b8aba7c4d51b4a53f4921a2969e145332551e252a52453f031ee0cf3381bbd8715)
(br 80
(k 6 10 0x1d6f51664f8b327e3a7ab0c21c4dcef27c8f61ab62a11f3d274eb13f157abe41b475be5ea29a344ef27cea3be52c307f13ead94868986ad4784fcf572f98a87bcac7b9d69f3463aa5)
(k 7 10 0x43492a74ad129819f227a812124563a750afc362af97ab0c819154e89f2cc81c35155684ac550913a30e1a65213411f24752a4acf94eda5eab121a4f9de818435ea81a6cde40c81bbd4e3d47abdc5a4bb24e1b037f8f5434658659270d3cc55f213e819f33d4750d1ea86a42958f74f8ff10247c36074d10386ca586a5))))
(br 94
(br 154
(br 126
(k 7 10 0xa73447f984f713e5383a9cda245c9ccb1ee8d85b9fc39a7e4eb309322ca7528b4a8293a9c7f98427cc244a2deb03116688319fc8b1ec399fe933095111f4ba9927a691d286f523a7a9cc552942991668a4ed2bb)
(k 7 11 0xf50c3a8a8a8e85988f49852a7d871db4bdc9492524a835a4b64a423ef7515a4db0307520693a4d1e1272705149d2c5d9275d3fa8aab89309f3992e752247f11b2d8ff24cfed11860e72708936c0d268f0b63fc933faeed309))
(k 7 12 0x13e479d6f74996e0c2f77fd1475a94b6899bfc99adc45cd1a5a66938e845d4d2715b1d528610c309a2bf40a581a7e9614b038fa1246ceb40c30d4a30c81a4c82186f940ca74b4269e40d09959031fabb14a49bac4996e1b54b4b20675c7d0968c9440cbb3aca8a734b236758ff2dc36a4e071f928a51862a76949bdc45d4149bf4529265bbae3a0a2930289cd2624e735b9d4891762748f498835bd0612f5))
(br 82
(k 7 10 0x18630cea6d92bd48b861a7dee759a31d13e8b8928ad94bfe0614e45d273d126659d429dd66589749ca5f2fd04a5ee9f1499aa53031ee45b44ef6192712630c99c5c939e91a8f1944b89f29d163fae5f315)
(k 7 11 0xf501bc933fab62a1d4930ca3acd437917150ca68a548aab5faf91099a8f7a2824d1a3acd44591e1cc8f49be62a22e68c6cf708a96c6d81be5eac31de2cdf212a68a5275166498b34ebe45492a6889f0e6d19389f254d1818ae9a2999fd03598a9255d68d7e8a0976fd3ac2760675be5eab7)))))))))
(br 93
(br 130
(br 126
(br 104
(br 85
(k 7 11 0x10f959f49921e8f8959cd5e1f244abc988af19df22bd131fa988121e4265e3e4a1c1e3e4915e8fa24ee43c33c7c8fbe48fc1cc29523e45883c7ce64c47ccf5154887311fab91fa8a370730ab441cf9308613e54221e612ca30c1d024c512bd)
(k 6 9 0x22aad20e2a3378aa845995149e6221eb312757cc6a615eb38da644ad42106af24ca12622562b039badc50a36c31364992a54d1b4c9024251d103314491b3e48dc1d42bd))
(br 94
(br 80
(k 6 10 0x14e45987291163f8772a87736d441da276127749e5e29484a4c95a4aed87acc4bd1f3086d12f49985164953af92124943bc265eeb11b7688da0d8624f2f28a9a861a4c7d1707)
(br 64
(k 7 12 0x125212b4acc4493a1369d30927768612748fd4e133121257bac1851676c1c4e9325a54e136b497420f293289b3905f44d26894588dacd1324a43e562be635376843e629d3084aed2274ef4324e878631de5eb3092a932b879318f86357d4e12971077686541c894aed213a44c248d95e87bb4ee2128fa1f31212eb41cc25052511e989d65053144c2498bb6a6ab)
(k 6 7 0x83194a99cc4195689282a8812517411d698c25125109b1414ea37074189316e8310fa094184aad1261)))
(k 7 12 0x849224bd1f43d0730aac5092243c6f40a36b3131454de47d870307754e26102ab15694a951624532244812ad4e2848faad86f9161425426188f94a499da8b2bc4b9db095583fa4c4ca7465942a55988fa5e0649432d022648b50a944294a15b1f45b0df2b9)))
(br 132
(br 94
(br 117
(k 7 11 0x26292b54a9a3a1848192abc8e92340ebe2dc24ea71d1eb2557cdc524b7a19539b85bd0c50d4e4a5155391c3c2ae863d8795b94916e20cab25d5f40d0c4f44bd4d020fe33dcc29d4d261cc935bcde3a1534dd474e9845c6a6812864aef059a04a10ef130614d855a040dd029d284ef23a493712e3bc4ddf2f)
(br 135
(k 7 12 0x12b256931024ad254bd27430810893cade8652495d0d2731292a1a962563f21ea64dd4b0d5b2d0c3bcbd53499dab3296a8a562562584a9432b30825cabc7a04afac4a13bd1414365a1a5f1ba492507b23e932b142589a210a87a8d0ea723)
(br 63
(k 6 10 0x143112b113244828a952fa048998640c933d9128f3c861a3cd54bcc447686939779b89312697126792868eb30d50b728656204a8883b098607458f93713781d14589511634581b56bf23)
(k 7 12 0x91a568f12b40d1f271564e9499192b4bcbc50d3a559434bd2eef01ba063e1df1f4ae5e4dd2f3bd660be8511f41a64419561753a8916e9b8732dc6777a5e8fa04778979787b20cb78f984578891e449a05de089779844b8ab25e5e779de265b9880c7353084096250d24ee95cbc588b1284a217cb7162971bc7e4745))))
(br 104
(k 6 12 0x589f495a6243e464542072748d351d9b986475620fa9143d569512f1fd0f3e891c752ad516e6aa622c4d53d9661566acc5232cc2056e559496ac5522293232ce1ead)
(br 106
(k 6 10 0x8fa1f234c417f495895a26e5f9499783bcbdd632e1e8117e524deb14eacc2b52a28a758c2ad13775a750212a5b1fceb2b48fa4675a75620a49026f589f48fa4e9d246173378aab52303)
(br 88
(br 119
(k 6 9 0x454eb1d61966e959968fc74514a4a462a20566085a4c752f75ab44c55e2169265bb41bd661dc49cad2a0bf1525c7b0deb39c8931ec41acd969d)
(k 7 10 0x2bb1f5bc30d2f271da516470f0919d6953e8247493797e8123e9556865a468123e9524491bad3b0321e4a8a3a5e5f8918e74987a15da40c4b8de9791b5f86f54e1f492920812fd257e915684bd240ee3d97e930f0eebf12f3ac1c8773483d9dcab0fa49bd3ab3))
(k 7 12 0x21eab12e611565ba4448a5e87932b328e2566e2553a24f4d4552326eeb284919bd0212a6526e8f61c0c4552628440d0248c5440d024bc8150bad6e13748c558623f0f454a4bad56ef14d47475ab5de47481922ad6190f21e1232f43d26b30ee97a5630c938abbddab9)))))
(br 138
(br 104
(k 7 14 0x24c850f2428792ae87a4f512ad1b3e92748a8430ca8ac66e8d8a8a851b0ce45a3611b37a2c8f50b0c2bd42b736858537aba3c22e6eb73c88db0c2be6e948af40add223bd0f1de9155ab41f49b92f8d9b56246c24cf248a3d862849124649e6e795b897a1e7755a54a8a922bc9b3691b22caf54440c81cdc91d251e791493b88b4993743e0612689a066f57a455ad5)
(k 7 13 0x40c910813c9563bd032e54a2e4578af48be5aaa716235450a3df214c5099c4aa3e0621423eae9b9b40793bca6ae5465e9ba44aba6e2151e21556b1122262a53cae5dec3162244a4c3d72284912e413b4987ac5660ee8124495a6e2629d2ac8e50c2aec64e8ee93524af9c89d65ac40f6b11e4919594932caf98ae5deed))
(br 78
(br 129
(br 174
(k 6 9 0xb324e8fa4a50be493a4aeb0f94e525408eb48b547587ca4cb721e29a964a17e41a4cb74c8495f249527515664712775c3492ce4deb1)
(k 7 11 0x163251df57037ac64a912629387c97a589732ba0898af4d52c64b0f06f4c83ad2348c95aa49475a641273148e1e246a7495d6611d6a15e8879d61bcbf36cc53d11f879d74106d2cd314986d5b87797e53292869bd4a91c95635110f659722dc77a1ebd538989d6b726249dd6bd26275ac68345))
(br 117
(k 6 9 0x48d27a98eef906f58accef127538a9c3cef92af4588991aaa71ddf221ea75e88324ca7141589bd662f5df45)
(k 7 14 0x3543eac4ed07b49892d24de6a80f6b19ccaddab3123539da48d423b562a089914e79256619884c4ef431db2316250acc1dc8926d02809423b56353142928812c5db2b9c849acd231257694a91d4ea2bd106498b1ae81de62b1928b1495daef0816a850d157a5b856cc495d15322648329c2c67b292871fae8528a14996ebd2e682f9)))
(br 72
(k 6 10 0xed2cc76bbc56abaf93442bdaa92bac43caf3694a2947d58848d63256a86f4dc528ad354de2b51f5f3bd862c4d50996ad743c8ad354de11737478529aab78f837a95de8db0e8b03)
(k 7 13 0xed1aab315658bbc56be4a087cd0531308a580945474a514e76acd234c5021664ad2eed58af4149254f947d7cef2e5866a852a25311f291a626114e5292598a057a087a94bda18b9435263e90d5fc94af9dec358c0c4054a5e962496c625ebd17aa70615ec955eeb))))))
(br 95
(br 106
(br 132
(k 7 10 0x76a64ad12e9d1624ca9a10f150a197d234d569230a1c8450e4281aa9218cd353b0313624c44a1cab4eb441da871da9342895a422476942bb532135484c23ca655a2328124c53606a49191e68a879032bc9390a653ab3)
(br 138
(br 104
(k 6 7 0x10315e2be32930af8ca14a695e9d9564ecab3e44da04f220e930de4092b49abc878878da81a7c0e329d)
(k 7 11 0x9a2949d3889321d730304454a790c637abc206329d81ccc1b43c922a510248d229d7c84089b2426f3c86f48a940ee6f388774886f40a744dcda29e6d8cac607250934089bc44f2207374881f2933889340d03194e89310a48aac4988781a66ad5ca2c4e8a50af52a04b909336ac61a2b438893444f2a509338a75f2274528578671de77194ea044990a4eac566ed))
(br 144
(k 7 11 0x3ca4c851261db0f318f981abc428af28b0336acc408851f526206654c8f955ae41c4b981867998f92cca686d86abb034c8264672bd1b819b64a0e2419e441966af12550cf2f776a940f73786f2fd5522247033c8f940c81d54794cd72ad24a3b5251c891aac929da9338876a4a68a0c3ca4dee344a1c954f48c24cff598409bca7a64d1918418e29952d54688b33e4a592c66069d)
(k 7 10 0x40c68a06b10b140606a515e459a24944ca4af9345ee24628ac47cab48d8a6a51233e87cabcda56d160691123929a2038c653276be42b9235590ed18790115187a47251291024cc8e022954d1024e5a32392d54a6902688928e2309b4d1a88712c491a04f9a2c66069d))))
(br 88
(br 78
(k 7 12 0x49933041995193bbb62a2a6a975c3443c20c8ca4e5e91a5715768830ee931061eaa49dd263d63291c564af91d676a4a1f30f087a9badea5a4eb0879dd06ab10a7aa1c1b6d21de66938ab44106f54247abacde28676933451ea4bddb0f42443e7643cd14ce531549acc4dc5994a75d0452c661a0a2ca4ee9326620cf9a2893a0dd66f1d67ca1dea06d8c8fc9b9378ca1c53e329b9be2b03)
(br 118
(k 6 9 0xd111e57aa423c6d54bdc9b8932be1a25ca15c8770659ba1ab32d20c73750b450a4349b2d28c8fa8f54c544d54542a2a2925266e21f497fa156709)
(k 7 11 0x434911ee8d83acf73e98c7ba366f21e1aa90b946e0615f039989b97294a37033e440ccb0d92c5459881a1a851f4d18a8b308f2acfad18491b41ceb48d1d22a689330d21a92a942ac8f8c8630de4c91f37494ca7d54bd43ad03868f7166f548859a07338a840c549b881a4ace12ad)))
(br 118
(k 7 12 0x262531574315350e424853a7ebe42653a4550940acc8a840c561a3f5f248d5210950bfc4ca742155e4e9ee8aa128159d248a9522a4f71330945445542fd59cdc41d151d4a5548285274543c444a1529271512650bf5f2b91378a9fa454fd55850c5475549210e240c548ea62fd1f283a1e1428b204778aaad3a1254ec3c1b491a1498a75ef210a13a8af3293742bf532d1)
(k 6 9 0x132132fd20ef51fa20497a4c33c8e2af94eb4420f33458f5173151492e516fd7cab43f4b98181b4914cc84fd59887a1d523f47e89314d3b25141172a17ea65f2a5))))
(br 85
(br 126
(br 160
(br 104
(k 6 9 0xca3aab45090244af413197cd4ee9512a4c91212f9a9de0e2b4bd0ee957c9d65520e448951d5daa90992047b226623d4579de0e4bdd6495f29d)
(br 94
(k 7 10 0x8394e41d2b47a0441d2b3aa843d516710c64bd1695a24a6a623b5f2254989d6653d43d612895794d256f987d4c2992641d864d441d02ed11309578a530d2510252a1452a0e7588daa6633512e989d64d52b44c265e4948dd0c529da8526309879dc83a56278a4cc4eb41d024248497d2641ceb237319a898cd475c256e0a196e9595cc495be61e61)
(k 5 7 0x1dc5be0e610ee3fd1675c8475c34214a14592131aa626b2f43ceef9)))
(br 135
(k 7 10 0x4a4a522a29552ed08529666768ed4cc95a3e914c4a1a92a156be43e430cae66534424a3312d2494ed3ba948490998cac98be6864a5014cc2854b2511fa6c242964a42656eda9af45e81de86ed8a931455f2d1)
(k 7 11 0x2e456c3476aa411665116a1529d604faea2d094488911fa1a9d2525650913093b6d2102388814c432c2512af24a25e131fa988914e54cca17d5a2133544cc48fbacc2bd15e5693215e4ecc4eb1863a15f31455da20457a12892744e85f3086144cc49aa3e57bad7ad1)))
(br 138
(br 135
(k 7 11 0xb109d589aaa91724443cae52aed04455b4376c84999aa1633329d3a11199949254b9a1a2c99863a1a9d5a4cc4452a2a5732b0e2488955884a9dd5a22d734376be424a9d1f25887988a3aad09d3b95a5cbb686ef0b10f3113e9aa1aa774455a286950f54a8faa9245da3e4811eb2308b3bc7a8f677a1bb53ad1)
(br 119
(k 6 9 0x126b107d329a2ed1a21069d58cf423ca16181e51ea1a4ddab90b12a52b03ca56aed1768851e4769869156c441573b95741868d5d26b14e8b12ae77768459a2930c350879ab9dd5b19)
(br 87
(k 6 8 0x22ced045a45aa58c347b91199cac5892a4e9aa76b443e53a7689d2c48693a76aa5aa3543ba75a319)
(k 7 10 0x15795aa491be4758569e48b27a3ba76aed11623b57290890bb5527c87d3543b87988ab422e223bbb5a28f0b12e61a13ab106353ab4b97c93710d6a891285dab95489114248bb4d5122ad24623b5749a75a22c4ad2e4a92563ba4c3c8492a922c307612aa912a7930cee1db6395c8d1f4f05d6a8f7958d5908d52c61a2b49d10749a22d5688d5434539a222e66ad1a22853d24a999a2778ca75f32f))))
(br 132
(br 94
(br 117
(k 7 10 0x25e830344f233a0e4614188bd535a198ca4a4a9a9253563ea785be9290d0e1e3d424ca92265ea7cd682771255055e48c444b7a1c7425cf2204ca50c961f5312fa085bcdc4d66ea0d0e3a16f434de4aef)
(br 145
(k 7 13 0xf511e774d48ea4b2b1fea7853e22309426323ea79de9223c771ee6195821d3d1fa9d149ba5e7f94f3b8ff53e6a53ea7332be97901a78610fa4acadff2129ea187757d4f2bf43a4892a3e831da28279275eb43a9949496570f)
(br 152
(k 6 11 0x610ef76d051912a47ac447aa43be22a08858ca243d68213af58cccc3a8ed428cb211de3bc77c4e824ac899dcef8c96c12b2b999113545bbd6870f)
(k 7 10 0x13507b25256768ff9a95449bbc4d53d464aa1952b4a98c3a8282773098cc34aac4888eda0a420ee95ccc76d4d43879e44d4ef29a563d535a1a2458890cf4f222c41a26771db5328a87bbd3a3b4a989577ac48c92a3ba74a98ed445de287118784a98e42794b83baa688d15332225b93750ddf0f485134d))))
(k 7 11 0xd128a50e1eef25668c8c26f53097216834377bac21f1156923232eb2755213ab168bd47fa46595518790f22295908952567a97d5248449a5c4a893255733177bb450e1e0eb88d0c88949444ef2321e3b4f715a76c3e472b4a84e90f21e8f76c8c54c778e8774ebad5221e47d0f91a7423cb123e8921e8fa563a254fa24d1112a77568af2624665e774ebada2d5))
(br 117
(br 78
(k 6 10 0x3d453af41aa7aaa4d13795e1cc3b17a3d5a25387d4c24b216a89795e8fa4614e1f255e85e9ab511ab21689dc53e328e850cb787af64aef)
(k 7 12 0x15af93bc15e77d050d404fa23aef53880abc40bbe4abd16240a327c9de2b47a95ed568a444355a3e487a54d16a82be968fd050f23e3de1e49444d055e855ec845289923a919358c9f448cfad17a91908f869e4af23a86c9423e1a9921a544aa3c8831dd5ed16a8af07aa0d432510e509f57aa9))
(br 135
(br 84
(k 7 10 0x47af4d511b7a9111e49d46dda1a2f50a2c44aa3444192b218dbb4a3230bd345ea4ac8ea235d345aa8913a4457a26288ccc41d75aa20c5c92aa2a732b4849ea8a7ac8ddaf90575ea832223be3a7d05321507255e892c844ebe5aa127430f99ca4615d6e3bc104713ba33218da0c2cb43418ee5c877a42778d94ddaa5)
(br 144
(k 7 11 0x779433bd4b1d0a1926974c44e8810ee7142a964abd286245f2122959184ae47452740e34591a157a6893d53d234ad432741dce2852462722564679a1ab54aed0ed1da972564aa942de9e4f52b76be6a6534a6cec952f452bb41e57a1e55a4e8ad76be68617b4f12aed34646d5)
(k 7 10 0xed3bc25d23202a5928ef8e8a52032376af46a95a5e9daf90f9345ea344f96a8d127295a32f976a4476858c744b94aed77858bd4514ed266769c632d57c88e871285ea8b0f948daa355eaa70934b8ef988714054a54d2b91c94514f5139544e2a592840a94f98cbb57a089a1bd4769eaf911b7a8ed3d4d52a8f538925a8c8da29d)))
(br 144
(k 6 8 0x973e4a50a554a6a0af899870742af43bdda14aa927492a0e855ec642a5fe29cc35e81de5ec36a85e9528f12b5ebfddb23)
(k 7 11 0x41c475255ec8c92a46f921a77889a330748d7a2f5f3451f235525959de1aa8929491be6ae35441d630d3e4578937fa46bd17a76bbe8a9d1ea6a919839253b64650477c454a246ed7caa4768295173914a4ad446ada458c661a3b4d57c892a628cbb5de1aa52a330d24648d199cbb55291)))))))
(br 80
(br 94
(br 126
(br 135
(k 7 12 0x8e86384a049ba4aed2a681bfc475257b916494ed4e8772832b24b5384a4c4e91d1fe5511d3da547fbd51623f5384d348ea1213230bdc8b05f4585f30a749b9494eaa7094989b257097689b25692c25feb3076d4dee12f538d8893b41266592d4436ca494a370145a947b8695153a2ca6147e52f9)
(k 7 11 0x42494a3a9aa125f3fc3fc424aa93309fc1ec94a4a7f0aa36a2ea28da9420d033d84d63e97d0cc61547f1ea5f06d45bfd264d46897c9a9da21255499fcff59849bdc3fc6c154ca3b4da8b52da48f8aa1ff4b1a27ac7c529517a9512acd5163fca73b4d14e93523ef584d343465e3f84ec0e3e47cf549612eb))
(br 132
(br 145
(k 7 12 0x2367fd945952b1d07f9ba3613632944418fe617fcd42a737a6a6af52a68d92b7f899d4c9ca66ff46eca11f4111e21e8fa9d35ea53c544ff3746c998feff9a954594f576a74879fe204fe2247b478971fc6723d1116e479dc7aaa43f8f61fd0f8d90f1fce64dd2b7f984a24d6421dd132869ba9f350ad1dceb49286a7d4c184ea4ccaddb45)
(br 117
(k 5 8 0x20439c468624a90d0d6e97d1492d4c408ef4996e127037a8a9d1c812de4b37)
(br 89
(k 6 8 0x1065799bbc4ecbc908feff02fcbcff07b24bbe8a3fced4947f926b48932acd4ff370810ee2fa752618c5155339986220f71b0f69d7684bd27452ca4869aa9c95ff0f)
(k 7 11 0x1d4f52747aa6a5512676911928650752d8fe559a9357acdc3d8889db1b2ca929113b68a8128aff3183a8cb451547a8ea3d4aa9d49c3c7a94528a92a74f61fc9a9ff450ea4ec852e3bc819037a9fc7791181d149a9ea891de818f5154fe998259fe8fa4a88c0e8a979b8810aa4ea4c18c93a9bfc890efa287696f431de93a9897a4eed4e9ee1f4d))))
(br 78
(k 7 11 0x1211fe538ff48c45a4e1e3bdd71d1267c82f937454856612745918f929b3748e061db451037f823d151d49a5c515da24dfeb32723b68b23878338ee4d8a74510f779ec1de1e1dc9b77addd72516624b4549a462baf928b23819d64e4571da7b2dc45a3a5749792a4e1ef5)
(k 7 11 0xc391bdc9191b27aff52895a86f927a3de8695c8e8aed07fa5cb3294eb87c947c8ff1ff6946e6a768f914aed4d5ee1fea50ff23c9b76d1419dfe3fe9e1fec37bcd64612b14f3da2bb43adee23c8ba987ba6dfe8dc961e6d1f217c19e8a8d9fc8f91826c76a423b52533a4dfe47c8dee3d43d5257fa8a136638dc8c7aa8af98785388192d143de3a92cddd6a9))))
(br 88
(br 138
(br 78
(k 6 10 0x1de266ef28a256a4d1676b3769a30f0ef3e887acd030fa2670f3b9335cbbcde68ca440cef3e8f9071a795187c0cef378ef20677bae120eb939bda275)
(k 7 10 0x68ab47c9a2528ef8e85c98cfa16677d14599a277c6c18dde4256668cdd5a25659cec1def72be1e8d8b30caef1ead19b98dda85137204b91df1b378a795e87c0c40972ef3e8f940cef6187d30c8da6ed110f1a261bde529ba36ef568599cc3dd66545a21693298ddf371ee57ae477c6dda6d))
(k 6 8 0x1df1d0a2c3dda12981a5487be4d17aa747590f598b33adde2cca6a54a693ad17a8a6bbc43d0aa6acddb09))
(br 82
(k 7 12 0x1377ace408b0f631922b32f91b77c3ddb21226918ed879de1f48b1dec394a362cc5148188bbe6f152064a5f21ff291dab39bbf43de427690f30c959f20fe458f63ccdddeed8a8b3253033b44a4ed59a067cc3dfab9)
(br 97
(k 7 10 0x2524786f23e6f153f47e8ef8a9213f48d8459bc8f0a23abbe6f1568bb47c95f11f1328a24652ef8a909206778379deed0be81458ef0ea28b451f159b9094844d91e84cac4a69223e267711e7ac0e46ad)
(br 91
(k 6 9 0x252879374a62a7ea12f503bceb378abb48a9293b4997c88aa04f93b43b509499d552424ed3f49b8af24653156884ca12eb1f2ed07d346524cc999a329879293b436903119bc55dead)
(k 7 11 0x2a48ea429d28a43d2390bdc292b33be9b090eafd13a226a929277c3e8a102274eaa99bc544953a166275f3457b877d3612255fa1d454cd44b9029187587cac4ebe43a92b4ce1eef8aae4466a248e4223ab37e83aa745690277833bbc6f31836bdca3378ab4411b42c8da23bc9748c43d5a42ace122cc59b44599a27cc3dfa99))))))
(br 135
(br 60
(br 106
(br 104
(k 6 8 0x23a8175a549b9154891d4aab43ac56a3ab343aa47690220c8f3a87b5e8f943a7424725a889ec8e4299)
(br 124
(k 6 9 0xcb2f49d14a4e95a6f27a548a95e89556a2c8c9019e919a293d27a56d76429913a50d5a0a53bd0c4854a54cf4f50e7194189da9a5369ea1c852aed)
(br 129
(k 7 10 0x21c9088ad753d88a94bd2228c94d908b92b62a445214a4909378aab42ccad90af6ba8b09d80a228c84790656972814462b3317a22a53642630fa87528485034d2f5520f675a475110e7d1025b8ea54434c857a5311e3b9666f4ec9495a7a949518c94d4f6025744ec750e29d4069f4d29a3fd6632d4a91cf64299)
(br 144
(k 7 12 0x12b14b434043fd2e2869532d4a2569ebfd66992221269532d4a12a65a94499974d48c9eacdfe536034f11513d276bea5534eba18970c64ca94eba98265965ebfd67250a1d352e256a92f6467584ca74ad2f5670908ca7a18cb7a1a0d4a56841c8c92a7aa55489dd3c24e9a91cac2bd3b4447752d0d2aed)
(k 6 9 0x12546475967090f59287ac96135114584c444550940915426c22470914a8aa46a910991af44945ec25feb3a88ae9da5767aa9456232b)))))
(br 94
(br 122
(k 7 12 0xf90a6478a7289f23fc7cd1533310aec7ce620d537f87cd4d1f110ff308f97687c8931f9c6820d27ca826129c7c9233e541a2a666268a74059a648fb78a2932372398849cdc91a3c30a768223d1b4ac1ed0e1fa361532347d4e22275a309)
(br 118
(k 7 10 0xa2d045292b91d44d11f209d38d454b19123a294b112a62b68a24d2e255457c842d94a1a57459183d8a7530ca9d09cc6506568a720e7aff286273194f50691c6d4b2112a4ad332329ea0c934b83bd155315a4acae4709)
(br 146
(k 7 13 0x10249bac919fea72462052624dfeb32942994e0712de0745a084794e30c0c5391e53126779885394f4ad32712465b9fe61a89313ada29d0ff918da5149d7587fd440ee5341a754aa91265151b5985292a53d4c8f126194715296e9d81897294b312e52966857fc843464614e4ed0c9348cf629c49a752e205371de2dcee9d102888a768d4dd625c9d48c14d029329e9baa7113fd6709)
(k 6 10 0x98bfc40bbc2dd4e98a8214f31779a29d1233aca5a48a577aa49182549646cc34f4f5ff2113729c4f50288bbc90d950a23f4148444c468a16649a465bd05210ff1cd13113452b09))))
(k 6 10 0x1113adde222ef1f288c0e2aad043d3e420b37fc847fbd499a067cc555aa51114a891a64a18ff50d2aa5908b74548aa95de0a590d4cff7c8a9222a512b8a911095c462a9352bbd723e47ca65a2ed)))
(br 75
(br 94
(br 78
(k 6 10 0xa68cb5432c047688f196461dc3b4ee8ca0c9540891a3c83589ec7a8ca265121db2340d361849941a1c1d4be26484d0458bd44cc6506083a2d04504c2b13b841ac4ca93)
(br 126
(k 7 11 0x12689a0945010ca26497a37317f984478c22cea624d4311295cdc95bfc80d4ed2167691dc4064a94a83538d93949459aa7417b8a73b46d1da8528276924809db69578b314331a6c7714159cac154ca8092ba0d4e1281)
(br 132
(k 7 10 0x444ed12b410cb3a9414aa044a8eaff2822cca9a4eba1ec58a4e8a6507a07f49996ba25651a2b54479aa1ec8f3fcf53b52a23c7f99495b55321dca2bb4d5409541dc63408812c4ca204b18c86523c59877254c649a0448e92a9bfe3a24d3326f5310e5156597acc51657237684aed28cd15aa85)
(k 6 10 0xa0c051d098d95419288b3bd195063a80852c05da81032d064a515dab10a5768f72bc9b0ca99928af29c5994e56a65aa3fc7f91b3dc54cc6af40c9432d3253b54514a540bb50b21))))
(br 106
(br 124
(k 6 8 0x4f48aa529ea9436a6429d22ad14a2e62a2650a53d3d4ac95bdca7a7aaf48bb47a861204a7a66769c6329d)
(k 7 10 0x2bcf5929969d1030924a7693a18e12950cb3d9062b4c620c2655e88d0c5ca4d16212872b47695a2bcda4f4ed42a643a8424ed8c9c5262bc8ca4ccb4ca7567210ad9092a0df1536880a428517315459012225155d948498c66d92a4492a9e50d3321122197334dcafd0c31d3cdb1557840c9438c0420cad4c92550ce3211624e515409430e34f90c653b03))
(k 7 9 0xa49de7ca429908abbcf949ae412aed489031faf91f2ed5ca942742653a18c9584bbe3a2b45988f17132c96069d8a88d8a4a653ab30612653b0308c984994ebe5ea08f2e62a257154653af911b31926ef13a3dc9d4265e8dacddab1)))
(br 94
(br 78
(br 140
(k 5 8 0x212425da7b07149876c854b6912652884a04717f8a576d343d6d29e8ef310b17a9daf9)
(k 7 11 0x3b498bd4988773d6931d0ef404ed40840a95367a9a32523a948f5344929a2770f66198925346423b53d0a94054a75a6c264b198bd4989d6d114d547691224aeb22415ce2a54da7a262fd474ed68815ce2a53b523162388cb30a4deb410b1768769dce21c4ff1f2ed152a52b8d10aa99439253b4928eb84aa41861276ac42fa652665))
(br 84
(k 7 11 0x8cb5491a32ed1113fc3aade621392990a570cab7528ff355f28b102498812956e24daaaf1121dc871da1deca6595d4a27a9289b769ea3b98e471b2221ab43499fe093329ab4d448d53d465506460ef45355d709)
(k 7 11 0x1aaa709b929aaaf1da27b253b502a5112688ed0d557a4d6222c295db1b2366aabe42851261954a0ca4c5f29b3d53240531448a515e9b1da295363b95502264a70f54caccf9308f92364096e185ff3168bf429d0227aa9d14d5111a9bd532102b10d544a9c759129b1412e96e9509b4a9ea6a8f5a088732a64c2444ff1629314f231aaeb1aa319fe0be6549acd0b09)))
(br 106
(br 104
(k 6 8 0x84884a04b757a548e9da378755b8f743aa4428f547459a473d54a644c9214567623b3b2bc90c0c8e89998bd6aa1bc9d9dc3dabc267514e6daacc0e329d)
(br 124
(k 6 12 0x88a2caf99aa42454a5d14e2bc7aa96ba6d0992a43dc8b549154e521529dc9d994f5a18aeaa454c867a15e5353d2aaa632ed27a1263890333071206767abb6329d)
(k 7 10 0x5114a274ed1d6529db3d5494c2949d9289d8484aa7a512749e93d28a95da770933b55e1235d122ed528854c92542552651324e89d01c53a819da95db192ba2a4aa54c48891a6d0c529198accd5e2644f50244521aea95164a5214942429ca064a99c653b03)))
(br 88
(k 7 12 0x4ebbc3be4a2e4813bcfa3bc465f21dc8577a066f14950e3ad14ec54819f23e47d3462a27ad184852c6d091a31d2067d548990ea4ca826f0592a63257531a0c0c475d6918b340e628a9234391d48cf6d11a2989338cbe53af51ee848f54e8a924a7aa744ec55a228b1113a276871513b197c84eacc4ebe48d93aa5286276669bc55deed)
(k 5 10 0x2648e8f97ea5444432c55f20a2a9125444f5b4a467ca65a2ed24281832bf5f21dc88be5daa5))))))
(br 140
(br 75
(br 94
(br 132
(k 7 10 0x4cc23d13451331fd323d4f33126a6a8ef0ef410832a9ab31a292f48d319984916c552744d6623d06353a2ed2810fe4cc2fd14d5408d53a93148d331439b9de92da50a2d25b4eac4288a74094f4bcff9a8ff13a7fa643a90a4ea064a24745214a688192a75ab21)
(k 6 9 0x812c498898cf50258c0c3fcefa29621aaa2a04b181a74a78a78f9257f9255787fa2d25354da1f47fc94a28fad53c87fc953a494752949aa4a136813fd4a6d1369d2266594e92a15ef21))
(k 7 11 0x1152129922a3b6423bc8abe477bb522a51da1ee75c34ed4881be0686a94ad0774295e1230d7abb62a3b418dde3d566ad8483b62a75c34758ed8abe48f8de26526ef14a4262a1ddea1b64b034eac47c8264712c4da5853940a7606206812b4206060ee717ca748692581ac62a15b35075a7503038492532c31a9c40c36abe4a1b4b36594e992b41dc84a4ce2425020ff81c94a73a865a050e2cd034ca7642d5))
(br 94
(br 132
(k 7 11 0x40d149d484204ed4e9ec274be1323fd1258a1451d4b0bf537faa66a6a8d523d0328b53206a9cdd1f7acc40be49ac50a4848f9dcafa3e7fd4d520f68f9ff5340d214ec8c1fe8549854e8aff4c85152540962ef3fd3ab3)
(k 7 11 0x4994a71126d12c47fa3e2bca7102495fea5368af1ab1f14eff42c843e857a051b1de57c34ff529ea08f99bd66208b44d348fc8c495fef914e3fd17311474dcc6afa2aa45147aa8a6d11f529aa92c86a63446d4cc58d14495fe8fc867a9d))
(br 106
(k 7 11 0x40c2bc9b68886a0657a4cdb151a3091033e50d8a90d3b485186769e642a510d4f4ed5290a1dab384a64688eb22a2668a2a890a654b039ea3a06dacb443c8aa57bad158685890d4854b3b2bc90c25daa92127592f204d10c2409a2eb7c8d115e15e8197bb4eb2463d9d624aa6cbcff59c2642204909f2ff4cca6c24535239086175a6490a724794d0df3757923534f97fb46069d)
(br 88
(k 7 10 0xeb2cd033e475a2b0d10d8a89a86340e6f5d759f4848d1434ef8a89ca448690d4991f151df0942bb4579033be4a435da42877c54ed09dc55da61c352215e811de57c344355eeb15e409fe86c0c338ed4092f869fef72ba30e1a76c6d52a51523b4ee5983bbb62a758eb03bbb67657c55a211e5793b97c55f23b50921aeb094a4eae2529365c55de5345368a750dea52771506f5491f1226f3bbd6069d)
(k 4 8 0x132851d552121229323aa4d3a2762aed)))))
(br 94
(br 132
(k 7 14 0x2c47a9e52f0794a91f17d0a2a76576a6a17c2fa145509b1de9e97a3e75a28959363d92a041ea56bac3d9fe6e8d897acc47e0695aa6b1a29941623ed14aa2c5868f1624c8632cc3f8f6b12883ad32409548ea14ca14956c84f2d52a6958774acf628a92a64929034ae8ab1328eb484f21d71f3b4f5a0a7424295984a2a43533284acc27f484f22244dd255999406a3d2c69292a6c8ea6a92caed2ff)
(k 7 9 0x4946abac47c58bfe4b031da0774ad6325a2901264545fe618189925e6121a47e4b5175a747f9aa53e363fcc33b5ee3fd5129f1b11e7fbdd0a186d53b52f0cb6a9d74f0fa4c9862b5da53bfcf23fc44936a729e993b53b21))
(br 106
(k 7 11 0x30c246bf09056c24ed3d9093b4c661c841de2b0d14e56932515214e8a5264ad12290bb49d7b8408ed30cee3b4ad31d7e2af907d30d4a425624cd095686f1032512a40c241c49b379e53a1214ea042b6426d4cc0c7f892a429d37892d15214c92529c5c962ed8a858d25210b1484de4865e7fd344bcff90a6612b3)
(k 7 11 0x86843a1a4ebe62aa51f28484ea4e2aed24214f157c82e62af92547ba124cacddaad1da434ed488ed3d4eb09986861265eb034e87ca069d21a4ec9440d4a23d2ac30653d5f22e6563d56610a7a8f4653183bc345cbe4a2ed8a8ed1da7aacc2b49d7ac0e12b1)))))))))
(br 117
(br 100
(br 78
(br 138
(br 104
(k 7 10 0x9f20624d3eb11061173781afc94857636834a53e0836a9ec3d87b9bca6060854fa0c4793e938babc5f8be22cde1166f4984f5069f5785f2bcaaa6294a931d112a5252378839d95e131b4a06925526ceeab)
(k 7 11 0x9f0ea558a1a853b79a2c1e6af2acee2acbf17e3cd5e1faa1559dc55a7e4a2acb90ab9dc84810f35b97e55a4455a8516f90835783cd069babcb72fcde2dc9babc41afe4a4ec5fd3c3797f3745c0c1bc95589333cca7a929326e4de1f035b89520d333cc5f43d5620c525729316f034f837a0c81906771254d9068110741a7d5f17))
(br 126
(br 129
(k 6 9 0x1435254ab2841a96822dd43aac842253e45d724dd6e4dd17579375fca4296829dd725b94f1a337578bd22d1f20aa0c9c45cdd7f25)
(br 104
(k 5 9 0x73049aacbd308e624c8315f378ed54578fa8513e5f95e27c5f93f6f1cd5725)
(br 139
(k 6 9 0x13e9309f5e849adcab13ebd929615460a6117a22d422bcab409250af2ad7a24c834fd56428511e20ab914b92a0ab713eaba487f27d7a73)
(k 7 10 0x2fcb712597a3eab14a398852968215677286bf92a7c4a4eea7a8222e661427714230a6cbf9282fe8299c7422d7e1853f2913e10a4b94d7f25a98931cc5289b215174114b44eca54c309dc8baaccca58a54d81de973313e835fc9642bd02acb99eccc52d06420834f994559161857a9b04ba857a2860a1cd1f559dc41afe4af9))))
(br 130
(k 7 9 0x24e8b06149a46524b72be4aef24e94a624c5324c4a592af4308e62f64f170bf2dca59b82dcbf9bd76521625bc5e621dc77a6caf2f4bf92c0ca9931818126b780877aacbf50a2eba22c9392745be41cc93948a191bbc93c0e9f45)
(br 142
(k 6 9 0x26694925559255ebbc45d3b4f97e0736ac5d6e22d0f2fc9f2864ee2e50c6a985a2ef5589906199bbc6a90b171aad1578bf22693a1e8b15e4057f3315e20d3f1715e4fb457b21)
(br 106
(br 144
(k 7 11 0x953bc929a28b8899ec24b3b30a4dde2324d93b3b9a32581abc20c9b9287d22e839e839a6c830932bddf3d6892a284972149d9848788377cf516048e932f50ddf4f04ee9e68d0ddf3d132594c23991f4bc94eeab0949cc610e73d7793b999494ed168b91712a3baad3b9284dc9606b7)
(k 6 8 0x5146889bc0c2529dade66efa2c640ee4ad45de1cc41985a22a24cebaef07726d4226ea3035b8a8bbca8c0c24cc281b455f25))
(k 7 10 0x531dc9b08381afc5ca842dcbf5c984818419654ad115e2e4771053e2e47340c5b94e9e6888522c2b93e835f8308a669344a54dc843c9164c85326441908bf0a69b408650bf2de065350881d452129e5f90320caf4dd04c345))))))
(br 72
(br 126
(k 7 12 0x253039babc4de06b713d68aac1269f5c8819f34b4dd6e3e43dc0c81903173158ba4d5e1177aca48bc543466e34697250f7a58af9bcd5668d0f927d561fc5faac9f1564c89f68bdd6649517484d124224e2e46c599273768cf424cde4dda3152067c8ab90a2e4dc8f68a255e852068b93246c899068f4597e284af22a3fa4c4993e09fa4a4cf513d9babca1c0caf290fe2bcae4fc6d661128b2cd56a5)
(br 138
(k 7 10 0x2549b962a50d157b547c8559671b0b320cbaaf8b846e2eaf6889aa92b33442fda20ce9315d6737166459a2ab52820d5f1715e8b345ab3d0670de7926e6aabc2dd359ba2e0622cb908b57b55f220e9b87f8dacc22d5ed50af2cee27cbd62e8d)
(k 7 14 0x22c2bd498bcf47d0fa116b726e94abe062bc224faab7c84292946c943691a8b5987f29457e7a1f652af24a8da52b313d3eaada2f512512626e779a293949295b889558ef58d74fa1263d4c2af1424dadd1a20457bbc495171f55ef91061f4c649956d19e8499f4ab0c294adc0933ebbc3a9268b34556126ef5b88ba0430bbc8b09b77906d10ef22d267d57cf642d5)))
(br 87
(br 126
(br 73
(k 7 10 0x529e4469c46f0b94f9f4d107d4085695572971212062e2b51668c54809a247c7acde5253d1f129454db374088d1323e994ad5cc0ca093d22c99408ab0b322e7ab9908bd2cc4de4b034860226a92a7a8acdda285)
(k 7 10 0x7d1215297a8b12e42a644cb4440d4a2143690a995ec044dd16345333189f345062e5375982cd1b1722e2ce9e2866e8b3462a0d14fa0c688a1234b937acd0a0815088146cdc1433746ca445932b9819fc80a6e3446890247a2c4597a42aae263e425d7a42a2c5583baad0b1710ad141883121429bc4ba0489a021328b9b95d661173705ba2c689ee6e651454153736a060689))
(br 138
(k 7 12 0x1a22c62f3d47445d0a45cd1588689748b9a245e3a8550b549e893368508ee6d06a91e7f5086d58cf62e2425d1424851e6d4588bc6cd511649893479b5a2a502ccc245b55f206322deb372e450926284c2d5818a12c4a7a968d883102939bbd4d58ba344de0626e938b8d515f79a2e5f44c7ca062875f3ce428bae42de067c8938bcdd16136d511e45cdc08e8522e619ba4da2ad)
(br 144
(k 7 10 0x4cd1711e6d11e14344bbd568511742847a36ef30ab45294524e4a2944c8499f499a5cd4da089a2516ab2e49ea26808838d88924d571d05ca4e7a80c950abd0d1428854c8ad0d19ea848ea64c20aea64db030ad4c9848e859a867a853f8599de68a151d1326d23a9e9f430ab526d5)
(k 7 11 0x8ea0aa13f9264d22e1fc93408f945d433d0a58ba0a3e5ea20b1b08b38aad7a8910577a2e7c845af4d53d44588315a938bc16c21e6f51353be3a92af6826120a0933ebbc55c5daab117a4f5aa4f5ead1))))
(br 126
(k 7 10 0x3dc3591249a2c569724bd1f558ad2953f2115a5c88524d1f55be4266929e48b5cc0c5c9f2818817a91b0c2ab569051168d8997ba0497aac24d164bd4f8d8997bae50ab310a1fe363c95f2ac55cbcbf0a12acb9a88bf27e37253087abdc7306b8d9eeb94c8225572f1571f172bf0d644a7d16bd)
(k 7 11 0xef55c748e8ab7cb5446cd559956f5131928ad1568945c1424d0211b8ea4b4130af411249aad5a116ab23645ae453d664f9726d2364583091285a0a671d030ae5161d6364f4bf3cc957a0459f526ab05ca167a8eacc2e4ef30ab5ab2111b142d5598b335490a06ad308a50b981a364a1671d1726d0afbcd665ca3444843e9311267213a9264d5031566a9732130ab51715)))))
(br 94
(br 84
(br 95
(br 69
(k 7 9 0x9d46c80c348d9034ec9417ca62a76b24b03438a1c74b587597c94a99099bbd4c68128a50e4a2a7252a6f58791b54d031565cd0eab11044cc5017e88d9729f21c4bc9f3292f55bf68211b4f9943a912ab28697ae6ab3523a2e4752764a4d4b0a6a5cd55379990f10992cde06b7)
(br 85
(k 6 8 0x3f486a23451733513e3b83743caf3dcc67d0f27b83b90e538d8f730883106a9837294ee534ec944f892941a4a74893b8b1224c709)
(k 7 11 0x13e7d11b4f89f4ec9418c9f84a1418cb14b83fc6c1479aae4ff094684089baaa3ce834786a47254e94c4092327e3611b2b9fca8ac61a40c908965050221c3b95d4b0d48c50e4a434f5496469f4ea6443511a2a6a0e335445ea54c52c6c46c85a0c34fa404404ae4fc6c80c35321fb1b2069d849531e70d1534395554cae48d3f1b0811855340cae54d0343a764a9b)))
(br 135
(br 122
(k 6 10 0x830439e4a13991740c8d95d06a724a2750649542444ae2a71b31a6ca28839b86acc445cdca697a4c4c525a8a1213a9342542b7116514932744ed4e4a495318b8a9a4649a22532de12ab)
(br 106
(k 6 8 0x24cb716e53c849e8399073d53c4420ca153c7452dde28531104b9a78b928488a46839ec943ca3a24c53c8c3bade9a11aa71de4b09)
(k 7 11 0x14e851572313da99312866e932dc4dd2690d5488926919494dd6e14c39c44b72832324ddf4524226e82a50633a93a498535295e4256e29c29a4c91926ab11611a50c24e61430949ade9e05d214f2872bc5390629a4c4192624d5d216222149d9188352aaca58732a69384ade7a2842861257d1418d0221e4615d4b1b16b48d0e0a6a14985752a7425cea4e8af49aad3725)))
(br 145
(br 85
(k 6 10 0x11f1ee9f3be821dc970c69fa79f446d313bc7da894553d1f3bd262e43bd4f3ca3745308a7a3e773bc615453b2512547cee25cc6142752c49aa249e112d54d4f52f892a153f09)
(k 7 10 0xbe77a4c77adc4ea36494f54d6129f1261093fd3cef1de935b87d29d09212b92131b4f8931fc8d93a872123d5258da7d36a123e7792f47c14e4aef061928d547e12634d853d258d9067d03acd4f556c24808615680fd3a8d994f541a653e97))
(br 85
(br 160
(k 7 13 0x1f4532dd55214a78af3be364448b8fd143be8a0ef29994299d45891285888af3bd2624cef5bc74a29452bd022bd262bd6efd08b1164f8f845a24831dd5e46d1d77a94989218e85b88b83abc45c7cb1a132f89822516af2132f7e844a2c45c7caf52cd43a93a514c29e8a49d49d0ee57a4e9e13f1b3dca29fa6115e52a7457a4d3725)
(k 7 11 0x8b125328a64f4be9303c8c3550ef8ea6a65b0a7a4242f95f1722dea830e64f4f54390947484cf4f52fa843bc5f3a9627d0fa0b62babc15c5d9a97d162a28d9164f1fa4c5ea5f12641abe2e16f1d4d61289))
(k 5 6 0x7317439a041ce3e8705f8fa4c3be3a928f5496121df1d1e7251ea92c2526b7)))))
(br 78
(br 130
(br 132
(k 7 11 0x17e8b2cc59c5c598ef298933290f3bce6103615c5131d10224cb74f62e89cbc2bc9f418b19e50a5254f16e16e7920963513989f20cb589f2bcf25ad07518181dc7b57d4c4f96ea8c5c2e88912e77408651dd265bbbe27310b74c9690832fedea9d244996f51308ef545495081de9225e869bdc44d97e52cee12e7777a061de97a9cc5032516e4d97e2ac972fcee2c53e43c989629fa994513e5fcc60723)
(br 126
(k 7 10 0xfe578855fcc457a9ca9a0613e731843989f30be55394d3cb488b3b88dd54c218513227277c89f2bc93afea614f2781d044dc52cbcb0c9e83171511fc9fa589340c579069e25c611fcaf4d92740d7f25)
(br 162
(k 7 10 0x13126f4f26f4107b1dd722c42fa05669721e48d3e830ee14b410e230dad06bf050a4c97a04ab2f9273f830ae4714f849e06b75fa2c919133ce4e107274f90351d5e22c39d4cb348c1e4ae4396f038792948dde16646d4354ce72914213e7316eb33cc9c2ac104f2508c27b778ab4fc8e9ea7)
(k 7 11 0x24e26cbf9289ea9d25919a493a4a25f174952624b0349c1b54ea124a40e52615bbd4246a74969648d2e2d6990f65b93ea754c3d89f4996f179383d907170c22996222ce21e4834ca4c1ec9f53c8c388990f63bc9f39a9cf25fade073109749d321fc9f2fc4f90f24a2ba7d06a708392c0ce2a5))))
(br 95
(br 69
(k 5 6 0x9f156810b326f33929552c24dace4e5550f4de06b7)
(br 89
(k 7 13 0x15cb70810be830617a9ded64842fc74f5a3877528939dd6e9923a7a90d4854ad128a7ac242868a0a67128438943370c34110da884b909519b87992e8279097298c3552a284b468e1434529e7ba1e9bc25020a681102d152881081a29fd6f25)
(br 65
(k 7 11 0x7e9234852786a650908215d72389094085054b454c85730c9414b929a2fd24b092e94b49c485e62649298479b46aa21461a0d1e1a090a04ce42aae4677145a0a8e918b5a8292d1ca29ea92c8d3251c92c8e12147928e2610a592a1452a472768a7c93902918812a290887a0a6486a4a90b454b03)
(k 6 9 0x1eb0924679c946890f53202294819296f0304094cee3f47ed5499d144390325308fd0ef091e654c5283729502294e27729c950aab))))
(br 135
(br 132
(k 7 11 0x12397a4c50adc19526123a08b198bd450c9536494f52856f6b123558ab419662acb315e932dc5bdbcc245d533bc29acc7aa9c929aab739849c854107353966814287715639927532ccef4b9e410639967254f5022ae46d1)
(k 7 11 0x14e20d3250483308f2f54744b90a818419563d206652067998897136418f53cc0e82137292064ddc5412dd43250b77a84bd8c3cd4c598a628537031de938798192ea50ab778ef4ba0723206b792d444f45bd3cd16a810aa72cca63b9e426eaa3294214cf293166428838192ea52de4b21))
(br 145
(k 7 15 0x21268aac970b94bc0c49da224a1e4a148612689dd572f16e1f27aa3f4b25d565f0811e4a18ea1a9ea9e7a8b1285365b8ee14243a9cb7819fc0c24ca5e1a0531ecc24c94297928a12dc55943250c212e39a047124a6155942a7a2bbc2e52e20e8220ea210a39aad4e4754528b253d532485a20613c841a79a325083a0bd6129f)
(k 7 12 0x96425027f0e645a071f07799c9e9a25f0a67f49acc4265e0a72553c7ac24fe4950977adc59a3e24b451a2fd27a7a9a3092f8498d117d0717579253441e4d192c25de0ceb324a3d4a592f25499253d5027712f1f0e64b9451a3253d5024950d25c4bd4273498f54256e5f1063f525238e29f0f584890d5545494c268abe82ab)))))
(br 87
(br 126
(k 7 10 0x4b9e48522e25c80a6285459a21ead1109aea2c849e49721245a16828903d90b354c94a294fe21442cd4a544afc4c8ab4488da64b92368928929207510ca2488b55a24e24bc9ca6f1d4944c89b53ca445a2e2792e81a250305)
(br 132
(br 130
(k 7 12 0x79089428ab3ccc497885989412a7311b49a117818934b9b41e54e065a9c7526859e9371de41d85312a71344a0420c638d9aa25c3da6d024982fa4c5f98d1342ac4928a482ae9339a7c6d25798b5cd4a8a4b470f68141841d0c20c9b8dac4c61356b1e5251dea4a4a2266f1d4984c6c2931dc4591a4baa2ad05bd055628b3140a262661)
(k 7 10 0x12a42906b11164d5068926a184f218c6742a4c22d0a1dc42a266a7ad044dd0a13646a0537928b12641e541a4a06817a8b92ac22d0b4108559a07379aafc282614086a984b1888b1a98b114e4492e1ecc281162309131141830a0566156484ca484ef3cd14929177acdcd5058a14d59ba4292d4d270f))
(br 144
(k 7 8 0x52d4a8927a92a4c1065ccf52644d1285126528934b8931aa83126ab4294b25c5391249a1424d7224dab033cc3c49535294ca26a99296aa28a92a64a53c8630c622eaa435a29b09b2b8b931a643d8ae55a950abf)
(k 7 10 0x16222d2665224778ef24cc220c7d5891d44d04282614064a2cca50b1a9a4e3b0f14134468c7e1a22e3a1850192afc29d0214e819e824d16559c51229c41c5c53a4a24c83126ab8bcc424d0d8ea4a4752577d04c215640973250c64094b1b8089329c5590620cab49c5d6305))))
(br 132
(br 130
(k 7 12 0xb928423a5359a0448e9e8788177a9c4c89eae4a24c459cbc929ea599353d4093d50a4c8ea36354ab44e6226f1d48d1b50859ade6d40a2413eb92ad5340e8e11222e831b44e6a29e879dea7408539564f8f45cafe4629e77aac9f2844dea71d48c4f9df1349984a385fd1c77a4e6e0c21ed3d368634293953c59cbd03490b35f93e31cd63609a31cc498c0c4f8bf31d2454d49184c6ab9189f1732f3be26b1)
(br 145
(k 7 11 0x8fc0c584ad3d4fea9a067b1425890e0c2a11ea6aac4c69b2263c8752c49aa249a984c6063a1a4b0fa9aac3d5424d440bd56216231cd572bf2862365586d5ccbc559734f9a8991e4a11424cd3c5cafe4a1851b2adea9f)
(k 7 12 0xef3f42c458d5a611d489979fb352928fbd48e94f929ea4f4b91849e8c27954c44a273526aef55cdca088306122459ac66b37328f52242988dd053730912b313746e6a47d3746deab140925163355cafc29cab2a6731de8307955acc5894f55d2f54d661d4612255663408f54c4354b90ea30aae872502aceab3a4cbe222ad213bc6aa4aa587a9ab5b97acc1626acde3a92d4d270f)))
(br 126
(k 7 10 0xf22cdee8d9fd2f1127ac7c1729325e894594e1435cd171f3084489330cbe82ab14f3f8795453227c2ac939793e894594f5389f093949575107320d3f1b30c145089aa251640492a022cc83449953215a4d5670d0b320c9665308991210ab514c9ac20e8e9a98572bf)
(br 144
(k 7 11 0x8d9ab4f1025284c9944cd54aaae66a0a55cd564abf0a76a8a12949b92c3c5289ed3c9929e4627a53b542acc652c961e22c4594f1b2ac43e366aa6453d4e29c6124e1e5fae6aa226b329c2cdef0d15518cc24494f1b14e23f1344aac22d1b3dcc2b9a0a14214c247caa4bd4f9185cb542167b25878853cd330b3a489f295065cc34294fe20c8b3ac957e79)
(k 7 10 0x4151d14e45c34aba0a24116b34981e64a1e63a46e0b3d53a0422e3a82925117059892349477a1a20e0a92c6c8689f43cef8ebde8261081339410b9308fa53c16361125ca4ca50aba08b982cd517010f746d4eb1)))))))
(br 92
(br 130
(br 78
(k 7 11 0x10d206184652fc9387191d3d150c22fd22fd7ca7c24ef980a942074f4f86f5987ca929f06f5986f4fc5e2a524a4acc9584ac48b90914345398f945cef29249942b3a5850be50d9383b91659a2f4915e48e92f98a94122f1514b2fe4afd0bf91c2606b7)
(br 87
(k 7 12 0x1aa568469ab0d46e9e3544061a8d928b70c2d511ab18b91721a21a2ce7a818bb544f62eb142ce46a881a6a7f24c9acf477a06b14693d16e499855b0907cb54fa2130314f48be49894e5887927a83a4527174688127c81adc48a4d5b150206728ac5d5622a9340d6efd)
(k 7 11 0x4944994e7916259c6c529aa8b1034587d1de7ca068d2b54f153f449949598b17792381c24459aa22d5a21b1ba788d2025fc364a15a932c6b714ed52c62e4f445ab43bd033e4fa3e53515b4940d174f0fa3e51a24d5b178a8598f911546c5d261e48b2fe06b77e850c5c4695a9ebbc7e8ab162ef56d2492a6a4d51a2dcb19e92316f1556c0e1291)))
(br 106
(br 135
(k 7 11 0x207251f31513140ca7be481859d3d5f178aa347c8a7be5178a8579b64245e134d24240d21a2845be4ef40d178aab4455f22ac45a864211a91c55031238abe4223555588b3c85496645d7caf50c869e40e4a40c23d025babe2f3d)
(k 7 11 0x1e50922aaf0b18aa1285058abc8524e1a848ef08d49be62a91151868751867aa901767aa99294911aa915e4f5eef98aa845389529eef55850d34499de50a9c86a4a84aad523e4a906d3d926ef0f77c89ea4d5277aad2f23))
(br 126
(k 5 8 0xaf8196729059ca4af5bbe45789114e8b12547892a14def72bdf2ab0998183fa9441a75f2bf)
(br 134
(k 6 11 0x5baa440d6e9d1629715a3c9412c4af42808d77a4e2aad4884581c6a27b9bcef23d26a554aac5581d606b7458799acb11e655aa54a0c34112179a94b1103a0a7c283035ba2d3abf)
(k 7 12 0x1de819e61e6a11168d1573d7c888cf47d2228d54854a9c97081a2e8d5bc3c45afc588b17c91113577ac48b94e45be522ab568077a7bbd425f91ab7242a50b78789146890c957e4dc77ca5173cd42f914d4a5de8183aa47337c847be45bca42cd6f0f8bac53b15)))))
(br 95
(br 88
(br 78
(k 7 10 0x4dd4c614543d6a6a93e48682a557537aa2ad11e61271861a851f25450924715246a0c9da2f541a7c80941425ea53e2a48d2782915688a528345212409276893ef521229b1948da31513f0541c0c1bca5344265098e90982d250a4141bc7f68c55424a52725293c140ff3768c560624e6f085378ff490de8487f6897c504de575328485f1bc7f0de6768a0deab3)
(k 7 14 0x81c5408d40bd56681c248a9f211531a148aa95a24147ac2446852cdd071581abc59a06212b32130382884c0c9f09ac6e12b37a91586a4423da246caf3463a46cf71067d10a46e6ed10c6af8690d11ed10998e8aea64d186a144191d5593709bbdd23434c62a30d426064fa0cca20c18d034795355cde327d055cd5ee4cd37869338a8ab84a35eaa9))
(br 104
(k 7 11 0x7a8f559a74548f34ea7c2a5ea3f454bd44bd43408a127aa4bd647154eaac3e43fca42266e1fd070d0b32ae7a2328386c55224748d9ee1d54b928f70ff519bc355240d0d15610659bd50332859abc4f66f038cc54428495192cea33781a3a09bc0e53517abcd3aa5)
(k 6 10 0x22c4e90d295fa99132848814dc5492e1dd3a9959bcc5989926f09548771fd3a4450309daa87aa76824550382d243f53541423dea82c649ac56073745adc22516434524ee20516b308b8abe53aab)))
(br 91
(br 84
(k 7 12 0x8894d81c9481c5d090612053a5786f15f37459030f52890317848425274d91853d44790818ca4a98a748b2bd0987a34236a24bcef48c8ec3c87c5d3a24614e972529d2651487d443f8de9b91d87a7566a11ea44509468f54a8ef508a111d509eb1710f889ea8b425122a223aef3c95f2512187a2c46c25264652542492a32710717a91943cee57cc41dd2b21077928a59dc878b93337a853aab)
(br 78
(br 80
(k 7 12 0x149948af90bbc2be1e7c843eba453e549485df2509b8190f2934b39c5c398737783cc960621e99c0c53a4a99bbc39c5e2a45d2544e428122e81a42950be1cc29e969b99dde455211de9ba0b45379274642926fa7d2c14e2ea7cdcfe4761eb3)
(k 7 10 0x899dd173bc2c5eab322e1c64a84c0c7c9662bd3b77937095a89434f6432581892be457c5ca2a2aef24a84c0e0a79166425022bdde20a8bbd5f22448113745438c644dc94db5108923e6f0981a344a838d25662927acbd0f2bdf24ecaf0e224caf30d1445a9257c55de166465de9310f3c9dc4aabe42ab))
(k 6 10 0x116a5254a12c482962931f224dde5087c9dea11deab919170e64492653be424e42928a194c7324e2aef22e2864b0387881c5ca115eb114e284af77a068bc5481c260a91)))
(br 85
(k 6 11 0x2b487a94126449bd4a26f4f4bc2731d7aa230f6aaa4204ce126d510949c54f52f88b0d55487929452c662a9311d8a855475aaa13d4de4f8a10e623a6f5491d8abd61e9d)
(br 135
(k 6 9 0x15e32a52253194ec54235ea1431508da0e628ebd53ab1085529322642663a9e9bc508f2871ea92a128d548af2848a8a55667aa1c0c9288d98bd53ad5)
(k 7 11 0x2be6f14d474de499fe2ab12944e91d54837a743194aaf8ab549b86f27c214930dea18aac53a15f41c348d83fa0e1aa9142af2064bc499fc42a7c8aabd069d528afaa2849fc49a8497a0c8ea7a8691d5084990b09469bc284ce20c5091a932f88195cafa9e933f897a4c8ea844554d4f66f0337a74175260da935282ea7a934e89d50abdab19))))))))
(br 87
(br 126
(br 100
(br 89
(br 66
(k 7 10 0xf63fa84912b248b444f8de405321126f45c68a7c999b9cc1bd375153248880a4b0f127509bc4753e34523373f9013b443e7a25d0f76d4c3295a68cdd26811325644cc0517318de26e9f142489374fbb4529174ed05509bc5093e48b44fe1ec379cd131b0fe0d739242809bc5ea0a2f50532a2c358de32a6526b9)
(br 82
(k 7 10 0x26e8b4cc9bc9ca1a4e2266f0321e4c865cccde21f2545943818bd07f50843585235d2821171519703a889948cd66e6506f3f837b2d120de7f29c920898b9326f2fc449230514181a92584919acdcaf1b1122075f1bd3240ce21549bc0e02086b0d7d230d)
(br 86
(k 6 9 0x1332106d234fe1542a95d12a10ca2074f45ced8288b3b62a1bd410df5f22b0f7aa044590223a813f926d1)
(k 7 10 0x1011049aa2a6d09ca84ca404f31d1019286d3293522e9aa862ab9089539268b9258086f26437a9d42550da206a0ca4a08931740bd415c6392a2a10f38a4d3645c8dbb4318ae5f87f32cde6a910d14990f4d8a74b88b1eaa746832c75451a2f5448a2a0a7a9215466a6d07b358d15388120327253034995532bd))))
(br 73
(br 138
(k 6 10 0x13e81a947ca0645a2e8d14e94a2626d3a2268b56a0418df21b442a062e14e810bf29d1a6d819173b53e26a8d45a448b88b559170df030ed56a7c42a2ebf210ca2155a475172ad3ad1)
(br 124
(k 7 12 0x55a74bd0d193a0655cd418d174697a244813453b2508f8b97a1549755a945c88114f495726314676173214957a24a7698c811128b55955137258b88322e5ecdda2851175283ea75020fa9d488ad1579ba15a305)
(br 131
(k 6 7 0x42c5c4288525d324e54176af413b4137871205053e917415da9f15a4e8ad274e62f5353d5059389d0de4189d5fd4d0ad1)
(br 82
(k 6 8 0x21455c844bc3438a7c21442d44e2494a72a693d6c4353253da64225c45ad32780af4a0a023d4892fc3692265948bf4e85e9ee1b03)
(k 7 9 0x344bd1166886d5ec9c3d62e2b5166889ba1e6d3d57a7311722d7a24f3768a1417a244db359b86d40865264bd86865154f594c0c29c7aa642b6ae8b86845d7c569eb291ea2e50a998192754cb91128b0f540a9d7a4141728b42c842764a7ac344690b03089768b94c8f52248153af6d297)))))
(br 85
(k 7 11 0xd10a142be47c89f4b907122f9428855e889a02772f54a6b2262047722ce62ba44e2a8b528ed22cd15e82ea0c809134066a50d0144e428b0b1c5d0622c7789be41462622ce222e02bd42a2426e4a8a92b08599a4b537c88527b158b889083a06a6ed5e883a0d3e2434320e7c9338aa0c103178a93383842c5c7d7c9ccee494731023ba3a48c55a29d)
(br 101
(k 6 9 0x1cc4553a2754b0d12926b174089d29c6f4b88d2762a2249d29d4b030892754a1294de064ec5c8ba42ed8aa7c2e64a1f4910de8bae50a22a831da5398c5391317468a72254af9)
(k 7 12 0x1ec5cab62a2b47b0f729434569071b529fc296362b94f17294c3d373da9c828e6408bd10532a94ad94935415410919aa2b378d894c3c80943373d96e891257c897404d627c6895b1517a1ec8342be4fe05063694a36062d2815ea5c86be54e2f4a711a5e90a216070111a5ea0d122f481043e2a818b90f12540c15f243c6f688975e9cc3e4bd344f6831a24b92529d173462a5151522f2524b057cc0d3a9b)))))
(br 94
(br 130
(br 104
(k 4 5 0x26c49e62931279b8ed8dacc769021cd12ab)
(br 64
(k 6 9 0x2254340c7694e4191293294b1aa623eed558852a6959129749849a9c44a2e0731093225162ac93a4ddb0726e4dd0a1cc858789929e4e4ad371124c94f4353e0609993a0645a4d2eb3)
(k 7 11 0x32a1424d2e730654992e3b4e608fa9a4e4e29ea7819e43992e12b54ce693938498aea781a245c9322128f2e411f0325c4b9cea29949899226aba2d0915384cc51254c7917222c2e4449e5275393cc5da51126a88b306d988551b60641cf2934c88910394889398f941d575597293458932cc49a2441a6d4e71)))
(br 135
(br 73
(k 7 11 0x22ca749439a072906529c834b939495093b52959a043c93244894d74e224a25c8b95d1444c744dbd502112971ea8184d0439a067c8ab2cca2caca2c0d124ac3c97e4acca994e822e066523440e3e7994cc422e655c94f22481884d050abf9b88b9965301)
(k 6 10 0x2154e44a0494a0244a94418ca44adc448419ec8925d022256e54d45495da9b081849a2214809031716f093451220444c6c9cc7d2576aac5385926c851ea3290b093d8892754a495dab3))
(br 95
(br 73
(k 7 11 0x21454c7f2740c8191640ea27114993a070103f93a064c50ad11166888b13a80a429913ad1938b93b4404ca994b88b0449b4ca3ca6498b46061125ca2c4e89d98a025ca644dc5198b450b551271fd321ad122748b0924ec9c4e89d2ac0ce222c7ab44689647ac24f222d250be8905f1653a4950132a6427662d11c50b41)
(k 6 9 0xfe4e912495da20241a249d13aedaaa6c68842a266a15283528791068976aac4493a22444a666a0893da654a275dab3))
(k 7 11 0x101266ab93355d728b093808814ec2440bb40ca814c501ae846a3cb746e2e45d1d16945cd6124053176a244e898a6a730937ace512d10895b8f9225262154a1270112a329ea9d1338985d49893228f55ba26123d50720e56c42c4c9ad0eae204932de128945846d313ba0e791254d8a54c4ee83a041ce3689768ed0e69d1574a9ea9aa25a341))))
(br 104
(k 6 10 0x1331b828b310a45c994ea4d7eed0a97688abb53aab0ed878831122627cc9d1540d2737828933b5050a9455da0d637953532267744a5556b7)
(k 7 12 0x28282a4c4eacc54966ed059a44932760a3e503274499158b91581894a54286661be2f157cc3c7c93a1154acac8ac5c1cd1af949841a4c9d81c156e22af92cc7cafc8a9f2265670f12241c49c562e5251b59c15da2542548b45e2a0bf92a2e8d7c82c6818ac5c3992a45d0af982a4c48952123158b87d22a8d7cbb556b9))))
(br 132
(br 94
(br 89
(br 135
(k 6 10 0x184d10829aa7a97d3a7908d5387a9ab7d504c26314e51553354c2448929537a92a6a984c71108da5e8131bb4338ca2a681354da2a65c9ab81308c60c72f1ec4093a6a99cf293)
(br 95
(k 6 10 0x92d3ca5cbc30a4b4720a18d0a1ee44a6442925308f268a4ccb370f6264af1b1023f868a14b2911a89e42364a9b98526d513268899768a592c928c28195d020da30a0424a4a791196ab45269d)
(k 7 10 0x1aa5126a929ea275aa810da6a8893450a24a813453a831ea42877a268924cca4e88927433a4d0229c9d6aa5c24cf2368499e46d2884913a22d0328b4b3c9fc2748946893418a7a4c894b9b502214499e5a305)))
(br 75
(br 135
(k 6 11 0x15310212a8daa6813084ad143292b535898c24a8292a61318254c2b12262218d3376aac5cc7aa434345937165505ea82d14568fad52e656079a2a15252d705778224f276a152535495c16a693)
(br 130
(k 6 11 0x47d132d6bba3f031e68d92b47e0609b5898c31d0d031621132b30bcc448b15ca4c922c4812864ade6612d86328f030a7408ed51d6250d12f30e64491a09ad531a4cdb69)
(br 140
(k 7 9 0xda932c45889b485029d1de1244488954a2e6a27436ac64a6526a768a724d021e6498dd6222c3be66ed98a14988da958791244e912409b606f504cc8426a052612b79a06814e89d21492a56819b562d5)
(k 7 10 0x498b1184c689d5c49a2745125a9a573308588885498ef44c24a6690a1490a55da1163099418c9218d16859a9eb410c68183dcc27b798a091a1acf231a144ebd41b521459379589bd0cf3819945a4633686d1851a445213cb5526bf))))
(br 152
(br 85
(k 6 11 0x4dc3b43bd12f324cf21ec30a26274b29ea18499a29d24a79079bbcf34511313a596c1e4a91aa9d23285a5c842548d3095251ced2dd3a21447bd51333089a1842a25270f)
(br 95
(k 6 11 0x1124ccc64192581a6c45d3a23cf629f034dbcc7a93a368929947aa0a45ccb3727492a6a82ae495b54c252c92ccc82c3d0a1374293a5f13a535359b8a6a6b37479b60693)
(br 135
(k 5 7 0x7b4098e8a8313622e8d22e4ae8a797a92b22f37079186beb9829aa93)
(k 7 11 0x2145b9166d13a4d4daf513ad52362a422516859a8890be81112409267911222d026d16217d029d7a8b10b1205e69d6aa0c30a06127033c830a4c8184de8b03459267913a44a0cfe2e4d55141ed26a29e424cbe0c2933da74b615393a068b0a9cde069313626c8f225268d07ba99264bd477983d91f5393823ea25bd1c17cb7a3d2ca291f5381a0cdb05))))
(k 7 10 0x4ea04b10b1818f2355034ea0c204d14eaac22d2624cdabf106398f2102834e89d0f5a99de7949c3c41840a0dea5141e483a9bd61e4d57e0f295227351113cbd55626b57223451ea4d6ae22735908a923c9ac4e8b41121768ab207379a92b26f03a2afc1eb110419e48fa9bb55610b3710a1947976d4d4528a558889e6a6f549c3eb689))))
(br 106
(br 89
(k 7 10 0x2649d34412e814e88d5c9a3051594c8794e846bb57268c3c3692622f334850f768930c2485da99568379c438a0a79a4c8194f26687ce62e46ca7a4e9bc0e0a11781ce5e68112143cee2147949a653abf)
(k 7 10 0x95a54a92568bc3c8b840c56070505891b03a6a1e45c49b444e9624de2b03829311a31555adc26481a748a840a752ea98c84ecac1626d2769b178793113140c5c099a69b56220c974ec0e0acb09b1ede60992b65e3de8693458309626306d22c63a19e6931364584da75020da9b588634148f06da7bcd27158185350536a4c55a75a2bf))
(br 118
(k 7 9 0x284ab1578ac148a9428c89d2366d82c5c42a0a08318e6f155089d254852871555bbc10a8d08ac5d028b49818d0a3ccc2810c24ea656611e4552623d531758afc45556226974560a2ad521b449d7e82cc42fcda488bf99c562e43d311562ad0f32865c7e0a9715682c55de2644cc3c32c1566b9)
(k 7 11 0x828f6415669909d09d2d89d249312cd1548a4e0ab9172ab0a12adea4555a13a1268d0c2ad0cb3b92a9d9891d1223fa3448ab49d8aae411549a3cab4a89356b460ab71562acd18c917127035f8257158eae4153379cd1b36b2c26c93818ef40c7786381a45728d036c0d7e10341cc4b765a760a0be8a953170c64986324d2f0321e1f49d82854a2a7d27556cb0fa4eb45eab1))))
(br 129
(br 138
(br 100
(br 78
(k 6 9 0x10f10f1b6521066d79ccc9ba1e106f3999bca1a622b52620d254d836cdc53cef0f65c5c43d174d8cb1ecdaa707b9087b4887b8786722f2124526d1)
(br 86
(k 7 12 0x44acc9b0da9321e9089b13788a4e6661105a7a2e22f21af9298795f43c4a4d5a1c5cbe4cd0f10250aa2889b4792da7a863a29866e1fc42a4d728b0a5459362146a8d52966e6d49b4468916234499850224cdaa7)
(k 7 10 0x46d3703da2e5219c7b32ccaa512622c49b454a48b545883ce9e8b252d14889da9ea3c8445a4448b454b0d0da21e7b32c48996521b4918d836ac61a197171231b065c5d2257e6729435ea2cc195228b0e218d221c49145a4c499422fc8348985aa8d)))
(br 106
(br 95
(k 6 10 0x2e43453620de69d037a2c37accfe1226f4ea348b8379a29d59a941bcd145d36b106d1e47e4de5231a0a2329d29491415a2204309b41b54ad147892d3de693)
(k 7 10 0x9107b3295a59863658b3689fc1848b9b853d5999a34a3a9e6f6580dab79b89ca7b3b13a2dcdb4da3a0da3190b9a78918b87f245a30513a5282b5167b25282a4d722a4378baad07d22d1a2a506935b88d0fa14b4f8ba7499a2e5089137ac5970f))
(k 7 11 0x20ab9126274bf68a9443c5693b055c9192530f1265694b0568adc8290f14e2362f055c89d13a46818e6e8d53831a34a537c643291e23d1a4a48ba3d4a4ec3c254653794e43e2f056589991a4ea6c1f430a349d4088bbccda20a851b49d68a4d7eb1)))
(br 144
(br 106
(k 7 11 0x32c52a0c20d7a931f21e4d15992e52a744f54a0f2b732c37accfe29a5b84c9e54acb4e826492ae47d4b83ed3d253caf43cadd270f1024c840a3c27506f37c8ad2f4992756606f4eacd4a18cb31a2a5093c943cd3df28f23ef349afc489295286b1e69324a80be494a94fa0da7f1666114fa2a4d5a2b494a4499132b30b34c91649845ca4da48a961a265251266591734506a50f392be53ac9)
(br 94
(br 100
(k 5 9 0x1450834ea948097250d4f5a48ba9f5b4c48da94db350b9a88614050a24c8326d3b25)
(k 7 11 0x68a943e4f2409a2930a99a87b21a934290d52a9c9a94a5b94e891a29d10610b3528ea55384993b4f92a5c528812a461a2972204a54e9312943694a93126b33c8adabebbaa619572934bc3c1b49d25cb3928a7d5525888b35283e901495329b132b322e6a1326d252612e425d7217c6114a654ec94274b992a3e8bbcc1b56956d4a496621e46d7ca3d26bf))
(k 6 10 0xa55f8890aab30ca26e4a9d06f49859cee3618c4ecda4ea64f64a4996591f24b5f2674779a95930d)))
(br 84
(k 7 12 0x16252852ac57f0d1622349ea9a5351b0f6584dac57ef51163d5251b52e14a7f1b44946d4cdeb51418a726c9ea2c113374586323e9353a0e8a03ed466a7a883a28204db695164a9b22d7e4e537514595265ae8b3109b3685ca4d2e24d4b2587af432df22346f5985e99613acb5296725878f529432df223493598cb52d44265965ed1632d5)
(br 78
(br 162
(k 7 12 0x7cae4126973e5eab10264da931329894acb5885fbe57305105409253d94a43c82a32974c87ca846f5b89b03cc94a6c650536925414a7c65f29310224a813789324a814cacd7ed51ea26c831e64a25ca78c8b92cc2b9433da9e0a20493036c944c5721b47f92dad26995faf43ba327c879a961a07b95be44999653cc60a4c45ebe44f8ee5ea964ac9)
(br 156
(br 135
(k 6 8 0xa54c45f9925e8a5535961846f34566d51a2f519229e95be45ae2f3149898ac4d5324a5658a71bd6705)
(k 7 12 0x3562e598f535526bf17a2cd4d345ab1932465893b254e26232d4ab1928bf26241b2e2f050b36a8bd1a2d58c8142b3205aa6f09b262935eb457e2950d648102d52c57e4c5926f1f2529f420592a7829fc12568af43454a3446f59b557e0a568af4d58c8f94359333052afe1a7a824df2bf6a8d11a2f90f352c359217229d93310935f992f92ce0a91))
(br 135
(k 6 9 0x2f5174a4599a31906d658d159849a5cb34c459a957b250a5589aa3457af50cb588f932cb36a931648a514e2fcb34c89330cc57b05)
(k 7 12 0x2f632f54340bd3c94b199ba7a1971798c148c85ea4cb79b9374c60b2516268868b55421aa6f17a6aa4c7aa4a86a957e648b129c0dabf4999699829193d45e868a957f0d0f92966e98c14829921bc98a4d7e2fc5e97ea52dcc99bc96f67f2322c4a5126d55f99214a2cd26bf2624c5f2c982a44354589255e9aa931ea2f64a3ce1aa55f8a524a538a568af4345667cb56322959333))))
(br 72
(k 7 12 0xa55f8948a7589b5930d0a56882347d31cdc79c6d29061225e694c3592f5093588b15c8a514b0d64c14659a21bc32596610deb10c636a4d2e086b25167f17e93126d1192b117f015290532c45926bf1a2c97cb548c8932957e5c83e4faf514b0d648bf2dd5a0de6b0dab10829f50236a4c9e95aa520a43d9624d7f4d06117e933685bc14bf24ac93ebe5ab45)
(k 7 11 0x126bf0379b50f52b2e0ab10b10b98bab60a102689348d91a569848d9a2897ab2420ab9295020b33e62e294fa7f5090f14abf80886a956268b5498871224b134506204b14b84daa268c95922625298c570d580a1a514b32953192a4d7e0c3412c49ba2ca70c244847a9e621f4a726293589b420df245e627f8285f973011025c984b1089389023e4c23e56245e630510149b561ebd))))))
(br 100
(br 138
(k 7 10 0x5c95a9315ab321a2e55af315613d43506a50a1186daad79d742b46a92156bcd1659a9c9d890bccee18df210aab13b89856b56864849186bcd162ad3e4d48da145086d98a424850d48bcd66ed0ad3544fa76762b49d948850da42a94c6294a58da56ca566d1)
(br 144
(br 106
(k 6 9 0x2747c98479a9c2e8da0f230bcd5a8b3441dd2e266cb0ed98a4dde10b31688ed19679cf5f213149cbc7b1db4321a56a7a2149776bcd175f0992ace63e4958eda1bbd270f)
(k 7 10 0x25cab21422c87a656641c4590f4c90f42acd7a1deab2526d0ef11344a2d56852754b1d0264aab3568654e879a2c9d0b33ceba4593c599972714e3cc799b5169752c3444d3a224f93e95a44cf34c4b332a6a3cc4f9de45a244c9e622d563cccb2aebf311de899960ef1355be41944d28a6312f134090f8dacd0aed))
(k 7 11 0xd51071a3318cbb4599a2f516627655bb5de166615ec745153d7c84d6369492946acc94b45ea1165389368a945394a7cb5422ca752d161a10aef4d49a9ea6ac34f921a49df34576a443448ebbcf976891344538f3589a2a5868f96a876bbcbd2b652c341ed2f559194acd579be68a9d)))
(br 95
(br 89
(k 6 10 0x1a2a515224d3a3ce2a90890a65a2ed10d47526309da688ada4a652944950786a368590843d327694592a04929c424d3276c847aa423d52149b453abd)
(br 121
(k 7 11 0x294a4a4b451db152b48ab543552e8aae42c4d5a6876a0d4a276ed8a9dc4e94a929258a9256abe43b4a5418ed55aa48c8998e919958a52a41c5f29d9281ec9b24e827d0f649a64215264e95b3e4c3252b692bb642bd)
(k 7 11 0x2c431b5421486aa4c6bd1520c2d511eed90824aa947a945497a17a851daa931c1e66091455626ac34275aaf91ea52852a3ddaa941aac5c89994576c1c76c5562485156a855642d54585cbb4a52b44551a07e9d242993cb55f22744292b8aa9452a428a93aed09127672908911e62ad56888ea33071da68a8a21486a4a61346569d038d4cf61ab6924b4da192b0c242d4c8b83c857a93)))
(br 94
(br 85
(k 7 10 0x41c76a94f91f28c889117071daf9a0d14839f3331f30f20e7c8f992858c95da9d11611252c768226b19769133e64a22c7d23a7aa248cc1c47a26928e2a51da88be6661c4449f2730ed7c94a6387aa476907499123b53a494ada0f3522638a955229489a2445c1c44ddaf942876d4c496569387852a267d4949993a89bb63321)
(k 7 9 0x53acc9d126a90da4096229d452c53a26c5694e930a7499b55244c4289352a9c4f68a26d3b2590a5c18d2e1292754a355f27903f17d524e94390a5d26184933b449c748e9ea76893a09a29d10a50c934bc85670f))
(br 92
(k 6 8 0x8abb48a9f2d50ef498f92cdda4acf9132ef0a94ba2a235f2936ac3c8a8a97c8852a60e3bca94548abe4908ef8a8934cdf30f6a90d3e48ea4a839f2a9455daab)
(k 7 12 0xa514a4ca1e26542ed0ef8a8a54541378aa0ddaef0ed8abe4318529bd06a98c877c54f587854bd4215f2ed09d928f926eef76c5556106ef06148a2af90f999aa4779522a62a4e5157ca842955214b25264ee13a369cc264e6a99592b7c93310258885529f4204e69977c3daacb))))))))
(br 84
(br 123
(br 95
(br 94
(k 7 11 0x1ff3324a9ac849aa24f91e64243abd64623a7a9fb1b256a1a32a4bfce21f252c3499a064ce46ff14a91c6e4a9b23a7e8f9224a590824aed33a9507998a511252c85e63b509257250c63bccc768719ac8646ab04499d3626e634b87522507459354752526c2c63a92a5cda22c4952e7c94b0d24652c6c45ae4fe172f346caaa6a619089aa845cc8452d05fac3)
(br 122
(k 6 9 0x2cc4954a59bb4ab13e3f8814dd160da3fa343b4a6a3646ff4343a9331b68b0c37a064f90d3188698d6615d4ca0c9726c236364d48dccd37869fd8645499c1c2748d3b89d33acd56b1)
(br 82
(k 7 9 0x2ac434ab92972c3068c352126de62aa46a830d48586852420ff5110aaeccc4f50630d73218690d574aec3c5761b33485da3b4c3236d18ac44172f3929a246cb96189b133418de4c824b39aca0da2f313252cb94dde62353733b0e1b03)
(k 7 10 0x2c45248540d63150468ea7f09990a7c3aa3a484758aa2d86ad0750ab1d6aaa0a143aa8586fd0c38a84bb0cab0ab919594756675186558b146c56924943466f158884d5257f972c322aab5085261b074549b1fe2670786b0cab0b13184cd1b0d3fd8655acd0aed))))
(br 94
(br 85
(br 126
(k 4 5 0x9aa3b6124b0f26a194898488f43d4b41)
(br 135
(k 6 8 0x111aebd4a4aa632d263fc92bb51199a5c76be433847936ed31a94484f576949848429dc8f2944ea5e4b23)
(k 7 13 0xa58da471108f528a59a9eb190c3919125289b935a0a24a0a96bb1d0ae9f5f209b619266723d4b250f5494ee2e4893e4a548c9e12591c248b088a95073e6334f2124482bb19a9bb48b529253b5f37f47889222a524af9151928f5a49f3237fccc44e6a196ada2692994754b8ed7c8a7a273583876a3d4a4d5251fe226ed47a96322928e8eda69139a9492e67aff10a9aa7c27aa576a3e4721)))
(br 75
(br 135
(k 5 9 0x8f21c266a19864a5387ad26366332c2e64a7a9aa4259693)
(k 7 11 0x92be453c23e6af5928c31961fca6938eda47c996fd121848a11b5217686d4843d4da90bfc8ebbd4e23c53a4aff3bd362929bbfc4266a14d3e42492d45fe6d0d5af9517f9fc4f5fe5547fcf5ab2161c8c4c91d3d4a59c935849094e91d0fa8ec94f5296ba29c53a4a9b212cb369371970d21a5299647d3c8da1b2f126ef9984d6667544c3e94a4ec9452b2e4319))
(k 7 13 0xf90f929526cb1ea7ca0e1f293879091fe6aa9c848779a9517f9de4d46d4f82e67b25354f54d4929eb033bcfec391a3445a1e838d5495f21b4a713e438731547f9b526c326a6a8f5474e27789d92a6e46a1)))
(br 97
(br 85
(k 6 11 0x1bcff44483c849121a90a944692a3fe66908a527cabbbe2249515509332450aed26a1ff3543666f524690a1a122632227aa2c97c8cde115489bd2377b54fd)
(br 140
(k 6 9 0x10332d1b4747792e44506245970d046cfe7fc0d1a4ce1af50675290a4b8ef4351a4442cce67fa348a8758d9fea168bb476a6a40dea8a9153d636345fe4dc914ce1a26a7c8918acdd42ad)
(k 7 12 0x11d10976a44769b425dab6913d6a9daf91aa1f5da8e8ad1a2ed3688715ad51de3448b27e6aed48c541fc444fe48c5443a363fcef8ea855a075498d13fcb9a4a228d11d2462a84a361d5fe1d52545572a17684b93f0346c29a8d68bfdea3bd0313633a841de424f6069708d345ea344a4c84ee7789781d344867a8e90946a65ab23)))
(br 101
(k 6 9 0xa08f97e899a828790f7e9bd4aab22a4cc999bd564b88492b99aaca6a3a9387b54529152953a14f1529a5362af5469153d4d522a8d878b321243d66f523ad512287c5556b1)
(br 92
(k 7 12 0x3b5429f0d58a8a514d4bb544554211548cbd074bbb646121455f24bb561e9303f9d5420fe631d4f346876c3d4ab30f941e82888a0c848888590c3492c554a3e5fa24c48437c467a8ea1b3325691a1f2523b096a9330b3456930f0ea292514a94b411fe778a64551e4cc919192b475254561e1ff3312b92c3e8293166848957e823e6e87cae2aa12468a922999254251587c45daab)
(k 6 10 0x1fe214f346a944e9194c8ff4447ac3d4a1fcff4443fcfe9348c42a227ac3d1a50bb4869da24d034e8495eaed879254450d3d51ab1))))))
(br 129
(br 95
(br 94
(br 69
(k 6 7 0x4d5727f1fe9d0814e91b1fa673aa5ca29fa4249bd14fd9aa241d6621ff213f43a8b74ed164a3fdeaf9)
(k 7 11 0x1334244b89d529f3252825164b1f13a4266a4953513b317a88da94ff171179894a29499a83317e92345dea5048dc5d094188ba95098088f145588a5868b17f99d092aa3fd2e9187510e2b9fd4b1b1fe21e461f243e825352a764a9b0893388da253e46c674390d2e44d8714054b1b3f9252e41e66ef321a1d4799b9377f99c26f3536c6d2ec3))
(br 126
(k 5 9 0x86a2d1a4eacc8d8ff46e8234541404ff131a0c6d32c30b945856a2d6e61be4a5)
(br 122
(k 6 9 0x116b706d40b0c30e9a990ce8d90d46cfe4ea9461be41068f294a8be4fa1864b9675126f158688d9fc46cfec30ce83469452469b0ce14a6f3facd3ab1)
(k 7 10 0x43e4a236b3a78b90b13fc6e2e6893711b1b2e586087ae4448eb3745adc8d848be5119b8469fd72c35684596e52be44d93326e87c9517529a2b14ec5422c9b93ab35b8a088954623372e58626cacacd622ef25236d147c19cde1e64ea367f68acc418b192a029b12e12e3fbcc1b4feb7a889b0ca4dda246d44ce25c7f8db0d4b0d))))
(br 135
(br 94
(k 7 11 0x131354f50db252624c497929451e5517aa9c1e51a4e9321fc89418892c49d47898c9450d14f55392ecb07ea226712f25a2853a4affa8898bf4494a6a51eaa108792a5d3a9b1122e4328ea44a0c2ba6d4a1429b2423d6623d63eb77c87fa6d2e8b)
(k 7 11 0x1963e5fab91154e811f514693af565ac432c5ca2cad1629d8a8534aa8d274d17a8659e49d14a8b7eadc1194454a465f28accc46a0d16046a1d173d13d8c88b8a9153d62e296135073d11a36d349d92adc568a12347909dadcaa8b9e8ac9326f4eb45660793786f2c64a23cb78b9333d0296a26f5983a9632545d6f4d07592a2e4ca7596d5))
(br 140
(br 94
(br 75
(k 7 12 0x4ec9477ccc3d54e929b4529aa928a514e9314e92bfdeb51047cff2acd54e658ff92c844f91e55dfe928588a723d028d7a9352434d6ac2457c2c4a6ef3fd0626a991f2a11123aa044c94e61ac6d2131a0c7cff1ff251fea70874d926ef1de8f93ecba996524af99e8495de7fa0e2345)
(br 65
(k 7 11 0xf50817a8b16ac2429dea0be991de8f9fea7a289ba7c7ac7ca2a4a9abfe13230a726e8ba289ba7c9ba3cb2bfe122dc849099ba2e8f16f9ba2e9f0a7368ff1f3fdeb3113e7f89d3387fadc90a2298a7d162823d48dc96a251444fea51374c447ccdea9084fd7c92bfe8af9)
(k 6 9 0xa730e46814c4b108b30dea92858bd54e1eaa72628f65d44498a74d6620f54d5253fb0e470928a1719ba9dea1164ed15f20e69f23c619965f13649893618935399c49536659fe46a1)))
(br 106
(k 7 12 0x2754d26f0d4f506ff052a128d9b9090a2a5419fc3be4a68a12212ff3bd663bd1608952a2c6888fa4e126d14d84a342775968c3506b727a22cef5693d4352e1125b14d848a533a4c8b1129729e7fc9422a89346a24554d84a4a7f3bd1ac30fe2dd3a16f3d434265669d41861a668badc3facd1a079af82aa369e6f0fe11a7fa793d8fb0d2ecb)
(k 6 7 0x8386a9421a8322a8b52adc4354a2953a45447a9a2668fa8bd51acb07f25e1a0ff2d8a53fa35ea3d4a89ea8aa355ac3)))
(br 145
(br 94
(br 75
(k 7 10 0x14f6b19c7789d1eb094f94c3bca543853bfc8f31a6c26e4a7a89b6a8a7212b9b587f06584a7d1f2985286d3cbfcce1b49f27a92bfe36c323e424793f83c8f58d8a7a4b1ba29253d612650feb908392a753ecb)
(k 7 11 0x7a973250f533a9c262ff53e6a4d5ea3d54f92c241f51e4f8a7339251f4b924af53fb2c26a92d5e123fd4e1722f8da734f95743853bfcce0f28dbd4145735114d7aa4b093fb0c5146d4f91e2f87a8f5496129f0f553a3c92925a29ea938f5496125f2d89ac2484bd424cc329c7c985fe4791177d14ce4d44dc94f516b9ac24fea1))
(k 7 12 0x14ab90a714a7aa2a8f65ac45351a3d4ef598a8c34f565adca691a534871f2752368d5687ca8413e3fd36128d9fe8d7a88da9423e7f95467a8a361ac303f9d414d84a35fe33b45661a27790921a90a2a84b45274d5b83f92e752be868a12369a6f13a06f5996e7f4692f2542499658484eb4d0670ff47e134d49951444a6c24fe8d24a8a9219e95186932151425967f22a84a24a79217fa3e75a6a5d86d5))
(k 6 11 0x1ea7eadc16d3e4246899d261b45b3a8f97ab0c4e89d4f4d1598cb22545889f230c61a4446ae62ad51ea849fa4d4f51515a572a294d8485127c8f7ac9492bf52e13b453f5f2bd)))))
(br 135
(br 94
(k 7 12 0xf529b094048e95b84d041d63a14280a829d202a0c6e4a205ea28295941a29d426ea649c9449bd6129724a0ea20d3a658ed1538d9d422ea9d6d069d4d92725a0a9452be44e88da5d020a69d528289f2837f88f14e8d25c3fd36425ea7ca0d9609ba1c9495c24b8aab331364588384a667515d45a128955909061338612653a494f5849dc1dd7256a2c4594584cac29cf24e95545be52731)
(k 6 9 0x753d41d556ed14a2648d22aed55afc424175429d59845a1493528f91668a92a52bb556b914acb14a0e641a25a23e59623ef9499312e4a51720ca8d499ea8b0a15ca7449875509967ac2566b7))
(br 95
(k 7 12 0x7f83caf572c3041d1546bb5163b4a50ea76d55413b88d156ed5083fceac3295ea29487184c30c22e586971123fe622e4f583a2d7b3308698d7a09d7aadd66524bd047d1ab73f87f5eae58727112a09665294145c992949a94a4d6aa26252d2682756193311224b694c4ea831319ad544192e2625d838809533a94d4b411164494aab12e52880a82a53ab0d7b1b)
(k 7 12 0xb332c8a9667c8f932c3face4eb71168d892c24f54b9f24cc4bc244bc6d96bd2ae0711dd12bd47852af65e2e498af459a63417f8933b422d094792fa08619da7907a94d1247a2c9d0ea4848fd4ccb09a5af52e41d153b47f9dab32e44b9014c48f5293125e9741ca5a0af636ab)))))
(br 100
(br 85
(br 138
(k 5 7 0xf312a4850620de75d12a4593ea712a43cbf4593e095409622fd4f90954eeed)
(k 7 11 0x10fa99df1d079465de7cbb42c4914a94b0d11d0cb4ba46ed778a09431d5e9f212b89a5ca51338ca56f986d1417e8912a972388b1168925caa2ae8b0eeef5283aa5c4588b278cb4ba961a1f25292e8b12e5284b9ce9eef6a9571e448d133b9ec1e513a2a242eaa2956269776c8412e5291383d057a0754b8758394b4186842a249708ba0a964206f216832b27a29485a0c85f2fd))
(k 7 12 0xf94345f8eb15142456064644bc857a242d122b035fbcc3f416c55a25c96222ad1948d15e85e9f2ed14b0d1f2d517a868d53b5f34507583881a654a294971075ea163a48cf925dda12f496ac8452850af4d1838bd7cbf45247ccecf3768a568c557e9322a528a549890a6486bcd2e4550d3bc8aa4d621323cd4e485da970f353a957acb))
(br 95
(br 94
(br 73
(k 7 10 0x92be49593e465da295a30714a296baa38a541e4e41ca50e268acd0a1ea8123290a6452b4509819fc9b84b1548490a5fa18552e5f217cb9038d063b4b1fa90a160e8b16250d42204428cab111d29a866e4848ea1217dea810f5354eeb11aaa1a484cc8450cf3424be8105d1b4613b84b32ac42f8a6a1929252c4a10f242c857297)
(k 6 11 0x688e29f2061f252c95e640cae9b24622490a95e6ab0853588ea32a49c4589e642c94ee2ac9b3383d532768819292c90a7d2e20440d03091254a5ea52b4449696ed3f8a1c247686740aad16b3))
(br 104
(k 6 8 0x90a9448490b554b0322c8a96226690c0d4a9b20e8a921455aa3e46a9ea7f4556245479a63032428a8ea465217996d4a93090a96067e8b18a8852844c8f33fa4dda3b5eab3)
(br 106
(k 6 10 0x28455890a948d4983ba4cab1568b50be45285564a79a0536484486be7f1253cc997c8f34ba043c91a6d4991703)
(k 7 11 0x2067a93eb323a7c87ca85da9308b599f2ab09f869f2819161214fbcc86bb4285da908997e8ed3ce2af949ae416d26076c54ee7aa0c5294583879c94ed8aa4e1a28aed1494e527250ab5089ba93253b527157c82969684c541b4a537a6c868a57a82d8ff298aa4e0645486885768a1928a115709156ed8ad2428325868b3abf294262b0312594a1a14133aad29a4bd566b1))))
(br 94
(br 85
(br 144
(k 6 8 0x24d253544094a296329193c928ce25d262129391bfc8ca7c339daa99aa3564624a771da67598a525d270f)
(br 132
(k 5 9 0x24a8107726c95409629722444e8a999fa24c409da6787acc1e52e49879339ab23)
(k 7 13 0x1251263be471d3d4a523a338ff458f9224a52dd5c869ea19dff330b3929ea3d51da088e9eab31ea8ec8d4258c3c5391643ea622cee11933a9c9187726d2e59c9492bb454e1f41408929dd391237c89b5993c53877769cd421ec59a46770329de4aed589293e425ca4accf992a52b15844f92587d04c34504cd2e0cf2559c3d0224a76c3d4226659a04a524c4b9da5284099d662ccf925d270f27e82fd)))
(br 80
(k 7 11 0x3dbcc103093cced4bb2c77a0e7c94328af91ce1e344a2bb4a2c94ef09ccae4a819de8791a6c22c4591c459db4b1fe425da3b4ff45cdcae1eb391de3f8efa29db4b23aa28817e94576cdc908fe77c8c398ce4e6464854151492d25db0f3dacc515f21c4a3c94a2bbe463bced14d2e21e5f08b3464e17c533d6067f0553f92f2f909778f5424589371d8799c769252985f45a5d6693)
(br 75
(k 7 11 0x99a8b2f27cfd0b949c3c4d840dde7b538233437f92c848aa2830f25945474a0c24a0a46f5213192fa4d66811093b4a74d89b2cc5997293878a73b4208b326d0250c934cc96332112611929c94aabb41964a878998cd143d49a89c25665a43fcef928a0c961e614248c94592bb536b1)
(k 6 12 0x145474a9bd697414841fd03091ead13d921282611fd26b308eace4a7a9253d42c4d1929eab38489301de86d17f87f18526b38782045cac5664dc944da9c2cc9b7ab442c4d1928a0a4dea6ac26468d))))
(k 7 13 0xa52c49942a0627cff0f3529fd267a8b10fd4ca14f587a0c49a4687879a4dda7e8b116276c3dea8d1e63d443e531558a841dab322a8187b20c528838aa4dde1da7f2844565252a0d671908aa4dde455670f1da4561a778a2bfd0f2567a99d66ab58b2c589151f2ed0b18a84ba4ca176ace4605252eed49ace1eb9)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [107, 133] [105, 103] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e3
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
