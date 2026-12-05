import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H1`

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

def rootR116 : Nat := 0x300080000000000000000000000000
def rootB116 : Nat := 0x20000000000000000000000000ff200000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 116 ∨ x.val ∈ ([103, 117] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 ≤ x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 94
(br 120
(br 95
(br 81
(br 147
(br 97
(k 5 7 0x2571108b9593f0513f0b038a148b2289cbfd0b3cc744c9021d4c51951701)
(k 7 12 0xcb27c406170d01cddf438e88b8590d1030507b4593a1d4f31da9843d05a99de7b06117d170b21e54dfe4e50d859533be0a69b5a9c27d538092b3249f8890127c0d301325175382845ce4c94043393e22e0264d4e174f2521171d808a9c761e8884593b2b54e0a26f355244fd9c64a02406ce9bd4e17410a39922754b0f13b0d8e8a513252903352b63893641b2616d1))
(br 143
(k 6 9 0x62c2438b450a4c95c26b473898a6718a858fd14aa94c8fd6891d23aa93150b84a5c3c86944468bcd0b2789ac2d1d28a7aa047b1027f9a516a7)
(br 135
(k 6 10 0x41482c349b88ba1854d1cb7868a568c7450e3a869ea42d535391d42da228662a9cb745c842dea60fb5322d8b2918b2b)
(k 7 11 0x13a1dec33c8ef849171d12d828295323e987478887f2a43f953378695708a4ed1c9a9353be3b3784cac4d516a1939475de52d3928a1e6731d9bc2c2629ea6b0b7783a8d28b10a474eaef53861d4c94a6a2163aefab95b152629fb5315238a7c3387b1e6829a51d30cff2ba39350fe7e9df1d117051de45c2e6f1b))))
(br 78
(br 65
(k 7 11 0x58bfc8694aaa8a1c7c4fd624fc9deb110a1cae1e5064f050e219ccb939fa1ff332133b7787114a990e24b1166898c86a1f3ba1c748ea1209922e86f588840a2d0982cbc2571143505a1909344a74d98af325e798a7b287ac4468ca4ba23ef31e72f4f84463b3f2831f23b3749e1b0b)
(br 57
(k 7 10 0x26653c449f1fa8888dcce0ac902c516f58884c65e8b82882ca6a70f13f7ea4e3fd6e0ca871fc64a8e8577854bbc77becd110aa7065548d238a2e8614cb71965b8b73f43a8caef29a1c348e28b26628e713bdf60ff2caa47153a16a71d0a1c14c54084fa9d0a344fef3)
(k 7 11 0x779d434b250e3fa6c2e4cb64a2c4fc858b786bbc42ddec999842c750fa985bc74c9658f54150d1fe5bc744b485bf5055cb251653292778c943d0249c97429536590f19c4164ecb4bc64ccc6592e1c4cf43071878691c63ab74598c4f8b74b909435053f8b729c851fd36f3)))
(br 84
(br 121
(k 6 9 0x4343dcd54e991864c93553a7c9aa6c9793547521b191107553c745163e9587b99c34f226f0d26f052a23acd63623699c3497a6f3526aa8cae1297)
(br 97
(k 6 9 0x82cac22e4221a82a6a8b9390d14b058dc044151132e4e2b7354163629480cd446e6b050859ec465e9f1321474467a854f842a7c75438a11947d1e4754b82861fc2e6a7fcdc38a0265c9d171d)
(k 7 11 0x216414f6415170f26e539de9f9534fd3645c744351d3e887c75f621a82a032720b0f1965bc75161f4878cb8ebec32e3a3143aa5cb787a2e866321a829650beb2a6ccb8e90b44495a170d11614e8b8689b2227ea2d971d3accc4b90d14e849170587882c6e024f87127c1d54e9b0fa29cf284a5c134e23e8971dcb73289f428433aa2e3a73)))
(br 102
(k 7 12 0x3d5114351d08b939322168b2656e9b1354a43a98641c2c87c4454d1d42d16ff4290f30c4750b86a0d32a722285a6a1070b3f430e16ef116c9428fd3bcb58c94d65f0b093a5f35859dec33cd329f0ff4590d42d8622d33038c9e2285b0e8a44430d3f0b2230f7aa84408539c50a3f83892e4dbec38a9ce609a86a643c91d3887985a9d0621686a0c85aa242d273390b444f21373bc2cfd8da5d86a5)
(br 97
(k 7 11 0x2a24de6a62cac07952963358ea232f23a90a6e95bfc40475528a53fc528b13ad1dfa26aa507532ac58b1b2864d5119790d4d5294766f0b0834288e9e4959f4a8a0d4a54c3c8cf6753880a566512b96875214fd31516835883d8eb1d23b0d0fa3dc154327)
(br 121
(k 6 10 0x978a595d44879414752d8f909978d1426569b25e324a59bc2c1e666b72120799bc2d4e4f895c04689d41f5724c8f3515296f35)
(br 65
(k 7 10 0x3cc761a0b145d0ca88b145cce232723a1e61a8490915445a129b88c7c8f90934a3a1fa8b58bfcb184da9ca8a94b1a18a5212b162c3c545639a8675264e1176b9b89ba2e6623f639787d0f286ace59ddea721ea8a64408852657258a2e870b)
(k 7 11 0x10554e1e648b7325de7b216134a78ea1e64a2c3fd16b591ba98f685850b2c5896e598e8b729593330b12860242d724bd0f7d88ec3da24750f34420aa1269728ba181ec9aa11625904b63aef4d9d42e536c99998c21e81538633bd4a041134ea8b5887d222751631d14ac99983cc745889b0eb3552c6c2c91b4d8c558c3ea673))))))))
(br 77
(br 139
(br 65
(k 7 12 0x7543c9f2d65447543eae51cc499c343066625c9d28ec6147090859ceaa9d2127eb06920f6555824753b3386bbc60a5e5ac445359f9eec691bec96a6294a6a5787b6386a98b633fd3514b0d1593abf67221735252f52723d6521d66afd648fd42d4114a3ad2c858f73f8ec7c979469489728da209f4363b572963d6a2b1cbd2610da8a6b57252a39189344499935b1ca45195e4bb44f72b)
(br 100
(k 7 10 0x7ea0aef0fd3d652fb0415de972987f23e539c8609054ed24e733082c3e56296fd8f8af23a9d252c17da4c85a0a60c82d4e561bc978fa8c1fb353d5323a9051fb41348fd3d535468cd22d1b0851fdde4ab053f23)
(br 79
(k 6 8 0x4b5317ddac7d8b6a51096390921a82d455221495578a71eaa8a527125582930fe3bc71608852a442b06ae2c6ef53e3723)
(k 7 11 0x23a94a62fb26243656a348c4cca39a93328dfe2347b5b9654a4b3a74608714eadd2620b3125298bee1e08d7ad443d9463149d54527551234d546d12464e84697d5e43d47299596426b093f5de4b44bbf63e1bc58d46978690d135267414e61aef262fb2829f89328e971f8e90d4c498bee1e0cc7b4e50d0a72312d4750d4e90d47552638a94bca5c747b3fa4c7aa1a43c971beaa52a8e5675))))
(br 147
(br 104
(k 6 10 0x28632d43aa8d59ea763aff0a3418f33269e3ce3f0b1467a8c12869d8ec3c27c83858c128c32cea52a763b0d)
(br 83
(k 7 12 0x1470b27a9990b47c99a467ed0c91c34eb1d116399053154648c628eaa3348458dea3146974a8a525583012462790d50ea650ca345c3c2a4c14988b2a4c146c60b2e469f13a1a5824b49d306ae31cef3d89adad5b22291bbd4628a8294b1d2227b11186daca0a3b23a1a0c48482a2280cd6d650eaa4d4a1c754af3)
(br 76
(k 6 11 0x1114350f3cc96a375523afd1e73f12d1e7358888327d0f86d4441996778cb23aef54ac48e93e4450b64a1f29282aa8a58ea1a116852528ea565a5ad4f2a2a928c958a33ce3e3cd23a7a2e6b01)
(br 153
(k 6 10 0x10d20a86a56649e67d1054358e612a6436564150d7788ea0a8698c8ebbc86cacc29d11d86877a57051070d3090523b0d37b048889532e3a2228ed0d2f32d064bc4169eb732d924442fc15e68b)
(br 160
(k 7 11 0x1eb0f42c95c150121e0e335204b780cc40e248ca385d3e02fd0a9bd61e4f451c7e16146c50811a4be8529602c90a9a74c12228294980a2cbe4065644501a78f34443ce6b018f814b1b51c05de6f29e8f9061eb0fa4905445967791d29e77c140ff0ba79de8fcd6027d)
(k 7 11 0x51c2c82a1691a7c13f23828a48be5bc8ca385b24a99535192f0b6389935328e0a12f1b2dca3859314f464a932d12b0d0c996a630513e97cd647011358092342e0a42e22f30a385a564150b48d3e4159213d86a5b23147292a625c96b1e4651c148592f91947358089ac0480c146592aa4c45e67d))))))
(br 99
(br 145
(k 7 11 0x3bca727298829d052f9685ccbc9f9a89fd044b6aefb8ec044f8ef8e8956ac44389728092e2344fe0341474aa77c346494e0c29f13e97c043eb269f050bba7a564750d0ca4bc533ad1454b54c58f91f53d1d4344be9f353160309)
(k 6 10 0x4441ee22445df2b4bc1de29863a184bbbd6f338ebfc4b449a5a953144fcd652099b1c0484a4cc98e93350ca28fc8ead65323a4f9066496b4fd093a9ec458d53d6132f8888d35499863a1c75ff1f))
(br 91
(br 135
(k 6 8 0x9fa5e0ee9d21a4bc69a4a2e46cb26218e5297bec11aa721b41918aea2c993eca78e8fb2029913f4ea9c7a83a9c4998ea2e4343)
(k 7 11 0x13a4bbbcfb8ebfc25c8b9991d7794b9fc2ca18ef9987788b275931114380c75f72f14e4c890a75f629f3510b35503498484b6034f3ec809934945822e0a7eb244c5327d83ad2612bb09942576609094b896d0d4f45c065e43440aec5d90153d0c86a824151a0951e8ea8b80888a0a8b64837a05774f9f84fd3b1d1464b52e60c044b8fb4eb25df23))
(br 83
(br 135
(k 6 8 0x27aa1c741ff3f8ecc428e969f90b47511a1c845161a1eaa58593d888a58ec7c28e964763e20e7ea9ca4485679893f1513ab467a4f51d52465cfca09414bc363e43505282a52f33f21a8eb468723)
(br 143
(k 7 12 0x3fd0b13f849fe4a4a54fc9a94b5785a0c7e9a29f8ef294d14fcea10afd132274e2a50ef50e223da1691cfd071d0306cb3f918408d2c525652314a512e4194b0b27f237e84fe5a29683238693f8e92142c48d464bd8caba7e839ac0414ac141a469f1111064bc2e6a25e1a475355291d42c4bc35a2f3)
(br 127
(k 6 10 0x11b4b92148d07391674fc8da664ce7e7598854ceb1b4fe7a1068b107670ea2bc8b41cfe871d23a5bc979194f50c968752167a4bd4e3620d43183239fc0490a3653c17d176f25e46f3)
(k 7 10 0x14a7dc7410a5b4f929808a324d1142ceb1b0758e93e46e0205190b3d8d8a325e5b01a791db3c8c4cc2943a9be3a82d4e361de4a452c7511a1a0e1646ccb084c1583392869ec7423a753789522d8214a4a9c4c166c06473f))))
(br 75
(br 119
(k 7 11 0x4ad1f2732321b332564ce3e91d444143d8a71d436669d1013fd11958ff8f8a0c04c91f67ed9cd191cb4888b14f4cd8e9412a691bee021fe8eccc99984b594a7d0c6fb344ea2549aa95931b23e95967284658f6519d450a963b09)
(br 143
(br 179
(k 6 8 0x1931d0519d54a4bca31933331c4450509419470b176648a52150653d493452a658528d283192635cc8c4450d3e89ea6aa2c450d459a2f3)
(br 171
(k 5 8 0x326025acf348e1b4110152646fb10f4a996d10d54a51d4bcc6798d1426472b)
(k 7 11 0x68d0cf3286186667d887a55a263133504d1a18d1799dc3446626b013ecd13d87fa23333ec43d2ad1318d179cac18d921a452ad694974506861eb214d50db594ccb4191d14aa292b0d79a2c868958e8fd345921a30d799098091d324a1c0468bccee0832e4a1c8616c914925f519192d4351d4d687012164b5358094123a9aa933386bcd1787)))
(br 151
(k 7 12 0x54d23212f3116a9d6c3e891c151105d3bc2d0f459a34317641511034ae5170b648326a71b1358492d25a9ac85172380d3c879724452341852d4c5965a90aaf2380bec46e0a87a2248cf384cac1f48b918c91172185882a3a8b3ec7a89532e3ad1878a50528c70fa1a468b4cca89720c75141bee222ec4d65683091cacf33194ab91a248d355db2e1367)
(k 7 9 0x7722e933323ad111d2af0191bec8d9235d92d242b908b91a3749649230c9a9c6e034f222286fb8e8591d49d25296a3a9eb26372b167919233ec32c951de3ad11a227b4142e423ee3b67a1842546a198c9490982d4c435a284c8e570f))))
(br 67
(br 179
(k 7 12 0x1332672f88bec42596ff020dff438ec2c999461925da4df62ec9d28d071f13f88a1223e534bd4313a5db2caa4350942d0242c9a9eb0998865c260a2a496a8c7d9a29d1a2c177c8c9589ec451d11d27aa0a930d42c8e3e25e91bd4a0c34a0c1482cc47d9a31d0d185c86870f)
(k 7 12 0x46d2b09520e22fb2869584a9071146df72f06f3ee369790544656ef2021b84068268d0c22e23332784abec839fc7c94a5e4444068305959638fc3c525319190b1a2ff1a323086c8e824351d68c3e8608ea6b0184c8c4a5a2416130f958405ff1b2564ce5f110a927485b2c745497626a8eaa48580c8df6294919061c4c1264ca32c9f30aec1d4d550aa495a7e32c6e9d09f64a144761a8492395a8e3f57))
(br 179
(br 121
(k 6 9 0x1214cc82a132f11657cac2648b41c7c0c2689561a4ce0a21b651413552f5493b5184c8c20b5191941264d1a1843647413463f0f)
(k 7 11 0x12b1fe85c7c30882a6a8edc55212a6110a4ab453a13ad1185832311d8590535464c2d1d919111a27dc75fe2428ed4c346430b13a29582274c168c8e1f4310b41832666a1c45f64c511081a497309213059188b425513eca09f6594f54c91d68d0e1f2f23a23b0d41443531b69659a895976a9276a3099186324c4c50d5461268c8e1ecb))
(br 96
(k 6 8 0x12f7dc749990649c7c3ee031b082a3b43a99093ed270f1434ae3a4ae36435018f91f87bcc284c243d3a43e521a2a0c3505a889ac248ebee0323)
(br 78
(k 6 9 0x42d1d1a49523f2f2464451d868ba2474f21b1fa09bc20e5e918ef32e3a2472b32e1e246cb4ade7092461ea77cbe222549ebbe3afb2168ea1a47529b892d4a51d4a90943e5ed1)
(k 7 10 0x1f6851547d9a210f48cd297a16a12aaec91832c05324451d7d848e5e7d23afb2a86f2648e8a116e5e7d8d91d3cd2323a13f4f4ae6b7123e95887b2e462cb234ade7451f691a1e50865a02633cc95c8cb72f84aa4215061f4994248fc3de6af)))))))))))
(br 83
(br 104
(br 135
(k 6 9 0x4344a93b1d106519161cc3ce3a831e68b2ac9c34a520f651a563a48c858691713d65c8dea8d0832867348c1e73741a963a0a398a0451c8deb0b2524a9020a9a74e6ff1472948e7a45c51c8deac5)
(br 133
(k 6 9 0x116c1102a3246215869f09d399162366a5283ca7443a8c8fa868b91c745291f12745cde6af327e28e4e14b1d3fe8626b2914a51c75de2144a54a9ad54f30af7f94a22c759ac766e83)
(br 134
(k 6 9 0x1d428c9346c7c468aa528ea0eb472953b27099a5e3e26a836089f474938759aa0eb71708d274ea4f89d22c4e9c42a93a8d8ec8c2142acd51af3)
(k 7 12 0x12a4d4eb1d26a1cc96a6b374193e256721eca324c418f651927378ec5c4d5397e8469863a9e7358d847d433bcce752bc1e4710ce399d52ac10be3a887658a11d5069d1967e8e24d49546a2e3aff1aa48dea45d4f236919e7379a923246f3628628c19ac5c4e8a38fc75df09))))
(br 122
(br 135
(k 6 9 0x4743cc5c3995b4464228e3ab70b2d6d318bb1488a2e12651a6f05a9c9c28e4e9891d20c40a8e6e8fc2c3167e16e62d249f88d3ccf59723)
(br 142
(k 6 10 0x13b2308fa465586a2335065ccd238695b88c9c52e3e1eca5a8e6efd01d66ea38ba46b70839f8a52dc579823ccd66e0ea52a228328c9fc8e3f0b)
(k 7 11 0x2a699c151f2132304b9cca3939238fc2c8f84d5471f8589d16f0909393a471112a24d8e4b93a4d58317a39d44444d6730b93893a6a7513a274e69882a8a33acd61b558b84a5314d6ab177d884c8c146c50eafdaac5c29a6a4a5239cc2e6e1353a983174447ec8c4fd3585ce63e83038d6c38906c19a860a4c838f860a4c88a0e4e30c838587e8e2c10797e93a3f4716099c60b2e469f)))
(br 59
(br 145
(br 96
(k 6 9 0x43461c144f9873507527e858e9454c4a1cf60a27e6aa909d2563a434954fbf446d3e27d8630c9f41bbca08d20f28b24e3ab7)
(br 84
(k 7 11 0x798dc2a8be28a2c4ea7a8793f18afd8088d474d57984251a371728b3a94c1173d26ea1a7a858e88fa7e52dff1d26f0919645c066a27d1d4d445cf60a4d48fc75fb7113d2124dd1f50d16758e8cb50e1e4f84f9e5e745)
(k 7 12 0xd5132851d4a5252528f25526a1e480b0c82ae4a621705354d24aa3447d439c9672663a0d30d055a7cd49580bf48d88fd8d4f33bbc4690a46d020a6833cb14435de10138cd4c523a86bf6ae10d469fb1d2ca30e6a6292b01a1882a1a8d212c579b1c266e21e6812652e12a8da7c3896f1d3ccf250c38c741c4869a51af34585b16e629fa536591d43433dc485a6e7791d21b41a194d069d)))
(br 121
(k 6 10 0x11d53d0b46c14552cf33585a4242c39a1b358dcdc50d374f63a28b4390c3c165a2aa61a859113fd0b9a98a47485cd54b1f)
(br 65
(k 7 10 0x1379a9177e98a45ddf4b23e1ff1f183179c91f26a77c5e1b630fd8e91f9ca1a3348bce48bc35df3323e9b89aa7b1d4a49acdc9ca7a9a91115e3ccd6e71fabc2c0e31d7f9218789907152b3440a22206e29d858ff23b0f26a2ca94a9535a2c2e7243c3ca2252a428fc2e1b43)
(br 97
(k 6 9 0x197378ebfc4dca64dc7ebed83170469bc90a5e9e24297a19174fc4d59a54983477da6f1b10a46842d3cb60f2cd2be6e23b434dd2f0b)
(br 73
(k 6 11 0x23aff1de55d477dc6c262c17dc5c55ee64e50db18779fb1d9988ebf6971f22e11b829aa434eaa92e6fd1423cade3a474ff3ec82c6e03370c15b8d56294b47ca5cc4b9cdd530f)
(k 7 11 0x80a8e7b14780a5d1f3fc40452ce52f0b21623b4742cf70f1432dc4dc97299ee3a31cc125c4b8b79ba2e72475973310b4b8fd096ef2dc2de6e4bc2e3a43c8ea1f0b23a878692049985a5e8627c8715243d3a8d96e99033bfca52de3a236fb4f82963b432de1e790a514b0b3490f40a5ea673))))))
(br 158
(br 41
(br 135
(k 6 10 0x246830a93a8da247413ca4c475267991f85921a18a92347991d9c3ce6e9184d21a79a1a2c42e862868531442916d591cfc909472de5216f299b92311657c868753)
(br 145
(k 7 12 0xd2794feca750a93bceb454144dd3f8594759d3f27e8382ce49b9de1c482a342363660916752690d0eb4528646dde8523699cd5053c89d13a82a34b2a2e7f1d1113fc82a1b374598ef308d3a88d4282a8db0502aa2cc126e77c6eca969d41168d9b9de85b5896c149b8c7a78cd77a1652075b2a2e7f01)
(k 7 11 0x9aa671d10120e7e272ef4dc41cfe520ce4e8f21e666ef08d22d6e9acdd3f8ec2ca7897458a7897a1d4e8e11a6f5ce7e14786c7445959a8c14424ea79cd43ce6b0b9b87f88d24ceb1d12612e66bfd0b0177c6c08e3d9d6221deff08b4b9ff0b9c89a9df3327f432229ac2e3a4344192f6726a62a2c85a6a629e5e71f)))
(br 32
(br 96
(k 6 9 0x2de3a859d41f684d1e3a43e462a71d85a140834fa161646e13350553c88722c54a4cda20d3a42c85a1e20d4391cfc938f391a373509f91bbd0b05)
(br 162
(k 6 10 0x77c444452377a168324685a7c27f43146ef7f81ecf2ef7d933858b742c4fd0aef84c749188b27e4220e7e4a445c8ea70f10642d2e1c4b731488c2cf2f3)
(br 52
(k 7 11 0x10f1deff42c469de5bd94519e61c6864750f3fe4e23a4fecb232a69fbfe1648cb2bfd0b0737fa471d77a144e90a27e9d388f31332751b4fd0b2385897275df0523a2760a0e71d3ce1687b54849e628c91a2e1ec5)
(k 7 11 0x10b43c87a2222c9d2dc45a7e8582c8c88c7c858859ccc39f89f9a9df1b26a6a98a22c731ac8385c843693f429421b47d0de85548f30e74326a77a8c4592639adcf31d1378e91d7f8a3c747da7cf38d83bd466b22c4f92e7327e838593f14651d2679c861f5b))))
(br 96
(k 6 9 0x23a934d48e841cd6167510f5490d93893c35099a886c8dde48c8b26a8385a1440884cd4619073f3bcda20c932a838a2c9f20d3a216830f25924e9192746e6a20cc39f9c491bbd0b05)
(br 162
(k 7 12 0x1b4639d44290b2530f6285518e755097c3684bbcd02216f33c884a8c87a1688a129716e9392748dde93152bda2cea4d24e8890b222a91523cbbe3a23a4fc2d0f9483f3cc4599c77a8e467d02a90b238693f27f2382845aa70f948a32bc77a4c3bd2651a1479a2e3a43d294cc63a7f23889c49190d27f05939434dd3f85891c3d0b628334f28511d4a511429c5de83)
(k 7 11 0x3fc12675a389f22ce224ddf1b0935496f0f0409e497399164dd3f1c5070b0fa16f05242c53693f1472126a499471b2364593a9fc74ea4cd291073f428f30c52de1f4127c3990651c2c5196f1d3cdc43ccf6216214e25b98b23055508b7314f2f34584bc2cef314713989712e856188508b1c50a82c9c6a90b0b10aef3150669)))))
(br 167
(br 41
(k 7 11 0x4a8f7110a99bd4661c5c2548d8685198f0d7ec8c4163612977d4cc38b87f94a40a5e1647c84a1a7ec5c5185b45c2ceb3904d687298f8ef1de22dfb2913745c16361468d26e2da2c5291f9aa5e1628c7e94a970de4b8ef51a344fdfa869214fe6a3f4ef2365a851023a88596f0d4b44bbf4d227f054349fcb45ccd51a8b91c0448d8e4dc504f246c8d16f3)
(k 7 9 0x22efd26b091df1111b969fac313a3f52e7309ac2d864250591a7c459863987ea14c508b5b617355182058b292470523e30ca385851a3417d1a8b91cd6e2215830112748e0a9688523e9ba468b21285a366af3))
(br 128
(k 6 10 0x42c4fe8677852a2e6f1b0834c88b1b54a4fd053151a4dca51defd0e64199a1a483235173f42896a3b794ac8c15245dad3f4684b64648e6b3f2469abf50a153356292d246fd4d51d4a8991a54b1f)
(br 121
(k 5 6 0x10d46ca1bfc3561246e0a4d51d85cdc14a8323a9a9e6ce26b0b44452c35171f)
(br 65
(k 7 10 0x11d2223bcc57fc7c3f66e8fa1a5444e982ef99ab71720a50e1a4151d50c58c7d0d7e852bf51127ea3c14a3c35de50d8b23262909212ae9fc8c46cd43c8c534a96724dc47d1629479b3d0c9a89d52d5e3b0b)
(k 7 11 0x20b1b47cb9a3f172120f379829fb230a5254f22950a0d2669e51b0b08b3688534895274871b4853788b5084a9e48b8851e5df0d0b39e6162f295234852468b7fd0c469fa48d3a1e6171f339474dc8da1643667551624ebf44e9e4b31d)))))))))
(br 101
(br 75
(br 80
(k 7 11 0x109127959df1118616e77d9468a7c93b0e464ac75255e70d0d186a1e3be121bc879114064ef313386a1e84d14ca212a9cf461a132b24e77b44ea344fb4ac741fe3a346423bd2b88b5477a4e0de84aa4b749e7a49c4fc8e9e26661c9c37a12a90de84bbe5705)
(br 84
(k 7 11 0x61a7d0f40484a0af31f63cd161b4751e6126b045c6c4ae130f8292f1272b4ce2224c4c9ce3a1e48b21e8093f0921229956461e51b07586a0a1d63b3720a809011d6132f619052670d444247519bc250f799dc27e4679a3a43511424ea27c79d45012d6759a98a42479dac43cf39b9e60a7d)
(br 78
(k 6 9 0x84a4cf31cc799a47792f4fa0c5b91621f2948d1d445f668a541661a316127989524ef5888b71df090ca1ecc234a2e0ab9)
(k 7 12 0x87994f50c33463624f110fa619a23161323b3862c8c3e9a327a983ed051d30c338f23452a8d07d82a12c595882a9e3c9f49934488a3b0977a8c53cc32664630c993464e4344c9a30f3c83bb0e364ac546cea7c8e1253cd110f68a8c3b8d65ca4c45932435a2f30673e8eec34683461aa7c8c4ac6c68c7dfa1927d2124c9a2a3256831f64b53268c8dde9f))))
(br 81
(br 147
(k 7 12 0x41656405059e9357a9c4830c90d30191d3c31535809434dc20265318f32b828a8c3d117a85c50191c143d53f11a79f4888a2a1cca4350f7aa6421a82cf43c88f2b38879256473e86aa0a675090544495c342389ec153591c048d8ce45c74cac314727a3093b1d8693d4352909fa3c761ed1)
(br 155
(k 6 10 0x3e9a26183fb0cd18ec348d92b61c150f03ea4d358e95191c2486a12828c5878fd2650930dfe570a2d1ca39de4f6371d869231871b828a89fc8ebbc41b161287)
(k 7 10 0x1064aa6a7108da3ac37f894a46d187a3487b148490d424ff8f8389be36ef2364164610543d1a7da0850c6c7ec8d862470d0a1a563a6ac3da34725623951314fd21a7eb0c42b46464451b21a446824f465b39a32377832a56992469891b9ea57097f9353149aa8a9926a28a7d20d2386d0462c245164684b463e87)))
(br 84
(br 91
(k 6 7 0x8e9fc7da349910d474ca26b110ef1d7d93d1aa7784a4c404f320279909879dcaa43c389051d4ee32bcd728b)
(br 59
(k 7 11 0x7591891c348ec2486bce6e8b03cb0d09959093ee5e20295a1b230c3264ca37c76ae46c3f58723236306566f0712763afba387da133d282356132b87895c242ee4679c346a90982c3c3a8752a82a9d51a3ed09264c322ccb1d9ba4c9189348df64c8fa47511111a5cad1b1fa20b514f4f25453d9fc8d869f)
(k 6 8 0x11d458c31098ed847d98684cf41fd872b49cdc0f27d23a80994ae30d2648c79a46b92644f482d3e46415e67d10da8935215059e9350db0523a6580b0d3f27)))
(br 78
(br 91
(k 6 7 0x3bd1103bc3dea99105648a19de1e4450527e87c35e68b11d354f588a1efb05cc8c87cbc87923829aa793b93d4154309)
(k 7 11 0xbe435a3270553464e425de672128e8d19388499dde871331327f93882a2333222fb42493d04ce18b4120a88ccc10fa09e58a77c24eeb91ea1ddaa3ec4de3ad17e81c63a671f6772228287da67554ee3a8377aec8e9ea86a0a2470d41479a467fa884a68efb34468a624169f2347dfa46c9310e8312d7d9a323778651e67120c869ea990f38792386b464e9f))
(k 7 10 0x24e1fca899c8298668c9d26033c8e1a8486782b0d0ea110553e4e8488ed1df624c86bcc4690a2150943c8da220286cd44987719647050ef10727829353bd4749e1a851de29e9ec164ea161a7c4dcfe3ed0e2567a9fc4a87fa1a87329eab74c819c797d9a2952653e11d689fc4150d3f90d4147d947499071d7799c4cca63d9612133d49add42bb)))))
(br 119
(br 104
(k 7 11 0x618e641841cb51d4ea7c8e8932865a9712e5d8a2906a111f33aec49d5746d265da763aff07323a254d3174f91d1069aa7226e958ec5d46fd09f20d465d92313abb28e3b0b0c596820cb1a5e2e9f04f9f49ba16838ba8e6a4dc670755092b4dd4a9714a9d26a52a8e3b09)
(br 98
(k 7 10 0x40526a91054b62e25a82cae1242d175ba7424cff0938bc142a527099587d236fb4260245c0da3ccd4a6a56488494cb141a5c25b01414a7c2cfa42d863f432a0c829fb390699684e4ce4982cae2e42c9ac6c9a9069cc5c8283e907050f3358bcae12a3)
(br 92
(br 73
(k 7 11 0x3ed0925b112228fa7c88a0ac911f9a90548d4196c044b9093ed3a415924d52d80882a22c9404a761099a5d378b84cd8d338f9018d8c9404c72a4324a69d9183fa1a9bc5d1b11b9bc8c4a909a2c7ee6770fa21a88aa58627e133d0957fa028489513f35888a5284c7212a912d8b89f84a760b2b)
(k 6 9 0x4ec5c45d3a95202648c9318296470122e85a222760ac939a5c1354bc6c7d8c94bc5ca789546e2e4d53225df723399869f))
(br 80
(br 149
(k 7 10 0x236918d5147558b895356232d0a38b86399ca361a0220c96c8c8da7df60973d84751d16131d1469989f0ce28a6763a4c5d92f19d8e8314633a1d862b31d13b2d4e62e4e5110b1a28519849dacc761305)
(k 7 12 0x28c96aec9f14688a1248c51c5e1a20a7da129325e33b0d3e30d29146246a361cb602217295d884a8c43b0c4989da6e93848876191c3d8b29093ed3a9328cce24cc34f87f1ed77618e9944cd6e4b899911475f6635d87b554849f6bb1f684a7d0611d8284ec761b3320a86c5c23b458f91d4166e86c242ee5a2af454de3afb4991d13e808758eaa491a5ec721ac12ed8677))
(br 149
(k 6 8 0x11d22e7d95141ac49309d8b8977da7c9a8fb8e896bee22bb22225a8ec05321a4d52466acd51d0c20d25f4ec162ea3)
(k 7 10 0x47c51c6d232468ddac2c63a1631d7f8b78585b9624ec761b330c94b91d0d33951c5c3d8c94b9115d90b2032346c48e5a1d6731751d3c2eca642c2c6c30d4188eaec42d4f3396ea34c839a7c8313e17d3a9314f4dd354c4eaa38b891a7c275262ec4ea4ca7737d994475f61e4408f2971f6bb52810c798e9925da756e48c9904ea372339926274c141c5c4be2223a34a762e8dbed3e77))))))
(br 125
(br 98
(k 7 10 0x9752ca53512e57cb4202a9498c324d5e12b2b029ac65b014bc6c256837f9358d89712f14d2f2b08b548534bd2e96c044b92d4ea0e4709041c85fe1cc830af9ea4e530f09761921192fd193354b52613552a5c4ba7494a6a4a5352eabd0717)
(br 104
(k 6 8 0x11e3aaf08ea47091ea96c5d3e8d08d45d3e186215271757cd428e954f860a0c8ea542755141abe2efd)
(br 92
(k 7 11 0x97809fe2562e24d015bcb44860220cc94b62efd12e4f9170838bd5445d3f4713e57b2425c9591c04ca20c45d5ec912f012989312641abc31831d44a64191f80a5c8d89797a7e573509327c5792e58a0c4196e27e6b218b858cd448d163dade22f5)
(br 80
(k 6 10 0x48deabb1aac707709ed4646674988b20d8e31d3e8d27a5943d9944392e75a284fd1449a464f53f1d6aaa4889538ea2e45c3bc3c9ec75014991d1ea17c778ea4d76b7)
(k 7 12 0x13558a5c45adcaf2ec4d51a7e9235b88d3f48ba46b711a405fb1f2987316e8ba4c8e13e5bcb494bf488cd69e6515e13f1d4684a50133aec970554bac418c9333a369f11d27c8d49906af9acaca183caec5da7caf9a9230af809234fc6c2ec975295e47d3f1d13f177e8a7c451709323c744e91d45977235b9dc243432de3a09357cd44d53e24e3afd09d49ade2e2bc4f8b127cc73525e91ade22f5)))))
(br 65
(br 149
(br 98
(k 6 9 0x8b98684a5c8289a867a09e6120f30961a944f4f58792314b178289ea46b984a744262e4a4a0c1494c5e1e14182c3c82c5e72af20a8482948f098b905425179c84392f092825894a5347f34c5e46a3)
(k 7 11 0xff114044458e8b10f4bd0486ccc4450d50b0c8796723b5751e1ad10f5888c38688bcb413e51c462ef50c3919377986199c7a94aa38bc34fe212d521af546d4488a6628d2f15e94a362e15f1712e5798c45d3e79212a8a957208ba6e8d5194b090f39b89f2bca38bc35a33520a4f8445055091d4a8973dc366625c275266712a285827b12aa38b9114150d21a154c73060aa16184e94619ca38bc35a327))
(br 143
(br 122
(k 6 12 0x26a1765192e4ea648baec2c22d8e9389922e164cc4cae66b1110ba09111431d99c3462c244351a474c985897cd42a3290af58cd68e4a5598ea55fa3258b17)
(br 158
(k 5 7 0x85d944fd144b93f3521624e859568a6aa84a088b85a12c5)
(k 7 11 0xb120286a344b9328bc2c998a3a771d8bbf447616a1109163019693325a9cc5dfa14b09a2b14154a331d3244446c34fd9990d42c8ebf62e2032d3f47e8978584cb1c970ce8b808af202c71e68bb9cd57245c80cb422e03350675292e4254745629949988ec2c4f95efd8b92d2170d0955794b351654d62efd5c886a3486c2d423f40f24094d2ea51e68590142e8242cfd8b94584abd8a77)))
(br 104
(k 7 11 0x3fcfd08791c2c8b8ffa18c122d1a4364e21a7aaee16a107f8690d6098643d0d4252ea505322e3a0a58ed0c94b161e2e69d29413a7152c76164bc9518a978babc236463161249d294761e305090d28b8590d15184cd44d612c542c594d20ae3f9a4af9d84d4c50e6c691d1cbe3d469a8bf62ea3)
(br 122
(k 7 12 0x4142c52e5d98651850b0e0a84c8c8ec3ca48fa4ca125242c6929ad0d2f45923324a526491a85765788b5189fa85870b1421fd3a638a8bf41765e3db152e1fa4bd8b6330d5e42d513f4a10a58799291b154717)
(br 158
(k 6 7 0x13513542a5c86a121172782a7445a1243d5e22d094e88b42546c524623b0d21ac309761c164e48e16a1)
(k 7 12 0x4fcc726463a2c46a6a859fb1724e26a97919353f62eb921e28e4625c7b28e2ec505094a9ac2e522863a18631612a52124261aa1918579ee2e7713330c8b285fe14323828c584861cd44260a416929ac8c459871d85828d233fc1482cd48ec2c25c9d294a617252ab2348aca8ea38e8695894d2afd0971729d294a332b162f61))))))
(br 59
(br 143
(br 73
(k 6 9 0xb91a294a8468879344b952cd40f31d5293e45d7227da2fd28a6a845a13455caa49785cc2484c3d3a4247b35552c5)
(k 7 11 0x689e6af142319a2998d179a5c87a02688794a8f3294995c8234fd8bc8c4b8859fa972a646b90e24a8fd608954bb453e7326e7998e19213a95316174310f47501a19cc858a642cfd1fb01978c519280d3cd1a1c8c4a852cd57268bcd2e8b12e284206169d6884b90d4d6470b4cc4d52385b452abb))
(br 98
(k 6 10 0x48c8490991a4c8288b87945a132f0f2c34ba9480a1245c4bd235ca030949891c3c79c1482c05161729ba470912e45c150161aa4878c67984bd253740586af)
(br 92
(k 7 9 0x3d42349f4bd2625d867f1114b89743d23459874314a093a8bce8a2129198630e873d262a0c060aa912f1fc7922e9ba2d52545012952e18c97916f357845d2e933cc8bc8c9791b3f84b0c2634bb0d3f35)
(k 6 10 0x9ea52c320b491094986392e75619773711b42587012123ce1aa490f1e70d2f91122f0d38a03511864cc82b0e921870580d0c43d23459335d91743c7ac4411a938bc36a248c8da235d4cc49c5e6a95))))
(br 104
(k 5 6 0x8d42c28e1628c9f869c47f91a85a842be3a23aa385845e3aa312e91a7dfa95)
(br 92
(k 6 9 0x19e469f2bc4b50d21a80cd4325168bbf646116a0cd50d79a5c3fd019a9fa514436828bcd6564450d4267a9307b4b819d2f234588d1ec7ecbd26f5)
(k 7 11 0x18e1e6b14ba2c4f88db98a3459947fa0286cacf51234f891a7e8e0dea39398e27ca32c485b243d56264a2d2f4f0fd27e4613efd49848d35475fe8d0c94bc2c299eafd51c5c80852a5e16222238cea32469f31c4061697a784dc758eaa50b216f5848a942e2ea1)))))))))))
(br 95
(br 102
(br 136
(br 82
(k 6 11 0xe3512753f10621b3f3dc9d92901a09bc1c5463fd0d41a64389423ca9c8d8713253a10ea923b4323a26d933539bec388f340502508834a4f2c3)
(br 122
(k 6 9 0x1ae1fe7e4590f51a041e61a5c85cb26529908b1173f1e5720f2b94865248cf386a84538f94193e48c53a863c9cca313253a0e1e2653313e9fc95e69d)
(br 154
(k 6 7 0x6baa461a7c618539e63aff1fe5c8c9998a70758eaa4e629d86fb0a94b875215464b45ccfd362a4992e53ef3)
(br 146
(k 7 10 0x142815447b8d73ec1f52ef3a8842cfe02b905d1e66512d799f6a21fc85206030d063339ee45a5aff19242c91d45432909fbdd2f42e1e06f18d4222d52658e93e3fd92204419dc1034351e1a634ac9f1365bcfde69d)
(k 7 10 0x474649733d4348ea1b2709f2e4a79ea1b0b0f35193e27c8b548c328699986f71524dbed4220c79907330e23dcb764a2c438c945bed3a27c5194e4fcf464ca4328c93cd7238a750a27ef327f1f434afa465187d79d3c3893f4d84dbcd533310f2833f4d845aa5fea709722d5218c5c94f3f4dbeceb45)))))
(br 134
(br 80
(k 6 11 0x13e80901246efa0a6642cff1df45619943f9de918c37fa161ecc30f6530ce6f8e8319368b067919fc8b2529427e160f29f91bd44dd2e4955225d363d49b87ba3c94fef3)
(br 64
(k 7 10 0xa31365b94620c96a8dff6514a4b546690a94d5e67b26f0b1e606732a5d4a40432cdc79a0277cb546c30ef30d4a7a8ef1de54b0e463dc9fc044de6626cc641b5e1607b4baa49d2d627495bdcc62e67e9b06520ed62749a4ad1f3184d404839fa8de741)
(br 128
(k 5 7 0x4194191a9c21d86458d72467fa0aa4282a5378a92dd161cc83538a70fea92958689)
(br 144
(k 6 8 0x30a0c5393685141116513aaa420cde2dd163fc37bce4a08333a95860ce5bbfd4e890a214a51448a0aaafd24651adcd21eb233fcc299)
(k 7 11 0x27c529e423a8b3aaa43ca6448d3e23691bbd4e48d6e29c7bb0d4a8913e494a74484dccb451725388b30e6f354955235c15506a72533310b3ccd71a8cb254e885d549f3ccd71141e5063f9ae554c89f3cc95a3e3d652858d79a8a37992c2a49b799bc0efa3a7cce2a50e1d477d154e1069b6bc8e8261)))))
(br 133
(br 146
(k 7 9 0x116b913e9d23e87c6c87bfc8da6e4dd022aa6720dfe27d1b1924f9ae8b5ccd425de6218ce21e93c6c31a753646c9d0fa4099d462754116ea086364c9c406aaff05328d926bcdd17530ff33818471326a2834e8a34de3627deeef)
(br 122
(k 5 8 0x24e41a6ea3408812dd234ecc429cf235c4d9464cb24c20d791993535084d88b51b24a9b5d0329)
(k 7 13 0x7114628c8391893a375d1d49fa151661c043febe91828d0affaa851bfc851ff552954e2caaabfd87210652dc3eb2662172a0aaa91a2c4094a7fb0c43c8347dfea790d1421452c0652554a2c8c32ade6227e8fd94215727fd5642fd14a4e9fe26f4114650b24b7274ff4589d2dc4e906a510651bfd4e26ea526e90bfd871d26e7f91b47d370e2ff2a235e62b97e89fa3e812aaff09f4593253ae64335)))
(br 135
(k 7 10 0xf50a1d15e67c89d3fe3a1024ec85ea990a390a0247cb5a6df2485237aa9c4753623aa9262908710a538a9e3b4339bec27686274e67b8f754c54e02b794840ca51b09b80d4c4fd3a13e9b7bd0e4628c83215fe1ee9b0ee4b8b93fcce19c974e9417bd0c4e89f9f54613b534dadde725)
(br 128
(br 141
(k 7 11 0xa728c539468d2d69ea3a9b23aa93f4518b94d8f32e2a0c8d521869f28c45986a118648d16a932d544f811aa0ae4a639c8d4e0e3412aaa751a145381df239ea3a737d88961a947e8a3778a52a4a330dfe26c7e95235d373f0f74dbbe4628c5548db8a82a928e9b7989fbf439946ef0e22eb4132aa63b25)
(k 6 9 0xa349c9b09f29ca394a14fd051bf65225b4d7fc94928a928d1624ea12a4a5618a7246a9294e6116538a561a2461a86522a4b73bc538a3458a361c9dff1d))
(k 7 11 0x28e75146c91ae505932924a9b912226621124d29cb2cde4214e8938c740ea714c44fd4e9bc863a4949724a9b24aa3649214c4214c3254fc8c4b94e234fd1215494e75142c945890a5c554eea7618fd12e53c847987164c95460a9459234c923538a729489264a96193513591addf7210634b92750d1624e8b51a863aff))))))
(br 84
(br 130
(br 141
(br 126
(k 3 4 0x224a3a7cad13eb1)
(br 82
(k 5 7 0x1e72f0b230d3e14e1f4113e4261f110fa849e64fd44a9a7e379f62258701)
(k 7 10 0xe737057398813d90f5308d3994f20337619dc156028b0de9a8b988855202b99c855a88618df3d1e64fa74618a730de637a2289196388891c54eb1a2d54518ae30c8b3b84594cc323a4fc9422ca62198627a9f399c491c050e13a20546618e77110a848b18e95a54d238094c54ce65185b13e7361d6c448518e7238787310ac34f95156d154f3f)))
(br 78
(k 6 10 0x4241bd620e2730e28b25c7445892a3a8b24a4c613232989b0e28b424c627e59424e70f127318634592748c888a2aa2fb426472f39a7c4b933544ee3f86588192a5ca74d9234bca8c94e6f3)
(br 132
(k 6 9 0x4cd1d0b11ce93234ac3ce4a3ce5618646b911d99858d242c6934591879d6d4595bfc13f4498aa8bce4a224a12c63a293310c2a12c42b4e632d464737)
(k 7 12 0xc391ce479d150f25e28a879188721a9f9392310e4351b2712353c3cab5124a3cc4f9de23b2713f2343d4e73a2839a9ca321c1cd1a439566e14c61a4a1e67da89fc2b5de48d4f4586880a349f08153a6d733f0e23288124b2328c388ca631233892e1e4742aa63510aa5cce60249d2312716288c8e8b0d22291ae53e8b))))
(br 134
(br 162
(br 160
(k 7 8 0x8f9df1d09f0de758d8b795be42ddde474ad9b9af0b23a51d3e1855a27c9b6b89f2b5fa15b3777c8c2750a329474d492a36810ee3593731c8ec62e446ceaa7568358faa312eb90299ccea25caaa710a3ab2cf2f3)
(k 7 12 0xf90d63b9123287b3e4f2f32c479a3b212167c861994619d63aa111d2c5fe7c88fa4b511332179c3c2890b8890b27c99205212171112eb13291123a6bc2c909214c94f88a7cf204b32c74ad27c85a3a619d543231e60cab18e84de8f1b28f2b7c91b12530ddf2349e2355))
(br 107
(k 6 9 0xb726a5ba3a88ccc4cc9590aa0bcca8c8e4a085a0bcc2826584c8e029b111998276831b11daaccd3779892c041948d9a89f42c264673)
(br 63
(k 6 10 0x11a3ebcc42437c7536619092c87d30d5a6524a45a66618a15d4fa187218e9d48e8b9909fa26f232029bbce12851860a69b0faa330cea4050b30de6a5)
(k 7 11 0x1592428ed948e9e7250f3a8a03350f392c3c1115cc96a216f1d446435508ecfe163bca7bdd478d884c044293a4d92ef38f85291b80c2c154855391b494a54bbcc3a90a52c766e07b79c961e1554d63629e3ead23e50637010a5a093790c742347d92a1224b4351d3f47c2952f3790bcc29642929f28ec3f0e53))))
(br 126
(br 141
(k 7 13 0xa5262928a1b0e16485312e32591a7c1d66a424b990862be47598ab49b875628459cd1210a329cc9d3149b9d662075a3d0cfb1463988b91cde421cc399169d3146188724e7b853a3a6e8275388c5282618a3a1cef4d5f67558c741c525a085ccd429c75164dd251c4e6d714a1f6619d454e832503f99682a58e937475254c4194439ce7ea9d064701)
(k 7 10 0x2e4132a37b8919951626ef726628c97619e439896516468b7fc744cd3a243339b9377f8b14045ca6f352625066f2191c241439a96ed74591d405462465bc7445b5d3a08d22d471d2b5fe0c34f9af2118645c05730b))
(br 142
(br 127
(k 7 11 0x792840c725135164e925508a3314f230c3ca8c4d92e4398c8bc38f426cc625d86234e6196c321e9b89bbdd965b98d175b11b22d624ce222563ccc39bc844e8f330d13113c88708b268ad4488b32d3a63186519d54345)
(br 78
(k 6 10 0x52962730fba998c52bcc48d42a0d147b8a7799432ddf7211170b0fb52853bcc8da4291beeaa3ce4a24643e8628f2377bec4fe4af3a2c44889624954309)
(br 141
(k 7 11 0xa19fc24848aaa8c27d21aab0e034724e9f88b9b9372c54184cd49293f1961680865494195163167f3784c8c9f8750f2fb9a9431f73da28a727ec30792a8a2becea13efb1f6a7404ef429cc4c91648df64fd5d61996ab110fb1af0b4268212e9bc24fb9087da133d1e6399868988a02a5)
(k 6 10 0x8fbcc4b93e7794345bec7da7e45c3ca0c241e5e651ca57b88d8089a98a52d0448e6a8d8485956ef33dc8b1ee45c2c30dee1465bd751701196285863d8cb14c7b45862c84a10ff0151c24cb37))))
(br 146
(br 132
(k 7 11 0x6385c8c5ca7cd718a31512f30a3858618f651d363d7991111187bcca2c8d3e3cc4fc8dae1e685a0428cc39ba6602650319b58648d3e46c408a2b93fc9aa9a0d631b0c7b377989bbcc9ac8dae8d0d743d37858a330dfe35c9f4ac5c9024ecfe460c2b93fc4da74accdde6a1)
(br 135
(k 6 9 0x318e69d3dca3136319470b0858d81fc534dae5ef230e65186345822c7a634dbfc51d378d83ecdc39ae5ee09731a6c469cd3af3)
(k 7 10 0x3ecf3116529721328b7f8a99bd473fc9fa8e9b8b9a0bcc6b86bd045cdc67e5c5df238dc044f9e64049d1e72124679d45720732469d7da7cd704fc8e7e4ebce8a7fc44205453e94a116f75c9232949d1eeb94f81966e48dfe5ca2c5c94b1b80831d0d332369b6b89bc6c9d26e25c9b5cbdde70b)))
(k 7 13 0x11b10aa37fc844adff091f62367fb0c2b5fea711f79ae6164fc8b29461916b911aff27e22c45d466e295fe30c8b5cc2e022a29f0e74703c9d63ef31336b8a886f1f4eb4113ea77987330df71b0977992130d337dae425c8b61bfe2227cd71ff2b0f33ed72404f37fa6f211e66ba5630df60891cea2f39bc6c234ff80901a48cb4044fae4ff0c6d7988b9958234c2ad25ef311a28d2f32c04d79bc8e1335))))))
(br 78
(br 57
(br 132
(k 7 11 0x8ec3d1f1df3b0638793e3463aa3111344b18e9af3325e469622342364b512dc504c268b161e31511344b18e9051a2fd4f892a0b51172b76bc8c4bcc69f8589fc1064a8da892d50448ece1de6f21081659733f5b84fd378eb458af3)
(br 130
(br 168
(k 6 8 0x43cf34be22890f35b84393e6549592610be2349194d0622d96b106ba6cf3929f65389f1eaa2a630f35d1671)
(k 7 12 0xef0c99989f53c9c629de494a793cb4fd10a588d240891bbc8ea46fb22ce209f88ae4b12065a13e27df6929167109fa9ac5fb811121e697a26223f421517275884be8677a4f4540891d0cef49c459f692bf4e3691ae32462bccd71b93e2dc835c887a5cd71c487a46b7246ef10f35cc94590e504da29d41418c999c9e8a24a9f35c98c8dfa61))
(br 136
(br 162
(k 7 11 0xf34cc97a1e64a2c879924cde6630c2448fe38d44459ee4754e3f87cc3cf30c71d0ee7b94e9f38d0c5392523ad14ccc60e2b10b17a9f30f474c94584c4837a9c53f271414961e3e592224718e9414745067f3379adc8e99212f4f8fb8ed0cc6494d13ee761f69f47646ef)
(k 6 9 0x5542dcf250ce31d0a50e2b9a1a6613f4379c943090227c81388f2f5141aa8711e6b93264a5554126622e4eb114e3f90f459c4797ad44779432dcef0ef8dd6c7f4beaa2e64b2d))
(br 134
(k 7 13 0x1230d2f314e790a75ba244b5551e691d1493bd54e35cf3998f3928f33fc6bc8e421bca29af23a0984234a75061e6b9e68112d3f47f9ea3d4cb519992d544fda0ac4908f39683794a3fc84968ca3cd1686236f911a3fbccffa889688d7aca4ff3e43cc764e51cff0b1a3858a0c9fa2c8dfad1)
(br 135
(k 7 11 0x48c3cbe5291620719398a7968c74a09233ce624a49fd04c228250d3e712524f985a3250d13cdea192fb0631a3534dbfc3087168bce4b511e67c861a08f9989622a6f30f31d3e5a32d1f216b18d8a7abe6860a7529925bc743ed925bbe4475a2514a51a64a46df6ffa987aa9c6bb464626d432dca196e5328a4f9362056ea72828eb45e721)
(k 6 9 0xd724ac928e484d10c32564be43ed314953e4dd2564c8c22e824bd477d837a2c3c9d5a21c64b1d1e6648fd1c438ac4298891c68a3cb445395b9993352d230e337688c57dc863aff))))))
(br 81
(br 147
(k 7 10 0x8d14e7513622285205a2630e2688aa1c4d21a50b4099c7c9114350595905648d12163a6f0389926f4d83899c1bccac93489f474474de42cd22860ac92fa2c88a0a415114764a43d1d105508a12fb25161eb0f475324448699287be50b21b1d689fc86a4628b234354e83)
(k 7 11 0x1a22064b110ce4754e23af568820ea2f392c3c539a24de4b0b256318f5424551a4ce0c6f332482cacde19c928de9b4082f8cf0f20ac91ee9f026e8af72f882b24df6f4593f4ac85a1a91a9c2a99d0661071256839b8475924f97c6924a68a6ca0a3a4962222242e832547642475fa717b83f4ea2fa2c7e9e66f0e21c46f2aa0d4e85))
(br 65
(br 147
(k 7 12 0x1170baa93ea735c47511416b616c5525c86c8e8a435056bd5c474ff14e4c8baf98782e64af92462e93ef5889451477cbf61a1412c50a29ce3690e35128a6b9860b431ea3d62285a0b2f12ecb0b1345f20c6f5888b92046182a161fa82a16a5448829fe631257fced96217551f285d14d7216fd868a4ace435df331fb410ca2a90da294a3f5217ab464667)
(br 75
(k 7 13 0xb1264d1052c26464bd2345a56163434bc6134487a3e2c6465331a6c8e9f21a31d7fa0a48e12c50a78288e9633348e1a4ae12ef0d1484f9474b17f88ea5f2134486a0ab191bf4a5a46998b19b887a8b372a29bc8c92ccca63d430c152515d458815390d4c8264cb11204aa9926192d1455492b5cc258bf48fc86864951f4dde648d25041589028b28a7ea42aea664452384a4a611217e8b91dea592a665f0b)
(br 66
(k 7 11 0x294529fc3f4ef6890512186c2c1c52f91890d5616fd5c8ef3f4379c485a1ad1529dc779fa06182d0c7fa46fd5c8991c4d15299c8888b3bdfe23a530791fa71b88611c68a430b94699e46071218cf433161e0d11c54a6785a9c84a0a7e82df2f4de4afd42452c8616d7)
(br 48
(k 7 11 0x7e92585ae49baae571e6a721687b5c1e70f0c579c2427e1f0b928909e697a230f2230b7a911494494e22e4a70f82d7450d2f88a1e4a5118592312398a6e6bc2dfa4855525291bd4d705591d161a1e70f11a62c2491bf4ef10e9b881325af0b9289f42c7e98b2f25292a46530aa6b9c60b6f28a42c6bc8dea9291118b0f1730542eba67)
(k 6 8 0x242d114e2431d688f392c3c3bd3219da3110ef9293735da253c2c88a5a2e481928c5103254c8776587798b452e4cf09)))))
(br 69
(br 145
(k 7 10 0x4855114c849ea5460b2f105388f74d98a242a9c3cc95bd1486a3a9688599c9f8491d414539ee9b1ee3266f0b3168a0be9f325fa850ee3191f25f0916234c744d8855cb24a6971317a9fa1c60a43468cc61e8e91d3f418d965cc159327)
(br 153
(k 6 9 0x444ff0e30512788829a5c857f96f1d2122de16d704d9fab91a290c75fe496224dd251fab98584d8d3254dc93b2c34ae60ac9)
(k 7 10 0x92d152121682d744968a436422225d3debb0f0aec961682b5c8e90b6b9250dab964a5c8e9ae64a142430f7a91142e4a4ad258284861688bdd0a43c2aaf5a4c442829799c830520a7ec764e2841635527e8a90934b94b90f1214a51d7ba1426972972561347187a3a4750b1970564c9ea663)))
(br 77
(k 7 12 0x10a3a877adc3ac9c8543838b44fe47485b5c42ddec929ccc1d50a378fe2dd2721c851ae7f2188710e3fa14348fe9729c8c424f506f2540892892d4ebb0f20a5764ac9308c94745b0c9998c992984aa9ea92a5e0f4e248d96d193861344309a25b0ea648dd0a1725920a10a4094e4a68b24929f6689d52e63256318de448c53d50518b254083fbdcd729d0a21268cac5c98d2ef3)
(k 6 10 0x975bbcc438fd1faa74285bd4cc911a54d6e7e834c75df233cd2e531052141fe7eaa691c75a3274384398468a128510d68c9d3e63))))))
(br 81
(br 132
(br 155
(k 7 11 0xcb1974b0f2235422dcef05527c2d03390ad3c9cc4048385942217253d432b147986580cd53221691bd42055b3524695c151a6123a2061656de61e48191852a6a62c750b0e6184c63f98b23b390b1423cc75de54452adc8ebbc504d1544f2344c330cd4475233cb16569720a9a84acb23bd5a813467a3bd0b0ae3292342d03358089595c809944863a1cc579a9e491b458a85)
(br 127
(k 6 11 0x82a043152e3150a790978fa168da762347ba14974e6465310a3bc18d8a5b9df2b4b89722d4254490a56c54c8c324687c2d03451422dc8a48e1620c4b994a549485909de3dcb715f90a5e5669)
(k 7 10 0x27e467916e8fa562dcc39191f494ef85a04959474ec4b8c242cade62143f63ea8885808fda3a5e470d2ba26a8086192a368e0fa45830c2d0220492a6a6146d74459de85ce49083dcfc8b85a154e2352b3bd2f1b)))
(br 126
(br 127
(k 5 7 0x92a341170b3ccc40d2859288fb0c8b3c89bb24834cc84459315451a15ca73dd0a71)
(k 7 15 0x1539bc04cb1d09b9c60a0e30539c8c9189fc948b94c7c4690a47d373c86488b80c9cf71511e4f74c842b25a2215173732c2c4a64e514b729616214194c280a6429e4225e82689e6470d03dcca991294d5254deb2989594c6ba4dd47c0a34c21357ba6e8d39838935495928d0ada8a611e4ca9993864a343fa647c8ea794b8c92027ba2c64c9430ce29b8d127dee539cc539ee9b95d0b1b))
(br 66
(br 144
(k 7 10 0x11b43ca3a46408a74dc3453c2c325162464b9949b95d3247529264859a4988aa34a054f010c94595395896cd461b14ae4952e0ea34834c050f40a2d4eff0753cccb4053624af3324cb193013588093e64ca488c346193264bfcbe21a929a430a52216c962d14575164cc74ca4043d0ae750e62ba7ce2f7)
(k 7 12 0x12918af30e31d24a29d252b9030b0e24c64aff10b2524a51ba09c64a2066b01092a067e2051614e8140492a82809c637050c315330d41358b33726f0b408593cd0b68c344065247cef49e1a3be367f92946eb64444d98a9934415d3677a068a3fc3c87977c4488b448a11d7fa0b3121ad12624d4ff4cc066e2630510692c44264aa3fca99ff2734c05932d))
(br 144
(br 60
(k 7 10 0x13529448dee79d14f5065aa8f93ce8a5298a205eb0f0ca25e3640c2c798f33a90b16ef3a294a48c8ec9deb0d137a298a3248ba7803bb29a51a7508b25eca22e8a47c56d3e6a553154e08d8e9d4a51e65694a4dceb3526295a3a4bb1586ff)
(k 6 10 0x11d28a62be45468a544b792bcc2832340bd45b4f9928c962a6a30d4a4d63b0111d3294a25c92bde36296a09554529434c95030b18a9a93792a3a349064d496c95021932724a9a8b7a298516ff))
(k 5 8 0x5bbe450a622863aff1fe9a864d0d3d3be8b1109b9552e1564e3f8d226e9749e8b0d)))))
(br 126
(br 97
(k 6 9 0x214184d111b97c04ca9911a3cae41dc7b46886d551d405322e51b18aff3ca9c2e4629e6422e602a5091c36ce1fe869d45c9fe5554786a1506b1)
(br 145
(k 7 12 0x2e42c4921dc99215728b042ae45cd4cef35a6c404c9428692343ca95962642648580ae41728580ac51653101328ef405360f242a2d7263056cdd454c9a23bcd148477ac5fe2030b1a4688c29f2c61a21686d449289bcd6130114a4f8a7348554cc844250ab15ca0c46972538a75683c91a5322ca212546ae4898086489bc150da89ee234754d6361a482a6a8d27e12ad309a220256a3417636339d56273)
(k 7 12 0x86c9d1f06722e4e324849176b9bc2c589a22c60a23ef93fe1a51cc90d11928bc19ce3618c3c82aa66a28314e588d7325728b85d0c4756222d7226e7fc750d0b12e5170b3192f09b224b1459a3270a57d9162b4c2589a31b39d4c448b73c85ccd4a515ab70892650656bfc4cb2642192a0a944cab4a23247fa72a3a9cb710b0e71b6496e7fab4c26895521aa9d1c868e610a835ccd456bfd6333)))
(br 132
(br 121
(k 7 12 0x13685c3c5ca1b3348c418f73710fad892a47512dd0b4d66e494475414d6470d16ead87b299073726e4965e26a4298646b9b398c97832a966e468246b997d9c568811e52f4754b379a82066b37859dc2e65e48d1a4be169f09b2947f9729bc16be29446c96a216e812e45b16e52cde6b2b)
(br 97
(k 6 8 0x20a416a28d1373ba560f6a727d1a23b372af2b31cd446e3e2024fae65e4066f0b0f24c9372571b3fd62264909e54ac5)
(br 145
(k 7 14 0x2e6569b1365ba6a629fe868b72697268a2c4051d658d12165b98b0f0c52c6cb1d10a9a98b014594c269629b86942cabc75fe2dc55e029b86842c0480a2d726321a0cab10c6b94d8b3a56b93fd379a84965f6729337858ff62a0c31856a03675b86529525416a21e4d12c58a1ae17463568a580cbc1855a8d1a24dcf31d0c62eac446a7e6a73)
(k 7 10 0x23e7fa5624b4b2d73785887c3487c1424aa59789acbd730b18a4adde85bfec68310b1ee3a2dcef569ae445354748b11a2366a629dc8ebbce63fc495feef26f0b4188335c569cc2de3a85cdc5bc34689424756e2855aff0a510ab1419ae444b110a6156ae4c733))))
(br 144
(br 66
(k 6 10 0x30c8920c419947f9f6ad186468f6349113fcae404c33cd02a70cb298d6344c94d83cbfd06a528624701444ff4d81a5e6a71fe91a2cc3123aa923b29861a24eff4447bc2e4a3ec79bfc45c066ab9)
(br 60
(k 6 12 0x629ae64a2ccb18b1f2173526e3ed72630ff9993515ac57d9a211f87b154e73123879f2315fe85a0c2958a3d6224d51d85b0c5b899344ca344c329cea47c8fc445bbfe6a30d4a43deaf3)
(k 7 11 0x24664c74a51e72514ac50c35ccd44085c9eb6b4768652c5b94a9ba985cbd64629c52b44469365bc95e70f1233cd1a7c88b0a69b1369ac6ea64d452b158626d352de3aff1923fc3ba963a9a852c6c87bfc555167bae64b0b)))
(br 150
(k 7 12 0x54d6b0ee458d62c4a7233cc29b0c7f96224af317323808ef12b2b9870d3fc61ae623550ff888ff8090243482cdd6243480a4705163115c98c4193e4459210258c150d193112a691c051658d230c75387ca429cef88853bce1ad10a18e8d10a73a865adccaf98792311a34bfc50a8268be46594e3466ef38688330c631727f172b70c63eca73a96f3511d398c64191d91bbe2279)
(k 7 10 0x79a3af70ef2b96232464ae429ca63ba064b0b11b989a22c63aff0b99a8a526ab992c047f9724087d30c7f9732524655b18308831ad62b94583baa6292b94594cf330e370514a3cca512929a9d02125506c68314ef38088da9c5ca2c41b0d6229452a6af326e41bfda30d)))))))))
(br 100
(br 102
(br 77
(br 125
(k 7 10 0x1831d444e7450889c5012468b43a2f1b0732468b8bae49a93542891a2e73a888b9cc859fa36475110be5bc8c91c5d16c714548d1790846a5e5468317928830f60f63bdbe5f2516e6387b5086528f2530d16221bc7b03dc3cee63d0c898a29864a4852ab73be3a9d)
(br 128
(k 7 10 0x12d14b1b085969f4858855564e2563e4bd27236d714b1fa08486169386f25e373d0f38fa372d12e5b98f23a7a2c43c87a473f94842cfc5ba2d7249c97c7c18c614767f2363830bf44bbcc2b92f0b1ae9f9df232824fcef91c763725)
(br 126
(k 7 11 0x242a0a4628a63d052330cfc1841cd8e9991d44c1226929254094347d259492910242985730b18e0c32594825d165348e4218491b1c4cae6a208192ca583171733297325e4a214891d6aa29f253be471b)
(br 124
(k 6 8 0x5cc3d1346c0e7458d9f48d8d753e4e8f8afd0cf51733d85a2c5151d89842ae41868a9d88ccc96a7a46d1d4a92b3bcc727ab9aa9eb17)
(k 7 10 0x264206a69fa3615d3b252364e91b2e41968a1864a9da0c443a8c24ea7a2e66a57d41264aacd4afcf6422e51b097a0a1e43ea69d9289d46c1ae5bca582305512a2610c3454e92325e372577c2ca898213345cc351948a2983252e61e27e14731a9a04a8ae4a9a7e4fd4b4ce2f298582e4c7508fb510b93f89526546264e73f0c7308b991a2e22f5)))))
(br 80
(k 7 11 0x24e46bfcfb42c1f6a59ec04194715281ee26f742cfba2c448988f98e8b808a1a0d177f88fa2d17859012167fccc9945dde50cef7dc74638838084ad468d7f9f618f1123a31d070112e51bfc918c65dbee86202475fe8335e4e25d1327a830ce4e9167708b4bb5e1611b8ec0423a835dbfc1dd764bc2ddf2515189a2e858a8954f70839fa2f0b9488b28c25ea2b908321c8b388fe20e5e4fb1e22f5)
(br 92
(k 6 9 0x14c773d47a88a4ac773d65e931117d9ae8b042d415b9864a1f27da4c971ae1de267dade421323ba5c93a4c29e929edf6b788a741de938b9163e47ba1711095a0e4b013e8fd3d5329f)
(br 107
(k 6 10 0x4593a930f53984abe44dd170b4eadc91a2624a7d8580cb0144a2c7d085bd4e699948f91070b4e91340495125809f6369f)
(k 7 11 0xff1470b045ade2e2de1e3fc639ff1141cac404ff04194d2f0b5290145c994f846bfc4ba6f0b1ff17202235fe264f585a0d471f097529172653e0ee9d5b8a8982f51ea9945d4713027662a889f60c96167c84fc9602ef077a6abb5289324288a2c92a3a1a4892064228a7988a756efb)))))
(br 96
(br 125
(br 77
(k 7 13 0x10a16ba2c4ca2a871d3981eede87c9489c151d4e89d3fece3fd0513b1dab9dc4c60a3fd1b1cc9d929de24b1b275297ec5c22c28a6592a0a619494348d337f9054748ea0a475459298443cee4950540aed3ab72961eb1d414a29faa588350d33aec94c223a80ab4e628f135b4ef2bea1c744a5319f91348e8a99c150ac7)
(k 6 9 0x2bc8d98e9f12a18e1a6a29f2be4a8d1054fbbc02c9dce6935288da534712641c5d3e1069f1014dce69356bf4274414be3ba4d42b7))
(br 139
(br 77
(k 7 12 0x15348e4a16f3354e3aff12a2563a23a0ca7334a764af9089a46654766a0e3292b28e98481065ac9138ea243983b8ae611be9693a764a12392ca439a4a9d52bf41fea59289598863a844958e85092d4eb2813091b266ff44837a271d2b2a8c9439a4f314e8ef24a1cc8565c6c42b1c24cde0de653990a9d9ec1498a4a9e9fa16c939fa8352d8ef5)
(k 7 10 0x779ae9f0b71cdae8b09d959352dcfd9b85b9fb3713a778982dd3b050954ebe456bf5ae9308d5692aa315e20b350c2fd2a230c2d4609f52bf65224e859df0513efd4e8a8c14fd63a0c3f54a49cfd4e8a546c1dc30a0dfa9d4f93512b7f865829eb27129a79ea194f541bf546cb))
(br 146
(br 77
(br 127
(k 6 9 0x46d3308fa8d0e3ba4e6f10b399332d87349cdf731464e43198431a16870f292293573b822984bb0ef22ce56e4758f23)
(k 7 11 0x48c4ebe431c8d204c22468e9853a5cd238dbf4918186971f48d8e3e51d48e37011eb0f15e48d0f0df274e89cc4c4fc8d0f9489cd1c4e61e91b5c474df278d91b15130c4c4fa3b2363c1418d3a8daa6276261034522d53094ccd4539bbd6e51410a6310b5387a471b102398c32907b20cc239a75af0b))
(k 7 10 0x10543c5293e51c7c49e0a4de16831471314a5b93eef10fa190542d06404ff42e3e10ea30ee5ba74c789889adc8322641aeddea104992a9d5b893578419853ed71de1ddfa0ff3faed4249cef3f54a49c851fa2263647477c153a614f9053fc8d0ff46d0c82cd4829ff273f546cb))
(br 153
(k 7 11 0x16e778fd23e1bd2b1d4dbfc8e9fa7a857d364ec75f3131de15e8b6b91312a899deb70e63faa657d1677b5d370b018ea1309173741837a84b7778ef294a16588518ea7c9c20e86958b721cb39dd1b1df2931e26611bd3705)
(k 7 12 0x26c6b9964d9eb0f136529f21370b44dea12a14a579371342e6b013d69e7d0f58789b1fa4ddead7858fd1273f6370105bc8d366bc2c24ecb15337b5e3606393a6c93b2e4705a784289b4a93726ac78f885256370109ba563aff26e49e5653c9bb2c2bcde9bb5e3705094c7d069b88e8fd294630e68a94a0d376bc2eba8b)))))
(br 126
(br 104
(k 7 12 0x18a3ad1626475fe03acd4e6ef35c3aa6e36ad2ec5d92612717408850c5359129710a204894ba6e3610a8326dfeaf1f23de4640842ab48eb2c919f215e1656c7ad44650aa4295c818ba0e6e47ccb18a9b8da8c4d9458984db162e156421371b0a330c5c4ba8245eb24106148e27459287d9ae56d967787349c778ef418eebba29940d44193620e974930c940c33710e9b51b163a9d)
(br 128
(br 142
(k 6 9 0x28ccac508b57a24ad132294c5459f64fe4b290a3264a5628af4495a12e939ae8b27f254dc6c194554c8fb22c8d95f25428850732aa655ac7)
(k 7 11 0x2158aaf10a25cc2b915e45a9452d36a31126293625c9b5c9413ed4b1b0976591f4d863ab48d93526a552158e9b06127e6a428459ad2eb94c842a6c9f136bb7d8a8ae44fb1c778974dc6e4b231726b91b2bd3625255242a8a9457ae532294b910a2e52ed724e29f2329f53173434ba6d170b))
(br 144
(br 86
(k 6 10 0x46c9aae42e4a53152e02deca6591c4d8e99025ca6c78981f36b48d069717257a4c47cd61d4c518506a39bc5c23ac54288510717137b2c758efb)
(br 77
(k 6 9 0x5ca9e9748c22d2e6bc2c1729762917a5c7c8d8b946e6618f234c8638974e94e2f131174e84bc6c8ba74d2082a5a754a29625c829d10aa58854b84b94d3a615cc948fa5e14ca9cbe2efb)
(k 7 10 0x2948b81862e9d6b9944e94a0c29d32ae414d0645d962bdf6c514657865a5d4a0994b9ac2153a44cfb57852c4d2e5309d4588da752631d3e4a55e655cd3c8b82962e9d658cb12ea512eaf6286294b1709749a4625e161269d14a972be274f5c9dc6b839c4c4758a92b2cbb4e91319689a4a694f87da271d08342b5d5e35c5db2d4a89)))
(br 64
(k 7 12 0x45ce408b99d0d1f4d8b924682a6e9e265ea7dca448c494d8771f634a6d3b2522626e1632c9b26e91c14419370b459297d8af25c2490a30a6c62a7465a8e2f6115a4d84fd3b2528a9b8992b58f653de26494410af26d8a5518a28e4a6912e5792951bd62e12e51c4c57b5c7a917899451a4f592a6e1741)
(br 160
(k 7 12 0x94a3662abc2162645c9ba9f1b65a8c35c51c5e522bc7da9f176387da16369b08db2d3e10642c4c194f58ba36cb5188322641b5c8d89fa24778e83b907253162ecb4e85192f1327e5b4f58bca4a88b79f83aade2ec713f34a8a9193f8e9131ae9392f25858c51263aa3a34947258ba7489a4a48c4ba474f51c6d3645c2ac4d2d09715d06a30d744c9a8eaef4bc6c476262269b26e838bb1d5a61)
(k 7 11 0x1172268b9dd3acb3143152951434a8a5dc953a2368bb2d3e8918e0caa34682eccb45113a2955324cd1707d9968b2925e42e8a34c953a9b039a46659a89b1964a4b88bb1485ca43d90625cee42d174dc953ab90b920a9acce26267358d93546c9aae62e13515d07375184be27354144d90525f3541c5d8ead1ea1ea1132acd572614d97626c8323e899378bce4bb5781ea8d8bb2c48d0e8ba6d4671))))))
(br 78
(br 130
(br 168
(k 6 10 0x5926c951de13677cbd4a891453282a995065151228b550fb4cc99c9e8a654953644c26cd325629840654dccc4bd76fba290b2a8ef44c7d9973d1764dc94d2a1)
(k 7 11 0x35d378588332e4ea14441e70b6b8429e7276581cd2f1b21688c9c20a93234dd3c98844cc29b888779bc77aec32f0288c9c24c7b1de8732985433314240841206d220492308a1021e2691d1d3d97c45de20450891cbd02bb03be5f11329856efb22e1753d0c2938618bd85422273324f2524f179885bc4c8bb2c45e5e9b3be232d))
(br 150
(br 127
(k 6 8 0xb71cc8ba3e24e953165683176ef1769888d2de42888c522d178eb2c88aba3bc77c744ac4666554c5222958b8bb153a2985311e69990fa9c8499c464a9b)
(k 7 10 0x4fc4dd4c2dd962dcee25cb74dc84a2a4a24e9b3dc4432c65b1642315a228462c84d1898346aa4ab2c13f4568bbe22f70d728a5ca6e8226c4da55a214f4f68a4a895a9eadc9e4a9b0a1c9d1b68bbe2214226da2951532236b4d9de49cef68c962ef9))
(br 142
(br 144
(k 6 9 0x4dc89ccc44d8b170c5899ae44d1721596f7083107333465616f2b26e8b09ba9c5cd165bfc6590a21e97d9cc745d3613652d9665176955b8851065b9858afb)
(k 7 11 0x314fb42c2dcef328ef449251137c9f63edde651f67787dd549fc94c2894d92508977936fb4ac444dd13a0889bdc4193677bfd0b9981ed36611277fa161bdde659287b176ef0bb3b832984f6b77da843162626e1e0c2c50e65dbbdf649c41b145dbbc48e4e43b2c30a6dfed1))
(br 146
(br 144
(k 7 12 0x9b0b7658974d973410ee1fc1967a4f4eeb7658971dc1856e4babc2f897a5ece8f8bb3b95d370f24e5c8d72969b8b9270d297136b287726edb4b89be48fa222dc9b8bbec8da66958a9a6c83658b728c51de6cb8787320ccb9b899a6c5daddf6ff10625e2652d0f23ea7c9c87add170922e887974aaa8269298692e462d14c2974d852a6daf0b)
(br 168
(k 7 11 0x1dc2b8be3ba7e9b2843b936d113652973110c21864609b5c9862e176ef2e622fb03b8d1185370f06f4dc6ea64c4b94684b976a134bfc1a44bae5422248304192eefa2a6cb9308af2ec9b1d43b93641a95a30b)
(k 7 10 0x32c31c9749ea67ca6c91a5e6296e4bdde29231682617cc4c14226da3537f9410cb9398a18536d179c3c18497be47cd0d3620c79b2c7ca6e4e104650ae9dd961ec32be536615b841a46891241ed42448fb48d361cc8726c4141985df111363be223bd02136bb22d4204ba46ef4dc442e64ba6c837cd04c30b)))
(k 4 9 0x1171177c84d90665c5c4db45fe26e161cdf721)))))
(br 144
(br 66
(br 98
(k 6 8 0x26c41bfc3e4c2b9113358b9418b94049ba2efb49947172809fe9745d36af11b92a2e265258088b9a26b22ecb7b88ec5ca7a564dc95fea3)
(br 77
(k 7 10 0x5cb1c41c9c7f90c28dfe638fb20230a5d728b28e1729785c6c516163feda185015cabc2e6821729785891a2e0245c8fa2ec77dcd499a2e22ecb7fa0222ec77dc748d9177c86b92363a2c79a5f258089929f3322e45e9e8fdb5ff2d)
(k 7 11 0x689f6ad2e435ccb87925808b92b4d146d0c2259626e92be432e3aff24b0141c9c46cc72e6821125689f2bc51954a568c4dee23a5794a56cdcc72e6020ad63a7caf7dcd42e52e5190615a45d06a32bc5ca5e262e425d7241abdaf0b)))
(br 54
(k 6 9 0x3fcb914242cb75788332d471d1295095a3a88b264d13eccb45032dfe8393a16a528215b1332dee44c4bb5c4bae61615a990298ef4f4bae6022edf73512620ca2ab4a54b8ff2b485a9546c5)
(k 7 11 0xad1a227d122dc9f28d5a65294899ae3fe568b9a22edf695068a5d5a3a851d2c68a5cbb4acb4a08298bb4c84ca95962655a09551955a3137b9170bb4aa64d147e1616ec716ebb7dcd4659f220dfe1f69322641a5d5e0e66b32cf90cb8bbfd46c5)))
(br 150
(br 66
(br 128
(k 7 10 0x9703e9263663a7c20d135c89aae5ae20c95a4d8aaf083628628d2534a95aa304ac92af8d9fe63857c6c9895eff0af3eb1c638af30ae64a172614c828e4f2924e6bc6cff15348d2e93ae4a9a8647d0691b1d169b)
(k 7 10 0x19677a271b1f2b904da8ce6638af18a31596a3125a9a3a9ca6dff311fe2b48ba629b82a045c8f33de262e5ae23661236f318e5cbe450d3d2bf337cbfd362b44a4ae39a7ddf1107762877ca4899df1b8890f45c3bd3644c6df2d1))
(k 7 11 0x44d8b41344ff0ff0ef196a38db452af91a25c95a226ad0ad89996f39a84bab4ea07fcad2e5d9fc9595a68c9c7f98eb70d14b976ef4ac4413e934b851b2d160833bd2ead99897126af1de9f12a56a8e2f05))
(k 7 13 0xee2bd1b4d82bc97a0c6cc745df215eb91465788146caf4dd045195f31858a326c4fd1b2bd37317f91b2942be36f910252c2c50d0b57bfda3250ef1ccc715e266631c53651bfe620c589bde831d065a8cad24a4f62e1a4b945a6d0222f3d0af7fa266305)))))))
(br 125
(br 84
(br 142
(br 80
(br 106
(k 6 8 0x2464492c4990e458499c53a2b46544d7421c9e89a8b3889d1351209a8911649c8ca3a7cf218c358be299e4439264dc4ceb45)
(k 7 10 0x425210c1425fe1bc7b4e89b21d8e42484a74ea18e9ba375d424cb250c7044cdc44d1c964fc6eba3fc14cc2c7276130520a2a89322c48e6e77a5cb73289b22c4bb0c2dd0e4b98c1dca78d9095b996937f87b18c2dcf64585f246774992c1dd26bb09b14e4625d96754e84d9f45696e29a2429a1d8f45))
(br 77
(k 7 13 0x1d4891e925514a50a6a29d68282877bdce71b28a60a0aff0f738871a288960a7429d570ef99bdee21d68ad515a294779bc2750f232986d224752b4c6275113da5c918c61de36a18f61aa8dbdc4ea5c9aa2291b1ca608dd1e2677d044e92e2758f114868a2025b080c6cee524d57b9c4a4a0321246589251df5588a765e65)
(br 86
(k 7 11 0x9f1377b96e3ba4c0a275398c54c86ab0c21e36216424d511a29cd3e791012991148462d85353dc82c24a0a6a1d5fa4468a1547fb14751ff45909e4e61944867a809b48923684909a29d5269711b7e8af424c724616c39cdd271ba087fc251b808730a725e6e97c8c3dcaf328738da4c63adc35bfe4227c39a4d828d)
(br 101
(k 7 11 0x1aa77039b054e891057f88d9827ba24e60e2f76aa4c514e23dcb7448d53ba2c3a8d63e8750a249932730ead506149a74ee1263a9cc368ead5275129707d182909dc738d8c17f889182774ea344e9173dcb72421c68a774984e9dd3e1dc1e8eab727d16144849fb5b1df452364ec45010ee44c852e65)
(k 7 11 0xaf22c39a3610e514ef1b3891721c8d9de420ee6580a4c448ea5886b0c31ce42809dd321ac809dcf60d54393a4b11251112b1113210fb0129a5c31cd546d863552650c388f31b399111c68a24c8d98e796089327c48545a18d55b8750929326e8b8dc8c1e636733b87b1aa3d84b26e554799a96e36c311a7f9aa930798d905144484a275a2846cea79609cd12a7)))))
(br 130
(br 128
(k 6 10 0x25f132a3230859e93f2869f8b9a3c9444cc33e97337ae84bd2e6d2340e29b9795421c7331e7e1bcc79bab610e9b979f6a31b)
(br 86
(k 6 10 0x8dcf531097a6f1746e8244e62fd25e958b7989112de6a46e7b0924648daa45d239b93510ea726a4d527378dd442dc4b96e1cd0f2f898894f4a114e9bd463624ca714e63a7c1e5aa9721e4745)
(k 7 13 0x1731b18b0907721cb71729784cbc494ee63b044268e9f8137453d997479894595a2e4fd4528acb9188486352a744468a84b541c4889953ab9978a70cb4bcbca4a6aa892b9ec5c4d8973b84f25d2629ce7478da7c275373b8d521c40b1d3617cc713a9b9dd42bb)))
(br 146
(br 80
(k 7 11 0x26d735109d4fe222249b89d14a89fe88c24a292f84cac2dc9b31a2625f511b5270f22e91822dee9b5c9456a91b0c646e469b63a7c7f8879189f0c642586970ff66a4c5c9f27fa469b36c043dc7fa46c74d84e9dd26bb)
(br 70
(k 5 9 0x2128dc06464f9dc498f6891124049f208facb0ea4f8f98086b0af2fcbc90aa28094e56b9)
(br 50
(k 7 14 0xf6459270f04ec45173da7c2deb62bca7010b727caf10129a5e5f2b1265452e25c44ea293879761865b51c2762290a5c276a290983174f84b9f31b3fc5b92eb980b2c5058230451cffa18f61e0a6a282df114e9aa7725e5f494ccea304a9cbe02504ff4bcd518ef95d92324651e234522e28f1b91b045c9096acbd3e9b)
(k 7 10 0x7ca2254e470143c355365ccac3553626e56112ff1ecd5879446a8b995880b1c9d355121163dae488a748b85dd4622d54dd5443951515263f48dd153618317959115d87cc6e0245e1f412021aa9b31877225864c49f0c53b873449370f0b952caca235488a74909732b2024e8d53aa6c6393a335aa89aa85c8fa44a7c8dc045ca2e1b5ab0f09b7e8894ac9ba29d68297))))
(br 154
(br 128
(k 5 8 0xb99fbf446c849b8ca4dc29ae51a11a32cdc4bae65f094449091aff)
(k 7 11 0x3dc32d3f3f13756c6c4f91346c39cdcb956c5c11aff53861d8c97987318b87b0ea2de628d89893234975c91b15b63973174f8cb5dc849b89f15ab78989592156c6dfe4bc65d3c4c481b8ab46589b9965ebb2ae4dcb997cae470916214f1b31cb93d8a525eb995839c6cc704d84b54b922628f1b65972654f838b543bb2d7625c399aa870ca12e1953f518d98e6ac4c0f67330cf2a72e55b11))
(k 7 12 0x14e1953675a3c4c6ac3c87c8498a56979319189fa5723a08b921ec5282ad3cc241953f4d84ea6e1e21ea121e4f996509dc48dde9f93e5da6c9fa1e4c443cbd234f8795d8bb99a243693f99ab5ab1106594ed587887bfc24e1f1790850536539ff1b80a1250545077d164627c876183c97745256cda492b99b56233d18a3167e15a4fcfe8a4cd4513e80bbe6215a4beab659085cab62efd)))))
(br 102
(br 77
(br 128
(k 6 9 0xb712a609410e260c754a474a525d431b05bc748ec8d124091d4a822c8d1d50b1c3e52f0977ca4641a565a4fc9fc8e4ab9)
(br 142
(k 6 11 0x22d1b0831968a6113b3121e8bc844851246cc730a646aa361551e9bc8b9ee24d2321f535156e6516e8d4e9c42ec77c953a48d8e6aa848d8a3d0c46add3ac1)
(k 7 11 0x2e52e4ec4489896d447acc5218b8a52e41953a5a4d5409515cd1e2275246485f21514ba74c70812e4ea308f93552f1ed3b4788a0c5b9aa354fd9785bc85f24fcf71cc51525978e250a740e29da29f2c70496d24fd2b96a7502d588aec486a62822de423d54538841cb5829d2e5f212fa1bdc7327b1b2e40ef2f25f45a1a76230f)))
(br 83
(k 7 12 0x13b1d1ff0121e3fe023bcfd41974a1833a371d7e88dc7501779cc2949d41841c8d1a43c3bca238c745bc44f2508ef2dd833d25a7e9063e48d2de1e2a69f9df1b1fac725af925a2dcef92bfe0209e6f1e445a363ccd431cce254f24ea343c8711852145e361cc8348d8efd28a968ff3c86728a831ed3a2c279071a2a4e36ef11649ade3a89226889062de1ef5)
(k 7 11 0x8ebbc1e5261943299c889e576202fd459214052ea50f2445014588ea2d320bb29a048e9166f11d3e66243c438eebb9088b8899498a3a14c49cac77889e53ab71111de9325c1ee224465624e1eb74eae480892c0516246c75d88ea2c48501474ce9346825e025dc943551b19c9d4984e9dc3398e835d86aa4c4ca0c7b4bc75dea1)))
(br 96
(br 93
(k 7 11 0xf543c3993b1d13e4982c66e952949091d416ce9d41bf444e0a44d3eef12948c44d0fa3d0c82a3b571022266594882975232842e94a919953b2f3b94547489ca5ee9b01131d2f882a3a774ea852625482a4a8e92a9d1fe7d0ef3791318cca890899964a82a0536b7)
(br 66
(k 7 10 0x30d2aaf1478ea0a9f083475054490f9ea9c32d3e20c40a4d5a8d0919271b31d3e56880ab450e469f32845cca2bca453a748ba0a494a1be68e50e46c741a6c48c638af2d5688dbe491c0431c9d4a507252aa5692d80c154e2274515c31c6c41a7414f2d516462532d20b45a39cd3eef)
(br 57
(k 7 12 0x20a7756a4c4150645d1d090c8e02485178ea248e93b30d2333a0c2b48e9d636797e8950754968e8090182a25dea7106414654a8475293ca5497a0dfa106957786509382ab431e628ea551a9f14e0933dc494e3478da353e12a4f5de8d569051f47ba54a515a529ee63994a385753f297ba36024cc89a2f6b14759c97dbd573b94e63c8d069b)
(br 165
(br 48
(k 6 8 0x2bc3d88961a9c23ac761a7c27477a254e31d3e831fe284d14e8ad275fa03ba763aa15ba4c23ab716e409ee2643c94c4c5b9ff1d3189d4992914e4762e9d22e8eb1d069b)
(k 7 10 0x9f14e5782fa84a75b9ec1e4495de8953947294c74fb0c0b7298988294b293fcc73690f4753a9b0af0af8ba6ca794829e529b4e9433bc4fbf482a2e9b63a0c538892353e20482a268bb1d0620c2b5013188bb1d066d4d8a12b49b2dc56a05264f))
(br 174
(k 7 11 0x94a54fd3d45b95e4d87fa6c7fa4e021de7ec5d0620c4ea4d3f251361474dc6e024b5294ad4724d3e14e5798f1324a96c5d070528e7f9051fe63a551a29c9f24dfa1066f09f9292a4ea4c99a86ff4d8952344989663a856f1d1425388d4991b50d36116a115e45a547fa4c44e523e4a3c742268f058d9fe9b808a71029b24d5a18e9b116652353e09b27e526522e82a045791d4a63e8989ba76fd8bb1d064f)
(k 7 10 0x5bc242363620e523bcb7988ef20cada2c142254e4f831d3f51468935b841a9c9f7792343c274ca5911a49a7c426468ba0d37250d14689d42451d07454d88b2469b28a4ea4d6f1d0932248e9e44ea0d4e30c9318e834f856a0241c8c1028392c5c468834ec7536fd))))))
(br 78
(br 93
(br 77
(k 7 11 0x4cc8895182c8ca981c52aa2c450f31819486771bc969ee5f91d0c3890e2b83b8ae713282e9dd420778dcba3450a634bcbc18c95a5e937b831a244ccc6832058e50c2cf253be6643e866306f4491341503534b94c26321474ca0713298c89913779bd1220a88a42445de6313377a26531bd020be3bcde8924a82a045152f499dd42b7)
(k 7 11 0xe63ca7c31a468314296925848a102ba0c9397cb62214ca2c4440a22cb0ee658cea182831d1c2848931a5c9ba668894a514cb25b434ccc68303392b2d689421c4a165a4e3aef12f0ee4bb2c65c2646242650cacb246a3b463a25477a260afd0484f26325d121e4ee4c52105340a5c498ee794a84251d3494c44d0544509474ee414f54251d2fa4d42b7))
(br 75
(br 65
(k 7 12 0x571a263063a18639797421e4622699a47511054750f486cf433194c589428892143c87db5027b2461f3471f2ff48ea24b50243d173fc7b4bc499fef9476424851d425a2c5050c743090250c141849eb465e91c468a45c4fc8c95a5f111431d9692f2671d84bbc27c84ac64644d2382923163478b8a524c90c8e3afd)
(br 73
(k 5 6 0x3bc295ded113268b143161e4fae443d1d299dea1)
(br 57
(k 6 9 0x26c5c8ef4aa7c7e9de1df111fb478987ba18b129458bfea63445318a53a66471d1724bd432867b0b9a994d361f28ed0c9090268d4d8b0f)
(k 7 11 0x1fa9f23a3a8ee7793e7b12362909213234d8f60c5258d3230b7a988d1a646cb16e7b0de1be469b8e82dcf64dd0e1e5312a5c953878a12563a16240a5477a844453eb93d88eac44863b132224963616f052e6128786f2dc858e964444f94bc90c76264242c6471d7791d4a9d53663))))
(br 57
(k 7 12 0x19ce2c53443161eb90de04c6a35791c5c55c7791d1d060e23dac63a11ca1bdc571de1e9b077a263a102c587888a3b431de3bc87d0e7651646674190528e51d178ebf42a73d3d61e51d1b8eb141c4a2c463aef3ca9c29cf241841b451a0ee474ca41a54389eaa70834768a4752ad17e8889940e288cf4f2a70cab928a7e94520c9596a1212b2d5151b8eb45de9f)
(br 66
(k 7 15 0xc50d12271177a7c22626a711a48c918fda398d3ecb18a475fa3fc4fc8d1a8b23a27d9624a3be8b2b5c8299e47e994d14aa4c4092f2c9213a85932a6c68871908b13452127a4750514e4fc468a71a19173fd23445470c251e87250c3051113da248e857a29c4d14d88ea1341172264712ac84949f2d1628414f9989a226cc7112a788d1429e2258c25de50529129a3c5cb0917a0963050c238a4258c75fa83)
(br 48
(br 174
(k 7 12 0x5ba2c9b15e0871dd42630c632caf3bc4d6e0f6439163d52531d0c49653134dc3c29c1ee875094318d1344adcf62dd1618c5b965371d27c284b93383badc4be4a7aa6e1e26cd10d11ddde1dd6e25a863a2353e9324a6a947445ea8291d49492a12d5213054684851d7aa9c7fa0a3463aaf628638ce8714e5577844505a18871dc57979742b90e53252298af978a710f47a288111311639ed3683)
(br 165
(k 7 10 0x9f13e32c5f1dc895b88e93f13539ec2dc3a9ee264bc509ecb731a6c19d961729f7e85c91c3d63a256565f12a509dd6e25e4451d5b9d536931fa224f5538b931d3e5150523482902c557843e861dc579797497a8a22345639ed3683)
(br 65
(k 7 9 0x3d426e8e77c947ac1445c8bcbd36445174bdea50c9b3163b210a63d41ee8f254d90551d8a475df090d59892b829414bca39ed1d4d923495214758a4144fc44298f71d77d148992f49523828a0d55638b84fd1c29c8e3afd)
(k 6 10 0x2254e43d335b93e7b0de29d1a6291d5ba2c89897a346f2c91148cfd0be99a264454191c94898532de471d3aa6c1366f1dcb21174d9de7e97c7712513721878a184a2226e3ab73a85f1dd3e93))))
(k 6 10 0xc69f113445de3155e1c4a12048918af55388ec4c635b9ec8e88eadc87a3a7b89840a227b2dcc69b0a898af553882d448d11d68b155e50d2f1c4539514862e639ed3683))))))
(br 126
(br 93
(k 7 11 0x29441a666a5542496a12265ee339cc7ba5a4b52180856a8258cdc5692f4dd4e128112e5c545202694d89f25c834ab1c96ca426c91a0ce64a42549357857a254a254932655b3732895136990de919235ba258f1d0e64dcc7588a3a5e2b66f131099789758c8d0305)
(br 75
(br 142
(br 99
(k 6 8 0xa5a8654e6eb115a2b532448ad2248da55633513e44a62226021127558d1c96a36202ad11220d5ab1abc8c26e46b7)
(k 7 11 0x891238f875a3b444994a2255e0c27956822d26af68899294689121252ab10c248ca53c861262a09234d5a2793a8a9c24f7282689e492ad39cdc52849808a7309624cd535bca42a7014489f308a4cbc449a337458c31a21e461569cc0c6ad3c994ea28a28843d4e021275b50e42890ea4a9411264fd8512d126aa3a8618d239bac4931b))
(br 128
(k 6 9 0x96b0ca995343a431b097a1e3629b2f4de1226f1b778614243093784d5c84839a3573519a92f2cb3708113242902b99795534d3e4323)
(br 86
(k 7 12 0x13126f2d282a8a6b1b26e20c9b972939685ca4c31d37a8c4e6a14a5bc4c5ca4e4317153989711732f13753eca6913753e3663946422365ccb5354c42aaa88d33713234d3ecb2105589a5a84826a8d398d3378dd04c2424a2a1273095a88733ac6da226b512829ac245ccb44393539c6d6323)
(k 6 8 0x544b1247051626389aac573171095888bcb418573514264a28268963173ad1c309621871b658419326116290bd57246da29f))))
(br 99
(k 7 11 0xc311a4d906550894f889205366d0c311283538ad2253e20d3610661a9c619069f3cd2c30c834c846b0c5691a44a0d4e30c834f91d22e8ecd52923aa2c8d3620c9f4598448d5a24640ab5360f633a2448cce830f67953832ae44ca6c91ab41851a19cca3ca553e7311641858a0d5e5691d4041e4e62bcaa9a506891864188391ab54e10689106ad4f8712025d2045691b4fa3a55d3f13e6580c8d3685)
(k 6 10 0x938e92512186499251b1b0e22029b20c1a2498e91f4ed3780a4d126510627d012b51ab9202811724a53e28290c5d5a1c4b111661a52571264dca226ce2658e89346c3292641ca60285))))
(br 132
(br 93
(k 7 11 0x7d97a7c1e4815293ecb06aa5e5ead1fe6391f29849666918871de2621c29a5ea68110ad597a6c29847e3aad18e20dfea13382863b3765825d03451264bcde5eef1361f418d1348d36810ff829ea6aa252e0d29724c4bb1c4ad3754e5e8150852a1c89aa61acad31a5c3fd4293354f2b7)
(br 75
(br 119
(k 6 9 0x11f46c5155b2f1272b26a9691b8089395bfc25ead89850c96570512b4dd062ae95bfd3746d262c4a10a17fb466634422536630d1285fe294d10aaa132a4c4de0214b37689cea71d)
(br 98
(br 151
(k 6 9 0x226ad0c6899862c64626491899a9ab489a46a9ac4e73713548d624ae6e90c6c569a209b3a98c7320d62d521e30d2395842cd602b9)
(k 7 11 0x89ab4c258d1d2b0d12c6564ae8e46d2d48490a0325a9846c052146e6aff0c25291221c9aaa65bcdc1d4b77fa1e1ecb79bc84f255c39c6c7fa3653137aba36635894921e830f73768c74a88b1a49019a9411626d26a8e9e4525357f98e495723db888eccca3cb47ad0535298959864ae826123b213468b23))
(br 91
(k 6 10 0xb93dab51d09b284898e95a80c8c40536202811e57263101658ad7f9aa4052b2029595a611e572932022b5015c98f13)
(br 154
(k 7 10 0x28ec344c4bd3eb9080c8ce62e52646d2f89ab43553e0e73744d5ad109f3b8a54180d66d97a7c97a6e7aa0d722e51b0eaff2366a9732f0c2345012c49234441984ea44d23a8cdd5a632aea791b2363dc4e8e08941d151b3544195a80ae65e9b)
(k 6 10 0xb93d492b550511f51d0653d474162651e661ff45a991d2c4469053d563711628094d459188120b1b3542b50131ae42b57280d4e5e25ea10f697bd456c14568d141b56a29b)))))
(k 7 10 0x44d532dcc523a8d1fe5c9366289b24d6e30c93126b7314f34b1fe2367fa9cf74d89b2e56e22641a6d8a6111d829012b4b99a86520d361e449bfd8a85046b0c18d6b8fa0d13368831ecc523a92bbc45adca29fe516464ce3a9b13e41626235862343d8cf6344d075d3081d51215a3ca658aa71232b51a9f0ad9984d68f6b8995791a6ce6c7)))
(br 144
(br 66
(br 98
(k 6 8 0x8340441a5c4f61e2469aa6e02246c78ea9c5051d3e52ead2023fd35569293fcaa43c61bfe8a43c4d52701256835c87944c224ca930938dbfe3aaf)
(br 154
(k 7 11 0x409728d1729b2268b8ca8d8632369b63a7c22e9f94a367f8a726cad2629f6387fa2e97a6c3aab573552362b4af9b91b32dfe2b49b98c31a269b63c747f8812e52e4749f1ed8f012024f8895289498e9f388f74bd36bb)
(k 6 11 0x57a9463a7c88a3a43e7aa724a18e7fa9cad8ea344c88d4091128288ab50f4057220443d014bae65e48c5c92912ef7a2c46862a6ff4452f0b988d0e4a3dc7ba5f11236932948dbfe3a9b)))
(br 60
(k 7 11 0xad18a5bc741aca7498813fd8612652b15074b22e888b78e84754e4fb0c9a98a83a58ad26a9f39b1c254b94f87f9d55a2b4a72468ea5449a46f50cb2e53e2267f9cd5b35468499ac4a8b95694ccb5b852c5d2b22e7fab45696e7b8c30ca938b97f2a6a4ab71b2ddff1d037d4ce62951f41897a8b4b49c3d8a9715a13e50bd4a512a31d3e52cd4e214aa107789ab4298ee49a556ebb)
(k 7 12 0x1366508962a0c4193e8d0654489f468811fe8941d2c107253d45699536126ad5b98a3d49f469843d4b9568449eaa7468f90b9418a580cbc3dd42405027b286419352960253172ad4d889a6c0f65324e1e2263aa121eb9172ad5b85795a4a5ea8908d4be1e2960281087d0480a1f2d4086746ae58a970975689f294a13888159c57a5ca192997bdd3610f26f1d4499426b1d44bfc3489b52a056ebb)))
(br 60
(br 93
(k 6 8 0x11112aad2224a8ff4b9134444b98f055089522688ca53eef0445de89a5d5a23b31127114a86394c898658ea4d42b7)
(k 7 11 0x20d4eef31412b113154e4f9cc2b462c75115393f4b18a18ac32563163a9311249a0e96af16e77849bbcb78b94312a65ade1e0ef50cac5c91a77a7c89906544f939ab60a0eaef26a48dde5bab42deb6c51de2556f311063552614d6ea126a224d5778af62b463a2b45692a5c996b70ea2a9720fa9ea0ec65452923a56954569d495a692f43bbe2297))
(br 119
(k 5 8 0x20256a6c47662408892562220e02a72024054e3453e2e42e4c701444d156a5c31e224093ebb)
(k 7 11 0x22d2a4052b5ca5c2e52ead222808ad2547d589a29f1a25c95a1dcad5385cc04619aa3488a0225f015c9026891b0aeff2041ed2eb93082e4c3413448992a44e5f110a61ed2a97c066a31c40a5cb5a8f6307fc043fd4744c458e469144ba1e869b14e5786a98429c83578c320d2eb18e8a726c475623fd235ca5c126527fabe02c5))))))))))
(br 130
(br 96
(br 65
(br 99
(k 6 10 0x1353f52707b3ce4e1fc58cd4fd8b879a9c30ea293a84ad91cdc426464d8b111aad2529b9a87b3ce4f2b15a08e9348d3649d352d627d27517a9e649d4e4d4a3bf49b29c4c4bc7b48c534d833c8d4eef)
(br 78
(br 83
(k 6 9 0x99c5c89cfcb7a6e4b52948c55309254288948c9f93e5c4c62e0e29f3e626918f90e29f939314a53d496177d)
(k 7 11 0x779dc93cacf512642a6c92a5677c2493817e57270aeef5d85721c2bc9d373307715d3615d4625e93a7ed74fc5c45eaa28ede45ca33989b42889bbc9bc2d765324e9b9176b91724f2b2aaef518d73bd7645c9192587892cacef9392b8bd55366f0529facb8ba6e0ae9b13652b2d371365f9384fc9dae8b))
(br 134
(br 147
(k 6 9 0x15a50937331559caa3171251df334d9466f1466590b17d366ba2c52871428932a94544881294854d91d294a89a55a08151d6c20547137aa9c32d3e28aa8b2d4a2c26750889538398ce30d455ac3)
(k 7 13 0x28c9b2948513e9690a2870f247572473f51d3610eb128eaf24ca116751d573ba6e666128651d37959234ae4a4dcef999bc26cee28e6e6ba2c48dde4d5232bca2aa249ab4a128aa8a966ec31de5449b3bc77a7f1327ea2c2ce650c51d36155df1326f0b9c89fa4687a6c91bbc9ba7e2672948d25abc2d0aa7052d06669fa5a4fc2970273a884cd4734bbd0b5467317))
(br 155
(k 7 10 0x116a728c42e7265a9430d6242d17578bb30c8b528cb51994212ad29576216615791710b298c3255193f4d54e0e2a745a046195a116c352885c95090f54a95b175192711256bf44094b0b1e63cd865890108b93bccad85cd54e73)
(k 7 13 0x9b0df272570f09b29e4e8b0ef9184da2cc30f93be7a27f23a1a9e4e28e5328e3e64e9fa9e26730efa39239f93f13677a57571de9593747136d715e4d943333090f1ae58c8cde246771972716387a16d7459276188522622e17351434964685cfc408818993f2875785bbd4f29)))))
(br 80
(br 99
(k 5 7 0xc32dd1303baa52645a9c43bbc2467f5689322622c7fa7c8d3e9b)
(br 78
(k 7 9 0xa719622d4f272a41de261ec8b53853c9d971d256aa8a1a9ccb8e845a9c49b2e4e670a92dcee659274d87b22d4ef3089adcf6459234953614195d7c45d6f1d4989b22c506568b9169393b5c2f927494ef378cb3bc2132b5b9ded73d8256569b95589adc9b3bceebb)
(br 127
(k 6 9 0x8b1543ba6ca2a12871de5390e459171dc874d9a432cce1373956a345b871495014d939425176588953c7419d2619d162a4933b854a254ec3)
(br 50
(k 7 10 0x1af1b4dc379874b10e27c872589f21e461dea326cde267295b98426cee9b96ea907b28c5ba6cc21123fa6cde404919e6cb2a679b5d1621c295234f90ecb61c9c0db25425333f8a0ccc99987290d23dcdd12bb)
(k 7 11 0x4f95d49d0ecb28a27eba8b94f11e4e9b09fae94515552771161bc1c4df274db5c4f87799627d37511876193952494c30f63786f4d9513bccd760a791d14a2aa487a6ebb08729cb7878c31bc5b94a8ebce6e8bce48b94e1ec871bd8727196438f35393626e7f5dccc770d)))))
(br 55
(br 77
(br 107
(k 5 8 0x9cc3d2713a8b8f52764e7307318e3687d0c54e1e2762e9323693bcc1b49da984ec963a45d6323)
(br 93
(k 5 7 0x13323a87a4f2521ecb102809964d4b749e4b2b04ecce4eef)
(br 44
(k 6 11 0x12b43c87a4a51c92c059611245a1901a7851984a949e571b1474ad0f45ca59c873102a393855295530d0b13f8a92c48ea56a343bfc48d277983fd0e3a4945bd2c77a4aa926692c9e569d)
(k 7 10 0x56c919472b12b4349cd4e4a4368343051c364e50c2a4a592d4e1e28cae8632a4a592d0e36224ab873a3c94469634f9192b46d730e74307358c8c5f010819c95212aaf274a9a39234ad6e5390129d2b1018dd3e4ef3))))
(k 7 12 0x3fd8630e6aaf116b716e51bbc22c732ed3a1e68b24c49abd2ad704766e8b0aa8b8551ce6e9354861a4d4a51c87cdc8ec5c4de3a9551b2c9c891a1c953990a0f24cce69524aa195277a14639069e1522a58e931ae878d743ea69f9de8710a9d9e83d91d61a54879e69d24cee246b707328d2a49c9dea4ccf322e7e952cb24c4fe4a6b88522e45549175b93348dde7313f5490177b0d12a7))
(br 70
(br 77
(k 7 10 0x2dc63ab43fd6e3fc86a56b78788eb1d3e21e9348c9194daf2507325677a26615684761a930e7236b8309cd3f1716e247390ef438782bc9c8ea56a7adde629f234f8811e6b76ba2c18e9f35e4a103533fd257785693b5346c56b1e2709)
(k 6 10 0x61abc5195e45d3f133bc4dd86137498ef1703ba4e6e63c26261fec377ab4399165793e2bc9d039c5e6ead49b5c24d524ac9592343d273299d46093ca50d91b0c4ea4d3ecb))
(br 83
(br 135
(k 4 5 0x5296e5714649bfc5b95228e1681)
(k 7 13 0x28e9fc4c24d8e4fd394b51d39c5c7f98e948a31ccae368ff8ec9c439f31b12985879a062618f3d133499470d10313938f98dd7c4a61631e2e2173d8d89fa8e872248d98e938996c2046b93f298593d8b844a5273204c789d2c14a295fa549cc8db0ca3569131cc936b91d039c2e6b270a92953545c6de73707331c8221c9f18ec318e40a4c8ea621df339c9cece254618734fa4c56a1ea25b8c73cd1723))
(k 6 7 0x4d4b722f130c34fbbc28e2e4dc21e46ef61ab44f8af2a2954984a54a9545b5c619160cec322d4a22c45cae95519232371704753c778db0d3ecb))))))
(br 84
(br 101
(br 75
(k 7 13 0x3ccca8b12b799e487a26286570911b36842656533c8fa4590f4acf626288a02b922280c6cee4952b213131170f0f31b17d8c899861f6a22564faa71330e3648cc31123ba56f345891a7d0f3cc52cac59d2b8793f138496c8493d4c484a863a22649c6d6354489c261e08984cade73722224e124c4a18e83bd448b226a745c0b32b49a464ae27098788b1853e44d2724a99c3488a8a84cade69d)
(br 60
(k 7 11 0xa32dc3ba562a2932a2a38b92b28c27b419b89bd04ee93849232253d53c3c1f2774987708d3fcaca8aca8b5b92328b2753bcc95a4e1de95adc7799897a7a24e56b71129e8ef3784aec24e8298a8a1946aa3677a886195c30e8ad54486aa37514249192388d167a27b0929d3a9f)
(k 7 12 0x38a4c89246878b79591d43e2e4f4a8a4c256f343cbb49a266f090e62c53d4054643c53c053607f389125949c6c5161e45c545e7371ea2c29c8b263513b8552e453c6e0223a0fa531de728b0ef517987721a9bd445189b9bc7753c6c1dd2653a74b20fa538ef231724ea4d3e8d23645853a24476129324e4256e7f258b7116a77994524e8ba2d1b4253e0f69d13a9bc2576a1)))
(br 83
(br 162
(k 7 11 0x1129727a50512a11164993711639d0c49c4d1248c8dc4d3648d3f9ec3c2e88522424c9da793644c4cde2244cc63917378d8932264e91d3cf2f311b9a91327b2727b1b49879c9e221451191844a7b2727a44c8d429f07b449114f90e1b49891b49ea2889ed2ead)
(br 173
(k 6 12 0xff24a6f23693126b721222c934492c1e4e60819f8f253518794983c9cc934489fa124e89cd4c938d9bd370f24e8798643e8624e369f2261ce360f2734486f4dbcc151849ad1a102a31022e9ccf2ad)
(br 41
(k 7 13 0x48c468df251aa4eadc21439a24de1b5424b2a244851184814689993120672a8c4c99c5c40c8d1b3cab411b239f891cfc8ecde37012629c89ca6b138d8b191845ce491a27092a2285516387945c6e6ef32a646d517991d4fc79a1892cfc92d7462881b2a03390e64ed46270f)
(br 184
(k 7 10 0x39c2d1313f2310192c6c87a3a2de4653c9caa3378dcf487937798ff8e8812e4d5898813fc4693eb91169d919510e69d21e4fcf49bc063677102237013ccde9b09ca7f314de26545094fe4654636ad2168787ecc64e2dc50d12ff8e8519874311661947378d85f2245c9dc5c98ec328c9b918810813ba74d528c408811024ec6cd537a6e263d)
(k 6 9 0x4043d916f310f899e615187bcd1648d867723a7991661a24a086b1ee62ad1134050243c20547013ccde9b)))))
(br 77
(br 55
(k 7 11 0x48ca308698e821733914b5192d0c436a2257454351ba0a13131160fb5d1b414e82558d8af24651a2c92a822e6731b1ec041728086ad4501389deae28a356132b1254e9f244d256a9de8e11c80cad130a8c4cb9a29533547b4f93bcc4383dc36a216c58a0287162808871dc57a89c6364ad133fcb9356122c53a590ee50ca3438ef2764ebb)
(br 80
(k 7 11 0x1726a89f63cfc5c9aa8b23a929769d0a61dc95a5de6444934fc6c3687997733496b221caa0f64393f1b246c73fcfb5123a5c891b1cfa56c530db1d2e48ba9e8993e7d8d840bcc9f474b94591b4bc3bbccbb2ace43bd132ec88a469f3e917451234f9e645d1d495de13a7f98e5f494b912651bbe561032f15b4512f1b13e56b1e2709)
(k 7 11 0x4e94c8ba1c94b92361ec812984094c409ee131318e5187b22458a74a621c7b308ef21a8dc4d113e9644493a1ec815c89d1027d21e2c43093a7ba3c2626f31130f661848faad0a65785462252c6cfa53d1701)))
(br 119
(k 7 10 0x1e5464987927451c252f1d404212935b93f8093d274988f7094fae443879425261873f425120ab514fe02145619e5094f83fc9c61a26979dc499868907d30e8a1ed3a1473731cb71fe132b5da843e843b0e7e2dc97111544e651c5c3994523487519f491891d14a2a1e22c33c8978819e85bd05519bc5c0b64992f4597c4c27a8d40a2250cae12ad)
(br 137
(br 59
(k 6 9 0x4f926610c21bc6198a229d2bb0101ed2f4512f513e9518b95112e6184ab42752e4249f2b5261544098f0927576a1)
(br 47
(k 6 9 0x519094993e4244e8c784cad76a111a4985195f4521a63d44fa2bc9b98f518b863a7c1aa63db4c226e9340a3463a8612ad)
(k 7 10 0x4bbcc9f053a78579f6bb0102c9bd262ba84cac18e7da7c052ec527e93a6e11baea8a7d425120da7d15437d142a8a3cdcfb5d26f09958b931c5bbcc9fa7a845b84ba268a4bd27a894526b519b8af2dc971134512e63d469e216b28b798943390fb518b89712e8d8659b98f5128612ad)))
(k 7 12 0x186309033711630e6e5064a30c9322ce2c511b3e91b8e87d156725053314391a36c3a284e94148cc39bdee12a110f628b2a7b1b43eba31612272849378da4c4de36c33f90f44425d8b392ba21e9b8aa9330e7a48ecb09978972ca9ec6c61c8d0fa2ae4a7986a088b30cfe30e5e07f3ec6d1d116c52369f8c33fae6bb01))))))
(br 78
(br 132
(br 80
(k 7 9 0x44c6b907370d726e827796f2b0899b8ef2de5626cef32a4b1d196419ae35d1325689d7d362568e9e6cb5b91d3cc832a689a46d785889b5dde970de3b8774dcd78592b0be3bc4ccb07749b5d6e25f130cb1d495debb)
(br 88
(k 6 8 0x9f779945450b3be7a185ea1236bd450b3bcca831063bd134b8615c844d2ef322e4ba0c91b5c43aecca9b)
(br 64
(k 6 10 0x13348edeb71ae77a5c5d8cb3bd2e8916e858b742de649439c8daea721e575e60e691c95ae3ccd72ecde1ae79a9c799facb0d785c947ea17131766bbbd2e9b1fa859de83)
(br 48
(k 7 12 0x875bb2c85911545de4bd515058a8309a1e73116f4162917445237aa9c2a7374fd2f9285d9be623f4c51179ba562ec85899bc958f32ecd74bd1725e6bcae26b7a08658f389a56b725eef88a243fd061dc6f20c723150b0d78ba2695ade82b9)
(k 6 10 0x29e965da0c398fd2470b3bcd2970b76b8318bb3badd963bd063fcb748d4e79022d2e83214209eca8a25360cb4ba24899174ad96539e56e13f131723dcac24c4fa5d724488941cbddf11)))))
(br 168
(br 83
(br 80
(k 5 7 0x939452ad54a59ea4b88393c3c4b87b22e4ef31163cd133d91345d2748d06d7)
(k 7 11 0x970a2c9d064bc440a74348c5bc4e1e50c5bc4c39c8dae0f68d799590a679bd444d277aa1b45246d74198443cf37f85332e460f6735b8f33be22254448a34ad142c9174492a3cd8b3118a858731eca320e4ef5309e4398b7444f6077c9dae7b378a58f52727c92a3691a4ef32467ab5d1a11394a4a91b5c7aa46ad8f56bd2c4a5458593e731ea27eb60f6c722c9fa289b1e6f56bc9d0671))
(br 107
(k 7 10 0x13749c8da267709b3789f14c6f4183d8a65d9366927ef550c945b90f46d275090f46c418df2738a2c2dcf60fe37a6e460f2612852616e7908d5b9c4b1398a10de710deb110d49537ac96f989277a9850717)
(br 101
(k 6 9 0xbb28487c5c508ef3cc3b9debb99898d54235464993191c3c418d29f8b98425e46938a58b8714f8a112e9b24eb18789bc35e68b)
(br 77
(k 7 12 0x24a858a398f3349626496463bc779848b9387128437a62b1262ef8bd549395d49d1624e7128431a7eaa9864a49c3894254d1b30c96270f0de41ab6898b7106a9c9c50a5e4af3127898871dc3ba8429a0c284b1779be6654d3f0534b96eef2864abb)
(k 6 10 0x24733216879e691a2c50c944bca3aac5c18ef36290f2ed422ec5da84ee18f3327e6393f31e4a531259f8ee639bc4f84465e611466f0e64b94eab1741c4c14b17aa93e20c37a8450c9576ef)))))
(br 126
(k 7 11 0x1debb1dea722c1ae735b9e448d4e47666928a7398a727cd793849b5c24aa5539168310649dae6fa09c420c6f5d92746d1345c0a6972a66f20d37256ba0412785a2691a9c4fd062ecada0c89b5cb7250acaaaa2a6d065dcce621124fa9ca9a2ecb0de5da6c3e53f899134de2e83153399260de5ba262644d1741b5e826110605067f5530a2e832ed36b1)
(br 150
(br 48
(br 98
(k 5 7 0xdea39615b90f20d734110f20cf3a38834acf39992b43cf320eb731)
(br 119
(k 5 8 0x474bb9996149e2e92cc429d3e41c442ee661dc999963aa1)
(k 7 11 0x50906d732ca71236b88e94d4f4321e25ca7898379949535e5625679a5cd7868ff4a4799ae5d8742ed2e41a1451e1e48d4741ae6869b0928a38bd6d9624dae17245eb72b418895394353ca192595a9f471468e9114c61e6b976215075b4dc9c87a2e948f34ae6629e538731edaf3f1316bc5c10e3dd15366587b495ae1bd2b2b1b8770ee3dcac45b5d72b7)))
(k 7 13 0xa741c9c92a5cbb1de628ef3154e790419769b22ecb29c5dbbed245cef32ca73c87b0a73cc3ca18a7938f28327d731110a26d2e5d8771de9520c43cf324a6cde458b48f30f2263cbcd4e8104a9bdae6588b917274188324e4ba2c166568ea1e5d9ae6f4dac4125365b8d77787793626c8ea4dae155066f196418936ba2c6b9e60bad741a9e4e1366b925779bd76a1))
(br 83
(br 147
(k 6 9 0xef4498487a04519c44451222d0f3cd029704fc4cf33d86bbbc9f39946790f644a1e6ba84444f24451240867174555089b0aaf5308f90f6c722c888f5a0a7ce283)
(k 7 11 0x1293ba7a830eea112398a2279112408e21ec50e1e6b9bc89a468330a6c4a61e23b3f8991d91adc51898a82f335ca0c3ce64a4a548c81418611315061e814b92343cd720c3d90691a5d430b1068e94753c41cc626476661c41cdaeb728646ef))
(k 7 11 0x176a116e7714228576ef12b939de4ad6ecb0770eea15da6c10e4ba6e86859674ae4e136b1285de832269584d9aeafc4d6e0f32ee269b20c95b5e4e1dc31e4e8316e2a69597e4e9b0a1418b123a86a8576ef999bc42c0c661aca8228e6f274183892e0e26f5cbcc938970af2724f2b30a0d3625cae9424bd0c79adc4d9e65090727658a1c3d1b1025088141c2c30902389061969350c9dae8b))))))
(br 126
(br 88
(k 7 9 0x4da8c14d4e67084cdd46ad0952249b8e8939029b5d9bc2be2e2b61254489c25de24644c7439ab54e226bb23684ab5369724e6592718f23778ff42ca898645c8e8648c5192e4ac5c5392e8914e0d3518b89722ea384ab66e4b53f26f0920457ae429b1e2683)
(br 64
(k 6 9 0xa715e18e519864a22485a6d168321228cc21467920d4ead0c215e9b3784bd3644c4e12bb08346d1744d5e2a71b08b1cc53a9c2c44c4d2ed7)
(k 7 12 0xc5052a5e6e61ab42966e13e56a5e368907315e8ebfd12314892b4568733fc91b1d4e413ccc442842d37b08d7a79134dd8ea714e4752a418cb32a8c2354e4f951519412162dd239bd452ead3c92d22e89c244f95b1b1066b8cb44d3e2462de2f3746d5b510ad398ef7fcc4399fe338ff84aed1261083538a8c4d3e1de41951659944a5069b518d726c899068913785883107378ba273910b4188344a155e71)))
(br 132
(br 80
(br 93
(k 6 8 0x42c44a4aef216779130b177cac77a1658cdcaa811365b9374944b96f2b77bfc5b84be26614d85bcac30cbddec7)
(k 7 12 0xab371de95bfc899de194832b66e4f1de4ac4dce6364dc5ba8f2b7f98420e260a726cef1064dc4ea26d9c89ba0c8d10656a6cb715a41bbcc2c71ae6591b15ac789865cf44496289db492a27511e6419135895435e4a17263958ad899853644c7992b5cb2d6e53c9292540a46d723a798814188148c91d4daf3726ea9a2f138592f1ae8ecdc56a3b330b12a88328c5c98cc32b17263c4dde97))
(br 88
(k 7 12 0x338a8cdd766294ea30d75da6c3fd37518ff4d89b4089b1fe778d589a569ba8c44d3ec73686342c7fbbd0a8329e6ba264ad1335d362b58e22653c6c77a56ff07a98485419510be8556cdd468d18a42cc59b85c9772b4d86d1354f21662cdd4e237532929bc8c9a9365ccadae4cca3315de35cad1063d54e1e64943d368109bcb4a68914e5c92346cb956a162697)
(br 64
(br 133
(k 6 8 0x9b35d131176ba26832ec4d88795a79539133bc45cdd06a31364dc92bcd0f539de09b2265ef3898f3263532a71b14f2344dae97)
(br 119
(k 5 7 0x1069b12b44d2f4daec2de5614c7b2de269726ea3)
(k 7 12 0x98c4d5ed72367aa9c28c4b98e821ae97978a33d889b5c89ab4a315a799136b9137aa9d1b3511221e41a8c8b854e575f87a5cbb1ae418d74b9b429cd72ec65bcd2e859e8438b73149443d2e46907130838892b2cf13a0cd42cb2343e6217ccb20c4bae497996bb958a70f3b393187a5e275f30a6c28de628cf628daa2b4a73c84dcac53cdc28e6f1335d1a29e958a2a5e6189a6d2eb7)))
(br 48
(k 7 11 0x419969f196a309bd854f7f98ea718e1359b9fea8a35463bcaf31d3e2236714162a170f2dc9b9de51627514bab44b89327c77a162de82973e90ab913714e6bc4e364ddfe3bc9f26d7619677c9431977371179ba37131aa7f8d51deff34cc498849ab4b79b91b4d4ef2de562db3746e27411ae3f93644d6e77c452e89)
(k 7 12 0x52c2e3663a9c26f0f4ad2ec50af10f62a5cf2b9176354b74b93726c9ba270b3bd0a8904d9de25e16894282166296ead4b9cc53bfc18a5ba5d5ac714e518a77f98e29c9f18a975c944f33109729c4bb5c3da6cef4291332c89972658d732ea27f1ae6594e4badc4ba269789eae4c795bbcf214a4d9de7f9aabb1ae20d131aa9f3f92f355363fcd55b8ff77a5d1311)))))
(br 66
(br 150
(br 88
(k 6 8 0x2546b8a39ba0c6b986971ae1f4b922f37418d712f1331cd4538d729d2e2271726ec31866341c9c1ae4153840a9d5a8d)
(br 128
(k 6 7 0xa710d46cff4dabc569362269ba5c8d53a041068b4d889a5c8d226d7539374ac95a6e830f620c639bd0c53c4d5eb9)
(k 7 10 0xef13e3f9362edde8912e12eef498de2b4a7065498aeef3c89326c5693677a5d72610a73bcb99e84f94f271fe9b3bd121dea3a66ff14ed515a4d95eb930cc43bdaa568ef4f89f5d841a6d5e13ed729c4f94e15cff31d5aef3c8ef26c87ca5731112a32cef518ef5688b0f32ed2e614d8ef21c46cdd4e81)))
(br 88
(k 6 8 0x5ca9cad1165791b1f54611a4fdde532254e6f0a315a63a9e7e1ff4342d35578c713d38a9d168306b0ce53779ae30caf22d062bd1b11a2aa2d4e97)
(br 128
(k 7 9 0x2274f172830cb518d7579bc4f8835193625d0b27cce32cd726e361063fd366bd0d0b57c9493a1631e7e216978d8a1c3d1b44c41c2d5ea70a73897235cde0a63b936b94b84bd36c70a718c9b30ae5068b)
(k 7 12 0x4f437926528539971b9a8af98a246594e237351dec75683795cd54fc53c6c4da16af44846d5a57a5c9b5c85195e5735477b1c4d89b42d5eb99898420d362529ecfd1b5392b26c4dca53d51849a9cd71366ba340ff61d0d4e6b9bc4a53d5c89b63a0d5e7111721637abd2a1aeaf5c851c5d5a2bc8b22e8d95e45a5d361c4ef1e44da6e9727a3ccd72b66e8d0a33c8a3116534bc2d4e81))))
(br 80
(k 7 11 0x43a6ecb35c63c4c99a269bc3431e266bc5c10e7d1bd2e21f0d4cd375dd0c8b8bb2f89bb0d062574122cc345d962edae53c9c8b94e1e6cb4b913205335d8505771363adc5691d20cad3093310651a967d29c12e3a6b9bd2e15a94b0d8e31c899bd331fe63b0d76ef)
(br 83
(k 6 9 0x672b4d73142368792b392983fc8146cdc8756a8c3cc3166eada58c59c84aab64ec70d23d9de44d8a4f42995a989028d21e56b166e97)
(k 7 10 0x186bb26221e223bc7320cfa1de41d8c9993345ea33730a5c3ccbb30d2a45c9a98b2b418bb1065da4c4de66a7a2e97898970b9a0a2e936babc568932ed9625c7332e9e32d1624c831968d0c2ef8b8612b71132cef61a7c2dca8c5e2626ec3107177794145c83282ef6288b986951319b9f5962a28bc4c5462e61bbd5aa3)))))))))
(br 135
(br 65
(br 132
(br 98
(k 7 11 0xc242bfcb935485a464750bb3885a3a739b9372cb2b7f8f52472b26e5462e90a567915a7a92395ac444d37a3a46d16aa8c9191d9b852a1691d057224c8bd1c50657236a93d22f371ab2b7fa5c266ca8e8b7a6428d32d5988d5a886f22695c8e821378ed6c2c8f3895c5a29d)
(br 133
(k 6 11 0x4753105dbe93f2504f8e6a3888a352a4629c7aa5d7208d53cfdab1f24a2068a5c9aa12ed591b5c8e96b2962e0d18ea95e737)
(br 77
(k 7 10 0x79a4635d2b44e5ef50899dc8b97a57252d6a3a5e8e8a3c4de61025053b6d13b5191d1448e8a3cd2309d3b92f2f928588c29d0f658a5dea2754ab928e4ae2e25a92d1de62149713e8ea836d0bba08974944bd14c22c53b5191c342471765a56ff)
(k 7 10 0x1373cd2b45c5d92b4b9af2313a1a29d3285192eff2e49d50c946b8b9434d74de2e1473779bd448d2e48dae28cf39bb544e9fe27a346cb0d4289d7a92b44c3d6428fa26a735c48d46d16a86121a12330b45aa7fa8c257233fe4a7aa76a28d))))
(br 102
(br 83
(k 6 9 0x13f224355f27f9dc7c93e449eb271423c8ff4493f7a87acfc4e9dce24f4f52ac2c1129eb55f2405217f9ea8d08930652474f912f238692d10b3f5c8858f5b5be53a9b)
(k 7 11 0x27d2b3d42061a9b1422847aa7526518c14fc7735d366f0a11c48d448ff958732e4b5ca47ca830d4d9414c51127f21275ea9921a6b9ea0ee9d799474dc9735c3d5467113e8d13a4360279a6e86434ff1ff2d30427de69d9389b35e1725))
(br 96
(k 7 11 0xaf196a324aa512a9294a27c9b4052532ca449d0b1414d9419393f85d15ea81093b463a1763464f450a2d1da31d7c85390b26cc34b24a7ca3a2576f12737a0c9c91a4a48d0b68aedea9d0a3b463a29de651df24dc3e51d68a4b472462a8559c8f95dd44fe4e449a151a28f1d129b58a7a3be4287417ac8c344ee0ab392154ef345d361398e9498bbd45394768be64f0d)
(br 78
(br 144
(br 122
(k 7 11 0x469e64d851b2e9635c3e6d697b14658c69bae9844d9967316b50d5b4586122c4fb44c60993448b88d0d233cd97270ae6b8ee246d131941246d14daec688aa264fe099b5926f94751748d8a0baa12053697)
(k 7 9 0x2231d514a2a6d2b1168b8a1d1d1153cf442a6e12e9399ca3958994942167b1734491a6d96ff23a4c4a59292512e8b0a53891a2aa9e7a143ae9dc2994345a5c2b88b29a9d361dd3749c475454d94a2baa5a8a772aa9c52a4e15c7b4da5da2f3))
(br 168
(k 7 12 0x11a28ad11731758c341a35913668cc4b94685752b309766f6a9434de172513714e49c732953e26d2f6726ea5cfe4a86bcc6a886a5ad12a92d356623445390d27da3271324eda2bba294531572f91621e54e6881bd636f2ba4bcde2e4ac68c9cf324f178689fbcca494b0b1966aa6f1792825ca627cc32509b18d2e8b09b4b89b65c5c93a9e22f5)
(br 150
(k 6 9 0xa0a2343256444b13294544c9c45d6251542514c29b0594d895257459387326c4295686d10d11a337ae9431a3377c89786bcc45d623e4b2c96624ac9ed0e22ff)
(br 60
(k 5 6 0x6b9c498b147aa165058aa70ff8ea2218e4e3e47fc758ad1)
(k 7 13 0x5089b315a29708b328a74954221b594a4a168c9c86a562228ed74889233150ba0a5c3d6632745844a1a24731445eb2742c98b15324744fc9d4e44479d049789b88d0c79c9c504e2c5132444e2509030b9292b0ee959af2324a88d0cc524a88a1a7cc9da36911d68a229894313f79c9448da2a0c3491931979f2a0a22f54d8ff43486be452622a0bd64e1f3311f3416285adeb3123e53c454122250c961661)))))
(br 66
(br 150
(k 7 10 0xb93544d95c47e522b6d1869723466f271a23466e3461a5c9ab430d19b824d37412c446936d1868c518ad16abcc5b682505f29b82b9731f44d37146a794c0404cd8e4280b166e49517959372c51140686ff)
(k 7 13 0x12550471116b121a43517011aa928ff86b44529363442bca453a4aff14e2b4d12bc3468b55473f24a809a25050b43462a267fa17015c8b1216d16aabc4745195f37328f34a442cc51e4bb9f917453992315a688a725d474dbce1a0a362cdc92cac22e5751b2dfe0f2a718a8b08b4da1662d8c92a1aaf5c88b879a867153cf442d467fb45ab21))
(br 60
(k 7 11 0x18a970bb5687c84b956f327146c57aa64196a39e862cddeb170ad93a164f58a28ca2972c57aa9c12e57d1e6e48e1a50cc56a93721a6aa5de632c5466ef37fb446aa8612f177f8355a297798d1282539a3450cb8b94eff1f2f393853bfd8b2d)
(k 6 10 0xa129517184508ce96a9c6a8d57fb448593679a2c2864a68aec529374a47ab55a25084693685c94d51aaf540a8c3551a568c5354f5409253457612f62a052eaf)))))))
(br 80
(br 77
(br 146
(br 78
(k 7 10 0x204849ae799ec49a264bde67717621cc218d2e751ae46cea3fca996ef3938d70dc299fd5211c530a614de72f4b82e9264097c349bc775d9b44bc5ca8b23a1a1224e5d9a5fe2e54518ca348e17491476086354d3fb48a1bfe8a226f73ceba2dc97344bb4fe131d)
(k 7 10 0x10b177532e445d0b4bc6ca9bfc8ea9246cff518ff5d8b723a5b4b997a169736c2417649ccb47868a324c77287477f83b8f421c777fce636c128a3fcac897bcd735d10b7fd16923fc7528aae9963a2a685c247bae44fe3a85bfc7fa4685ab212677a0a3b1b36aa44bdee85aa69487bbce1a10b3fbdd7248d173cd4312e3bc2e36cd))
(k 7 11 0x10d35caea2c9925632e1b171175491d45c908538eb453a2a51b3fc1fd761552e5251d54c342474986849b2e3a9d849d428ccd4c90d2467cc4e82304379021ecea9d6892b1525da4c42e3e95a8c12f0d8fa572312e5b61b1384d1425e12226799170d6089945d9aa51138492166891c4c388f945d1dad86189b048bb361a505171a284890aecda2bb438e97c909234be125063b134e90911184a744eb3572f5))
(br 101
(k 7 11 0x1ff1d1f22ad14a51fe79c94595a21e6976a879b4527176b7969e44b86d92815656930b943656975bc244dcf735c6baecfe2730d126ff468468d18ebfe4ec128645d6e163271274b2edfe29c468fe5bc944bb45e612ba292b92ade129d08dc263a15445d5d32c76aa3e48ec268a1bc7b102424b93a8499e6b9328fb491722e5ee4be127f8b9799b44e912424cb1d92925484a2a425061b5f27a44c75aaa9)
(br 107
(k 7 10 0x2132b898cd344496170931a5c213134eadc848972a46310e868b12d0a6cd4252e408974eaec9092e66921424cd1098eaa66e12f84aa47ab35022a4cd5c91d49445e3af91258ec2484a4a4dd538ebd53a23aa911d4e888c9d9af53e5aa93)
(br 83
(k 7 12 0x9d5ba521aa2a4b749e8a7aa75f31313a6092535552f323e2a54391850d374ba730b2344e983272a5e68b0f5154b760884d1479a132523ad554a4c4750b8488127454c34ea3ccff4a4669533f928cd2a5aa2128d1ab0b68885c242deca44e469d15f474c29390b66b544e91d5b91793c35eaa3)
(k 7 11 0x2a43cd824ad3a42552930f32a5263cc79c9cfebb24a849277a92768893b4484ab491bd50e3d491caca97ba8c212635496e458a99512a4b791c9491c257627509212a92962ee12b74989709d799528b152a19e6bb11d514d549552938f884aa492a5c5493ab71824e96e42479c955293068a1af3424fe42525548f5495095baee2677)))))
(br 70
(br 101
(br 96
(k 5 8 0x8d9371d4340898eaa52651c5c25546d10ee4f837a6d4725)
(br 84
(k 5 8 0x2a97355137486ab1d1518689eae642d5117475ee1722fa4ca71ddfe13a891eeaea42a89dde725)
(k 7 12 0xa726c5c8a0a6268be4f32d1e62249b5b87ac8c1de1a155aaf35392324d3f2111d3893709bbe5a2799684298a53cf494b44869aa45d02f5252919fe9b90a8c798aebfe6258898bcda228ed10c268bfc3452e49dff0d0f392a2ef5a888ea6c539a21372328c7aff14793936123538f696f509b429aa1a4b99285b90297841a3c945ba64a5a4e4ba9dea48cff68bce429d)))
(br 77
(br 96
(k 6 9 0x11710d409fe38a2680a148691d68a5442d0250dfe3fc9cbdd461ff4344d6e28f0d24649c6d3e2a69348daf25)
(br 102
(k 6 8 0x1258088124b017bca445d464054e3cc91d0d0b92c6c3d4a74966224a712068245d2529e429d03a9e72114f01aa89d7a93f4a448cdb012764ab9)
(br 78
(k 7 10 0x16924a614c4b10f9b4b44256939d61a4ad271a3317a85b984918d7399c47fb464b5114e3b829c952e474a3bd439ae4d13a90d14f6525a8ed5416e57799ff2511d30b1445cf337943918715b902f51ec845384b53f79c36261848ea7ad162895a27414c53d7a8891a5311847f9e6979ae5ba1681053919e651b464b09)
(k 7 12 0x1d45cb1445c859a6367f973253d498902283234a4ff809a23fcaf2e43fcf342cd79286bc9602811027fb46722e45cd1c9322e86a4a5395a813fe42851ea3fcc53d4c22168142831d4c2e656435af233cc5ca1a28f253d5e7134b8f54948e92392c6c3090b0d3fd4709))))
(br 107
(k 6 11 0xa7162538f957c4c5794e8113a27626b70c68b0589a3537c902213532130d91835612a92129d5b9cc86a4a2e49d2ab4121b5130498841a0b55f2436027a892cac496a686c8c275eb174761293)
(br 83
(br 81
(k 7 12 0x690d32308196a421e4859c8818495227e7166885334a98094c49a46409fe06940c25aa242791012aaa46ac261aad23a0d2d5909f22149d8690d494c521a91b5612d12466a9020c291a72d54361210291d2c40a47274e99af5)
(k 7 12 0x3e42763a254d53d4b77cc4c44ea6275a21eb415347adc49540bcc7fa1a1530d50e464e5234344e4a73d3d44e90250dfed179a2c1530d3545791d1e7253555266cdca6079c24f5b8a5c86a4a8eaa47c9eacd8987ccb457829a14f39e95a7ac84ab9e618b3d8dc2486853928f96aaa46a9fe7ab36b693))
(k 7 12 0x15a68a7c7a98a23b471ef236892356a8c4255a9304ea052e2b4354f55c92a68a7ce625ca948d1614d262dc2a6468b19a5498a93958ad04ec8d32849a29f15ab7084a055e2a49d5b9ec4e95256a4e2677)))))
(br 60
(br 83
(br 122
(k 6 7 0x3345193e9d2228e851a0513a095422de6205462234533491c24e70b0a6659462e61228c908f3a09f28e9cd3ac5)
(br 98
(k 6 9 0x32c514ff276624c54590be4909a245cf3a0c246589d3fc4ed06132d12650ce6093ada87219e8519094b9cd5a1cc8d93b233fda31d)
(k 7 13 0x10d13a7fc746693d42be4868a59e9a215aa323af32ac9c49c734e8ff27a44c35823e59ab70f33fe3a21341113212428586813a7390c746690af9aa80f629b21504e6ad799ff0d21a4e8ad39a127fc744490af9a2aa4444e614cf316e7b13a7fa8ca296e529fe15a751fe88a14a5849ce3b0b)))
(br 101
(k 7 11 0x12949ea30d4b494a22435e635462a8cb703ecae1a515aaa97cd040a9a89830d498a9242c551c5c21af34f838be546d110d6a83bd9491d04a68266a27786b55524ac771d4a513ad55b851cad211414bcb4908a33ce833d62c244b92349cd52e53e2a27149cc5519110e262c8462c5c3fb4462c253af5)
(br 107
(k 7 9 0xd188ab44babc4253ab7068a12ad0d5a08d584aa52e7307ad0d5e1cd43548514d554c256e8b12e3e8ad3d532254ad275a242c48e8a6aaa4b784aec4451d5484aadc6aaa5f249dea1116aaa454ae61293)
(k 7 10 0xad15a99152246a362c244f8919ea96a3ac551b4445839a7da2212971a2bb22e1609384d1424e12d554854a2c9362852b14b70d591aa4bb0b72a5721095ca5c7c8b984aa58a93958ad0b756d04282b2bccd55496f091535943cdeb515db462677))))
(br 77
(br 150
(br 78
(k 6 9 0x1ae254f995d4c3468a2e4a7345f218dff4344c50d67a09626891d2c5fe4745891f1950da2d7cc584c8c849a2928d14a89292a53d0d1f45943344eef3)
(k 7 12 0xd25c865a298a8124a62879c94a7a2a24444ae7f85322d170ae3da9d02247135c815e371115379a05a2852428094e44d0145c3ccae97c95024948525572cd0ea2147f901a9a245165e812e6da3fc869727fa147f9025c8b2a7a812e4b12a86344cea32cb944ccb45af8b93fd8b09))
(br 160
(br 78
(k 6 10 0x1ae3e657532aa529a23d51d081296172529885a5f2531d0c5ca4a0d750ca7217a847edaf584c8cafa3a919f243491d15ea43613132ce59e4a4951f102cb459231bca29ea92a04eef3)
(k 7 12 0x2e4a51e685a1a810b9528b7448a28af46c8b79c943ce8af54085ca94a1a264f5e68142c840db255c8484ca6294b1d0a514b5114b2136c96361947515480a961a12386a4af3a2aa45c8752e4898ea8124a53a263640494c4c8921aa92e5eecd11f8e92b102b97a8f348e1b09))
(br 50
(k 6 8 0x2428ed0c50e42f324665c5c409123fd114290b17280bdd9a4c45c8d3211e65cc453a3fc97bcd1d1e6889ec3b9458f9536bc2d53251e6a991148e561ecb142e6224aa4a57233cc7ac4e5f09)
(br 170
(k 7 10 0x5cc047fb4452972314f54486895cb942c8446e3a868a29d43dd72406366d92aa4405218d853c6d5221572cd08ed752545e6249517888378755491222441348f64245d622224863b431ea8e963231214968665bcda29d)
(k 7 10 0x11148458cc53a5cbd50d11258c741bca55c8751bc7344885275a21e67b1437b953849e72f0e6798af318733cd433bc2d03251026887cb461a2367fa1a8590852c3452c955245cf76684e50b0d2a62a6812e65e18ca585c945c875a2bd6122047cb443fda214b2540c84528752964aa9334628ea2c47d204aa15c2a70b92a7a8142c26d251)))))
(br 83
(k 7 12 0x4b454d1796ab4d119a4ebd4799430812a94c9b89d10244c8686f3458f347c98aa2908f5a0a744853acd0a2a08515054b093988151c2c3d5023445cc852d42868902734e8930fa24cee992c4d184b141d5163d8d5474988d54487b56d14858732bd13251173d288d523ea1947899dc3d94535526ad4f68222c751aa2e49d356e20d5a8bce8a770ea28af36aa26aaa9)
(br 107
(k 7 10 0x13af9445231ea2c6228e868a75f3431f22b642668ad9684a91268be53b27084ab4a52990931892a742b4f5a4aa70939c2c14a1968b32c76ba2470d476824743a8cb45848990ee448772b4897cd041b4cb3b9414492b4c53732c25aa1f43dd09979096aa3a859de4aa9)
(br 101
(k 7 11 0x7aa65173444b5213450a26489849093453a7f112226123cc9511739a253ab710a4848ebd53a45d1d13a5c9416ac8e12c511348e563cc8e8a5928a59e94448e2e1b479a764a4cd547ba124e891b14d52965614a519ed04ee0e68ec94c53551222e798f93ce1b510f76aa8b1124b01202475ee79c849b92b97a7a18b3da0c24caa9)
(k 7 11 0x15a2741953ea0c25724249d68c4c2655a19a4ea647b22d722149d68d0c4952a13a849cd730b28a5287b44c29a964a1b5aa55419613450939bb555aa90a52e646274a0aa4e62e5014985c9ab231522a57280a4e56c5)))))))))
(br 80
(br 150
(br 106
(k 7 11 0x1ee7fb2d132dc68911a5bbc868f3898ff658ad1ff1d77c9c8e88330e9644c61bbe4ec71963e5ae3fcd732e4e5b8ff22e68c44998838bc35de970ef47426de66bc4dee3bc834ad177c841c5ca710620d36970a38b94f277fa7426c3fa7c899af117b83fa6c0ff234f9134cd2341bbc25ca39fd36f3868499471f29c83106274898ebbdfecd)
(br 146
(br 102
(k 6 9 0x12322e2ecd788bdc8896526f5112e275ee9b86bcc4da468889b89b3be4626e230d0ce2eb1d070112b418fe3cc83468834048faeddeff)
(br 78
(k 7 12 0x445093cc418d73ce263bcf3888d71e6b73be134b0a6a88631fe8335c1a50914e8e97bcd361e69b5b834cacd777a5c1fecb1fe88a6c3e5fe3e61a83a38f74444d906ff1461eca34d8b941be6566b91179c9c256b73bc3be5e9b888b73bc3ce827ca6e1a18999adc88bbe12bb)
(k 6 10 0xd25c88dbcd013fd363cd6e971febb21a5c98e54dfe2ecb91fe4b98e6d5b8c70695dbfddf0921231e021068bb1d0d7c9432dc51bbc9b25680c9c3f8b74daedfec1)))
(br 74
(br 102
(k 6 8 0x1ae24c9f2ee26f70a653a3e1dc61a0e56ff07fc7516518fe30c459872b93c0430c770ceb0cadfe1fe8b9de1a11d51b0e02ef)
(k 7 10 0x1113fc445ee435f27fd0c4ca2e618f92a311959a3271ee7c8f93ccbb868cb4adfeb71f22c295c75fe2ec5d9de1aef063c76023e45d9f61a16ef94ccc30ee95c75fec10534b9170a320e2f2b1f2d19391329c959ae4ad138ec5d6e20cbb127131770d23a41c5ca71117cb45de9d))
(br 58
(br 78
(k 7 11 0x1770d03badc7fa6cc221a7f96e779852e1deff16e77c35773312e4f64ea7051bfd363fd6e778ef1069b4b841c34978ff41c464f170ff4d92b5b9de44cb73be8a2263f2dc8b8378ea22ef4b8ad9ae14723a28638fe5f6d12b65a26256cb24697c4ecab723a88bbd7709)
(k 7 12 0x2dc9b7fa5cbb272434653098e117869fe63db444d3665adc0d2ff31a26ef4b877c342dc974d96577bfc959de1fc83868b73bd024bc89adc97bbd8e555dc240feffa5853d164e3e511424379e684c344194e0cb1d77bfd2e20484c34848ef61bfd7614f2709335adc2ee1253986ef639e484861c05096391f29c45d1a3fb2c53d174254661bbdfec1))
(br 162
(br 42
(k 7 10 0x1df0914eff0b73cb1c408fe41a741df110936bc4dee435f229c86a568323aef7f913226b71fe9789d8ebbe129721a30dfe21a8335df214f1d35c86a0d3b270798992324e20d3af98689ba568332c99986ef7f88332d1326e4352b65a26b709720dfe204834ebbe12bb)
(k 6 9 0x6b9971125212ed7888b78ec4c5da4e35e22f923e304bb4d91d9b8bb65bfd0909d88824e3b330cd2ed26c37f8f944466d045dccc5db0e1a0a324e3a9713a474c37faee12ef))
(k 6 10 0x2dc5f4dcb921a434ff2f97253e029b11b80b5c436b23e4ff405721fe9d8eb2c1e5320f69f8bc4c7ca2223b3307f519271730dfe30c972ec8b986cd86860b0e02ef))))))
(br 145
(br 132
(br 122
(k 6 9 0x869454e84bd16265c84e97286c7c25d023ccbb4ec4eda9b176409722bf2b3ccd72ed3ab705dcde7e4e4bb35ea70b)
(br 146
(k 7 11 0x564898c114d3f539968905d9af59a9a7e7711d9f91d404bb35ea6b721a35ea69f90d1766bd4d3f4ea6c4b95327d76256a9a5c2dc8d26cc2c7368f34acd725618653639534accb5912b63c45522566ba349592b88cbcb78754b976694ed44102a9276924dea70b)
(k 7 10 0x63c7c6393b2b14954a162a6561943aadc9fc2e6f4512b5b93785a942dd2e2dd7632c10f018fa9e535488316e2a4a71315251a6ccb3f8a0d445baed4a18263a6c4d96e972269b99632d365051d5baec61a3a30d1d1969f328569969f26e65a56c314f1d3aaa68b0d)))
(br 102
(br 122
(k 6 8 0x9d50d392cb212565d8f74fca435e7e35e4213b13252d7939293546aa75371118690a7e30d065053345d361369f93c345d9ae26e8329c5dc467e4dc9fa7c41aee1b0b)
(br 128
(k 7 12 0xc3093d269e951264b9de4d825e9e9b4593d2254e12e33a0ca73bd86a514e6b84fd4e6ba566d20ea208d29912a70c79fa0e8685846daf534ac7b91b6b8531fd8f3f4d819d8e89146651ee6393f8da6ddf25)
(k 7 9 0x1250f32ec79a6e4a4944fa3b131254db5e22f70831ee13c7f6ba6c449371d77c2c47cef2ec833ce4a21630e8683186ef08319d439e8d529512a78ebfc5d8895393747c92cad0627f13242356a28326de628cc326c30cce89136830ce19e4e8da7ddf0d)))
(br 96
(k 7 11 0x10b404658ee2254e47e6632c21d969b29da2ff13a6391b0da3ea3ac78090123e30d8e4dce4bb0d126e721a24dce6871d7f86ba6d3909f4daa626ddf452761725029e431d23b0b4ebd43d682496a218e6918ead1de9f47541a28555487f20c4199c928a0d0dea505e62a586770ee4dadd762548e986a523a32c22586efb8d14276e28ebd64f0d)
(br 84
(k 7 12 0x13330dfe2dc8094d8e4cc9b29d3a7518613750cee77996c329dff45029ccc4dc848e9fcea29d1d0aa45b0c3287d30d5a4f88eccca723b410aa21c86c33abbe8b0d1fe35e168885c9212abcc7f868f719677ccc1123bbfe8ac311644a9e3ad517223a7f7f836ae6023de162ecf335c869fe6386327cda7d0a39fd364f84b9366d80845cfc4fdc52f798936bae6a24749f1370b1761dc9b8ebfe8b25)
(br 78
(br 144
(k 6 9 0xbb1411a6caf31ee8587fcde66539a31d28a3dcff42e3ad5137418a0d0d36538a1a6ca78884d8a1d1d06611e641c9c20e822de3a972ee26f5)
(k 7 11 0x7f8d72ee17251e61de751549541834bcd2e5564e494555dc345da161065d9ef1309b6b9535dc2e4a49412eef928ef49d4e49c19d2e93bbda2ff24a4594f0b8e85dc4c50d0693976f50d18ebbe2221683106ef09b9589b3be3a1df1d0bab111f4dca633c2d06971623450b418d18ec9c2826895506344614daee1b45))
(k 6 8 0x3dd0b25653bfc7b8cb7fa16d52565399631ca72865ba5cbb79c344ba222ec9789851a9c5d9471393bd4808ca4ac5bb2c4ba9dfe2e451c4dea6d))))))
(br 132
(br 122
(k 6 9 0x97a0ca32264bc4b94649d0656f309d4994629a614e5e68d0bb9084bd04a39589328cd78badc4fe3e92a2f0b)
(k 7 11 0x1765516e2eddf1d1622b2a96183ad646f0ea638cb32a4cff1ff0b12624d960972ecca933d861274a395a751264392e6551bbc7f8ef518ef32e66b78ed145b952778bba98519d4834684acbbacaa58625ea69fc11629d12c3acaa4274d246adde613a1adfeb70bb274ee107734489d5143ba8f5d95851a75a2ef8e83bd7425d0661946ef16e458d74b9465dd4e1725))
(br 134
(br 102
(k 7 10 0x7729c61946ef2263fc92c752623a6f5189722c77ca50b07b93a371d61c043f861ca51d93851ca41bcf651c75de0a63d9de16bb0fe778ef8e8551de2ac741dcfe77b5425caac37f8c126692d44406a228c8b9cc7e168303ba27513f83bc9422ceed554897102529de16f3)
(br 96
(k 6 9 0xa723b2507a2a94ac3054c7d26ad05bbd4a59c952f328a2947ab1e72294c793a0c1f4d130c8e5b8931de3e24c7f23e8e9dde61969320cdebb)
(br 84
(k 7 10 0x30c22e7f4991731cf32aa3a1e67fccc798c38ec86ca751333a87d105e68ec944e52b2a8550c3909d63a45c1550ec35689722c1dd264b92b1dd16b925690877a8955e6d514130e3a47425caa45b0dfe30c5523a99a8246c93639d5f345)
(k 7 10 0xbb18e52a4e5bc745b97629d46ff28252897a189929d6ef30a324cea3bd0629de62dd21126659d432e6692a42f30aa3bd0ba2a42834b851a66538a368a431d07cc96565adea0f92aa8da2839389320c813bca0883a8955769d))))
(br 128
(k 6 10 0x14b0b0c31955218e5388b46cf761a5461a959a1fe63b0d831d036ae432c755246d0b0de7f98f1d6081dc898fa166d0ef31e363bdef1d089a1a4e305de85a0d9b25)
(br 133
(k 6 10 0x6ba7222ed766bd4274c1418c12748b0f53453a60a0dae0ee41a7576274cd79c946093f274c15b8cd3049f8a760ce5ff1d)
(br 127
(k 7 12 0x4849c907250a332e4e1e56e484448ef250f245879226e23f8cb90b544ccc629d2624c3ba5c8b61d15523bd434cca73444199679c853a1dea1a0c418ee22e86c314cb2a72a31063bbcd9a16e7729c8b86f6187f68b2d831d)
(k 7 13 0x4e982b70499d4595269d242658eaa4274a97c89714eaea72b2a8aa93045bb1c24cb7a2a740ea6f35552f78e83f976cd0b760c744e98e4b9465d8639e4c11069d7c8838b852d0e3a27551594991764bb44a779894a8cbb30425e3a799769d5bc85eb13))))))))
(br 145
(br 75
(br 132
(br 107
(br 154
(k 6 8 0x3464ad515340a364c52b13254c95aa2a4ad4ad732f14e2c5534088d27cb18684d29d25152cb6a88d2a36b18d734f15a8095785832c4ea337)
(k 7 11 0xee569d4234ef2524a1e69286b549690aa28752161a435ea103533464a144812a6b10aa248a2d16aa6c4ea8a594b186886ac5ea59d2b29daa514d55490d1a23465a86b54f546d7c13e589d465a284f9949593668a364a4850d1629b0ca2830d3caa43464a3446186a35ab5126e4c52104d1f51d288ad3cd25aa0b93b9363d29e4dd4e4a2c4d52044da75eb0b))
(br 101
(k 7 12 0x6592d44c529f351aa35552274a6b56a22e49d62854b5436ae66b6725a0ee968ca9d20295ae64a4051b29e95a02b99a9646292b5bbd495c5c869726a90d35552435fa2e4d562c7c8e96e62941475fa3f4c53463e13a328b91966b2f1fa62d04528a93292b1958ac30f33c9a25db56a337)
(br 83
(k 7 14 0x136a32a21fa96a8a7331cd53a87eac61a7aab49694a7ec0486a2e235e7130d120d3631d0d2990b21afd338629fb1751c7c1471d14725a991d4066a4d50b4748e9e431d6723d05fa1d43aab5250a32b4eb45282d55481d4ada2c6ca3628a30f4359a41fb2580834a2de65694d1b37)
(br 77
(br 137
(k 7 9 0x6942cb1296a4858cae8af509ad44a9a5745978a2bd562652ca081a9c04f3978ad434f358cb44096228f5318ac77e85c98f2f9a94747e1a47d47173677ad047aa1a2e66a4d4c58090d3a886d1d2f798b11855a8d)
(k 7 11 0x4d5512be2c66aa8a0c6884ecbcd5236a3250b1514a2a4a9acbcc60a240cbd4ab90c78e95192a1a3dd571732f9ac04968979632b9a8ad2edaa2dca32a26889d2ccac5b946bb9292f2b5722830d2824865efd2caaf86d7e8b162cb414ab931e5f3580d3c5d8a33a8a9434d128c68c74bb928b12150631c96a830d8084e8c23f15a95cbd731f))
(br 65
(k 7 12 0x4ad370b9b38fe18e594368ab512a3675ccbe26282619aa58d466f3506aab63e354f51575455b359bc2c869171675c9a32f8989aa168e9622c4991ea61a0ab48e962d19bbf45c962568f58b8c7898d114a569a23f1127a9a21ccc756cbc8ba8e6e3fcd5274b91724e9642c5aa5cbd656c5)
(k 7 10 0xc513e28aada99cc13e58a8246d455b0d12b27e5e7996eb91373fd0d3555a1fa672572f5cc7c3464a2b5522e2b9345fa858a9474ad34501629010a580ae4808a2aa47f235735114a9ba4a5c8a926ab980b16562a2979329f4044bc8da8bccd101865f019a9017e8613f497cd6a24046185ab62677))))))
(br 126
(br 104
(k 7 11 0x2429d13a0d2792766f170ca23b4596827d41a89cc813c8569cc817b94127cbb4753b131435389f6595123a9d778ad4766f1b136618d2588552746930cb141841ac57620d3e2a25525a20d55a89a4156a23ad155b0d)
(br 128
(k 7 12 0x25a54636ef0ce771722e4a93b9964c52f4d490a6a6d315368b11b7781566e77d455a22d961df1b434315354369e8b4dd040675cd5d5110633aa296c363e315de1a4b96590d1df1b3dc97820e1b578f8a8c2e9e8b4dc942a296ae496c34ee0ee810cab965b0c434ce23ac711ab9484a0c35163bca7c863630c4850255186b9172909515061a639a48ea565aa7)
(br 88
(k 6 10 0x14122c25b1f56c5c3391625a615448b868968699cc7c4ecde2e830ad47e6621a83458ad8ba6c2e6728e95a14d1b63826cf53ad1c348493aab61a12d34ab62ea715a418834743aab536ef)
(br 64
(k 5 6 0x658f553b0c435868307941a5a2869b7bce413b254d996bb)
(br 48
(k 7 12 0x46d1332d3523aef226106991a53927dde26e53c2c53933132e66a30c1fc955ca7c929a62e11a61d1c4a9729f2ec9aab61b5113630d0b14fb29a51d538419a4594d2a71ea3dd5156a662620cbb1ea9f475972110618f1d7791b4349d65863ce44358623717434c734d1c8d93a63c754e2eca94d81566e18e26b739b9562626f4586d441546986cb41a54e2a33777c6d5b41)
(k 7 10 0x11d15153ab44949989997531338ebbc22c999b88321631cd2ad4754e0a62b4d3171721a58e4ea9c5d9061e55a99898448d31d65c84264f24584cab62609bd4532ad779133bca94d89bc6d0d6588dbbc264f28d917373d42e5162e532a9c2e622a29922c9b15a37863ab5331323686b2e4251))))))
(br 102
(k 7 12 0xf51066b8898ec2c20cf2a888b1ea79a28a2bbe360991e5aeef96c341e435d3246e3aef85cc47fa1644dea172830bb6aa6c6a94546e82d786a046b93629c9b13229d3b137a93723aa7a9dff211174d89b6b86bae49b12a4dc744a9ae9f7984ea6cd7264106654eae4539e5eb111362354e22d2146e1a26c34a9e5a10a5291254a6cb910a52a9e82152a76188b3dc639ae0a96bd4d3677c6c778ef41cb64b01)
(br 144
(br 122
(k 7 11 0x8113f293549eae44a9065c8a72a86ab5ccb3f9e42dd96538654da7429ccb468a732e4e29c4688da3bcc1a48da3a6d3b0d099345ee167938ff414749f13e568ea8d11a8eb14f22dd1d27c8d1e626d963cca60a69b5bd053b13)
(k 7 13 0x1a2a08b9469aa1545468213acb5b9a4af96ea1c742655a54b541e48b21455276aaa8a366f0d0d14ad3650d0b6b856c5c6b8b92b4ee99136628739ab4626f71762350b0d2b89d54e26aad3cc45c748ea0e6e34656ff11a86a5a22d2d8e8b28994a42651b6542c34339173502aa9d024c9291b4995c826eca8534cb69e3148326a62952a714a62b2d8701))
(br 150
(k 7 11 0x1ae57d55778812e626f70185af4177c344766258bfc1a58e0d258d8c308925b0c52354e2e5368ba788b2524914e812ce45b1c18ece45ae68250cc513e34bbe4b010a77f8a09554f9aa8ebbe221ae4f86bd3d5f6abbc32cfe469511ab111ab4177d8c87869e4136f71a28ebbe221de58c75fe04dd063ea3bcc15992a22614fbbe1a9d)
(br 84
(k 7 11 0xd77bcf444cf79ac043fc6b9df018d913226b917297a166aa6c9b9726ab5def250f3998cb46c9d3f83c8ee77ccc504f252c6daf0d11b3561626cef29dfe14e35536ff0ee298f73bd1f4d87726daf0b9289ab0c5cd052580ce4a0813a536ba6e4a3cc53c75fe24aef8889f30c8113e4961661c440ea339ba3e0a6d727cad15a7577d0432ac61b45)
(k 7 11 0x1626a8b91368192c2c3be66588813464aff1722e68214a81216b992c04929257a81947968c75fe4c51d0ef98a8325858651965396e793dc1964a68bbe2213e3be17112c44db443096e35e17418684d9ae3bcc30b44455434973250b985a543bd3e26e16a0d14c2235a21066507794eaa9558c36a29d)))))))
(br 102
(br 128
(k 6 10 0x9b05cd553741146c306722d3f21555255fe13f9e841aaa1572a70a3418a3779ae46c28e36ef1fe5ccfd4e1ae29cd79f86bd3d3f77c6c9fae53725)
(k 7 11 0x24ca09829f13eb8aa260a3a9b2c29492529e7228c9f1364f9473f29c4194e9d90bd420c44cef7ba7c4db5e4a13653c6c539369d8e93f27c4f88b4d8b953ce4d77ac2c475de418834851d53bfc23a653d54645cc3264c14f89f5c87f9725312a41a24f55388318e7513214f929df1b60a7d36fd))
(br 84
(br 107
(k 6 8 0x4950b09f29c93a8c345461a173519a91b92c046aa4a53cad9a830ab53e2825050b0d21ad5257251aa2265b5c9519bcd52709)
(br 101
(k 6 8 0x183250fe1dd831d055798f3909830d11b4d50da8a724d643011164753a14c8ea027761845c0572fd)
(k 7 11 0x10131c2f8d61d4f3404ee1d44250d3bbcc899df0129a4c24e2677adc9f2128091721c40586499de3e212438eeb71fa061a6b547b96f3584a4c8b884c3484b54bea3898504c38ebf5dead0809dd1624b012b54629f090d54d6127eab47e93a4861b1d26a86bcc868fd4244fe12811169fae66a204b992c04a626a92c244963606da893f84cd573010be2e4d6404ee2e4a60eb1b56bf6e2a7)))
(br 96
(br 77
(k 7 10 0x262fd24e308ab0d1317e9338688fcce3a951de8091d11630c353e85049458e63f531474c215a80d647ecc480a27093285196230d9c65a2680d4444de6405aeb72a8611a2848c730a7d0b3509d21a4ea1d0642496c35ae42cfd1573990942c3451d0a8e8abc2cfd424db1b0617e86584b1d3f25)
(k 7 10 0x6591641b0c9d256779063bc899de04f32a1e6e836888ebfc345068ebf432a4f0165a8c4acef6181ce26772262161a831faef68886b4441c25ae24f1b40442c35969f0e61358490d689cc419dec34f91f4dc39c4c86b5d2624e21e6e831357e92786bbd46ad))
(br 78
(br 132
(k 7 9 0xa71ea3cd2b92a6c8309f8990620d1d16ef34d8b9354f51a3256b9cc27c933b9134ad062dd3620c79906a3538d53d4409a3256bd2c35d064d8fd474409a30d5389b345aa4758a0d74da042cae240b464a85)
(k 7 12 0x35ce693c34475fe35c4096268a152786cb468853984aaaca8586a1623a79b2d2b7f947136731964dc9c409432aab0c9e8f137ac8465898ac4d14d8083414294d4e2428522e53bd42e6a230c9498a8290898a428549ee23f91397d55061848f8f5a0a4a9b04d9c50a3d4c2a72e297b463a3d4cb29c612628e88397b453efd))
(br 99
(k 7 10 0x3fc409621e4812c5fe2c61b2d13610aa78692b7fc84589134f88330d5a083429dc41ab54e264a713e3aa2c4bc694c53e2655a8e98536fd0834c93e1cc8356845bcc56ce54e0ada78b713e56cbe26730d244d25979853709)
(br 132
(k 7 11 0x1cc9cb54d6c526e0bef721e26ad10d35481569a245e261fe6a98485958d11ea68ce4569a2859ba0c51d4f4e443a14a652d391ea929848534a6c3687aa06e2204d20f34e4ad6a9a4c213629924813550aa7)
(br 126
(k 7 11 0x3994c41898a3a617799427e264dd06f508529861329177ab2c25539214a67aa9c8e8954f94710a2ad95510ab3741b44308b106543984154617fa9d06434851947bc94538f730a56023fc86ac4ea9b0a63088ebbd8644cef0bf37688ff2054ead)
(k 7 10 0x4dbdcff3440ef619ce167fc7429e6a92c04475fe49c569069394e43a161a29c81266032d18a30cd1568a78671ad5aff21af553996194329964753735216d53147bbd4da29c38a6e4199627b3753d4eff1320aab2a054f0115a4dbdd0b21)))))))))
(br 132
(br 98
(k 7 11 0x1271f26e1a2ef958794049bac41de6e4eb463f1d18e1857244c834e8659076b44c9b93a799891d0b73c932ad908d50d641cdd623bc83274d568c5c4da2e77844a0e6e26c9096283063b194c90d163e23ab2c84b10f25b9fe56ff)
(br 154
(k 7 12 0x4bc14eb1196d186c5c3a861568c33cd120fd41c5d62106a3c5da2176ff80cdc5c8b980962136b14457621d113c82c4cb3735441c35a32b25e7983461a88984890835c8aa32ac501b384f95a6b9e661196979e6891aeb125e9bc049226cad4056e24288ab42da424de0231e22890f354d2f4d8f353a044de2e97ac4eb13)
(k 7 13 0x29d1322629dff651ae53b5428e3e88a5e4adfe4ade64462635d1d3ccff12579cbc8e96b7fc7c3a96b345ab1725e8bc4eda9b12f45d2b22e97c4d3611d3cd2b3e9544d9127535596b7059ccad18f93721a90c7dfe44d0d226858bbf44be228e888924ca1036547413a97c4e8b112caff42840c5c80bfc44e8b113a9534ad014464aef)))
(br 126
(br 139
(k 7 12 0xb91a2ef32c9990dad9212a2b1898b1126d19ba0c1875b1a54e50481658a34d8cb4f93719741484b10f92c4699bb4507470892e4c2154692e5024dc4d8a7135885568ce43690a3a88996d37ac91f44c26b513083dd65356886b58cdcaa0d1ac92cb73fcd24cc498f7370839bac44d4c3215cab462a2620cad16f13908c73fc9d0a99ac8356cdd13588254e628cca49cdc30a8e49a75a31d)
(k 7 13 0x17314e458c6b5d0d33172c354c29f4330e3e187010c34aac64f0d1218f9de1de65255216b88b504c380c6c3464e2c4d18f8b11de65a7c68ab636f9186a98832ecad9990254e4226ca720d6229c90ab636ff0ff3c8a744cff90889d04899ff2128854cef7f87fab6433314ec31de3de27413085ba64c38087fa0c99a6c226c79aa9d6259c092659acdc9d093449de35ccb458934d666524f9a3c6da31d))
(br 128
(br 102
(k 5 10 0x8fa36898938e895949fea728292adc22c79c95368108b4953625289a154eb9)
(k 7 13 0x2349b1fe2aa3a5ccd47f9732508fca572c508b9491d4a46531c81252b94982c4931b31d4118f1d0659371b32826cc2635c831a6d8ef9053c9df329a3889ca4156270d0aac7252899f4504992c58f1d2e66a3bc53c21ebf4189c349584989ae450e4e95a26c70a793851d2f3dd3d414d8a377c6e22252a70ef50d4ef91368b0a74992151d3c3e68e25469a9c95fe85))
(br 127
(k 7 10 0xc290962950f36191d62972569dc569251728b30cc6445212c498a4258cdcfe147374ad1d62a0c3ce3e2b69e266928f38f8ad28e9f2142831cad1d15392aec29a5622e8683090c7d2a47e4af34ea6c5691d3ccad14c51855474cd29a551a4d856c851d62a9c8b8bb8687c9aaa9c34f2408792743cc5ca9a862de671d9891d35622ef)
(br 134
(br 121
(k 6 8 0x1af334aca09a31304db5e3627479344cd95d1c2c44eb46a24696e9acdc1f56da38d10afa06424ed0536184812b23cb466b1f)
(k 7 11 0x12a4fc4c4d49b99b5c9999609b6a963336b8ad35ca1a7e27111366591332cb626d3b1713a35e66a08bb40879126612062e03c9f53f5f09da789f1af41afc4d2704fa4ec71788bbc328a72e5aa1bd2a4d88d8ce29a553a2ec851e43f8937793661a0899147939de851de95a744199653917779e6221729b1274194e35c4ae4e835ca156219641b54516861aea793a142aa75a2f9))
(br 136
(k 7 11 0x77a74b914e77b1cd519677c5c9292a6b8ef35dab2b01e59626d2b47a18cb031a6e8ea8a565650ddf1b2662ee862ed9624b330b93982a99a952e4c7436b8a325e12abb4ed0dde0ef408ef4eaec27cb18d972ad4742c57293858ae6bed789bdc8991ba392b08f1332ca735e4ef3)
(k 7 10 0x2e55a6bc845d9af2909926ad14de42f31352dcc2099ab4c24ccd44c84a91256d4cc2b7909631d0958f94e658ad3445ccacfe9388315a4ad06b9106b1345364accb5b9411724293a274f3310a33788549b45def9)))))))))))))))
(br 102
(br 124
(br 125
(br 91
(br 73
(br 154
(k 5 7 0x12d978d599c64958c99bc5495a8e97c44595113c8c9192b92729baaea313)
(k 7 11 0x475214546093b1323a8ca2a172c9454d588ccc232f54b65e45ee628b2f2ca7acde2643d152cb2118a3d52a56ce52da98652444ab248aa2296ab6664311e5c860c7491548b90ca5d9928f08e3286517d92951923252a629dd3a09132a748ca268aa23511032d56d2c1231599899c5499c445166313a387ac4c1e52d6ac465e13ac91ea8aa462e12db9d1c4ed2c1dd3a2e50196d4e1e9b))
(br 137
(k 5 8 0x26c55a2a9922a9d10230a9e9ca549a9aa0ee4d93b2fa2c4413a595512ca9d55cde424e65ef5)
(k 7 11 0x11d4548a91543d32404c18ecb48a92b54c7787bd42ae5f1121e5592a4e91923b2f04da4692244892563b171124d92b0f968568a4cb523171224b5214ec3dea0ff8ecb4f54444b63288cbc2fc9b2562224423a54a4a75ea52444a54ef0fa198c60844d4d2f8c831a4477cb62a1dcc722c11ead325720eeff4a94c64936568ad1154eb2572134774a98e2333)))
(br 84
(br 73
(k 6 13 0x1154d48accc29cf24643ca54ad8db0c1d68a1d49ba32958eb043063a09ba8eabcd637412268cd444593547e37212329e8ab8eb04ea13590c6c9d242655691b4849dc5422cca3cc7602c5)
(k 7 11 0x475015594c8a922808ab13abf87a3a730798aa3ac304895b3545423d8e60c766608dd1d2e4d87755cd6260ee950f24c89137a9c29a36870e24aa02454f28da5d871f08aa6a6d4cd2e26453c757e1133fa8a9b22a9ea451d03ad1663011aa9aa2aad6381960297244ad1aaa710e2651d3ba558711))
(br 83
(br 98
(k 6 9 0x4651b1191271b9a9e444d1b9a88ca0ea2612729e97e455ea7110a46c678f89f93b6b7a88b1328fc6d272107915b374ee2a276798ec04899191164ac74e6475194184ac844ac749da671946d26c1)
(k 7 13 0x1eac122e3d49360a54569153d522c715535495454ee1131d4f50a30d3d2fe22236bf31c30c7a55a44b92566a1224acecf547424d830f8c9c49f98e0c1a9c5c96913267197aa233f3d8850ab9fc468644c8ba8e28f2da99cc938da6c5f8bf2428abd5728d0f61ee2615ab90eac1236bf399131a519305061ff170992b4916a8ad304609bc4d515b09fe7947c7d861fe792e526ef))
(br 85
(br 99
(k 6 10 0x26a444b8834c88348c642053a4c9194547fa2e9bcb4f5445227f22610b0188a2e2276b2271b8fa6c2b66a8083d6728d3881dd5a8ecd5324853940502c5)
(br 139
(k 6 8 0x24c8a9eac90934da7226d5a454f564d44489923253644d5a27ec34ac6449890a055a4863a3048108d3890260a4e72c5)
(br 59
(k 7 12 0x45513234a491a43d3225c9956844515475925d9c52b4305451525e9fc44e2bb0898e75138b252a1444a8fe8156cd4898c35f89d26488c4d5a11c61176649c52b1907b50c278e72f64a6c8c856cde2a3063a54c4ace44993790d961e4849bc549bc7602c5)
(k 7 14 0x8f8da2ab917256a44569ea9523a46c49c566a7123a8aa341c5165691e2b5061cc4d24d2b19232126c18e8938fb141eb139a98a18a4a93c9ea5a3163f3f23cdc14cf54d5724d829c3d0162840a6a4be236709b42d4d2a10a8fa229a91f8c9362edea952b48090227b1f3d4e2c51114065e8fae4c63151697))))
(br 86
(br 73
(k 6 9 0x51d150cb1317317192b690e8ba6c3b8fe3fcce354b94b86712a9b8cf1b64cd426ac931a26354ff41828b052b1918219502c525a4e94755cce2aaacaa2913292d13321404914b89d46d92ef)
(br 77
(k 6 9 0x183106454638ef3589dac214796489d46d02630c131a6a1dcba4cc8340cb44ea36205aa25d724550120c9ac4d8f111aa3548fb1d061931128f1545d721e47526463b24274c1a0a0626f5)
(br 75
(k 6 9 0x1de31c90cd444e6af50c7a1c44f65311118e99cb4fe0f6406a72d77889bd58a730f2222793a88fa22c74c8c53da0c224a24888580a223fd353d44d573113d87fc85010d57a9e4ea63)
(k 7 8 0x1113ca648a9aa1df154091b35622910c68088dcb5debf099338d53b89d1de996384cd1c4cb1cfe254a19fc31d223fd063fd2b1943aec8ba2245489b1cab93f3258e639a8c320d5712b17226444f547d06c78c92d192730e644d8ebb20c31cc18f896b048aa04ca21c8e9352062b373cb0dde8f))))
(br 92
(k 7 10 0x48463c448791a45ddf2d0bfa399212f438889597648bbd27152ba45d2e96824c83338f7478a831d0622f5087cb44ac7c8aa1ef51478aa023dc452e25a32993112224fdeb1322296c6d1f63895a5e2a35396bd49692264a4e2e9b)
(k 7 9 0x5fd24f517f1120c44c833b98e25c870e2934ac6497887d0d2f4386f444978a6814b887a5a8522a969dc96a2688cbe8e4451947d1363a6c242930ee4ac7626514938c86f1234723e96a04256aea3a4e2aef)))))))
(br 95
(br 97
(br 84
(k 6 9 0x3cd2b147aaa3226a8b9bc6c5590d0ffad95735a082694f1d8c88ea2d3f11646cee3cc4d9fcd49f89925cee45b1445c566f1f0f32b4459a8559e62b11)
(k 7 12 0x65349191198dc5475538ff0e2f70fe85cdd1f55a447fa2247dea11f9aa231b0c288c343b8ea62bfd4e4d51142c3b9118ec7c1dcea62bfd56991118d89398b014451e435193fd35315124447f4c847d1b4b4793acd4518f29692d3fc54454f246c9bc551ec513785bd502233350ee3bc7f40c5522ad))
(br 83
(k 7 11 0x6d2a42728d559dc8b276968a9314245eab7878771df2d8d85d1a5474443ba5a47622ff07762c3c8e8ab8a8a91a4ea4e51d43d8b1fa19cc889153163e3bdfe1fec587927117378581758b0f086cd485bd49bb16d71f0ee7787762bfec63f488cfcff42c2e50d8f8717fa227510b3ba231508b3490f21eff3bb1686830a93a85947cc53492921b3f22deaa3)
(br 76
(br 121
(k 6 9 0xb740cb41366a62a2b1f152315067722a2829b94fa2ca515859472dc3c921a08b796a061ef51318794509a47d1b3acd426e3ef5a090d46e5b11)
(k 7 11 0x1ae5da7426e1e8122a4d91620576b907b1bdae3388fb5d161378da3e2a4b787d94308eb0d3baac88a3247c45c44aa2ad8a47c4b68e88c3c8cc2dea1bc47e1a47e17351ea62a1a47c3cbd61681116314eeff1361773509f4ebd68711a084593e9723e27e227ab5c21a7f3a9ea42d0f629ded68307f90d889d48ca3ac53484fa1b271116bc7c4fd2d40c3deaa3))
(br 69
(k 7 12 0xab2a6762dc9b236ab9690b7ad4c4b5113d53a1dc3bbfc388ef1f2dca78718fb5c6491a48cdd560e235c62c766f1f4455222a7ad5414ebf2d21a88d7496aaa4843acb66a7ad0573430389d48d4e93e1dc9ca823bc7c46cdc338e213a6785b5cf755a0c0b74ed155523e5bb14d21af1f1ae64c9deaa3)
(k 7 12 0xab26c47d564d92da998c3698a25b1ba99cc4e9524452d4f936f310f9689b8d8a326ca98f8f30779d61b2d1460eb3179c468a236771e620d5a518d75589727cab5cc7c15d522a573119a87721e28cab9ac7d8a43c4446b9e70b25b0f40a745189f2f88118c9f41ab5ea088a3e47d277aa05729b1ae1371f79aa417677a18f5a991f252f523e41c343b9453d67f1179a747a8f518d3a54a8cdf41)))))
(br 100
(br 139
(br 85
(k 6 10 0x9515a4a9eb131fa4cc2b5faa8c5499bd66e3d6268f091216aa2e440ab62a1dd0b4a87d10a3c91540ab45b92d4cea2957ab5c8d91fb19514553d524f5a989547e663d6269b)
(k 7 10 0x653d49b23a8c92d7aa544d8276929b8a8a4a6dea1472d1ff111129bbd4304814ea4d2ab7054656938a895454f54f81d48596d54446568fc54a8a5a4fc8b54622f54dae44f89f1eab74789d1f47927c0a6c746ca27525a8a9ea814d8478d78792e9b9d442a2a7aa054623f214448d9725113a9bb0426c77a165a7e9ea8aa0526ad))
(br 153
(br 86
(k 4 5 0x44d1110260a233521625c8f31e26f5)
(br 85
(k 7 9 0x1ee1f52f130f24e9ee1c63e951ee102773dd2a8322a8c88c9dc978f8774fc4a90af789a3c898c707359626779f8b7171899dc89b1e9e13ac78fa6c22c97889154093526b1342d0a44ca998c5ba2d224548b226774e9132227ac2d2ad7)
(k 7 12 0x89bbc44eca0ee40c4d11a2a2a9b25489a1622745889118a811b429866a545eb1342c30a431509d254df114dae48c893898b98887723e2a0df111167724d2a5151522a5142768a6189a4d2d0b94e89d4ac4536b7)))
(br 69
(k 7 9 0x4d92b1f0f547cdcd713a479114a8f512b114dadc1471f4784ac7c18d2a41c2daeab047e7a4dd7e2223e7ac2c38c46821fa3bc9b96c6c4d63e7ac2c90a5a26c533cebf110ca4688f4e8d747d563cc534dc569eb9)
(k 7 12 0xa2a6d3abb1134eadc4eaac3b9021ea814d8614eae44d4f54d89f5c88fa1e3be372d082409833508260902f55693721e8cb5c638c7498c706731a7e871f28a0eeb99a9eb135589308fcb52a9aa7c44d11a291313b114dadc9891f09f26c9377c6e5a1370b444306a3139a84792f137aab41de5e42e328d86318e938f84da3297d1457ea33589aae9e7d))))
(br 85
(br 107
(k 7 11 0x814e95a4accc3d52a9926a22e93a8a7e44d157b90b1271722a9ec7d16234a98785150225c7ba148b88c2c356225ec8ba3f5149aa48893f8f8ad23e770ee6789cd6821268d96ae41cdea0994667f118987aa5a7d29c7aa661e5048a89ed2eca931724c93d355232d113233336ac4440841525222532d4cbd62eb7)
(br 83
(br 135
(k 5 9 0xb747c5bc4c18a85234a61e46741862a64e7430f2988930e27362a54246229f)
(br 155
(k 7 13 0x1c6331d404ad2325ba444b90a25c859fa62a6a858d84751547d1b62c047f8955bab4f220cb74e982770e246842d0a7aa6a71608714d4936286923485c047aa456e8b13a18a9ac75324d55a3d48d46522c7)
(k 7 12 0x9aa231b44c90863d0e36ff2264f87d136752167ea145b9e55b170ea348f53ca16628712b49a95ac19ca031f1018fa2e53d437f830515406d6a18c78dc7c49c5d3645d6f2d08d2544a9ea91aa81d462732745ba22790eac11ea4aa455a25a9dc5c4a8c162c7e3b19)))
(br 77
(k 7 11 0x4bc4b8f50e6775bc3c31c99bde222de1e272f544431e233f0f55bc3c4d50a49a22f7a0c4c46e924051988863c6e5b4f1321f52e0e248a027d2c68ea658f1f13916ead58e5a09596ab52623b3312629d8e3e27c7a8c14990288ab47ac662717)
(br 71
(k 7 13 0x2028d176435179ca03411861dd761271718a4ab0d338ec648b9062368b0ad62c5d460ad49c5ea647c853d43063a56a4c5694c9f9ee45a0e6623b3515b190ee4a902c561cdcb0880a4e9e404ee4d4b756879305ea2347ea14548b7afaa262a6b4f15265075a89fa172bb9a9dc7e89b9e66aad0f24d5822345693e79a8bd682244c11357bc463313)
(br 65
(k 7 10 0x44487a64888f54665ec7266f711621e9cb14b9a089930c315324666627d2d6181ce1e9cb1683573b89130c2aa6440682c563c7c4fe666193f3dd02202c542c4750af745830ccc1fe73232f762a6442d015c89ac2d8a8b18a4ab0cee2642466a40ab58f37)
(k 7 9 0x1190e2809018d9012eca6c3126305013e89561932ad173499411ce86b91419c9313063a8094324e1ec50b745d267a9174a84cadc4cb1c7a9198894b49c5d5a10f3c8ce5dadc6084ea049ab04fa22ab74cab424c3fa655a878f542ca29eb5113e25d7735a0ae4ef13))))))
(br 135
(br 83
(k 7 11 0x969ec930e24b5368322627b3f1dc9f4189f49889c85ea8d091275ea444931dc49a54f2b70858991b262a09e4e6518b905db18a2a642ea74b93fe8677418b91e41e4718ec6d26c5226255261368513ef531506c1)
(k 7 11 0x20d46c1060a4d8aad13e314d54bae43b9ae314f54dadc10250cee286776ba75760ee6ba6d6e177430f5409433ba6d7224cd726c49b15526f10220d2e25d2613651c7c1dcf2935488312e20506d70f29b5d81433b9fd3e831aa8a89d7a98a9712d7b91a9b5c846bd49b0e63c9dcd75ba6412a38972c5498b728c934d89328c13695498f546addaf17))
(br 140
(br 65
(k 6 11 0x21a75354c7999bc63a653abb0ce3c9221d58218e993058aa70a24f9226082e98a3ab054e26e7fb149da3e7fa22c74c87fa22731fc90a24889e49bb049a8957f91563a4586ad)
(k 7 11 0x27cc512613e8f26ad751b043042ccac53a44d79686722e53a44274e253b5deab71de6b8c745d1b538ad22e99933210bb2ddde4a8c353a465a14ec514629d26ad0714e932bb0774a94ec38f89d30c991133e932ad038a7626b71130bb3324d5a6ba9dea1769b35c5b87aa75763d55b132265d9869529e2297))
(k 7 10 0x26c833bcfa5387f1217fbbd32ad13a6188321aef4caec798f395895405364050d25699c544d95a4ac5ddeb7121568818687d16e77a64a7133518a82dd368b11b42a9e0226c53d0c93b5c4990635d164ccae2247ca726c48449a46aa10a9318ec6ef13613677cccc649cae2eb9)))))))
(br 119
(br 80
(br 106
(k 7 10 0xff48a4c24699869f63ed36ad21645c8bc8c6bc2c33a2efb8a89f86ae42b66e24a8ea3c54c64548a98ea2f157d92149456c64116a9254c222d3f44c75fe22a91232830ce4394e51c744650ead8583d8ef3f22c6723219e469f20c3d88151ab61ac3)
(br 142
(br 97
(k 7 10 0x47bed0b1e3012425492aff085868538ee957f8fb08f368cf0d24a4abfd8e9912227d0a5c47fd24953c8f70659b9dd1642c4ed3f8586f80bc49f885a2a42ff06f4590b0d3389f8fb4299c1f889379378687780a2d1ea5)
(k 7 11 0x1268b8c74c89b136c77dab43c4ff92925648654cc36c94a1acaa52167f9137b8ff99a4ac93791508f89b1d0b23278c346392aff4c89d3dc6392a990c63c4ee3c4ce7ba943dc9d978f1274ce0863692af747a4df6bb0c9458c93d84bd1a651929d0f78da6e4609d266ff64a2c649e222c7b7fbecc6202494a77fa347fa6546bf))
(br 100
(k 6 8 0x10b3ec7d92320dfe1f48b2363dcce1719049c6e5220e170113320d197f820d0b4146d2380cb442d363fc20cee2752e102839bc2d7613799c2d7f25)
(br 82
(k 7 11 0x42c7fa171908353ca442d164a491c0537251234f8a742d0612791a7c53a0e530d12380afc8084508b37868a9c650d14141926677f94344cabcccab92533a0c9985aec0cf29858678c833c5d011761dd1633bfc3dd06459293fccf0b9283c91633a048f0677bca62a20c8f0f71dd064f91e3dcc194a140fc8f80a2c8b885919514fd219499e1ac3)
(k 7 12 0x1f68091b206160c34499c837fc947d8957f827e47658684fafc436823de16bb928ad45c5cc2e2a9910d13f155c89f5f92511e26c8363c544abfd0b022cb5194de2a3dc9f31d0a4ac357648420dfe9527e42cff60836c2cff5fc9419d7e7bc551a4044dc3545126137234f9af1518689a1612ab2cde1a42c61bdc0cec37bcb62abb10127325858c35949cc961a28cc38aafd0329)))))
(br 73
(br 100
(k 7 11 0x56c744e8f123c9b22e26c958ea756e5c92109d90c755afb00f1a49e62e91a6d6e121b2c4c26c8d27e6b175c808f1b22f519a9849b9724dd1725e372123613f358ba055afd03ddf71d5296e48d721ee2ae858dc755b01)
(br 125
(br 142
(k 7 10 0x793bc6c1ccff3c93a48501505618daa4254f2067ab9e4f7528ff354f754b0c7f9aa4e81d5531b2752e5049132ab455cce7b847cb4f756822a42770d2954eaec4c93a1aaad4b8b09a4ad2ee3ddaaa913a355229b328951fe78a9c4aa6c4e92a691522453626d2ad511e4e89578a64f22a49d19c3c54e4da451ab7)
(k 7 13 0x2a42ecad909fa2ee4a1e295adc90a2ab92ec8aab69a9912222a791768f3fc8cbc53216e9b5c91951c7fa3651de233906489728d5388156cd48aa022b5018d919485765151522a9099cf761a94898a9272b72b632122b710248ae440ab62ad5))
(br 120
(k 7 11 0x4745ba6429d86a546c29d862553526d6e5cc5c55d373b9193154e4645384e8f3374ac756e1332663a955d93526572ff0b98da524a52324abb30d4a24aa51234aadc29d4ac38ec04528c32e62e2944caec4cd3a4cade3b0d)
(k 7 11 0x40ae4ad1224084c9722655a4746953d8e42ff0a78ec04948ad6ac3423afd4058a56856a642b61ad55c863c74d55385b97261c544f52b908a72a4b78ebfc254a76196e2449f5cbf4484a911ea76196e485415cc051b231325b95aab8a50e61e4f747c74528955b977290a98eb1dfa2b45d8ad295868386890922ad16e242b73a91d48a345389156a0dff19))))
(br 143
(br 100
(k 6 9 0x22e859254d6469b13e1fa80c8d36b92663fd32475f6474544c191bf48ec2c31e47014dab47fa161f66725d4a4744bc2d3644d3ebb)
(br 125
(k 7 11 0x18e35536a90419dd8a5954160a9c95880c8cd54dae44754e1d499354a512280c8d2e3544cc748e881354b7234d895294813fc4b8a09d49963c74a0a2a4d4518cb5506ad13225d4a274990b1bc49d3b92e254cea58eaec6a8405828f528c71aa8711d6388132935474d53ca3d5a31cd527256a024b44292a798ea3d4ec3)
(k 7 11 0x45d011765c8d52655aff08eaa58a245015689b354995c9390c530e3aff1616189b5c982fd17229d870146c8c4683fd069956885a948d608999d4a50ff42d06995d8a928c9f29c538869fe990f2d55685729c458f2609dd4a8361c6442d014683bc054a11aa31fa35cff4064a868779aa9582137350739aa65722044192e26cdea5133869fe85a6576f1)))
(br 150
(br 127
(br 81
(k 5 7 0x25c40afc2dcc1468a716e95315e22b52e18b2913253c757e69)
(k 7 11 0x2532323b332ec64a3a629cc22d171658d8f721648485ab2b232c92431d5b9190fb4ac75769d1f65f9014b8405f71da18bf2429799848afc488a7cce4280a5ce609799c75764cc1d44a9a63afb10d99a650620232a3c832fd86ad0a395a732328321a8c98e4ab0d323c44898641c8519286a0c051a10661107213c4916a9474044c9234950d192320d3010693cbc68661a563aa7))
(br 134
(k 6 7 0x10a50ceb2328235c61c5de245d033517244d335d8855f86ba5c2ec8a42afd33290b724240ae52ed5)
(br 128
(k 5 7 0x13656b24648bf5194f2911b12b235392330c34bed5a2347d94e695b9931d)
(k 7 11 0x23abb0912052eb72624745bb545b89956cd52212b5b976972fd031516e1036556848a6426b6156a062a26c4cadc899861ccc34ca9c4d54148532ad8b84e8634551348adc20536b926a8cab5aa2646291761a9c1866a264ac9a5222652390ab4274d24c8569328f3544d92a90a74c21a49d13599a464aa65e20f7130d26348ade3afb))))
(br 66
(br 100
(k 6 10 0x8ba0285a6c28afb39899925a4a0dfe26e363de16bf0735289d7f897a6e2624292a749f060a6e4b5785aec3fd0b9084f62efd4050b4dae45062e27e3a137173ee4247602ad)
(br 120
(k 6 14 0x12e8ebfd0b1014d88945d0d6187eca47f93f3520209d41c953330dfe26df71d0538dc350b5fa94434bf30d4a6a84354a61c7461c5c86a3a30ca59493d4a4c53066b0baba9c2666ab9)
(br 125
(k 6 9 0x29c9917645e4280a942e62f353541cc164d24ab14338f2c353847b0c7f8738dafd4a0f3411fe6912128a823ca955b1d)
(k 7 12 0x2e423a533f45cc054e8d0a0c8e021335523453947290a58095b417f852c94538aaa0d4b2918290cd61627614733982a592bfc408f26093323141408a560cd45187ba7f412ab214c955504aa89fa0b047952ca61a0e735282a548c15c9d52c2c5293290c3429e4629c539cd4b010a5389224c8a528c8b26452946c3abbfe3abf))))
(br 157
(br 52
(br 65
(k 6 9 0x10d5fa32a70fb3263a51464d44a8b5632ad24a539f63c42fde31d1e29ec8464c961621694cfc9994e618a77f9fb518c8c305933afe1aa5)
(k 7 13 0x7da74a71f65c94a53a2c538f13253a3ec3c4c94e9f73329c4c8c94eafd1623d765321a4f9194750d23a995b88091e4aadd4a2fc3f501b098e8d53c8c4656e4f8bb1325298ab72e5e249485aec45d729f2948bab59223aa77d829d4a294a78ec045389152bfc52c357e73086afcfb538d5568789f7171e30b0de5fc354ac3))
(k 7 12 0x1733c42756ec923afb09d7889d649f6538548c94ea2d7e295765305da749f11d4056e5da95e23fd1716f0b6490d0a75291aff5f91714e52c75f6730c9858bb0f7858408f2530fe9986afd4a4351d23ac91334cc64fb5691953a0c2b441a961622e85a95e22950d26a4085352c2d7e14b1d14a53c5df6c3))
(k 7 12 0x101434958738dc744a66e95839d0636187372af1b8ebfc29dfe2dc53b0e2e0d2a70f28d96e9917628689c55215ba742dcc36a8c33aaa4244ca458b1a87214e8972fe3622a91404f2a58ebec4bd353fd4a8685bb542456e26d8221a8f1e586a58bbc4528a52b5fe1f71d8989b13a4dadc9aae452a6a4dab62ec9)))))))
(br 99
(br 125
(br 136
(br 97
(k 6 8 0x50d191225d85da5632a113d48a028ca9c26a994043ca54fe4d44c922a711b30aa2958cab44b891438994a8915395aa9)
(br 106
(k 7 10 0xf240a6c0f29b4e8971e489a469b4aadc26d19266f528e1dd76714aaac0ea9b48a9c4aa844cd234d88f26e560ea9b1ee8f2563a26c952ac47994a148aa4958ab14e662ac9b918968f3333994e29c9fa3c4e8ea9b12a48aae261b43f936950f33513f4da0506ad)
(br 142
(k 7 10 0x26c26d32a126a13a958c9230f24ec7cae84ab266b474daac255fe4cd2350d368c84ca0ca723e1d68f139aab44c891265365680f2777f9ef3344d234aadc4953613a9b558f6226ad0f2954c8a72263ca6ceaa9)
(br 61
(k 7 13 0x16e4ad01548a94a94e4ad7224229e6b1b0b9255ff2b56d0c26c8cab656831ee2e4a9958b7135164953a96e1d5529b0794dae41e4eaa7a384da5451cf71ee534aadc2dd3a4dae59227e9b0619ac643489a479650af353c8f52a3454d454d967e950ca648f215e7e47ae4548f28ca9d5b33)
(br 160
(k 7 11 0x428eac91761d536b726aa71925b89b5d94e9d121648a2a7a8506d4c903252ba90bd576a1090a74fe2756e20428f354868a754dae49aa8a1d602a925a2751b48444e424cd1348d368c9533fa2895d455d10681103217a8a7132409470f27f0a63baaceb130810aa9930863226a1aaca3a7e7f3aa0e6aad)
(k 6 10 0x4d55a7f0ab0511867ead6489526b6b0a6815c89fab4bb4ca6c5c8774aa2691adc50972568bb2e44c906ad14e71a18f58c8b9226ad0ab1ee8b9988b91a556e69))))))
(br 142
(br 80
(k 6 10 0x6755a349191a1764e5575d1562ad37492568e2adff430f7929aa184f72752b19043b0c3faadaaa9)
(br 143
(k 6 10 0x46423586a70958c9fa6292d1923ccc4919aab41234d53264cc426d2af113691abaac26cf224679298992351ea9)
(k 7 10 0xea64ab430e2ea72ba26c3ca9e6a4c52aab064a6d5626d4e29c44d1b4caac2568651e26b7055bdd413a91b3dc794caa4ef491324a895559521873718655a5464a3283569471871753cec4644853248d22c5538951214cb144891751d329b559473fd19242c52b68988b9fe999092335569011e280a248b891a55e2992664c8ad2269534a456f2d)))
(br 139
(k 7 11 0xa92ac55ab456b0c53956484a93a8a909b55a1453956f59aa34449364649b48850a6cc395861a831f05b90cb4a156a643d51a8c8f54648ca543d5229b122a1558a154878cb444d22f55b850c64a8a628cbd55ad508a9eaa14588aa849abd536142102577aa6d5a3d56e2a69527a3f8ae7aa6c4da8556c9)
(br 127
(k 6 10 0x13219c9146850aa5aa2ad92314ad0c38fcd4c990a031b0835394220d252569da5a8fd35354c8b72ac4aab45da85922eca72b456a85ab19)
(k 7 11 0x484256532b4d22ecad50c54255422563f1927e909fa47e32107131071946d040f240ab48cd048cb0c8d8f88f881b291b1342cd42b62a1014dae44dab44daad0a03f23d36b9136ad136ab8f822c9421ea71517655c6426e2a8d50b245082055a5b15a69152a18a8a72b4a127295c7e32d5)))))
(br 83
(br 127
(k 7 9 0x4d456bf48eb1447e6a53e428d1424748fc851a11b212871d23b0162cb456a021aa5319e3e15b0d40480869a088b20d431da1c8c6a896d0e3a50e222651d3548ea363ef11062868346a724455a15d8fa23438e88309941ab5ab19)
(k 7 10 0x48c4f94326ceb110958c9371d14211e51cce8d89855a34508ab89b562e44c8fa4ef107956c6622f52528e91309956c5e8224c8d4a449a3f1d8c834c74908ad4752e24c8ca631f55a64184718f88da6d0a20c6749a364623f2311a4cc5c8ba462663f1d78bf43f4c52a4629a63a226254a193cb412aab4d87554c8e2301))
(br 137
(br 85
(k 7 10 0x62ca4215425698b4111947454a33110d58895b353b94135488c6c48add36f70993253650456b26920a8a6647351331d15ac98fbf4244c509b2dd222dd029528e9ba4286a865228e6f8884f9929528440922ad25a204915b8a64cca88eb2d64a6e2ef5)
(br 100
(k 7 10 0x3f49d0f538a32a125a7e9ea9b1327ba0220c9f7a8f57e81cc854ca2efd24a14e2ef54dae44e84ac44f54b830bdc9949893404a09498bbd536b70c622e8f7e8a2c447aa5d6e1ea7ed053341891c7d010a09d427cf3518bbd536ad)
(k 7 11 0x132ad1fa4184cbf53609b7ba4c24536f55b88ca4d528d11d7ea024a5ea25a811be2216e56cb48dbf53297132468f39389391b291514cc4488bd5061024fc44994d83ccaa99123409234ca6d5a47449c44505e6d554837c444d92588a0448d114763244523475361c42f8a67f79a6576a1)))
(br 77
(br 128
(k 6 8 0xab28448d7255c7d1d11f558ab27ea1919232dd17112222ae36255254451d8f91f0754296e3ed3c55830a05722acb74ac9646c9)
(k 7 10 0x508755cc448f855c7e3a8b85dd045ca7c4963f1d91a6445daa24c3dccc22d920eab978d0c9295a5c9571f0c95695624e571788bd48da568b89324a8ba86462ac94a3a6aa861a2b45d841cbc92c8e86a10ad99aae22f724e46449b263624e2e49456d3c2e592939182ae3af111a2ac5ca34f14ca3b2308555923569235cb263efd))
(br 143
(br 85
(k 7 10 0xc92b49511d78c345d9928ebf42567205378a54a18e8956489930c9556bfc2a48eb152628497a3a95a189561c0490a6a44450932f186935234a093513246a55871923ac57f88eb160249426a814ab0c8e99230d1d31632474c956a65fa83)
(k 7 10 0x1fa3f5928f1fe9d0c38890110649986ff938ff3247fa6632a11324699249c8d50888bd448c653d592fd4fae47e87924cc34b90150aa4405862652e18cc53f40797ac441e6227fb5586484c53f53319418ff3f592ad))
(br 71
(k 7 9 0x48c83246a10938bb245692e24d23509e30d050a4ca093e8330dea2a42dd9278c9de711091986a1888b764c04a98a1918ad07179a5c79a3af10c32331d4c8545e6a96aa861a48ca9034c5d92ad7e856b260337)
(k 7 10 0xad7fa5c25c8b7fccc5b8ff4457254a4c9b9264b95a549115bbcc2a51950b0c648fe388f73fe3244429b24811fe99111388998cb0d4248cc90f14cc3427d163c533115c9114347fc6486a223fe33411fe8898a64a3333232c3568c32462469956bf418aab2b63b0114248d5613595a65721fa9956c366e83)))))))
(br 84
(br 136
(br 95
(br 82
(k 6 9 0x4d1c480d043b9013ce7e3cca72507baae669194679a643aa0220273978631dd2b8ebec1dd320ef194886528a8d9c52ec3)
(br 58
(k 6 9 0x1e6990ff2030b5190d9189979d3c435459184b916ff5192127f45073268e25ccd5e74121a22d2b7f8971ec9b79ccc9a899cfe8a4d49fd165e27f333d8959e63afb)
(k 7 11 0x80cfc4e9512765621a4ebdc99bec50bce7f250fb47c548a83cbed199989f2458623de73513f7993f809333dc79a74809e73f92895becf73cc799566a4cc7bb0c61bee2a8111b1e68f3fc30d5a6b84d799566a1eeab434a8bfc4f90f27d5679a764a186799e62a99)))
(br 125
(k 7 10 0x23aff23aab29c24d3aad15a8087b18c939583cd95233dca58ea3c959171ef1d4ad1e5389356b5422c93514ea257254d65e22f1526a5d04ad26795b94e753d89143c9aab45b8934bcadaab9202488916a8771569923a95b552a27eff27f1b3554e21c4ca9d5ac3)
(k 6 11 0x9f2369f8ea52c04355eed712b478299014da04d55c98623c9f8535cb5c9b5594508ba4dae810ba9f354c350c8c4aca76191335def191ae354958ab9fc951729d730f)))
(br 80
(k 7 10 0xa38790b4f9ae24cc32fde7252027f8ff23d2a4051527f255f91b2ac8b92a9fbfd871d22e998fba481dde6ff908f322efb8a826e53499360ef374592af3868ff21a232777fc7c48a9c8ca2a21d178ebed86d5)
(br 73
(br 125
(k 7 10 0x1171fa56a0228b21495fe48456bf5258bd04485fe46ca76198a5c8979448dc648d4895b3521e8a92b8cb54399fe6a94e7b88ba9e363fc9d2ac558953ca644a91248a343dc799ab556e07755a2c9d2029087126b57a0c6d8a1567723c8d232298ee157171dd8a5691b539d5831d)
(k 7 10 0x2e51f10d6ab5c8e9aaa72261e7135c92b27d1e13eb93fd01539ae8d21a1e46bb062e11ec18e9ee23a56c7c8ea9dff190778993648877226c522e8f26e3a47541808a0c5d013ddaeab18a6b8d54764a1dcd7315323fd4e29c4dbde2f0f))
(br 143
(br 59
(k 7 11 0x60c750123a14e03411fe8e90b202c313561bcc998e6798ff405871d9b90d0c33a95a79bfc4358701a0afc8e8d5286ab92b8db0dff1905fc949926de70f0731828f11e4ceaeab8e9aa15a80d048dcd48cb541aa7fd5cf260c7586fb)
(br 38
(k 7 11 0xbf186fb1fe90a1a1ae79afe4a23c7fa1a4ad3f80afd4b41141458f28c9564bc95b0df6464812332121a21c97858ad3cdff415fcd41f6c31f6ab98a021567fa2d8228c29a7e8725c6297e8ba08c311ec12026088fa0afd4a2ac4b956c3282bf4cc7455853bed86d5)
(k 6 10 0x22e3abf7f91d7dccc45df655c4c35c8d9a9aa1f69b21622e3a972ad8a3ecab235832308d3552e8789910d40933415fbcc236977d88da5c80a7c80a3a8b5f88d8f2991fe8d3554ec3)))
(k 7 11 0x1ccc130cff43c2e5aeab20240492a02c38588d7f846c947b20286b0de6bf23a11e55c74d52988d3549ac74e645c6a89555c7586fb1fa7fa028e913226354758ebdcff40682454a0c34a08992947e9d636ff0c37e9e67b861cdc3ad05ff1d5f8f31e6a522ea094a17ef34cc761e0eb410c38ba2b35060aaeaa30cca3de821574344c5f982730738d956c3528730f2c34cc748a89146c53c751561b55f749)))))
(br 134
(br 95
(br 64
(br 154
(k 7 10 0x4dc42a3e88da4429ea2666e792562dde6568832e6223d4f327d3360cb44591f3c91f609ee47e7e4446bbd42e5362e4c71fa28f59c828e6156d24830b77fae65b410d728cc320c3f96ef31070b4c88dd954af1)
(k 7 12 0x30d2313761a4b0b0f34d8f35b9371072114b2514a92a84f52ce4fe6e3cdaf1f85d0461880c2eca2734113685a864a2752d0c66189b42de6a18a89b2dc9d26ea113e1e5e6b97a94342c348a1bde82284809af41859bc3ca16990ce3cc677bb0d4b291ee27d01282f325c4bd1c52b5c8dbdd361e27b1425694ac39392b15a6bccca0a0323282f35b93f24299a362e5019f9ee46cf76bd044fd2741bc61711))
(br 79
(k 7 10 0x539861e2a734982495431d0a7568938f33c6167d5c923216c328685937251232ebd44953685a15431118635de647ca094123ef19ac2c8f8a3d05eb237e8f521511030d05eb230857b9aef34da643983c9829b50d0628586a5)
(br 69
(k 6 11 0x1e2694e865155431d0852744da566b9d5720f192c7430d0e85c0543112467f8f5858519871126aff2de560752751e3cc45210aaa12ca88a3e5bbc63a21642d7335173112dc88a3a85a0c88a8dae99)
(k 7 10 0x29d5a24a53add3a50c742e497568a72e4751a53a2acbb4ccf330d431114226679a16bb20cde0b7568b7a98ff44478c7686731fa50e168353878c647f055a1616a161a946b9e66195635c90a82ff1e2a0c2dfa1117b9374fe1683099bc54af31eec33f96e99))))
(br 80
(br 106
(k 6 9 0x971e68b08327e867f24624e1e4fc9c0ee45ce66e79c2c4f9e69b12e4588f29e4e10640883236973b87ace4713cd17378584a93e9722e32c3)
(br 82
(k 7 10 0x2867708ea6cee6f0774989f4dc5c27e4e859298ca9c23cf33f829a9e1645d368b11d42cee42c8ea824da324fcf70851550737859dcde42c3fa5532bb1064dcee11e53bc425d2a45cde4e26e7702a9de6e8309719ceea7858771063dcee971373b91e47c5541a2e32c3)
(k 7 11 0x12713e41c2c7a90b4290f22a6c9393648c454ef3785aec4de16c309b42caa26c5c9770b4282ad95ea42c27cf53f89f3ce1628287bdd36b90c37ba4e27cfe20e1613ef74daee529910a4ad0127c9b969013cd0b1ea9f9192b136f312a228ba9f7888128693a327b0f1409193c4ef0b078974fa26d329f5d853c8c4194e919e32714f0b0bb27c8b7a8bb4ac6587110aa12b4652a995d91912a232952aa65871d)))
(br 120
(br 82
(k 7 12 0x45b5c22d4e040936668b6bc441496bcce2e859e6772224c842cee6f2653612b1f44425533236baec116836b86ba57412560cb41595ae1953f17202b28718fc751e0ee6f1418fa2d361368ca4c8c89f4dc7c50e3e24e2e7753b04919064b88b2329a9de6e22e859dd4ec3)
(br 76
(k 7 9 0x2161fa854fa9c4d89b4f888a0c2331d8f9aeab4aaec6b89f9581fe4641a7dea4d44ce2e7f3f479c2cee0834fc9d170753ba2f410aa29d2745ceb114dae424e3a7987921e775390f2871d4d849c743bc3c5189daad2623a954d667171ea2caf54ac8daeb7)
(k 7 9 0x13345c8badc51956c10a7428a72ec3badd3a07949adc22dae539a52b1d13626c3aa9d6e0f33313653e168111d539236badd2a29c9d2169f13a4f9743b845b5d561f48b4f893a2d174d9271dc9f539d57311)))
(br 85
(br 64
(k 7 11 0x20c4ba2e4fd6e8f13e9b216d7216202772028f0f685a0c858793d56ed794856906c19acdc35c9b94c3c2548f5b83dd17899ec9f4d840626b726e22117569767b1369f15ac39acb450c9a89f26617133b93513542e2677568fd0ef350779aae5062b4bb22f3918289bf426a7989add1e13210af75cc2c4cd453c891c85ea9faddae29497202792741e5ea45d0b7bae445d5a45d3e41b053741)
(br 74
(k 6 10 0x3ba324d8779aa64d5246176773d66a6a9c42dc9b4c8b2c8daa8ec8491a520ee4d9c63b01080a9cd744d6e3553624b3f266f5918bb27e99c763311)
(k 7 12 0x851d5418884dd047d6aae410b2d1e6221e5aaad23a88a742ecde8b94e5248f618f214e61ca42de6e8cc747e8ad7fd0582a524288a1e26e5a19c4dbde822b586226671ae9d222795ba644c81fb3734a9582202a51012dd4ac15386a9373b891a17377aa0d015c80eb41889aab96ba2c10b889f5721dca735c7f242a0bf43fa6d329f)))
(br 75
(k 7 10 0x8fa328f2364c9194b52aa713388a82448a5388619372d29496a829d40932bb222095a2e46f512a4c9032d4791112d50502f54dadc3493e2149f16e699688b21e1ee5a4d4853d6829b4089f43c22c7727e232d0aa429217ad05322549f0f34da04a0c3c908858889b40cb5aab9)
(k 7 10 0x27495354a5242a09273dcd788a641fed50aa1dd113fa655a2228b3dd4ac33042dc4db062e27c294993badc4c90152a6e82136c14744d8a55bd054e2941bd4b41102990771253d5029ba09aab923a494a752b05070f))))))
(br 139
(br 74
(br 125
(br 97
(k 6 8 0x1fc1de3629a5c468657e8c18ca3c449ea27eff35632a70ee7a83a9dd198e91948aac24448aac798c855cd5fa3d5111aa88994fead)
(br 73
(k 7 11 0xb731446d822656f1d1565c96e2366a2de221e2c5528c1156348f14cade3a670f122d56464a560911137355c84aeca4b65f110f146cd45593a909824649b2629aa737378c756e752b42a24ec648ea5e9b5593525e9b5c9354755a26a78cbc2764a485518ad4c9098278c756ec9)
(k 7 11 0xb7142a503c55196a62f55bb540f755cc5eac91aa608a890a157254c5ea9b649cc2b536628a508abd536c9a98c509137916b7348b73245b99269192a1469512229b222524f17aaddab2314e0d31d354f51ab115b864a74648c942ae45bb55361eb353f424248c765a1aa917a94788adc8ca3ac5272908734d4f5a8b255713)))
(br 120
(k 7 11 0x42c4be2285a6c20485cd5562173509cd663efd52b147e9ae7a8a12065224ca18e8933d59224d4e1dca126a8e9294761e47d3735dfa9352b047a9262569b1aeab4c90b649274d43aa6e22b92467a9261dd111378ea4c48a1ef5538f54d8b2a3a930ee49bf511111498fd445462cb1191bd5aeb7)
(br 122
(k 7 12 0x48e566badcb9048ca5373556e3544f91a6ac8d729718227d72a116e9ba5a246484f74b626b7488fd4652d4f899242d54455a4b5236baac5c8b98886baddab0f10b9b881262a889360cdd5a08aa8ea642e52811168f5b91f2228f44c48aa24555188a6d7222719226b7131969113ca6c4ce630b29254cae14c8f9989abdd3389d4556c9)
(k 7 11 0x24492b2450c74ad1829691d50c64234a14998643cc95b8c132461a84508c388a5d1f2b246878c52de6e3552d285118ca9c55921474c9469214758a1928d354509831d23a9cb0e331f04ba1e631424dc8c8ca468792343d9293958930b996a2297172a105bc7526c92324a4d54748cb265a4b51932622ab89bdca89354755a44c2ad863051b1f918c31dca8aac60956930c5a6a528ec7e32fd))))
(br 79
(br 92
(k 6 9 0x97284ab26e4b133c44d63e23f3578849b5c9ac4c919e31f64bf412ef143d260c17ec7c95a6e4625c5468296aac7e8c19ac8e26f5)
(k 7 12 0x44c8c8a344dfa8f08f7eb5c284853d6a63f4f591a269b11f7e8103493ca6c1f6a2ab7a830a3efd25a55bd626ad1fa48c5292940a92f147815a52b25fb490325fb293c54b254d815b49649e2fd6b92d252a11fa26deac914247dfa7aaae263d43c4e70b156fd53b043f63e3f51e0f578c2c214f578bf54ec3))
(br 64
(br 92
(k 7 11 0x126971417ab241ea7eb2526ad0f549a84628c97e8b199c325fa8f8f8c5192fd14199a424d4c596bd6264548aa4296bd4fd0c990a2a24d5a485eb35115a79eac57d93d0939ecddaeab24696a1e24d1f12fa49238fb25fa12b89cb44895a45657232e22364696896c4e82c90f30f7a83264a7a8ad3266a611219a9ea751ea5092715096c866aa0b15f69b)
(br 86
(k 7 10 0x9b2843d5ae484ff3f63e4d49abd49a8854d682fd9b85065af509ad24f5a0bf626ab0a4a3e898a324e6f357ea2a2272d4c5151368a89b98d4c1cc7f558c14990b51cddeac90c3478c54d526126fd126c52de6e1eab70ab90b1427eab9abf626fb)
(br 91
(k 7 11 0x7ac4c1d491458c63d6265053549bec25a7aa5c4cbee560c6fb3c4899137aaad220f29322a44deaab64a3c495370fa3bd25923f5e232451bc4489324eaadead70d57d8c93c4fb1f7133b864bf4f11354889d64bed2613a6abecf18890f24445516c912e2451a64cac52592282a5a7e4ec954978b5c959225252964c4dea9b)
(k 7 12 0x50935789fa8f0299dd8a3c48d272fd47bec24b0f4d847dfa27afd7ab2464a6c24a2266ef17e9ead751b043f4899f647dfb391ea0d3734f43066e7da26f57eb251e0ce4c91efd42dae4d4f543c505ea525417e88fa26fd26689bd65e47ca10a6f585b253612d7db0c3f63e4da2608d49846b0c933b99df7391264dc3d8aab))))
(br 125
(k 7 11 0x2a7190f5489495290afd0f591ac73512157632a123a3f4a1648fd5389b29c9e93653bf54ac114e2944848db05271d55b142366a888f526daa4d49b356722229b132c54d6561fa214f59aaac284f5a988a8ae8d91a6d92b90c97a84e9aa5ca6d390f5468f5445aa910f54db264629c264a75588d0d6c95ccd526b7)
(br 107
(k 6 8 0x50b2556f518226ea526e265eab72e5e225278a6eb72e5921ea91264429ea3eb247893d26b7364ae556fd)
(br 100
(k 6 9 0xab26e14b377e935464429ea48e3efd559373d56e8f0de5288fa95fa5ba6c5b9fa7a8b7958fd42e3e3f4f548d36b9)
(k 7 11 0x3fcfd1729b0b97f8c51d48593642d8aa578c7c465fe315fb370fe6296e294ab7e8b92ae3e2226aadca107aade6e464f591a346a91a12688cd458e6af55baad4e4645bbc4469ab234da447887ea3cc555855c64b7156fd31485a866e0ab5bbfc305e246556fd53c7491a6e2858226a971ea9b5b8445e29716e4dc8d732b)))))))
(br 79
(br 154
(br 133
(k 7 12 0x1825cc7c29d72f50609cdeb191418f9ee2828cc7d4e6baac7a8ad0b9939eef5898ad0eeab132b98f81cd32ad0771ea73185323dcfaab2e5aec927e8f861c7e360a0bce235b20c7bc9491bd50219ca7116d710692bdd5647d1114e20e4ef55cafc132950971dd32b98f893a0c3e932b95f91f23e306ae832227ab0d4ef1)
(k 7 11 0x30c326929688d25c4c94e609eeab0339eeab3e932c97ac4c5586344c479732764889cfe320a32652abb2e45cc9de2324ab2fdee2b45d87526d72f11723dd36bf79c44081b0c7e461e2d717392885a4afc2fde31f8d88f8f77ac8c3e8f54cb2626fd))
(br 144
(br 83
(k 5 7 0xbf24644d2388bd4236528ec04788f19493b3d646fd08591878b0d4a4f6230b)
(k 7 12 0x3243c5763c4f35fc44285ae2029b10142d92d760841b252325c42d9288b5d7242d232467e892c7e16c924685c457e8b17e26cbf0bf4dc45e62fd233549489fa3493a6e47130a12fc8b4dc45ea26c136f18899292c7c79afcd7858bb2b424b1f64a46b911f64a46bf7ea641e301959198f852a344c94afd042a851f4093b2371f52c2c85c457ec3))
(k 7 15 0xc9193011ea23291bd4f15d9725fc447a8b9808f33c4b9354f588d041364551b015f8c94543d64f115ca2c0bb8cbd62648e1e17ef31762829b5cbd62299172609925f8b9326022e6220d57bc8d11878049a3646b909b94afdee2fde71524664c4c2e53711a88bf3cc404f13cd7311939111115dbd45f982f78cc947a9e23c42fe3a88c9c48cf152a3602c3)))
(br 74
(br 149
(br 125
(br 91
(k 6 9 0x474192638e9dc45646f51720f27b7f9516a87b99899a3a0ef33b2bfc99b54c626e4711135649196a89d35521404c18e834a74296694eb245c9fe6a9e62293)
(k 7 11 0x24d8b25464479371d0f247893444fe4448aa32889e48ea6a88c6d2ec301829d8c8813fb25264644766e7f6188d91d4453ac935536ad18a9a9ee1353dc452e22b2312f114dae4142529931519212f1f6ac66467f9159a878cd4247578f9ef198e84ba6d350796a9266191926e475725e3549da189abc4d533d1e22bb))
(br 97
(k 5 7 0x3cc09752a36462528ecdc46c8d43011115291a23e88a952e080cb51f2724e3b8a54bc6542ff)
(br 146
(k 7 11 0xc92027fa3421ef111aff49a942467fa227f223275089d4b8f122280b242052f232470f4dae4938d58c8d525a812952e232ff43c4bc45e224678c4488d4488a3b2723a23af74c94b1950859622f524f0124e8cbfd92bb1fe3d47fa0293918938787fc44949aa48d1935622f54b860a531344427622f34043bbfd92b7)
(k 7 12 0x20c5da843cd922ede3110bb3dd06ff0837f9ef0f23a475922e48caddfe4b4f10f34bade228b0ff468a1324975c8d5247110ff20622a11fe35622f109348e223d626c95d8809eb2312d48e229707fa7622c95b8ff2028a89748e22b90c98aa22b7458f12267f8799fec93c6234b050bd6267fcdc5ba227fc8d334f11d176f58982dd92f3172f188823d763256f1d03da5d7223d760eec95bc45ff33))))
(br 125
(k 7 11 0x232691267acd49b845a4d6ec90ee47e322dd9246c61c7e6aff14a6496e50e1e7f861a9c18c8b968ee49add121dc3b9270f4d9352dc64cec2666a2644b9a56f2d56c7430cbb3b8bb7a8ab25cc912e7f568bb1565cd9c789729729d3614f3bccca1c3c318779994f4989b91cbd6f11)
(br 97
(k 6 9 0x1de3a284892b4629dd197fcdc7fa5a26aff8cc7c129a7c054223f012468cc6c80cb52e23e91c050b07b1bc8c9ce7e3bbfd56a7)
(br 83
(k 5 9 0xa325a458ee4990f7aa3448899bfd2345aac5291a10aab4cb14c1)
(br 76
(k 6 9 0x6487f5087899327073879dd36b92a296a7e26d922326735d42bb21650e221e687bd51a1dd92b71363d66e3246726e8b216348e2309ccee26c7ac4d6e3d5aeab)
(k 7 10 0x899ae9326c1dd2e48cf132536b90ff9b8649dd2e6baac3badc1114ebc4a15d84dbc56e23afd3fd56611fe1fef11197f9eaab9a89b2ecb723f0b23eff64879c3d0b1725bbfdaa4b47a85b9929d4dc3c185765b9364fc9b2deca49cb72ca6aa6d3af188c942854a42cff648d71aa46992971929b5c89b22242d92d75b88ea027fcdc8890b64c7c85b5d568b))))))
(br 136
(k 7 10 0xd71562572750b0c35d46538ff3c4d710b6baad322cb1d146c94e8c935d2350afc5384da5d279584b936f17982fe164da5ca7a4727649aeb91365588e9e69b29cd77882764a9b1ae1d536b964878a17430c94adff3348d7e14b3311e5ccbc5cc8df6b7)
(br 127
(k 7 10 0x192c126eab0fba489bc750196adc9b91d0ca55b24a56093714b1f61a845045588d4bd95358fae42951d5589aa34d55c89d2949da5a8d13d8eaad6ea70fd429250c985a15359d85594653a3448d338eade5a58cc314ea315619d46c98f899067b2a3485a4f1d1554951a554aa23f2731b2542bf)
(br 133
(k 6 9 0xbf1934f35c464c96b88113a4c946b71333510651b257f3b0c5504a517e5c84cafcb9b19e735788bf0a1b5d0650aaca19e64cae5931f)
(k 7 10 0x264a54545bb24558651dc935b9431d0d78d846a9c9b85ca354f3b14353e2af591853cec2fcc98d9377dd263afd09b2e4b71367dc8d9215626d275099426d725594e8523e2ad02c519253986a59486496e628c993d744dd4ac30892949b5b8a72acc514ab79bbee3b01))))))))))))
(br 106
(br 120
(br 99
(br 125
(br 142
(k 6 9 0x77aac538ef1371f55a6445cef5595d2556ea1031a3e6a0f6459b4958c8a11ea8c916955b88b77ac48f877a26222471f12377c44399874b10a50a23333c8aec7e12a9)
(br 136
(k 5 9 0x23e9588999aa45385d508bb0929de3db189b23ce25d54cf44194e4a85ba045ba55432d)
(k 7 11 0x54c7c4d51aa68b114e5bb165b232565d96e4ac589455354339918832edff1905dcb5322147d589474ad4247d2d08f589532b14e508ab6896f4791c5408d26aacb111aa98f9154289cc64ae8b72ac9430c83a3a5715508ab26ab12ddea3143d52a3d46962846a326750aac3fa3220d8ab116250834a6ca148ade5b17)))
(br 132
(k 7 10 0x23a799dc548ab8f84ad1aaf12eb141b141e72d3d4969ea62cac62c7d621e69313749cac4692324e3b1f54a3c4ac83468b7488af4c8959b4889258fc75529b0f51ea3165b5b10661cde2e14d473cc2a52737919473fd1111e3165a1068f46c8c24c7554c763ea7)
(br 127
(k 7 11 0x254c5186a9162544474e55e8306b2ec93548835889318a8357c7c47da23463a4ad43286835796e265769b068a4c30cf72b2624fe4a1873f3467a9103db44c34ccf29fc75521428b11945a0d62ef27a314ef50e5a284b19c8ef47c8cd0d061de6750d222471979888a5b4309a68c7e3aa7)
(k 7 10 0x11d133479064754eb11638ba460c57a923a7c5c969427a8f5adc9d4e246b122ea915e246c558a0c30e2e314a991a9e6e3142468362ac423cde525112bca661aa6562c488a3aa912621d8658cac2acb75088323a95a2d6251c61cad1d54c8ddf05))))
(br 84
(br 142
(br 101
(br 87
(k 5 8 0xb735d166889ebfea66323ef3048bfe7a4de2ac3)
(k 7 12 0x11e3f8752253f37cdc689f612737849dc2649d2249f9d612d71092384c91637cacef2b84dc4f96c6f4491f096b85b0ea1d50f37cfd4eb107b25df63fd168489ea2e420931ed3afb22a99a2dde29c8b0a79ebfd099fadc538751ed2e07713e719e913350ee4bcac7fb463626e49ddf0524eff458224754bcbc3a9120f63fb46664d4d18acde1227a770757fa9e7ec3))
(br 87
(k 5 8 0x254d10d18f9dc9b09387a12d729c344ee50cf324dae45d365d23e4d9ae9f)
(br 97
(k 6 9 0x9b849d5dde770b4ae25d92a6e26ed145df61264f8a321e86792868b0f73f77a848d9378490927b3f4292322f1b14b3a8f637cfd422249f484ef0871ec6f44cfe22a7)
(k 7 12 0x2547d8fb9da3c4fe7aa714e26ca743e7e26d3a0ca26a3c9b29e131f10922d3f4ad1e4d92a22cfb77891bbc27b232dcfd4f1121248df635c44bec7dbbd26112fb07348e7ea71239fb5c85a46ef8887da66ef26651c5c6b8f73f50adc84884cac3b8774ad3afb35d26256fb35e2223c9f9254d9256892a8724a7da1224d2509d87a55a2770a384b5e3ebb))))
(br 78
(k 7 12 0x8798c1de4a12f2b84bcc35cf3478d74dac4498932471f15649bec204e6a732e1e42447936205965b27e959bde6c522e7da120e6a71239fb2e1e4952345c2be2f096badc888fb1974d8c9110f33bb2cd726cab2464d9be4a0de4ccc6420ef232ae9b212cb212d71e4919366b9be5611e43bfc484ef0b07732e4b0f45448e2a92c25a2bb)
(br 70
(k 6 8 0x4143bbfc82921878a78abcc82a1232ca7488a71239fb2e1e49492c5c91a2f096badc216ef3b88abec92a2aef509091a2912369f26a68bcd4e4544868e9587726af38cbfc95c1596c3)
(br 158
(k 7 11 0x1113fc7fa232b12b4fd1ebb35c4fd96539a30f0cb5d9ae17657bfc57c442bc558794e4a32c9f20b2b048d75970f35d1648c24d5e5dbfd0b6887fc3c38c5487c64154875dc45f63fc62bbc888a113e778dbec8291148877a4f054fb2d865d)
(k 7 11 0x22a4454b5110e47895c3d2621e79b14bb8f89092f92c3d056590f1869135c9593f1be4abb8895429e2229d96222a7122cb618932949290f90a458b1b1862d8f32dc9ba56c33b8b726e8f87725e56c54984566f2f22a448f362c951f11e30cee3152e6bcad970916e5d98642d15426922570514f0f16f09498bb257052569fc3c92a327fa1e43c5467ed791c25974d)))))
(br 104
(br 93
(k 7 11 0x25a65c64ff0af8e8a19c47a95e659fcfb0f26f0b11f8ea5a23e65c75fe23a792bb5111da1abe1e5742ae3e1074357c761695065a5c8aa3ad7276ac837d05598e9de1e09fb5e4697c2432e3aff4d865bcc8f9972309892e93978cb91bec204ee65c3c57a3e10643cdd96ff8c81d4ef4308148cef1f2461dd1e3d4af41cde169d)
(br 87
(k 6 10 0x22e8ea948e8a320e2e9d0a38c8814768628c274ba8362c3c4d92b4989ba565d4188ca3a316568329d862333d05d8c9364a8554cc7450cc64742067e95c65069d65bfc29d464dd0623aa129d870b)
(br 97
(k 6 9 0x1d58a48bec8ca3a849462351b1971d12d9bc24a488d50c2d22a7119799068e841a3b37849194751546d097d8ef518ff14d94c2c2358b0910b2134d36c5426e7d9de779d90b50c7522a5)
(k 7 10 0x10914a46c3c10679c247ac3d1aa310b4a485d3434cb4da0a38f9eb0b1eb0f24a4dc933d66a22e919a65b0946a447a8b648c92bfd0b419097985290251c7c91bd61e9d23e8587528e8ba75f60ee7abec1dd3a4bc7e1eab))))
(br 119
(br 88
(br 78
(k 6 10 0x7dc644da2e2849b998a132dfe254a126ccb46df71d12326c41a84948b791b2df7152568e89b20c7d13620506fb9ec44958952849593d93a467da78a4cae2e136a10b78eb2e6705)
(k 7 10 0x1364598c8322226e2a82826d071132eba7d1f64451613e8532c538c641c44fb3d2221f71f444c619c8b4185bbed971d1ae4188b2e91f08b41c44da0834aa843190b33c7c46df60534a9134345c463a9707d9aa568c895c467a46c8b8e8919f491a4e1427d9599c3692345d2b3e893a6ecb8ea2e0a0fa9ea4423317ab8678fce48fa3645c7616a3))
(br 91
(k 7 11 0xa1121255431d18a22f2d22e4ac7542a3095508a4a862e25b170a199a7b1d7f87723b11286164cc18e5b1709596c444d95626e6648c9ea871d31927157da448b9117d852647153fc22b237dc4451e46525558bc1426e2a9e929486ab0b488891432127e32e669527665a2259266284ee4d88f32c9fa6caea24b2318e833a7e284cb1bc8dae9d)
(k 6 10 0x2469d3ba0c3fd0542e7a0b6732468324cee9121648c96c5e0aab0ce2930b285119f845cee449a55b969563ed0b445150658a9131d528338c52854eff22250c2d46c3)))
(br 79
(k 7 10 0x47d0f04ecae1287bcc958a77d8fb29d4a3ed42c310f8f884c651e12b357d89a89aa5e32996590926536bb282197093ee3224e912bc8b4d835ca77ac9c57a6c1034d1ea5a3686ba0d3b198b85d1067d24635ca732e3223c9b32c8395c243991731947246cb5d8f54bbee6ab1)
(br 74
(br 139
(k 7 10 0x25a970838c9569d106579fc4e88f25a4ea0c2465a4ebed2e0f59aa0d5e6306f25d3a25c2e8a69d7a895a728357a6c48d4e4b49d559464aca323e95a0d5ec50f51232d7d8a726cd799828efb489af2d0917d9ae35d369d91847632a123a48bd44ea728ea6c888a17ab5d46b7)
(k 7 11 0x91adc50cb7316ba3d45bb5c4eb2cf34464a234518f532d3ab73154f0f11a4e84ec649b5d8611964da756e21e48a9d8aff0b72ecafae93a8ec2c8c9054691d43d324953a24b0f11687a4b05628275f6972bc4150f4584ec65f66320a3ee5ac515e22c7abed2e25d3a9b5887dc448e93a7121e12f257f84192e9d7dc64829fe12f2d0a69d7da6d772b))
(br 139
(br 69
(k 7 12 0x10942c41bd66ea5256a11365390f6b89111a55a9c7da3a9b0ee1bca37ab5d3ab710b46506122894648ebd49189f8fef546506fb0a113526a5cc72b47848e57490a34be56834d90b2dc9b23af523a474fa36c654eb112348851a445885d57946839b8912bc1d49184cb487bd54e0a54b9364b506b105d41abe562dc48c8c55a0df6c5)
(k 7 11 0x14c4893a831f64e4914789741852ce4a30ee9153b0c5754d14f2d4d89597c2d942834e88f29c9b29a9693a834b8509352730bae8f52869a7d09147906538f54dcb44650620d369d51ac44d89698a9b48839a9c9b0a4aa6adbd4e6d74e81353aa70a0bd4a14eb5d46b712b35d3635ca72569b518a76184dac49d13ac509b5892b62ce506af))
(k 6 9 0x46c3cff05d2361e7fa8452996232ff42d42c314e25a889eaa72228e9ae9b11d7f8771c61ecb4eadc2bd2220c5bb2c91a9e1ec5))))))))
(br 84
(br 125
(br 142
(br 80
(k 7 11 0x6f77dd4134ad77d15153c817ddf45223154e913226ef4adeeb712344d3e4cd2329289c6d4314cea0f24298c449226f0be7f12a7755b1c3b92e4389750cbace5153c89712f2b14e850a73790e51ceec78d8ef575eec3)
(br 101
(k 6 8 0x1dc61a9d091234cd6e8b11e0a289229354cd3d38845d4e6ef7133458778d94144447ac5ee24c8b1ee9b9fe2a23c77186f784994a09225b884d548dc5c1d63684b458697)
(br 136
(k 7 11 0x47936f71364792a9729c2b48f3c84e8f35713a3cd1cee7baec898459133cd1509449137b8959591348c91c55deb71a24a879438954b8ef7b8ef53b0c46d094488f8a88944c3be37232d91b2369da66f70f21447944d144d91e44c26c625497136479127943847aec3ca6c4492a4daad3ac7)
(br 143
(k 6 11 0x28a8ca74316922c43d91f416389b88fa49951968c241dead31456ce509a08abaec3fd23a2a72c710e4fb0c4388725c9a56d57499d46198f3b43da279)
(k 7 11 0x1094c4a09c462a2a9108b1e67217c7584a2ad10731a3235598e48d6e156f71a3091e5873b04794e4251262d85222ae9db1cc3988c730c558ab29c9b28b16821769511622eae1ce768f29d628512226f159884de127ba3757a091516e62d2498d5c5bbde564c43c9ef41244c3315de0f35722a4bc3bcde1226e770ef578db0c459154e92f0f737848770ea978db15a293)))))
(br 86
(k 7 11 0x515098ca2ac3024673139a8813bd35247458c87fa4679848b8a3491c662b1f04de469dcd6122044bb463226e652362a46d2b3be0a93123a291b45cef2eb3918e61d160a44c3dbbcc710ec38aa844d8f627ea2c4d0e498186ef9793f91d148a8b9a8cd4da12eb912631a56b70e63d8a143b1e6711)
(br 78
(k 7 11 0x54543151133462b31226889111371348d8f4502db1d3668c24508918a129b1d3626c932ccac9f12b5b842919494eeab32c389f29362c3c3b8774d88cbe52307a8cc449bc151e1034501de8f3fa2c44978c72de464fe230922315213053c84452f689dd56bb)
(br 70
(k 7 13 0x1350aa7b8b9284cb8da6624ccb3684f52333ae87fc3c2659717a8c944f8c39c877186a143c641d49f2452609b94f399ea449f5089f65c1430c61c654e6893509397cad7309087c654e2457222f31245962e4619729f16e55a454315)
(br 158
(k 7 12 0x415191192ad45451225dc548288f29ca18a85398e9f43e3232d2388d7c50a2e143238a9450c348a862223695a46c719627d42c32ec14ec39fa369182d2468942445150a163c152241511959054457733068ce5453a8ab29ccb1f29387b147c8878c87cc3c3e66248da31914931d3e878795dc468a2eca70f9445768f0ea4f8795db2c30e968ba862a4d)
(k 6 9 0x46c97a6b09236b8828b2ea3250cb152aa49576878959584d637554b90f0c74793649a4445572212cb61a7ccb11282488b1429262ed9613e5dcbc5dccc4acae2305))))))
(br 130
(br 101
(br 70
(k 5 7 0x104a8954a08f327d42c31594f9e6af1860eef357cc4236a13a87527e7a4c62ab9)
(k 7 11 0xa2a2298cac929f28bc3c579869f2ec8d8af4ae1e4ade6849334943b913372132b378b123277a2f5113f09a69b44493d4288f224da22cea45d15989372dcef08b23c7b17588579b44ae12750ea8acc52e06f8d916c322aaf50c74999373b9419593349c4fc6e7a4cd621d4154eaa112ab19c8a709326c8f36904879e65d956a30d0a0a232b848730e74b26c31657093cd2e22e7b22e95add429d))
(br 136
(k 7 11 0xb918e8ba6c95a3c46d239f8c38ba1ea717227ca761bbc7789523e5617733113254acde6d12b11ebb2a895cf5730d01fc5c89b1d364fa1e4c45b9370995892cac9b1258990995a24955da74899158b94e0873cbbd861459785b99c4c5f6924bcae12ad)
(br 87
(k 7 11 0xa198c9f9094968e45bcc379fec309ea44ad8d8811be2e1bde64968614724e82791e697176799be569b18e284284c339928c526c46ab61216d3dd1c2b4f681156b78b83ba44bb22e9b37c4c5690f498a122e4de36912b58606f8ea1f3fa19e615a7b24e26a7)
(br 80
(k 7 12 0xba4aca744d3b1d266a29130a337bbca78e92b4cca0c74aa752b44f41dcde53ce67e45ca73bea2912664e62e5393d0a79ece515469415244cceb3986ae4155e60aa8f9589128255276264749177879a3a555388e9dd193bd56227174db1caea8a8a9174344689f3ce1a5163b1b0a49d67248d3e1d53d2263b3f5389ca342a93f0d0f20ee752267e8ac7443a7e514873cab5dec3)
(br 73
(k 7 12 0xa8c345db1c9b08b43d1b7c95186a9c3b909408c3426632b11d998a8a82799388f1e656ef13a4acef4687ccdc56bbc4e9f3310ea31c89a36a74692b4e95b41308a71de1dd4e8d2b52218e6122ca72570940d944e82761341389154252242453a5d0349)
(k 7 9 0x86bcc3693a84d04568714ecc422aa89b4de910ba569094ea04588ab22d720c73797c8b478bb31d3627486d3d3d538589565cbbc4588b778a348e568f28255a6c9e91251844c748dcf58618691d3d3d46a9eae85))))))
(br 135
(br 101
(br 70
(k 6 9 0x498e6ff0554c5ae48be49093f4ac5392a2e1e65745ae4495fe29a8abe626464a726213b3f929435052f4ec44d31494a747909dde6af)
(k 7 12 0x1e64ac8926e9f893959de1268d149092b466828b87745c4ec86134d22e68cf48b84c92751849092941b48524e12529dc49ae68268c3490a228ea2e132459cca30da937c8a30ca8ca5688a3a9322e5165686c8e12065a1a2c299dc536422561ab979a5c4ea1a14e68cf50daf8f78e868bfc7cc4c8686f8ea4a8cbcd5ea1))
(k 7 11 0x15e5b97653176631322e612930997c9a22e6122e4990ab918b949c245c8b93164a4c8bb68bccef1f18a0bb3bbccf98f84cbe497c248eb455e23a79c94d150c4c8890d45932222b9928bb688b71eeb92a6af17224d5e8b2641cd6e51c5df215644546434445471d5d96e890978895e49ab44b8af4692f44526b984b5c869f2688b9888849f2c5498f324d5e11649ae47991649abd1a11546a1a9eae542a7))
(br 140
(br 132
(k 7 12 0x186a72ac2de462566bc8cf31e695cee6e4acd706badd1b13979374adfe930ad8989d25d36235ae30cf31ae79a354eaf0d74e847aec49b5e1a1267726c8f8e851a46ad14e3bc7424649a9d5b5112b4758a29d86754b891a7c91ab426e7756868ab49f53b0d1b1f2564362e30d3e6b9e622e8fd041c4773ab463acb)
(br 127
(k 7 9 0x29a32ceb2b186154c33b92657ab447cee478c72bd4e2bd96f3061c7e564ac45bbc30da27523e57ce63a3451124c49abd5a2bc2a27761c7de69709729d8615ec35689da56af5349cc35e619691d04a73443c9123ab0c14e3bb0e7e57ce63aa1)
(k 7 11 0x12746c2aab5391968b838c8e22d71431d0ab6b91109d4fe3aa15b8a11431d2b5870b1218f95e50829d8632d5e30c618de53abd4214157ce453997514bc7c908772863610455296a33786bccaca621af31267119e8f314e61d646b8c3ac9561a05522caf2769a4ed1f32e7b319096154461882a10a7389022b4411aeaf50d662a32c79abc85cf4798b76ba768af9)))
(br 145
(br 80
(k 7 10 0x7f9ea8aff122569af0b0913cdfe11a9135e17251ae30d5a2444f51ab9187597bc542b46bcf5ef111157b92529c7794ec38583bca749b1c53adc4a84d24c4992e3454e75a2b0dff1d23a56855954b947461a7cad7781d5364aae5e70d)
(br 70
(k 7 9 0x659fe72ff42c89a7665c841dc9dc85ef150cba882abbc5ccec79b2e430d26e958a714eb94283fab479a9c2e6cb2b08f638915bc4c9590d05bb2cad72d7498ad29c4967e86a56b90ab3b94e47b1e3f09)
(br 85
(k 7 11 0x5ba443b96f1d1a292b5c5c93e4fdae35e2a4749f132d790c34494ee0b92451da4bbcd78a89d476260b926e7a8ebbc4867ad788bdc27e1a0c52c50a3bc766e1369d1255b4ee1a27726e931d11d27d362ed1f0d8f84d96e9d176a3c362613f8fa4b1d112504ee2425d498b142c3447d123ba75af09)
(k 7 13 0x30c90a4a8e97261c2c4e94590a3aff22a22e430d28e56a6e2765609a4e9cdaf090b9345de6b8ef475fe2b4a0a9cd7848d786a4c0a09e68b1d7f83cc561a0d18e95b4945c8ecac6bc36131f11d2b54e928d7286a0c861a15a8ebbc929a2d77b8ad23b1f35d2b84c44116f3868653447727459e3f1d23e1d66e6bc348ea8a6ba9e12cb))))
(br 85
(br 155
(k 7 9 0x1391af151a22dd461dd871d1726b91b16222543394863b0d0bb35e1a2845d9dc8f35e2a284d712650a3c89986778ebdc11a3463ac31a3133b85cd0a3b8f749c751e11ab923e896bc2430d424887521a6f1173c8af37addaef9)
(k 7 10 0x3bcd7088a3c5095e49a6ca39de3b1302356ed78b8d71ae9d89be48ba260eb398f9171731f6b89ca4313121898b98db5dee137211ae9cc7d1b273170b79fa2e1873f8fa371d77c341731b0af86c5dae1ae9d1af0d1364ccbe9dc763e1ae9d0ea5bc362709))
(br 142
(k 6 9 0x2b444b0c6388fd6586f313f778efac96f0b11549aba2168a9bc9357586f708b877a4e666129d6e56c3d1963bd14448973a8af22c970ea77a2d0c5786f9fa9d86ff)
(k 7 9 0x57a462ef90a330e7aff186579fe2dc2e88d9c9e6c30ba6babe172508d489ae5688d35cad858a2b0cb91869791a9113a5c95ed72b5f3151862dc9ca66c32a8a70774adfe935c84ad1b0d63bc7eb2c3568ae951484aac708212ecb1dc1dda2a72ab0c4794e30f513b95195ae5e70d))))))))
(br 78
(br 93
(br 104
(br 140
(k 7 9 0x23c478ee49d5c659ae204ee0ef5722291b1df67925e32e4624d110cb9fc8df64edf24dcc77fa0c26f093b88324cb392f48eae777d893106f96baac47e4621296cbc65c3df643de64bd271070f47df24dc88cac91c7dfe97)
(k 7 10 0x1110909de267caac7a9ae1ae534b8f90c651ceef5418f54551d1ea8aa8b113cc3c1dccb8a84b8ee3cd1622fb087b5c88a1ecb4bc9c4087bc44ff0ae31c26462468e92d97c2499a3e91c540df431e89797c95968753e45f3cc441de8697c4df69b0f513b4f4b4a43433bb5d061073715948e6e770de91b5d570b))
(br 99
(k 7 9 0x4240eeb789aac1bd1e44d6f05141495093b8889e479a5d1e12184c8cff41c6427f1123f233fe3226e972542566e770a9cde2691a3d6efb126408f93fc91c252e4943cc25138294723eff262a0c8c14cf31107988a1c4b5113cadc2272d47d1129a05f69b)
(br 124
(k 7 9 0x11909b40a5cab11e23cd74b8d755882c2c47e666bc65066123244e0a0a1d0626776b853ce319415366f21e20c20d02d78ca6488847d2a41a5c309021268f38d5e32102871023bd1c14d02974d88aa264b61f5304a9e5272b2324465e8798c97a26879dd6efb)
(k 6 9 0x4bc644ce324ccf22228cbfd2e0812c5114bcce0a20a4b6229b1113cadc889022c48141888d4414ea72d4bc65f6951568c88ca5c8ca16ab928938eecb25cab4653f21))))
(br 91
(br 119
(br 138
(k 7 10 0x44440a841e6225089b284ad96bdc2b5422b450b5e32256a196be445e7a3e8509f428d4267958a18e92b1263bdbd221dc9332c40a85ae284934cc204e71729d5b050f228424d1e24d427595826e92318e91318c1dd8a509a44daad2214555cc69ba66a14445092240cb55afb)
(br 75
(k 5 8 0x96c6496c151148450926752222865a45e431d0a18ea322865a51491a2f2d88a42ad)
(k 7 13 0xb24851144cee9b0ee7b0ad35c913d8fb4d956431335084ce0a9b3791944465c14fa44c96c6495c45f6630958889599c3e98d42a320a222791f2a1a2888a3b231af199085152d9592d4895a6b9ec3baaca2a42888a10ce8996a8e962671744c476173725aab036cb622222a108937cb63afb1136b91195a3b05ae98496888c847ca4319136569f32d559331333cd141ae892b4c2408ad48cb60a73)))
(br 99
(k 7 10 0x12324c84923828a148c8290550a4e568f0ab41522568ffa191725d19127059591523aff2924565705426469b11a0fb151f2ae91d909854249c8d24e48e2aa14d87d1dc6115b1555c4c0e29b3188e9f295d1495c2499a275d3089b9114aab45095a634b89123c48a6cad226928a4d1d1d55a862afb)
(br 124
(k 7 11 0x908899de2b372ac89c1499a2e8989b8abec4560a137270ef4b455424b849d2c9714248c55f72b137143138a89598c730c639a6d138b94e12f2d0a19bc55f6ad2262ac8b2964ba2a6318a932523ba2b137d8a1142a30ef13143559cd4f0f0af89896c5d0f3c838c650f4552d4683d4e68aa2c8ba1e899dd5652d1525a909ea9512615f21899dd42d7)
(br 139
(k 7 11 0x26cd71238abec1ccee24239bd44db2ce28d073539093d5aeab0b1478714d848d3338c2596970a18990524489ab4939058a92f2b4d887a34a1538970c7157d8534844bcad0f65846c248ac15ae810f52183d4de59519053ec7d47455942f5318519bc1bd46a11ae899f6ab308b0aa2f51e43d62623d9651a864e136631366594d2e95)
(k 7 11 0x6112593cb55d2667907ba0b254ce96495339390f09230c16baa109330bec889366589b2325090f48dea28f2d8894df6970ff10f44d4ef5508615592e26c1dcf587a9c1c61ecb216878f542daeab10f65a5d1721)))))
(br 88
(br 119
(k 7 10 0x1151a31122a88aac2571132e2afb0ad68933246d18e9291a30b07520d1d68c8c4192356a3afb8aa847f9f625cd708368bfe8a1af0b8ac644a9065141f4de919031550856abb4525623e7a56c5622455512666735c998526467d8aa0d9705)
(br 104
(br 80
(k 6 7 0x24f1d24f11107190fb1e641bfe33511437b826e4f137a89b4651d7dcb496a52a491d46441a6df715)
(k 7 12 0x2568ea6c7aa5a475151eb2da18af35e1608bd465a7f25a7aa6df60ff45d9751091c5d97091fe9692da892b4dc5359696c5c4bd5ed784d2c4ad5e65c5632831194a9ae49c38a23194784b61e8aa23431111b48196c6506212f51eb2315f1909520cdb2d4da5c6b86b85d9babd0645cd74d9f644d0f21f5106ba6f0b41937094b5eaab))
(br 99
(k 5 8 0x8c8ab568ab50bec24637c164e25e328f1f612d7ac4d11456863d47fd15092a34b25c84c563283)
(k 7 11 0x8ca0c878cb82897a791924e4bc16662324da5df695106415ae3d4a17d82052f412843ec8b8a8954bcb4257154192e0697dcb498c152b514d889a6c25536970cb44d024aa864e07aa0daf0f22aa109b35d0305858810a9a552efb12aff10620d3e3fd0521e41a22f54ad4413e83136973685352da5a0c9740c263317))))
(br 98
(br 85
(k 7 12 0x1f64a8aec24fb4158e4151d2b5de7c9847d92a639de4c51f3d43ba4df2710a720d8e2b5de164613b87aa12c71ea849dcef3c93d0ef3bc749ba3f0f22687bd4e3211178481dd2d8abec1de468bc268e28a48e2afb0611e52d25b233b927093e55a4b48ac2c20e6e8fc240e7472128ac8cee7a91525d26fb8e8a744c3bc7c54d433bbec5387729ce60ef4314f234bbd61ed1)
(br 86
(k 6 8 0x2bca31f69b12663890b1c63a64c24648726493689190e72d10f578e72120a8cc5502831323fc7921c9924da297)
(br 87
(k 7 11 0x773cc1f27f985a2143a2a5aff3cd1540a0c102838b83095d45502837c88a9155291540a0da30f18e1f27b32c639f28330838902f914e37906c78ac141c5f212b3d4a79088cc862e834087ba0c40c3da297)
(k 7 10 0x731030514628e0a32ca391891a2c68a8e1e08b38902f92468cb45e68d1a20e68108139b461e970733b839921919dc63bd4e22467718ef548919232a29dc9690f90bd5021094693229a8b23115a190a969377ac3c2167fd0d233bc65a283))))
(br 99
(br 85
(k 7 11 0x1071748d4e4263e7dd444852d899f24b4284d1a3c5438a7f117dd0c849f64155a4263a27c88a46ad4ba2b190889a2ad4b85320a88a42830fb50c750a444a1a26688fb50c7482850ca5f650e2605d50beda3478aa6c888a12b62a2b5f222b473e428689c568f1d2328d91d8ac8c10a83246ada292328e859691d51e2b117d897c4c97c8e0aef)
(k 7 12 0x8aa349b2a24dc147992642513286ff242f34189b10251521308ff68a0e963ce2b191de7d9211e4614447fa22d14b92711318d23938f7414ef44cfb24240c8e2aa1053889a20c6ef50a5d363ec8ad0c4b92222a7522a6350882c5502242a1206469b25a50a2634448e8a25e5afb8892d1f6a18a850a22fb29e0aef05d14297455a234457a7c99308af0f5259363ed2d1540c6506ad))
(k 7 9 0x10f2a3050c28a92e1066125d031921e8286129c978ca5450c8d87843d2ef33fe332120a4d88120c4a8792850241d2c978cc5c1ec813fd4208ea2a71418ff3dc79284c74387852e2e831069714b41bfe32d1))))))
(br 72
(br 150
(br 86
(br 104
(k 6 10 0xc521e1df234d62af70936291713648c9362c75353be2afb26a8a89325c8d126919a58b092a293986878834dc479ae53c9c9b9fc9b3be2af9)
(br 119
(k 7 9 0x3fd0515628cab0e689adcc31722a7c8c57fa64558977f82da3d1382a9c7c9fe2ae2218a8ad24953e60ac31134495d6286d2560a45df20fe55cd423d86f98a822d446385161a2431a7e478935b984a5a864ae6aa3c5622fb)
(k 7 12 0x14e8d10562a0c3154e4d96efb04b89b55ac4b78b94e25705618771fc2a31758a6c544c618e2eb77da544448ba22b77d84d877a8c5532156b75382864e6309bc55177d9fd86f9156136ab1391cea262a0e2e10711226205066908141d6c5ba542c5515d9421fc7355935223432235131506457d8ab3ec55c4c315153ba0d321dc8f12afb08ba2b373fa0d860811a58a830d61a5068d2ad4ec7)))
(br 70
(k 7 12 0xd11a23454e4daac53936af16e878c77f8afabcb77c91330da2a1092ab665a2717485361ea4d8c33bc5cc7578810d2ad91744deac720aef212879ff210f3878919a612d153b1426a8b1fe5ba6a29d033726a40bd62e0fe55bec4dd2b49a2e8990305778ff21ec5113919fe994a6421367f926751538b91743d274593f53cf437c541fc20d5e53d1d0f15e53b5cde1cd6e22ca749ca5f2b9)
(br 54
(k 7 11 0xaf28e2e45d4e29da2c509b136b74a8af16e4e55e20d4f1712b44d5e53b1cef62c140b6ef0f58b9117ba6d7213631deac55382da6d6222e16d729b0cb4aac56efb0d153835cca35e5645deab93188b9f2b92c5361f71544431be5de1f69b5b8c32b68303bc85fe1dd2b82a5453b1cef10957b458a97)
(br 46
(k 7 12 0xbb2bcab13612b3d4deaf1297aa6d2a1bca726df24acf529c9a8cb3fb0d3e29cab14e25587052a294beddeb90b77d8899370904dbdca79abed3e0f54aa5c3dcf59a9093d536ab12a23c8313e4b916639a8811517aa548b4d84ba548b4756efb8b82dd2afb29d8eb10f95c8d12bcb94d8fb344688fb444a4c1556c31514a69248666b9779494847d8def9156226f53da5437b1d6ea1)
(br 30
(br 98
(k 6 9 0xdea4c1426d6efb48420a7753bbc3d50626d6e578419bd4ec71621ac6f579053ed3620aaf29cee9515ed1)
(br 74
(k 7 10 0x29e4adf67aac458c9c5890f4155e3b8af08f8bac5ea689fc558ab5cbbc3ed7206f3d95e65c5d629b142658af0decba78414deaf0ea3da865632d36414a13ecee14991947170ea58863a8c3c589ee94c4deab7)
(k 7 11 0x5ccf4619dc7dbd4d116335172539432718e68a6c4f572ef14e3b93614e815883bdf749484f92423d5f2ab5c8b71865bc845c8ff61be5427509f31ccb7d8a10814b93eb993840a422adf2b93f85ca2c82899558b97da7c55b1d361a2c30fb4f8fb4d92e3ecc326556b9778c70c61ddde2ad8ea11023e4de3e4817d8af45ae56e65)))
(k 6 10 0x7f1f69b0990b789bed3626cc55385b98b5b95b1c224c3559211956e62bbc5b8b71be2e26d4e3fd116185b98a2dddf7326c18d6e5dcadf6951de3ed2a2bd8ad1))))))
(br 130
(br 132
(k 6 10 0x8327c813e89b3685b9f48d5c88ac2cb75687d1b48d62c5c26c8aadc2dcdaa4d455a29c933d49b812e7283959154e55d89abd8ac7)
(br 138
(br 119
(k 6 9 0x55907633ec4449b144993d526223b8409f29346ae46196e2dcf9116a8d745c9865bd24fa2dd1aa1049ccd173ecc3b182de227d222c33c8f91b6a2ad)
(k 7 11 0x46ae4618959bcb75793d8890b1629b31435d363bade922c4b94f89b222b710a88ae4c505ca6cc631506af40c5c14f3d1365b9f45b8b726cbb5d52542126a725653e26af6287da6f510ee50c6c30e6e89abd5ac713744d5e49c53975862347d5b94916eaf3028d5c8c314249893226b7579f55af9))
(k 7 12 0x9b0f55ca345b836abd8a950a72b58a2c50a49cc32dd421ae0dab14dd442c53620e6e20dae2c6270b16e1bd2a18c95a0d1340b155f17051ade7d2356e1135bbeca724ec356be4589365b8b727aad46846ebaa1246ada88a714e930fb5694ef52561bc9595a8389abd8ac718a568b942858e7a89ae48ea26ad498c3226b72345bc74baab542ef)))
(br 125
(br 138
(br 85
(k 6 9 0x8f2847c9de468f91378ebbd1e1df17509942e4b77793e2858e9b23e9b9391273523f377793b444a163ab42e95a4988bb1d42d1)
(br 63
(k 5 10 0x41996b122e26c652858e0cab1779a31d16e26c65588b7509f427d7250a3431e763be22ad)
(k 7 12 0x29ccb09b5898a5688b5bc5c588b73ba2250b1c235725b8b756be44d43bc443b93747ae8b1ac67a136b11363d8c6b78e91156bbc2855ad11626295a4684d52b77ab62229cbb14ec527688ab489adcee0b17793f3d14e3bd4a5b9dcd16584dddec30c6b750dc45d9621956e1e4639a31d628639f2b750862a9c77a2e7cadd1a142c718ad116ef9137a8a729ebbd5a69)))
(k 7 11 0x3147d4f45c81dd4e4dc5d8a8d09b2de2e2dd8e7792aa1087a26b75088fcf55af9068ca4569295bbe626f516245cc71969e93656bbca213b77ab4b715ac53c82ad36c718618e8956bbc63add431d1725891a2eca8ae431a463de26b19a92318b1d14e569dc2273556c44f5638a52ac9aaa22773562ab5a309))
(br 135
(br 104
(k 6 10 0x1fe8ed0c3ea7a12ecb8e81fe79cdc8390cf47bc555abb14615a455395290283578f508ea65063d1397aa354ec5)
(k 7 11 0x5c92b2542418a6f368f52b54e11ab908d4ca12cb11aa74f8af29c53a342354eb70ee7a95e53b143cc79d0e2a1548aa528d5c8a762853a356ecb45c84858a3628272af62a0e5628d5b424988adade42f55384256ef56b82055ec511a2949562a8c6288b5bc8d971716e5692b3d465a2e2dc9fa354f3d1322354ead908bb08d5c96e771725bcac32e2e53cf453ab62af9))
(br 145
(br 132
(k 6 8 0x6b87f65a7c5694ec70a72b58ad10f54194e4d458a6d3e26c89a3ead6381a62aad68aac18e93214f59a93b3d64223ec315a24a6953b15a28d)
(k 7 10 0x143251a2f511a1a2a18ebfc2863a2ada30b22e6891d7a830ddf3d23a56bd62235d13061c467a2863aef85829e3b492768d05b94e699ea3aa108d9ea3acb7fc844f4ad8888e95b4934542799133bc63850adddf2518e0ada4a85dec305595b49292a177c5c568ad50b45ef15))
(k 7 12 0x253217a9397cc4c7c9a30b0c711d3295aef7b822dae6534449ab5f3150f58b88329d8e235350894554b0b68c241de1d5a30b9285b9feef3463a2bcad13f27a3babe2eb77c899adc56a3b1327a3bcb78ebfe4230c61ab4d118615a5263ac3778ab2b4c363885ab5a2f70ab2bcde12ba4ae527498ba12653916b90631dcdeaf469630eeaf5b8b7344a3926c356be62aa1))))))
(br 132
(br 99
(br 86
(br 75
(k 6 8 0xd124214e6d5887968cb44ade61e441984b18bbd47d88395c442324d11939a9e66242c54650614f0d52453b46471f)
(k 7 11 0x27c9ba268f26c2a27f314b7478814d847cdc4d96f137d9e42053610268a6cc50779d9ea1e623357d89f2429926a27cdab109b27cf2d1115368c226c921e69f23e76818ca0c29d1229c830ee7f0e6308f2c54c8990ea9c9e536ab0f2408969e5a23ec41cdca6aba8ac7c4794e41a0a7dbd441abcc28d))
(k 7 9 0x23ed18eaac8993920d563d491a5a30b454e20cf357a345792d25a831f68fc748e8f29b5588d23a7d8f38c91d3cd2e5509b469b54e990fb4b835a5d8a4649712ec54191f3d50523afb1547aa3e2ed1d26ef32aa5d1e0aa1e69723e206768336c644b4ea3d4fa36b154eb1))
(br 104
(br 88
(k 6 9 0x9bc2c21546c514622e9f578cb102af36c644f936fb088984fa0691ea5547cdc42d1ed75d88b57aac2166a1f66d4d92f2b51d6290d0e23ac746d0daaf8c88118a8c9b418d0643c8362a165a97)
(k 7 11 0x4bc6423e95a36467d865a3a978cb0c22b374794e29c30cdc8ba471f4695e1a4558694187f2ac6bc65264b984232691dd1e465354452e1d536795dab48e90f4694e43d1d52891c7c79568a525a7a8f24b4f524cda2465942a3449853ced0f0ab8acdd2d14e8ac8cd2ad5183c8794bab55ec5))
(br 79
(k 7 9 0x1964dabc25d964daec465864bccb5da942363e2328347d5ead20a559514551a2ac3dd36795d8d725e8b8cb918fb35d1b510ee9699648dae0f530cbdf7354bae448c3d646d70856b8af21626ab11e6583d65e834bbee6a4d9231ea57cd42bd06810af418834b9b632b1)
(br 69
(k 7 11 0x65abc2dd96a50959c51a4cb142569bc3d2e18a979694f1e7374ad1ab9053996616284291936a0d621470f35c5288d5c842bd5374652b58a0d5e196a5099308b738b144dd068792d95ae42332b96a3a539361345d21425ac595a6e6d41ac52f1709726d5e48457a054a2dcab14e6b8ab35e6a5b936975c8538c31911e53aac538854792d4da5d630d)
(k 7 11 0x4d86d41ac442c7aa731941ab42b536418ad2e51aaf0a56196e232a726c36a0d621070f5ca5c083499855a282712148c951879e54a29438a3455a655e464ab13761abc1775138a9430ab41866a22e79c3c1323d388c323a8ae52e2dc22a30ac458abc9b9aebb8ca0c5691543d5e8d087c657630c46596bb2dd4a26a4dc8d0f2dd725044dcb44194e29cdb1958a5d030d)))))
(br 138
(br 60
(br 104
(k 6 8 0x8eb144654387abc969ee0e24dc8d1d7daec4644dbdd0b57a847d9f28f8478a177b0d464650f5792746489c3c4dbdc8ea6a7ca3e88bed76ad)
(br 80
(k 6 9 0x1de4d408692061ab90ad77902b722e909f2c3040c5d6e3e48e823a055aef61a8c6185d2b6424ac5b9030542e2e21f173ce1a4b50b13761c6428e2e99addf2af)
(k 7 11 0x90a8c8b8389f5f2af0f923aef628465e63ce1ecb578810799c5964da7d769921e1872145dee26ccb868b730dde32cc5196bb7da943ed3e27cef13e27cd777c444d96e87a22812468bc342353d1170d91a1f214b887a0a8b08182c5d5eb921a47e4222e7dbbe220813e51e1a51177b0d46093a3d864cbe57620461a7c3e93261be55ead)))
(br 66
(br 80
(k 7 11 0x85c5c4de170d24e7da16d108ba492b344fa86bbc0c6f9458a190631be65a3bc4cbe4fa43c87bce1ab90b94dd1e3449f6594e469434de1677b0c7787ba0c79c9c1f506ef5884d92d77d1c26cef3ece477c7556c712b4850d0635cbe482a6ebe4dd0f05586a1ef30fa61c168645c346870f21a35df268cde16af)
(br 88
(k 7 10 0x18ad11ee8688329cd187845a3c8b935315a2833ce5a9703ea465313e6b995deab07d9a98e779a23bc53b1c23d56474a68b0fad1b488e9069727cca08f329733508363b165afb1f625d0b8b89ea9d8e19c246ab3ea2ddf05)
(k 7 10 0x2043ed86d112d778c7468af2ed96242ab4d8ef43cfb68a64879f6968f343d1a22f0f578ef484879c556c521e43cf7868999051032353b5dde25b1121f217c8878d777cc4879054b5af1110d3ce4687c851607755a5af95d87ccb47c90b256c5235168bc3c7cc155eb9)))
(br 54
(br 70
(k 5 8 0x1068157b145b91f4095ea50cba890f47e422a219653bcd1390c3d5eb9)
(br 75
(k 7 11 0xb72ed0f3ec879f68888329d5e8121e7db445790268c643e63296ab45d95e4788cabd964654e0fed1464ef56a642470da8a222b48fa568b8ad7cc3c88becca2c29ca065ab9246799f63ec56c162226c45df6b921a68a9c459a28396879a6ca721a4162e68a0d5eb1)
(k 6 10 0x1de9b04dbbc47cdd5a2c4f915ac713656b4576fb08157976689f62be320ce7baec96b1c828a78cabc968bb31caf8cb455a5c882c5c7bb4468aecc72223165a45d968b1a28c91782abd6283)))
(br 87
(k 7 11 0x971f24f89327e1e829f41750613ed14648bc14ab3eac465a644089f3452ead21a2b66e31d2110f79c3488b46862b30d16b10f592ebe63226f0d3e42b4d720e6ed1858c75ba844f94e4ac53a058a31c9f14779c341bc6bd66325bbe542106c71ae5391741a055a8d)
(br 99
(k 6 9 0x2ac2354e991068fa22b120a345f6222978d88f132ab235eead20a345f6798a724c77aae362ac9bab5ee0fe779f48d4ac53bcc77c7516a1)
(k 7 10 0x3be3ac555a645ba8413e4d40a1a1969f0f3869617ca84fab90b995883408834f91d7791d6883ccd3194b434972a186ac410d5098dde132b94f841bdc88942ef315a2ad0c54c8d12dd4211640c5cef142d11961d5430d1a2345566587bb45427d588a127c811ee50b455aa3))))))
(br 144
(br 60
(br 86
(k 7 10 0x4aaec5b9de9721a8e9eac721e518f5639373bc7ac7d2e47420d5e4b946f530c5c3e50d11f419234dbfd8e266a7c4cd731c9b5da6451897578f33dc91bfd8e4651d1ff455db444b48589518e837fc663e1425d95eff9b91f0c640a851131ddec3)
(br 92
(k 6 9 0x4f9aeab08545a2f0f2ec3be461874396845cf4419772d7f8d785895a7a7a9e68b45e1e26c798f3a19dcef1366b92d959de30ccc35d0a4d93779a2e1a97)
(br 82
(k 6 10 0x7745d1b0f29a86a7b191de32c4aa8c65a5e2e0ee6b9de9532d16b71364caec8e883475421ff3d65b0c43cda1df0b22f0f9e8f53be3ac5)
(k 7 11 0x27e1f2d21f1d12d235eaab23aaf08d5787bc748d55b143d63225435e3ad1879364b50d18a4d8c577c745dbd55611335d5687a543e4f33fe322531328c4b8973bbce1ecb26d5e991de1eb434644b5ea869438ea6c96a1a8ebbd8e444ff2171d1e63ccff8ca164d0cb1a2833cc3fe32c39e87c9fe9712e9b96a3a5d5792d43431cef998ef8bc756ea1))))
(br 66
(br 80
(k 6 9 0x2ad0c8ebbc7f90da18cb0c786a9e4e4743bc35de85b0c378c643c87c2d02459431aeef9690f28685a0c4da16f386ae427cf335e5a31c63a0c9f4691d3cd112527b8f579c348ea7b0fa1a16af)
(k 7 11 0x1fe7a98aa72e429ccb5298a5d8409173d0ef33a363cd170d5c853a64c51170ee459550626d766bae65a9713247423532f3a1899132d15d8539169391722e169714e106772048b57a357222e24c81459a2af11d4b52e2e43467af546a9d8b0f1de21f3d4758a0c777a5463a9c968f58eb143e50d63a6d323d42870f7c9df3d18a7a9de2871143df32d08fa1e77a1a1677c3572ab))
(k 7 11 0x955c98a294ad8cabc579721eed1568c352aec5b98a1855e8d0619763fd5ed14a879a9cc320461b44858cb47c8bbd61ec5528cb29c3cd96af11ebb4c88ca5a69314995690b32cf54447a936545e70d10679a2250d233cd968f88890da0d0d232a2f37ac3c3489aa7cb73091a1feef0ff779853223ca720cef26cc540cb57297)))
(br 150
(br 66
(br 88
(k 7 10 0x7aa0c7ab2c1ea957db1c445ae659f61f71141b446b8958984fc4dea08335cc6f53fd2e1768bbd44f88f254c71d7dcd4538868f368a8d423444acf345a3c4351168b5c63a9d2f2712a3fc95bed8e0a72828368c3deac5)
(br 92
(k 6 8 0xfe77c341af4f55be47ccc41270f579768126a5794e14ed7778bb4dc4449e2e1eb430c661c9c41a6e1a7790f35ca1a0c6b90631abdf2a1)
(k 7 10 0x87aec88a1eaf11a0f998b1d562349b5787c98e20e1a1070f689fc9b5da641d4ef05d228a6834d855c3434479b1cab270558688388895a563aef618798837f9297ac349ea5647deaf918e6890d346da9b111639116883fd067995479a52f586d0d5ea1102246a0c3da257826d8f133ec63bd556c5)))
(br 104
(k 7 12 0x3e44abec8e90f7ab148ea962549f4b8f99cb1c43d8a43d2e474475f6107177c8bc8f6234b21a8891d445f67349c8ea1a1a5f23e4ef88a5d8ead0cb44c97888a1254a592ead7c887a54a1315eaaf0fe4d91d1f67ac4c7dc448c9eb0f4a887bcc87be44a9368790f7cbed5abb)
(br 80
(k 7 10 0x40ab5dec32dc24e4dc5c88bbd0d5c87da5695434255f665be49595a8ebbd6e9705bc5d02444ff2dc8c8cb35d6f174a84d96e9786820c776189b91f41996c34bc648ba66b77cabc7c88357949186f9568fb5b84da64fb1dec31e84dc5c255565bbecc323a465ea3d9c91d13223d86ad9384cc3426506f92dd2ec7)
(k 7 11 0x1fe3be0a4ac1bc8d57c5dea951195d96ef915a2bc1de978bab5730d0c531caf2ed32435720bb7dcd50d15e31cbb2d90f2abe45d8c33ed8ef51de1dcef869855b411ea26d7612a4babd8a20ac72ecaf1867d9a430cfb63bd55a10f4bc5c8bc1421a8bc155e43d2f415ca0425c89b1e2e0c6ef254f91134d90623c9b254e6254f94bb1c9a92a7caedf64acfb18eef6184faec86a6a77935434efb1a5d7311))))
(br 134
(k 7 10 0x55a248108ba173d4688da9c45e7aaf8283b9deab20682b9344224d13f88b8459f682ef558cb49c409170b14625cce42d1726641bfd16ef82ac48291332cfe22d0585889778633cc85a0d7242cef1e64191b3dceaad91b4a52b3761868cdc878839ba349b22e0ee68a0e6f0b5784de168b90b3b936af08fbd477469362831d77b1d56a1)
(k 7 10 0x57956c510b9ea843461687bd427a818b88177885abc77b1c8d17230cf945d5e63cf5421062bcde9524e8592b779f435c838593e63851cfc8b94991a2ddf3d58c148b98a266a0bbc3be16ab1ae65c3c8b8c56389777bec196894f49577c156242c61bbc93936156fb414ff77b1d431d))))))))))
(br 98
(br 84
(br 130
(br 101
(br 75
(k 6 9 0xc32ebc498c742e93a8e9f25054a1bd030f0c378a361734d4754a40c047e845bf55111d32c266e4f51d09ba3bf63612b2a90f84cf47d3f5e275)
(k 7 12 0x589f4f31d4ef1274d8b147cac26f1d405261e67d3bc4986e116570fa773187d47cade2650a23cd012e87e9447c9752620224c8b43e82405867708da4f014595d4a4043693af34089b29c4d94e6d3f4ea792568787930493256afa38f13fd0f538812568e89387bfc87ae62e52d5122f3912624c8b2ccac7c91622e56f32570f075498b14584b57847c5d2b60c766e6f))
(br 87
(k 7 11 0xf31e6a50a3bccde212634b9ec25e362945d7f9e2c305d3b92e404f3a783d8de53162405026324c37bce569b0ad8b8499e4978d89ea3256a4c3d8ba56b0e6e46c87cfe86a70ff8e95a404a64bc56cdc9bcaca592256c5d264748089724ccb1b20256bfcab61bec0a63d9f51d808a77984b9ed220ca1753a7b1368124d5b13)
(br 73
(br 164
(k 6 10 0x61a3a206ba5d0f229497a4636282712441de6e7792395bc6126d03da5f09898a73c6365043b9c63a46d22fd23a504f12ca74ad)
(br 178
(k 6 11 0x305f2408c13c453c3e7a2128b9f653b063a47460a2480a06ba5d2b444cf90fb2fa263c48153c5c84bbcea29cef48bf4304f12e9029d)
(k 7 11 0x23c7da1c7791ec715aa71de7d88723cf255cbc3bdfa56d04378791d54e272fb8b863a6c329dc8f9583a9e48b2744de830977c748b880974ad11d4e4e3177d8175e25c9de560f2a70799b9dc6f77b0c1754e14e7d9747dc76023bc46cb93b91e4ecac8ebec9618eef3ec6d18e77bf4ea25d5af9)))
(k 7 12 0x25cbf122569448e8f3404915fa944b93a811e6958752055a2031d13a8491b4ac2c28a024090978cbc8490b474f2f32ea6c399e65d4fd3a842d2f3ccbaf12454a8b1094b82ea751b22e8627a369fa752b42890291998bf29c0b65d47c248b799ec9e9fa8788d94f919f6021fa752963aab0ab4a92226b1b1358d87584cad2e2024acf37897516c3))))
(br 142
(br 95
(br 143
(k 7 13 0x2124d28301039b469253a7439845a7e9a9cc9a30484ac4878f2d1a483ab464a0ea735385066a7380d140e661d2428a8325404eeab08b525677e8a58488aa8b019a92308f28e47092470121680bce7e28651a2d2530df3370973a93734468d150914727b383ab44f93b84bd150949e56ff)
(br 66
(k 7 11 0x116404fd538909cdf63f586404fd15e831b1167d9864daac14f1b306d230cfb3ca82ff131484a3c06ca2447913a558ab7fd05ee0a39b994aba8aff2740ef3b90a02ab91a643e90e3fc735391e1d41c556478f516b1)
(k 7 9 0x3ccc351c4d516751379a8c3a38c37b83faac848658aa8a8b91a642e91e619254dcef11f0155a9446d2e28a619951623c4b9649111eab07f8cb090cb1b4bb0d4a3cc8db0c096ab3fd86f71457f8ca2746545967116c355c8d3349)))
(br 85
(br 59
(br 58
(k 6 9 0x155266190f46480d04a71f053a0bbc7f909405213065e2e7498d8458fd8d813eaa7184b4445926c1abbec60a024ee424667224655e831b3048fa2dfb43)
(br 82
(k 7 11 0x4dc426823fd822330968c7c38982254288ca4e5231ed24328aa2e8b21747b376889bd953b25f4990bec4ee4221684d55a22770916682ef23e11bb9a666e46d4514997a6ea1a77217d832bf48fd168301)
(k 7 12 0x618c17d92ca187fd0c80a12259fec324c3fce630def412772377890c6c24745486873b282247155151b808b3c8e4243d1b68d243f68268d5df650c2c89723116930964fd093ed192e87ea2d094fe46c30b227509259ce3e99)))
(k 7 11 0xa0a46ef07d1e44b9d6ae9b23c638299e52a4b91647934238a3141a384595c6f9194dde1093dc96b147880a6490a02754da144486f12a4494414d16b1116a57d844d1245cfab14dabc479f6424fb0ead1778689c422ce2530a644bbd2e11e7926e89973505de7d9c44d9de4853946df659141778be4251b4d9d62e2023aa6d8e93))
(br 125
(br 50
(k 7 11 0x122898909de029b0e61d58622c1d612c3202399ee3e1cc39a2699116a50e6899ec4266e1d636c365a5c4b9363d84bb0c8b52abc4887f1be42808cba092f688a0c6c8dbf51523665c862e13784d5c14b0922e6e4ecbc5bd73a48ef4dc71406af1b1fe9b9372663646d374593acb3b8399ec29d5c2bd099b9214ecbc12d0f4c9492420e75768d14ea7cc6c48490cde121d53720271486364eb2d2e93)
(br 60
(k 6 10 0xf957b0c4b87b5384b986a50ba56896993b8304eaa74282e89a770e260cbc539ec4b94e174ef1b499cc29d325285054a7149a7425c80a3e9b3a88fa6d32c7)
(k 7 11 0x77982a711268cdcab93729d96077ab99693608930779bb0d5eff15ec72322bc93528934ca743187126475a08733dc1cd4b1b2883bce61cc7b63c248b07ba0a763e13a5307b7fb0d5e4bc3dc24ff1a2484a21d6831b27526144848ef22e8a28290a4cc38d9414643a946a67324252a759697)))
(k 7 13 0x127130ee2763e89a6c0e67fa14ea28e7348c39bfd3249a9c809fe848ff4254a2168aa12a29cc7fb0d3222b012af0928aa744c7ea02ef499010f2ff0ea514d14593afd05326e925054595c263e2431b274486370123e504909966f09658af23689a4c519f31f2121d4937cb2e1e26f0944ca70589a2fd458f94e8458d13bcdc45d32344eaa784c7c4e87b7fabc7e875246127cb2e3297))))
(br 124
(br 135
(k 6 10 0xab2148f98c42a3e7328c51b2c8b9f65387d8f25d65a4c7d8ba3e8bf47de6204ab0fb1f68b2ed14b92762ae3e659f43995649a7496264932055b15)
(k 7 8 0x32c24e262bc9353ab49e87726dfa46d1544ca0a6a8ac7e02ab24a197139c9199e8971948991b92a2a7d8091923231e2648637351031556bec102ad3988095b0b15b1b619192a280c55e646cff3f430e6e1cc619dd4ead09721c8b61c040fb3f9ba4a8abce3ebf))
(br 88
(k 7 10 0x7dce52b15e65832de2913ec2444c3ec7d5657491c25f65f8aec7de3011e2464f19a895a02f13e84055653d2b175e2af32e9b150917da1e43caf1f687b2e3230c8532c465f65f95923e65bfde2910cb51c3e133d1565f845e33398f8f1658fb2fc8bc64f1488bf0f12aca0afd0a65c8e02fd)
(br 82
(br 126
(k 5 8 0xee65a04618c378877a4ccba0d1c1178db0df65f9e29114f19677b0e4648e8301)
(br 158
(k 6 8 0x3bd570914190a128cbfc2fd230b25e0ca930ea972458624284cae82fb1fe8b9251f7211465c8a324ce30923245e1248c3d90b2e830f)
(br 166
(k 7 10 0x798cb7b9391373b95ef385c6432d8644d1f5597e78c045061e4050f5590b5f8ff19632dff0f3ce323cd010934d97f0f78c948b8af32dee32ca7a3e65cbc778ab0baf13b97e65b0e024bcc3798f32be1715)
(k 6 12 0x48cf10ff0ef47d5626df70117e8bc3e822bd1f4d50f3cde3250f378c54798fb1e6f18a8bf3ec1dd1f7897e12ecb7da4410f2b4de1247d378591f5fbce6b5d1f68a87da3e770a69b2fccb879e69d))))
(br 76
(k 7 10 0x65a5cab2fc879e69d17e48cee46d09498bf48c4ba4d5a0ef49a772380bf4a292b87a321370f405564044ec2cff5f83e9e491996f742e2a17e91077a4d1f91c05fb4d0ab14561afe0251c465fe849f72b22a84bcc27f1f558797dc04fa4250147c9307b30e3e0cb0946d26fb1ee8f87ba133746c84a2b490ef1f61afd5b35)
(k 6 10 0x61a56ff42c2bccb7b97e465f615e8dbfd0b78a4447e328a8c34649b87d53c2de2f328aae83eaacbf3ecca3c86d079d763e32d1609b32cb6f3579f5e3010f2465154057ead)))))))
(br 99
(br 85
(br 142
(br 96
(k 7 10 0x4cc24d3597c5c46926428d32312642449be5071f11f4689d24c7c9ead141c4c969122f9254dcee485062926911334a153afb0ea4987aa4d0a1a53aa70a22e88344cad2747d8ffb39f2853491313a90a0d1a9b)
(br 88
(k 6 10 0x2bc3451648cef2d95f0912e3453212eef20d122473b0e71f2bd2afd0952984e5f6a094dde44c7e9013ecff96d8c44a7a56cdcf5418ad1f33d1fa96bd54e85)
(br 104
(k 6 10 0x9512e4491f46c244b8455164b4e6694a87544932fd1237d8fb7f89c92efb968469a612126751231ccd2952b448d1347e961dd2e997e9e41849b46849a5c91c55329d)
(br 76
(k 7 10 0x4b4aea92fd1497d9de2927724e6e8fc247fa2a3fd1f23e96c4d237ecc4308309373ecf34947dfa2473724d1f848918e67996c044d8ff27f233b8a7246ef0eefb9d89b3bd1316e919fe770ef7fa46859691311b48ec2ef26d2721)
(k 6 9 0xd22892e4e97125b3546d047c8a71dc3d6267da6d1b211f62928fd049756c04969257e8fb3fcfd1068fa6e77c268221337212ef15e968532ddeb1310a216462bd6e7fbee4289)))))
(br 86
(k 7 12 0x3ecff4047da4715202849170e625e5b237e8ff25b093d51b4113610a8abec4c642ff10af50c1969eb0946891c2496a12794ccd412339bf532468f54b8a742ac4306323040cea71f626859a91b26f1744c40a331f7e8851a44ea062a08190c5c2064313455eaf9246304b11a460879305364ea065a1831709d60c4deb05)
(br 128
(k 6 8 0x24d1f2464995e304f18f89abe50a7d23e58842bed231e31f94bf41a60a4c4792150212f91d2c3ba5c94a6a854c88fbc491b043fca691a15632d)
(br 65
(br 156
(k 6 9 0x1fb290f30510af91191e245dfa95348fd578fd3e50ab11354555e15e34c5d09415e2242fb0d189be444e6b09415823d50a8d)
(k 7 11 0x4b48fbc4214f196bec948fb4de8210b2d58bf411a857d9297a92f2c491d05fb1313a3ecf74c8f53dd1a3dcf558c543f6822275d27b211127a9a2608c335468af58c24468af4e9137ac14267153e499c15f6485197f8f51a53712d2a8d27abee2e11a58c54859189b12f7ea0a7ca4c234b1829f2af1326088558cb4469627cbd62755))
(k 7 11 0x113242ff113a091758bf47ea5a4b47aa5b354688d25d63091823bde27e877bc4c12c65b051263ecfd1137eac47da27054a8688717abec77126a74692d3f49a8a758c240a758cb612136857d8a77ec5c428c1216267ebe4204b13065a7ac14eb39)))))
(br 130
(br 87
(k 7 10 0x22e9b11b4990737092a748b7984052548a4d3624a932727b1164e64af341cac205362b4914e4f6273170ce305393dccd06fb102102ad4693919c46a452622e1825d1eb39a399c3e4b1a3dac8aa72425259fbcc3898240922424c28a85d204939ccbd0713)
(br 122
(k 7 12 0x8d89a4489a744ae2e2362610717107134eae444e12b10425e699933424e737479364ddf60912c61297102488fb60a6e260c19587ca6b5130627331820a258a5e5b170978b8c113539ac6270922e898b14bbed06ad11d99840ce460bcd1d93856e66832127898219d22938b84895a8e88d204939ca3c9ca5a24c3a9274e5f28360dac488791228d498a8cdd4741bce26a7)
(br 73
(k 6 12 0x40922ef0306563ac4d013c92544d229b182424f24888325c48c553ab90da3f44c4f3474a20d3393cd0280cb414e468bbc4f220c8ea55820d28e91a670d28eb0522a7)
(k 7 11 0x9d11d9193ab72668d8789d646a70d2438fd4550229d0948ab4458d2304812d88d4e8404fb4ae46183232da6d6e122750f248a34299828112a274f646901116f320d02695386911e9392e5112f288a734a4429e6ac1089a6c838b8246029b7d94e81568418de8f0ad41a9c2b45323d1320d2e2468b0da8d5396d632d))))
(br 120
(k 7 11 0x1f6914043d53584ae4498ff1f67ec5d06798ff3ec45440c5df6113474adfe83212f346abc20c913cd011063d9fe80cd50220d1748c24e6a91c24a3bfc84bcd1aa710945d06232fb1170120210717465f72d0af7dc5441bf52a07311f8094c3d4a6837dcb48b9fa1063f6471f80a2c14c6b2468f20e5a7ac252e48cf308f94f91c065a23f237e94d3d0ff48d0679c6428e40a6a838bbd54eb1)
(br 125
(br 88
(k 7 12 0x1231d4540ab2d4252e53045e5a554252e631ea3d47e9232d246293234763e7ac252e7312d4c92a1d46090b1d15e7aa451a47c14e3a850fd8ebd52e8b23a918fd3d52d0ff2165a7e9831d15e7ac643de7622cf7429ea3dd5f15a18af214990859691f3d612972983d612972bcf683)
(br 87
(k 6 10 0x5344c89a0489be45b8b74d939454f6246268d08909691256b27f87b276339393dca5020c1acc75353fc9aab490a728aa051a07fcccf69b22a60a3440a75f283)
(br 91
(k 6 8 0x246527c8f5122698ea740ee6125e3a0ef3bc74970ef154ca2c91923139456465b101948c14063a699691714b8b929a3c4dea9b)
(br 83
(k 7 9 0x4e48d22c8e9359c9ec2451a40c4c46821a04990ad2465a8d4dc8c40932474811473fd1d3ca64ce15a9920329232f90569e53260c74f67323a5ac34c8c8aa333ba19192b47aa3448890a2aad4c91540cecce2b438982f5204234ee4288eccdea5d1f24650246ce4f683)
(k 7 13 0x8b256469f27aa0c07b9aa826d075406a6406823dcb48f906fd40848a432d12d91a52fd4c8349832d11b92a2a9ac7c4d62ef54684862e8fa2a83405f29b101484f2425a20e67b11d398f72d4c8734681e5071f1213cbd5f222f410b68f90a7acd43c87b48982909a31d0813063ef922e11b354741e66af98f8a1c7460be5eb1304ccb51f9a89ac7e3a1e4c17cc0536ad)))))
(br 75
(br 150
(k 7 10 0x8d2640f701409093fc7fa47014c9093fd1a3443aa4448cee8c9a2998ea9c0e6a73c8489a30914eff46816c7591a0c919fe734cab43fc48c251a3f4ff405022464747949bbd32b70992468b05b91a9e020b6a77f889d4d177e8910832d9b612b1)
(k 7 9 0x2751d4845b94d5395a4863a58c045691a132ad29c3454f1f8e868c75630920229cad4c899132ad2de3a22c8558bf42454e0997e8d184c743f4ff4c8837cab420dfa29c8384ac63e123131f2ad12240a9c84ac5eb19))
(br 140
(br 65
(br 88
(k 6 9 0xdb0926e45d4efd1fa4d6127fcb47f848cfa34c5dfa576131f081608fd4243cd02c1538814d522f511a3f52a3dd093fd22af)
(k 7 12 0x7989d7fa128d23a7e93b7f8ff79a641fa794c9824ebe46883dd099a9fe913051a1fe3cdeb35408814d4ff1fe7ec7c9a9fe48439b45fb3b4c88aa9c1e4a2409831f10220582f57cab468909488f73f4ff1fef3408811e6f723a44cf39ac2452d22484c2ff468f30c12765e79c4c4ed2c40c55f2af))
(k 6 10 0xff23d1325a7aa123d6263fd0944c89bd5229b2c418c4abccee47492a26914dabc4d87984d5e691a3ce7099b8af136f589ab424c49c748ec8e127f9132ba9ac2449bfde6a7))
(k 6 9 0x15a8f20c9b1365c95a58c549084192a7788553cb5218ebfc4752626ab92c44d9a2a726aad9c85396256cd62b09)))))))
(br 104
(br 87
(br 100
(br 137
(k 6 10 0x48c741231d8a891214812ae5af50ad8abe4908f98aa5af70978d88ba4c9b1f2974088125c4ba2556fd0978e8978b9177d842bf4a5831a6d2e42d1441c55f242c8abe5ee9d)
(k 7 9 0x7c9fe26e78a2c4493aaba1c7c455ee2431d7f9151464e5f31723225e3aff08e13b157bc2e6e83143216833b88fbf50f24a41bfd2e24a51c7c455f228dfb4f8ba6c1ecee4d89b2929d299211ef19454298cf1741827c74874dc8a9e24bcf954d1d9cc5d26fb))
(br 120
(k 6 10 0x7dcac49986911638b9fe85a0c19d7341c3c2c68313948b0e2e2448ca0dfe20e173510643c26f1743d0b94a2a833e8a725e85a0d3aa5)
(br 125
(k 7 10 0x18715106b102750697909358aa9484a424266aff22a2948aac50f4b8428ba3dc566e4852d45496ce62f290ae409824e8a6a54ad10224c832ea762af91824e89106f48d6448bfc48a2a9334895424fd58860a0d390714e93948a5c24c834ec554b1d)
(k 7 11 0x1373dc7e9ee8111d3dd4a11595a05f29d22e9f94b2b66e1854b3de563f686ff1fa3f5095888e963093f420c48b0d4a58bfc205fa4ebe6329709d205f21f2812c4a54b84bac44551d9b92923a974553aa52524e42ea73157ca044a521529627ca4a50e3aff41c3c212a58e852c76866187cc3c4e8794ac7626274a1a270f4d8a094b4e62f130c1528a323cdd06ab))))
(br 81
(br 122
(k 7 12 0x4ec4c4e9399bc2445d1d5887ea12b191a5c48d32529238488e91a52a752911d455324694b3785afc25e3a48d0b44c85a0e6e4dd13091c566e838baac8589cc2d4af111a589153049d8e8c1275f215678a3a8d15699156b19188bd044ec754b0f22a215fa3e452c8c23a47bf66e78c2c78c3d7e3c40f30b0f3239b8898bbf556c9)
(br 73
(k 6 8 0xef55c740d28f8bb248d9562b4f39b8ef4dde248d1752877a3e29e6e8d8ec242273722a9cc5d561fa2b49d8ac7c4ec4d92f9)
(br 66
(k 6 9 0x13b0f42cfd5fa64848f12761e213254b6461e30b1711fe6e20cf378c266a8d01073546c24fd919154b61eb107b1a5fa455f208323def151133991efd5882b91b0f3f43f66e454fd7bc2d7ec9)
(br 52
(k 7 12 0x1f2c1157150ad9b96227eab232328f246cde3b0913723212e6e91aae3afd22a24455a2456a3dfac910f4554a64bc417f0b23b0f608b10a74dce71d849370ad20e6eab22e8f8ad47b25fa43c2b491a0e6eab10615b37478ad7c9eec98a885a1f3d10baea9aa5325e33b156789093c5e62c6469484dd7e51d2355bf423d0e244469bc5fd1e6f098e893a4623cf18bbf48abdd932d)
(k 5 10 0x4952d1831d3c494a3b0f4241235f9571d7ea647eac42128d2127d5fa943f57ec9)))))
(br 78
(br 85
(br 100
(k 7 13 0x11322eef06f8b8ae3381f4b6ef4bc7c1fdfe8587cbfd0b5f90b779190e6aec747c92355e3a3dc55f62431d0e6fd1f7151e28122a216733f5452ae43e8691c563a79145928fb3be3a61a4a5a14c7f9f33348e3e7722e1948fa26779e63a3c5157d897455f293)
(br 142
(k 7 12 0x3fc931fe918c2184974d8389dc3ba0c44d266739a3447c1cceefb3d68e7f8774991707fa46833bce6770ee77a5c622469711f3b9cc49961a394991c54f224c87a26f53fc8a8779dca73992f2390a64424e23ec38c26760e63bc263e0713392e2ae658abec4dcef2cc252607325e1e89c84388b226f5532c55eaa5)
(k 6 10 0x11345c216734c8ff4250b529261159bc2c52c5deb5503b9cdfa42e2a455f2ad038a964292a5a23f2578873102484f191a34a57a80e7533bbec8fbc65225c8f9cc8fc5498bd5f30f)))
(br 83
(k 7 12 0x23a7988e9e61e3fc79c7e32870f5418bf79a1e3cc8fc3de23cc79c647ac3df2811ea455f21e6778e91d4b8f61215163b0f22a3cce71921448e3a87cb487bd506990ff42d7e878f30e68aa0e321fe87c95e21e67325c8abc63e47485afd0f12985bc5eaa510942891c3cf38f84250679cec48e1e79c7e4a47e3a4265a47429c3c8ba1e89a0c84bcdea8d)
(k 7 11 0x1f678bd47d9e2930f392a3a4dd1e4250b3250f476924248ebfd0b109399e23de2b3b41891c3cf31fe25c8f84c74929e69b8f90945410639c861e106658ac75eabf08abec1fb41919fe8ea5d321e4475f693126977c87f9f27b08a974594387cc552d40a6c7787d8b8779663a475f6475157ca4d92ad)))
(br 96
(br 85
(k 7 9 0x4747c834c749cbe51e039bf4eb1d0d29c91f4dce6f949ab44e4f53e90942d0f9e909568932727f22c3ed1642453bfcfb499ce3aa522e4e55d1ccee4dd1322e5763afb498770739ea3a7507739ab41271dad8ff3c50f92a26678f819e520ce938ebec9ba2647c1a527378ec265a8d)
(k 7 12 0x20c46e5a8d1f213739bec9bbfd1a931f67890f0e6fb3c63e3c5ea3fc19c917fc648ebec7d89aa3612f14990943c3c612858469e7091674dcee7dc74e73b11e4dc7c84a3af55fa94529f23e43e502838781ccea911fe859f28110f42d064748ebfce6a55f881295e2a7))
(br 75
(br 86
(k 7 11 0x1d51d90bfc47592fd4248e8c98abe47c88dbe4ff64a141fb1b7c99218dfe44d360ea3ebf48ec243e4ee795584d11a7c9dc7c921425fe91bbce71f039956fb4266a3ec55c264628f1d1ef351fb234c885588732ca0ee7d1e63afd64cb41332d46e428aa3a08ebbe36c97e92111d90c6dfe236fd7c891122a54761293)
(br 88
(k 7 11 0x22423e327528aa488f1ee6e652363b092721193ac263a2669c9544d64bf43251d23b177e86d0ce8d84cb411b238491d1561ec8f9bc5dfaf511544d924a48a9fa84c8d16418849fa751238a8ff84a0d8685)
(br 85
(k 6 10 0x7dbc5093f44251a528fd7cce478a527cc3c0fb43e5a8d12648e2a44cfb96a64f21127525a51cff24d233ca65fa1268d296131d089bd4f223f0f7888f95423aef44cfa23b1f1eb132aa25fac9)
(k 7 12 0x1866d90bfc3fd86f11868ec243c5fe848fb23b0961c7c26e838491746d097da4c8491543d0978bd43f50208db0e46fd4c8425866d52890922ff049986f13fc48c8e6b092524252d3d6470f4688cbf5f24643aa544b5221ff231ccf299212a52429689384a363aa7))))
(br 83
(k 7 10 0x10b2127ec75293fc1fe99129529fe838ec3c4b51b9191921f2d40823e3d2161323465fe8d1022173507334c76362348ac2e522350923f1d3f5febf085a1e6d4d50219c8d91f33bfd0f2468d9e67f88da14673ce17354688fca485d3449a6a7aa354af1)
(k 7 10 0x41c64849098ea2afb08f3b89b9df093ed26f11ea4751e4ec84c7d8642d0945484c74859fe849ef3b21e84bd506bf07ba1249cdc8cbfd0626c53440cd51d32a4df64248d9fe9b11d8d9fe0471dc739bcd49c8e71d84a4d1aad)))))))
(br 119
(br 81
(br 101
(k 6 8 0x1212728a8531826593c04970e2808fd0ff8b8839bc256224f2314a378674e51a275071760c14212871a60a4151a236ff12b3e87d91c147fc2562f1)
(br 73
(k 7 12 0x25a8ac049088d809fa1228d2665a971f245e127e890be44493225cf23abf40eb171668290c263a243174255a1e602ab0f2255158085593b1522e95c24e2117474c39bd6c5694e6948c144ac4ae6b0925701469094054a1734c53744c5c2367a80923234ae0af1)
(br 66
(k 7 12 0x84a03353fc3f56245480cb51b231627c8419bc3192a8f11a7c962478b855e3a458b3411351be3b2d08b8e91d96c8dee4747d4baac859fe2666a9487526a406468b26a9189729dfe598eafc1223fcb3292621ad2246d174ae1335469494d445e6b091099aa2d62f1)
(k 7 10 0x4cc8c4cbfc80ca409520ec33140556212914057f1d1224a91345d2b3784e9e32b1561952b225e317a385593a78c5ca718692a1e462bb1721c808ad289b44251729d2259255ff0525a306728a83ca5b234b86911a9e9121a55b3715a9755832a5649442cdb4134a343f4d2a52028a9099e9177eac5e31f))))
(br 78
(br 100
(k 7 12 0x1171173fd57250b72ae5b0510b92892aac8ba26b77e8156698bc165a81093415724b444cf74b12d8295d8e9cd6e91085a26735b892a5a8155cc424ce614955c74b9429234752e25c998b732df71d7f8b720c5bb2c91aac8e9f64ddf2938b88eab4b723e42aac7ca4e2623b49055559728547e1721156948ab7f8fb16e253534bd56fd8b8ab266b785829aac32e5eb72670b16e06929cb55614d2f49c5e0af1)
(br 86
(k 5 8 0x4844997e2465b9dc9390c74909215f9157dbe4257154085f90622e691f556819692705)
(br 142
(k 7 9 0x7782a465f92d5b87c9848aa5a9955cc42664624649a347f93b91926995582ca341ccee25d9649a656e2dc9b9f73b24ccb52c8439a4611639927050cb2c219692692562afb5b88314a294695b9cd7e91)
(k 7 11 0x1f678ca424df678a94127157dbe4458b92dd960cb78ae5270514a4156e48cb7294f916e454f191c15163e4fb414f14996423652829050733ba66aa4a43bc14f953884a168aa0a45440c953b789dc78a4ccb52a0c5f90b789214b515034a9ce629c49996b78abec458a7bed1742d6ef11238aa16bf948b74b4228ee22a8d5ba4e0a91))))
(br 96
(k 7 11 0xad0829ccee212870ee835f8458e70565a9448d16203293e4e62549ca04ad82885a0b390a53992d91c05e226a94a0a91236858b191a2d7e5148297f2911f5894af141a9c1dc834041e67221335414c2ad478849dc125809ccef1f26a48c4266a77809174255a41cb51a4244694b1721684a0a4165a29c7741ce42c4a55396e1e2a523e246b796a34ef0145884a6ab115af9282409f222d090eeb99aa350aab)
(br 75
(br 101
(k 5 9 0x12d45509101908fb4151d404918a8c9475fa2570547612a5)
(br 73
(k 7 12 0x23b09101244b284bf4849e21f48d3f602242fd64a943e5120ee990849468289484424b2718e87d0998d9dc474f98d87e9e4859794e0247478c14f9121204f929bf592ab20a2365a24448c767a2ac8e973453b81e63aa507cc6d2380ae4a6a71fa9087d649322941ff2d4266a8d11b7da12529331d41522ad)
(br 66
(k 7 11 0x20440a2c8311a7c992ad2367b86384906172fb10b9e9faf111d7eb248aa3a7ec8d16b12023fe3a404ff0aa1e3393ec2d9212d8bb2445d925510b648c98e8c95cd0cc615a2b43c4fb3d4b4fd6492d5263a5391844c74ad15a7e88ba82f796b2626ab)
(br 59
(k 7 11 0x531f225b0147532730914ca0c326164263a19c9b91d42dfe78c2506404f14588321646a3a738fa9421290922ff418909e4911228d1f29939ab40ad8d9cc9a90264cb6a61fa78c6c529924855a2963a790c97e846c04809fac978c7c1e4ad7f9923fcc98ecb6863c4fd23a324ad22b1d3c8a578d24649011e51a3ed418ecb646ab)
(k 7 9 0x468ff4ca9c3a91a4c8fd64ab445ea611a53918c920626ab11a4c85344c91a2c48a0d6248c64c4d561019acb4ab324969fb235685c95701162558325fab129d84425632b1222ac489ccb22c4c936ab49b1f)))))
(br 83
(k 7 12 0x405214548d9277fcb48aa5a8b9fe46ca590a46ce6ff9a86928633b0c8d2373d94849c6cff0ce8d9ce3afb1066188330c690c3ad8d25b9688115b5b1fe6949c14398c39689aa528524c829a67a14a22c2dc6785dc51b3524661a16aba363390b5bca4ab8ce127235bc14eef118630ce648d0b3fc859fe85b89294151d20a8ea16c3ad90b2172924696c14418b725b1b39c74d2bf)
(k 7 12 0xee42cfd649cc9317e21586324f165ac43b87d9dc1fb493bbc51616e7724a42676835f93d3f4424f19d9163c51e7747d863ecc965884a2afb0cf0504ae6a8d3383bd25faf149a94619260a52043b8ce8d9a8ab99496bfd1b8ea4c47526b77d87325ac32a21465a84a4e0a1154266a3ee3a829cc40b0c829351871d187053b905409214252d7fa0d7ead))))))
(br 124
(br 96
(br 125
(k 7 12 0x214b720415a41ce5025ba341dd4e22c8357a54428950b73fe3a7a9f48ea14b217317102a706d23573474190120c4853940a9d5a9b15a5f840a0d4e1cc87a3a85558f55ba744084dce5561f48d5c8ab272815683b8ceab29c404ee53ab4e62bcad15a5599c4e97243d1d27a8ece5571727a8ea9d0a93)
(br 95
(k 6 9 0xa385c951d0ff3995a0ff8e9e6734e9dc0e64e9dd5620d5a22d4622c476329d53c7c5391d43d165690f11640c9d3af5)
(br 85
(k 7 12 0x24c4dd26831ea27a7a91d4d55b3742a3c4e8857b8614e489a162e9b0855391729e1e09bc4d0f4154e8bab445d5a8d9ca048b89c95e6e4e49ba151e1f49d21e8553a2c232a756a021cc931ee839b9373fc9cc3e8608e8324c8ea02731415690f46ce63e77)
(k 7 11 0x494f315d3eab4998af0ef1f32ebb1d0f54d88bb2d463cd5e1027d568811ea8f9cd2753a0c3e9726589d7a824ca39ba0c9b08d51b2e2e3fc8107aa064e9ca0d4f0f15a2e54e2b49db288d11b1b09b29de65693741a044192a46ae55e2c420d1e23c93a728153ab487a3a2e65641a75ea2048d08ba0d02103394aabc8e94745d36b121e21e8d9b89ba362ea321e3ca9d9705))))
(br 78
(br 64
(k 7 11 0x833cd0f1062fca714e67276838783d4e6a715e831377aafde719085a274192b2446493c155a4644953689d0592fd15e5f8ab2dcbf29e1e21ea72fde641841c147d94e7a9e55b150419f6af958af29cb7455458795a0bf55cec25c5555c7c4d92626e2628a6141abd924acad2320ce44d6f65a093d46c3deb21)
(br 48
(k 7 13 0x2fd050af4864a16efb2fe2a82cac0b799aac8ca9e623ee431d17228c835781eb214c4ba8328c3fd3273538a33fd561f6af11631bd56f0f15e5b8b7119a8a8298a9e1e29e95abe0a4650549429ea3155fbcc1dcb72fdfa26f050b98f8ab0f3a7ae4ee57c56a22ac5cc7c5151b2e5254d89ba56634185cccc95a6e833babe42c9)
(k 7 12 0x23a7a9e487ae45b91d0e641bd4b93ba649ba1e24cab9d9318f842a6c831b414d06775789b106af2dc2dc7732a4d72c92424ac3d6431d3cd7e0932bcb78acac2ddeb1d7d9411177ad4421506518a7399268f85b9744b8e68d7ac842dcba0e649ae4f54683d56e5d17245dea8da8c561e0af14ef5878af226f579d460a71)))
(br 126
(br 87
(k 6 9 0xde891dd07370b18e8972055b1902052ecb3391310258cdd0656c143fcab448855c844d378ba147d26e2e63e8b5891320c8ba3647ccb9990689a6c8f87d89a4d02c9)
(k 7 10 0x8e992ab2e4ad22664a1423737538a789a4c8e95a18645ac57e2c458ab6320ab512b445ac44dae5931f0712054e5cb2c559920999bafc56c64c98f88e95a1ee8b41cdc2c62e45b250a0ad9ba3eab08f8fb252646441ac423c858bb2596a3))
(br 138
(br 87
(k 7 11 0xa6970ce8d07b18cf328d1a7912a4b8fb4dd2946ac44695ac90fa2c50f4043b9371d4a8710fb38a0279113299064d9851aab04a906fb324da16e49c3c95bed053e90115d51ce32110632e1e649b51ab90832b6322b60a25d9220d1a0a7879397da347d936c9428c914e20d366d09b559067d1132f94e324f34d9068d30826ca77aa341e6a74dab4f281)
(k 7 11 0x3d4cb186468794c9391170f40502a70c98e83dcef1d4c84d8793ec7c3cbd51aab11f545013e8c93683de4280a151ab907dc04f24cab446cb93684097445a35ea2b441c3c1acc6474ad8d88345bec41b250ab103ca9e1e558ad648ab3263e22e8d264b17a8c908b45d4e794988b20c2adef0f22e45b250a43c2530f4651a64ac596a3))
(br 144
(br 87
(k 7 13 0x1744ac749ea3a7aa34278ff4bab487849a24952b5f62e47da1ef546840a4d9223481325811134511346992b91722270f40bd52e6d1264086195c0bfd552a518ebfcb915a817d95620c32d727a88b8ec3c7f8817a972fb46865a8a5ccf47f8ae55c759285)
(k 6 9 0x56a149884da3556263355686d1933d5cc7c9e8da5c90f4754ecb08d55846c3d72264559e55af5087a9c53c7cda15aab3250a65855c5c5b87955c3deaa3))
(k 6 9 0x2babc1ccf2a722e4f54eb115e1ea8d53a0446d621268d1865711324cf546a055efb07113656a055e22ea311d8ba3d62c91353d51a4d55a43c589021f593179e8791c4b10fb58b263aab))))))
(br 139
(br 74
(br 120
(br 130
(k 5 7 0x48cee57d3c48c6324c833bcdc294ee2462ea74a349846a0d5f2b)
(k 7 10 0x23451cdc57cac4e94a2bd1aff15620d5e5b54a2bd1afb09d28dfe16e9d7db241755e468af25685d654a256af5890b0ab2dd3afb64c54122813d8852bd6215e8315f2b46864a8c2e7398fa0e161dc8511aaf11a937dcd44ad1a51c8d9492b15e83588b12dcab28d921228115e5b91b2912b9196341ac5f72d2320772be3f39528fb47c579622bd4a83162106af52a4652fd))
(br 126
(k 7 10 0x11f2732d29496ac43a89bca4b141aac4842bd0339528a6cb56216283246419869194bec58857ac673190b14dd56294913048d93a55a24a9a365593a9b7d8b7196a510620cab5792eb113a27506c18cc745194e156fb4dc4b9864188330d23493b88123ac1498898937d99c3792e912269ba0d5e12f391824bc744758258a0d9705)
(br 130
(k 7 11 0xa7172af196578d21ff270de97988af408a70b74d8c344abc539dd232d14e518ab2e430d4a53a44ee498b928d9632c30e72fb10661cdc408b7162cb5ccad5f15095a06c29894924440d849594e65cc62a15669326a29d05ca6d6e5385ccb49692b8ec9c479733949840cb51d0ce8d1f611ab9959bc42c9ca3572835789d23a5789d5ccb437a3a4dcb941d74106a54788d5cce596c1)
(br 125
(k 7 10 0xcb4b97230d23210a5325224e88d3264229420d5e4e54a8d60c949a840b0491948949fe9158cb457932296422bc9d40857b0ca548857a6c4295f2b58824c45a4240adcaba9a7593151135b93952827289419928523691589552a6ad8b72acafaaa24a9a6e4208549bfd1b275831d)
(k 7 10 0x5cc3c41946c98acac475922755e0b78e9935396c4c4749d8ca1e11641ac497274a364b2c1278ca1e24e3a8d60846cd4c90cb0af306c2779bc764224260853b0d233521e48ca441ac42bc65b051a5588fa6eb14bc7432d3612e9b5b956484915189158b265aff)))))
(br 64
(br 120
(br 83
(k 6 9 0x9791a9e30c588ea837ad1c4d52d1069b465f653e0a29e8ca4441abdfb390af4188d4989348deb0f)
(k 7 11 0xf511e3d52ec309d192937d87da444893ac94dadc12da4a4460a0d360f561a3c9b1ea96a0d2eb107ece48316242d3ac98f8928fd38ce50f12641b044996341941525929d7daac494c94ad361ac2fa6d2614a46a5609a6b4e522fb61892a3e95d5c4dc3bcaec661cbca39370eefb9c8894e6567b25a859fa1354b4fd449eb637d9399599d06af))
(br 96
(br 130
(k 6 9 0x53a4c4d92641bd449906cb09b2e65a14e9320d13578a72bcb965ce4538692e4af5583d4af89ab5363d4cb2bcb9419842b53632e462ac9b898a72ac46ae5062bca71faab2b4419364dd1356a35264f)
(k 7 10 0x56bfc1fe9b488935692b4e507191ea7e9214b490a5a42bd4fd56a72ab1961968d92a5a127a6c65214b5eb0f24a96822641a6e5ab1308832b4499562dc57972834d89320d4f291fa20e5ab1278b10a748ca50afb))
(br 78
(k 7 11 0x64cc54119641a26f73ec43c8346a52f513732ca744c834b889906ad29e4f050a0d1d064155a24c42aac525134d834d0596b710aaf64bf443e5a4b69a1f6529377ac3cada083de5e85aac4b53626d96b713665906af64c84252fb4692b43cfb0a57dd34f224ca4bec9b29ca495e838287da4a42e929b15657a0d9315)
(br 72
(br 126
(k 7 9 0xb125229c9b20d632d1395892f191862dca5a69195886954c58c8c318b141d8c3ba3292b0e52fb1062c4ad29e5a2724b9394dc4c9ca0d5e2dc4dabcad29d270521697824e5e9b5b835a4c9b20ccb578831135b9394b51965a6d62c9)
(br 150
(k 7 10 0x1069192365d3494c4c65a26f70fe11a4ba4c569628330e32ff14e5b95a15bb0a352f15e53b0e6a29c9cabca9a5eb7949192333526e4555ba9d344d94e43d2e5bca562fb12f5695e24d4e126ad12641a26af29cd62355b4bd7305)
(k 7 10 0x3ecc927a7bc64568a72b52618c4d8d69326e830d64d95b1357c144687b9eaad8ca1e11b3d0aed8d1a1875d56cd419457c64da5693b1871f32d1b4d7d89e8fb3dc89b2d1aaf64c846490f325ee2b4930839b893a7abe0a1366d0835794e8d29aad0ad498ad619fdf715)))
(br 87
(k 7 10 0x234c912646846973059c864a352e21e64bd50b2d186235261f68c9b5060fb46a4e1e106a53d50f1ea52bed5a126fb3dd932119220dee4ac4d98c9312f9ba0e0a1e4b1a0c2367256b0df7151414b5054652e2269bc1496a0a2c4a58cce506569150ab3921441a5c21539348a9a833922a4d92fd)
(k 7 11 0x29cb17a8b729c64a1e82ae4f32d1ee7a85c88cb2d4afb9c8b92949314e535732d26ef532e1e64c8430df62e4b195861a94b92c506136631f653a4c58a0e1e106b926d93150a7295865891911965bdc58cb67244cb725e26c8385ae4418f54dac592fd))))))
(br 120
(br 100
(k 6 9 0xa32932314a3d562518af162578fd51bd5073722a3b89d2bc23e5ab182cac519ea2ac55cbc51c2cae9365449cd7506b17ec7c14d3a4d96246d2f5583ba756e1539c8894e5fa46a4d5efb)
(br 88
(k 7 10 0x4dc969fb1f3ec5b88f9187a92d8ca9c9b4689b3ecde911f70f11e12e8f9b86b12e8f26e920da46a5d732b2663f4f52e95d4151509dc7e72fd23e6d5295112b7ad344ae5a1f5eb499188fce49b9f7551eaa688f96cae6a83)
(k 7 12 0x911a54e1263aa9c839b84eae4af95c14498fb5b841c7d090579de6f0525229f299689129eb99abee723ee1e1354dae43b9361473541abe568d1f647dfa1fb1f3387da0ac10ceb9958b93ec9b29e1e29aaeb043f505609a42bcf51ea6d13b3b95e7a9769a1473747dfa79225061868f20c3492641a9d22a5)))
(br 100
(br 126
(k 7 9 0x10aab2e432d3a559515c9844e89d2acaa15f378e91f26eaf32d4a2644b9334d196a55cc8451831c748d9a59623c2764a9b093ae86324e3acb5b8998af32ea66f26497a4d729108f2ac96a46b98f89714628d1e2242ebd5075d9b818d722e24547a449b84547a8d96b1)
(k 7 10 0x988b74a48f2e52210a5d23563150b1479064557227651aa71565bdc8a88f0af3eae52215130d245b9732d32d3b050af2dc4dae522136b72be4216e23572912c62a23a42c84136b7196b9a88672dccb90c553afb))
(br 130
(k 7 11 0x558ab468fd5c8fb3d42ed242ca12cb4e9c4558af2ad1a5c8b94e9845195626cab09bcb66aaeae51a0cb8ed747a92641997274e841abc20e4ef5047972839388f2e672cb52b0451824d1aaf0eea529e3628ca72951e29cb71498aa953a15d4e6e2aca35729112e25d1e55972172911355ca0d5e2e42e4c24bc24c17a92326ea51068f2e596b1)
(br 125
(k 7 10 0xb109d8e962b72942acb12e8b92ae6a2ac9712258c554a831397e8558ce8d8a89913946ae48a8b99ca9432899225564ec76422342ae3a85608652e4194d31548a4c2ac48add3213ab72acb93045ba451a25c54d23155288a9fa971968da456323)
(br 135
(k 6 9 0x52d8c7aa8c2e5322bcb70f591ae51a3054a20d632b0938e88d182a52c5eaa712616260a945c96223ac12c54a8321293b985cbd646cb)
(k 7 13 0x215ea8a8b99ac244266e4e8609fab105894b5d4e6124e5fb370c12c5fb2913252a7507190af212a72e51a10995ae5323d51952896c544b51e5cc2496a32fd58a5c14e29e5ab114e8d84853ac5fa3f451c2430c52a3e124b5197ec7c10ac149a9e3a46442bd43f509aea2a5052d2425291958bf6731f22a56535186479471d849211325894b5d7ecdd06ab))))))))
(br 74
(br 149
(br 130
(k 7 11 0x13647ac4a322a7883da75724552d3043262a9d5b9dc24af14e8831726f22cfb60a4c518a32c62a7881a47b78ae53a29452d741bd6252ccc5c91d0ce8d52c9582cb0831beba27425d3a8116e61a44b112e4198646cfb30cf301968b90de2e51d30ccc8e91d378a51ff1d2e51b2512641bed8232cfb26e5ca2c2c69e7dadd0f8a9371e645d3c4ea5a51d2d46c95e2af)
(br 125
(k 6 9 0x4ba6c1871f4b982a512d25a854bac43042471564a74ee49adc589193c66a16e5310e9ba0c5ba4c8ab0e52af1625b95e12eb118649abe362c4910b196a42af15e24c795bb05fe12164add3b1d)
(k 7 11 0x6595f1948c428976591957c742c50691a3a2ba8b64c544e823446aa6af92ca5e30f0c10b93b90a2c4b996a5e464a61e11d58a14a3649150b19acb52508d57846abcb179d75e30115d7884ba9a3051b0f13a294af60c64173214eb243257252894aa28d57bc64a234c32644b8a325d6ec909b25e9e99986b19688d058b0e5a970cb5bb263aff)))
(br 142
(k 6 8 0x29c64b2c898fd3fd968921e3f50b43e8630c5291a64d866e77064c4e6612665c8d0f53a6c97a1e7f8a5cbeaaa184989765adcab11aaf44850d23a49dc932bd36fb)
(k 7 10 0x1fefb23440923191567fa6446497986fb3c4da17248932ff96857c2cff126579360f18fae4ef0146cd43edfa3f5e23fcfb09761c0454df70f968fd4c8f11017d8539f6af78bf54a1f715196578fb60ae51b2924a7b91347c9b1de021dc51c7c92b2dfe1dc92c7e161565ba75f6c9)))
(br 142
(br 100
(k 5 8 0xbe854eafc8ab2c3b95e658bf9bbf4938af9b933010cb11565a756e1dd56234852455efb)
(br 82
(k 6 8 0x4ecf532c3d4f29707ea12773d66eab26e3d54e12e9d3dd0965c3c1dce60af809e52e20c4bb2c488f2a7878af32dee5243594e933d4af1224489132b2e6efb)
(k 7 10 0x9117ea31f648a9c3ec7ecdd12ab0f55f849c6c38a754e3ec1969132cdd5e17e9b9f73514e3d66f2355857becbf40448a9c848af7dcdc4dc7dca522cb5ba344e9373ec25cf77d88323cbf3d66f2355845646399dc7da4c7dbd44252e8789d7db2d6e99)))
(br 148
(k 7 9 0x9d649ec4895e658917aa34295e23ee724dcfb12f1b64bf49197e20c917899209152bc420d2ec98fc2c3c47da6e8d8f84ba044b96e990a7244b98fa365a29cab12eb912ec916e4ba647d8976491f26de2a57ec0423553ae88d538af29c32d3ac927a2dc9ea9d228d295e2324b711a2bca74094a6484091b2d5bd4df70f)
(k 7 12 0x3ed010b98782acb9aac3dea25d2d848fb42428e7696997019aa34659ea43d3a25e5a17f0f3ed01a694d7ea643b93d1ee809f74d9d8fb40596425417a93db28a0cecf532dfaa51962fd157b88d4b6022dc9d7d8a50fbb2ae45957252b2dfac904eafd3221e78a8349529354288d2955e50414628c8353a35e33521e574fd78a963e4c4552acb92865f9dcaf03bae68651c7d930b))))))))))
(br 86
(br 130
(br 84
(br 87
(br 125
(k 6 9 0x329ec16f6540488a2eb93d94c4d8b7204d626f354fd173dc4c7f9172032b6385121c8d2caa8a2a5d9bb0c7fa6e17240cddf2065298d737958a89962e93)
(k 7 12 0x532668b9538498cf308d9bb0c53e0231c9724c819985ccae124ac938ba6c638c74d8b7204ee13654511a78c78a9749c89ba2a044356e8d3e91118ea125c50a1e81081194ee49a361224cc12ca49a362f130f610fa19178990f31de67b10ec33c8f344c639fec324d1aa7))
(br 136
(br 132
(k 6 10 0x9731c99a4630eb64ba9c51e3626661c6d239fafc99891a9e7efb1154393a31cc313abf2f8971148a96c9d5ccac4fd6e1d57225c81123a8a7c4b9512dcbd8f13126618a2c4c9330e5eef)
(br 168
(k 6 9 0x9f91386cccfb0a73ecefa287d86adc21a1a49d234e8f34d6364fd1b0fb0d99afc25e268b89f1ed4e48c3dccdf6c72462fe4e49e1a1274fd0ebf3ee363ed8ec3)
(k 7 11 0x4b93f5f93f5bd3c31c639733f4d8b731c5b18e97898872753f5fccc2b93e49d333d92731cef4e8c78d833266899ed2323693a461ee66bf9fa9c8d923779232466d0a73a8a1438c729cf7339fbec48d27779233bcfb10a44afca19f84f90ebf3ee36c31f677881145721f72b1f6ef173174e87d29cfb1f7171f65fb0e3715)))
(br 80
(br 132
(k 7 10 0x4ac5665630c8da4621cc395afc3ccbb24cba8fb9cdc5b8872de562de2e204872358f1311d9b9454e42d8c341958b71268f13a7f9027b998c324eaeef18e618871ed5b514ba0b731ef72b44cefa089f46d2317f2f0bdcae7a2fd134ed050349)
(k 7 16 0x1ec17e563050d899de9318e498f69b13f51923639135b8a33cc4eaec7989b25c8727c8d89b1c36a3644e8a81077a8e8aff2de8213ab70f6bb08718d8e9b999f413b136389326c24e6e89c75831712618e49c6c9cc8ca2c760216e7b48c93779514e42dddf45282a2a72c789bec5f93e498933b877123a290b0d4387d8ef91a1d8ec3))
(br 73
(k 6 9 0x5049bd451b07ca3a61cdcef571de275729726e86a3608195cdca712240bbc45502b98484251f371f647c5c4cd1d9b9dd828d)
(k 7 10 0x9d4245f9875112e1367953987010a0a6d2e809d42456e8b848c6c79538916194427d722e62e26d4e2ec8597cb743e121e71b2744e8c232c257e810a730d412885dc2435a1e2fa9d0213f5394448e7e17c95c3e12815f84f9864c50114ec13a9093ec2f884c2cd6a7409e4539864c501304ea27ea71470940afc4f91e5189130460c8cff61a36ae85)))))
(br 99
(br 97
(br 119
(k 6 8 0x910ce3c98285091c04f206947c8d8245491d44f948cb4428f220d231112f19d0626f5925693c443388525c8d1e1e4912150ea1)
(k 7 12 0x2bcba9185d9aa4448e32a121a9189125ac19aa347a9353050a0d27f3c83cc654248c42cd51a8f11e1e4910bac14183aa3c464913483d66a8f3a8f34fa0cfe4d4ff1ac216467f8913066a8346cac3c92249d237e89a9e44b61a1866a8526a9146a9c2151e4452227f1b1064ac5d2304b50a8f588f20bb2d44523353f8a127aa8a2a9122a958c84ac8cff091968612462b354689ac5dfafb))
(br 125
(br 145
(k 6 11 0x2548d16298bf458cd4408b92c420dfa77a04b610258aa2fd3bcd240455d4f42ac66a24458a14545fa779a52b2d2322145c94e9d10a9f4d96e21434a74b177c442dcb127cda454bb21502a1)
(k 7 12 0x11d09a5cc5c2e50196c6c3d47ecb62e7325607596cd44de5b513f62e830ff4d96e285de26a632729b8d8bb08141bbe323bc7796f2d16eaf16e4186320ddea18a8b7464398b9a7cd4a8a333f88ccc4b67e08f96c5c8b93146e7e9b25aa3a36a245e3216540cb5fa2a213e8f8091b0c68f10a3696d632d25a84909246a311162246a2f59a93344447cb5de4cc25a9b244ef4f4dc8ea227ad1c52e5a9cc5d6f13))
(br 83
(k 7 11 0xaf2129991193bd44b447cde2e9381c902b5a0c2065aab8992d91bf44b527a982bd113c9ec4d50a46e9eab998692043ca151b9188303f3c9d49c869a3aac55c6e269b106998b5a0cab8987308f3a91158a0c9f93fa4aae46ef050491d44a240cb4f220d2d13589bd5223cc57a0d0a8d)
(br 132
(br 119
(k 5 7 0x1420eb11285072b25e20497d2542142609d5159682ac8306e97a8cbe2313)
(br 137
(k 7 12 0xf509f4187aa45561d4888757aac52f350a14091512e4f9d48883aa5deab19a86112e5dc44888d29112f34a847a86d88ac6a27f1021068f25e5a57bf44d51148ea24e62e1a4284ea5b53540d049fa38c1444a11493d511a89a47a83997679186222db49509d41ccbb3a93a8aa065e9b25e2ed420ea36ac52e28556b711540841abc30bd66a8d)
(k 6 9 0x11746d3329251d73230f52ee66399e6544a1918508977a95f171432341cdc4b85ca5de65d89722a5cc8d3648c8d1624f9364551b3508150858cd4817ac65072b)))
(br 139
(k 7 10 0x1331ea969cc0b72d284afa984a9732d454c19183c9832395a6c5787926a46a3e5a4d48d8a88f24e9c985824542be731908f235422c68f7a95f511639695efd9ba0c25c7ac9d3624ef541842a842d88d41abe7223c9b26a20e4e23c27cc283a8bd5821827549c3a93a9b2ca489274eadc3f8e616246a450618339298a112e9d244fb519688109d4098258881b287d19269a8cb441abdfb13)
(br 62
(br 167
(k 6 10 0x2465a7a8e68f0638d877284699192380a6c1429b998e614242a5aab0b7969429b91bbc4793e0ea4696f2d4b8b7097348b72d2142dabc2d8a6a14d84bdde852728aa84f50ef4e92242cb55713)
(k 7 10 0x49d1b1fe9ca5a1065bcb5e72b2e67ea5aef2025b8b11df4742951594af7e8fd24e810a15d92e55add3b131360f54ec9d35465061924696e8f09d938a191a0e6e2dc7326c258f52849fa5eaf214c6831353f91a4bd3f4d8a15baae2624448cb420d62850863197641a85df33))
(k 7 11 0x1ec7311a93a0c2dd1e5d93515e50c648d41cac4b8b75d915544c1182b1127868919a98c57a350623488c65352dd57132468c8609a4b98687b10c9ca2a608cc83958525359791a5b8cc2752e4198c4289d88942ab89a6ca893922b49428a4a1a9b0c186a0d42ef)))))))
(br 119
(br 96
(k 7 12 0x127041cf6121ccc32ac86a0e731708ba3cab9c9f23ec9cc5c518ff3dc2448d1ec324e8bd5cda45c91a4ec386a8420cc3868fb29c7dd4533898fb0811d4aba98674f95134a9c436ce93b0e461f269081b0a441d66a27d03092e423c9b20cd2849225cce411d233490727169585225c93784a162f2d)
(br 78
(br 136
(k 7 12 0x5b9492046d97d14b8a57152272d28a36c9c17e6927e4627c7b93a9c324b94365a2473d1732b8ac5c2ee269185727c4a90236cbe8a27b2b8a841a045ca565afb13d0f65893f4995841d8c1b68aa8c4e5f09)
(br 80
(k 7 11 0x14d293451538acb49791525e4693d448c842cb434c569225cbba883a8d35912f1a65a8ad248ca1b5130ccc428c22c62a4cd154b50da8c5c348fa968814668a1b6a2fb17e16e58d3c5d318b707b5bac4da0a324e9e5fc550309)
(k 6 9 0x2e96e45d9222ec934cb496a4e9305d1a65a1a43e9517dbe5269128a109b0cf484d16ae3f453a2e20cbf99c545fa5e20cbf95c26921f68b91584d865a811099ea8a267151024fc2692b1)))
(br 72
(br 132
(k 6 11 0x8f23a8ca5e8b89320ca99064996e56466164749ac566f570c38ba56a884198c3fd065f5889ac5d331732b0838ba57378ad244f42dd0315b0cb4589869687b2c4c395844ec6ab2e65f11)
(k 7 11 0x186850fa404b122987751e4216a7a78f9285867dcfca99635c8b730c29586a1187113cc549f861bfcb9499130f317a4bf46188ab0d4249c9798723888918938cccd173ec50926284938ab0e6e24c97c45575126e7f8813e5495c9511fe9b96e4dea261998f905596e4689add4e04ba4e6e512e62e08aab20439afc4dcff28adcb97d85110a694d4509b434937a8a5493a6e8bbe5872d))
(br 93
(k 7 10 0x4d4932843ccb4938ab89bf44b5fa11eb12850a3c8a11e4fd0b789a1b2d30ccc1e63a4651d7e84094267222798a83396e81184499113a901444d244d028522225c775587d5b869409e65afb1427e877284889432d142674288aa852d25693c44f2c32924ad623fc5591e7750889cbc7f9732b8892b1624ae2b492272d1139785b95c450309)
(k 7 10 0x23cb9061588615cc5430bf4404c641a9250a227911e7e8b91118bb250a28480a22b922ec93c86909b8e8fab72025bae489889d46665462ec930cb45baa21ff49508899732f1732b888832ac4e49f428da1b6231358c24508a14288153853e7253a15620daa13f414323476722865a8511742d0a50a22796191110a26ec336a84811fe4092b88836cdc7f9499bc5c4dc8e4192f2b42ac612a3)))))
(br 124
(br 96
(br 97
(k 5 6 0x8dbec4e616a726a49cdca590a3f527171422e50d4dd0727)
(k 7 11 0x1563f526770815192725afd0e75149b5c5187364951235390732e69727215268f23a9692d93a729b087a6c9317289a0e4e4dd139c94c3d67251d378e91d10b2d0af9bce6364b444d37ac923398b824ce75745e32fb04dccdea9688dcb50b429170f522e8386a3620440a15569b9c89bcb4f51eabf10d4ddea498899339b939adbd50244d434fa0e4ea7))
(br 126
(k 6 10 0x4cc49a5b2717e1de6f1b0913b89d498b92055f1321616e91204932be261564690249a4442ac636a730c2bd6e274af4088558889adca8a4ca891440926a730d2317)
(br 138
(k 7 11 0x28430d42a32ec3eca740abc5c9022350ba9831947379687d94eb122e28586a38d88157a1417657becc3808b7509e4539f63e889a6efb1f54216e5cbec31936408a15b9f5629d0932dcee2caa4cdd024d4936182dc93469dc26cee4991357a0445d274d54724ea616cab3ee362acc324c6badc5b986af9b98cfa91)
(br 150
(k 7 10 0xc323646d0d4da96af0fb5ba5cbb23646c46df7433f8812e51a204a114f014d85cc5ca730e4e8513645d6e938b749d425449b0e6b749c9396f17236a896efb58a742ddf60ee8d2de1e11a31d3ca8beca730e362349b187270931ce6e5cade2e91)
(k 6 11 0x49c7d8b753dbc2dcb2b116e16e6d3e85bc4d1746df649d1746d4e45c49a6b1b6188ba3d0d2168baac40976619e453a2e7d99226d7642d3561cfc648a161c6c40abd0b39)))))
(br 134
(br 96
(k 7 10 0x2bc46a4c4192715c67b385fc9c93cacbe8126a8c8f51a6a27709bbd6a22e458bd50b4285ca6c7ab5d1325aa8969544c283938abc74a509b42cc2b99cc5c5789fc8c58c9dea14542a7220e4ef52be1621e216469f21e8127e8b92d48e1e27e4e830ee1eb394086942aad36a726e27317286a894327272428854995f3741841cac4066a59632296a3373b94ec3)
(br 78
(k 7 11 0x217194ac27c4da04b19188525e5693d3c42a2258889add272ed02222b10835fa048c9dcc33312349e2240a9c2c4a0aed3628f1145ca79385f94e8122eb15bcb405d3bcccbf30899aed424cc25d277ac5d6351)
(k 6 10 0x88a025ba5c29d024babc408c64d8fabb14e61a2e4cd1726661aecce23a99aecf21862c52f498d8a12055e205011617aac4408a322e975887d26ec3a19fc4f9028d22e2054e5da6c53a2e61c9e5a85)))
(br 139
(br 74
(br 96
(k 6 9 0x18c9ca6c46aca9311913641c2e727e937a8abc99a4e9a8369068f276a2f50755c9617a84e87f47bd6a2545617e85855189a0e4f2d)
(k 7 12 0x93cb51598a22791024c5115465a4de2ac90b90f315888fd23696a15620d2b125a1234dcff41cb562b930a5c4c434c445ba0485969fa4dc811264dd06b98aabc2acc215e818a8ab1ec7a95e635b9153f53f1eb5146c1cca74b8fd26d5644c453fd3741cb5622bc93cb5153f4538ee57d4586911264b849d8489a0e4e4453126f0b2de2a2c5fa244c91564b8837aac6a29d))
(br 64
(br 96
(k 6 9 0x838ca4e7e8fb26ca742d5c9b9225c9617e91329c8393cb43184dcbe8d4994618506af083988a5d36322c32d9a89b1e4b0a0e4ef5)
(k 7 13 0x853d6170924f2d0939ebf45590649c548590b8ac3c46d363d56f11e8555ac45587b2c4c635d13398425af2f49adc524d7558f51eb37418855084dcb46b93641a6f153f592a326a5b90a2274b20e1218c46a4ca320e723ed3720c857e85b9fa9328c838aabc8982dc4ca720e4e13342e2629edeb78490b161425319b94eb78a9572bd2d504226793999241d25fa9d))
(k 7 9 0xfb20d130fb8aa127eae4222850f5a89859235d62a307918572af1fa113a8c45923f51125aa492d54506c958a74a5a4e9c8a744d0a4b493bd4932c8931eaa522641b244b59241a749694f1b368854b4f546c4265a7aaac3aae66ac1)))
(br 79
(k 7 10 0x9b49e368524e9d25a5362a1276497e634ed3c469368cbec608c11ae81468818cc243051a8c841b064ec307e91396ae69e0c2b97d81ae6189ac4588c2b9848bf53c09789b5d630930d4646c3ecf2424849f71530ae55e46cb920d1311b428a8a03139691348c41c9deaa72565388393b0d8335)
(k 7 11 0x60a4c9396e2c4b74ba6c4091a5c87fcb493a329d58947233371eb2760a0c429012329da28910bb589fc8d165223677fa369b9689d4de2a2349b0ef196081fe6348cb4af222a29112bc938aa756efb09b9fc8d49e5a8a8932bc8714526f338c9dc41c9d82c3))))))))
(br 122
(br 99
(br 125
(br 136
(k 6 11 0x5392ac303acd6420a69b4663e4d55130e56a1a0c5c8c90f264ae42ae86833f83ca7e7b14c318c91e4f6b90f2a70a61e4f6954d8a2883aea7633332329a8972ac8b9fca1a7e9b2de4313)
(br 124
(k 6 10 0xbb0c3538326ff3341c7c464618e641d44b7968812de4317060c7672119a0a0448847954f3352a24eade43131518b91f9ca760ff434666623418e8689ade6f15)
(k 7 14 0x26a64ccc4d6671f04aac4a1a384866f435b86d25593151351218aade6e8f93916f5d1fb35a3c4c205fa1072d4544b5031925afd2dd6246425ac15068efd226b78e841c648ebf498c559220442ac45c51a10b6340c8452ca09628508d27ec2614181e48990aa230a34c90ea5ba044188f39ac62612a47ac4a7ac28161bf66b17)))
(br 100
(k 6 11 0x454182136c17cccc18c9b609fb41899f43c858a16262268f11949e268315189a6d8226c9a81a48d58ea28f9ba0c60827d83353088f25d624b423ce63092f35a8c4dfa2569b20e2b17)
(br 140
(k 7 11 0x3f428279c24c24252225683106f344d033518612ea7998ab8989d13b7ea04276918498335418a744c4252faca0de6b1091122b13062644c89addfb1d1158993720c90c4e2e618c14d48153be44cc899172c481419842ae6689a9d3b11)
(k 7 11 0x12124448ade271d14e174b78bbe45b8b74d612226fd53ac47ca2e061c7df30d42446a571741858c5c5bc76264249691b0d16f17086aee668b9865bc7461be66ea10468794b66a4b5faa704d56240bf507378b886a2a84a347c90d42453c46829b26a8ebf63e11b3526a5bbe45bc744d5624d4b78ecb447c7ed1cb78e90988a5e2235125f3525e14c5f40bf4224e64b93ab78bd0626ab))))
(br 124
(br 96
(k 7 12 0x1cc8e4dc7c5fc9c9ba4e8cc2c49c3c0e719419422a2775584798c9b64c4c4e5278785f93f4117f2785823a26859cc27d07278ca9c47e3226f1985b0c24296a4d5664a161070f3264e14140aac4192737156324933e9874b10241899c4c47cdd927308f648a741c9e3317137a1a268b8a709d90c4d174d91312a4786341d5c44c8339c5c4fd3339a9e32fb)
(br 78
(k 7 10 0x2e4812322ae5ab11135ba845f92217e41c65620f3498a893a0440ac48eade5a7d17e2fcfe226ab2fd6e99111456164d839afd6ea72228a91744d1524c3cc46a250445cb929ea72d4d8409cc8b889d452eb1126bb8c82ec6444d2e5dc842ee1e8bcb42866e96c556efb)
(br 72
(k 6 10 0xbf2dc879157d90f42c53c557e810a711953a0c979689929d7e24c264a745e5a735bcdc2ddf621f2d0b79b8b7a9c5502089a6f514556efb318a8a2a22b5396ade2eab11a2362a0e62dd4f0f45e5ab9)
(k 7 10 0x3255e811765796e272af40828e6f2d47a842652e2fc7daec5ba5d1e22aaf408975cc8443d17a9917285519ba1a30c35d56bb9094732422ea4ccd571122e618c357a062a79112648ab5090222eab43c554ea26f3544bee4229cfb1731714249c8d4d5630d968559731125ab120455902a11f6c91f653a362a85))))
(br 79
(br 78
(k 5 8 0xbf0a70d2fb60c74879f649d215fc4435d565f84c91930c34aaa5a1f4612068217c7d8cc5d06b1)
(br 96
(k 7 9 0x11730ca714e0e6838baac42616bf17e7d8a7868890c39a9d5571d21a29e1e435420e6a75f9194851d233177da94539f629e1a08553c357e246a714f3507ea5a813993542c5d56b10fd26c399f624ea8c4c9aa0cc28f096a04e642aae2ec9)
(k 7 10 0x10945cc28308f91a344b62e61aac212f749e6a426222170940afca89fa35c83115919068f30b242c66a35d5620c4b4c208330c8e12b18683cbec991326498572972327d88ac5d9286888c3c4562ec909b24c838bbed72af)))
(br 74
(br 139
(k 7 14 0x4d986fb1622c6a242e6e12b8aa4296a6ab926a2bdfb377d830a744088e94cc35286130d62c18ca0c484fd4555e8d03dadc4d65ab14888c91d96ac53aab090aa3115c899c6495a66526462de6e46c54a8bf45ba460a73523f232de2614cb79b88344d234d61b2d58a5c1e5025893728e2a1cca326c42d4639a3d82c9)
(k 7 11 0x5dbec595f71313389a1e0b71dd574311a4d48d2de9737135294f246d4df71d21e1565128a797dc444663a88932618c12745291a64963151194ec742335d2323cd453b117dcac88962468546322165ab14b83caed322ac96a5d4e0b19b9eec123442aad870d))
(br 134
(br 64
(k 7 11 0xa7969173f5066121e919425586141c2453b0c939093cd3542e6e41884a2a8d53afc4194287abc22eab1093cce6bf212186824b5195062e835882dca7a2c8d192fe229d09dac49ccd41371729d62a0c3d062329cc2c466bb175589b90653ac49abcc8c8ae98539a0c2d7ec1)
(k 6 11 0xb72944cc8c5bc745287e8f3414b94425d326111995a8605d8ecda42a944ec766e42ca515e4eade26a1246266bf16e0c30ba2c8c4c94f194ec440738bd454ac1))
(br 96
(k 6 9 0x2167e8b18ca6a8305889f5d8c827889a6eb139d05fa26efd226224e699d74a78b189827a0e6f4b2166aab25a7e93525a9abf5262169ba268f20d464d47ea5a9aac536c9)
(k 7 11 0x55cd56511a614549691ab709ac8d0f8485589bd3507098c89b4d49aa0c9aaae5ab11099b94e25b15106fd142234a10c2839bc256244c9b0f2585375248330bf441a6f1564a8c648fd7d844c2521a590a234c911b0911b21308fb4dc98b262aaf14209b44cbe44cfeab1462836f4da0d629d)))))))
(br 138
(br 100
(br 104
(br 126
(k 6 11 0x12e6388d87720e6ea9a5c544d2c77c9d48f93785953106c75142bcde47652269bcd4a1a26274a324c5192641abe6e9c85195e7924e15e79126619ba76931d)
(k 7 12 0x274af15e45d35519549591b6ba6e7f0835793751c2c9ba2e8ea320af2312b1d45d3622e834dd5e46415e50d0e6e1378ed0d067f0aa8b8854aa269b63bec638a9a3d1b2bca311ec715e4ad1347c3fcdd4679214d215626f2d4e88344d8f6d2a807f32c9e929d051957433f9365b549939e63af9))
(br 125
(k 7 11 0x23a26cb788a544f8f716f378e89b12b4ccd2b727e23211fa4d8935bc5c41a264455116f215c8b79bbe420e42888f79aa2e12641a042de6e9d0dab97cabc8f88ba3aa11071122273309111069f23cda284558919f30144d371b1354795623506f7428f90b7a1c44222b74a84a9dc7f2aaac4457289a6c2431d3e4aa834e82649ba74f65344ca18a12987b27c8d30a0d5ec7)
(k 6 11 0x8f26c31d0647c9ba05fa35c4d92a418975ccad1f1425b8b17eaa3377c8a318e8323efd30c5c2e44dabc9d4f8fd8b88d95e36c044193747a26f71135784d6a3238fbf58e99)))
(br 124
(br 125
(br 155
(k 7 11 0xd10c33f8aa5bb1c24cfe5ba445598649c6c419265ba749a96e46abc29cc34895e18eef40846a5c46b1c3fb0e8e2a26387710e631fd86912be6a0c618e672d2bd6e3d1de2bd02172850fe5583ca54ab1fd86912be6a274912bd6e57)
(br 141
(k 6 9 0x4ed1c24c3fd442450e26d3b43a3cb47783994e4dd0e8f3311f63a2e244a914246b1e8f3923e2e42363f132568f35)
(br 99
(k 6 9 0x2872d02ea0e869d09d5088ca9ea13465aef13a9c95f132762be7296c5c2a4912bca5cb58623247a9cb92b2ef9982bd1b3928e46cd6271f)
(k 7 11 0x489e4348694649548cb4af15f998a92d631a5e3e8b8619272b25b3316f17a9a3c3c842c7d763bc9dc5c5b9275348aac9693d0feb5d3477cb5021df1d1df53498ef8884756248994791dea14b68e0ef318ef49cac285df332a258cb56e9d02bcff4d958a196f4d14d49bbe6611a852a2244cf4712e33c7caf9a88154495c065ab9))))
(br 95
(k 7 10 0xf312240a227312e558b95d8972a4548febb79840a749141a644888d3f48caa63e1438faa439a44ee12da1aaca92747988a9c1031f444a1548968ee8c963351568dc448d8a91fe6e5d1564dcfe46d378ca0522c3)
(br 135
(k 6 10 0x2e414d07370b949946d72d609196a6d024ae222267f26ca94993726c959dd6e9910a25a9b2a4548a949a35721cc932aca90773ca756ea713a0ba53a3e89a7537a381e4d2bb2450209da1aae22d1)
(br 140
(k 7 11 0x6395e8124cb74d42aca15893715f13126ef5bd3c26ac726e2be2624ddeb73e93524caa5ad3522677add2299102588b731d22a7079418b0a04a9508a720ca9bbcb5a6b3748b0c578491e463956914086d2749149895a466ad1)
(br 150
(br 85
(k 6 9 0x26424d359b899286a7345df1b0ef408ef498b10c74c94e31d86913466b1f1114d8d1445de31d6f17)
(k 7 12 0x2025253a9b2568f16e2ec854093aef09d4d9df1b13349d174da3e264c380895c9d43418c377c349985f40493a0e862029b30c838f89b2668310e47d1ec377b1ca1a4e4cd4363823d8eef6196f370f2508552e562122c712647a2248ae4fa23420c939b9fcb70798096e18f438889149bbd322c42e9268d222ef5390d23a2aac44da229ab1da297))
(k 6 10 0x851e49d1657791a9113218e55688c3428f229cc31a261c7d233524cb7040b45460efa3b453a1a2579ee836388da3c40c2c3c9eeef10e49aa5860f2274af3189d2be267d2656ea1))))))
(br 136
(br 125
(br 119
(k 6 11 0x30d352972d2871b0f230e7b1f02a4c7619635118e589d4b7163179ec8c20c930b1508935bd853a0f31725c4d93e499d4b75ca3648c91a0c50b0d8f2b)
(k 7 10 0x1371f0972dd7251e372b1475c936908b92be6a9f12d12b2b5c8488c33cae66a2741e66ab94d9235bc5c13b433f8554d8a2a367f26d2ad12664790213ab78e93e5c865285860ea7327c5c9ecc35faa4918633a93348d6e4d4a713a1ec775ba555610e7330ca18e618d554d8a961ae49598691c04ca50ca8868a74f7a19fc4cd2368943a89433aa6d064ac4d8f7a1a0d42c7))
(br 95
(k 6 10 0x26b0b2167b8f342d723de4246cb94045cc2656a9216085d0d3a8348d32155a1c2d235392b848911025caa586ef)
(br 135
(k 3 5 0x47d2b29d171aed1)
(k 7 12 0x809724acad1711b7bb443de861e6971e68395b1ca188b9434cae4a1add2e55893d0c419872b6389ea86972ae36ef03cbbca95c90963884cac58c5c29d4a4c8a758bbc2ed324ae12c7a8877d1477c6c84b1cea4acef5b90948517344619a229cc334445d6e799e84c986953465aef558c313b2b45c2a65609d41d0deed123e23c7ba6e924ad4341a02c722e4c89d31da22ac479eec761bbd4323))))
(br 142
(br 99
(br 125
(k 7 11 0x13b2aa8f8f79d95e511621deb11d63e578c315647c8c7ea0c98a56766528e4d848a649b87f2dac66a24448cd2d177cb4488b1244952a68e1847b95e2be42a910ab12466a47cb8cecb1486468d08d5782dac43492a55a465ab709b3689cbbda24e48d548779b4a9ac89b2a4549a29bd0c8d91e2ae86ef9193348c575219b9df4326e90c4d6ea1)
(k 6 9 0x1352dc3be127b96ea1132848899df59123355590940477d6542404ab28679a26a15bcb44dd1f848ef3f48fa5b014244ea12d1558c31def71359ba3f09468ef2a4f708d95c254323))
(br 104
(k 6 10 0x2744e5434de46a126a4991f91bf4918296173747c49a5aef5587794a91ac5430943c2ac9da38aba4c19d3b47778579434323e6e126a927650a65864b4a1142971429d588a12bc50a454afb)
(br 119
(k 7 15 0xb7404969625393761c8c26430d093dd0ab19a9262454a5b8c3918f70916196f0196aac4dd324890114a9126a52a46b142846cab4cc065abf0294999baec49aa602294932862ad7f674889712a8f0bb25e6e48d3b1f5889d0caa9244574ab255232d5bbec308bb4ca2e1b4a926e85a3c7baad864ac958aba9cb42fca5a484991ea52dcda54cde1251d334dc9ba948d91e163614e9b4a2a6f210fea2aa5f6a1)
(k 7 11 0x3f49913aa7156c326e87c5c8092208f9aa156223c328f29d5b89113542ac62e0915bcec2756eaf90bec2fcaf6193250895c25173ec84a8c7d8833ee2e9d58a7c23d2e145014842dcf22dcca997d92140461a3e995f87da75423ecbf0a17d97f1b242809421cca129caf24df62432321261cd57e28484a4caf5bcdd1aa9))))
(br 154
(br 125
(k 7 10 0x4a89563cb55f18e809455b52b57048d4cc70975b98f4f96bbc46854aa2aba35261755c55146aa45891ac79dcdca889f5597230e8a162551e48d9b89f30c96ac4a8a358f1f18e24c31e765ba04f62bcc74f893081428834995eb905b21646c74682acb477a44c707ba0ec68558855d844b4ff3746c8daa432a5a16c4794e41a151ac708d9babd8717)
(br 95
(k 6 9 0x46c055228c80aa53f1f14a235724c8792057642d2246d09186f707926f1961a647ba6e4063e8d549dc7793e29d521e491529620a3809e685a9c7bb0c9692d2f90b9dc250285)
(br 85
(k 7 10 0xa4c6c792c6fd0b12050a49c247b93784cb40c3409a2795d88142a330b061c04f2489a2212c742c3f63e2ecee29cef42b0d022ec688c2c71de42da263a45322e421502a326e47c80cb5de9110940922c746880cb4998ef618fd8b8fd5389f84a156323)
(k 7 11 0x245011a231de69913784ac4214f26889347c3f880ae5de3bd6f2d4c83acb453a156221290ae4b106726f3b4090958a8c9b94f47c2e6032d77a4445ca74252614e935c89ba9c4de031f61aa42151f7e91730dee84b1d1b23068a4e1230cd17b84688340abe16264126b754853aa453abd02488a744d8e8d12263a0de719))))
(br 88
(br 80
(k 7 9 0x30c91c2455936419471721a9f2661066d212819b8c320ca326efb8b88322e61a8c7da7646ef0fb778fb0ef4651ef71de9d91828ddf093ec275f684c8c919764dd234ec2e9ad11f620d1379884a0c870c377886cdcc2344fb4ed941f4c377a02275f684d3646c7)
(k 7 10 0x7dc5c689fa275de12e4ec344ebbe3231d1b231093ed8e6896586827497acc344188d89b1de62dc41bdc3f96efb8bcb434426efd91aac2dd8efbaa90d0ce4e8a784c8c31d562130d3447da12c741cee3212afb2127db1cd12cb0d0954ba1a29c8363bcc2449d1067f7d883938953ed6f17969a43be2e3ec8d1a2fd068bde92ef918426470d1f6c72167dc5eb285))
(br 82
(k 7 11 0x953cc858c31430991c34264a14b8c348861a8616ef077b0d0f3ed223bd431708f9e67980942688d1519210a1619e6286170d13750bbd7623287c345090614e87bcd173ca055e1f695b0c9b9f7170a122e839b9ee7db45234d)
(k 7 11 0xf7434102ab286133743c31d373f9367796efb1a227c80942ef3452e1fc4997eef10277add3a07980a54d15d89708fc35868d0849ee7761afd523bcb726c77884cee32831198fa5a9713a8f87d9fcb79d90196aac8f8a9485228d0c218612a163c8c204b726f233b95e3bd430b))))))))
(br 126
(br 100
(br 104
(k 7 11 0x1190af05f9b92777a4d3b1d2328f839883639464509d7789d28c9789d964612661126938e69d14659d2e1853a558ed14898ab8f893518771134bc7d8e4e49757cd426cee484f945d2626b1f6391322e276268da4c7f923a291346e6b1f4b9d44d6929b9357784d9475b1474920c20d4737858551a48f9f6a490620caf9b8fb358b92d236638fb3513a3ad162685)
(br 139
(k 7 11 0x9081ce429d8e89325cc11626092eef1373ed1320cd2c73a94923a1de4f98475a4c843e63ab142d5410aab89861304af15e7d408545568d9848fac4184b14d87755b05de2a24f984b12bd7248c57a6e26eb9d74c18fa0c2c458bdd519688525e3e57c4d8f352265c8b10733bb05dea5)
(k 7 11 0x10112e57c4d4f264276f78ea6afb1824b90a23689b066af904edf7213983fe4365474c2049c76433311d90bed0a1213abfc4850b1d23735135a0a027d0935286123f214066a994b89b0778ca5a9a9f4fb60bbc22680a6e4644e6a26ea1a47014644053616c8577c6c0b7359695e42c4e820484eb1396a3f2328215e6515e5580c75321019aa42852764d63e484b12cf0142c75f6c7)))
(br 124
(br 95
(k 5 8 0x26b1b09929d277f81d4e6592c5358dcb48da6e29dfe10699152304eaa730e6b1f)
(br 85
(k 7 13 0x5b9ff2d0ff609dc9318247da22ed2d2965da731f40897242609a26912e777f91347c1de3ec14986388f608c13bbfc93aa9d4a597650d2e2331f039b0d224e92e5dcb4d21a2bb274ee27526950c19b91312e46d221d583374990d0a73466f1b96832a447325c5dcb63f351623ba822c62e11796ac42096240b1d4e29cef0ee63c7d8685)
(k 7 10 0x29d2768c341cc934c8912c54e10ab168c6c688b13a85cc8491344b1428b13452b1717624d2e1824192eff16e22e61a76ef7f8a92768da452665aa860aa449d2c9da2e4ed437fa0c68a5c54a96434ff418af4bd552b19)))
(br 142
(br 95
(k 6 8 0xd323214a516247d4660cd430cea182809d63e0a2809d50aa92360d2972ec1a52e5dc044c8b734a465a1633548c9ba92a51499092258bfd0aef)
(br 125
(br 99
(k 7 13 0x2731725aa2a731f22e89cdc0f3398f8851325891754cd295287671013052a759694330e774704d5491247cc23452106d1566f012bc4b6031f4ed324049d9dc55e8280a146887980c7cea1542ac7c23c559688f7ba368558cd412a77acf47969479d94555e3f231629194b404b12be26b7)
(k 7 12 0x234750ca3a91b011629f0bb2be6a4994a5b84993e4ed2b537b8af11a9316e24d5e9da566f211622958226e8d182755489dc849da6ec10c19b93ab14ac5c1674cd14952684c91a55196ca4e80d33746d2e4ea556228ec113a44e8a25e6f1f17651d174dd82933ab444889d25c0c231cd5568d93a85588a39a49aa644865a8f9d48fa942484eb44ea935d80b24a9a52e1a5772d0ca2ad2e549224ea4d6eef))
(br 85
(br 104
(k 7 10 0x4c91358cd489c8c488734aa8e44c77cee467f9a43c8c21fec72ecc1b28c13a8994e9dc1e4774a9593a8992c43a87358cde6a25c77465fe304970c79c92e5791c7c349091de9d3a82ec739ba268f9d58293)
(k 7 12 0x13b264a730c9b92247c8fbfd6317089a3f355883acd5829f05dcd4c225cc3132bb90896a3ebb80852c5c52b0c95488850ab98d0b3510a9558bbca0891a9c91bbe7611a30ca2790733ab043bd131de4280a64b10ea14eb29d64245d2a69968c30a646d048924650dfe691de4dd2d53ac50a16295061ac52b59085588b12666f352c6a1bfc30d2a9ac8e3ec7))
(br 75
(k 7 10 0xa0a124cbbcb2a464c9233ab4426e2763e958b9de46429c8fb3839a46694acb5a2b102c54e689ff430993448bac66b139684854e77a272d0951d5a31f91b1c15ea945cc789891122809a4ad86529a4ddeb7)
(k 7 9 0x60962950a54884ea5562ef058b0d2ac726e6395e596464dc9d499fed11a23458254860a54b296ea93466e23ea912254bbc6189bb0526d17f91f14e41d0cb7638c11829514e898c14fe3ea91525888fbfd86ef1525196560b449b8d17794344e5a30d0a106c308f39936d18fb1e468d)))))
(br 154
(br 145
(br 143
(k 7 10 0x3cc04c1039a7cc36397628c4f986c70ee63aed568117e186c75d9014ba64338bb0aa9727e85b48899175cce4a7c065ab12ae6383ca03574b480d452e203570b9b8a033f2b2aba66c1548972543bd224baacff22e4fd524bae4428fa5cb1e728d)
(br 73
(k 6 10 0x32aec779465d982ab0337794a971175391725c8daa5f62049729e4cd2146e7a80a45de2c30116f65898a912e42552b91063bb066e8d)
(k 7 11 0x40425e02ef080d3d2e5dbec559821557baa28d638c75d863c048d1d4b14bc4c2ac835d8974c8204d189ce480b0480a4480a5d1a2ac9f1f6c30e630d2252d8230d528d9d9dc549221a248a9cef6198e405722447793f01528a731c50d4e77b0c2029b6393d61976fb0fb29ebe99aad0215646a9c8da12fb2fc339ee84a0c18f373bd563bc41b1d1b3b17ea1917425f631d01106f789cb56285)))
(br 125
(k 7 10 0x5c95e16c46abc58a158e831722c5222158e25c26962a8ae44f8675451a0c68f58b1e3e2047b57c4c57952488af24502234814844c985515ca4c408815c840a15568d846ae5525789910ab12045b14e7d10258ae58ec3)
(k 7 13 0x137242ff16e344c72a8ea9911f2265b227378bac4286a735c21686ef8da2611363a14938b91346d1f1466098e4b852b04ee31cb142840a454130420d2220d828d49c5e6e16261c7c309824e63e304489152116e2620e6e12689a5d322cb134dc898918fce4854088fa6e25e265b23e9ba268558c5e5aab14a2a4ea484529623ac6d0a968a927e3ebf)))
(br 160
(br 82
(k 6 9 0x11346c908770af1de6f197f83baec972028990653a16470d1564192e3ec83292278e67724d8220c973ed5f171565d8418e73b25cbb3b8bb4991748d0aef)
(br 66
(k 6 12 0x31c4984191aa431e46d10818b91746dfe0ab53906c791d941df1b7f8ef2ae1a4c3083349845f9f6ca4dcef29e8a556130d0a34692ed1918559f73b1a27f8ab40d962eb1)
(k 7 11 0x13b2bcb724c1dd565fbfc31e77230a98b854a4e47650af608932bd528d123868227535dc8da220c26eab20c8a26f0db2c8d8e3bc8992ed158d14609de2eda23fcfb11e1cd4e77884a1a8f50d07236388dbbcc712e5dc34539deff45e5a2a4971824b8c354a34ee0c19ba26d126f0d12eef1378689777bfc4b952618a960c5d2675)))
(br 88
(br 178
(k 7 10 0x31e5b1f11f7798e47da3190ea2050a4649c93925e331f0819ca15de2ac96a5c3997614f2d4b96ca28c318ea796a161a08c93a978f9d496a1a8568c8c44c4b91b1f10afb0d146cde7220c3fd2e3054b1f8c8688ab40a165b17)
(k 7 10 0x48d1722e22f373bc63a36463bc4a91752a0e323bcc72aa8cc5df73b0c7619f6688779a32345ed22551a48c7fa2ea2a5425e2ea58cc7c1f7234a9a209929d2e2d9d48994e850c73a90aff8688521a408974a9d62f2d))
(k 5 6 0x29cc31764ba03230c18cbbc6089130646245f60d79bb063317)))))))
(br 134
(br 95
(br 66
(k 7 12 0x42c5ccd4404c19aa16a523493a0229d1a29e169f0a7518a7a1911938a730c29e424dca7a2d06160c6b930c60a9c91c266a811015381fe825cb0ca746884cd50209f9468aa788aa4516462949d9550a6a599bfc96a8b23a091b052a9d83239a945292b29867f94b2124684c0446e12b121261a863a2cb2d085c8686102594d3439684ea7f454b646a715296b0e22ef)
(br 82
(k 6 8 0x29c2ecee9da3e6d20223f012c4a14b82863a77142ef5dc245c906778a114241c6535266ef8482da1d4ec1)
(br 154
(k 6 10 0x3ba5c3e932bb0ef09172538a0d160214553972a4d04848a2c7e8291c04ee2e44053247cca146a73ad1622a91f242445409093e41552d84a34eec1)
(br 162
(k 7 9 0xbb03ab0ceea909f1fe91bbd3a27d82b11523bcd214e750ea4cc8454c04c13b854cdcef2644cddf0930d431d0774b8755d821a3e29de67727c53bbd3a2667b0a143b0c990779f4c3409014c9943cd4e3cd3214ef3999d55311)
(k 7 9 0x61a1c9914230c993bcdc2a5322a6125f13a849828305320d32618ff84bbc7c8bb888972ee421065da64a70813bce6162834b92146496bbd77654e9233e429e462e667110a730e3b212a29088eb0d4288d555275)))))
(br 85
(br 66
(br 119
(k 7 11 0x26b1b0c18fa362243c9d4a12c63b3923e4f51f8bc2430d1346e2285863b0dff21109485fe9a93946df21630916250b0e3a1639ac248ece62f370a0942c1a291d11d1a58f1118e60b0e43230b9212819a863a9d1730e222e47fa6a7d23ec345df32d)
(k 7 10 0x1ae53c8c8ea7cf914ec7053be5821fe88ccd2363a6c8ea222354e106c723a619dc63a9dfe3fc9bce46194f2d7cd0c8d8f946e3e29c80c8c8da8b3726ef9608b114e61d14589f4305f229e02b996846b04b111b45e6e89a06133511d3e67222e53a058227e8dce52130682486470b))
(br 96
(k 6 10 0xb13e491853bfe3b4523e29c8fbbe3245c89c265a3e4aa1023ba3c935dcd411f8ca829aa3a779c8e63bd76a5)
(br 78
(k 6 10 0xa0a5ab10b11ce3a1fe5bc748cc444d8fe419deb1a29110e6b14ad748e9f222691bbe2212d48e22ef5b87f1d49558a5c20c958f9ae5b91f35c7785884cec4263b374b5debb)
(k 7 11 0x6388f9df1d5da842ee6ad11620838caee4627628c972ee3f192762ed42ef8e8bb2347f8a191ac49b9df1daa8588ea9712696aee6a610a2c74f912b1125a4ace58e4847ccb491829d8e6996c447c8a544572774b8a2a64a5113282ef889f32d07735cadc7cef8ec257679))))
(br 80
(br 82
(k 6 10 0x2140494190ab184a5c1b4c39084663a773be12bb0918f395b45068983690a8317679acaa1aa2779b8bb7790930e02c1)
(br 66
(k 6 10 0x25b5942448d176394311e63cdc91bbd8626eff1373bd872346c74a28ef96c443fd823044e587559b9591de7d96be441a265566e1872718e7d9692742e8a8483e987450ff8ec25deb1)
(br 58
(br 84
(k 6 9 0x5fada6c84c4c8491961bbc3e9332a8d130e3b652464dcef44c9b9df3326ed11895d63e77c248f8779b94377b0e3b45)
(k 7 10 0x23abb1111a31d13677d044ccb58e31c9923ad15d9e48ba3a11a77a0c9b4e58e474232833bc9b30ac52e3fc2c4fe5ba332326e8c9df1d5dc2426d8e12363ccc63c5c499134db464e212b107d41b1c26e3a7c89b58b452e22345474a89114cd41a29f426e8cbfe8ad1119918ef8ec25769d))
(k 7 10 0x16f09344688a961c4430c91a6ca18ff84a0d8e99091ab69b0ff87cacbe1825d98e54a3e6e25b1726458c26262c458c5c9930c588b17f89bac63b097792342c1fed1246ef4eac477868a74899de97968c391c44162ef8485f4dd133bd3a54c768a65))))
(br 75
(br 150
(k 7 11 0xb71d442a34809a24ccd412334bbd3a1ec9f18e3bd0a45d2a691de99198951de995b82a8d2a718e993ac444289d1de539e622172a71353e9e6024d48568be44d4ea20d65136419d4954e83ac9c8d28a848635ccd50ab1)
(k 7 12 0x3fe829a9852114ed10ffa28ff29612b1242309a2932bc5392a3a89514e50e4e99d153b110b19b84696f2108d49c7e8249c264d157cadfe2c62e13a84ac4d18e8a9345f30f055498934c895888d12644c96e3bceb11a28d128a68a64b28efa2c44348d1a2ac53a3444ea640daa54cd242dcd22827529452a65df119084066a58d248e91a5291958c7e1323))
(br 70
(br 66
(k 6 8 0x5942c58f2d1529ac245ca269b9de5049690184cd4c0d96ce2e50108f61bbc4fa0e76c1109588d1286afd05830f)
(k 7 11 0xc72bc6395f2d061499356395f09049c752a5d5090aa4a85b77907399a951594125261dc8357d754a25468a961e077479de8f926969cd2791b043bc5b16e4d587373b91d1de9ac2426b3760955264dca72555e154484aa4ae12c32ea23e6611e53cd4809dea284c7c1dc80d450911db2c84aa939184995f5512657a561ea9))
(br 65
(k 7 12 0x2c5233cc96be42152d2bda34324696a568f92d13f1f48d4e23ef317723256f9a8829582a725ad1a1a6c58a3a2149d305f32702a8fabb888bb29642184af03fd359d9853218562c714a4c92340962bb848613e499049a22d13a90231d32bb25a49c3dcef3096e8a84ac53a42cf31f45dc2424e3a3ebe43ea12b108127c778f8492055e3be76a88732eeca58a958319)
(k 6 8 0x45c5dc245da641e6af5d8852ed4b41212294772de8245d8268c742556e1371709b42a9d82215a2f9)))))))
(br 84
(br 70
(br 66
(k 6 10 0x30c61c6cc721280861cdca744d017dcd47d94e61c8c7b8e68d88bbed1e9307d97ec3ad8619f76540582ff)
(k 7 12 0x651868f8c1498c7509d4608c33b8c14989357a5426a735f94e31ca76196e0c1b2a6b37212c71868488f28d82ff8f8a35084d4ff7d9dc539f67b57855612609cc555f689c6c84986539f6ff2127d917424fb60a3d26550399ee939b8ff4dc32abc7fc7c23e028f9373dd1b16e554987f1dc931ed5efb20227f018fafe6a1cc6096e3ed867711b2429bb05f687a4c35cfb49abd2b5d))
(br 95
(k 7 13 0x22501aecd49f9de4f901224f622587452364e88dcd5f610e4519586f908f30c6b1ecaa25c8f1ec7732a6477932444ff9991b3fc3fcef4fc779e71b2768b114047fb054e2ec8094e51488a15de737d90b135a2c0429d0a50bfd8675)
(br 80
(k 7 12 0x1874518645cc30c34393efb42be430e8a1f64dc84850ef4dd7660987751de9991f26cef849a224c9b126ef7d987457f8771096ba265f1de89917424fb49adc44c5f4d8779dc688f70a6125f49aed3a1233ed0ec3143899011f74391a6d8e75)
(k 7 10 0x3e48b89b6894e752ca35cb7a2a644e521429473feea2e8af16e2dd3b63d14954c89d3fcc713a29dfe272a29ed8f1f14563c44ea1ee930f98d8758489b899809de8ac307b2768f13ba29dd3226ceac70af3d8af49adccafb11729c4abedf21cc9316e654c8fb3bc515df111234263e26ca28e6fb88b1cea97))))
(br 99
(br 125
(br 66
(k 7 12 0x4e52d24664cdc418c926bfc7ca428d142a2a5a16d82202c1648f91925092b450ea7ccb4889924cd237fc84aa9b0b19c84dcfe11f134dcc6b1968809220a697254a70c68f58cb4469224dd0164c84aa13e47b24289113c992202752c65a6344cd42c6461e5450ea504d32d275217f8aba8f2d516222429caad9244450a822466980895d5d4788cb4919fe4ed924ed4388c84aaef)
(br 74
(k 7 9 0x1763c8ef2dd232d1ee4ed4377c844e8c960939778c146c7c9c9431df3b908ff1224ec643c9114e93b55522ef13a48911485013cade5a6913b2de42273193bcb7489210b75d8ab30c453a23582770f2468792358623506af)
(br 154
(k 7 10 0x13957943156220992a934891323e4b74b8995dc0490a020e74b226a1aee2275969e42660268937588b19d95e1072b4ce230923e575395794352c9da66a3c262251c889ff4307b2ac8a8903dd1cfe55c044b97621d3732ac65a91)
(br 162
(k 7 10 0x1a23bcb7909e4899de44d6e226b70d2ef1da742e8efa391f7f89b47d924ce2222264bbe761ff4323e3fda31903faacd264bbd421de89a8448ddf11404a1a4689c856e550889426d22289b45214d91144d01227215b84eb44308da4ea84a0a423fda212e57889e5de75)
(k 6 10 0x1deb72864ad4377c44778ef9dc243c922034a4576b74e87fc64b758cb444d6e03fbfdf343242b7968bb16e77c853a23582296a193a3be13110b11df214b9215dcb6aa75)))))
(br 132
(k 7 10 0x9192e465072b2462856f372222ac974e8a158841aecab25699a5ceaef1238f855943375b95d1423fd2334b46321124eaac16e55349624dd1f4b4ea97266155334187f9d586a177d140c25da0c96a229795895cb5de2c4992ec79a5c4c91a772be6f35)
(br 128
(k 6 9 0x2153504f8e7351569196855cb4c990a64079a1bbc9b9691325b1f07996bbd56a702ed232d778a2bbd42c3)
(br 127
(k 7 10 0x2646089564a5b330954e982d11331a3234d8a1a32a14848b93261cb5072b1234641e49d4b8c12748555cb686a703cc8cc942826d92918d148e329da288d32427536ab6085597ca2a6a30d0a8308d61a54468f2a796c7c428485a2486669d266856489d8c8d1524a1a731f9188fa644293a3c88348a9c908a1a5d2250ccc5094355b0e5aef)
(k 6 9 0x44d2704d84b419190ef352dd57330649428f156b796c5e26f70b7306aa9aa3245cd164893a9c59686ef26e8fc5e5af9)))))
(br 104
(br 78
(k 7 12 0xff42c4656309232fb162142b184bbc1ff275083edde28536bb9088324c7325c7da6e1cd1177aee127525a609621e59295126559275087fc9c3ed26918a17fa23190ff8c9117dbbd764c81138cd9d2f1124648e3277c248f942ff58857a0ca19dc1dcc24aa6c18d42ef09b126ef30bed9345)
(br 96
(k 6 10 0x52bec5089ba4d1aff11a156464e70913739bed4b3d13e47849cdd0624d1a0ff3ed0b30a4e3fd0b5da3d420fea10ff3089acdd768f26a47dfe8d1458ca4d5675)
(k 7 11 0x7d9f2bb2224ddf226abb7dd944b89b14264bfd5e1427512a1455d5fea128b113a9e577210ff1ff0f276fb90826bec9abe65a9109a9851a5781ce7aa54881239bc64efa29a42ac97308d74dc9b25cf2232778c3451064b9564795542755d8ab23432a845584dd1e5550aec5091f3a87329c50cdc50bbcaa26e7fc64ef36a5d6309)))
(br 119
(br 78
(k 7 13 0x17ea71620c92dcc30b3fcf95087fcb4a12fc24d0ac990ccc4dc9ba5c9b949aab2643170b7b09420bbb2d0d478881dd766910ac92765c48a368349e44ece6c94ac468a2867f9ccaaa8a0b24d9a511284934badc88aec2a91129aa2cece62765542b2642fb0d2888931b4448ba63508975891118c4badc88873488a350afc4bac6ab09)
(br 72
(k 7 11 0x232a745cc31f2235fe1fec345e6e850c3918b18ca544ecaa2c50a232b14abec8b87fa85861567fb0e460e655a9c2b6677fb0d7e46c61224f74f4479573b7dc848b98646d177c8852549a92a612222888a4292a897d84508a612543f9564aa243ea2e5385597ef961d95fe12e5d90a2ed2afb11e5d92ac380cb412639a644b8e630a028d2c66a0c6b14291927a9dbeca4cdd4b09)
(br 93
(k 7 11 0x559ff411427fbec99986405113e4757d8ab156ff5083e542ff18651df7110850b734932957d89561c04f32d1fe12e5f9b5320ee3dd0aab6189b9132d0ce7ba147f92f889e5f72112d90a022ae222ad2d0bf25dfe55c45125892110a1848528a8990bfc5baad4223cab14a791842dd2f558c347a84ef09)
(k 7 10 0x45c4288553afc444a13c8a11febf242969eeab42b0c21469558855089ba843093742aad621a434a14a15fc24325421931714e1b4a6ff1fefb589111f67f9f2a126a539f7010697f93345d0164a165a24ca1142bf22ec9136286fb888635084dd8cee790a37f9f645d92859088914a42c0511284b18a1a9830cb4a199adc222551568531850bfc6536ac61297))))
(br 124
(br 96
(k 6 9 0x21e8ca9c8792b6481f69693a4c24ce6958cc5c0ff8ca3d4210aff4d556c30933fe324685d89d8c936772bc27632934a88d0ab6487726ca77fd0d0afb)
(br 144
(k 6 7 0x24436aec9d45c2ac9d5ba9c4dd56284915fb0c46901255364dc9bbfe6a12e25576791019a92a912756efb)
(k 7 11 0xbb0757fa8425e3612e5dbedff1124e0635ba5cbb7dc041f663589762c52a9d0bb2dd327d9865884c98620df653c446182298df7019a82ad76fb29c0ee732edf655b0d2a9122e538ab2a70113e31ac44f8c65dd0df60fefb2ad868514232430cfb7fa8461a2e227357dac50a29d171355597ec32862dd2a9abed2339)))
(br 79
(k 7 11 0x3dcfb0979ac0430d46186fb57c8432602539138b85fc2d862bdf6851561a485c45015f8ab5886bcd4bf4b95f0917e649f614319187010a55097e214a54d51b090958bbed1e45cc32565097f091ee90a2efb8d9230a73ee4664a141dcea4250b3555b04485f69390912afb16225583178c8c945e169d)
(br 139
(k 6 9 0x12d2742dd3ab10b196a4489a6e64c8424d92c1041a75622dd222331f9c9379089b26e8fa34c960bfc4293a16e9d5885bac45b85bcb51958ce5222bc9b0af8989d49ade4232454e72ff27582fb)
(k 7 11 0x4bc65ee2dcc97fccc80849d828d7fb0c25c06980adcf2bb1863fc8f5887f98d6e9196825d6f1117658a8b194e857d0c9b09d3b9ef1960bec4b8ff55932234972ad4e0eec126eab618c9222176794c9927f0932bd828d1929b112308614892d5d8bb4e834a22bb3b9260ef5326c9357addf721)))))))))))))
(br 82
(br 104
(br 134
(br 96
(br 120
(k 6 11 0x14117e538936b91942d076504993e6bd04e21b535504919a50642d173cc24c38a3e8f26c24c9b36a0e2f414d4735112647c26a4c4ed26718e8932168127647d17499c6829d)
(br 95
(k 7 10 0x2867711b1f284850548b2777995647c408fef551cdc1e6734089b42a9c43e521ee7349c1a44146a16859d9231399bc2d277aa0c9a95227e4e2a69199dfe18c3386341bde5221c87a4e83282509f48d8e8439031910a39a6ca91524288fc653739a35e6cb)
(k 7 11 0x94a1527040ce55e4d52909a36df59613d2749c6435c4dceef38f93735c834989cbfc7ba6ef3658f320d270ee4f9aea91964f9ae42506859188fa6c799464fb2e1e8d09b29c833991d071a8d048fca6721dc3bc3d52ab26e8ea1647420caa36d0487ca67248d1d10633ca64e4a50aa1)))
(br 95
(br 84
(k 6 10 0x14535ca311d2acc33bcec8ea1e6b8634fc8e9867779c7c27c8f1ac4f9ae27d6530de6779d91d0eef30753baacd71e66b93e478f8f7276232503b8754bbce8a1dc8e93e79a3e32cb)
(br 78
(k 7 10 0xe73b23a1651a3c51585bd43c4855190f474f339d9444889518789dd564dc9420632235563cd36a7286166328a90b7883f91b3b1e24d91a85d950a42d274662242c91a176325285c55ea830ca4d8f31272cd451a0832c902731e69745632cb)
(k 7 9 0x23acb454468ff2aa3632c48682837ba148d8a3a6f1b47de6f11fe798cb20c9ba36463fc46c8ea23cc1966d9bc8e322166b0923e6582366ef522a84a3acb3689c9af3f46c1fe520ff299083fca62af709f20e6b094288923ef342de2a3)))
(k 7 12 0x54c3c4550719196579234652e32c42e32af106a1246978a84ba0d2324e35d0946c3d0a455272128ac6432ea28d26e44d360cb2346506974e8cb11147a5d52b111f09bc8d1d45e32cb4b84252f233684252e4251b234284652e475567701e7373bc652ecb5483d62e4b87a9d4f39ba3c958f59b95e8322e7a8429070b57a9de2c3)))
(br 122
(br 96
(k 6 9 0x113078c953a50442a4e9d2ae7b0f1372fcf19ac24273373c69a4dcf19a8ab142a09b443e829d92c2c1430b4781ec8539575562167310b5fc9d3a055d0cea4ec3c14f5d1ae3e1d4839bc2de31d)
(br 78
(k 7 13 0x10f09b8a846a6c84897d0d2b35d378aa0e1e1067f2aa9b425f6b104b9c4599083992f4349c1dc63a1a4ef18e9290659494861f553c68618c9f93c762a8484f83993f4725e42710b2a0a6c474c64fc9e2214cf31e28115588a3aa091d78d7616bf)
(k 7 11 0x10911d216c98a93784a8c42d7e4252ec304a593153fa16af2122128d212fb6184a5ef0b21f211297bc544d66f095f8c90c37d9428157a148590b8a82ae3a2ae162ad2926e6bc2e2ac95791d2523fc541ae522ba8328e2b0b26a4dcab85c257e9110f42c8b8e91721f1d42d5e041d0d2251c3d0910651c2d7e22eaf424024a0d5f378ec2d86f1)))
(br 138
(br 120
(k 7 10 0x3ed1f08ba0df685abc5193a51cef7d93750ca147e3a525370ef431435253a2750a8328e16bf00fe838bcdcefa68ef15277cde3a14f4308b2bc459b69b550af9bc76164a42be9b1722e77893284af9bc75f6c3)
(br 125
(k 7 11 0x15345c2391f1d1369d0ee3889d41841d0c8eaa51965abc3bd3a19285284cb0ef4893b29a9846c9da49cd3e2a42acee87a3e7112e54b2c3b89125d9650bbe3abf088d0c8e8a194bbd19368cb20d5e1364593e4bc6c8ea3d5246464906850fe8cabc20dde4a632cb4eac49aa324655e45c7b9de8bcd5290fe42467285df1d489110ee4a8abaa83e85d264ef3732c7552c3)
(br 123
(k 7 11 0x43c4ec641b50b948af8c865c653a2752e12e6d50ac4429de46596c308332cda23246506cb4e820ccb534da6511926f0b41a755ec924627cc310b4ea0caa90b27d92a39d8c350858aa69d6593d28ca9087d0cca28683aa88364a7622bf)
(k 6 12 0x11d5591d50b0c4dcee2762250afc4652e48d1d232c3232af50829c8ba0d22244a18ecdcef559334bd3704e91948952771374893acb2869b2311b48d3e27657110ef3693732895bbeaa50c757f09))))
(br 120
(br 87
(k 6 8 0x41cdc9acad1f0a9ca6325951fa1c3c3b94e26b374ac51c2ecdd874341bfc5592650d0612e3bcbc8c9659ac5c418ef3761bec30e8613f55d86839ba3f0b)
(br 96
(k 7 10 0x12742c9ba8650e1e22f1950df67708f1174ea0e5614e7513a839b9fe11933d5d471398cc5d377da4c24cab3fa161fc75b28f3233254dc339e6ff26efb2869bc2e52a103b91e6735c9f468499e6ff43c79a2eaec2e5222c2555238a4cea494ac9c53b1f)
(k 7 12 0x3bd0c1dd3afb12e5193b1f07320e1e8587320e1246d094888794385a0c879cd3a4254625d4250cf32127310939a4484a5c50479cfd360ee9fd0ce69d0e24ea164953784a8e3ebf1de9b8ef4de12425f61de9bd941d636fb1f653a6e1d4a2a24449236577c252623277dc5650ef33ca43bccefb1598c93777c249f8a7a1a6f0b25d42c3)))
(br 132
(br 95
(k 7 11 0x4d5193bc4491b474dc23c47ce4739eb048c83bd2c7a19651c6cff2ac9e32c9bc6465a76ef39a441cd0e1de9b93e7326e8f0ef44aac47b2ceea91198f91b658889973512b7fc6499a6eef2688da6b4758a5c39955888ab0e6ef0779ce77193b84dd3308739ceeaaef13f3bce64bc65969d)
(k 7 11 0x7f93b1926e4687fa0d5e32c7d996734e887235521cc9ba6b474bac48f89aa5c2a4ee57aac23e167795e4ba866e1479a9de9115526e65234eea90ea46a5df6196970fb3bc46cdc4bb2ceea914229d567f84d2b33d9ba4632c3024c8f9baa5f60939b9d42766f5555841cdcfb47d1a23e9bc2d424dc3ed1f32e7ab2a3c2848db2bfc8b94e9b8eaab13749a3e65a7632c1))
(br 96
(k 7 11 0x2fca111f24ecb4ec3c8f93948c4ec3d9626c8f26e1d51f3909b23ca70cecb94c9d4226e8f0758f9dc1d67224ce6a75587713a9b23e7307d4d8631cd1e4e52743b2d7eff13a4793622e9b1feaba8e0eeab9bd0c5962f199c9470ee65d0d193989323c4a93632d1f1713d4789b8e33d1d55623519236ab997414e9dd52fb)
(br 84
(k 7 10 0x2fc1cd1b0ee25d969d5fc3c1dd861dd56444775fc2c23d2e578579dc55bbd861dc9323d9627439a371113a28b578d9dc93936cb5fbfc43823e37114ba726584ba371113a46e92779dc2752ecb5f83ba5c27e2e1d52e1d4ef1b6188b91b3bb0c22c9d4b89d3bb2d5efb)
(k 7 11 0x7da5c7f99651afc85abc24ebf85850b0c2ad42bf2bc9a9de2fe4ecb7f89d9967315e977d90f07387afc8c99658d1b5f8b1a36bf32d92ff0ce1cd7e19d1b6189ab251957bee72911193bd275f88cafe1e12eb115657996c9063888389de7308a31c9d9646444bbceebf7f823273388777788c9de7325d96bf7d83b92eef2bc85839a4e89216939941cc97329c491bbe223bcf315393bfca1a4f0f65afe429d))))))))
(br 96
(br 134
(br 120
(br 88
(k 7 11 0x419ae77a568f2fc53d2b4794e5fa1423c9b136a791a2e42e8214e5f86b4dd8e3a23c9b29c45a0c22d06859ac7c20dae53abc5389b246a726e2147d53a0d162fcd729c3f6829a927a4a0d0226b515252af5)
(br 128
(k 7 13 0x4ac3b90926cda7ec8c6189f8f84596722d4f1f858b0cfca895108bc4cfe9e61a127724e9329e29e7e84a16473515e1272748d4e10a8d27c2bea26992857cdd2761c1446ca1a769ba8a516d3279292b17f3747e131d)
(br 78
(k 7 10 0x1a6ca4fc8c6b91e5f86f42455907173ccef3b2564cdae79834b5e2e934144243ba9ce229cd31d2364ed0f47e3a4751f858832568f0aa41a6c4d947205eaa70b73b93e194499bd52d79184fa3ca7038d44fd49b5c49a6c4f9028307120dae4da8e2f41)
(br 168
(br 28
(k 6 11 0x23eb935d263bcd727d1e4d907170f234849906692469a9e53e1ea831234fa4cdaa712b2469f478f32573541b0c7988d1746520e2e20d5e23c1e66e41b5dfa20c8ba6b1f14e2c71741bd4da8b)
(k 7 11 0x136246d74986d26a7d41ccc27d261dc9f41a9c27d1e48d274ad06c312b0c395a3ca73bcce28c17277468d2936b8a30eec34f836944691f507170d7548c3106a74f823d8629c55a1eb94dd2626f634ed2b41c5c23e9b9af73498d74dc8cef41))
(k 6 10 0x2ed2b35c539de4188d6bc5cf342c1066ba3445c2e730523616ed73be463be2e2ee174104cdde8ca0c77a32d78b83be8e832ec8f8933790ad7919e62343b97e851a63b65)))))
(br 130
(br 122
(k 6 10 0x9f13685a4e8b9ea145067e22e6693a7445c79977199983790699c653d93d741ce2e3ccbb998b112641a7c879068b93d4423b0b44c8792a20d134fc9d4e43d0b0f3274592b4dd8739)
(br 101
(k 7 11 0x15117e41c9c99bbc4d485469dc4688d519362352649d33267392675141c5c958d78d8774ae1e137a1ce4778ef51928770ef373be6621f3d2c441857234b1c0d462e6f21e1634d21e4e545292c52a4dd5e1239ec9ca9ce5331234dd33c088393d462e8b09bce6321ccff45d0f4d88b27c6b93e792fe4ea71394ce2e0ee57a0e6e2142153e8d11633a0e4ec3)
(k 7 12 0x494545071730c9b91d2a2838bd7424d2a4f867619172707761917458c34fa141dcde106ef61aec4588b11653a0c9e20d764052911e419bc20d368b0ee938f320c53859277786916536a712742cef539364acef41c5d0a2e437a2e9ba0c8f12553cde8ba6cd724e27e3227d36a749d5c405133b845986774a887aaea3cac8ca271714330cef3741845a2e836b820e164f2154eaf)))
(br 95
(br 83
(k 6 9 0x93a1c8784d93de68127293a0c16e7e9e50e7788cbcd023cc77937234f9cc0e6348b29f4d8f327e1627c91a0dde85)
(br 132
(k 6 10 0x7d658d2a358c8c847b2d533308d2054619c43aee66ff13b4cc9bc669a26f198e88d27e6af308fd5d474f8a0a3a9d404ee20335428fd27c815d85051d4ea02276ca772ca8509f3bb2d5323)
(k 7 11 0x2043690a5d90b41bbc919de215fe235417e9dc9d96e32d5232c8323abb3b92955494a16bb7784290e3bbfc3be67290852057642d07372a2206d3239293948c6bc2c5dbfc3dd96a90b26b9763f50677042c2d76efa09bc5d8cb3d4f33982cd047e88779c7c23af7a0b2d520ce85152cb04b1194e9663a732468eaec5d996f33b892a4e99a1649d3394aedde7d)))
(br 135
(k 7 9 0x93bfcf316e3b8794da33292524a4de2743790b237a89b1163bb2c26d0aa77fd04a1a568e89b0ef51948a707746b2c95901a1a6dff251e68e8b2a6d0a4acbb5b8b119641aee321dc9b32d53092325cd53a890a26cd732d52146cb3d64f17)
(br 140
(k 7 12 0x3bc49a3c938ff9cb2c3b9362ba8b116c365bcc6190930d1e4248b4d91765a7c24e6e778a945c8b65b5c26c45a9e3a5daac8b8f58591795840bcc9d9170b277179c88e9e61de79a9e76771ee5562e4e4f39bbd47988b4ecc38bb2ce61eb170c322d97294764e0816bd047d247091263bb0d768325295a3a4744fa2e7fd067213f294764e4f43ed94618931e67d30d33aeca576a1)
(br 145
(k 7 12 0x8f09fa7e3e4a91e7713e418f3141aba7e9f8fa6c6b9261ae4fc5c8b0cec365c9c24cee6587723c3bb2d3e266936baa46b89322c9f20c776584d6133b4951e22c84a7cd74da148089b8e877a2c26cef1d0ee53c050a26d0154976ab202b29564f68230c77a9e524051d9389f2829295199a12619dd76a1)
(k 7 11 0xc33cc2153985a4e958b93b91d2730b7aa0c418fe20dde1de61ca51d3baec545293b91315289a3c9b16e45a9e3a0778ec7c9cc2c8f8899dce642d0a9c9df1741894a3e773bd7622c4293d54a3c3b889a151e22d4f01142bb07eca42a90aa13b91d2528ec2c28ce642a73179e9171171d7aa0e6eab)))))))
(br 126
(br 119
(br 101
(k 7 11 0x22d5f649f71b192205af190875f992ff2664ec8d5049f418619069f7d88f1cc45ccc4fa0d931708313647b262e4f5470fa45b250193851cee9f40553230c39393d0654e993254d53720c64cce2e30ca9192a3c9e4705)
(k 7 10 0x53aad091562acf16188f399251569bcf507170732edf691891a6d9229c9b1234dc95e31f0f18d83a93b251f664cf62e324d78c835de31b44c51d297d861a7cd72669d935b1a0de21539493a9b64c5e9210139953230809ccbb94bed1909e5db249a93b50e524a4b2c953591bc63e77))
(br 139
(br 120
(k 7 13 0x20c458b64d8932521947729c9b9ac8c4a53553a0e3e4948f8a9ac67726e93297da7c9d93f8f8f59b820e7f1f4d824e3e9f539591eab126e24e3f294ac7492a928f9ea1071f4f89ac944a517494db242e8a64d89b318255eb4b0f53f91e4acdd461c4b91f494a55260a0a05ea4725245974ae86540d94464f59d8f553a7d06d7)
(br 100
(k 5 7 0x1cc93b5c3ee929b2769983eca43eac6ba20e4ecb14946d3649c7347822d2c3891e41c9d969f)
(k 7 11 0xcb12992a568e8322658423d364aca63e494939533d65a7c4a89565839aba6d25295418a324c54b2c4f846b2c9f40a0daf1904dd1d0254aaca78a735d5e267190ea4ec948e9af370834f94b107276bcf597050cb3188f618a730c9f4189b12a773d41069523e9f94d1ca988da6c8f4f8b1233294ac74e611e0b67765a7c3e92a4651e4dc7552fb)))
(br 144
(k 6 8 0xcb4648e8732ee52fb1235f891afd4e465862528fa9c9d976f77da7c4dd92196c93991913665b264e8b08f32d3e2028f26d5632c3b9371d7d91f23a46b2d7ea9)
(k 7 12 0x167399867732c35d5e46c48e7b2765c14659ae32e4ec92362467353afca788f20c9b12691a9e3ef108f9189b23e3a1237d9869f35d011e25591f5fc74ee35d5e13e80c8c23d7f1d6588f32c47936ab15e51d97050750ee26e4b018f9aef12361233bc963e2028f65afe6aa9))))
(br 122
(br 139
(br 120
(k 6 9 0x1066bcd4a89b42329a9f51635c9b408d72169aa327512b4fd44db4d20a92a329d09d36a6a42d2714f354f8752c52b1d)
(k 7 12 0x23cb947485a6a8c9351af0b9e90b4653a811191e8416a283324da42d35083829926d9e91910220d3f054e8c9414829934b0958cccd218e9cc4260a23ac320440a6b0585a1490a3a24a9ba6705a886d324ab9a8ab1378e9af0508f9bb26161b464956408abb29348e88b206a6324839bac40db1d39a76335d23264881878aea7a8ea3c5767ab908141a760b27))
(k 6 10 0x1925fc2c89a4629e4f0542449c8ea9e16f1058d760a49c7dbc63a2123edee93a3c7da1e82ae49d23af14fcac43e7a12787a2d3a13a7dc3e3b21))
(br 130
(br 101
(br 119
(k 6 8 0x11661cac7d88361c8c648ce8c9191933d8bccc46936439062d68313e64a032345880a3c36a7c94a6e8361c9c4ce4a2749bcf6561bc9f1379ea0e2f09)
(br 139
(k 7 10 0xdf2b4753908b3291d378c33bcf41168d58899d75099ecd4574da4ac41c74ea589255053a08f6191d0f48c27516839ec9c41a3a939532c51d999392a48127235ebb379e845ccd3b1909322c839b8ff4dd5d3684589f2a51e6d9e87fd340e29f8dcf46b9073746820cb28b2a53b51)
(k 6 9 0xc317e6d1e68d2468d8c929c9eb0e4e9f0d709d31c9d1611b5708f23c9d8612546a3a6f1290deb1ae8b193a2c9488cce66e93b0d2a23c45c9c30d258093743e7a4e9dd532b)))
(br 171
(br 119
(k 5 6 0x8d1254a5e26d0ce53a4e17e7310685a7e4a4949988f41cf62e85)
(k 7 10 0x8f2468ea029ea4abf2bc4d9094957e0b920dae8b30c48d1b498854da9d3f351ae4693627a8d26e1223c77618bf10e9b2468f08d47a4caf1869b89d9289d2673d5c9253ecc3809dd520c3949635d1729b8b112729aea34495e247c752b2b1924749d1861b4813c89b49cf449c654e1e2952e4499725893a9b1728313d4993d9aa328f9589ece49cc65f717))
(k 7 9 0x27b0b21693a7cef1ae938751e35110b47cf62e2674d08330e535d779b442cc33688ca535d22f393c51a2bb2b8ea548b8204f141c5dae53885a3220d621ae41cdea3170c394883589012c69a16220cd794d751a2ba4a5457dbfcf18ecad2aaf)))
(br 84
(br 95
(k 6 11 0xa4c2c48e92ff4cc38a56a4a029bc24fb13a2753639880cfd57251099b94392a0226f093ec9aa127dc0676424fba49dc928a39592542c51c05099fc7c3dcffa089d15c9f4291a233093ed1ecb)
(k 7 12 0x78c7c7fa1e405e27715e2bc93959211cceefb21e405e2d720284a3213b958718fc250b2c29f92595c05e21cc9b88d7b89e93d9cc662e937d83bbec4de127dcf43bc05568f09d242f713b177d901202932024049d92c7de21ee8b913494ee9d405569b11645d1e15e519f4809f68f21e7d9fe43c4fbed3a30cfb809dd1acb))
(br 79
(k 6 9 0x1e3010f18088fbc616a71e285b0c8988fc2de31709d8c89b4688f5091f23e4d90150cade22148da341dc714ec650b2929d997355fc24a39ee136f790861d2cf10da78ce4399e29cd762efb)
(br 74
(k 7 10 0x574ae9dc9b16e0e6934dbec47de23b93615e2ca8f498ff65d747b8fb47894a4dfe23de2551f6c38cc5c808499975d48c23e4e5da843b91749596c97f85baedf61dc9b23c4cd5d8fbfc2be868cbede32b)
(k 7 11 0x64a3c2ad6ea728635e1693a84808809aea12bac93ee929b24e1dd1a404c943d36cb21e2866e11e539967330c47ce64a49d65d76321928f29c46b2c9b2a632d87197f89ba3e8f2e68cb5c5ba9c8fa6de2153aec65f717))))))))
(br 100
(br 119
(br 126
(k 7 10 0x9ea144f62e7310aab196bf19642ac48fa3a9291f908772fcb9a4bc423d9610a8f558770e641b2d7e9123a8ba46116b922e89d24ee246bf13a9b1363baac3c57258a2d0a202a8a7a3c5019a8772ca5390ae5261f42028b919218bae5969707da6692a144ea6e3a526265443ba74678f8246527fc643fcce7b9214ec7596bb)
(k 7 11 0x7fccc80c940f2449cd7e5dbec8b93a1dc9522e9b4b84b89da0cab4ea645583bcec9139bed7e5053312f7bbed772109d4d89526d3b2147dc451612a4da5c9d55885cec18e87115f93b0ce9fc7c33bfc8f8ef0b1f692c4576f102468bd4596b12460ca3eac4bf939270771b5f64f5172fa2c453a475174944cc8b3b88b91a2e92d248b8bb2ba9d3e8b9246b145c45e305))
(br 79
(br 125
(k 6 10 0x12f43c7ecfc788bb2bc9d3b878cd4ce82d9c2fc445139f9113c4cebb9ad1c4e66a909357a9192332b11e2457f358a85cc85faf71963f4cb4e8f15c841b2d5f17)
(k 7 9 0x10527488a3a82bc482839afc3386765aec8dabdfa0e6bf0cebb2bde33511e4d90506d93bf59620c51a3628d1b78b5ccb57882a7432e42fd5ca2c82865a2e2a197054e9054751f0faf5788275071f1eb132364eb2dfa09d1497ebc506d70837eb2d5e3c489996fd1e285a0a2c420e3ef17ea757317))
(br 74
(k 7 12 0x7f26df6bb088d748d2c521458f73d62e5187bbec162fb3687bbee3b2b5dc542362a22eb18e858a2c9a9163c88da8c5dea5187d1259592b7dc7576f1045632ab065c5e2ab1a686587aa328f55c5c1eb35465565dbee3a91)
(br 144
(k 7 9 0x9d23ca11af1d1379da9245c978f88a994896bbf4a18532ae2a17485a031d097a86f141bf5ae2344648d32c548a86594a362bb53112857fbf596af21632d1a32c7724e8ba6c4451f3c53685a5d3a3c4429e31b29250e3e65a5dfab9)
(k 7 11 0x196b10cb489373eccb5890b216b111e9182ce45895e2bc2c4fe4da1749828d726cb97abc44794232d5e26e8f1379e9ea8313a0d29da4a6c9391a4db2d6242c8d136069a4a6de220ccb0d265a6d629d5cc542931f788aea6a92a92f16b841a444bca341bc44e51522522cb5788fa9ea4c549d5c89ba0c7aae4ae89bca5414d420c8f8ca6f39229f63d53d8ab2d62fd)))))
(br 92
(br 84
(br 130
(br 136
(k 6 10 0x28b0d133a494d95c5477a1aa6c048d93384849c247d21223c959de973ed8e5e145919f53e24c8ba2c1c6569761cf499a4e14c6324c7f95849bbc5fc3cbb06324ebb2b9789323c319f447a2d3e9d)
(k 7 10 0x868bb0e70f9ed04495414dbc445c0446e1a4e8ef13e469872b788c32350d80a4c09f8da133d1363b89f49a76822668dc3515039c3c9f2ecee0a64fcad269d78d242349f9e8ada8b0d2133d22e14e569da08fb30c49e82790c386c6c2ba2e02cb))
(br 126
(k 6 9 0x2ee467da047d9766bc845f84ba2c65b0c4fd97092124585b996813291f32c813ccd647012466188bbed2648c938f9762ac29a4dae48c4948b8fcd602f1)
(br 134
(br 120
(k 7 15 0x5311f2b04995701a09862acc33a9764f9dc5d93e9b0774acde24ca6d721e1dd3e2ac936bc5c2368fd06020fa618a6775dc2c5f9239ba56a29ae35d2b498b2ad223737a49dc3e9171f9a8c3acbcc959236b8d72b8bb8588b4f92b2fd8711)
(k 7 10 0x9f11e3f92b012a2d71454f9e6505ae2051150602971ae9090b808d710a88c06461267726cbb23623e3f010de9e849c8d172991322e533bb5e82ab0794f90146ab21964d9013b9af2312665c5e830f0426468190891c24c3808809ee6ba151f11e3bbfc42956a29af23a0861d5490a4635e6661d0622bf))
(k 7 12 0x10f3ec8f9974d4d5511f61e68d40c843be460f3233ec426467da366b0109f35d1a0ee428e4fa2348b23d2b217491736b9de95a4e9a45d0b3eeb2f10791864f9952ba69011969f35e7a1de7d5592b45e1e1094ccf29d5f87d1fc3eb0df617697a6cc311e9f2166193e7d13e42ca62870f97a75e311))))
(br 78
(br 119
(k 7 12 0x27cd72428d10a65a22bf065d256232e424ae2e1764fc86524ae22fb095d36462ee164ae22f117e588fb2fcbb35e4227649c85e2fd0936b91a4457e4dd0b1af2313e5dc45e30d01f50931916cb5882ee6622e5686d25e24ac4acc645ac43a87d5d8ee424b225d172f078c8ce61f4c64986545a7e2305)
(br 79
(k 7 10 0x121196444fa45a5c3891a419090f590a35963d54f0f14e2c51184afc909438a84bc85fafb12b84849d06cb5892788c14525ea3f64a3d4fd9091124f154165608f7a8fd42cef1f35c41afc1ae47a4c838bcae1af1)
(br 69
(k 7 10 0x4348ac3cfb22f0511a43d2e3f48791a32eab1541506282971068d4161ab108aa361e1432dcca46c54fd7d8f5286869eaf321b2b1ea7ebec65a3e526524be222361a7ac3d2f211054552587927958fd415ae24d3b25e1a52faec4487850cd35d88bd4fd9083d54e4dc3c234ee47d36f309720a0c79b5e1af1)
(k 7 12 0x53ca642889e4799066b897879230e64ba530f90a3411a3c9ccbb878bb5f8a88659eb5150e1e711766bc2d2f412230523e46e0a03fd048d959ae9313b46a0e2e08d95a4c9b0a0d0ca6832ecd79181bd366913ba6a35e6242f32ee16f1))))
(br 93
(br 134
(k 7 13 0x43caaafc85a4612a3fd44f794a844fc67186a0bdd432117e558c34b90b30cee485de21661a854110b30d43219f825c831de6e87a843bd0b90d05ee8503bd4646fd11f779e626e4dd2f353f647091e691842cee44d43778db21a0877c841234de172950c566609791cd48fbbe127923e1fc791f53e2649594d2a1d48592b619c479a1625d866d28245666849e4eef1)
(k 7 10 0x21e30e46445f66d3c4264fb1f6c336c8478bf40fe388cb9ac54fa1965f9864ac3ccd5f7153686d0339de6a7d7889abed0523ef17ea7c216f10673dd4288becda252a1216bf2562847994bec4ae22f13e8405113c9f44acfaf1049cacfa25f119ec260a22684c15faef))
(br 126
(k 7 14 0x30cb1919e30d0f161963171163c61a47c9eb2c58c1445becf111f619f68296223f5178a0e2f39026b51389631f116f510290b2e4620494c84b17da0a3ec4d6471f78a7c9097e788ef82b5c6588b2531f32e4223ef106721432ea247ccb45a126d468a8c7de224c8b05345a9d093cc8e1a3ec48551a790a8f89a94cfb65c8ddf01)
(br 134
(br 120
(k 7 11 0x12335c95936107177aa5459501919233cc919e7512466bbbcd222e406467992667469233cd176188fd0c90a3646e3f013ce16770ee24cfa2fd869f13e445ae09a8f98c8d9588fbcc834d86bbbc47cce8d20279c2cee25691a1715135ea8b)
(br 132
(k 6 8 0x4ad3743c5fa6e8790126cef8f96595bfc4ae1f170b140458cce9a07732cdb51a084f9c4812c4abc066b23)
(br 138
(k 6 9 0x1e4f342c8b8508f28335e533724a3ce524ae2f0f2a2aa880d4480b2cf546921545290c380d65423bc90a02552031b162909654d6028b42850d4453a6694c84a7c04f323)
(k 7 10 0xa713717282c321e61894c2d42216285ef29a0841d050b809dca090b50a0258a2c19d1b186f7a08a0d0c3de830b3b9de2ca8d1de4aecb4145891a2222d0b27cc394a84338ef45a36444f57bd04da1af232561de1e3bdaf4107732e4632cef2dd65a0a2c48d0f948ff42cefa0a9cf321))))
(br 138
(br 119
(k 6 9 0x12332c9319649916590933c4fa32d169f1f64acfb8288d0f20cf1f32cdb4d4f647010933e94e3c516d7)
(k 7 12 0x22cc30cb5fc241e63efb23ef10f1468419f4e212950a223cde35d2025896322d515092314d3322250996c33ecf34d4acac1f7291e622e1665a3f4d08596e4da2e1e27df627ca6a2de311368cb27c7aa3e65a2d1b210b7235f62463198695958fb1f6b10fec342c859f50620c499072b3ec9791acb8791f3ec46b2d3f17))
(k 6 8 0x4f442e7a46a2c4f4b110b0b8b8588934467b2b77c244f9114a88b27cd7405def1048cdb350da858851b66b1784836c5de213494a344593e45e1222c9f22e22e474187cf642f5)))))))
(br 134
(br 84
(k 7 10 0x972bc3eb5c8c9017884922e45a5c8f9ae4a9def188a6c5151928a8cc452e4460a27c45c0425516f304bbccd726c4479a564f9ae8578a3c23e365791622c8ca3d1acb085a1a461766bd24ef9982ee828509b493bcfa1cd2323c9194c3cd7685849860fa9b0de3ccfa8ca3d96bf)
(br 78
(k 7 11 0x32c468a0a0a8ca2d2e8f045b2d1a45c48e828cc24ef22d2e9b1faa8882a32ef99915115659194fd462e46493a2a4ba6c8c9faa89198ab2d161964dc8c478bb455971984a0c45c8c93b93a7cef4180e67d41a7c3cd2b4b89ba4e77905068b478d70a615ca1a5d1f45a0cef4dbc4419de3f51554420ddef13e89b20c8ca7c8ebbe12bf)
(br 66
(k 7 11 0x1172945c286362848d45c8c53a2f0f1eebf0bb27d7efd10b57841c2d1650c8b45ca78788f0af37b2ca727c32cc646a2e0a14e9f5fce44b91a508fd3bd7f0917e425172563ce6ec347879b0d4e15e84a0d3e212a3778f320cef11793a167e9de8f1de46a9d16f1)
(br 54
(k 7 10 0x1174b879c65171f116cb10620d8626cef458c3246673dd76a11178790b1066594ef38cabc2ec8bce6325fbf40719ca2b1965845632830838ca855e26caf16e8c93777a852f0923684826a551626c125169529e2230c46612831de4da2d420d73e9873f099bbc77a0d42675d87d26d46f1)
(k 6 11 0xf52bccb5048d2fc5398626c5329cc38d8ef8493f19cc31df095d846a3c9b20c9f1098fbbd4629c27e3e23e9bbf62e95a0d5e3bc4ad2e8314f3d52b4ba3c25d17419de4aa6c7e91a4d9ea57a9d16f1)))))
(br 119
(br 126
(k 7 8 0x4bbec4191d4bc645d9462552e2c68b19d06f10f12ed073b0fa4489720e7a27a8322d4e1378ea12835fa14459761171d2ee0a2a454c04914688512b1513afb1375d93d4ec14488bb4ec6506106912a44d90e41a757ecb)
(br 138
(br 101
(k 6 9 0x84a4487212a31232911651c6c8489ebed221bc8d54a3c438fb4689b0c6875f822e662df3d4de2f0520a8ca6f093ed069d)
(k 7 12 0x464459234bbec0fb5d2563af1023e5694d544e995f62449d5f8949b49385f98c8395a469d828831464193a65186519164e9f4274ca274fa20d1d4a9a5e31108b539551163ecac468a4c75117d89d22c9f82cf51e1f4c313a835fa14419492563a18c31a2c78a0cda204186831067d33bc576a1))
(br 130
(k 7 11 0x4f91622d2e8f116a708f849e24ea0c8ea46bf24e1069f152898ea2f5723a5d91d0c34263abb78a84515521872b8485091745cac9192bae9f450e4622e574d7892b22c95a469b2fc4fa46834ec44419161278ba0ea223c6f22d5210e479071d4cd2f16e9b93b2b08ea8cde41c5e12cb)
(k 7 12 0xbf1964b8c35f8cb1971b7daa41464b9b4a98c8bb09b284c69719661aa5f618c4ea0cc35fc244189da3ca711f2b224bf4284d91e6302568697459765311622c9d18853a2c9d424da22d2a8313a45a12a38f89712bb1d0491a9c53916c34249d9868dbee221167da126306d45a12830da4aaed42f1))))
(br 139
(br 126
(k 7 11 0x12ef52bc4b8977a95efb13744d0a25c8d0954bc644abc63e1164f922fb12af17aa3c8c89d7d9e2274f17aa6c7891a5787a95e9522d2ea70757a95e4649d1e2a32be761f64e63211f3f276b1d45e31f14e4ba765791d7acdd164144ec64274af8fbc53e25c48bd478abd2a830a927a8b2567212a4599c54c7423d2227d3a838c91d0a922caf9c831cde3a6f13a8ca6e83828a922c752329127c4ea0df6cb)
(br 138
(k 7 13 0x1eb37276127bc8c10220ccb45cdc22d969d7ac3c91aa64f94e28c836b8a91069d65893a3c4bc6c9d958a720ca1106af08d2dd1623552cb9bc145093a24432c9548c8d6e23c9513e47b2d520fa8b4a44595f3714e9bc6e6afb12b479ae27cd74d8a107d3d491459528f9b9371944f90250cac1f48a09bd44fb5d5251640bd41474945a6d063d49f0fa46a2d4e25c85c7441a8445bd419c5341abd2af1)
(br 130
(k 7 12 0x29c65a6a35c0a6a740cdd1385a1432cce4890b4184199737a689b09739a9c8332e7a26e8f08f9ba0c14e16a7106cb4593f0913e6b8833d536545969d1ae106af0d718e6a2e6838596f4908335e6a29ca8a6a834592af59b84f92a29a8345cd656f1095a6c61bed138895e21e8d09b22cea879bd96a9)
(k 7 12 0x9aa32fb0b7235f63fe32911fe878cb43c659871b13632ce6276731166347ce5f6a908595337878659b4a98cc244d51e26a8f9b84d9b48fcd50647d4e3ed0b29d3e4dd522171f284af4abc44ba524fa3212240cdc464cb40a76122134d09726d3b490fb8ecd4538a7338a74891126c8ec2d190fb3541d741aea32149d4194e9f0d726b5d5194d4693a81122ae88325c42d06af8ea55e2f5))))
(br 84
(br 130
(k 6 10 0x4dd014ad4910e13e619c47da4afc25c7da269596d362273f1172b4788dcac38a757f1101966e537dabc5ba4e9b85ba3c8b0af11e6e5b9be56cb)
(br 126
(k 6 8 0xa68b65a3432e6e32d1e8dbec4dbc48f90913f1b65afc116b74659632df626de22031d0c32dc7c478848fa8f8eb2d7f3f)
(br 142
(k 7 11 0x35c8fa128f1161ee6f47b2c117114d90922d1e97025d169fc7c849172b4784ac7d361f5aef112b7f8cb7b93f3dcde47c9fa571132e66445015253708f8f87342cfd2b0f7232b747b2e1261afc458c322d5e16d36202f113f1b5f89f658f72dc4fcec7b92e8b478c326c4b8c357a5412e8b31a3e56fb)
(k 6 8 0x84afcfb3c45f9f6789b432d7e2ed0135de27d1ae8d1f62127da3d0a6592325c65afcf1799232364eafc1fcca4abec4abc6232b))))
(br 79
(k 7 11 0x3d44ec15150837a92782bc4788f17a8f182d3c7a8658cb8cd762a829e28b09d3d44ec151d8cc2413b433189d41bec7d91b44e0a488a72362fc8f7bbee2a25c8c92b14f1332e0a5fd145fc6e1215e65c144bbec4186746e3e7a996bf7e8f5214af22c5fc242552efb29de335)
(k 6 9 0x20a22e9e19705998976191b2ec4dca6af7d841a2c82b0c8d91e5bbed23151ea2ec4452e8b2bc5793745c14f5ae87a9744d94c8f09745ccc46d2e57bee3af1))))))))))
(br 122
(br 104
(br 70
(br 88
(k 7 11 0x1e6419af0d1e664c4c649024bc3c1fc6f2c8d720c3e64f0f24713b48bf23c8790f44de69b09b1db5c93a2651e1a2c3278ba0cc24acf343c959ae0f945e6283879bc87820e5b2786d1ea29d10d42c4292d4ec5d0642d1725cc76487313725d1e4bd3a3ed8e618ebf46b98e48d354b88326ad726a4d61a9731cc222f3d21e6b91741cb53a20d3d11e339066bcd50b09)
(k 7 11 0xf325c3c62ec707ea12972a91d3c84e89d7e8fb78c5c338f24894325d3b1363aac106918e6ab4892725a7ec8c49dfb0b1214b6470f424409ee9b9fa4b61ec95185c4ab7ec8c49ca1c86470f09f91a4f0b093d1e4249ea252d2785ca428f2786893cb61ef924e7e92390c753abf))
(br 78
(br 88
(br 80
(k 6 10 0x44c8ea2294c548a8eb5112a28cbe89889a6e6341c9c1765245d1f4de12123205073744c9bafcd78ac2c4ad1d246a3903333a8918de6108e6b975060f6611d45d0f33e90625cea63206269b)
(br 95
(k 7 12 0xa3c552324e5f66248d27a2c444bc4d8e225d0723065d164641c9e2211641c542ed46528ed5487a1a21b2324f1d7eaa34107f18e8627c86a3a63938872ac9f9274fa0e16651278791543efa48c1fc3fa0e1ef924e26e2b292e92724f0f3f63b2d)
(br 85
(k 6 9 0x10b3f496a54475298a8fe475fafb21e25616d7113639414b4fb8b88b0e6578ff170fec79b852d158bc2dae8311d43d2e4f5552a3410bb2d8b8aaa8296c5dae9b)
(k 7 13 0x12b2225540ff3188a47698aa5b4326f0b22257488da488d562a2d6a3be51d96c9c35ed64c52dac9134de8f5121e48d1e23a889af271fb2d22a939377ec8d0644d434bcf325e959ec40cb438c8d369712f32e8e4b47d1966503f99491a5e2a7122a444fe83a1887d0d2311796c4c4aa26972aa21323b7a0d3625a0ff47a0c75fafb))))
(br 76
(k 7 10 0x10f196419ae1546b99641c3e4e44c1d93f1d7e86baac41bc616bb23a8892923e87be4aaa931d8a91d2acfe4a420e8ef92471d23a4fc464e2ec5268e91c75fa48c49cde2acbb91d043c911aac54949332873f8ebc616bf)
(br 64
(k 6 8 0x44d11424fd111a3c548a9e243e227cabc7d956c109f889151154b6870f0a387c9df21e711285413c616bf)
(br 58
(br 124
(k 6 8 0x1153048f9512a71525626c8393d161e4ad1d28a9b7daec24f0da8893c468a0e241d0c318e641d1e2abf)
(k 7 12 0x20dfa85bc429de2454fd63aac87a4e7e891d262a2834721e4fd3785d65e2bf0f2aba6206bc8d3743908868ac9c61f431599bc2de22b265183411599ba3ef17eaec7d92112efb4d8a2d0c3ba4ecb28228b41939414da5c4b9414dbec85aac8584ac750b4d9e44753685a857613e85dbd4926679a5e4ce4e20c71a1c8450cae2865e0c7274fd157f11))
(k 6 9 0x9b42cfb0f27d87b50aec50e2a31d0b5daac3cd4210645d0c53c2d5622aaec2d274fafc9695e1ae4d9070f136fb5d893a175310f42d0650d0c96bcc93a7d7ef9)))))
(br 74
(br 126
(k 6 9 0x3ec4f95ef1186ab8b8bb1065dbc617351767d93512e55aee4645e5ab10ea18f2d5884798eb17d8579237d2467911258cb5563041564fa64609d63ebb2bde31d)
(br 150
(k 6 9 0x2c45795658c4c2272947487be57626a4d5928558c9c21f1d24e87be57622e89ca51d3e55e25c7ca26879358ba15627f1f24a51d3e55e32489a1f1d3e57620497588c725c64a45569b)
(k 7 11 0x64c449a8fb2ae227d0ab64a16608b11fc5dc2c85aac1e57723156578795d8af25223e56b13f8794dbec1ee9ba8cdac98ad3409a2ea7c2aa1e85aad9248c5d95efb43e422bc5589bc2d5e6517642c9b559e463a4e4de16a10671e57626f0b26c3ba164d9e556c98a8fb18ea1608af13f2bc9b5d98212e9b2ed930f03bc7c47cdd7626ebb64c2de31d)))
(br 66
(br 88
(k 7 10 0xa11f65f9427d1232fe530d26e3ec91afe6b09252868f98792989864c4c4187f86a2664ca423c8364be64e0c6971931712b4b84b98d931317e4dc55cc70d4bc266b2d0849168323e4625c4fc5df609f5dc8d7e28c974549b91f0b1064b88f51c5d92fd)
(br 96
(k 4 6 0xa70f386a16bf09f26e1a7d8c743542f9)
(k 7 12 0x4d50f0fd7bc2c8aa5a7e889b1c8aa5b294faec63a524d478bf62e22b29106f120616af0fd222869fa859118a90d42e52a35f894cb4fd1295f8f30d0734da7d762170f1fafb25a26f17455fac921a28cc37e8c385bc55e9903ab1d7621b294457e4448122663b244a51192afc63aed364a51125225ac91d6824a4c9445134f863cb5f2bb9382be7a8119217ec99ea3c648af40a2b293c44dd5e5dc3616a1)))
(br 88
(k 6 9 0x419364dc8350abc26d0250a8c26d762ad4621a9b3ec135a2c8d3ebf21a63a84c30908f5f84c91ebb5586398592fd)
(br 80
(k 7 10 0x5d97f2712949d7f0b192456862ec51afe4e1565db5c5188b29afe17371567d86097663a6d27959114344761e85b5c43d0b78a1a4558f7fa18bb063d0e8e649fc204c95789fc8cc95dc2e6e8314363855b255e23a889fc63a6caec2d761d43abe58313)
(k 7 11 0x44c7ea1e31e264a537106f185abc5253d7e917272d78584dc752d8786393f1d027ecf398e8679abf52d89aac7c85f9e2815183ac749ca5af955b048a90b788791aef10797ea5c8a90f3f52d64a45560fe4dcb41fc9b9690b44455c74f3152828e8c985bf47e84dc8e1a1414fe871d8793785bc5760bb4dcb426f1d5d92efd0fd7da1e44d3755c548a8fd8b81c4cba1c761e85bc55e99)))))))
(br 100
(br 99
(br 74
(k 7 10 0x11d041ac49b9391d95c148a88fc75e3110b14789f234ab0fe46ac5064dc5c9c8ab2c65a08541ac44b66aab9988ea5a919289b2acb710ab18b8b160c4c3dc8b8a9822dc9f368588b178c5cfa0b12de2ef1468a11625bc54559625bbc45bb063afb)
(br 70
(k 6 8 0x1847da46269b045c5542b11392147cc55064548abed170859c9fa4be2b134dabc7e9f63cc2a31f459517dbe62a11f13122a8c543690258bf424d1e4dd064d9357dbc62eb9)
(k 7 10 0x12d9aac444e5a24d5eb911d7da2289889cb48b08bbe65a60a0e4ea11117da2e06094e27179688b9f689abc4e5337da26ab22e4cdf626a8989b063a9b08344e2e163175cbf420c41c4d624145bc5c96c4c2acb78b88ea2626c14d8c1041be5831726e4e6564e5f70511d3e4859c85b9b65a0eaf960c4d427d)))
(br 124
(br 96
(k 6 9 0x27ca126c859628f10b47936ab0fb08f1cd47173685196e4d8b79bc5e5a23e3a950c2399425789528a9694539a6c8592d8ba268f5883ba2e851cd567d)
(k 7 11 0x43d1711e5791d5582e6830f45e5a851765b95e2dcaf9b847e168791d899f55626e55c3c5887323d6e09b47ac43991eb7a984d96e7d558b707f4691f515cc5e5a9109b578a1558ab13e45a0ccb1168f5882864e4dcb57216e5c9b445cfb55c741566f22d221b54222d1758cb52a2dca32bc0e69728c8b5895f3716957aa21167f1f75148ae51b15))
(br 139
(br 74
(k 7 12 0x136852e4b726ab126e9487f12e6347865916b127c2ea6d7244c25e271926d562532328c9392f135ba444b51d4889b09ba691a975c92f25c9bc2d5614d91946915bc548ea164d92d5c935474b0cb496a5d622468b26c9711d6ba8d6ef116e214735889b2dca306da8a165b839c75628fa99512dca8a3a85a8e6e25a5663ab125a8ea8de2c1)
(br 64
(k 7 11 0x1964dac497962b70b732cb948a34658b149d722e536850d7858af2e53626c4dadc54d3641abcb946c5412e912155610649a5c8510a8aa355e1169b2bcb88794f6c28d5c861136910899068f252cb489f41973347a1562fd07ea16913e96e116419468f106a4a6d623f47e9367d126419463f5ae8d57bc42ad1e1573d4d849936af1e2ab11e1e3354dac4fac1)
(k 7 12 0x2acb9216b10b9939372d3c455936c10f15c85ca3ccb58bf42a69b136c15b8c12664d5aef1558479969111e55bf432d1e55b044dbc5627d22a22acb5b87ea6c39b2d62091c956e9b78824f294889758bf4a8c5492a5a8abc5728d041bc55e25a20d8285a6a8f106f115d47bf562137151139acb44792d6bbf55632cf11134895d25dfa23de2ab15678abcfa4546bbc4454da5452d455220db1578ae51a9f)))
(br 79
(k 7 10 0x22a8d2148aa0a810fb8a91920b2747aec1f52249d0ab11f6c105d95e7d4da4e46bc41f71546ae44b489bf53244436c2cfd45939162fd7d8f10f15dbed2a113949e2af216b94684e55644d628511e5790b44d5617655c4e5a911062af2591847ac4ab89bf4888bf85bc4fb35)
(k 7 10 0x25a8e89b3e92945894a6df69112d4d84b626799bc8b4bae423cf1458789f44785ba3e2a78a2c4756efb48ac42662a416ba0f75bbee3a284b12e65a4152d1f71d78aec3ed1d5b90520b254754622c8ebed62c1)))))
(br 96
(br 124
(br 78
(br 130
(k 7 13 0xb94191e6f25e4752f4967e137179688399849906b9a592b4941bce24756e8b24ede61041c4e8e44de6107176b93f1f74322e89ade3a730ab26e86496168506f51e66929477daec5396e53c474988b116a72e849a8f1718e24d7251d3e6122ca3902a74185189f41a9c8b5f8b926692a822e6869b2568f1763cd16d70d751d1da9afc4a90263a9cdf27)
(k 7 11 0x6bc2c909178eadc5b92b35d472de2f2d1258589b8b8bb4de26ab24e24f2585afc5b8bb147a196f251431d89bec2dc2ddf71da585d20451df74342d0a11c9f45ca3902a7938a396efb5dc3c42c2ee6765117acc74de116bf5b85397622ea32ac3b906bb2a9bc49cd75da4cea26c4da0ca12fc39a4ea71425397e26ea77989fa0daf5d2e8ab0c749d36539ae831061cc8328dae504a779afd0319))
(br 62
(k 7 12 0x204a329c519364acd74798e2d72d5164e136f335ebab1081578815188153c3c4089523c9b5883691c9b5391743d135bbec53887a32815188c87345a9d62bf16e1861a4647da26b763a848e90b44e722161eab)
(br 74
(k 7 14 0x1450c358cdc939770d10226f2d47493aa249d070d8bc3c5188ba055e4d49325a81538a72bc3991e6d1518bcb447c746b88596ea7268998f330e56af22ea310f49ea63ce66a7309274b43d215630d3789babc5461ab149486a5a4dc93c36a31726e8bb0d070512d2ca5bc751e16f2d5c8a2a5a9c9861aa123228f0f1731721e8ba6d192725dade5a23e3afb)
(k 7 13 0x9f0b98ba6c2064e85a9c578834f8af20c26649a0e2e45cf53613d13e49d6d07272666390f49e7a1275b44d069b1170369ccde4dcb923d07279e841c9e1b0b53c1447453cf536fb21a2e88f11729cc35c927639767a25ab931ceaa10a126e8644e6a43616ab))))
(br 130
(br 74
(br 134
(k 7 10 0x1195453953a845b92b35d5e43c4d4fd4e6f0a122d5199a2e272a8cdd1761a0c2165ba9c9a27c8ca164da9cc22dc4f9ae87a9ea25115e8b90f1e6879bd4e8106bd462e29a9aaa31722cc341887d8445dae87d44deb1)
(br 139
(k 7 10 0x4d49a89fa8944ae89b9d4db4d15113f41a064a1bc830ea40bc6629d24e5b93f52d272dd8e27e6f4e858a0c4de669f91e6fae81d66f0b2dde31d2c278851204b151e4e0df1d3c56e2c48f1375331c2c4c33f96f371064f8b7144b16bbc6a32d)
(k 6 9 0x29cc308f3c4da27cc31f6999e2b196a3a04dd1d63331032516e8cbed3b2b1f69593729de624a99c9cfb8e858ccc51cf3474f2a711d2c66629a0c8c9365bbee26c7)))
(br 78
(br 134
(k 6 10 0x1564db1c558d726d6e4fc5c8c96e6393ea724642ed68b037d068685917a888b29c6b93f51939a46390f48cb745ac4a2a5a2fc83939231cd278c93321f2d4ae8281)
(k 7 11 0x93a0c8596229cba5b8b92ac37ac458adcb21d4a72dcda0ba91994ab0accfd47544ba58a0d3e0d74d94e6f2ac2c49f938d785a0d03171065391d465f616e8f29c408ba9b0818ca0e2e2669796240c655189895a3a539bc29cba588a740a0e4ec7))
(k 7 10 0x13d4da041072785a4689cd44d93e29d0213e5d1b66a474d727c35e7a8185c5c538b18988ea9e4e4748bcf536c708ba3d560e28b30d3e4f4a3ce54150879a0440a468b26aa0a7b174d88ba6651d3389a469b11635d0254d2344d3f2724e9193548d1627cd73cd030b53845a9c8b90b53a7d630d)))
(br 88
(br 74
(k 7 11 0x2a30d18e26b2b26ac799842cbb9b9ef0d31d861875921b2b43e2f19054cde418b70df53accb457a1e41c662e1ee8f1fa3f4df17232575fa37b1e3afb1fa45e3209b9fa6622e8b2386899c346b93f18c8f419fb1742e6a10baea8f3328f1722efb28e7d9478b9174dc45cac7dd0c9d91733ae9be3af1)
(br 99
(k 4 5 0xaea7441a3afb3c44d63a7990aa7)
(k 7 11 0x24e39c8c5fbcc4da16f121426c78a0eca9d1fa26e5a51d0f5592d21e9dc6430a3c96a6c8ca750629c8f051d361e9b1494da75e31713a2144d88165a750629d5613a204fa83106524834ea6ca778887a6c4093626d4e8315d8eafcab05bc5c78c8eca8ea74939413c6162ae6a8586a2c8ba5a2acf18e8bf216f19a90b47429c8378cd61a1f68f21a459f61238cb5e2e8324645afd3a9f)))
(br 142
(k 7 12 0xab1e250c34559132dd42c7093a169f31d4e136c71168b8a78698e8955a147895d3c56e49c1bde250957170bf3c56f0d4587eaac53afd3e28489aad8e9d0f15388316e53bc429d065fc853a10a53c5d5620c0fd39c5df6a7186a107daed0650a7428cb716f478bbc52a3ecbf17e9d14790a6aab0938b855d4f0b9abc53e29cab0a755c4c29dfa5bbed8e75)
(k 6 9 0x1746d28ca7434799ae3a946539f439a7229d2d4350aab04fa161abf053b5c9f86822586a712a9f12a51cac5961a255fad78b89529c30d4e4aa7e16f1)))))
(br 92
(br 78
(br 124
(br 130
(k 5 7 0x14349cb72445061ea11f63796eb10e2106310ea615086f22d6345)
(br 125
(k 6 10 0x45c45c3c13f2189a2a12f214b61f6b046c5c97a8a4c9285dc3e5a0753da6c3f8eb432362b4712e31ca092fbea5e86091be9944b98ea14dc4424d11127159589344e1eb7)
(k 7 10 0x10b14e41c4c1075d89c8420e8f1516247d2b508b124e50656a18684d9074716f2b0ba4f847d4656978bcb4418a1c34ee216469dc4fa0d3211a9716e9b20d168b85091af320c90a4f1353c3c319478f9e6234a3c9e1a50ca0c9cf388879d151585841a9c8888d5ba2e1ebf)))
(br 130
(k 6 9 0x1270b196893c95e29510b2dcb242e923c4aea0d0b4f85bcb52b171135b94128a951075d93b1c13ea71628b9189f938a10de1d56eb19692b11653c8c91a171749de30d)
(br 136
(k 7 11 0x90c3427d098b8509761a1744596e9990a5c4852e3a8a122d174a89920c2863fa652ecb29d3f0f0ea50d3e48c8b27e1abf2ba2652e12eb70eb518b8b112e3ca6c3aadd2a25c0bb214bd0d3e28e20cf69b0c6588ea51cf7432dd8efb0ba4c9234cd173a82deca992c48b88ba4f2b869d5160d35d43487a8f1703d974b1aecad2a14e49a472742d3ef1)
(br 88
(k 7 9 0x9b20c4bc8c7d92e46adc45cf3ac8f35b8b2a5e470d15d4cc2de52fb8a9294b4f18682decb154a420e8e43c83accb62e9522e2fc95a5c78c5eb20fd41c5e8e20c22ecb41d1c175069791a7c89879c345662f2d4192d1068983dd1cb78aca5f6c7)
(k 7 12 0x16f0f16f17242848fe85a7c25cf15b8f185c3442424d3ef121227d2d789b62e6384bc3c9f26e8989727e1ef321e4f927a3c5e421066f1372324cc712691a2c51c45c9fa3c3ce27314391828f6d84c8ce29714711e932de2e51c8b27e46f186a3425e2e8683f5165ba5e4222ac7123488a12469136c5c50c3422e4631df62151514ec70e653a7e8e22cfb3cc48d169f4bc851b29)))))
(br 70
(br 99
(k 7 11 0x4347ca5248c84246527cc55090a730e1a29e2614f157c86d2142ddf29122a42a4e831224fa5e2f2d25a9083fcad218a85468f157c8852b63fa44246a25b8859ac841b53efd0e641987158bbec959599684ae1a930674f94f472de821076310653d1c4192661cae6af1050c350a2c43a902792465a0b78ba041e6972acd6124cca78839b93595c5de305)
(br 72
(k 7 12 0x7dca4948fb82853c8d133ee4214f0b44c3992e48de3099aa7c4a5262645599ccb919152c505247295b8a6a9ef19a9292529a997231e2934f887d8458853ee3232e2fb94bf4b0c542469bac6e3091165b8a5d8d479ac85031705bca431d462e8782dd51969517dc5c9ec3e421167f2ac9b9f6aaca4379474bd6e2ae7b2108b5b87f37d462af9)
(br 87
(k 7 11 0x22e8109ebce823cd133ee523ec9494e9736c8436c244a672fd10d48535414f99e8fd141458a750ce428547419e7219484099cf320d62851e64a61a13efb9090f27c58a0e2e18d0b242a89b5f31521613e9322a2570d58a0e2ef1)
(k 7 12 0x90a128aa46424ae9b22af112345986b12464f64225a84d04969e30586865c8e2e2a28b117210e649cb5f30f1154a6424ac969e3051095061f2386891c3e2e48487c55f2670f98a92b16323848a0c34a0c3d0990bcc95a1a9a865d0445ca64226a486466b3686b24d2b3ec91b2de29f))))
(br 74
(br 126
(k 6 10 0xc345d561224fc5df7291e29908ba5e46137a6c5d294d5f612e91c344b89bd1d07179690d1071709f057d8d478fa6e838bcd5e2b1)
(br 134
(k 6 10 0x3e5298aa42a108b5889790c8c589177cc3c2c6522ac58a5ca17ccb42c50b0503392e45c8c26e922dea2107474ae6b17588bb1519acae222ec87a2ca48b19ac5e0af1)
(k 7 12 0x20a0ea4ca862b4d0b71365b891a6c5d620ada0d2b51d62f1272909324ad63139a82449a9365bd8df71718e1625ba462f139485d92f27036d468e4d96efb1365b92727ca8cad2e26cb748c5c4de2e5444ba6cb77dc3df209a94a445d9271e8b70b77d93522b112b8bbc60b2d)))
(br 99
(k 6 9 0x22ef913586a2620e2eb11f22c61a22eb124e8bbe65aa126a7e829e3e95c3622f12223e42c62f35968b17ebec257272569b16313968b126c7888b58c9e1b05)
(k 7 11 0x12913693c4488cd4fd26a2132b1370f9e90f10f4bc9c55a8e95cd65a7e8939372d1b4fd45c5c284f62855688885a22a13a885a84f11fa85a5d321bd0f2ac79a8427335a0939829422830587a5d024a5111d45897e559e3351231e3179a8814d8b193a170545c344d5f687a2a15650c5445c8b29e1f219ea1a2ac87a5d35050c363e28f4387a2e9b10650d2e20c54d766350c9e5af9)))))
(br 99
(br 83
(k 6 10 0x266f18e9e613578c74f33ec6445879cb50a20d2223a5578c9c418f11569f094a5b4725a30d6378cd50a838b91318689a563afd18622a613c443478cd55e850ce914188ac9de68d)
(br 71
(br 125
(k 6 12 0x2ee325ba5420e2e586268526695a5a8e90a1f3192dcfa20d1b15424889378e88330e2ef126e99a26465069d04d6c6838b95d03991b539ba76954d63afd)
(k 7 12 0x30c79c34418fd61c5c79c24848df1312a11b1f4191d20e261068b8833ce1a9d07cccd1741987154266ea11e611741a5441a35fa8488ba0c849f522111959773312e25d099bbcd13256899374ad13ac889d7622834ec649392b9a85bc5c2ecfb134892b24e1bc37c648b82cd54df5141c4d3a45c5ba6b2b11b1384c1430c9a9fa8316e918b825e3b3323a2348bbf6c6838f87b04b3f88546a0c46b0e56f1))
(br 74
(k 7 11 0x7330c4b9762455713117489177889d985174e91713b19414f122e79cdc8ca0a8bc4cfe3cc57cad173c51a30c8c9e289a6f177ea0c82841aee224643da4485226b79692911128f1da19fd1923489ade2a45d111193d8a6a196f1d7884b5294d5071713b61a8647d3750cf623e9bd5c9bd0ca65bc75fafb)
(k 7 10 0x30ca196e3885dcccc30bb8ad0cb72f89d2147512e1f4febb29bec4e90a0969ae86855dc4c3889bd1cfe8483f94c6778851df240c5419e1af1468308baf90ea308e249d37464bb0d212814e8f925a78c343e62a4dd2d3c61a3c623431179693a1bd1145c9d0a83))))
(br 74
(br 120
(br 139
(k 7 11 0x9b1369d22c6babc26cdeac8a7a386ba6d3a732560e6915389ac744bcad362ac9b6bccc2dca4ac3354165a7e92d51c2dc9b96d252e12e5323cb716e9b4ec8c8ea5a7e9363f42e90a9f0f629a6d3a4d47dbf485937491fa4e895a6cbb514b852e3e9bcbc2343f68e9aa569b98ec653135b19ae9599d5e83)
(k 7 12 0x91d3ca73ec88911a785663b11998570aea762254d595754755caf8ea1c546228e8a1a931591a5df72b2ba998a8c9e0a18c99a6c4ec9e2223ebb476161aea399c99105968d733ccc35e5a26d4e972669d14f4ba2e470d))
(br 126
(k 6 11 0x89aacfb09711f55aee5a8c8a3a5c5592ebb91c344192214e3a9182468e545612769620d0aab16144d378ea5e5a2b32d4d4a9a6f1d1224f842d8d0646ca5f60479852e4e8975bc763317)
(br 78
(br 139
(k 6 10 0x49d070f48cfb25241a848a894a1a835086f2dd134cc574ba838c95d4360b5128e4754b106978c8979385592e41cbc7b32c2ac8315194a5e8e534d87b04d917538ea0a6f2844da5d6f2d)
(k 7 9 0xa11aeab097959e6658f34748ea2282caeba8b24626e5a3cd1d8c849e8f518291d28479a3b1928ea8c144363f2d7c8a12231928e88c1657330b78e85bd96524165a51cb7446a206f1956f4913625d538c9535bcb487ad625e978883da5e8e08f0f5bd45f2fb))
(br 72
(k 7 12 0x5bbecab22e2869b2ddf6651f63ee57190b78b94306332addf71d0e64792b45d0646517559f44d91348d6e246b7478438fecb26c1ccbb9a9538ca3c5d936b716e94847c649b11d31adea66f7d837be47c839be652fb29c16f2394a6f174b89bbe48b06591e7f9bbec26b6355d2394825ec7359bc5d0614f131197da1ef92263ec8f20d138c87b4dc5d572d)
(k 7 11 0x2847bc647d26e3ddf71d2352d08f458399873724e51df72996be416efb9484194c8f2de6f170f73ce3245e1e117acbe426cba46ca65a4b43191e8b91c344b90646a568b8832528d11b17328c31197ca2e833cc672dd0211b2d4650f86abc3ed2b45e3a252a11172343e1a2530d1f6124d7558fb2ad7644d1722e478c235c92634bcd45088f29c89907174bc9e5a85)))))
(br 79
(br 78
(k 7 11 0xe691aac85a4e919f2435328488c97478a328124f238ba0c7d8aebe5172332b02fc5eba4460b131eefb10585a46d741a3c24ea348de20d791a1e93c346b886d4527576327ec5d06cb031c2e921fb2349d961166314791bf5060c625d2738a2c993edf2bf)
(br 66
(k 7 12 0x1964197e3e5f7151072d06594f0f2fe2a45c4194e47be4811f21fe530d9691110717435e3271f210653bc61b0b0898ab8b88f7d98e5a2045f9068f22e91a26ab4361235cfb2fca732c57a0de33508bc4ca755855c4c9a903177d97e21a8332de2fd)
(k 7 9 0x2044197f351e691a6b0d10d419425f846502833ed5f153f448cce48c8330845dae8357893a2e8329245ca4ab72741b5c8784793b2d46f10bb454fd9494929c91b2de23cc7326d7e4b4bb1ae53bc48abe4968fb48ca78a84b66b4978c5d5691)))
(br 124
(br 78
(k 7 10 0x82a328ab5c4148fcb5373313628c836bc5c44d3626d0626c8396bec5f83e8c2832568f12e93905a3a6e6620c444b795a3c8c94956c8396a6e2e50d191152a70fa19538ccb41c52e14e8e0e3475f91f5115396a2a5daddf663061174974188312b8bcb493a2f0512e41a3e8bc3ca1aa65bbed360f34bcb44194f4dd2f194148896efb4787dc7442d6b54e921c4b73989741c3d7e8b)
(br 66
(k 6 9 0x4682ad43632bcc628453c3cfb14e8d45c54479963cd4e1376594e8d45850956d706bc366a8f030e6a97478d745d568311751b2cc72d)
(k 7 11 0xa1142a307347936539175190d2055e32c25ed6acc3473205168d0af5463226ca72ddf65f88b2055614e5bbec87afc238fe318fb2fd6f3717e829f63ee2f2910f39a2aab9681ae6f51cb78bca4ab21e29ccb8ba04948a7b596e26c7da6ecb3184d97e4194f2940c551a91)))
(br 69
(br 134
(k 7 11 0x11ea3284bf1368e96b48e1e28c9b29cc2f11e642d293cc94c8e2a7e84fe2e9ba0c9b24e87b2c87a9de28d05092f2708f20de335318831374794e26e6341bc61632c79a9c09cae287594d55e834692326e65c5dfa850be3c49ba84830f39ba5697478798a38797c87d24184f7a182c95c978fa0d360bf1d09b4b9ee835f887c8c3cd0f48d368d1194151e247172d691c9cbe8323a24f2387afd969d)
(br 78
(k 6 10 0x978f8a325e6e832da0de2dd234b9666e25c9bd75064143fbc4971234b8fb78ade928f23ab68f1ad96f0ba2cd550625cf1246a9bee929b1f68792745646127828718cc448aa932320506cb)
(k 7 10 0xa39bc24fd0e64650247a44a1053c5522ab1f62467f41851a0d1e20d364754ef11238a8a720dfa32ce6558a720d093f44554e65a45020b29a902832564d48141a6c53d1d9a833d3d4d43d02a778a34479564091d78937424f185831a0c55c248e94ef19a878cd426af1aaa0dfa85)))
(br 139
(br 78
(k 6 11 0x2163c6327ea0c4b62644d222b6a49e26344e5612b78d261e17c4ba850f142878532fdbd069b1193f506cb0fa4d94242d1949d0620ca18a89b24e8ca0de2d7)
(k 7 11 0xa315e8d11a1066ba35464bc24fd0d708333a1e4d5096b9f5461066ba8c519069b0a36b86141a355ef11562de83574fd8ca0a16efb1619da0c5387b23d36ab968939374905f4ee6b5d1462bca36b88f28d4e4d48329d374d788a320c41a269b252b09facb13625acb3590619c969fa879ad46a746a4428c7ea44d7479054b4f10f148bf41ecc3a3a1e6ba354e35d4285))
(k 7 12 0x11a0a735e2a8d518d73ccfd4552e6109b959ae879791fa85d0549308d74689b29cd74b8859f55ef117e25cf335d1e1e6c3425422bc85884b5d1a7e93c6bcfd4e8512b3ccd74d93f4ad0620c47e824b5333aa1e1e34195a6c41afc41b5cde4548ca0a1969b5f98482bc4fa32ca3a1e9b27e95a0cb289b2de82d711a8c8972fc8da0bce129d)))))))))))
(br 126
(br 100
(br 78
(br 104
(br 87
(k 7 9 0x3e52f4745951d2ac944de3a4768a26c8314789a167792aec1063bcde3a13641c5c44c764af122e596421dc832274592a145250ba18fb1f3379991d4be266590b47499c5c1764a89cbd3626f1d42ca1a6f2f1969bc5d0715)
(br 93
(k 7 10 0x85485250cba8a43151134dd268f89bd4d971924e127278ca3e25f1523f2589be43bc4dd4d96ff1274de4a24a551f50a26f152ae59e6f253bc2c2ce616593b24ccb0ef499133b8ef2ce9d9844965d14ca123498a8cb1de4ecee54d971950449d2230d264b1d)
(k 7 11 0x85a148c9274fa3acb1454563e5147d22a834289b830d164f190c223c83a2bfc4790642c5d1d45596b10931de32106930618c8aa8e9deaa44c7fa47190613b8931cccb1da2847d1245c7892f1f4d96c930822aa3a24ede26c4c88133d2ce61d4554b91d789de4a136932462a855e6f498e9de2aab)))
(br 124
(br 146
(k 7 11 0x9b2dc52626bb2fc44d76578af6ba049d95e49cbb82a445785ba3c16f4f2be829b2fcd247c5da9765489374b5732113e2ac9b28c4793693b788f16e51a6cbf398195468f1269b2fe4e3bc49cc63ba6c3bafd76c1)
(k 7 11 0x49d152c4bf12142a0a244b14862ab910a5163246d2744e0a7d236516322bd2189d048aa26415de1dc48bbd7647c85589152bc20d1644ceeab6b9150bb429ae8fa0c3e91f2bcc6184651f4ef1324e4b96e58bbd3626d050d7a49631522b215cccc5243be6693cf42acb97784794c772266f2d8285257348972d71731f0a6418b147cde2b17))
(br 119
(br 130
(k 6 11 0x1022046125cf15b897a4e9b5d8f15ca4c45d13226bb368bb2dd032d119998b19388ebc4b908b999f653d3d3eac64627ab18bb2c7d9330bb48c96260814daac22c9378ae62f49)
(br 146
(k 6 10 0xcb24c54e2e20646731174d9961831744d2139d2c90a5c4da3af11e20c122a6cbfa48f1085b8a9278a6d0245e42ab040997537fa3abb)
(k 7 11 0x24465b042e62e45d263fd1765c8424e422433312199984f15b9335dc7409339a962c52f658c865acb197f8164d28f2429b136ab2c62e7511b948b72c64620489976c123e4a51d65ac66623729475f7451f68b87dc757622f2f0ff4ee6691a27655c9022ca4862eb97896285)))
(br 99
(k 7 11 0x9344c90aec8291fb8ac40bf172e2a0c950245d25304979651764a61a49253ee42524fb25a22a4bc7693135b84748ec94c349485760fb90c555e9b1178aa4a496923ec429071758826d0a48e2a89d3d2522a91bec4990624d234dc5e42b9)
(br 139
(br 64
(k 6 10 0x2245595e831491073d8291f1073d1533ed6f498a8299415265eab0f1968899dc931a692b714178abe4a9b049c97b891aa0adcaf928af2c60acb)
(k 7 11 0x6b936f1112ab04b9a66e525ae1254549734d253624a829851509b90a5d96b726e8f90a47d3626e9ec14850911a67b1565ac49089392f2111af1928f123e65d448fc85498a84994f78d260ab923e58883106af2263c52141aadae244c12c5961dc3bc549e88322e93051ae658d7308fb32e423ed1f78995729f))
(k 6 9 0x2fc5f87344e9eb917e5cc9417e857bbec22acb10b474d2855f93711e4dc552522acb5b88922a1550abf558f110a8f93742c65c8e2a970b2a15ee6b89b4bc6d728b))))))
(br 66
(br 92
(br 99
(k 6 10 0xa641a2c1071f1f31349abc252fb45c45e7a92dc50245c8b91747df72915f151864245c57c55e21324592f4fd3592c8e029b)
(k 7 11 0x91a867711a9b1ae25cd7af8ff42deeaf1564d858c4c9332c9b4b89b24d5e0d732d0278abc408f146a6c4bac517171234588b3ec54e92328ee15e7b1755882d9cfb2648b26a94a7b174dbbc206c2107219e87ba5cee0ee810fa3ba455e45c8aa2c25e668b916614d84bc5c8b0ef50d134b94d62f9))
(br 88
(k 7 12 0x3e49f31c3ea2c6394c45a2e45ca6cb22615d967d8cb01a4aea365a2e2e46cf722cab25dde23b3563851a3b174cd132268d84f4aea327c8f8bb2df2891167d8999f645c751b77afc5f9177d9de658cb0c6af89889b1d063bcbf23d1315e834b9132464de2ecb26e4ddee8322e46d0b45e6e8fa3d46d1)
(br 87
(k 7 10 0x44c7d20c22d132126e2255641c5c55be478917389173b8f913e40c5d22cb226a391b6ba423fcab7c83892278de62e44cfb63a6c17c8bcdd2544d128a81dc839bc2d17135449359ec6c4d89bcf59645d06ff09b8d87720e6e78c5522d1)
(k 7 10 0x1164ca7c8d91f11b2bcdcf785b444b4f768831e272d0ef44da24bdf6f74faec448ee5f94347cef28290c4d01061a0a02909e3254d86526c4f4c60fb3d22e896b9174dbe411f3d2242b92e9b31bbc44e2e7d87d225ae35c3992591a27174d8fb0cf255fa7d22ab))))
(br 87
(k 7 12 0x1210937d88bbed364ddae0fb8ba268131c44c4d8a6fb8bae6721dc9b4b84fc7c47cfb4fc6d0b04fa0cb98fa6f1778cd49b88ccddae45df645cff1518ba42b931c1067726d22224aa819c84d99717137213e52e46d2131c077b9ca42aa25371778c94789371f69f3e4244cb176588b3ec14c7745c84c729e3b92129be414cfb4999626f731233d41c5d723ec8fc848dbe4899f6c7172639e27dc5d3715)
(br 81
(k 7 9 0x5fb44204f94d892c5c4dbe5820ca8b24a8fbe57e2172547da269102609a23e51747a4c26ef94d5158b88d955a227c4593d0ca6192be4328655651d9a88b27c8192c5d821949f08aa2d258dbe449492c8d1d8db457ecb)
(k 7 11 0x4f62e89a4448c947d93245c5448afc24ccb489943b87790935779157c8499973519725049cbe3e65c562e45c7cc94455968b4b92522b1f24d8e9b1160e6899dd8e4cd231de264f192c5c3b98f1322e1dc4f7798218230c4d8e9322e7c9174088ba052e45c8bccc8b8a7c56432345b2d36b722622a8b09b2e44d9aa2a978f8f92ab1710245b0596b1)))))
(br 88
(br 66
(br 95
(br 104
(k 5 8 0x734e4ea22c734f8b8aaa9d418630e69f5dc8c858832ee468d8752ee3eff)
(k 7 12 0x32d1e55c8c830e2730ea4f91b26f238493727c8f32dee053934e71d27c3c4e70145882c6d1f0539cc53b0e3646d963c63f1d14e9ba020eb458f89d65c8e7ea9123809760b91a52e8321625e47014590b29e53a8251e13234fc349390d46e5213a8dd0d3713a55d1e3a46cb92ae6a13330e3a8b20dfe22c459069d13a8d88b91a7d96ef))
(br 104
(k 6 9 0x539d444d37399869893784a0c8d89f20e2e226779ac8f0eaa711396a0e469713e5d884a829d22ac74189f0f72bd8e4ea0e2efb)
(br 68
(br 120
(k 6 9 0x1412831d15e475161bd4e32d1f3ed3f3526a23e91bee3ac71358f86714f3f23ea19359ba2e3a23b358dbbc20eaa147b484aa46c3358f935244839bc5c1f66a8b8a0d1ca0c06470d)
(br 130
(k 6 10 0x2ac5395e658a79faa422d0623cab2bc57a5441a2cde107377fc5c41a8e156a72591b45d1337be44b917558ff41996ef)
(k 7 14 0x63cd4954342562e27c8b8688329df263cb43dcaf22e6e4ce5a8b9171521f31d405173709f8bc4d1e4745122f23505de27c8b22e89a468db1c8ba1a7c88fa3743073a1c8d130ae34a0d8f2d53aac14f1b047ac2abc751b44deeab02b8c713558978da7e6a594425568dcd5de46c11f2d89a37230ba46d1337a463dc41abd2d46e6b1d6384758f352a489a469f04a9beaa9115658e522aa9563a0e2efb)))
(br 41
(br 65
(k 7 10 0x22f2d2168bc149fa124ebbc7fa463c5235392e3fc53c8dde415f2564849235cd562e8b12e4791f45d2353b1c4fc47bdc9d7790b3fc4bc8cf93bc348fa5c9358e8411a448df658e6eb9aac5d1645c972468f11d45d2345a9d8e4cd1713baa9574bc8c86a6a8bcb4618aacdd478bc147784b95f378bbc52b61)
(k 7 10 0x8d14ef12ac47d0d3bd164b5f2971461fe8d3c4ab5391e750c74788b5392a2acf120af911e58d4ec715623c99a552eef25c747d9561964791d53cd5e214eab11e53bc45391a5588b4bc8e1a146f114e65c8dde0a722e46f115311e53c8d169711d48d4eab63c0447863a3e0a1de8f558ef25a8f2552ebb))
(br 158
(br 101
(k 6 8 0xa90a7809068b09f9a9de2449f20e2efb0f93bd172ecde3e51741c142447d27e6a4551b77841a8c9f29e1af1)
(k 7 13 0x12eef22e2749745845a5d8e8310945d022ed5225c25e6a91c0486a2e4ba0d16246836387ca2eab22e2ac58eb283869f32d23499bc63e30cb1a0c41cd523779171532322e779064f97680cd5f68f1169f855a441fe5c9575541a2c82aa62e2168bc15f21f678956c328c2ae7723116837787330c415238a8af22e2e836390518e48cb6f10c761946970c761a46ab22a4b64e414adcb62e21b2d91a0c5ea7))
(k 6 8 0x2bc8b08b35a5c51916cb22e45d5225c28de24bc051630d8e8f22e7798e458c74b84598e752460a1225491717246c73bde2a7))))))
(br 74
(br 101
(k 7 12 0x94c5e32910e64a63268c7460a7245e3b05272232ef48937116ef8ebc48b8733049c9f4ea22e8f26c618e6a91fe78abe3a8d08ebbd0d78891bbe0a3bdf630c4a44593b054766661bbcf98c89189d7fc65a23ec348812748f48c662e83)
(br 87
(k 7 12 0xf11571312e25d86a70f137834686464f18f98c45e5b134b8d145d569b0d18e8a9a2e9b0beab8984b404bb29863a2f1934586fb11d47d1644d378b9f63ec97c5d364dc969e31f44cfb12e78a2625e96a729ad55f625e6f17298c343461be42e9554e4a633c5e3244c29cdc9ba2efb0ce275372ec65a283)
(br 52
(br 150
(k 6 8 0x20cdb391f6f10ab89889465f75312e25dfe94c341cc48d4755aec24ace978eb44458ce16e9b4885322c4da744da45562243da6c36b1d064744d8a69d1228e907375352f17)
(k 7 10 0x3bd371de176d19bd5445d1daabec6392229c2462efb0bb61bbd5645c36b1cbb41c6431df62471914dde31d06f103451697918bb31c9722df620c971a23fddebb11791ce44fc8b275562ec30b1d060c28b2752f1d8c8a2a6c5dc64419de5d62f292ba28a8b2c29d7784b916838bc75e31f))
(k 7 11 0x4748d11b230976391d8bcb4404832ee6a246c7107178ebc4789f64052f4f053cb52e24473559174a414d8f1d0979ba521ed8e8dcd5f65145d8a748cd43ed8e161a185fa2a2dde8bc75e28909c86b8ecb52e4748e88b9ac8c4f9772d5591d7db4491a9a25cff48d764cc6898f4308b2f8c3be9bca1bfd238e93902ae7ec3639a248cc377c768b19))))
(br 78
(br 130
(k 6 9 0x83137171064d97ef91063e5174dabc4188399a4e04dcce3a8d10e3f9164fafca3aaa7da0e460b254c747f93d4664640a0e2ecb)
(br 138
(k 6 11 0xfb08bbed361770d2b2ef3e63223aef1371778c7c5c8d11e3174d8f93ed1734506af0fb1472dde22fdf71d07d2fc45a347888baaa0e662343fafc837dc8dde107236884183aa6c8391a362ecb)
(k 7 11 0xf917e4bb4463840c65de2ac48d96bf68aec102869f29b21abf9684ba3c868f18ba2677a6c8311d8cd163e1f4153558ba1a06123eab2368a3448cff8c83ea13238687f9f71d13f2ec8cc9eab236881a2612f8d139d562e830fa7795551da22328eaa6d17f82a632ef11daa91da29558cb450d91afd9675)))
(br 101
(k 7 14 0x107051d4829e2107173e62aaf1fe41502247150c2789d61a3fd1d0c193a723047fce4613aa2b23036c75ff0522a414a3c54fa1649ba2c6d8ebc5de1378bc15f24e5a2a310222b3d205368c9191e28ca469b779152fdf29103ea2b23808a72fc7897e8cc55222248b116b729ceaa9)
(br 87
(k 6 8 0x5320c45df614de214d198a86399c36a0e0aa70a7489722e4f1418a344c82a2a834091586841c15f29b)
(k 7 12 0xf91368b344c71a226d226395463936750a77c98f051233fc597798e1fe8dc647894cbf5482dc8cff8689723a84aa5a20ea41b1c2aa5c44ca73aaa43c5234da4448a5a31cce28c8314cb934454922bf458bf1a29709cc8dde68a8c3463ac72a9366a18e54a3c63916a72ac4594d1911b489193c52345a6e2b1f))))))
(br 92
(br 130
(br 78
(k 6 9 0x89a7e6260b1c26693266fb8a826e63494b6260fb65a7e46ef04ad654913d4995f714886f2348360896d2435e932578c5c6ba2644ce210693608772bc2e88322a4d22f9)
(br 66
(k 7 9 0xf9419ae2ecc73e4c33111554929778ab29e9e9bc9e9365d0de1dd4e8d7ca4430dde8b8d7106c73bca9469492546bbbcc734bc448d8e5595e1f692c5cef3e5221f684bbc89a66f95d88bd24a78939ea9c89913156938babdae81)
(br 74
(k 6 11 0xbb27c94a6c45de2244bb99a522268ba371513e5d90b6b8f248ca692771764595231c8b30830aed024dde210694a6d82930c32ec94b053e45d291e3154db2c7890b949330a645d3cfb0cb9bc5e2aaf)
(k 7 13 0x4fb1c609e335122418459f65b4fa04f9029e7a8ac5c26f1b53a26f91179e8b7949638abbd223e4c741889bbc60c5dae124a9244c11def14fa4c3c493a2ec14f891a368bcf552cb2367d915898831269ab5c26d269f0d79e849d3d378aa062e2267da7c89a0d8e27d5227c8322ed744df2af))))
(br 124
(k 7 10 0x1434cc81085255231b09f4a8aaa149548c5c4a885aa89b27e372108b6092a42846cf52245d151294551a4550b614f5ae2449f22ed71225da544da622ecd790a165aab0998f9259691b182b19ae35c839294735e2b1f09f8db2d1abf)
(br 70
(br 154
(br 107
(k 5 8 0x45c8bd84408492151654cf460cb42acee5cd5e26f7326f6149bc4244c14f952bf)
(br 79
(k 7 11 0xa8a032d1019189320de31f1e24b982ef23e45c974995efb12725e468bb2c25e60b1e46968f1244c14988b658fb57a6c47d134b8229cd150c3369329720232aa4809868b952c191855e3f252e2306034f0c3a7c2c58c60c8e3f17789dc30c45646912a4c18f8a930596bf)
(br 128
(k 6 9 0x25a5f9f71f0674b92a0ce9727665c851626cab29cc111696a5dde4248b10922ee25954c8c2a48b42854c8c25e9e53bc63e3c55f0b)
(k 7 12 0x3c4af10d789dcbf0ab399e226f638a855a9c539968b1f665994455f645a6c1fcc191937789de2e1962ddf6651dc65a3ebf1164b8ee5392345d9632d7f3d28e2bc919968bb1c555203bb0d4e194bf55935290aba3845aaec71577a443b9961f69691665a6e2e1dc45a6d821553bcdc4562efb086a6f6326f738bbc55e45cfb29c22d09979e22bc857da6d8e83))))
(k 7 14 0x13a57c84950f18b880c7e47150ef4892343429e46ef8090b0fb57a050113e15e9b7db052a05789149a6df61323392e4990a65a444fb0647172023057e13ec1406470d9289135cbf09cb1d0632d3e32c65c5cef48c8c9b98e32e2e77bee2b29))
(br 76
(k 7 11 0x194988a6996432d1212431713f2932bec8690d8abc494a465d89f43506bf22e7792110db2c065a29e80cb44d91625b013baac5d98e18ebb556423bcc780bec405de45afc35d01778d74590163bc66a850af32890aec535ee5b98f014d8852ed5627cbb2bde295)
(k 7 9 0x80cb43294e1df012ed36fb07da462e77aac47c92a2f3721a61a2f2d5587789f8b99445cbe24caf5ba6df69520247ccb4a8a3c8491a1261c065a216d740480c8c26d225da032d0978f9179b9172c280b0e5a9555829987610ca910cabb0ae3c8cb01057c04ca2148aa02af4da55f735)))))
(br 96
(br 70
(br 87
(k 6 9 0x8308bcdd07052528ebec8ca0a4a51d405f69b24a4a51b1124acde0ad707d9dd3e495aea92023ec8fb2d3e4344dd2b174189291d45cd49ac6c4d4892566e4d48126e9541c5daef1)
(br 84
(k 7 12 0x474619dc298ee0ee63c7cfb8ea4c1861dd571d8f9130d6226892f8ef1d49b441363abf0fa989174fc77126d10e651a242f8fabf8eb2c6589323c770eacb196bf8ec04474ee47c82a4d1e11d39c957e11f93c748eb0d969f11d6592626a1de4a3452b1d7887328d7ed7)
(br 85
(k 7 11 0x27c8ba6e63b4461839a7c8e9379aa0da277101869f2688929872113630c809f4ef3522ef9083106ef8ba26d1a581dd474fa02ef78cb4408ee3e4834d9251f6899d5a2931a23bcc7434919029f3e47c8ff48da31d928910673b93e4d89f68bc66b1f)
(br 81
(br 101
(k 7 10 0x3e4ff22e7cb5c3692a29725575f268c7428f1b7ca3a46c8ec9e6a18cef22dfebf09f869a28b8379062b8cf17a58952aa8ea033593c8c46d377c9277786d27ca58579bb5cb7a6e8326f1d8bc1448cff4d5057793586935475a2f1)
(k 6 11 0x869a245d3e6b9f3251d43bd024ddf3050d1478d145daf3b0f93fcf1102869a3239285fa3b2513e6b8d18ea549b1f13e1f51734626254d140489a7d1e4948bc1468a3e49468cdc958bbc5ae93))
(k 4 6 0x458ee49b5c949274ea024cdae35d269b)))))
(br 74
(k 7 12 0x752242bc8327cbb7d88bb5c9f78ca445cc70a9379dd19152d17d8770ee1f66baa4a7498a765b45e31d10257976f914e1373330cfb5d8899f69f35c8b9134ddf31d1f245c3e54f3726efb8e9ae6f20d261e2794dc63bec4dcfb2263a6b9bc44d8e3c62e8357891bbcf92263ecc34cc6193f2377cc47c954379370a92be6e6f8bc759705)
(k 7 13 0x1565f8ca8c97646c6bc5de32504fbc64a2a48bbc454c645d8832ae322ac8347c4deaa929069327e41b2de2d10cb548565e31f2323fde2cb68afceb1d099a4a68a057624a3aa5b1d11f3baed5646c5654792c7c8d91b3a8911d46992cb57ef918e1fe697788340835ce71749df20d74d907171ae8993641be526102830ca27d7e41bbd9705)))
(br 70
(br 95
(k 7 12 0x49c972744de3a49c93a8c51a5c538a3a3a399d4d79baa66a26e913e44e9fe0eea92766f1d92c7c2a441a76467f83ac6d0d3fc48e128d92529c6bcde3ea99aa14b8a327f9233fe3a26b1b464ff24a26e92c6cca116ff0a71b3ac7552cb)
(k 7 10 0x750ea79078c7e3a0fe27ced065523a4ba741dc939a80d2793ac7c33a4e3a9523e498934f839c7c938eaa4255f645dde25c25d2a9f2463e28c9724448c9448d8e8f9d47f841c8d8e8513e31e3a955388b8b29de3aef11d63a3223b6578a9c3a9634e4fb9a87712a25632ff24a4a8eac78ec7c4351b91947245fe116ff0eb1b8eb2d52c3))
(br 78
(br 124
(k 5 10 0x8fd0d3344c930ff9da0e32bb079185158e8ef25b1f5daac8da2a49d1b9681de4b4328e3ebf)
(br 142
(k 7 12 0xcb0f2a0923504ee49aac789570f18fd64a0949505f678d1c20e6e8fc8cee23e89c8c47a5eabbec7dd044b84bccc4bc9d5777c649ba3e242abcdd3b4cddef14994950483067a59595045b20eaef10614996791a5d96bb10baca8e7fa461e33f5263e47caa9e2a0d1c549e2aabfc54ae225e332365afc578a924648ccb1555849becd7126ef0e63ee4649a3c24d8e835d848d56770a622e4651c7d7e99)
(k 6 8 0x4188fc8d3eab1f66b9de16c974792f42d0620cfb08541c4cff42e82bb125aca3e2acbb20dfe1768547e46bf)))
(br 74
(br 124
(k 5 7 0x11b1fe25d5e204ff20d771911777839c75391464b95e9f8f91347d76ab)
(br 142
(k 7 12 0x930793988b4c8a92928f9d4ee1e48fbc49949844cb53b08b46c6749d6c309123ac7cbe926919e31534aac46df65387926423e8b3a9dd56c31561962c69f8fbc451d26232692468c967789d63eab3389309f4b8b3c7d566996aec225f63ecab5d8cb2252e3ee2a3fc9311fa392715788894545da2afb3c532af)
(k 6 9 0x45d156397635d52ab0971dc338679c93ec75592d22afb3c43b8ce96aad764b4fb3c55e1264193eab0549dd56c31aeaf0932bd5678aed3335)))
(k 6 12 0x7d93e2461d565216217573aa2b3578a9d863ed5e3ed760a39b937329e33517621a832369f2ecaf231525dbfd7e99))))))))
(br 130
(br 78
(br 92
(br 119
(br 73
(br 120
(k 6 9 0x4bc4c5375262a534b9a5629d1c9793f4996c5c4de2e13f1709fa3c46570908699c7f3b845489769589b25a9ec8d9333)
(k 7 10 0x19288852593234592948c91a5f117dd1450a2212964c8d162847c9bc978b8a3d25f72d06bcae9248ca4abb2b45827c5934d262e44d232c33712e51d5733cadf71522613f2b2bea4cbe23091f22c9093a8f91641be56751f2bb30863c550922a849d4868b29be2a84aecc9508453e52333))
(br 136
(k 6 10 0x25a0977d9ec8aa2e5612e5fa2c3d93ea793d0c28ea7ca5274be8a12a7b9692d0f72b28a12f5da4cbe13130913a88b3ed923483aa2cfb9789b27a8aa8a8b588cb0e71725afb29c8aa5aa2a2d3f23)
(br 101
(k 6 8 0x12b5bc54325172713e648c93992f1728e1ed2b5b993330ba1928b26278a6cea26d2b35d1a0c68f22e9b14564a2d6245cfb24e8ba2d3f23)
(br 150
(k 7 12 0x2dc8b0869dc95a39ec5d8bba98609e34735cbb3d94c6b93130434bc68e7305d9ec51d1a6f2de2a86825e57330869d4b74dd8e2e6308d14e7b0953d9beb21ae7b5bc4c97949564ea1e29b22cd24685d51c8b4fc8c25e751a49f45898a5f338984fbc47c8b24aa6c91a2e2ec9)
(k 7 11 0xea649164c577330ba8698ca39927303aa27099883ac5522454b18752de67170b74d917237886b9233a992f117645ac50b4909b3a9226483ba6c99a564bd274ae8a10d999de524a52f455092a6927b8988ad24a943464a2e460ea6497745122649772909b3a9226490d5dd24c6a1)))))
(br 84
(br 58
(br 136
(k 6 10 0x93c34505334d91348d4e29df648cf34cd7f3f0a726e7e8b9555f42dd973d95c243ee2e13e7f4be571519614d4e4cd7e5051717e5725e4f9de56f1)
(k 7 11 0xbf0fe48d16f118255cbf0e648d47a4a9de2850f93782f8ef2b3e4959134352ba2d04c21dd8222e3bcade29322621e533cd4e5d8a0ded133ed261fe9197c772568b98e5064e93117299fd36a128246d3349de224aa0bc457182789dc42542a0ade56304425264da862ecb))
(k 7 11 0x282f32ed42579bc93095cbd9644c49d1e44ceebb0f1928cb989314cd272132b88bccf62ec79844667275d9ec22ef195878cae232f1e65dbe5261f6af22ecb0f18b9f6932265f87f9588f44ccb8b8bf4ac95d75457d94f114f97432de21168bb2e1e0596867778c945f9252cb2b3b9974118331798cb1e260a4d3e8d))
(br 99
(k 7 11 0x8329c51e2afb11e4351541cac869f64550d959334343d9272b8d92b11afb91a6c7988a9dc7b22a4551e9395a2615e7b7d82362a9122a750c21ee2ac94dadc649165d94e0ea531fd361bc7ca828f3cd06126c92ec54d272b29c49a6c4366e24cf395a0eae4ac64a569b29c5d993130c98987b95a0e5a12264a6c53a5aaec4c4cc838acae2327)
(br 124
(br 150
(k 6 10 0xa74dc6ca380c94b98d37478d84da9d4187d0c3188ba19260f6b5927730c650d0d0727266324c6398318ee5d32526b7)
(k 7 10 0x44d0f51ca70d7589434306498c7789adc8d86f2de52326670b0c649863106879ae64a2d432708ba6c45c9c93aec31add4226627d072749b042bc4ad6f4948841cdc9eccc99d0c3d9265ba545944dd3e668b9432ddf66312642c5564a2d421766322c4a430d24c645a8426cc64fabd6315))
(br 134
(k 7 10 0x28f3309f8888b58c8d2b08b27e23270ea4a5591174150893a7e2228625d369396e8b58cb43792627c3fd0a8b4685b9dc9f0e20f3c0c8ca1bfd2734a2e52c112b48d164d89b21e8b0758d9598794f919de8645c658ee6b93d5648b46963235b84fc6d2385896a228b22249a7e4ef1)
(br 139
(k 7 9 0x48c49bc432a5a8ad2465ccc454f1498f61bc57996631ed62950c9a788f20e5624dae48c8319295ccd961071111e6b9069312331906cb4f84994741cb496c4c4450678c944d90a88883499331828365cc52b271421bcb73269244c833253e4552b0b)
(k 7 11 0x48c6ba4c4191a116cb444e3432ba3259608b411e325575261175d88c9c6b87b2c52e0de772221ede21ed62974d888b2c26e5a1e2c9659264b4f188d3c78c942c59688cce4e184af32c8ac448acbc4b8999f7112862a7b1425786722d3365ac56e95)))))))
(br 100
(br 119
(br 93
(k 6 10 0x2871193d447f8c754e272d14747656f124a898c1428464c3513c52642d25165aec64c0c7542284f14c44bd8f13968771631d65ccc8983bc4c498c78cccea252499c6440a924bd431309397c468afb)
(br 91
(k 7 11 0x18473113a8c9439d74498b16588cd749750983330971ce4612ea1898c74991124c4d963234591122691926617d8930771ec9330a8458a328eb2e674512f88a4a9982b9f52529663cce468b83d93626c7b3e9842d9961ed429713644861204fa731bcb491898a5e8ec8e4a24c9b25e58b2d0b1971d999114b48ea4e2ef1)
(br 85
(k 6 9 0xa1444c157455d1d8587d2972591a2ef121689a46474286bb0b29323459370533b9cc31e265264648c3bcbe22857dd140973c4fa534964625c4bc962620c4188589cbc89ab658d53ab94e2f2d)
(k 7 10 0x26c8b10e4750a4b87ca2ca9b2e4e630919f51641826e6620d330cf2345d154248c50d163e9072712aaed148ba46f188895a474524648d1648c9ea0e2f2727a186328e89b8b8831164e4f44a5171d78ccd96b1))))
(br 139
(br 91
(k 7 10 0x3ec24e4e4bc4c4dc39d25163e5268f08f1f477499494083bd2516d710210323a4893182f942d1d23af192896a041f5f28eb1e269b0a35089b22cee43c98c54f122af918278c75269522699a3a18c918c68b20562cb)
(k 7 13 0x8f26c47a4c22cc2a10952049f93b2c143518c913142d78589525ac12268504bd458e408f14a94d36ab1f62150620dae4446904a98e5689c9d1942d1e20d1342d1911641d454244c4a9a44ac4445902a14d88f27d1908f3a9512468f3e87d1cc834a9029b65ac44d83ec4ccb8c89b35e16af))
(br 99
(k 7 11 0x89c9c6085dbee231911544cee1ddf6b716e0f929c9d190a294c5d8ccad0624a4bc8399c643bade261155597719176b77da8453e4e1a5118c9115d8f348c799272b246fb2a249c4d6e8f0af2de6692849e4a9312a0c35149e4b331255256f23a78a8cb44be3293ccc24f2fa8c96262a2418854accc23cb75dc8c9fc4df69b)
(br 124
(k 7 12 0x12657aa31915ea889b0e6bf96c6ca2c4c418476872fa485596ed716e8f0ee0fe2aa8c6350afe6e16e5fcdc938b18aa569e8b08ca862624f132173741885aec24e6e89add1e46c60a0c4990a950af318399f4ee25e37134dccc46d1910650c2c4797e4194296c9d832522a4bc8751d3610ea112f3babc9f8c7578c8c1465330af1de8b1309b1de6623ca19bc556efb)
(k 7 9 0x49c8ed7493c94b299625b27928c1465f6bb09b32e6626c43b2d167dac4508932667da8445a66cba289722d2512f339689b1228b22250926fb8aadc459f608332cc68b183259382c5968b49457bee329f)))))
(br 96
(br 101
(k 7 12 0x17e41c9c93a2d090a3ac66692a544697e49509239092fc8d3baa421e46409261532b1de8e4752b938811a64a5ac49d0e49cd3231278ebfd160f6a1102bf53c344190d468834ce32102a327ca110258a0e4e13e8d0eaa154c5c92841a8e2e13ea92ecba1ae4fa3418e5693afc8b8f64fa0d021468ba132b24ebb7f843917519d45650d2051a58a0c22f2734a7c107278bb5e46ef)
(br 150
(br 119
(k 6 10 0x14e0f6469f2834287dafca74fd1c319090c2426be425e2695182f936615bcac54e2e8994645d135b8a30d2a791b5c929f62265920612bb)
(k 7 11 0x34c346b97ef922e0936bc5de3511f2638f931c9f478f922c9f6b90d3e57e8d10612624e7b2b478a120c951268b1069f6b834c3418c8b50be57e53c9c588b1204958b9276390f49d1720c7da54a7495f249c50e66bb11329de66b9a61a9b1f28694e24c95a852a2050d23a9294ef931c2ecd74ac586571d50a546eb7))
(br 80
(br 171
(k 7 11 0xbb8eadc53895c75194ac5c4a91d3cc83ae90a29e4ec70912ecc649484cac37c9d4642c8d41bbc0bf94ccd1729c8d8e89b3bc3bccf273c4d30d1ae1dc2de67198e90f4ac7dc7483a2886a8c2548b6ba4c83938ab4289323c6ba0c5b9de775dbe41f6938e88e9dc4963a84909475f6933a88b424bf29c9b7986f2dc4dd258e9dd76a9)
(br 185
(k 7 12 0x26c8322692906bb1ae418837886f20c929ed76ef1e25d87b4189b214f12ee1a474832142de7e8793377aedf277099c5eaa1ded7b78d73cd231f37d24e4e3bd0d3e50a4dd253bc34c35e28b0aa2ed221d4d720c7daee8a2bb272dc2ed6e771264394c246a793977198ea543a9e6418839390ac722649853a265d8e9372131d505e61bc7b1dd762ac7724c16d4e49a1ceaa9)
(k 7 11 0x42d741e3250b792a335d22bbcaeb1c1dd1722ca78e8339071d468f134c341dc7b5ba32464ea95106466664cd2ba2892a6c3bade3a43ca39df335d9451551d42be429cba2fc9b29de64dc779ec8e9dd762fcef093a2beca72668e984eaa9)))
(k 7 14 0x123849f692a1a77afc7784ac2ca93bcde2a4ef5fa9c53887a564fd0d8eaa4ef5fa2c23cde24aa93bd7ebb24a869de13f0b3bd4eab17e21abf4091a43d569b2167793e27af93a90d468c7254939df4748d62830638bb177277c9526f13e6ba348307caee325b953654787ca2e63a0c8b8c7a8c94378a98b92520e1a63d5d362ca26cfb8e9f2a911d869f27da0d2a93))))
(br 101
(br 139
(k 6 8 0x8f27c2468b2053647a344d9462551e49c4592b15214ce205aea110225eef46498c9e221df09131b9d45fe544256a3314264683)
(br 119
(k 6 11 0x16f1549c19e8e6b8bf4fc8c20e4e91a2c5d88326c41a1e8e5b89b0534391e1653645c749b8bfa3a0e47332328e85bccc41a3b238abec08150a8c88902839588eade6709)
(k 7 11 0x88c9cb70f6a90871ed6e418bf17e41c9d3e2ec8f08f9396c4f8fe47afcb7549f49b83cd33a6a83113fe4e5ba2c4088b1fe8f2dd530921e9ba363c4a99588ec8ca3a4f5328a88927a396f2b9992b0bf5bc3c2a5fe3c56f37286a9a3a4185f99c9d170d)))
(br 80
(br 132
(k 5 8 0x26c832168cb5c8b08f5d9512471941b1c176a4c4c839791d20cbb9994529e23d2656ef)
(br 119
(k 7 9 0x28c8b338a36b976692baa6861a494d1766bd25e24348329ed707b99aeea27d2923ed174ccde45c25653335ba4645d3378c744d946959ae48c88a0d162dc8b0615b936752324da0c44d19b291986aee6745)
(k 7 11 0x1174f0b74791941ccc5bbec1367d788a78838c88ca0e57334a89b2fc8345c34899065ba5a4ce8a2571547416f2b26e6645d170221e6bd151d23aa2d1c31adcc2f90fa8989b3aa3a45495936f126e89d451d418b729278a04956bc5c7997606f47aee2616e47aedf60a6898f395c9c3e8fb9ed44a8a3a44d23a2c6506c7)))
(br 87
(k 6 8 0x29976fb2162a2a294e32830a34093e103174192ad716e4ad522dd4727efb1af4f7c9132544aa266bd3e2e20cd71ae7d1674b96f331066bc5e1a9b)
(br 136
(br 95
(k 5 7 0x4643885b97c48d167195aa40fe7d49d070d09398c83a188b3ee46ef)
(br 77
(k 6 9 0xab44c8996c4b9232d92b2b106a487120d134087144d521bc974ac5c51e669392b3cc833e895a267d2d8f334c345da562566f25295a4f13a7a1a455273c4970b214d064896e46ef)
(k 7 11 0x22eab22e46656831525b8a68c8bb14c8395bec12e379ecab8988b9187b22e562eca64c4299f49141bbc48c83638838b8b749d1727c20e4ec70f3a7aa420d8e8bc662629b0d29a954644a916b70de89aa6562566f12fb1a56832c25163295c4c98a7a7dc8dde8f)))
(k 7 12 0x4ad16971be4e8f21abf21a1ed2a9b06393f5118e4593f2718e4ad16b74789f49cb75f9130b7a4a2c28e6b9ce924196ef911323cb73ec35365b09f2ec4f9772b7d8bb77842cef8bd852b4191d1df2b1de49d2b44d52bb1174364e858bb548a2a2ddf2315248ddeff4783e9069f255ae046a0d170d0be3882fa1e92a91234589727d7603199e927d41bbd7e85))))))))
(br 70
(br 96
(br 101
(br 84
(k 6 9 0x619dd2711651c3c21eaf21e9ba2c7fa6ec33bbcc328e6266775c877a6b270af370be2ba3b175192b08f37142448be5cc5c1557277499d4459029a917499175788d9dd86236919dd2745d729f)
(br 79
(k 6 8 0x21b2310e4d5168b93548d86a322ea38c345e6a3ed1740abc434ef4d5179c833b0c4a66a8b9389193593b0de2b9)
(br 81
(k 7 12 0x23b2530c1aea388193a6d2b929864dc4dc9c49d377fc75170d2369ba1ef92564e4a39aef19186111491a2c8690136b0e4eef24e2bc6d3388b1b4ea22caf08934937ac9b449d352b86157a05ae4dd0649e3b17)
(k 7 11 0x41c5c48eae3e61e21a5793a2e8b21a7c8da35c674a845cf104542c9cce6bae516a10e611f2745c9aa1d863bc811ae6f0a99cdaf171e64764e8ba2d36b11fe9a9021fea3a2e45d476ba6e1a116b910f6ba6df20b98b9bcc31478692d0ff8eab35d958d719c838b9848690222e67256f37f92b135733924a95bc52aaf))))
(br 150
(br 74
(k 6 10 0x11730e56898896ba8c9b09b5c9dc298b0cae3a4cc8319c8b5ca84378837d89b92b78c5e624ccfb45cc328e638770c29b7f9e32b8e85326c29a0c419296ba2d72af)
(br 124
(k 6 9 0x15f374342dcca558ef63a84208d213f2b8ea3c174b71466f3cd42bf22e6ba522452528f018d83bdae5ad06809a61a9b13326caf3786babd167d8b74de2eb9)
(k 7 10 0x27c3b91e4db1c6b922ef1e224a9b27e2e1068996e9b63850adc7f8f13fd42a3779b4a3a4e13eb91069b639278b8a32ac5ca7dde810c34f847cac3bc9f30c4eb222e9b2fd2223d3726e63c4e1207577aacaf25230e029f5ccd44da1e7993322cc3418c34f87990ea30b69baac7f9366babcd23fc4193ec30de3bcd7459865b11620d5e1dc8355cdd730d)))
(br 87
(br 107
(k 6 8 0x11b24a4952b2b10b44d0f40972f912620c30a6c939290b43d1b45c34408de8991326a9bdcd061e2b713641a05460c281272b912a9a895a8bc52717)
(k 7 11 0xf6b7254b29523cd42244f3458ff0aebcdfe956190d152b922e84aae26770c363861b1cce4f893152535c88b24d2afb1476061a7887745d724d58e45c4368e4362e4658e6189889ad6c745df630c9ac5c23a72f912a1846f30c8e4d4ef0d25ec79ba0c0732b3e4256a3bccdf0d3b8f33e445879cad131ec356e2e42c46131a0cfb53c27d565ca1b138b91b0873311b4fa4c27ea24bcc3132267da0d8e9b))
(br 80
(br 171
(k 7 11 0x16d18f1d22e7783eccf333cd8f5d06f146ff12951addde639b42a88322d728ea541ae9320c99d3c9fae8a32acc79cbe40ef4acbea30ab2e5f69321cea30d2324d3ea908f3bc45a66bf3388bc8c934f8612468b126639bd070d)
(br 185
(k 7 13 0x1b55d093d645cadeba951ae4f8da4e45cd742debb1d4ac5c3fcf11e34d3692a26e93ca483146d70df590f151a66b7aebbc9388549e5246c4f9272712241cceba16e612ae72f90871466192655156499a4429e2b9339170ee99a2f4724d060c3939e230d0b2324d3f0d1095f8ab0eec322655926b921cea1872324d3ea908f1dd266191b13649add221369323d3e3c455cccce30d0944de63bc8f3cd06c7)
(k 6 8 0x4e4851def118f1d22e778b724cf363d749c94f23b2b466ba9517e24c9fbec9fafc99bbcea173230c795a4d3ea9152106557891d1e73313f1bae88ecfd332469f27e99a0d0b0d)))
(k 7 11 0x1d4ee8b116bf23c9f0f94190d3bcee42c4f906ef478b94d43390f41c34ef5faac8b91777830c958e27b1731c8b9070d5ca6c549067d91706795a2ea32a461a129f4785cc5cb731c9f4d89f2468788f3c656a36b8b90b7aea545c91ea9047aa6564db1c5c936107194088ea335d4a8fb23d53170b72a6569b8a36bc36ca93)))))
(br 92
(br 84
(br 101
(k 6 9 0x2369f11b5088bcc446ceaa19ece515139456c64550f49d1657e3644d1b1e72b57c048093e7990f1474de3630e4f3d8681d49f9ec8c4be0315779272bc3b98c8f1e656f1)
(k 7 11 0x202bf0753baac8f0774888145a9c3b848ccd154069e11746eb6a722eef9e8429ac3a94cae9dc4fa028f95913080cde370d13e489e31711645d1384bbc22e724f6368a8409233d84caeca9303bcfc3bcae0240509a0884a37334067242495d65398a89f27e45d7c45a363accc99d751509fa36a74aeb2f111b9f9338b8b795c267aa10f3459152bb018988ac05f614d4eaf))
(br 120
(br 99
(k 6 9 0x1171867992f58c7fccc4f6c7234dd3c5392215f35418a7116a179cdc51e4e4f54725a9ece646ef11e0f293ab8671ec24cc39aa468f9695f2b)
(k 7 12 0x9328424e564b66a9f2ba24e7a2aca722e939a8456b25996bbc77831cd435c673bc3445d2b77a4eae4ad172469592b3393e48daf0d2128b835d0129c8ece4cd4348d165bbbe5a3bc8b0f29f65a5c8d843c9ac56ba4d64a959589ab5c8acae2e43c35cc6799271b1066bc5c37a6a1e6cb20e8e49cae1aaf))
(br 72
(br 150
(k 6 11 0x9f26ec7266ef0c70c322ec66bca43bec69588b6bc56c23be033518e2bcb745cef9b8b6812622c5154069a3ed2b43c53c6cb65666e27a5b4de52f9)
(k 7 11 0x102ab08ba6c63a9e7f3907377c245962e2369b638b1cf5de1033d09f9589b8b91377d96121f277aac77a56d725677d962a9303bce463ca6ba7ca847d98e2c41068185cf62e13daec5c4f6bac70fb4ad3744d8e42e2e8111358cd61231c4dd8e4c53742e2e8112f6393f3513e1dc9ba7be62aaf))
(br 66
(k 7 11 0x9ea2c3392345bbc22e8babc34878cb45840a9c65a2dde7cc549aa1619cd777c24408a780835a2d632d0d79a82f99c49b5d021ae4d86ba0442e52a1217013b8a1bfc7fa0cd745ce61a1973d0839bcb5f2af0b141881284b1959472472b3ce2a13d53ac443506a1126418a13aa6e72c7)
(k 6 9 0x10235d26ef12e49841a0542c70ef8a9964c48126f019684fcb58e10225535436032d1967d83192629a5656127318bc555e79)))))
(br 101
(k 7 9 0x8bbe4ef0c246e2e16e617cabc779022055e0a6a345a143feba2bc91a569389acae6e8b8687d26e93a2ddef11e628ca723caa22e8f0b68ba9e362542fa9c2b8bf538ff4356e7d4591b0c70f21a95bcd5ea9)
(br 87
(k 7 9 0xc725454922fb10263853256f14aa0c4352e3e50d5b878a0c41a26918ba6c20df263854c34c7a390d22ef1106c79a84dc4c8ca8c3da1ef320d0214c95153197fa9c3192b3c52a21495a2f1521a20e2ef114e4dd464188589c2502d7)
(k 7 11 0x14ef90a77ca5c53a2c53b1c26a96be48131ca94793918e7ccb4458c73e65b4f2124088145952535384788f4394ea95fa148e91d9c89cbe433916ef8a8ef789233fc41a041af199b8f13fc8195bbe121de89a5667116f31098ca0d8ea1)))))
(br 96
(br 150
(br 77
(k 6 11 0x2ecf399a4a91a1c4ad1757bec0a791a7c4ae3a5ca4ca209f4cd72614a5027910e172539285c962538b91631df683172498a32c4b96590f45c4747a45579bc32cde0bab72c51613139ac62ec9)
(br 119
(k 6 10 0xc31f661ae420e2e61a8c448eea728a246a244c6bd3eb230ec248c37916309875920291266b99583aa4499ae4eea1)
(k 7 11 0xc31f28e91d30d96a318630d96b1078ae69e56c7c93e619737940656a10cb51861a44cb5891305cc4d069bc5d5f351f6186cb1dd7227c7524a7daed42193270e73735c989478ec5c65b0d463ec41b0c868c395b2d623fc8735d474347c8fb44cd78ba1b511378da2609f2c6269ba0cd78bcd55e7f0ee1730d0f13da3b170b93b93332be4869724ccf68ecad4244c24e2ed717649bed5eb7)))
(br 134
(br 101
(k 7 10 0x21e6f45c57ccca98f6a730c51c49ccd2795a322668bd1d0651d0f1524da333309b9491926d633937c749a8619ca524e52995840ce5294dae43792b4cc9591999d94618bb99d44ba29d021868323691a1e959bd6345)
(br 87
(k 6 8 0x949dcbaa11171264da9d02791864dc61d0d4e4742de56f34d8936b9bc3e50b99a2e4dd1761842e3a6f589332166f45d0283)
(k 7 12 0x136a74f9e4539bc8311d8b91d1554e0b25da6e660a2a91652a84da335b4de3aa7136b93789f41a4c2a8a730c5dcce8a4648e972a38b79991d2e67f29187511733907713f195385dd966616b938777fa477361d14a21192de56619dc45986ef0963ce9e474ee2ca94c7632a720cbaa1)))
(br 142
(br 101
(k 6 8 0x1dc92a6d1926e938ff49cada533745927928f12333749e672b073378ff3249bcce320a77f8e7474ce4f17)
(k 7 10 0x7cb0cdea727c20d8653a2e4488f95ac49b9f22dc99a6f198b8b70c737aa65629c9b0ee8cbe4465f7171275196e11e6f54caeae9322e4dc8b98eb71f3433b91727e273658ba3c948fb4decac78c82eaca2a449addf7450932dcba4f878c0529b991913463976cb5d95a841e49b9be3645c3c87726cdf2b7f89ba4b2b21717788b7137b2a671909341a6d8eaf))
(k 7 12 0xc7539526f3248311744d2b9992b31d068ca842aa625c877c8d194ac91a335f20d33a2b2c89a32216838b91728b19b291345ea2af1862dd17858c746485ca4ba42d17648a727cb11864fa8445d8693ab87dcbcc342c9f1864fa17730859be3642e324bc9f42e525d041cdd0b37ac55e144c92c596324a78c795a3217475b9a84106c758abc3a8aa1df234ad19a2b2e9a6d))))
(br 100
(br 150
(k 7 13 0x379271e4f13bca69722c9f0de4562e32d169b1de4d901136913c64abb22e45c42b1c42a45363c425ef191a2c488478a72378c947888948c5ddeab18e23d1332e2e22665c5d1226b3345c47a2e564dac41632b6384ae23331f28ec5cf20f6a11761d4a7ca53677488077a7a2e46ef23a58c5de2b7)
(k 7 10 0x1565ca8445a8a46c5dcacfab1156225631d0ab0fab11631d428b74645d9dd429111755863a8445cc750adc35c22d8efb32ebab1368c70cb2de568b1375d95631d3631d6efb1364ac9b32d625bc5e3b150cb588778cb4daec4d897c45deab25642996b13e877aac45d6e930bb77b2e3af1))
(br 92
(br 150
(br 155
(k 6 10 0x1153c50157895ac258602853c563352a622b2b3d9f2256836188b09acad06c358c9c24de255bbc1272b578a12bcf22bc8b45cb178895ccd131dd22b7)
(br 166
(k 6 9 0xb1405612862c56eaf07b27e223bcd24ac2dc9b6395f17136fb409e46b8ce5b8a12bc45ade5650cb73b82eabd3691)
(k 7 11 0x1de4da5c5babc588b1939362aca177a14509471af4f888ef809e44d9de1769b2892358bc4a39fe4a440c5445d06b1444559133ed5f01095c5d3e4ad62f19a9174ac970ca3ba442b8f6793c56e30d33266458ab1564fa5e2ef1779471f297256b71e250d4725cb730c942e96e0d297106af29c5c1755efb1625ba2d3763)))
(br 134
(k 6 10 0x2bc85a8457c047789795ac4a2a72958ea889112be02a904d6473326f2545c2a63691d3cee0af9a98c7f0eaa99592b4cc918288d261929164e5358bd8c57c2d36f1)
(k 7 12 0xb2abd450c28091110147a867e0ee6157aa416eafa7841cdd1332c5592f4f26a1e74f5babe2a1d5015495d23ccb3bde20deb116e9105ba5ec64d4b757c543f91177bc4a90b7578cb2bd522843c9064bd8c338a618c935babe2b4d9582dcefae90b390eaa90f24dc285174d0b795d76921dea199855cd50b156b757c5426f178a935222efaebc4ee7d)))
(br 150
(k 7 13 0xd72ecaa3ea148ba9e3c4419f656af11e53c891064792f2b4295e910cb6197630d2e0f1478a153b1c20279a9d13639138b88b17942b0e56972ac9c31ca64ade226afb0832ee6ec30fb20d8e5d94c30d2e5da247d88f4189aa3d861fefb2467fb0d772b42841a1430cbb7d90653578f90cb0d28e3c66a5dcad967f1222ed4222d5e4ac959e2af65adc5d9223d8a745c95a2ef11e237add5e3c5969b)
(br 87
(k 7 13 0x41b1c6389a96ec0cad17106c78a9522a45399c45add235d08b841cd65739429373fcc7136ab549291068111941b1c20ca64daae2a4dc9b1e6338f329cade27d27e14c8524429996a99b8a194395ccc54c5e8e3c429d8679996a97f8fb15c631bcf15bc7444a564ae66a78559f66a8588b136ab0fa4cc224a494d199b90195d75398e9bd5226e4de9f1b45c8bcade30d)
(br 101
(k 4 6 0x3c4fb04754f1b1378ea2cdea9)
(br 66
(k 7 10 0x1233f1f66194f1b1de3bd8e8b0aba784195c8f08b41b1e567d18e42e2e22dde0c39f8a98b93f77996e61bd174fc9fa8e18655a2dfeef4493f08f61c6c31c8f619fe3ee468b95c7453e922ac55a2e8a14c51d1753e374912b9f82addeff2252b45d5e7245c538a74ac91bbd8f3f46c54a2de30d)
(k 6 8 0x87534db152a4a1834a2e563e8459a61af108b638446571b2ec41916c73687d22e77c7432a9f0d11b1552e5d8ef45cade2a1))))))))))
(br 134
(br 78
(br 88
(br 138
(br 145
(k 7 10 0xcb0b94689b22d434f2528f9af33136658cb26cd226d7228499b2e9a12a4ac9b35d734f1ae95c5eb2f12aa789174ce3e28c9b20d421451f5063c48d6bccc35d1b1765bbc9b89ba385323d2d1a4853988326c8528e4194720eb23cd47a6a851b09)
(br 148
(k 6 11 0x691f424ebb35cf3969373bccb1427d8c88ccde1f6b25632cbf3bd324b69e8bd6468a661fc8d3be6e2fccb8787f2348ba6e5b470f335e5a1f63244ccb35e1e50cf34cd7eb7)
(k 7 12 0x3c5191aeb7564102a320d4212b4d9966b89b41d665a8793323c9b9de8313b418b799b5c20eb32b0b799a6de3171199d8a6909a3bc4a7a1319958f1466664648797eb751c5ba8f5996bcc51c835088d1a2a1878286d65b9f63208335d376b17f472dc26d17aca8e5bae65af9)))
(br 74
(k 7 10 0xa2c8c4a523558a8c5e1f5513395a9e87a461072b2565dc8d0fa8a8424ea10f329a5cfe2ec975b9172ac974dcb443ea2176ab2a2aea0cfa8e8f319688a0c79d3c2bdf288888d745bbbc978ecce8b190919a62e22ca3a571725693a2f558888cbcc2e6672311926cd317b28b716ea3c5c284cb5bcce3af1)
(br 66
(k 7 11 0x1947d8eafc8791d5057ec127a11b2fafe3a147596460bf5f8eafd5217f1d77c2441893a0e1e558a918c548a98e9271df2388d5448cf39b99685d057e4dd23099a2e3a2671d43df3271170b24623a9198d7eef50d146597e31c88b4506282f356441c242fc5fa0d16b946841ca44197f11116ff106f993cb48e88323abf8591a20d0b4f90211665a3d524cc9ec8c9ec449ec75def1)
(br 58
(br 162
(k 7 10 0x49c93877902bb2dc6468863919459a51e223234652d4da5c6b92d4daac4b6867985f998419de7d0c2b92d85ca2cef34afc5da4e1de611a327102bb8c8ef08e77c643fd16689cc3fda299c9c232d14d8c677aec504faa95fb2c5da8218cc725cbb091bbcc63bd8e619987fa46971fe91aee1225cbb08f418ff48c6365c9da2a1)
(br 170
(k 7 9 0x8b891d05a2a11234b95622d7e690a191a1e2ed275fae47fa3208393c5eb222c20e4e20d2f1788cb42dde64ad27888cb4ce3a0d28f106b912b88a6c99a862ef10d220c95a469b176c722e4ce3aef50868a8477a0d9709)
(k 7 12 0x50c8d0f23e91897958cb284bf43c5fc6c899069779d043bd378d8972ee671911f4ae1e19641cac659073b1de4194265cce3220c29a6c690b75d92ea1142cb91c245f9ae44c84a0d2e212812dc84c65772d1338f85cc6c26d171f799338e89b11935e12832e49f89b99bbc4c89b4584fd029b46612cb918a32e48313377a3c96a6e2ef1)))
(k 7 10 0xd11de41bc445d3e691364787f5f8cb10665a7c8b8b799bbde31d12b46eb24b68e1ae9b23c8c9de838b84d9df478e8ef7f84ba84cb91c244393311e65b464e5d8ef35c9b558a4a2677a6c638c68f4b8a918c39a7c3f952474bb3ccc7370631cd1e438fecb246ef5f86310b49d3284a7c48d118cb1c3f895d74978ca4ed119684bbd0745)))))
(br 92
(br 70
(br 120
(k 6 12 0x35d2b10685a46771236b891a2c5ed43919dde614c9b1374994735c458a6411af7b50e46858b7041a8a8723799dcea24cb71431bd1f3ba5643d372316ea389351c1167eb73bbce4b41)
(k 7 13 0x1972303cedaa1c8ca39e6aabfd0b428f312eff92d043b8ff0ef234592343e2b290979290a4a62a494908ee850d77cc561e7103d8a724ca67554820ed32d147419e653e4687ca44253619e561dc8b8789b2468b7988b31c48686859dd074142851c839ba1ef98aa842fd171e687a2e521dc41a6c5491634afe823fc5fa1f291061cc835fbe64ac1))
(br 124
(k 7 9 0x3bc9b17695c444ad060ea9b96982a0c3c4563e60831ad6751063ac44c1968c11454b4ea61a0afc152930acc9656833ce6e09b418779ec6f5d974419264d849c9c1dcc29b9586f2829998576759684d96e45174539174d941549d61ea1)
(br 76
(k 6 10 0x50429ab2c8511aa92116e77c465a35c3f96f2b1de82970bb77879d65234449f9587f222ef2dc41c2ceef1216778852ab4d908833cd2d888972ec3b986824cc8311141c2c5bbcde2bf)
(k 7 12 0x798ba1e66917653a4277a1675508256973bcf64f974938ef5d9d65a1e64f9a4508bb27ca922ca7aa8732eca91fc5dd4479d16823bc9f969d57e29a9309fade4a4abcc9f0ee20c9f8b88fa4e8b9ec9f9297495893cad0649d9616e5b1266f216833b8939bc8b257174d93d1067726d4e25b177790b49c92acb43147b2ccc20ceef35f9d5e311))))
(br 96
(k 7 10 0x4952d46420d0a1aef192925214d22a4af8d754883b2a16120d739a1f2508355a16528d10a4d8b749c855f9275089193e857888fa174123e47e6f0928649a8e35d6ef1092a83234789b558a91fe8b5fa151b1d0ab3ea3a26e45e1e96a852a0a36b907370d32d92840c6426e828c90f2ee5aab1023485d204939a65abf02ac9d378e94110ad18790624c7b2145d5da868af9)
(br 95
(k 7 12 0x55085247652abcc3b9426590aff1fe859454b4919fe85a14cba083e8bb2abceca9915946902454fb292124264a3c478c7c549e2cb4c865aa454bfd2114246d2747d656591f284938fecba3bc4eb1d24e6590b204451750a5548329cea0ab211ee93cb64a2ec9f3cc3f952992664cdee2eca9799d68b1123e50c6ba8f279284c90250c833cceb1904596a6c51e22204319d54327a289d95450d1e2af9)
(br 93
(k 7 13 0x24f2d24e548a950a8225c5090665bfe329086ba6e65c66124dd4308f9ba84932b31f28655e32cb788a2c8c7b8cb4bc66227504d9971924e4dcb622811969383d9d51d11e25d9647565419563232c8f548ab3c6169904ba6e5a1dc6b88541c9c50a5a8e8a11032da2a6e1e4541bdae4ac714dd144cd2ba28d79da0e32f9)
(k 6 9 0x11d509d4992342829b29c837f9f24649b1369713689aa63aab25a464f1408972acf14c8ab465f2af))))))
(br 96
(br 70
(br 142
(k 6 8 0x13948d0f272f109b918558c9e3330558c8cb26e1e154b0d1de3170a93b8cb1de462a53f49c58ce632c31e62de0216f013b8af32c99a6e932dc4e53f33bfe322dde35d)
(k 7 10 0x49aa449996a3041a8e52a1083186f38ca1e78abc2bd06106a124c20d4658b2c3cd0f6589a98506af2984dd0f7caa49b92987abcee0571cd62cb1e6879e2af4d9f426ea7ca54226a835785490178cd420cf39ba4687ca4ee24a36917290f3499cc4a62f0f3c536b9))
(k 7 13 0x15442cc27d2e50f0af29caa3ebc42bcfa5c91729e1f2910e21e4e779274ad6e16f4f1945b9dc24e549bd86498bc21c776194e4996ef320e6e1871d27c96a66f32ec30d76838c91911ba2af29b2844d85ba85462852649d071787be431c61a2e40a6aaf0aeb0e3acb8c865c8d3513657996419f44d547999478b8852bccb37c75e2b1))
(br 92
(br 77
(k 6 11 0x445011f288a2f6348488a020c280be51145ec61065dc46429710b204b14b89746c8c2648d9492945d6245df30f0af8ba1648c4196246c5c57c2e6a42c4bac622f1)
(br 149
(k 7 11 0x4a4f91f327234b70f64991e298eea92227c83fd63354444dcc62668b98d061fd86f94bcb4469762c52e54c8c8a96212e8d0f2b7949152a5f30f2468b81071757a342be2eb19a8549d45493f512c622f1)
(br 59
(k 7 9 0x8792380877c8c7ccdd43150ef3e5423e60288cb41430143df288aa45d97344e021e7295086f4dc7c976ab26a7c889bbe22979688d2ec908ef4d50246a5c1d61646aa6474f2024dde68590b9989f35e2e1af233cc79c2e9e4c8266ca4d116549d411675a7c2e22f1)
(k 6 10 0x214af4451310aef2423ccf98a9521f294c04bb152f389a8445542558852852e54c8c5d84bc9cff48e0225288c062610a5daaddf2d24685a6a8885dc45def1))))
(br 120
(br 142
(k 7 12 0x63cfc9c897a2a2d1b2bc32c50996bb31e7e35d474dc978d8f320d5e25caf4dd4e47d2b4ec5398e5bcfc5095e6596f3745d74214af15257d1cb7a9857cd6c71712e1df1f284cb5d863c667e32d11142978d82a63e2dddf611de8918f1926d1733)
(k 7 14 0x137174444b90b48d335d91643a8454a14cb236859e68babc5b8b7a38850ce4d5171f2be1653c6b9065d8e64d8bb26d97330852a4e665936a71e64294265a2e4649d2309799a4e25e46a788d140ef998f3a7d1559919191de5ba329bd662e5253b47e1621d0b88911246ef2dd8e3cc9bc2c41c5d5e6918e48d7642996578f32a220e6b2b041cacf3579765315e5da6e227d))
(br 84
(k 6 10 0x2254f4ac4d68aac8d723e3a850ca95abccb1960d74791685558a8b2d1b230ca4d92b4299618d173cd5f0f11d4b8ef55879c6c5155d8ea2e3e50d3330c4bbcd5e4759719)
(br 66
(k 6 9 0x42cef15544ce42ecf3a7a565651d4ae72a112b2ed4246c8b4bc8c2267293c3c558694b87d25e6a45c3ea844388f61a5cff2d)
(k 7 11 0x4dd23a78b795a32a108e9e7370a6619df23106799871950b1c0a722d365bcb4d29729e959569684da2ca745e1e3cc9990661d448ece632af0ab34996246534ac43cf34751661c65425d81df234b4a64d84b5065319c8f8c9a52e0fe469372d0f34dc3c999066195979c655e61)))))))
(br 100
(br 124
(br 104
(k 7 11 0xab2fcaf1565f95e23c832ecbf9398c5f9fc87a5e4464e9b15317e3b90737968afa893749497a4f6da29542fc7723c9b1f626e3e89b1d763ecd72fc8326d561fc7718e9ba0c518ba9b57a441357e2928f20cbb03f99692bf938950f230d25371d)
(br 125
(k 6 9 0x17293137559725fd0c579515c97e8d23e23e771910f43933638b92fe8e8ba6c28428502a398ca3a4e56226a188155a84939b8b913dafa8414d2a5c8ee445494dd1e66b7)
(br 139
(k 6 9 0x42e6e8326e24c8312641893a8cad720e649cdd6e8f15e5584ae4e935c849cad6ed724aa492f2a72da78632bca4adc3191eb995a3e9b)
(br 69
(k 6 9 0x26ca4a6ebf0f30a72da78d726e661fd0b9bae44181ec5350ae5ae2dc87a9e8fae5376b1564dd7250d0f1734f47d360be5ca857e630a19b9362857e18c7f29e4ce3e9b5c92f4cd2b4dd6e8f)
(k 7 10 0x10b5c9764ad6e8f2564658e8316e8c937859dc899724092a47d473baa69b0b747906524a2a92a6c4d361373badca6a5a9b5c9841545c8ab695091f4ae2208157d144d8ee6928e93a3e9bae64212b5ba54479366317e5b976226b7579dc89b1d22444419365fa044dcaa5c8552e4621a53790a84a6173331728313741ced1f0ee4650647d36af11e23e97abcab4d8635fc44c325)))))
(br 104
(br 133
(k 6 9 0xbb2929bafcaf106478478aea0cef3744d760ef1325ea1a261747b18e6e835782866ea4a2ca4a6ea32769b855a1a0d7ef7)
(k 7 11 0x2fca9a868b8ab91a3a9b1375595e4dd620aa5597f4788855d1c57cde3a8ba3203b97693470f658c4458c8c1e47b8f8558f677a3c748e95e2548358c5d36fb196418cb20e5235c94b2c835897e27c2aaec48ca32f8d74aa264a463418631165565ac64e197530a132c922a8509975348aec5086165ac43d9533b906af48e32f7))
(br 139
(k 6 9 0xa32dd2ad72569b0839bc2c24c835c8935b8952c44aadd96f717223d622bc29ae51a20498a54af106a49024aac4638534aae536284cb10232d1b232a68ea4d6efb)
(br 99
(k 7 11 0x8f5bcac50d062dd1e20c5ba3d32f704ee8eb73b89b578154feb11068d5082e48395d0c29e951dd6e57c24ab72e4f7474dcce220af2ecab50d0c44d1e284774aadc88a3e9b8e88323c50aac47aec22cfeb9091204ee4797223a3faad42b71575d88d5c881222a49dd6e8fa6e46fb)
(br 144
(k 7 10 0x254772fc286b72e5169b05ba2d362662e69ea1a2d7f0b0974d84da5d7643d335b90b24e2352e9b0a1c3d96b745bcc5f885d3c79d74ab10f65adc85865d4d43aeafd16f70bf8785548d1db388d48d1d9b943465ee1dc8f26c156ca19655206a64ad3388a461267bcac9b8ea556efb)
(k 6 12 0x1252541ed2e29b275888b5bbcc095aeac449996b745bdc4191e5c84dae4476ae8caec49a464c4498f747889310fea1aa60fea129a462852747126f78eadd2afb))))))
(br 88
(br 104
(br 80
(k 7 11 0x91bdcfb1374189b20df7471f64a5debb0851f677a05763dcf96b95426cef9183a955f3450d7859130a6831890b4083d997293dc49cef518534dbe68e20c87bdca1bec7dbbe22594fb0ce51bbe467d2464dc4d9de617c8a3a469b3bdf71d2461763bdaf371066bc5d23a688342cef88848e6f0b3be3b09)
(br 125
(k 6 9 0x474419174da332d0a647a5b230be1fce24189ec8ddf112522fc833f91154894aec8377a14476262eca645d360a19bcff37222f745d06af14388a460ff4311e438feef8e843d1d235f906cb)
(k 7 11 0x1110ca969f4858cb88cc51d0ca1949bcb4fa4463af910940a4642cf9579971909b20d5e96885919433be2220d1911e4d9072d7c92384a5c35cef21e6ba6cb626c6ba6e831ae968d78cbe55eab0654b4f7a187bc9c7bc2d060caaaa0dde3e50b0e641df493a563de7699c44b61438892d91bdc88a46ef176445070b4289bc8c1074388bdd96bf)))
(br 139
(br 125
(k 6 9 0x2dc5b21423cea1d56ea108b5bb2c16d36659cc4da0c4f95155676958812565a1365bcb4aacf62210648a6c479a4a132e9a2548f28450bbc2d9429b136b732e5323)
(k 7 12 0x8312a4195ed706328dde205ae41883858d720df2a104d996959aea15b8519072b7b851cac95a0c5bb5c95a6df32d2562a6634d9ae65c3c9592b4692b7bc8c2a63e11ea943dae1466520c8f94dde35c6ba3b1f4d88f26ca92228ebbc49c9b41c3e56f1))
(br 119
(br 125
(k 7 11 0x1472dc9988f89906a116ecb2d6a3929428bb20d42f92860c64aa1420caba18f6a113e3fb2e8e18c99b2d6f1d23a8f84b9426320e57110c74dd1e3c4652aca3a6c23e569e96e22524ab20d0a11e835085fd1d3711e45add9723)
(k 7 11 0x1233c519111419960aad0e22835f88ca6f2b50c8cbe42fe869bc2d175d1961467d50897a6e6ba8616226a17c897bc52388d3c136d7475427cccc35d4d4bd375088f94795bc454cde3a13d978a395bc62309))
(br 124
(k 7 10 0x8ca0c8f119478835f919233372329ba3c5091943e3e9b10625b438891d50afd175d0d715645a6e5a2bc35cfaa18c87996c45a857f4f1ae16f1d20cd75086bd0cb723e9b9689b2bc79976a1256d78cccc2871d9b90f31c87cded60a67d245024cc25e870f8891d14289c3d6e1fc532dcbf0c62996e9b25aa49728517614d3643cbb5ba868efb)
(br 99
(k 7 10 0x20c4791941bdc234a1479372568d46507090a64190a2ed2b5c841cad1e20d2b2ed420b75d94c57943190a623d4248d072b94850d1c5091e29aeca1a0c509722ec534a87f41cae222a45ba84548535ba563afb)
(k 7 10 0x94a2291a2d4f4cc25d162845c92af12fe9e17ea999bcc8c952285194a420e32f348d162a4f3a7bdc5f9238c85799719123478d765bc45d89b2468f22c7f65afd530912a13650d7695a385794231a556e1ee8110a2ed424fd1c57942b79483faa418c5320d0e20c50e8e534b8a118d6e958884751ea908ea5ca625d1e2eca15ba5646fb))))))
(br 104
(br 124
(k 7 12 0x3ed19049a6c49bbe3aab0ab2a93624493204972adde44d2b47c8fdad3b0aa48a0420d22938c82068a8309147488d16869b1462768e9de86d712f40927a3c4e1e1dca3a6c8fc64a3a3e51c9395848a049399bbdf6bb11b4aea6858d74ad1d50a3e47c318e64ed067728502286779dc4d946a1a39274ac3bc833e8a2aec43e8a832a8a115618cef379e63b4325a3c8ca50a8e22bf)
(br 136
(k 7 11 0x2870f286fb11d5095628e4f81749991bbe3aab0a18e93ea97db1c91a162174321ecb7b9274adde0e69f26ca398e4faa4319268fbbdf6bb05da564fc8d5240848d521c4cba1c7448d529f7d943071a19529f7b84f9f74307b9f53e8ec8dde14620c7fa1bdc476465551da1bbe16bf)
(br 142
(k 7 9 0x14265926fb246285f6ab123848ef43d0b788a91424c597430a132e8e19d7555d26ef7daec284cba3a46286161c4a3d2451e86cb196ef7dafc8f94348d96858af28e47e464986525d96a918e0cf4724d761dc9355bbdf699)
(k 6 9 0x54c8c2ecef91bed0b0f13ed5e3dc43e32fb42c429963ed26ef5d87b8fe77d1c77a17235f81434755bec285ee284917d90f1df0b78aeca995327dee50c50bbdf63c45d9aea185afd0329))))
(br 124
(br 95
(k 5 8 0x752648d1ae799bc2ecea2ed3246d1c95a1e96adc3a9e62ecf331a842ec63a19e711)
(br 125
(k 6 11 0xbb88cb4a123446d844b8444f641d1d3e107475d811c67a3bbd265b99487850ca4469433311a3acb68e9b22e18d2e25c9fa385313e14d2e6320e2225a46d4455d473392eef4983392246a4d6f2b)
(k 7 11 0x163107474acf316e22cef49b5c35cf3378a711a83a3a223bc939ded7498d75b8cc13677a4cb7228ea9504f977434ae221226ba344acd73bd265d86114d367550cb44d88a468830ca3f91a5b9dd324b4a12354e10b41cdc41cae2f0f)))
(br 136
(k 7 11 0xf7242f34b431de6a109b4594e95a2f0f10f4593e2549f9589b8b9def122e16e959598e24c592edde0ca95d0c1ecca24e56ef4fbec3b8ca9689f45d2b87895adc3d97641b1c3fa7c968caef7d83cce29f3bd7e25c5bc5c95a7c95a86ef78a6429d0f3c4bf3ee4243cf109fa7936fb8b85492a4f65e1fca94fbc448c5496e50d952a4fbee5625629e7af1216bf25a9187b48c3396e9395bedde75)
(k 7 11 0xfb3c4a92547bc8451d2b7db1c27cbb0933f92b2b7dbbc95846c8cf184877c8d0f7b822cd265c8c555165493e4aa4df7173cc91a2e77c2c17e50bbe164b48ba430f1debf285ee43c54d6f1725450b1c498fe9f14724d7648c934fbbdf63ec7dc5c26d2b7db1c3ed22ef1234ddee116cb8790f31c9f256ef7dc851b29))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [103, 117] [105] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
