import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H1`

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

def rootR114 : Nat := 0x40802000000000000000000000000
def rootB114 : Nat := 0x200000000000000000000000003f0a0000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val ∈ ([107, 97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val = 217 ∨ x.val ∈ ([103, 101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 96
(br 115
(br 93
(br 127
(br 86
(k 6 9 0x1fb1b266a6c440ce8b998a93bc4698d462548d98cbd3fc541fe2a9a822ca399c5511779fb292360ff378aa3f05)
(br 68
(k 6 9 0x978b982cd48aa224ae0a9093f97bbc4b8953fac418e6a0c7314051a1fc8aa226777a8c4594e2c4fe19d46a9)
(k 7 11 0x4cc0440532f514e29f292654611b2912ebd25288a66020bd5293321132a37a9f43f52e3f4f925282cc491a6701328fd29a7f1cc909fb2f2923bcfd539ec264a94a5fb1b262446927c8909fb6194ade5652458a3a88aa49592d548a6cb56ef922280a65ea95236a788fc14ca254931217ea5e56b9)))
(br 92
(k 7 10 0x48e4a7f27a51a431f09e778a3484fe28c51d1c1f4ad51ca632fb14a204999491f7c84c94b211024cca63611f51a049923e8b92128eca3e67aa58cbf44b8a38c91d27b192f83aa6aa377c0c47d2a1f31f24d234c91f133190ee3d8fe4bd071752c044288911f7e9de95518a09752b4648fa5b011de12a7720dfa49c9ccad1b3fcf54a1de3fc5d1b4a44a92644c7d5b05)
(br 120
(k 6 9 0xad28c56ac48c91756be42a4b129499978b12944d49aa2546225628d8bc044c51b3bd1246cef56c14568ad224be1533d2c4de13551c65df03)
(br 141
(k 6 9 0xa92dd192c49a96f21094c667e1471997bec368b746547031394488d1fd5a224ad8cc144a64a4a55a2567a133217a8ad4c4264e7199783d5332124282c4488a0b190fa569114aca63efd)
(br 148
(k 7 11 0xa713216301548810bd8ca654e6508d2f6022c4a728df64649ec0d024648cc0c51c14539235886d51c04ca890a38c925147197d87ecf477a8e0611a43aa446a8e027d20298a7a1faef40ec245c8abed01414a7bf48aa0aefa590141495bf63e20b2f20282d0c1846d41880c8cfeb758a548b84fc40bbd4715147197d88110e469028ba234f7e89e96251cfcef819392260aad)
(k 7 10 0xa92022f5ea404fa9911f3ed32a703fd0df22c4f980a0a1f2b13d622950da3e8ef4aa0a4445ec8e022a4a70fea37d8264a38cc0c47d32234992b2955881fd62a929d7b0111280a7228cad8cc14cb3709592a3245d5a24b1708f9f4ada9c65fa4c49cc943fcf4476731524251c65f6464226325f27a589bc28e3288bbe0681))))))
(br 88
(br 141
(k 7 10 0x7fa0a292971fe829fc9395273959034167a951fe40d053ee7a4a4bd22b033ee628926a40d0e478fb414a1bc4fe40d0520a78d0d46ad0789fe1e4c5fe8887f15b490a325cba5697a899a9492656e43c78cb421e834baf552f5)
(br 125
(k 6 10 0x8bc04ad22a80cdc56ca44548bc051e732262aea98a8a3c045aa432993a5c1de3f9948f809ea2031345c3f9df2111b154492920b391df1556a8c378a377856c5494c945e8a346c051f03)
(br 149
(k 7 9 0x1f24947aa53117fa4e7f095829ea7fa5c254ad9493d27a972521fd1ead7c8931fc4b953457a83faa456ca5fe27af5126253593fab5e30f12921ef110f3be527fcc5123fc1b56e77ca49711e734a8871228f06b478f14a4ff4999d5b03)
(br 157
(k 6 10 0x8aa8d03202819de43d03379030959693349d0f40d1b015bca40fe51ab5f215a5ec3dea81032c3c974190f7a90343c25ca32dc041df3d87bd51228d5af1)
(k 7 11 0x15a7aa027fccc1df1591a26a31fe2d48d0554896b274793122b3d1464391f0177c0c1eb4d0894991f3d20a4fcb394ab61e20a80a34b7105449157a86d1dc47c8e02ef51898a0292a34226528aa4a48d2980bbe064148fc04949021ea8978bbc1dcef44bfc80a267fa5c254651de892b6527f8891dead78c3c252ef56894bbe7a20aff11256ca6621e30f3be023c45b9df2992c0cb74b)))))
(br 128
(br 125
(k 6 8 0x44c2dca9294fe4a452a3cb94bc9c1fd724794d4548ac15fe415de45c8f1295491aff1324162a2962eefa5a8c778539e47ca529514a5ac4c52a8d1f03)
(br 165
(br 69
(k 6 9 0x3bc733c42252e174ff4cad47f91e4688f7e9292249aa524d5052e9fe6b77a8c7787d788fd47a947f92f8ba3e1f4892ce1e43c3b9a244bfe26a9)
(k 7 11 0xb3878b3294a7818b52e4a74b90f13c44a34fd0655c8653b91253bbd467b21e255660b94a606a921eb3498ff2e52e2e4951298f92977895245fe7724c778ef8291f43cff10eef46a25460faa921eef3f4449df051e25ca9421e77ca4ff44af54e5b02351ea529c3f572b38788d252fd1325388f52bbe0613547a344a61efd29a29b2323652829054a5234cbbd466b))
(br 157
(k 7 11 0x53947031032d4b74c8bd549035390f518b712a4b92f2dd16a921e81a9c2366a40e4643d035ba8ccb2908d54935113051128d51843d17a6975230d6b74c897a2ca326643cd6414fe8326a7d52bc440d5240d4e40d461272ea5ca382851a44951234aaa5f214649cfe5d1de3fc8c3fadd3228c278f67f0fe51a543fa5d4ab9)
(br 69
(k 7 12 0x4a4879de7f8ff4456a47c955ba643e5359e8f14a4468eaff2f65ea91398aa42535e2534bd3f49547a948f9de9491e4d49ac3de21352362a6b7fa8c5480f92ea227f9baa4ca4cc54946529fca6c3de22d4bd23e8d4d45e8673b90f68912a97f8a52225864e9aad51f1311177a52295e22d4a32951f03)
(k 6 7 0x2945b94b33226234f11df1599a8c222a37785a91aa51fa4688d9aa8d1f0307f938f18792743e2626ab93c426f1177d6e067b)))))
(br 83
(br 141
(br 126
(k 6 9 0x51aa448656265ea8c9cc3d5199091982890d35354448cc16571f02ea5d4a21c4bc85333d04c9027d8c95a2545c87f903614acac255024ccf41f4ea5ec64e729)
(k 7 13 0x4f494bec266228e83fa54a394bfc0ea717fa3e0de2ed64a59ec1494a7a1744a5023a95aa37f8a31ff1317244cf6060ea4097a897a8b91723a97a8982cd44552947d2b0ea5ecc5fe7d8992629e9d5e23c43c63a810ff8ea64bd133117aaa4828ff40d05959030995cc167a12a454baff2529ec0c39a3f05688997aadc9ea52445ea27f297d93f81915085224999fcf4a995a5ec7e0b19))
(br 129
(br 158
(k 6 8 0x47ae48910f9d9f7190a596e1ea905b9f85b4ed2b87adc4ed174657245c2dce73f43e52fd1354151e1194cc1572415e22770f26a40c4e52ef)
(k 7 10 0x1254d4ef465466b2ae232f9232755196e5b1058c8bd7796e1468f9b868adca914b51a66ef7fc544a8ff519051a2a31a2955b8449b47d2f451a0aad9a92512a82cadfa1f644cfc95c3e3212a479ac7d947959cc898d6194511ae967da8c0fa754892a232bd4496ddf29))
(br 135
(k 7 9 0x1fa265de3bcf63fc52bc43a97b292dd2c3d83dcf5f2465fa2b43be633d2a29ebf48f8972a67af95c9352dcf905b96e9efd94cec9e9524a62a22a415359edec4ca0a8978882ae478c5423cb97c9fa1f5e33d17a7eca52f2b)
(k 7 10 0x3fcef1fb3b12a3bc204791451e5bbfcd72b090be488a52fd1fb0520aff95894c65f623f05152ff082ca63efda5a5c3bcf67ca663fc779290893abbe0b13a58fd22e4fe3ef925e8b9352de3f059d88ba3a82d1447553370b79b9ff1507d2b6c21fb3f073224ea2b502efa5ca5f6a3))))
(br 138
(br 63
(br 86
(k 6 12 0xff46c3bde287047cdcf17ccf41ea812948d4595b1ae4626ef921ef19da363e4a5235f6a31f611b4d7f94d21c1769a439e48796df3131463ed2b94937478fb7f92b0a5abc4de23c63705)
(k 7 10 0x9a8f11b8c9f4908ff3c62682b44585f2950ef3e87cbc51b9e83e913570d17fc6e264a4ff1ff1b4aaa4478fb3bd121e27f8ff89a2c78cec7ac6c4fec22cbecfa1ea7fa2c7ac8c829f3134ec9bbec7da0a7ac6d2aa3))
(br 73
(k 7 11 0x46ab446a8c1f49551895549132268cbe4fb4155b2926651892d2c44846a2d5b130895488b2a48d4155b2b87bc42cd1228c4d51394a2d5a0f551a556e05d2351256d2ca313345a5455cea4a88b6895b133ed52ff)
(k 7 10 0x3bc8d1fe78a5c19d0e2351e4148caf516ad12e23689bfd161023fcea3fd7a8b9989725e8b87aa43fd05899034a5058c8aaa327895a8112d3c63a949d55206b47c0c8ca27052361ac6389bfcfb47d1a1f4ad103291e281c450506bad843cc6967da35dea3)))
(br 73
(k 7 11 0x256fd4145694628cad2a61e445197e84aadca32b5f2812324d51d9595b22e3b95b4b12f2b7c8f912f2b82ae412ab7459461525ca5e96ff1fe829331e2a389889bfc8f819034145c92a4155b0f47c7c9fa2dcad81c942b5f247878a2446ab61e234a911aad7fc4e961f4b92544bacc449723e4fd4aaa441433bf4a920af187855d5f8299e06ad9584aaa481ab48ba7e81a8df729)
(k 5 6 0x5ec6c518a39ba37110a9458a946d2e52c45c6d46ff2864c87f2368b568b94b87325d4705)))))))
(br 125
(br 133
(br 99
(br 71
(k 6 10 0xad0d6a514a56ac43e5055687ca0a6f2054e4146b529392252d1134958a142b5f25292d58bd4294ea1e54e4492320562bd)
(k 7 11 0x6b0bd779cc2650a7a9192257a65232354b1449ea1e539464f94150a6f0a72f4ba4084299d4a15ca7069aca465299dde2534b7f881102ad1eaa512934ad4fe9b053429ea2c40a6a52c4df43878a5cb458d24f50b19697a2c5eb43292808f58e8b19289544c44ac65a14996a2643577fa5c2f64e12d7c9766e3d4912048517a89299212428503ad2e6e255ff2d1eef515a3dc7944af6869f))
(br 93
(br 94
(k 5 8 0x4188353881232d54bcbc41bbc14b3e9130196a42ff102234909e55a485628f)
(br 122
(k 5 9 0x13723cff1394c94a4b40ff6752e5aff7ca5437bdcb1)
(k 7 11 0x8323244972971124dbfc4a93626d1aef14a5883456e99295064b901344ad2c51e23cd5242ff4d9a43fe5a08f5a6727ccb4da254588b12652a50d3782cb4fe2947fa647794b7fa5f2d9085f3fc6f0de7f8b1254fe6320a0de4bae64220ab93fcac8c8b99088f0feb982bbeae850b92b4de7f84aa5a8aa3e2e12a9683ca6529a4dbc2c51e255056a86f1e5055cd5e5693)))
(br 123
(k 7 11 0xf55395724294d0d266f15258972434d52f5294d94e4f29e878f5979363d54e630852f4ce434d52f54eef085938bd24e969b88517293132f5252bd299054945ec65210de498ad2257b29a18449bc232b9828568db612929194a4c86a14f523294af65e9f)
(br 135
(k 7 11 0x3d54a56a3c9b17a174794850a1ab193d4bda5a9c3ca4c25552588850ba2b4f537a5437a254e204ff102a7913294d880a52a1aa494c5d265b11e24c6ac546aaa4f2286a924c4b5f2f51f2854a915216423d4814a42532595bfc499ea8f589fc4096a5c8565ab19173212e8931febd0ba44aa4409aaa514ab93c8a92e489214f54a9014a42f64a7aa04ff17a7aa3d6297)
(k 7 12 0x2332f418b9498bd44a7c2b4de17b2f53858a1458a4c405623e55abd47856a4c90a148095abd4f949121428a3c057a8f0e6549723789e1948931cbc3292a5c8bd44a7d2e2dc4153658cb42e4f22e65626d3e930abae60a4f4b14349ea1a5cc16722ae92a926aa5432ab44165ab97c89721a5121b0590a14ff27)))))
(br 123
(br 130
(br 73
(k 6 9 0x1294751907740cde4fc9c399aa5c850d2b29354b93785cd0ca34fc8c9491256a322351986889344716a86895a713f44fc65732f)
(k 7 11 0xc7262d50ef538feb923a17321ac84e61ab106956642ad2e4de31c949279cc344190ab95287f4fc574b651a7c2b6726a93eef91cec869a29892946c91b5536244b593929273237791b8cc0c539de2244f92246ca55a48491a429911a48ca427d223bca1a369faca26020e29b080c6d3e891324287344a9e32bd))
(br 142
(br 122
(k 6 9 0x789bebe46d3e57e1e9b0f29c897a8c8d9fc2797b31c3de2a91318dbf4918a7434538a33a9394cbc65f19)
(br 140
(k 6 9 0xc74c44c97b2f21e27e464a4b99792f5e96c2144e52fb2a4ca240c49ae449a06f13a89340e522044d93e97ca57a71)
(k 7 12 0x85294992a44ca6c498b1207294d9394a442aa49c95240e529b869c49e8ee43d364e49daa49912729869f44c952819390b1a494f38ca4a4a4299282a93b86a9e48d98c24e429912681ca536951e21527518e624a45454654bc44688daf8d554cc45496a1ed1b0d9d8d51d4b51263998e8da485494e6f1469f818a92d57a8903aaa49f49810fa09c55293a78991529340d12b9)))
(k 7 10 0x3a97afd43c9d8499dc93a26930d1394944dd343f93677cf4bd80851d247d2342251b4d0c74fcfe28d3f3b2f62b230a92d68e37913456460f70d22b231154d877c34eea59d89f454a08fd28d1b0d1530f4990d1bc4951a9e96b28e1a9f13651bbe0609b5ac057b29)))
(br 93
(br 127
(br 94
(k 5 7 0x3bd5b2915a778a7549054dcc48d87d2244d9b65b012ae8d92f21)
(br 122
(k 4 7 0xa9236b10c68b8955b8474f232a8d531516351)
(k 7 12 0x4750d11b1548482844937398e89b9089b1372120a319de7f8ad5c959512dc4a97280ce62e415214550d9f92b21b3fa48d12b48294d4162b3faba4c8293245c28e2f15404405336d5484da5529137015b82e69aa52644be030509b2b6961468d2969526cb72977842994252a346952589c49488d548934c9f454932b908ba3546588d52c55228cc6890974286511a58a249b2da56a32d)))
(br 130
(br 94
(k 5 8 0x9911b012621198ea8a989bd4e891364986f2351ead)
(k 7 11 0x1395bcdc37a464656e8f2325bb54b916f4787f2568f938fd15a8d2de5e3444da54ad2e67e202452024a95b2111248d1d4ab54b9aba4c8b93708da88b97e96f174788bad6a19fc8d1f28aa529b9f880a345cbf4809a2b797853a241bc479a55a5cd645ca9423cf24cadddf2d07ec5c4d91a3796f374791926c28d1e8d9f886a6c9fa6ea313737a3ddf03))
(br 124
(k 7 11 0xa38c95789842d7e4e4b4f58b9fc476068c9398986d162a68e3575145ec864e40c49e4a8ccb458af416f5f92a86f58ba3c95a2e3d452c04ad9e8f5405621ea3d51f174a8f5404ad286aba54808b74a95a8f25ab990d3c2f525898b90a74acf49697b250a3c951ef58b8204caa3137211293c55a7f8a84294b2d252ad12147af6333f)
(br 142
(br 151
(k 6 9 0x2a46aa9486ac4aba42851195c87734519b68fd486563f44cc66ae930895c9a24a6332d0fa4c5123f632bd)
(k 7 11 0xee44d0a7ad1c969eb17044972751493ba07292647e962bda38791628d0f2b78ba3c2e44aa6cb1498b92350a3c5ea2547aac45187158a3417ab14990217ab1919035b9e51e04dc862a819e44dd03449373c5eab137d7c264a59092d24d36173211325ba550a10a892ae4b63695236f55884990246a8c4a9ea4e52938ac42c51a344953cadd1e14a54cf42e54b2110d448a97aac4df4f))
(br 139
(k 7 16 0x3c4b91dc3c88d519628f14629a79908ad43501589fc44a325c83fbc43faa4a34687f0ef544fd689726924d3223c51c8daa2428f24e24b59a89fd624648cae54a099328991468d78bbc1329542895589fc1a53258a3d6f2d1195188c91aa311afd47c0c0ff3da08f15285ba3c86a3690925789fd62f513624ca79782650252a0c9b7792115a792c51ebd)
(k 7 9 0x8aa02a50b7a7a7ea32024f4a38c9130fea38ad7c3fa64bd24e8c91525a5ec64f240c49d6f0d4aa262075f1274f0fa8692d8ccfd47290777e8a911b01202fd8989ca52b749c96a921de52fd868bd13d4b4bdab96cfd28e332f))))))
(br 128
(br 94
(k 7 11 0x224a909347a7c90a9c45d1eb113e53c6c4d926264a94649b1947f8ff33a254f0f1f29188f89839a3d63030ca29cb14792f11f2746e0a46449d13056a887aa490a6dfe9706b4d92e1fa97528831226b22635a253e0ff3ea5c3e88b97506991fe89538ef0ff44a9ca3a5d62c7)
(br 129
(k 7 11 0x4e5dea31225196b3d0fd12e49c3cf227e2621ea52dd2a23d3743cef51ca45387ed349ea9a7e9d4a389528d268d9493d3f447d354a16a5b94a8f1129f0aea36a85bd345b91a8f58c5c24c5396291254de2546d127b596e910b9a3a6ea34f82ddab3d4b61e21e295224d21e489467d27a4d9b51ef9)
(br 73
(k 7 10 0x6acbc4145bd34eeff25e7f894bf454bc48d8b80777ec65ab2f24289bfd2f4b20a5893e8b8f120ab913ed54b87c86d82a9ca922eb139c9c8c953949fe2a494a5b537c9150a53388d51d2ca921a4c69af117228cb178cee2f0f)
(br 150
(k 7 10 0x12a26972348891dd334d25e05729c5892a7fb3c6e8677ca44dcff5198e52cb131e4e277431365bd361ef91fe3fcef1fe5c89cbfcdb57518a71fc3f94eff26c20cb9264feb78d87316e529fc5885c9fd4a6993829e7f91c9c91bbd8f05)
(k 7 9 0xa3c6c3f89f8d8a56388ad3cef51c8c518a33a8a5a8cd72f03fa5c94a9a7951923638a51366d1f48d8dbfc4e6461e452c664ef91aa21921414d21f2828d59793f274b83b9fc6acbc978772246b4fd2d462c45ca9422546d51464dbe61f3b)))))
(br 88
(br 148
(k 7 12 0x21e81c7431d055e90f40e3a18e779525a93429e4e779b425d36549debd9ea246388da4f1da488ea249b1fe772873d9682dc3d261bc2dd6a8f16e92c3cef81a549389731ca31a67654434c9e5a4fc16d2a36c3c39c9d262d4152712261f1d81c341dc7f5190f0ff4349e5a29d0f0792351ec75e90f4988f43c87c9c3791f5f3be06ad)
(br 138
(k 7 11 0x7898e26cb78da1ef51126387aa0e361065395af578c5c568ad5e89b2ddeaff23646e3a3d487a371721ebd7f8f578aa431d7a46847a36797a8abc6cc74a84a8ef23512750ef31d12bd7fd247fa420ff16f1796c6cfe12677a24494ef8b9fead51889254ad234ef63ce45250a819fe21e4b9462865d3fcdc9697aff11ec77a89111ec721e205469b276968f1498797a9fd5af9)
(br 163
(k 6 9 0x11b4342d5312967240dea1eb0d495e31708f818f5225e22d44ed03869c48da0663a54214fe4793d4353216c8511f0331a26731d1ea1e27f28cc724f13928953d63af9)
(k 7 10 0x14d07f5496d391462de1e6391b3fbd448ca524d5a2f52324d122ddeb211325484d9e478a64539e2a97a9390fe6396a992a52a2a47922ea1ad454bc5131d10d44896c8c56a949323686ade730512743c47c0e6e1227306347b1c81a1e9b21e8b9fd5a40c23e3a96c3deaf9))))
(br 138
(br 63
(br 130
(k 6 8 0x2148d0ba1748d51a247c8ff31e629511952b441269514a858eae41a6a22bf577c89fca452ae43791a2db1e76ad)
(br 81
(k 6 8 0xf913f45e769b2ae2c8a54d9dc2b47db083e9e4b29314d3ca2e1643a9e63a0faff08148e6e50dfe79195f2f5)
(k 7 10 0x94c3c8bb1c7fa2e94c6c63a3645cc7529f2f511b3c9176a8a9144f111b7a9e63a14a7d21e63bd43c4c79dab445c7d4750a7aa55f33d272948d12a47fa9c8da7daa2a49f43c52972c78e8a927cb92544654a7d0b6ad7cc4c568a72e63a2327aa9cb91ea2e4c79da323cab5f2092349449dc643e95a5c9e54b21)))
(br 83
(k 7 12 0xc728c1e294c3cf2355462f64317112498f55285c9132d6a9215ebfc13140a6d2a17a43d53314f512152895c88921e409e4b7146a97ac7424e819aa9122f0f09f9db1e7a464a989863a771926cb79083fcb67d1fe819ea6551be48e863ce4f99e8d5051b56625d242bd4483ca6cef568ef2b5723bc5697b3f14663d7e3305)
(k 7 10 0x1214b846a32bd63a7c31d1a4fab44ba1ea90ef4665a409031a51a2068d8e85d1f478a32970fa790699691981994818d28d6a877b5477c8cff82a8c27e423fc90a7ca94b8b90b6d513e91818ff44c2d9ac1067d528ff225522a5727909b5ba561e3e5294142252e35487c74f2a90ff4a8fab711223c9f5694b4aa354693)))
(br 83
(br 148
(k 7 10 0x21ef91121133d4ab549e887bbd12244898c9d42b6867e89f8ca948b8ff4b88ca8e7e105379ce4e1127925c4a96c7895215aa92de96a387a4c5693f8c8399254f53e797e8fd0957e8b69f21a44c3e3a4f51328d0f7c8ef0a59fbf60b030fa0e6992042d9f489a0a3c9c6324149f1cc0de73479e55a0670511ba2a423fe1e474ff639e512bd)
(br 124
(k 7 9 0x2261eb6f8ba32c740c5e96e45cfe1cc56b1d3e0ba4a9fc3cb1c9087963af6bf270a49fca98992d2f5030a354bd62e414bd40c81c5e333f0caa191da69aa4b55a1ab3b1462f6c631e423c4b7438c8a92ddeb0f)
(k 7 12 0x10d46449919819ea2363d58e795293146454a72224858c96daa24f21073908b64852563c657b1714a12e5d4292125f193e89924c878b7034a89924e87a4d031193caf51210f3ca6cb7236878409f47578aa5eb1d15a8693f49d03448890d5ab8991179fabe9b3bd8e8524e931df039c8ef57c869aa2158e8d96e3305)))
(k 7 12 0x1527ed2c3c92a1aa8913eb94b8ad0f2b90de9539c9c5295a5489faa4b61f4b9224f21365696e2dd525b4ac3c45c1129f3c92b5f4fcb61125ca7d220e25c9e49515a4a973057e8449e45ba561f03054c342b4d14695317466c2474f12a61e11e8ba7e87d86063fd0f11d5496e2e5fa1f6327911944972388713ea5c17d134492544d5a4a88ea2e9f23c8695aff38a3696a3))))))))
(br 120
(br 123
(br 157
(br 77
(k 7 11 0x1571378e9374060a435033e480c145aa664564b11a79bc1de3621a80c148ab1ebe4c5252230d9f9fc222ad11ab5298d54043696b6f8da7c4761a9882ec46921bcc79ba030f098a7b238290d253253d486929569843d5621599ba9279569ee22ef)
(br 86
(k 5 8 0x498934f9fc92a34a4aa44fbbc1ec4f96cfe24c93a7e4af912624cfe15f43e4731469df05)
(br 84
(k 6 11 0x13e491ea0ea26912631624f4bc3c88863879694f9fca311da58679988d24e1e27cfe48d0f519ac498f51f48d418444be3bcbd46bb)
(k 7 12 0x1ea809de892e43d532222694a4fa5c89a91a5b44a5c24e027487f3bdea40436aec971014351a9344ac41f4b94b8a6a1a3ec04e920a86a3ab93b8ef106388ff1d7a90d2347f0fe87a5da2a51ea2350d688e9222f55a88dc34f91271d5ca7c26e894f89ba02898784753e3d48ea261f353888790f1966a6b1ecfe0e99a98f4f34443cf613ea7a1f3598a251aa3))))
(br 141
(k 7 10 0x1fd524dc744f936ff4145883f9623a9dd1a48d2f08d54bfc856ad2492a0a1724c5131d4153e153314d5ff031392669a9a87d0fa890fa41a6420d329b0e20ff0f428fa25c890979aa9c87a0ceaa98ebd449c53512a9868449f49915d3e8a7d750f56ca6322a4a1a249a93750d3621552152a198d134d0a72493715b490fb35878a94dcbe87232a190f0fa970fa839aa65eb11)
(br 129
(br 77
(k 6 10 0x1294cc1bd258ed7c3d5258ebfc2d64a4dd493e525378093575460b31495fe24a6d2d5574f89999c7b089af8ee43a8ddf23)
(k 7 11 0x1fea727c4f89ac8ddea3046bfcef3387799c8c9de19d535724852a34ef3688711a9f5a8a71fe9310a4488946844c747ca522263a53b5844a342b5f3193beae9f2dd2c55c4bad67e22698a4a8d7f81f4f536acca5222a715b91a8dde7b1264648d4b88d3688913254a1c91a4eae26e91bfc9bbbd46bb))
(br 137
(k 6 9 0x8c95219d1a27cb74b23a7faec495197c88c9ec8c96e3a851464fa5215b290a36aa9a2ee528d7f8b91f449ab5f34915a44877a251926e2dab4f6464ff3bd7711)
(br 145
(k 7 13 0x4c52546482a6c1d50f13e4495a5cc16624147f3fd0f11211b054dcc53d8091d344ad92a329305d1363bd467d2b456a362a52c9b87d244d9291364a68ab6ab64a0f244ab4779f48e8ca3ea6426c4dbbcfa13f253bd5b298cc444da2a08926e6e92bfc92c3e3a176a927e27d329b0993d93f0fa994dbbe22f5)
(k 6 8 0x132ff7ac744f9fe97a4a7ac4424c2a61ef58e87ac75fe1dea724c8ca7cb74b07ac95fe434e924b5704cdae1e265fef58e9194944666e4f843bd4b6c961f6b04d2652992bfe229b))))))
(br 129
(br 93
(br 81
(k 6 11 0x692053648d172c438a033546a3c17d523a66a1125b9367907517d125b24a8d99892d7d35948449d43d4eb1d0892d9b43195216d367d0949c64a8da8bfc8285b11256cde22ef)
(br 153
(k 6 12 0xa721c4d92643d5c9a84496d5214a53888a3ab13a5374f3784491b133a5fe7799c2c4e94dadc4d88d568ad235628f)
(k 7 11 0xad14a568b121d526f23a98a022b652792324155a80a34136ff09b77cec468b14dcdc2353643d3cce24c2c51a3e9129b12643aa67e23b4f13658cfc58a26ff4b93723a91d3c569524489b27cfc225264743eca536ff136efab96c235fe445de478a7132b7246478ff2d94f4dcde9b0e2529628d1294ae0a49622efb48b12342651eb7222ef11b82925888f54953d8ea6eae6d)))
(br 128
(k 6 7 0x21e89d3428c4dad4fb3d21e528b59e90f3bc9b51c8c4989b16a24d4658a36ba0a52c5366d11e4496211ee949a369b17)
(br 88
(k 6 11 0x3bd1d0a537933479de8289ca263b0d2265b4ef9e88f8b8077aec4d1b2912946c94518b726e672d7fba44b62e10f1d54ea98ebd421e554796d051ca5d2a546874a34811ea794d90544452ca5dead)
(k 7 12 0x2344694b1909b2cca39889a26d4ae90e928d1a3a51352b4489913468aba5a9e91b135484d1b48d51a247fa1e2bae952919519f455dd2518aba7d0f2d8873a50537ab4494a58df1d21a56a331115a8cbe4d63a440a8d3609b3ca94344898e9d4b621c49cda992968792e379472d9d442877a6a893a90f1b5330515a2dd728cbe67a4b4689191bd131d11d449b474a949c875449f47c9021e45b52ab652a7))))
(br 135
(br 73
(br 149
(k 5 7 0x11120b3d07d2b5f225eacab6222b4b982c543e95a52446c4d1329)
(k 7 11 0x29292c5450e0b0107f58ccc9796e89a2c2b64a494f58a89b80886a027aac44495a8b9988b89dac8092516663c05364952956a7a455017a8a75b4ad23b0d524286838b8a718e838ebd6662029e8ad16d675789d2c5261a4f5497a87d27a2362689226ad948ad224868f98c8b1295ea830ad88d2486a3256ae42e5528c8a918e8d449052355b138a8b308d59a6c8914652966d509b22515a6c5e033b))
(br 122
(k 6 10 0x752643590e45c6551844c74ea528791fca34cccc14e459d5522b6221e4a752c549186da688b86b91d354b0109b8aa7a2a61a0ef2929b8a9e4889de89568418ea99a6442aa4b4a263ab1)
(k 7 13 0xd114ab91361fc8d51a24b108907faca6e9a26c9923422d06688574da960a094cd512a3295ab01044a271d3e444c167a2b56244c56be414a569fca7899360b66b29e9629cf91362e4ad3f94f0595d5c355524d91325c2e60aa520a9b3f88958cee2a8514e8c8ef4148910529656a714ea49497792992ac55b11)))
(br 127
(br 93
(k 7 12 0xe9264b108bd3d2b519f425d4a4c952b906351a2428c6d91a363a6669b0a32c5231297794e1d5531344925117a596274ccd365b1164963a8b84d95b3115b2591892c5c5cc765611256a341d52917d1256aa62693226226a93bd5b111322a63a1527509b3c92ea512380a6546022d53333ac75d24743cab562f5)
(br 128
(k 7 9 0x14d354a4ab28d11ab1163172961ac8b8ee3fa6e661a29307949a5a9b63c8ca591a0c75295227c8b46d2d2622c09f44a8d1a4a494a2d534b96c4c369293e87f469292dc949621fe0b4314e7496282a6e5a1e41769a992c5eb1b)
(br 138
(k 6 11 0x292c7494f5054bd65e26c989eb4b51877ab454936f558ccc97946928a5a8caca92b17ac6c25c4f96cfe18f4b49829ca36a9f2949f4ad1295355a8da4852a0ab920a5ca241fe0a4152946ab65b13)
(k 7 11 0x237491d23a62e89a372d2361527928c4d4eae98ebd4928a37ac4452877ab622414d12b456d4991ba5252232b08b16e6611268a3543639430ad46a8c34686c7a5c4d2729024e5282a345994b4cd271d08d31e964ce564cc7f2a6364cd372d749174cc92a261367714693a187777ca55a2664ce372d2363a444aa49b99c75eab1))))
(br 119
(k 7 10 0x27723052ced762ed62174b72944cdd27f0a6d2d4a2249b58aee020a58090d58ccc2654658aedeb17226246296567f14663c0495a9c112a38a8a589aee5a31c26ca53fc042962ebb9dc1418e48d46f58a8ad256a327695b1d6220c4546f7acac4185194e892dc4d7711)
(br 136
(k 6 9 0x21a8c85b56a9c224449fc2351e224ff270653faa61a2349b8b67f56ac42a5128c88d046913519f96d5abb)
(br 124
(k 6 9 0x2a44994e7d052a4c858e8a529c933ec64498a509ec8cfe8512314b3b3f9f62a2a576b9276589762c50a4fd26ad)
(k 7 11 0x1522ecfeb11763a4a958c742ec9f1fe9a14b2f1465293f3b1299392717651a365e936ac042c4fe15174972ac9fe2a0d6294ad5da349f88dc05152e83bba4b93448aa52ad529fe7618ea52027116228cd614b2f23d768d172568ad404bb2e8b12b4bb919010ee8aae494b448aa52ad529fe5a056aee7e7f25e4567e3a489176d1176adaba346387b3f87f45c9d2705))))))))
(br 90
(br 123
(br 129
(br 81
(k 4 8 0xff17d1256cd48dc6491bbc434d5779fe9b)
(k 7 13 0x4c9dc3bc94c2d2a13d328705385829d5c20a8ca173d47572752d90b23481246406322e485ca4d52ddac85a5240882c644a64a8cc2d726ad5cd642c4091a2048dae8ea5b8da7c08937a4affab8869aa4f1bc88a6294a4aff3d89aa5298a4aff27c80a76929be369b07d225293fcb92d88122226e529d9f4b1276892993f47cd527e3abfcf64654947485aba3aa7d1f26a98bfe3697))
(br 75
(k 7 12 0x47cbd17aff233111016a9fe1fd193d4f61253a57aff112d54dc8c44932445024a50509b9493244c461a4047d10d34a6c4da25aa4148ea0afd5ccec43cc6829012525cc7426603053b8404eed5a49292322957305132ff8f9193a4356028ca257a2651d7a83f5ea691ea9909930c645e87718daa17a9932a26231b24a27e1a0999b9130d466221d27d232895e89922492ba440c65eb0b)
(br 147
(k 7 11 0x132771fc86a0a35480c14ee2528dc163e48c9193c6a88cc1434ca4992b9fc948c64ee0a6f88874a3280ca49287f80b551b5ea6c859061bc9b91882a1a692f6964eca18996aa6d0b22226d7a8fc6cfe9f)
(br 165
(br 77
(k 7 10 0x3a52931c414bd8c88caf512112bd14a7fc7e525b08cc2d237791d4a5fe6713e13e8fca4565014fc6cb643cef3389f132949ddfe2030517a40652ff6398482a3a464465255eca61620a80b1c7aa02ff356464f)
(k 7 10 0x1723f50b94a543be160c78ca24f63bcd6991054a85cc65051eb0b4cacc8588312d0b308bd0ee5e90c6a8d25e93cd61fa85ca485a33594045cb54388ca465727521a8ea0a809d212a41bf4712268d9491f8c984b69f))
(br 48
(br 174
(k 7 10 0x3b9233da648d93b48c32a26919ec3d4b98cc6c8c9eb0b4ca1c91880c8c91d5d2f23a828f52b6225b9d856a1b293a519858952e485a228317305217371eb232228291141c66369f2222331d233119989bca47ac66164650123282d0c47cef4058f119193b1fc31e0b1f21a74a32829059b919406469f2029890191bfe369b)
(k 5 10 0x449ed324f83d53163c3d37475373b13e3d63a2770d94c2c4393e21c774dd371b))
(k 6 8 0x2222025cc7e0b3b252829434be330b1322873b1eb0b4f90b24b1940488a02c7202d526280bfd3723))))))
(br 88
(br 129
(br 71
(k 7 13 0x26e77ba49cc744dc5c86886ce63a88d1c8ba3a888889ace7330bd476629289b0e2224651c46bad937272de1a4353549c4bd7dd32927a1cd7a4352d0ca44af6230106b1c61a7f9012574987874a730d1d280ca6961d26f1c4754b8954dc4a9347aa4a80af4e70b)
(k 7 11 0x26a77a8c51d1f96a02406169708fa1f29859de23651d1f3dc9c3991f3fe370b4b847e525b1fe1ff5b2d9ed6e951594d60217b01889251bc0cb359296f1f24a2f53d80c3e5242d1f8d90f25c85a3f1b24688a8c77a1e21c36a35463bd1f4fcb6b7868f52730d20a4349594ba41dc469c6523cc95fe9b))
(br 122
(k 6 8 0x1334448ea225651da5854512bd0fe8fc752f0f1332f51e4b8ef2dd324b51d23a9909744af536ff0e612a479ce364749ed2e1e63820d3244c3c8d97a96c0492ba52f0b)
(br 128
(k 7 10 0x7fa169726c28dde6384b89763c2c4dbfe5a5b07921687a5a99329331df2746d0f4d9173bc47a16778978798c8d88725e16c744c4447d114b90d31dde31d3308d4b9374b12f1b7f9dc328859642a9951e1950f3fc4790f31d130b4b89746c4cd0b1fe4e4a4ff278654bc3d36bd)
(k 7 12 0x23c7f18f1f0bd938bd8dc2c4444ac958e2f4c78283b9373b0b64d9471f18e26e4f1186bbc23f1d0731dd4657d2e4dcb425d36bd4489497a9b252959292909726e731f26631c9985c461a574a5a670d01b4e689518a5a575f4b9054dcb44daf5d2ff))))
(br 128
(br 94
(k 7 11 0x11911e7fa068dba438a3291059488e93e8899644f46585ba4ea971294152231c9398f0b1aa48d1f0335a6c20a714d88298e479c63225c35a3cb2136ff13d3a8713fa3dd2a508793d368990b0d591a2623c6585c9c48d1f0335a643991643d0346cff7a86122c85c9c8b86f45c6c82c3c42c88c3d0e74b1c439d3034d874c0c196231306f4da268dbfc829d2354650a6c743c2d2e89)
(br 136
(k 7 10 0x951231909526cc25743fe3663cb67247cc726e4e790773d52a990999ba464ccc71172724e63c66261cc264ca4dc9c5292ac78584c93727878770f24cd3c51c644a4d523eb29b819ac26ca38690d4c8731aa40d0b47d5c81a1e7b10b8d89b99bfd1a89)
(br 106
(k 7 10 0x41a7ca326c44a5c27e3610e9b6387d26c77a25462252e5b04bd2cc749e4649c5198f4b898ff8d9dc0fb5d94885d664a1bd171472342e7a26b3711f192971f08b529470f10e2534b47c2c4d89b2667a26c8d51c8cd626c972529188d9aa8d1303)
(br 130
(k 6 9 0x31cff44d1b1724d9130b097a58952958e25c94d763625496ae5190a594a6c46a249b1f051d2e1a63a767f94b1172725eaba96c78991f14396bfe3677)
(k 7 11 0x10308f9e9eb0b0ff5293b52cff3b88f14a51ae4749730b81cd44f8a5978859d5fe16f0b3fc8da4e4b94675136a523652ca5a8c973a94b46c4db1d4a5b8f8a59134cc25d1a4dd2ca1c6e5aff3b89ea3623447bf69675112122ac9ad3252ce90b94fcf4ea1ace952c2e0729)))))
(br 133
(br 68
(k 6 11 0xbd23e5ec6c25a95869d2ff25a5e92117b1904ccb61a4e63311639194461eef17a44488af532f50d54d88fd5d0f438829d28b47c0c2970d17ae97f843d1f5ca7235633051029511ee9818992f5ea97)
(br 58
(k 7 10 0x81a5ce329011f579ed2dde82a06b91293551b1f435a0a8f0a54795745d1d4b53eb981c649389ea3215926c166e8f2e6060b923e7a8ca2c8f97b270a0c152917b1947c0d4a2f4495fe46d293fcfa4dd4947c0d2ee9)
(k 7 11 0x4944cc3486c44388712561a43e4a2b49523f2d43e93290979692d0a582c7e52b9026a5d1309988a564a267132229586bfc90a325e919111479cc6109b2d8d25ece58e87bbc46e0a1165bc14829171b8f89b25c24e7147a957ae90f240932272994a92314a5ec6c52b1e7a11e8da95d2f5)))
(k 7 10 0x571cc46622f51aa49c91a8e0a49cc743c86a1ea388bbc8c84da4e8cca43a932b98e898a33232523a5198d97335829274d53912e20547196ac0c3d88d1d44cc6d2e234ef46c8da964d6067b5190523a82d0c7f20a4cbbd16435314a50520a4c97b213a536ff)))))
(br 130
(br 65
(br 133
(br 94
(k 6 9 0x237190d21953212e4d93e6944839ac5220ff1b0691c6968f52c042c4a55d84f9cc4f9948f938a727c4f48f3fa9636e9)
(br 73
(k 5 7 0x1d30d2e419d2780c3c5c92f86bdc0694fa95726aa5c47a5e23e2ebb)
(br 66
(k 6 10 0x24e8791fabbe67ab91ded11762e5ee27e371909f938bb4782464f3d5c87f11e4fd5c27e6b1f8dba45291b749ef0d)
(k 7 11 0xb91bc8d973351d246da20ff3d5c92725e1aa513e0b18d8b1295770113e25cbb52ae65e11a9b779018790d0b9448ca4d94b01091599761fd4ad134cb427ce62dc3aa95162e422e9701878b313e7314a404e95ba2e4e21f231fb35172a54b845a248d17422d125ccd52311a4c92ab721a5ca95771f))))
(br 137
(br 93
(k 5 8 0xef10a2257b351131107745cfe445deb123649cef86813e7a8c818d34ee7f3f572a5)
(k 7 12 0x3fc049ac7c2da4c4988b46d1246cc780af44589d9164ee367f8a8879ac878bd446367f07f25d131f8088796c63d2d26b31728d88796d2649d1b43c8788c8b51f8d9fe02a507e9ed4b0b99f96d2e0b93450d224b73b17244a0294d2e1e4ed4b13e5b6390f214564a580af474c7c49d1980c4636a708f1fd2e2028699480a261e26a7796c77d2d8e14a7f0a53fc0636b1))
(br 141
(k 6 9 0xa74d8a73092f0113e4685293e246b129ea53bc06761b458936a7a3493c344054b198889b1668d43519233352023f57213c770ea9f8ca963ef7)
(br 145
(k 6 12 0x68ace7624c46c7e9631d3701031d7a9b3f8d5162c78fbbc448bb129a19ab3d2526aa6c589766aa26621b45da526aa34949aa63a6d3d808bb29632295a24f5191578cc7572f7)
(k 7 11 0x58a5286886a95172710d8f91f53b1c28a90adc5ba6ca7264748da3a68a90a961abb0f9588a74f512252a76887ec7d724a61a1114b96e2f54e651122f54e5bb542dcbab914a5b89b49c9749c36030f0a6926b129447652222a76aa266218e6aa9ca56885396265356021a42669a9ca5e930991aa895387b14f77cbd631122294a723be5ea58688ea1b2714a8fbf572f7)))))
(br 75
(br 142
(br 92
(k 6 10 0x46443e4e50cfe3de321bc9985a14226162172d0de91cec919fe3e4bb1f3fa5481844ce2930e3039487f8a9ee0bba1a567f07b4ae52718f87f09f3f926711e430a1616a5)
(k 7 10 0x10b3dc8c84654e852c9330d08f8aa3e2347147dfe1cc5ea3e16e914e07194accbb46863a4c81a9d4ad121696a3e81896acca34684d2568da16a75e874cb423547031d218d4ebd47826acc2e89aa329daa890e9588c7356761157fcc4e9968529ff293e463a164ac9b3f5fee98f8d510f28e52d1434449367ecc60695))
(br 76
(k 7 9 0x44d1a5e8f72ec4297aa732c642154e2c4a73296d3fc32c4ca744c342cc898f9ee5d852c343abf54ed121a2e889166691dd1a1ccc70fe8f08f354ff34a2453a1e655ec0424285a32858688cc7c8da32f7404bb052cf4ff0b2e80c67f1de7aa5195fab9)
(br 175
(br 129
(k 7 13 0x529625191e6abe4ac94a7eca4134bd94a2425491234a594b4428e730d0918f858a44a39b8b186844d265dca455d6226d471f7f848ac458c2c7eaed1ee91665d94b1912652887c9d0b464ba1131f2ed0b968f742e1a2edfab9)
(br 133
(k 7 10 0xf91f32d0d57cc7c892530d1665388f5297b190329a463a965a18ea58f86aacc6aa25262244d91e44a44a55ec0447ca2af4ca2f51ee916608937c7d2a13952e7a96acd0a4ac851433fa1a4f5fb3b2329ea571f0851e4319fe7a95cb54ab9)
(br 137
(k 7 9 0x11b1511e29d733d1729321a43d0d3f5733b08947858aed0132af43fcf22ed12295155c90d948691e447a240ee7f52ae60217315167010d13da9c196c295ac4bb74cb4749fe29687c8c74cd422e96ff328710ee7f3f5731f)
(k 7 11 0x94a2ab91155ccad0d1f21fc52bf5731f16647d3606358994d52e67701172234952026527ab9136d58f9190ca6ac057a4a53117b011236884dcf4fd988bd80b5494a730d12147dfab99dbdc74912235a25d92d07780af496c7d362f425298d2dfa90c7e56ff))))
(br 186
(k 7 9 0x2e43dc5cc2cb142c343a4b952bf42eda28c90d4490347c9b91f0b74a34216898088fbfc44c4d0b74af48c90f95886a9cb985919344195130d2162161a0cb297eae6762322250d9dbdc80c4e222e44491942c341a2a73abf468a32749128d8f843d132870b44c0480a3e8991f85ba57a2b)
(k 7 9 0x74c0e1644acc5652a1bd22344e9428895ea9c8685b1a444af60226b1342c46bfdd2b111942d125d88913d85a154eb920685a3217b0117653ba5fe202a7638809d2b129c9697a81c2d1e0f242a9c8c8777eaed72a5)))))
(br 70
(br 128
(k 7 13 0x1369116c2d89b48bdc4d94abb0b645c3c2cd165752d4e5458589f14b2f4e6b326c529624dcedee112b12cc19dee859269b8783fa54a50ffaba6d775f2167b8898d86a9fd0f3dc3fc6c7b8898d9cd6616c7708939a4c7b86787a6d623dc8d91b4dbfc8f5281ae5a26c898f90f49d2c4d91249ce5460923ca54779fe9b0ef51a25766d24e7ba1e224b11fe3648d760ff44a8c44accd23dcee43c879957a99)
(br 116
(k 7 11 0xfe772f43bc51bfcd7032462555b246ff819271ff0389a4c3f94628d1e8d893639de1ac9381c5422c739385295a9305babac44d8e649ade061b6360e256ac49184fd2d1b40dfe8904497e069351851926b163c7c47ce623d0d23e27d0a5ecdcfe2aeef47c4fcdc369230d0b7294da8f818731d44d91eb10a52b66e4a9fe370b)
(br 140
(k 6 13 0x44c77c54434d5499df1f0de4788f898a5265debb04f94a56d5c9181c2c8d827ca5a5a164dca50d31d1b388ad26c3facc4d8bd858998da7e6e26caba6e244a386c0c97c2ddef7)
(br 104
(k 7 9 0x51a24449114c90344ea2bb08f31cf22dd330b07fc7d321e49926aa2a262248c7f923639e440d468998bdc5190f23e86a6f0385836922ab91f51c0d262362952b1f4dcef1119bc35ee2643fa8a34ab481a2677a8d7729)
(br 134
(k 6 10 0x7b8bb276f788a2481a2608936c0e1640d3b2069da25ef3923e48d1349976296b142cbb77893223373bd0b7b88912a932ec2b5265d9125b07149a450f0e2474ff44a8e0729)
(br 86
(k 7 11 0x1de639133bd767b90bb0ce40c752922a1c7c3f976ef0fe5dc4c824dd1311f40cb61debb5e906c32921e81a26206ff8a9292263e3fc5451e949ff135d9292527fc0c63cedee11349a2a162c78f8478cf135dbfcada965d8aca46c79dbdebf31)
(k 6 9 0x22a5d89b1ddee79077226931fb038eca422a7f1cc81bdd661ff0f3dc2dc0c7ba06735888f09336bfd7640d5f14b8f93b7b8ff3bd761768f0ce4791f2fbfe066d11e29695a4d1f137037fc754689)))))))
(br 55
(br 129
(br 83
(k 7 11 0x23f4b1198dd3d5708f3c9130f0f223d4a1cd2afd021c7b28a56522b4d13c8ad7c84dd0d85c9c295599ec6ca7a96abc7dd24f45d937311371d449b4748f916d5a10d85a2a46e7a5d3f4ae224f90accf63626c9ac6e3ee913d436162b4d12250d2dca4da91)
(k 7 11 0x11b36a2411e8daf5129f03a50d779b536b10934d81b5a20939e9b4fd74a1b0b47a944ad1f4c4da24c86c2d1f3dce21129f0ce45a6c8f1130f176296162c49caed366d11223c94a6d62919b847c2c9491e8fac426d22f71361a51ebb77ab4689d2355120f6b321aa549893126ad7b8498e65b11e4da44436165996e4b53642c9b499b56295))
(br 133
(br 66
(k 6 9 0xad11e9cc343c912d11ee8691d2b4a6a830d90877cf50d9cae46a9615688790f8fcf572f90b97ba36276a763a1a8e91b3dcc756c642e6ae24447973579389b88b2767fa7d64474fe45d0e36e9)
(br 73
(k 6 9 0x7ca9c59a241ccc75392d4f51d5c9d43996229c5dc05126d0bb86919345016387918e7f22d72a512b398b94061e7b8979a33d4ad8e9523e12b453991e868731fc97a2d72ad)
(k 7 11 0x22448ab42369b3f91b434b945a9431e5244895689724dd43568891126d1365ca9463a56022beb92261a1126d1a222d72a50bb77ab4d32d1120c259c6c1a53e59c9cfe27c4ac9ce61665ba54ad0952b6368694b0d3275ca951626c5c95a8b0ef53a25771f)))
(br 123
(br 141
(k 6 9 0x95294286952448936a3aa726a7e8858c85697a712026da1a7c44a52868a5122bd8c8a511248af43fd4f5ea1e4e4bb9d9b6029b)
(k 7 11 0xad0952e55a930bd7785b17b4338a7c2e54abb17a1b477ab444af6524c4369434e57b017f9aa9b1a2448b14a9370674d976ef5689f089244bd94a9c2b6b27c8bd0bb77ab6529b32853b443f9dead639111124a8ef5689b52ca422485254a55164f398684fbbc48926fd0a7272ad778a5252957e96c52aed733b))
(br 135
(k 7 11 0xf905ccee622f43fa15f2a71de2245b112bd5390d26a254b97ecad27290539dead1fa95948d5252ad7c8d54485295a930b6a75cc7c26dde2e67629c47a5263a54d111e9498ead1f23e65a56ae6571513d1127c9732d1730d4a83fa548f18e9312d5c91e1733b9e9a28b0f9268572ea1a9b528a529c4367624e969b368164714da945394b4da257b01)
(k 6 10 0x498fd53cac405363f656bb2562249aca47eb44b92867ea6ae98f8368ff4380c6c26c399732b0d64345eca5014dcecfe2033b45901256b111595a9d8e2949b02e482895389cab45ea253652cad76ef)))))
(br 86
(br 133
(k 6 7 0x9b1d240e32910ef2e89b0fe9f23cd359077a6d0e0fe69478f731c5e9fd3f23136458c74f8692f4fea5)
(br 123
(k 6 9 0xfd1fa5113b949f3431368187f26e63a6cfd9dcc4949294849bc4676252aca73370f7432733d91bbc2ed7a8184fc6caf19)
(k 7 11 0x12709f5cbbc4faf477887bbd7a49cef11e948a55cc3d1b10fa1a36ff3fc548a97a3be3e81827c875eca6222071547cbd7f894c3d1b05b9e85b94b1c949730352a9c5188dbfcfe93847c0c81a3eff4d93912791a7ab0ca5deb126e2548f9189b23e0647c34cddfe3fd29277212525b1625e8ba23cd252cdddebb)))
(br 94
(k 6 10 0xa73bc77ce427ca79385da7687a9ddf310930aba2e0646dee894f94a1948ea254f19045a371f42d12103499fe895394ae9)
(br 54
(br 129
(k 5 9 0x8d91f390b711e93b08a5bcca4890ea11e7fbbd13310ff98b442265a85853c6c8f9e93d3f652e9)
(k 7 12 0x2172d14a5b93625489518894590b3bc9b63c7c688fd98887a6d0b80a4c14f1f87853bbc80c2d8e1fa779014dc7dee4f11242dd23bd0b09b7f9de85cb60242c85a4e7b390b14d8a52c4f73b845ade3e3448793663c062243c8f354989a242e02c749c9c5388f3bcff4d89b74901688ff252808939ece43b926f716f234a8ef29c7fac512bb))
(br 126
(k 7 11 0x206b921e81a545283ba95722570f40ca5a069f1cd2b1f1fe8792b2333f4ec98a334b8182e61e9312a254d14c94b039e88d9fe46dd246da2911a20e69320616e96ff3aa548194b40cb6a58fa9c8f8a5819294984ad4b295c91f505a207f1cd0349a54a574c2c265a25c9312528885b444878b6939dc7d2af7)
(br 142
(k 7 12 0x1190936897229c0e647a4d4e3a53f0b1ee81c6512750d531e3221eb75c91b31dd2850ff7488ca16935ca944997628c5d9fd0f8f85994b1f3a64e31cff3553626303176878d581c7d6e2069ccf4d108f1fd268fba61695)
(br 150
(br 76
(k 2 3 0x32c04d1)
(br 175
(k 7 10 0x5899426ca78790b63a14428ee49a547f90b63972a50b33a44593eb920227dde893a8b93a531428bb42c2ccea1fd0b4fc8c539763f936ff16685936930bb8185b1fc7faee46b74a9343fe6221759688b32ec63a9dd243cbb1664f8ef1f13f0b5ca025d)
(k 6 10 0x8fa56025d8755394aef136539234f94b0b21e2c4a72964e3a5012ed1b04aa8c918fc0c5c88b808a768c3d6e1ecb727c6388587a9ca57789f29453a24b912a52c041754e4fb461657)))
(br 158
(k 7 11 0x1230eab724c28ca187f42e369f9190b49887c7c4292a58c0d6e5703facc4aa8c6a8d29b27681a7e460ea9dbdc8cc0c4dc3c47895948a724e81a7d724058e6ac2d2610a24d2b0f0e947d725d963035bd7c216b91dc8d946894f88fa462d9dd4a4ec8ca4e77a1f030b6858e98dc7d4e1596aa244d96653a44a509f85aae49c429661dc3e762830f49e3e23ea32169f81ae6be345325d)
(k 5 7 0x11f3dd0b1223de62d114ae91261d293858329d498a263eb907726d4b01))))))))))))
(br 135
(br 75
(br 133
(br 92
(k 6 8 0x4663a8125a21cfa1667f4abe47e9f28c8692242ea4d6625a6f24d4ed5093224fa348ca9927a3e4fd9583cd3e021e440e7a5d3de32a5)
(br 128
(k 7 11 0xf53ab1c4651a4a912d51f26a85b24c893a8113292d9d52a4c97aa70349e49532aa44a9194f479255aa2327d09b50cfb211e49563a941348d106bd4792d4f4bd63881cf420d2b2d2344d4d27aaf4cab1)
(k 7 10 0x1117f9f27ecac10250daa47be52b3d0b19485ec844a54e9512ab17f9fa0b394af432c45ef250ca47849acc54a25aa08732cb4548755286ac854e7d1aa32af5f2444bd11a5e995ef19132254795287b99495548a49e54e474bd448a08f31d13244883524f2bd5884798f1d18ea5137504f21d489978817baf6324553d21c3fc8f96a5431c8f9e8a49e57a3fcc72468f96ac5f2f5)))
(br 123
(k 7 12 0xf51a3130813554a235625c87f9d4a72c49e598813547aac4a73dd2c2f6522024a64abd7fa6c2a529202f9328f908998a1a7ac750223afd5c895294a714ed110d949f2449725b6acec5e85ed24997a90d4051f202bd6a94d15252bf48c9355154d7aa647ad2622113112f4a787640bd63b1b)
(br 128
(k 6 10 0xff2469b1238f8b9499036a9ff4b09ad3c29e6a5d48c58c44ca14a7d25aa69757226449a943f926b31265ea9dab3b23e5e84ccb426d4e3faf5fe166294b3ac9fc2e97aa70bda1ac6231b)
(br 143
(k 6 13 0x113290389a244ca453c649b409aa1ed731d14e0de465274b44e3a88bf44658e276c71631b88bd44d8ca6a86a8c73ea4c90946a78c9ea4ac5189dcf4ba9329d72f9)
(k 7 11 0x3d421a9b2768dbd63aa70fe23cc753dea0b92f4f5afcac9688131cd58c8f50b92ec66824669f3b53be417a7f7f9037c9112f45ebe48897aff21a1fb2b52dff03538465f27e919226074b226465f214719435fb3b1721470d7f9f21467d2e5fb2b49ca4869aa5c9294754e31d117a88b0a754d2c3f94b53a6dfe1fc95a9c4ed2b3fae49697a18e6acecbd53927190ff3f93b53bd5f315)))))
(br 70
(br 128
(k 7 11 0x819375921a455fe24e7f116996aacc26cf206968a2c936a86947a94264ca16c196065e99c4c8f3593dd360ff274550344ac48f9261ab3b22e46517331ff498a853513294348f1264dd3b4d4d644b5606a30b14192a2f4fa44a1a28c88a2cca2cca324c68a2dfea9)
(br 123
(k 7 11 0x3fd5b4921624d3624d5b252969dc346395a2b48aa6e4b1111b52c790ff8daa52a126b118ea32768daa5121bc9d99c88a1d360a999c455b3121a1364ca145190ea988b4431e960599fd531b888872368524c2a50e49936bd13649b1e1719)
(br 133
(k 6 10 0x47c7e8ef3f4aca5f1156d244a93210394a5566246955495915249ca55a13cef25247c0d63251128e863d247f9aaa97eb44a586ad2e0719)
(k 7 10 0x7928ca5946712b495a545490d44e96ff112224ad4ad464ad2a15fa5c36270310d1468909394a32d58188cc75117ec7c91949464ad252951522a4ce3551151a260644c4a95a9314b9894b89a25ff1508891e47653310ad94c944d9130d818b70bd98a4b111131523656a1a4950d279252070d5bca5feb1))))
(br 60
(br 123
(br 84
(k 6 10 0x29c930fd498d527efd51cec3f87fa14f52f54e438b349c2c4383f51d7a8895e98cb33f86351c6c252ad40892a644298dfe9b)
(k 7 12 0x7ecec1069921dfb1b23b0b06531e7621c4edfa4f8da6c3bcbd4c89943823b19859fef510b8caf54e1eb0b0ff7abf4408b35c8a52f58f19498949fe671bc9d93c1a4f53389e99232204b18e9f2874dd2c7c8639f34b14f1b8c829e77117789921c59a4ca6a3a9291b132c78ca42a785818c92a64ce27b1cff14e874da148c9de277293fd360f52f54e6314e4dd36ef1727face1715))
(br 128
(br 126
(k 6 8 0x2067aa322b2b925ac785a9449899296160b952c2e9f2913252893d643298f2f238bb1111f2524a63293a58b324e4e4a494cf606d5)
(k 7 12 0x2069db549dbe452443d66663448997a771120631dea8595942d6215749ca94995781c2e5218f437c8a51465b8a585c0c4a523a58b79d8b340e16936acf4589f26a87ac2c7abbc4c8d29b0a529dea29cb14d93c29cd5778d523e1703368ef42c639fe9b455030ca5caa4bb4d1320cb0b5889e93d919130b9490b1fe32aa4449a28ccbe222873d485f32d))
(br 133
(br 122
(k 6 7 0x2a499504528c78e8a0d2d7b1908942a2a2255247421e92ad29aa4af5631116252e323fd378aa7a162ff31e5af9)
(k 7 12 0x5ca931d27a92ca429cb192c445ea22ac8899491e0a93ac7449a95722969ea4dab1912315a5e8b18191e4aff10394a2214f9eca5118f8751532992bf42f65247d1518e5c9aa85908449d49929452b54b594abd8c9150adacaa4a7a9cb11aa5897a8988bbc23e5650c8f1aab79e82048f8a9527f25263c7d5a17432cb4bd152354c74993d539f45492923cc753ab632f9))
(br 138
(k 7 11 0x4945cc745b9df1123254844aa45ec6526d51119bbd414e49d433fab45487fa1bd49dc666e2b5199487d6abe41f25ec4d1629c9325ea58ad3448989a2d5240d4f3456e5ec92c8c7aa4b3352c8bd0d36ff)
(br 143
(k 6 11 0xfd06394949d2e3231e629484a9132912644ae428d12d5818c77ac74549fb110d518e6a9f6327a8568a9465ea8129f292764db1d4e49ca1a6ca1bd562f9)
(br 148
(k 6 10 0xb7113afaa456852cfa938cbe452cb65e89d863a7e8bc66974f047a58b954cad26fd11953877ab4939181f5aa5ec651303)
(k 7 12 0x1527793626e3af51437abe47e88dc848dcc5ea0b75cc0e3a042c64f54088549d8f3b4adf2a70a52f6324c5fe4642154b2f662ff0fd2dc9b98a33030fd102a998a32f58e8a910a4ac9b22552ff10a54bd4204ff4dc0e224f49eab443a7b191528cbd5f240d113e426c8552e863e47f9f32d0a72249b7fc7446d1144af55277bd56333)))))))
(br 123
(k 7 12 0x5c9633b42d1b1de598b123a94a9c9b2458e26ca50da52a4cf5339233d49f4b085a55621aa3ec2d4e4d894a6c85c654b151f22166731d3246d0b3e4f54750d5887c944750fe2172f27a654e2e54a264a54da14214f5338889ea671aa88cbe7619c55e533b48d36354949f47a8812e6331d3f61622246511475ea4351d4293e36a9)
(br 124
(k 7 11 0x2c4814d8ca6ac7c539265548594f3d152539963eb913b529361ac54a1d134981762631c5496e7b3b5392d05ca154a194459f552354b9a1cf4bd85c6424e7a5e8b196852a2c254a55c8a56acec9b8a91f0a51b4ce2c58e93162bda58bd25a5e9941a4fab954c04539154b5622c51510e58aa50208ba962a4b562a59170b478a72c58ef5)
(br 122
(k 7 10 0x8585a02992224cacc4285d475112364458ebd4494b1fc27a1532a710142cce4051629d0b42886d25198aa94a588f85949528fe0ca3bd8e8923686a650ab1085a050d9787510b8ca36bd438a5475114a90d07f4ce2f1b25a246655ec04204655ec4562a9)
(br 128
(k 7 10 0x1665b8c749a644988b13c96c9e16a510d9d8654b616b10992963e49b544c94a2952a4b5631107f1aa63a254e4a48f5288d98e892369b1326558af47e92f4f65a24d322e54a4352d25a6558832ac6222231b1957aa9)
(k 7 10 0x4494ed527a29cb12a64a4f452842a9ca52a5ab2d6886acf44c94a2a4a56acb4bd8cc2c8889b07d8c9722a61a4acee520bd8ca3f1d233174444bd3d9da3616cbda5ca54e1173d03a8ca4aaa6525ec9616fd))))))))
(br 140
(br 75
(br 123
(k 7 10 0x8f9f4a529c14a8114ab914a29572f92dd2c518812f45291a5eca6469b0ca4447e9471d40885206a53e572bb1064c8895e9291fa992fc6c949110cabd50c88a525ec6cfe172488b9166bd3fdac908f524d665ed0ebe2e45ca245ec6c5ed0d3e13ebd17b2109f49a225ea465f0b)
(br 133
(k 7 10 0x129294949ab1f1aa2958e9312f8dc44a587d6396521e3646c3eb1cd590af40bab942a3e24c8fb1cfa14363a975f242a5c7e5a1aa47d2c0faa53f94ec75ebe4a58a526497af63629c29e5ea50a72265ebd63bd427d125c8a7748932954b1728714a53ba52303)
(k 7 11 0x4798f0113b1f4bd404fe4fd2649cbd2773f5385ed7c5c97b3f5dbe41aa89549765c8bb27e267485ca4ca74884763e1c4873a6529323a94a9c74aedfa3547513b4ae524ed3e9322251e3aa729e1328ed1e7e23ebebb073093949c45d97c758e85d1c4949f4bb29c757cc7d4703)))
(br 70
(br 123
(k 7 12 0x2b4b313e2f5290c2c79190d81a6c9fa6e91a26bb2ae9b8839787f18465134519524fa24921325ea7ece224a9c7d2f2fc6c5196618ea527c869fa63ace9611394a94a35d8a348d034dc742d9220ca86a36b33f89b6384dca44295a2b48954a1e22152ef0ce9b8190d31ca7a5f294983fab4b326d7a16cc7166419fc750a994c449497f8da6f0318e55d5f4be52930e22b4e63288963af53f0b)
(br 129
(k 7 11 0xb67482fc75471f2265192923cd599a3e1473723c16d3e16cfd52946d535c049487eca5aa3548f899d247c8fca5469323619c949bc4f6a91e2a4549d433aae8943935112498aca7d1b4a4b7571269129e19cb7778b6ab4a547ccdd30b1365488f898ef11791a3c328e27791f3547d46bb)
(k 7 10 0xd54751125e6a8fe21d2f5d8aca1caba965dcbe360fe518a34f9942ec7f529464fb54445468f89c04639468a889bf489c457647cbd44459a6651b56022145e8a0ba50a7f1364788f89aec2255a52b1e16ef)))
(br 123
(k 6 9 0x27d0af91528105ca4d5216d1b1578ec2d3e751ea29d1b10b3a976f5176933e87d10b88c343f98f1d42a648ea1652cbb3e44990d7ac2ebe475111270b236f54c8bb13f0b47c7ec4652a5)
(br 133
(k 7 12 0x3bd112141d54af525e1d51e4faf45e8854b44c90a52d746a8e95294f3eaa45290a8a9133a552bd7c8a57a82cd0a54b5442a94898a574af5de7f09696d4a6aa2225e4f9cc7f5e897a64748fea51d2978febd7ac6c4f52d528a92957a2948714ae97a8d523f2d1455494abd7c89914540af486a95debb)
(k 7 10 0x17a5494b1513f99a968d98ea717a4bd524fd2f52aec6a9f28898e3e67a5dbf47ca228b88b17a52aeebe4cd1b31c5e93252aee5f012228a83f5ab3331d4e4445297a6acccc7808992f444dfaa544576ef)))))
(br 75
(br 145
(br 133
(br 122
(k 6 9 0x1d4bd0de43545279fe13c7fc0d520eaff1413aa054a2253e5b1fe4785ebfdee1952d2cc52a7e367f)
(br 128
(k 6 10 0x88d3ca793c244b9356968daccab8ff2e6968da7c194b9ab91f27c4da3d230303aacc4b4eab1448afa5f2d9e936c71062c51e4f4fa2347d4d88f35458b1d1227c7f31ccabd)
(k 7 10 0x4ac950d2e486a3e88a44236523a91d4857225f218684aac64aff1fe26e4af709f5e8225274d21b290894ae3a7512b26e4a1131390af5fe1724dc950d4a43a846ac64a11eb18687d1368d94a4606e925a23d439e896a54549f4bd928f724aa1cf49ea572d5c820c7d2068f9b9721f6533d07d928791f465a2af5d2f9)))
(br 123
(k 7 12 0x5142c52a7b0f597c6c254e99e87aa662222531494e93d63a8109f0fb1f40e7a5e8a91527d1328d2027aaf6226507f2ee7a1fe3ab90d117268c962a14654c7c92ca4bd8888f8fea523ea30ba2251a9f2f602d50d52528d2640b71d989d246e02750bb80af5122a4246028d6888e9d47f2a5ea2341fc91486022447f92af536ff)
(br 127
(k 7 10 0x9b5ec044da3a26d7ab121a5e8a6c344dc94f58a89b075a4932484e95ec6e027f14b8992511ae9868d13d62a18e3bd2e02930d14ac9b638b114628cb13d8b14dba6063e475112589013aa341d4b6a90bd58a6e971f25a8e8f52a32b3f83e9294acac650b651a24d1468a5207291d23a50190af536bb)
(k 6 10 0xbb1624993b4acfe52e3e19438a7a5ea3c9eae576f911f449261d29b5d8af9bd1f588891d293136b148816d3ea3a2426d1eb10b69316223e6a434d54a48f4daec112d5468f91d52b548d54dc7d4703))))
(br 133
(br 122
(k 5 10 0x18ea50c75282668e9a9948f3fc44b1d630114b7f98ef9)
(br 128
(k 7 10 0xfa2e4b6a52f45882ebe4fa3e4b13a85c98f5f5297b3d0ff5987f9d562479722545985b589d58e0eab123c3e897c4c632eb1d7a890a5638b147a6c4d4ff94a2252c0feae47a55f21a53221c7f98f135e8a598e692964aa456265)
(k 7 11 0x57d1f2444d88d2c4d544818c998ec4c95c85722e4b10ea58a564a57ca5ca490a2658865226969986bfc95a7a928a912b290a732a661a264529a486ca572fd11e4a4d58f86a9ff2ba48538ea7d0e62c51e1d5aa4adfe959282534307f6b8fcf490cad72f9)))
(br 127
(br 137
(k 6 9 0x1fc44a4ca5a36a70894994e2eeabc6cff1509318ea7a58752f4a72a67f8dc048191616244a340ef292daa4538eafda58a697a949336126a898dc7c26a4f4acfe1f49517a8946886d45fabb)
(k 7 11 0x4a452c9b51c5474aec4d89b518a77e8fd0a90b68d51d7c9497a9b74c7c92a223a9325e85eba50d4441d5fb2111152d46589d2534bd90d457629a7ca8c7cbf5211465897223475a697ae98fcac749ea928f54956229e52494f58a85ca6b213a44a5fa252fd909d349242998f82c6f6a31fc9b12974d0e031b))
(k 7 10 0x4793e93a7e1948db1e5f11052ae50d8fa0240622fd1292e4d57ca224a51f354b98e88fbe51148854936f926b111aa9486a97315a78b94c68f1d0a926df22e4d58ec7d462526a8f907b8fc75729323aa711d4469e1d2f98faedfb03))))
(br 128
(br 77
(k 6 11 0xab848b549e338d513c67ac894a1a4f1de6723d622c48d96c8699dd30304f7f88f3feb2bb117479fe4554b40ddea309f94a3604f5ea7daa0ee990ee33af5fef7)
(br 104
(k 5 7 0x46c52ab22ce97030d5528ff59bdc4ccff54aec2793e77929434d58f91ea3)
(k 7 11 0x47d352665d8ce3fa648da1a2edfe47ac41fc74a5f338686f8d87f7faa440cb69f0fe3bd0e4785b4fa8c27cb73284fbdc4fc0daa3ddfe40cf628cd509f6abde761941cd3f2721a4fc0e16354ff40c3fc9e819944be1a6a9dd777321605e9cd3f0b938b72a4b115252ab22a4a5748bd1dd627f8d94b46d462ce27a2eff5d8d513355d52872366aab255d1b74a7c529628f10e2253e1773547a8e074f)))
(br 123
(k 7 10 0x12931c1f5595ebfc3aa52d11fe9281d5fe8998813ebd44936ff74c741d5fe63820a9329928c705ea06410d34992ca55a4a51b31dd31509dcc449531949329b4a8a6a762a50f31448c72b29498f2523e1e5292a64b33122516b663d255a112ef0c7265294f8c777d9c8f8c777cec5dc95a311)
(br 129
(k 7 12 0x2ec8934449931435134b085ccce621a2dcad34652932624452986a24b621a7fa6d1f5da540e32995898ca55a68886c54354d643c7d124a5254344d49b33bfc92a62aca529aa3c43c7d76a315a16e8f3bc8d9ff1d9892915294a54a4a7294ab64a2649894648ca61ab11fe4a50d2263e1371f2530d589378a9370ab8ceff4988f26d6325133a089194c3616e9)
(k 7 11 0x3a431c8fa8e5249e22891d288ac468a2274a1a2c49c8b19490ead2cc9b63c2c85917136bd5891f163250bb448bb4ccea2ec38ac57b31176d109b5e8a31464db1e3e85ba63a2969347c499298fa16c725e519620a949d35174a5d333099aa62e4c89fa4d2d94aee1a494ad056af64a4b61a15aa30ee9517713a4ca62aff))))))))))))
(br 124
(br 106
(br 125
(br 129
(k 7 11 0x549c456952f115a5ca4a9127a3c49156845d6e911525bbc64a28a71146f18ca742a454ae4c2294a913a17f2544cfead07f56ae502044cbfaf9fd5b250b792ae5231512a5c8952e4c226b133892515b1315a4acf50227a89226ad78aec1464b9f5721464b9233d5297a49cb72fc3896e4d8388a2915fd0448d174d89b24ebf5b9e414abf4094544c653b01)
(br 94
(k 6 9 0x2a4858bf41602912128c8b92462a49e0285a5c4e8a94984c9533d53a16276030f14e21e4164f0148929465151ff0b22a4664f0144b1c3895a808899c552063a3e4f011192a6265155782cc512bb)
(br 150
(k 7 11 0x5da1e830fef128c990bf52919549c44f4bf1e2a3528f14c4419e33d54a242a2bb8b853a873d87887a4616950a7488913f9154f43f932a9878a75190b29d8e11331087a59c452e2ef15dab44150b488fe2a485a54bf879193b45fc544aa0b0b4b848c548cbb546254a341576b9)
(br 73
(k 7 10 0x10b2267f88cc4d234aeaea3113b7a9e2b52b7faec8483888754aee2615a5c9fc2b5e2a98a85f9fc55d0ebb28e333f2264a89da94a9264f214a971e29d5f8b92446d0793fa660b2724e9885b93d54d4c8c9533f94879172971527315215aa978a8e570f)
(k 7 11 0x4567e5fa163fa5c5693a5489d2a4fe42d2f0f089528870f27f56b1c52c76cfd7e232ed4048ca261e4fcfea315214b014550b4b889a94ad638153134667eed4054625c76bc4bb12780a66927708aae69a4c43ec653a1f444c2ea9c9d989e28911343e62959e93107928d4a54c65da85)))))
(br 135
(br 128
(k 7 11 0x4647909142c488f33b4995f81cf447e5249d5622ca325e76ed14642c7f4b89720c25d073b498970bab38f836a8c858fa36a5e06b90b32952e0b350d2e7d348599e485a5c6d49a645f82fc44accd31917e4b9fc3c88ca952e24d7e719d81134b599c4599fc225670b2de3e13d858b38c8535b9e43f8e25bafe069d0992252e25d4e1c53a09731a2485a4556bd)
(br 140
(br 92
(k 6 9 0x2acbf1fa438ed2f62622556a911f40956a305f946939492d1f4bd8a93b132539132b8f8931073b768aba5a5ec861697)
(br 68
(k 7 12 0x152833c42daacbb5525693a15576bc54a790474e8ed4443b6b217a769c6975754a1c5694a3c4bd40c41c7d3abf0ed958ed9d9332771f9b94ea30429e357548fa24d03568f127a851e3034e845aa57a21420d26a90a59dbc5db13)
(k 7 9 0xed1daad2529ea741464bcedda2fc3c5465b9f53a146ed29c1f6069d051cede29356a042b48197a714e94e0651f52e870fa7928d269922624d0644ca3538bd274b6bb49489aa4ddb13388930fe4e9e55aa9)))
(br 152
(k 7 11 0x2e4b72a50a2a57b2b0fe10ab97e844a0d533b0899d8fd558f14eccc52c5b9fa54cac7eced26415230bf939fa54a4d7b2902cd5289a589f9667f172fd2a67613a2e546bf152448712a5729795c7c296867e855cb4f12751252ca1a2c789fd5a22c7f1562ac8b9dbf5724ec52d3b3284d4495a8b1234452a44aad52f7)
(br 92
(k 7 10 0x9ea444595242a07611ef210a748885a14bd17aa9558458b751a4d7e3b4415130b10b4ca4c3f50a4857aa74bcac12b4987f3dafd5a4ad4e2834b16f3d54849adc7f518499134b1663dcec112539ce860e6fd518a73dcac8292b90c2d2f1f)
(k 7 11 0x529465ba048184ecb685a9495a16b78fa4423e41a082ae5a4148aa4548a52a49d2f52d15252c7ea242d4314f514889d206a978a2428ca99b8798582a6ab11768a09e21c4b7b0c0d3a20a6f2fc4594654a552628ca953853a444e90325522bf03f9c489aaada1ec6b07d4e8a34a96ec2798f8152939ebc43b4c63faab2110254889276062524e9c4a949d8626ad)))))
(br 129
(br 95
(br 78
(k 6 9 0x1231f26a958918fab4409130b782a552278cf45b85bab45ba55221e5413887b9f44256e7b9c5e3250e24095778c642dc8fa2e4e6469b3c8b58b74a8e291a08a514652a263301)
(k 7 10 0x27c408e24796eb90818a93549deead04a4e2932767f528931fd72971021e27d4487f11f8ca255a2321b62a7ba0436c0572a305b14a55d5a519ac9b8f840ae51329424d5a5cadc9b8a8a52b45e94a569c4569fc9b7b9171b44daf60291))
(br 120
(k 6 9 0x1523dc7d4ec942957607d9996c9e9fca34ec648ca2624c5b4249396e9124a9e92249613334e92546416c6f54c4d7604f96c6f93c4deead)
(k 7 12 0x16f411230feb756a44464a29c53a2dc898a8a5537524a49c5418fab5226f085ae4fa1735f2654114a4cc067a4943f937014e9252e44dc048889b80ba57a0a38fa5454c942965da56a38fae428e3e88ba65a17ae9048bf63eb982826d2d3faa4518fe96ae4bd3f4598715cd241723e94cfe518bb7ea663297)))
(br 133
(br 130
(k 6 9 0x15649a648f98e7ba4e3a6a2712324988faec50e3e975cc848f97647c936393d09749a649d11ebd93c043dd7256842a9cb72b4fe1d22ae03274789731e3e91)
(k 7 11 0x29e8b29e5451153cfea9121a79218faec1669d2a4a21d29357d1f948a5c05213dce94c9012e454ba57a1228903f495529512b4a8872467a7b88fcf44ccae42b9968c752c18d4a18e7d4c94b25a5ed5d73218ca5c12290a328512a48a432d090c650a152ed1763dd22ad88d3cde2244aa96972227eaed1eab))
(br 123
(br 137
(k 6 8 0x2a44c50a2a57a6f24e7e9529f09f5c8711fd5a455464e915296fd13e3d91655c9d22bf0714e94a24c8b1169d9fd5a2742652688ab64e13b9ea241bd2688ab552f1)
(k 7 11 0x4faac1fd5a2b622f113f0512550e2a524f188afc4e9114890145546146b9282911fab5a4e0b1f125968ad78ccc4d84054a5c95a7f2024054a2ad5a2457a9b24a749e2a98a88926c51afc5fab4a913654aac55891202894d952bd8885c95a711724c55a7f0ad48a62122bd80a6e0b23))
(br 137
(br 120
(k 7 10 0x13b76a94bb3fa241bd764ec328b637aecfead14a1fd3a3b47f08b76c442fd169356c9c224bb28dda4c87f4cc9331c3ca8c1e4899faed5a4ccbb28c4cd3f9d9fd3b190b09334fe32ed388ed0bb28d2642cf5124fd110b637a4d5aa9)
(k 7 10 0x98a22a922eafa2c2f53ac70bd274ed9faec23c9f31e4e274ed54a462ec5da3c146a999a4e9f22a22546225773f8caac12727948459465da243f576b9988252ad748bd47e622e4ad29cab9ec9d224648f89d244ab5ec9e0305082a4c465262be918a836a249180af516455191da119409227724e2b3f15a7693a4991f7ed2d46bf))
(k 5 8 0x52e3e5d93226cbb5ec8c080a6cfd8fd2d46bf22e4ce4a44656f1)))))))
(br 86
(br 120
(br 146
(br 129
(k 7 12 0xbf17e812c43f94d47aae519e452c49e9b134e83fe9b136294d2dcc50de23ebf2758ccc3fd4f17f3f44ea69191348c8a2be9dc64b11625dae4afc24ba1fe26e9fde5524fd335b8a4ac4a793c269b3d0bf9f87920424c815fe5d8a28d330915bac445946c505f91c519627b849fc4cd3f84aeebe1f49f97e918cca45f8c5a5862d2c7bafa325345888162cee22122b6c6646f7)
(br 115
(k 6 9 0x45d3b1316227627330910999ea727f898af91f1399a2c4d89b53d0e425328b9332c5febb0999fe26919fea3)
(br 123
(k 6 11 0x1e491a4a5a1fd3f27ca6a93279dc54a595652d2604fd7cb622d4b37858b15568524e921fc3786f4990aa93167713045936439e4992767d1232fe86912792313e5fceedb11)
(k 7 11 0x2eca3147234cc558a391d5c48e2b2d0b12ae671118e3fd462ed264e49f13ea307f5884d9fddac79d893ac41f431cfe912ec565afb0b16389193f5f2ad4d5187d8b64a57ea307f7da462d8debb498930f67f27f19314a9abf27a487f2fc4e98a9f0935dcfe7649c93a7e99b142ee7e534ab93bb62313))))
(br 136
(k 7 12 0x10f28cbf2464c83e9124894f3355bdc5f8b12fe060a3a6b15fe133a6b1424d4628c91a6bb417f4d9b854d654e01fe9a4391d2226c439fcf359a4c561f2b093aa27f588a89fca90899fc65760894592327157197b8a89fca927f19156a6c9dda5249588b45e435502ed1255b6d358b13)
(br 161
(br 115
(k 5 7 0x44d3312b9ea32316630f1290e34b4ce264ce1ea322ebb)
(br 73
(k 7 9 0xb128c39946bf0fe2ee7e24e8b5fc4c2529d9294ed16bf89bdc8b88b9f6a3129a5a2e26ff24298a564ad2118a7bcc4a2162571167b9bc28e562fcb1598fe764c85cc5498d962e1ef310b12449b8acae0b0f)
(k 7 11 0x2fc7f8abec48d197b8717d8bb3dc51838a25163f8715dd26267722a1e43f853c558eb11fea37d853c14629da9994e790c53b4ae3f94ea30a752656b187899aac8f29c3d8de2cc4f166b12d9fc1bc8f0b67f58b1c5290f4e899a1e897698a8b1337f8a74ce1e2047b3fa8e261ec8b2274d13187cec91c15ee85)))
(k 7 11 0x1172970f14b87c0c1dd2284a2e4b5762161e263170a798c3e06fb038c8dee81845afcfb20b238496d29d37176999472b14e40ce71c57639d8b318b923276819ce8127e5b1bc58afc4f83ea4c5fc0ce73f8713dd29458b163c9c3789313e5b39cba3c96217e7385b2fd265350b3140b162739))))
(br 95
(br 81
(br 98
(k 5 6 0x4848f9cd1524238ce444d1e7f93744d5711112a9)
(br 123
(k 5 8 0x2527b2ac949151dc9345957130814dd170322627606445051031540cfe1a42ba05533b)
(br 118
(k 6 10 0x39e2afb2461fb4b8fbfc8a952205152a67e1194c52128943949c40b65740aa697130951c42548ba0ae4818f871205264ee230f)
(k 7 13 0x27c40dfa224e23f9a439e868c8f539d033fa049c88bd2e863f8495f73f43c74c0e324e439c3d037ea4c4a52240873293035c8a9256819cc0ff1326f03226a9aa82bcde328126a54bfc3982da0552b944822e867112b349027f08b28839a4d22fd4ec7c12949a4431a063254911117b08e7294f594a6e5ca04ff15))))
(br 69
(br 129
(k 7 11 0x5b9445ba0438851488912e42da056e930935c81bca36b4e9353f5fe0e6910a2b92045c8e24145124a5d489029d5bc7c2247f889110fe6f24c47eae3f92b49add222565bd372e6767f08bd6cfe8f15b3f926b740c5498a22262a92448133bdc888672dce243c94a2e9badc8f131949199dd5d02c5)
(k 7 10 0x8ba04914ec40912484af9fdda102e74e894a44812e5260f2446328162c4c48a223d5024451f448a0adcf54e84d444bd768a92227aa058a2e42e5fa7b129a49025cadc3fd22409734349c3c495434890282840a4e54cde2250e1e122409347710255c4428a4c5497248af626f7))
(br 84
(k 5 7 0xc5226067ba7c55d3a274c587a1c27481a1e5b9d8276ae5bc0e563b440d6f29315f67f)
(br 78
(k 7 11 0x3ec163059588f8bb9c29273499f61cc39a4c45d265b2ae861227310f1f7ec3c4f92618a9f24c7f9dbdc4882dd5c2525bb5aae9338859a44af8f2b120458903393f8498fe816288ba4c43c7c43d263fcac4790e498b93fbed6e21c71087a2e9324a8c9ae962336521e73959052965b8fa45fb03)
(k 7 12 0x932561e45b899297d9fc3981b692737e87f0524e693959f6b75884a4b9959ce3e464b71f67f8ac3c0b72e8de4088194973153f8496bea485d5c9fc47cb61fdf6b7588949f62dadc4fc5b5b9fe1ac5b5cd25270305b0b73b498813fc3f8e2733d888a27193f556f7)))))
(br 85
(br 93
(k 6 10 0x11321689bdc13a465135750e174f0c62642fa058b3f1fa246812f511629f62045890288ccd211b440bf6168f02748b37d5c4599caba3e162228162888a6473a05faff)
(br 81
(k 6 8 0x22687bb49fa2622a891ce1eb11358793a44ce72230f769ef1921e7f9ce1ceff0e70f7688ca1f3304895e1f137bbf49087fa1f312887f9ee454a3370f726b6faaa33138881ddfe87a1562c5)
(br 99
(k 7 10 0x4da047fa32496169107fc9522ed0a0cc5194090a42dea9d06d1368526674bd50249d151cc4da1522a711393888d5c485113cd0e1644c85896a15ef11039c2cf3438ca2412343879130a7a1c3e4e2870f2669ca961bc73a1bfe16b1)
(br 69
(k 6 10 0x44cff2870f0de4450fa191120a7498d1f0b11913f27448acc4527858e77f888a261eed1fa3d6169d11144e3213189c3dfa85bdc889321eb0b43c49e2273a1f133dd02c5)
(k 7 12 0x42c1135e9ce5722644e32fd233117689b16c73131338e73342c85a9298c45620893796c730e698a3311165428e6fd53c3c859360b687226671cdfa1fa8599dfe26c85a1444dfb5337874a4a9b21e89bf48785729c9b9fc649ef70588b627a6c3c84f40b144c50a39bf61e495311310c5acc650258a15ee9d)))))
(br 115
(br 93
(k 7 12 0x12344443947191463fc5c92a86495467ec7c448991ea794c4a24643f94349647170a332c24e221c7f1e44990e246953f9956221ca325445e4a7ecc48f91250d2591c2503290f643892a87232f91937842696710a0cce12812c63e9d03fc9c92c8e1221d0528e321514f502589fe2e0849fd6251a0b430819ea9682bf63eb92662672591a3e06392a04b18a8536b3334ae22ff)
(br 81
(br 127
(k 5 7 0xa9a19fb291137d98c3d8a5ac4a1c8e5229c89bb4c66503bc4cfb549fa51)
(k 7 13 0x1f60c6fb40a9cb10e29d1622a443c0c2735f5b5199bc550245c40c0d3a0fb389dab920689a2e94913769134de2a811034d90322e91cfdf6b1329fc22e2618df648d173f69645e6645c931f6a727489136b181a3c22a8c9fb75416764d4fd06b4e9733b1024ea2e6616d2926c44926a93f6971f040ced3113a40c7dfa23c8fa329d2e6870f))
(br 69
(k 7 13 0x13b1f0fd4163f3b22a548e21223cd2d15a48512644e9dafd4452a1229d9dc3c2561e2ddfe03cd25614c5fb0f47d25a589ba4a819eccc4ae1e7f8912062a21d0542492a0a914e93113140cf58b030939fcc540922266ed11ec5888932744c95210584a74e21fe9bc54939ec8f409fc4089926e8147b167313)
(br 63
(k 7 11 0x632651740cf49da5645df6b126e94972244b14ec1426e4e9e51f132264d9292e4a1a76761da5c93b27454a995c3c949728996b0f28f1028ba74d622ab12a48aa726b95ccc89a0a25689c452558840cf5135491341484a04195198994982a449c87992ac53b03)
(k 7 11 0x4a4712e5132a4256fd358b323289a44813d8b14da7452dfa5485393ca95c8999618fbf447d33b0d0d3a5b1293fd261725b5384dc449393616d6f2558893126c529d5226491204b721c489628f0817e919495227b20a5c8e221d02115a0c95134152226d6267119a784092258c967e8796d3b03)))))
(br 125
(br 60
(br 146
(k 7 9 0x1fc252f53f9da1da62d5dfea30819f8fe2f52d162f5478486172d162f511f577faec5ea524e9761fc47c9d6217b3d11eb12761649c5ec2ddac70fe27458cde2a2c42dd1e4ea44a08a6c26c2819e9232de5303)
(k 7 11 0x10f25abb27a8a858a627f8b87f29e1f030fe0ce23eae9d102226812c53a7f818c51bc7a9027f1eaff0da3fa428f5d88123cff07f4092d3d5fea9162c5518a721282a27270fe4b5fe4f91f0b63ce43f90b25a7a9fc4297aa7878c504ac55ea7f08142a9d463d4b13b439c2c26d0a1ec909cd7aa76386f18e7a9fc9697a7aa3d7743))
(br 50
(br 88
(k 6 10 0x2ec43d15a790591871585319ca142733f5193963a1f3b11e10a8f63af450e1e45cff43d46105310feb95d87fa148f2443ba658f2d22e87889a2f610db319c89b1bc489468f2ea45cdaaf9fe4b03)
(k 7 10 0xc714624d034eae451aa44390f105533103fc4d522544c6ae3fc4d76638c525276ae5467103fd7d4628d0f43887265261dac710f9490f7690f27c7f8aa8e761fc4c67a1fe26bb2264986d5395f5da8e068114614715638a387894a4c4f64a41686a79690f24a9ea1e63c2c9ba1e24d461fd8f15085afbb6ae4549f95f4fe5257cb78ac960691))
(k 7 12 0x911159da322460a969fc428f525b4d13b3b09348af6870f0c540894c9522119ab9228794458923054ec0c10340973574392558898d5e2620ab127529126b99384b62a90ae69e2c513485577faec428f540962214bd4887f17aa72ec9d97b130855385547ac68644c899c44ee2643a0423c28a0aa742ac672c7)))
(br 130
(br 55
(br 72
(k 7 10 0x4f551a1c7d17270fd9e8b927b297498f0b2162e4a74545253a5cc7c9b9730ba182a24f1ce3e9d09e85a561272b39ca5fb0f23e858b929c9b26e5ca2e86f710b9b9290b75894e3fcddd212653ca44c4da4ad1342ca78e71fa4a75fb03)
(k 6 11 0x23d768905dd0e3eb9085c851216e7ea75725111f42c4c676a1bdd721171f42c13c5ca2e3f0f40c5c8fd98bdd3a42d8e712262924f5495ca6343879ee16f318188fd25130feb95d91342d8eb1))
(k 7 12 0x4c48a889a067f29e3e7ba16911ee85d6449e26878918598ea521647c7f42c98bdc4253158a42bba18819fd0b4c5d32310a2569d8f89bc7c166459ce3e42c3c47a3ebb85847a9cbb2c446549488b198a7606b7))
(br 136
(k 6 12 0x15928c7f98e9b2251f1fe0a9accdcff31d4e23cc744c2c7f93790c54233594866e4658eed12b1473b26e865264e524c785ac49d89bc2e324ee62f7)
(br 126
(k 5 8 0x2528110394881a74a79989ea9c5eb149d96d4f6069d2765ebb657412527b9295297b31)
(br 161
(k 7 13 0x1ff152171907ac55036122a1031f2f422e3e9d97a577693b09b26666f50f64d9471f4e88b28d8a2145b2f54f4117a8f8f5565491eb618aa5ab12763f93b5393b17a7f29e2a0af3b116bd769ee0f72b22cc70a7399375313d76cee3e10a9d31e172113b628fe2f53b538f54b445af6664edef31)
(k 6 8 0xe34b0c5a59630309b48a2e598c545c2c215364584dac54b81cc41cd1548952348812c5314289d262a72c6072b))))))))))
(br 116
(br 94
(br 75
(k 7 14 0xab2e501162495761629b2a646ff0959fc2daa64608f16265226532723efd8289faecf78cc4c5888faa4b19b96b3992d1367e95331136b125b117f85da9c3fac51e0fe7b4ad73031234c92358891a0288a24b32a43f8beb19b94f47c9f39844a7d5623e5064f0511f499625150349d213fc8d72075495628095790c8dfe4843f8db0349c909634b3f51f0b)
(k 7 11 0x31c9faec5dc2c2949f23e0223e1647d0b818a51264dac489a168f5d8a72c58f052166390b10b448fd47bfd76112bb22c7e8ff85a1444d127e8b11366799aa5eeab05c91e9f818897b858a03031564d87fa6f5723a88ced4345bdd52bf))
(br 88
(br 150
(k 7 12 0x1764d9945dae491aac25e2a25cdabf0a726d221471f27e4dcfe8f9940daa315fb99ec38cae3eb9025cacfe4d8a31fd768f4b84a9364bd146f26e9489529e9596e6d5c9fda626c9723c2dd224a4b94b9b57f030bb4a63e1764dc7e0647c8fa2299959032a43aa5d7e0bb19d073326d56ff)
(br 130
(k 6 7 0x5d9fcd30d3534ca126831dd8e6d122245451ccdb0b0754b90a23cbf4885b9379e9941fda6378b75f9ccdb03)
(k 7 10 0x2d22646d32c0ca5a4e1946723e070b22a8f8b926dee1eb3f47c4dbddff1d2162a491bdc1468554bfe3aab06d475ee24427a65489745b9364ac9b4b9b606bf01952b8ea145d9dcfe2226d085444cb1d9f8850fe4468a2af3d5c97416eb92889312e49cf4ca6d8586508bae48b936d33d073132b92885cda4379373f97f4d329b606d3)))
(br 92
(br 95
(k 5 7 0xa51faa38f8918a854cb4a5146529b6030315615251c567628c45aa606f7)
(br 105
(k 6 11 0xfd5da2a852025d9dc14ab73f83e8ba42d5c4294cb70a65b9fe9e2ac939fa852563ba4d1f0b1762f85d892d3e16a74789ec2c4569e455179ea9c9ea94ff03)
(k 7 10 0x12b2067fa4cf72063fe3abb1291263fa648fd0c8f9ec2c5d92b7f9290ff5f1323d838aed2b51c7e072d27e534a6c7e4e4c5fa23e9329cbb8187ea9a5c67a9140c52aec2167a29c7f244fa24e4f63e49a45fa9785c147e896aedfe23a854b4fd7b84b976770ff5d9ee7ea1616ab)))
(br 85
(k 6 9 0x89c04888f54444ae232d7faec429fe2aed33e9fb0b1464ce5a4748992d7fccca310b8ca5a9123289bf50a4cc4fe46226671d12227f2344d46999f622f7)
(k 7 13 0x40c819ef1934c7bafc0faa78c919202d3899191274f87da7b4e174508b42dee47cf7257032067aa3f0b4b88aa7c8094f0303d4912154e215133d1f53f0b6984487f3ec5428cae52c049d88b81bdd7f371038f9ee266160ea2575f2e9464cc7e5a55ca34041471f81bdd7eff)))))
(br 126
(br 92
(br 140
(br 123
(k 5 8 0x1329312e55a1448a4e90af422c910cf53a584899c2949137a1e8528d5733)
(br 129
(k 6 9 0x82a744ea8c42a9ebb0a34994e4ac7b25653a8e3e4c48128d8a53c51c7d76971762532b2ed4e21e27984712453ad312b3e9221f4a594849d2c49cac358526d72b38c7d3abf)
(k 7 11 0xa313d4a67ed34ccbb0912764e4153b49d2e27f3b51813e872128d771f2961225d102a53b6760ba768edacced2b18a25d261524e9233b76d2d0e27a8f93b7697447e5673518933b494c7d7f0f276698d32ac42cf54e2763090b3110b211268162842d7d761f4930b0aa42ea5e1f3b12722ca93889748af5db13)))
(br 130
(k 7 14 0x12e4ecacf70654e8a517e32a766b1f04fd3b49a6a654e94a06549a74a595ca485829c2fc6f3ea4e1f299589597f4917e94840cf76b2de7b718fa445845dcac9aa865bc2e3f2109da149187857eae9fa14bb8984ec5ace7034e813a4a9ce576b0e33b49c3e5216e9513d49a1425cbf30a940f65b9cc38a5e561bd3513f52c45d5c9f89a06932dcca44c38c0d7e9d8f8195269d2143ba95ef31)
(br 150
(k 6 9 0x3fd1742c9e97f0f0934ba7a7b8529c57f1f14e878971752b8589710b4bcf4f72fe3e9102663f3d0ff4bcae172108b2ecab998ab25c55aee5610ebb17f1f8189ea9c9dbde1f31)
(br 115
(k 6 10 0x5dc0c276a7314cb0f15628d768b96927b1781c945d8544ca28a54bf8188f2fe2e12b291020e6a998cf61f2b0fe21d3d8783dd2d2e2863dd2c29555a1c857617651176654ed471f)
(br 105
(k 6 8 0x40c81a770f048c5e062452185c9453e4242e062fd3d1cc45d3b9ea145f95f9ec0e1f2b0bb256c505d42a9eaa24a98a74a22745e91c628914e974cb13)
(br 95
(k 6 9 0x24c1ed2697126144bd76843cd45b81953ab739ca63f0f14622ca34e8584caaa9c4458a3aacc5da0a319ca250d7a8b2adef13256329172570f498b70a248a8c0915196f4b32a763f03)
(k 7 12 0x4753d1ee132518f68124454a0c7696e519ec7c314f729cc49493523e62cc6aa2f462cc439ca4a21cd572b09dd863a2f4859da55cd529959510819dd842dcf728ec329227351221ecb728d033d8f9291564f676a70b596f1f40ca25ea7422c938990e51b14a59569dbde6265)))))))
(br 98
(br 84
(k 7 13 0x42cff2c288a529e8949c49d97b41446568984b86b26ccf6f17a88d140ca71a5ad7290f79d97a88aac0cb03499564da56ff98c3c22271879118992b0f23fe1eaacc51181afc474e2a0a2211d38d85118f8ff4451f2964385d4ac3e62e72060ce438ed9e97f0f222f74193d28cf7538a39ef315162719)
(k 7 12 0x7f8ff89b4c8fa32e710a8189da5e1e21e9da06972edce40c85a2e8791f2b4651369a9c878464a29d73adc33a1e2ee2219c8f7381ef0f98a32a710f98a4a8c9ac98a569521e1ae331342aac5d9ee44d2e14ba4a334120c1fe88cad4e97878ff0819e8ff90a9c459768185d94656b773888c0c24c28a7e4b0b0819e9470f1212053b13226ff69887b9c506922432b73bfc4fcff43e568cc455699))
(br 84
(br 140
(k 7 12 0x21f2947c29e1e252a781cf4a3033ccd474ec4c0cf534188355888aae26f7073a068744d0227b451472953826741245064a54f0f13a55c4dda4a488a26ab7b9f420d767b8e7768bba293340c51cedb0c4c8fafca9bdd3a15d76814d574e8ca7949c3c29e1e73a8c81afc41bde5271)
(k 6 10 0x558226bd40d3a715fc948ba1e2ad222ac50606bf928f72ac819eebf0bb7f8a5bfe3ee7075276668f88ed5ca30a69e656a5ade523fc7fa14a37bc3e6295))
(k 6 9 0x7693ad313a7bafc6997644cf71074b40cbb4e929274ca17e769ef2917e899ee17f0f3de9647d3344d0523ebf81a752319))))
(br 91
(br 92
(br 166
(k 7 13 0x2428b28c9e88ba5c3c43e96e71154048aa2e9d7f89992d80dae1ed31ce2744550a2742ea548aa529e9626549b4c2763e1749d49afc4886f27ad3429522a4828ca9d39b9e1f2b0954584293b0f8283bd5d2d25b01121ab89ea0a58a161f2b69c2c5f8e74e88517e42a761e25449a4443c8ad3d628512b42a75a61948bafc4990a8acad46fb)
(br 146
(k 7 10 0x4ccbf25242915a4a5ad3093a74850da4ed2440532175632d69c2c4b4bf2e93e1fe5fd5d464050b5245f8b12ecb5a6fb12780962465da4ac7dc9d3a29cb1275a648cfb51b9c8096252d3e0872dcf5e21fe9fa8dce2753f0914ea544286d0ba953f8f14eac5a612951a4c48ac4478fe4590e8b86994a757f03)
(k 7 11 0x49a3ebf22e8aa02d310545cf645c429269909380c14bf4589ea1424e7ad309d15d26bf95c3c13ad33d858a7a4cc3c2747f8fc1656e704586542c161f0b08539ec6414b62161e162852328b9154a6562757e936983fe5687a2e9339c2d91532a1546fb)))
(br 98
(k 7 11 0x267252624dc3c21e12fb39c0bf8bcc69a1451792c0c7385d9ea1e606fb1f655e1e81bc440cf64acfe14652e70e79388fd361e3c42d9163fc5c2da9a5181afd3a81136206879944990aff7d8ff43d031097da15e2b104d91640495a769a798783cc3d031217f8ff3faec7f90f32a8df623b03040cf54b4863abb10f9e8fb2ec8b90a75ce99)
(br 88
(br 122
(k 5 8 0x21c7f4aafc20d0a328ff4ac3c73a8c3287f2151e7f8ff73aec43cca43dce40d7e9d)
(br 128
(k 6 10 0x9122e85a2a4b6061da96c9cd329a4454d96c0d223fc9ea9a6554873a9a1dc65969da7f5da5455d277da1e43cbf8f83c8cafb34c43cf245df6bf818652fc81a6dce9d)
(br 74
(br 105
(k 7 9 0x2727f10a488fe8110339cfe9d26e215022071d4e92d7fbec1393fcae0a7fd247da2e2fe064b47d92995d361e22f2d7fcc48588aa167f23b29818e70cb034e81aca2329fc32a5a831f6859dc4fe2a8b903949edff25)
(k 7 9 0x215111f74d27aa910598a740ba91b9e564161639c429cf3729329085a6c3df67f0bf17f2d9284db9c3b8da2eafe9a1dc7d9fd5224abf24a989949894927f319cc153b03081aae65092c5e5aff7d84a6473f2467f2524ec7c92bfdcebb))
(k 5 6 0x39cbf09b73aec4cb4c28df669a146991f0fe8fc0d7e1035fc25ce9d))))
(br 74
(k 7 14 0xa329c206fb39cba7f095c0d2373a1e20685a1f4d474cb292628090b4194b07f20e5a7a8f592aaebb1263fc3df628c7d9fc4c48fc06663b6568b01766280ccc4585d3fcae9abb7397e20292bb44f66623a80a4b3341aec1c64a1766280a4da6ff26238845afe021ce87d852512938bd41fe06699f687cc4a29d)
(k 7 11 0x4f49d0bb274eda597e3b4034ca4ff035fa764a71081a757f011a68790e518bf528871a63f90e45afd3af52965197e3b50b888a311f81a2a85ce4455297da1761217117a851bec7693ad31da40d3abf928fb08bc2da60ff037d89973cf6027d)))))
(br 136
(br 94
(br 71
(k 6 10 0x34c4bb1409f8cc4dda2331309b81afe0291087bd6420c5465161b576ab1164654a2171931499c0556d38990f45455b143f923015fa24406068590342e5a2ed5640d7e31442d2ef512e48c061eb1)
(k 7 14 0x31cff2ac2ad1f58c3c3fd62d30899eeab76963250f7768ab31c63956f744c64899ee54895a5d622c458b4dfe3dc4fc4c89aa422477226654bac556c50f7638f72027bc3d561da8089fa27197baad2243c0f2654bcdc3d61e69b1c4061eab589ec31c3d5630f4184061eb13dc7b9190629ea44d561e7bcde167322685b1c90a5696bfd2e3144058e7fc4c9fa1e25b017fac5a699))
(br 98
(br 118
(k 7 10 0x43cab08f55aec39913788971ec89a147b84ba561ea355a24428a68f66521e85a3c4792b87aac224bf8991343e56f14b8d343cf151ac434e6e44c92bdde21338cbdd1343d5617e7ba1ef112b87aad46a9)
(br 142
(k 7 10 0x21e8555ac44b9ce1cf2b2573755a645597628c429134dd46ab448d31cebb146216267baad324dc879eeab13b4dc5fcace369549442ad4608b999eeab11355a8d3244c2666e55a8d52156ff3dc4c957231324de764c5570f21e7f9373fe26d3589942fd465589b957133dc9b956a35482ecab9fc4c2ed2e13f3755bdd3319)
(k 7 12 0x12e991124caac1a45121e7baacf19b9032acf1898d31fe87aad32a31ee194ff2acf151aa41ce69a654e17e89518d312e69995624c413f37898a3879fed3116399137fb9cbf5484ad2e51ac489a4aa97883c48f28d5689146214a378ac4db4d)))
(br 88
(br 74
(k 7 10 0x3dc93afc7a94342eaa11e91132a910a3d9b4cb0f05dd0ce62655647b9c2adee44c3dbdd2e2647baae462ad3b1564ca62a987c7443c879ecca39d0f4790f21e7b1768f55bb44adce4ad0b4b9fe21f31558e72ad321ee4ace6970e6bf1eeab3fcf61fc55a5cbb42d1f2d)
(k 7 11 0x45d4d1ee76aac43cda43e3a48cd339dda791a643cda76d5434cbf23e062a61e2adfe18c8718f3b10aab7bcb4969ce4fcff698e734d0b2521e968e7136d30d342cca0f6654dc3c7392787bb47fa9f2d36c047383c854aa33b32c3e3af5))
(br 81
(k 6 9 0x3b4650ab52919404ba3c4ab405da891ce157334945fa1e7fc065a3fc44aae3a76a54157197b88fc654e47c8f94ef5448f12ac5f956f7099a770f78957197686b2ac739a61130f55cce027d)
(k 7 12 0x1193d48929a8e91d115226874d7f889454bb1eaff738bb55a5447632474ff3c4ab44c4c20d1987919789192628955bdc3dde2225560ab9fc4c21de255bde32ed2260fb197b83de5a950d31fe261066b26c218ceab7b9f60299)))))
(br 146
(br 81
(br 98
(k 7 12 0x1a678a325fc4c2ac8cae67e5fbec504d33c4fb9e8ee5fbfc589e22c4f1919ee10a3ca56b110a5fbc6261c4215561db3f7d92369ac41dd2b5c88558bc5ff4912b69a3227de23c57e1e36f13a5ccfc3c552bf1525c8b978a7df63c4bf7bcec3fd7f1f13a1fea9232b91f6b14b85d1f57e1fe1ff45549733d1626d1727d0bf3ca75e303)
(br 92
(br 105
(k 4 6 0x4f5cf131cf172665fbfc4e9622adfe4fdcf23)
(br 140
(k 7 10 0x2ac809262acea2adee7689da06f14ea7c3e94e5d8ab7b8fb25af739dda13e81bc4e74ed7c948818a89376929454f707189bb52e3b5564f49d3b5cf3f1ee3ed133ddda4fc49c5489bb455bdcfa13f899ee8ba4ce72969ac0d3abf)
(k 7 9 0x1fe7bbc4e70bb73cf4424fe7fcac949ee3c5da39c932971f4e8a0a431f424febf2064ac81995f63fd564f481a12657391f485092024ec0d7e25691a66ff0639ec0de3352528aa024b92d559033dc1d5ee76a7c96a063e8f742bfde213b8fbdc4ed4b8fbb57ea9)))
(br 88
(k 6 10 0x34c7fa3e9b1ce478e77f8e78f9943ecca07f26ccafb1153fd36e72e8fb06573a6d3af525a40c2765276cfc3c92d3d50332a3c969eaff7d8f527ea588f3fe069b7391339c73bfda671)
(k 7 11 0x789fe9734c4b5eebf3a889bc48fbfc85769c41d54e808bb47c53cf5150bf3fd1f48c04ba6511d17f1f3dcea8087326efb34c3aafcab92e5f9a6ff2e91f226ab23e96bfdda950ff948ff768ab3b4a7488bf0bf8fbb47da9d023ec81a7d1f1ea8fbfe020ff81a9c8a9714ee267fbb455a5a44e764dd2317f3b81bdde27d))))
(br 71
(br 88
(br 129
(k 6 11 0x1fcf121624e5fa2a80a165d0ea428f2bd3fa5c1ec45e7afb4d49b42cba2fcfb42c9b5ea445f8650ca914d90b26cafafc32abe8bbec7d936e73f9e29d)
(k 7 10 0x39c24c32a152d7d9131da45d3afb73895b9e667f1fe1371552c738e72468f277d9270ef4924e62af41f67f93b9e265252d0ee7a8719697b4b85a5c4d8f52f4fe1da5ed5e1624e55c2e5a1c43d4e3210f2196ae1e5ea3fd17969fdf678aec78a1621438af455d434b54b85bd5f6c7))
(br 92
(k 7 12 0x10b3c421632fb39c2325d89a5c8192b7392639c2467b032eb4c638f145a7c4a92b7d83f94445e4e81cadce50444d7a7382ea4606516982ec4c899f669d5c69a4c4ccd395b9c998d39ec0de21c469a4c7d92e2430b44da6bd13d42cba4bc0c89a0699a4227b9e329d2166292e5252d5d85ec2c42d5742a5a2457b2369aac5585e84f739fc24cff031f63fc2ebed7a24c5d81b4d3abf)
(k 6 9 0x44ce740c5da0434e060f695c0c7faadce99089a74e23fc699ce34dfec59082ed336998e871ff2180893a06bf1da40d3a1e616d310169aad22bd)))
(br 88
(br 127
(k 7 10 0xab87763bec81976e70ce3b97663aac7a8fb1ed7254832973238585d2567daf58a3ec6d1ea9d0da85cb4e2970fe6284b9274f388852f5064b52a24c7397a83328671ecfb42c42cdaab3b81c65a5d1ce819b432af536d3)
(k 7 11 0x1b4bb31df67b8c748cf189a2e3d4bd39c34e471726a515a70327cfc858c521681ae6464fc5552da3a5c629e5f64251710a48d7b130bd3892a4b5730b0e64e89348d2d5cc0da651c3693a931ea4da13237391720c93256e70a7031dde27f0c72e6161b47b24485d5cc7918a1aedcf1f))
(br 98
(k 6 9 0x39c8c8ab9fc3cc0df61747d275ce811ce3dd7a1ce69c5cf73fd0447e967bc047d9563b9262e449a74ab3feae8f89d1729351cff738d309f69d1c4b9ce69bfd7b21)
(br 94
(k 6 10 0x1ee4998e7f9729118e7f885a5cd35cc847d9ce6988c9a69348ca41f70b08348a4319242d35c89f0e713ed3b0c4cf71f6739a72138a7469952488d33ec9309734cbbab98f23438933fe4248def01)
(br 92
(k 7 10 0x11f242bb15669c2c465e23fd56f7226465ef2928225cab34c8590b7b8d381d052225c7faacd31a63fd76e790869c0c81aec8cbdde33d04665b0b34e9640e7a465ee464ab25cd312e5d9a6e790c044047b849c2e43194b913127217d8f707f899197bd5c8c8ff03788959fd19739211ce3c6063c62624ce7909fc90bfda69d)
(k 6 10 0x752269e8f17b995012543892a2567a25cd3809744b889bfda63f840df6699e33d538ab06b26e06f17b8971fc7fb4c69c0cf7809f478849a068fc4cf73891f1a64b8ff033e9ea9d)))))))
(br 98
(k 7 9 0x23e653dc80929589014cc0c89aac156b142b4c0e26989a061039b9748ba266954afc89a2e127174c9030ca5fc4c3293b1738854a7cbf80881cdc498ba76cfd62fb02fe63038b88f2fc5f88a2fcba892c626f1)
(br 84
(k 6 9 0xfb131f65387f97626b12547f9562ad4a0cb3711f45e5aff2e92d4752b311f629d1f3ecbf8192d2fc2872938c75157fbd45291345d1f1328bbfcba7688ba7c89a2eff27673c7cfb01)
(k 7 11 0x4147fbece74d444d034b855cca8540df629dce7f1ce9b0ed275fed312e44de2739234dd1725a73d0df640c53b9d3622efb44c89bfda73d1f622465738971fefb23e7fb9ce23fd1f0e78f9966a4b5051fefb11e8f9fee74d9a701))))))))))
(br 116
(br 133
(br 105
(br 82
(br 122
(k 6 9 0x6f559e49488fa09c48a8ea2669ba53153f8852527fa0a049792913e898d92f13e1e4ff378ac4425f3355c9226e99c34ab549152670d428da0ce5bc3416e811c673292528aa3caa935b4c6cfed1)
(br 129
(k 7 9 0x46427e3288cdc1febe2b53e8fca4a792e0b75b29e533f85b0a7a0a22534fc6c94abe46d3e0a69f9394929c6746e9e2831b02dd6cfeb78fc342524f60ab121b413fae4246a2123a7c3519256fda09470852455b37888237059ea526d1fc94a45a28f)
(k 6 10 0x22c459bc9f1fc20c7f27e3613f1b2372fa48ab2e423cc64fc6eae8512f868389632f5c8d147a4c09a8b2529f5b868a7e371f176256569fcbb075908b9a8c7cd22833d1d50a20a28cac48ab526fd)))
(br 138
(k 6 12 0x6d1fd1e5bc75051ea1027f4695516f1b5334787f4fcde220fed182ab440a0ab912f4de22a90da0935cd3cfe0db4f15a5c8b92054e46cb74a9fe06b1)
(br 75
(k 6 8 0x23e979d41d48d9aa229111f40d022d2fd4c9012460ab92ae88a3e2471b4bc31a563bd5c8dc7e0a1bc46e0a2e64a1fe1b4f105b4836994b9abc7e06b1)
(br 145
(k 7 12 0x40d292e42e4fe2026d44488bd44469b0347ad43f83bd251f40d2a1033691b292070d10ab949ac4a7a5e2548eae481a4f0d49aa45da0620499414a694582c3482ae48fca5262051112268c1428a522460a544b74cc0d1ead077a4a2222488ad4a90bb4a89954b45eaab07d23e1f606755a8469455362289548a8a2290a24449fd5a9f)
(k 7 10 0x1624bd5a4d5115497c8196a21503589034155a7f236559115490556a7c20649c155a5aa3c538f55591f23e49c14378a7254ff035890111f80a1ab113384a1a8d445522227f1bcab2228f5a91f4349bc4488bd455847c9c8691f0348c155b4d)))))
(br 90
(br 75
(br 58
(k 7 10 0x33aac3792f8290191b54a596952dfa46e0a8f21a8d8ca414b12e8830a58d9dd3209b2b1ddab1f0425fe23e6a89808ff23d62bd071869fe24aff13d80b56ae05da49329114fa49c44c86538d04a79418fc063618c4f2da82ac45888b0ee278ec6338d0492a4650523b6c051f03)
(br 88
(k 7 11 0x12b4f2362e91b86c7c8da5291a0695bfc0b28d12a5d3b8895ea3c8092aa4abe49d1b194fe1de5e41511212f520288a1a48e0a94c0c4486746af51f6720a21b058fa221570523cff5e92b4a5eb5107aa3e831ea1bc7181a3e962344dcaba69748194d7aa3d2b25)
(br 68
(k 6 8 0x145031ea80a343fea240e02990419dea28190380b545161aa6a322651711041a26ff9091320e2210e7d07fd2d239ac2602bd)
(k 7 13 0xb90df6707f9568d354998897b512020daa51a57218494a569e944406068897469488a535481c14e240c5ea232750c5c9ab57137b7890a033d132a4ca69f1b0611219ea025d44532264711b54a8fb3848c44d52f45e9ab3d11148ca4468916a9325ec064a294d5264bd23f050d5888ff3557aa1bdea27f0d26a87752843b545469a1446394a94e21ea1957a832061c5117a86d5ea3d32bb))))
(br 89
(br 63
(k 6 9 0x14a693d47fc44bd11154bdc34929434d5888a55ec9c91a767a886aa55d888a55ec6c237052e94a14a512a6822326f21a6aa5292c8cac9526acde2257c6a9418697a3567b230a59ecde0303)
(k 7 13 0x12f0ea13ebd939cc3b97a20a349ea889bd1207ea1a4f49c80aa65e7f9dcbd3aa2c778809bd1224b594a5710e646d174109f27c04eb030615593e495194a44391741818264c3417a8ff184388c3414857a26e97c34ab4a477a245ea1a4dc8621aef3398622f7))
(br 82
(br 93
(k 6 10 0x17a7aa0c7a97abb9193d506202792e4ee8b0b13791121ab14186f4a48fc34d521a95bfce22063b97b4f47cff80921435de9b1292f4459071133886c4445a063bc05aa202889bd5689)
(br 129
(k 6 10 0x1c501379013fc6c5c8de1be368b23629891124e25ca7c809160b6b14dadc2534b3a8750ea912028945848a6a58cdc3894f57c9b1acee369015ec8cfe8f)
(k 7 12 0x444bd0ef3fe428097a40552750ef90a222f602892823d42527147af6721fe6a99c7fadd527f0b9226420ce89809620ee19d7b012822f6027f2c672404670bd88941809fd531b0bd101ad9d4894588fc1482d6c5ea23233fc9c5061a94a424a5414857a4a5ea1ea830e29b2c477a2622f7)))
(br 68
(k 7 11 0x40cf71031f845cde367f0979debd9a9fe2a48b8899c4dd275e84066a94d2c56cde068f2127aa0a4884792c86a3e7aa066f588992f6420674591ebb49c4591f0388d3412a152bd80c6c80c9cf711ebb3b8f7778404ea3fa6c3892a7791b55e028715958a2280a3e0723)
(br 54
(k 6 10 0x88a54888bb253038088d2f4e29b1112f6021d6361294697a3ac0606445ee9f04dc4440536bd9389ec0606254651fc46cfe9b17a406067aa3d7699081c3481c6c8197aff4d8870ef1b17681add2ab1)
(k 7 10 0x5da06ff5ba543787ba34eeab1ee1ea8fa5576222a915a992228090d58a529581a1c3f87f9384aadc8091f49d57949ac8088da08359f65275818a92226f52dee9f07f8d84c9627344458af64e44488962f512b4caf57612918533414444353d2dd330120a928775b94d2b30d4aac6068f))))))
(br 130
(br 75
(k 7 13 0x48c59a4c093388c25b23eb38c27fa082e8fb5747e020fa9348ae44994a4d493113511572330929113230e66a91e1fd732725e5269e52c6e02bd12fa583bcbc48cef4f8d8b923c9593d475129c9272346d4769e91a145ca4eae2d32f24e514b997a4c47a9e1334597c8d7a26e869bc868bd5ca374f02461aa512323afa3e062e4abc9cb489ea6b693bc6c288b949c0e3eb1)
(br 93
(k 6 10 0x49ac455857d37349fc3e8f223c9334d5d5a2548510a3fab44d9266d58c545e95a2f6022641bc9ba3eaead6884a9dc4d9bc97aad63230790de7f5c814cfeb980893214891721b48586a0d62a5)
(br 69
(k 6 10 0x26a55af424d0348ab40df0311a6aa4d222b572126ad68c541be5e5e85ca9277214bd8d87f3bc6f81acc49d035c93917b278091511f034890d23c2d2891fe76a48498fc6c2250d37c0da2a5)
(k 7 12 0x224544b7569aa2c475145729dc545bacc47e1a47a947303ad242e4b12b4df3b8a842975662c47505c9a3493aa164614e6f23c2348326e91d250a7f52c6c539262b6464a49bc5456a7b235b94a2b4589b486a361fe6eb321aa5468a707f9191b3bd378aab4455235687336ac429c938683b47a94df03))))
(br 85
(br 93
(k 7 13 0x88d15333dc88d5c2157255c429ea88a3b6958847a04890afcbcff23d0258913695ea5cafa5e11eb17a8b12af1177c545ea0207d226d2ff0a928ab4a2c79449bcef8894f4bcef8c86f14390bbcff041af6522f47790cbc14eff3bd0a29c833bd7a2032f3bcee7ada682a529e2c4972948521a56c444baf65e083589a2f52f5fe1a258bd51f23)
(br 75
(k 7 11 0x1faa93a886a82469dd634905b58bd41631d4a5fe204475023aac68a1d4899092f7eaf424545889215e847af444c444bcb6b17a8b10f53a91d10a46d24f558848692755ec8dfe2f5fb1b24207d2e4895ea7ca4a46ff8d8b90c6524eeb10895ec8488a445ebf65ef7)
(br 123
(k 7 11 0x2e45eacc21682a51116a89f5ea2427e2a15a731623bd5b15889252aa2b51b15111568ad46c8d1942a4492a322c5ea1128d1f6222257a0a315224a58e8a5125434f5445672f1233b8ceff99846c551922a44a462263311488ff295faa9)
(k 7 10 0x21448d63110a79fe7758a2a21511162f55991214a7726c48acc1de4659ac4cea91ea1a25ecd4ef1bc15277a0bfd6623c478f57fd051911e2a4fd3fe828cc6d4a0d17a97b1b1ea4ce23571ea5e8efabc65128b))))
(br 140
(br 75
(k 6 11 0xa507abdc4cc0e6e294505113f9228d053c0e7a998d9112075f206998689b9fdaaa904c9ce8a1fe36478f740e2223c9796c29d323dd03af9fd0226453a0642bd)
(k 7 14 0x2cc4c87b9671d3a90d6aaa45d966bd11611e7f7787f8d82f50286bbd7646c48ca48da5f0d7ba942b477a65661aad10fe815287f4342ce8268bbc4485122468acca5454fe29e77ccc888b3a09fe1a14a44bbc8a9125994a7f6ac0c1ea832489caa323454fe1673386bdc3a8b353833a0d1222441a94b33fc6d5222aad054c45ee27cef81acc7b8544ff3746c7794f2981a95228d))
(br 75
(br 94
(k 7 11 0x1e4810653b85f1748f40ac42a4be8911e750a92c4b9978810ef010853b8b949606b17f880a253e5b2a22ec612262227ca52e60247c5ccbc929019aa522363aff589b4475095c8b91945cd04c2173414088194d4325256cbbd0ca4d3dff1b23d6247c81d3e221aa47c9c2e4a647c0c4f5497f949a7c6e027f10253e366a9724bdee5551353c46e9f3d4adff21)
(br 88
(k 7 11 0x11f032aef5099212517ad1484ae480a5240d15236a2bd481c04bb3d03fc6dea1ee7723628277ab9d442a65ff1d0146a28f81881a3e4e8d8a0c0e8a49d1b11e264cb0348c348fa22818732068fae421a77948778ebfca22af1d21d2923e81d3412cee3fd2699329b481833c0e1a1eb572465213294d3e361dd1e2969cc74992ae48ca5fe8d)
(k 7 12 0x3fc7fc052110380903a69015357657e5248424cef014ca9421b036a8a50953f903434ff44a3411251a8b569a2350e24c7f4c9031aa49a3e819ea7f236296027a9498196c9ea1a46a44eaa901b4a7294085d9274d4a5aa45486d449ea9b01243295283ba067f24c2faed32b9)))
(br 72
(k 6 9 0x19e53034dac45496221d5a512367fa060ee1ae22a92b47fac4e640d1b21a8daa48891549d0394ab4feb311544501a68f71fc6887f56c0e52a5)
(k 7 11 0x498e7031aa2f51d7fbdc27e3619c771bc5f13544a7c8da1a878196c0513464aff4352646c27c350e434434a7bfcee7a9cd67331de939ee2de0657c598f528d34bd3290214b5149c529eb3386909445aa2c5412a28ebdc3d66e3d4a5a4a9f337f8990b3a7a1c44af6367f))))))))
(br 127
(br 145
(br 93
(br 91
(k 5 8 0xad132d12c43689b1b5625494a1e55af1036a0d3625282ac52a06d478ff030fe41bd532b5)
(br 84
(k 6 8 0x534ff0314a40cf53aa6c1fdea991574ae3a56a4c3d54a3a8f54c88326d7ab510a1e2a51a299112b17a97aab)
(k 7 12 0x12eb9063cb52e4a932b508540c93868994a44492b0596ac427a5641606a50b14b8b54c94abd17212e969d4419b423d2ebd588832254a16297294992064065a2657a895a848532b5568a50f5529629725a106995ead4e3351a220d622f60205b36ac4ad071819eaa5788828eab12f52e10534cb48692a1d4992c64b0325258932f50718090190af56a9b)))
(br 123
(br 77
(k 6 12 0x4b4e24a9d4adc945694a4b56224ab155823563254c84896268c9492a436d1eb3d27a3ca532d3a8a4c8425d63255ec6c2c65a2d4a92963e14aa925d7b0114a3c424a7578bd552588714957b1d)
(br 84
(k 6 9 0x2948d24a8e94449892489467529646a64bd1ea3d63a47481cf52d24a346921f67af54c97b1b24a224b38e90112d58c943a91259c74ee495015e8989d4a4ac41d662495e258c75eaab)
(k 7 10 0x2646a93512f295883da5ca18f6b54ccb425d4a1ed6b4d1631d2f42067aad4ad3d8992f4ab8b52c5ea5ed0e367f05ea5d625a8ad28cd62c4b516b030b19294b948ad96c4c13959b1ca3afc74f65243c6ae3d458cb6cf431a24b468bd68699202bd8d825d62f5494428b19697b130a358c75568d)))
(br 128
(k 7 12 0x2a57a78a6c1d42c51a1d5525b26e3e27ca949a5c05b52aa4ab9992d0891ad1a549de1dd371f11a2355293a5a8c589521527f96830a6c97059d0d2e7f0a53faa57b1b0931fd721fc3d9371f5a83fcb56225cab033a256a174814ba6d7ac7)
(br 88
(br 153
(k 6 9 0x11e3c4fe3bc449ea56a35466b1e211b493d52d2f5531b08d818675485b494675a90d4b4bd3d47abc4fe16c86ad4524ce8d51a6c3d5464d8a4a5ab34fc6728d52ab)
(br 143
(k 6 8 0x3d8b68d2a49b03ba242b4be8d13697a5a8c4685f5182251a5b212868a59ed2b969c52ec70a34697e1ec9b5a84b6a27b25a94a6d2f03)
(k 7 11 0x17a82a5cff3f0fec70f52f5524b492af4264bd4b89978bd4ff1b0b726d2224c929fd2e7887b23c26e4a779fd6a3bc49adc779727f82c0c55d1a40d460975ec6cc702da6c254f6b75a8b726d0d2b48d48c0eb61e24699d5711a97089d2d1aa30ef3697a0f74b46b1d2610d4bcfc3db1c9e95a96936525594e5455465611a911574dad6b7030bdad856bd52d12ebda1c6cff29)))
(k 7 11 0x5c95756c0c0f3035f8489e28d56a8c4ac5ca7e962e606970975c97ac70ad294a98188d17e2a4ad46d2d46638344a89c606a512b38ae495aa52e07511d3ab54bd54a5c2628d1c46aa3aa93be96a3054a5ca32f8b5262a31524da5cea2945e91aa9a8c0c5ab1d131f)))))
(br 120
(br 129
(k 7 12 0xa51a28d14a5b14a9b29a8dcf44d62e016e7e759acf63644c8bcfe5a2cc9792ac42d69a2b5252a32b888b11624c94aef08996aa6264144f52f358daeca68a92c64a11a54cb62625aa90ea4ccd636f711a11a8da2c8da5d4a27a6d1461375b48a356223498a7a9b8b192cd4b75a814b7ba2e275f26e2ecb389bbd5b29)
(br 141
(br 84
(k 6 9 0xb1059c7459cf5624c5ee851ee5d943448ab47563112621122254e2adee8d9a8750fe29666b1112bb0a59d662f78e828e6a750eab10fa999ebd44051a6a8b1265672d)
(k 7 11 0x4c94abb1564f532f740496a4ab1088ad4ad12d4ba6488a52a57b859cb511538b327e4a52d7a9669706d224a52d96625dea9b10a4cd2988a5a4952d4a5ea8d58d0c889ea1ead12227aa94b57b9110faf55d8b315b4bbd45984b975ea9b0ca26a56928ada4a977aa356335))
(br 137
(k 7 12 0x12d445526896cab0a54996a08d459469356ca44b894a954612d475122d9668d12944966ef63ac45488d2a5262c4a996c04449a212d449a2569eca1a2cfe1627703d956b196a24d1143948a69668b96ab51a49452cce51c74112d54588955cb552f7222444fa9685a8895295b1115a52a4dde0ab44c444752d44a4d52bb)
(br 149
(k 5 9 0xad22e1333f9462358ef58e84bcfc92cce22b111d96851aa5ea2d4a52a494bbc3ed4622bb)
(k 7 12 0x59a4d4915a52a624c65a152a72c5eb170b3548b35889b112bb0bb2c512598bb22c45d0d4b654982cd32b9046a24b2ac22ecbe7598aa4b1968a504cacca52d2892caacac217c51b49d5ee26e98a9576a92d22ed4a59ac5eb1d08b1562a4ad45d0c0c6a95d8b52b4a945cdd1226c7f0b1928fc55917432dd662ec8b5249495645d0c458b75dcdd4b11)))))
(br 130
(br 93
(k 7 11 0x1290bd1dead436533714a4488968a621165f2627f5a88916244a94de56d353f49b4bc7c2f63a0ef9fc46520be3fbbcb712a29a7faf8b7a5ad44d94552d4a6f1fa978fcac9f832ac42f6069fa24d1a889fc445a97244cc4226729fac49fb45de345fb1325a15b44984b115ad19a9fb1b)
(br 128
(k 5 9 0x12f4b31c2f45ea72a52cc25a7112d2f6eeb33f92d8fa5e871b)
(br 143
(k 7 10 0x112528892c6620b195a3438a6c4ad7253bf52f4b0539634b9887ed2c25a7158cad2ec70bf9a8b529c0ea38da6861849104d3ada66ab14b82c52e711fa9a96d4b1b1a2344915696a2e41b522ad122a716a28cb536ac66214b5187f48a4c4896ab15289a9de7516252d44b514a244bf3bd5a4c56a8b1621626d98a8d122947eae45e96a891a22f536a70969ed3526cea0d1ad9ec4b4e29ba8ac52f03)
(k 7 11 0x1bc971a248c6c639178182f52d4bd0c53a6e36b10c75e8a325e2231d2612f4b2564d4efa5b1e2625d374ac0feb1126b795853a44544fe53a5c4dad67f0d145958b50a32452653a3453bbe97138194b55d3f0915fd6c489464b89f966973fd0c9f9fa444bda1a9e3729))))
(br 95
(br 123
(k 7 10 0x44aac33a4292a6c888bd0bd8e92d88aa5128b0bd459114750a12d175571110a1fc7552b326e4de2222c9b8fc0c3f6622e492ac40772ecb566a95588b29422516b308945a4a975e8b4cd48ea6a2a5fb31081a95364f51d548b3468a97ed049884bac4a959cb4eb1b)
(k 7 10 0x972368323a5e8a92f65a710a945a07371721fab94b8b714aa399851ccd2b12e52c7e0693059a6d7a235111094446744af55211aa911fa5a9546294225164baf45eaa6370123a0895ea6c9112d5994aa908fd052d3a95b09b3ada57a978d85ba44a9112495225aa6c9485b46c9b8fa5e06b1))
(br 90
(br 93
(br 94
(k 6 9 0x3c9328f11ba5a6c3d5062031b4da944d889a0d3297242257513bd358887f222a989880a12a924280a6cefa581f66a40537212623ec465a89)
(k 7 12 0x46c2c4d5448a8a652934c4c26c976a89b25494a256204dc869a94d2c4a4fa86d054a2434b4b5414cc7ca0a660e329504a0ccd4a4cd624a636f508923c94cb56212a4c9ec0de714da94af8fd4ca5e830312e56898ccc3ecad564cd2ba68449ea95d44ef0a944d342666a225de2656ead9b8548a8a249b34d3477952ab0ef15389d447e3bd5134a665b11))
(br 88
(k 7 11 0x9aa529291712e9bc960614b17266ab4de22237291033d92f257aa348d9ea3bc3d9372581cf4a58a5a09338884b897a8ca452ccdea2575952c4ad1f3d94b4115b4d8a55bca6070d033a25364051f44c1fe57374baf4898f51c63628e7ba662de530d0bd95c45139f895c4d1712e1c536bd2ae632d)
(br 123
(k 7 13 0x11f25b1123e4dc5ea249b112ab88aa486d2c2a6225e89705ea25524ba2c4d4c22a512ab969314a411a389524b9dcea44cb444af697130ab599524a444af4485123a87559a652e11ab3166a92524c859a665a88a5e82282fd4a44a57b010fd3a9eb31a5c6c98a3650529869292533113246c7b26ceb419289bcd62303)
(k 7 10 0x2568da5c40d17371464853222c9b5e9316a84c52e8d18e9b94d2c6388f97a89a5822c9b52d049aa532d1524d9131116652863a6cab29619d528b44af666505112521dd332d09b599432652e54822cc744a6c26ca547d1343a5af63701))))
(br 85
(br 150
(k 7 11 0x222c70b38d848a228d89bdc778a6c85114caec265ee24242a6576b92668d81d6631d4441dd671b0ee28d13137b976a91314492e2369723699b1c99aa6021671b0a94493f4bc4dee25c4455277a2576bd14611b7acc41ec771ad0a39acd8e46cf74b824636974d89705f9885197e7e89236266777bacd52b1)
(k 7 10 0x4fd4e97162a31117795289aec2b51a22552f70b151916428bb3dc113115197c4691d177115299d533313f518599ea8d639210997ebd4a8c45762ccbb2c4588a92c5ee2ec54ac50b491ee80c46361628d08d88aa42156245858a140f73ba35631154acc2a5ee538fd222a95da966741))
(k 7 11 0xa8aec535aa1fb3d23645ca48fa269592b44d775140532b91018994b3de3a47daa47c8f9123ac75113569a27aa73dd014caa42ce264d5762234747d519588d2a4389eb698d84dc7ca3a3a8fcaca58715da5713af886cfe52b11624de22202a73dc8fa027ba2c4c91258aee2622292ac65640426ca9809625b1fa4dc849e844c85ee8089b58ace36bd)))))))
(br 123
(br 136
(br 145
(br 94
(k 6 10 0x1fcd7373551b136c707f4dafc4c83e9853e405252931b112d531d36b50b12250a5d846afc9b23a99a2552ab17e5d927465438d951559014953697)
(br 85
(k 7 10 0x4bc44a7c4dd0a58afc2d53e5fa6c5455b1923a968b39292d1f6a213e7e146894f88d22446ccc2366e0fe9a9110a44a8d7ea9073214a29842ba44a3568378f13dab4850eea3588ad2347d5a92d29a96ad43ba8d52ef)
(br 76
(k 6 10 0xbb08e9949b7792e244c72768da151ab10469acbb9ba36544b178aa41fcbe1fe267789131d1aad136495433be5a5692d24e549de4dd34ca0ef589434dd341fc9ba2a9aad7889b2ed8eb5)
(br 157
(k 6 9 0xad2d435936a929292cfc3548ab1d1b1f044936f158826e8a63bc55a3c5521dc892b49b5abbc4b48d5895a5a8ad40c8e95a8551825b67419464dc6d52bf)
(k 7 12 0x46ad4b10bb9b9e21244da7e36a90ef2a4f1234be236a2ad05f936915889b5a80d29b2ee86b517eb19693f4b49f97e77d445fc6c4a9de9b2ed5b290a3568f15a827cca7a95a5fcdcf154828cc7469e2ad2a293ad4f624af108d588589b48d5a8ef56ca5360e250d3654cfd774d)))))
(br 120
(br 86
(k 7 10 0x97a2c9b25e4da32ab05fc66529994d22e4e2ec8b9bc0c534de4fe6e464ef55c4c9b93217f43949571b2b60f73f24f15a493f8981853e8d22aa91165f93e7f9b856cb69b95616ca6a2cab23a249b956a51214bd562954d9b9eddf3b)
(br 88
(k 6 8 0x10a44aac49e1a2ee6e92c0c9f92977c4c2527fa785f9797f1b0da234ef3d8f55292f156ef0fe779ed1253c3fcfcef4d87b2242461a9ba957f3b)
(br 90
(k 6 8 0x7d0b32689d91394a94fb5d12214b33a884da349930c34468a52a4912689b26453c9a8d94d343bc9993ba1a268dae852d444cd3b4bd4b45868a197ebfccc5f8de77c9c77c4e9a89)
(k 7 10 0x1128a956949f499a5e94a275d1569da271d08d598ab29a5f23697a668b2682770d428e225f3b3ea96a211a43cdc235ea4d8a55f8529fcfb3b8a817e3687266ab11a43933a69132273355838d3d2f2fc1fe9aef9d91d12a9))))
(br 140
(k 7 10 0x5facc41a94418bd5fa6c2b4bd59885528b322552ab1433bd164fd763bc4495aa9cfd571313345899c35294d81f4aeb55dc0c5a97a0872f9128d041984639568946ad417e66ad988a90ba1845fa251ab526e5597ead112bd598832acbd05d94e7917649aeca49493226ebf5e8bf55a254b1b)
(br 95
(k 7 11 0x10a54a8c18cbd54a2c9497a9b10a1133754aac5354611259ccd374582f65b334dc0c56a5a2449b13326a96a4566224b39baa55622cb313744a94a4a6e975ec6c54828d1a3fcdcb10214a28b28e6ea98a846d1ab11494dd22ad04f4dad4a33d86acc42356a5ec0498ab6418b52f603551564f94607e55cc553374491b49c356a2588a980d042ad5223a3da25463fcdd4b3b)
(br 90
(br 150
(k 7 10 0xab08937957332369da5e83097acc59aa66689d440899dc0e6e12e9f4fe273509b3088d9aa892cd524bd7646cd54bd0c26d125986f25c9f2769b368448f73b4189f15d332717655836912a3818459362650655a2676ef)
(k 7 10 0x49c4bd164d8529532f55ccc2549920cab23e9b3d8d523e979df0d52cec26d4f46a1a4057b1b0b3868a9a68650fabdb0893d344b9f47790346cfeb3a782ee8646d34939df0d14a156a59aa9aa2af5122631b15299d4412e895ea9b437a9031fcef06f265162653f270c221d6644aa55b37))
(k 7 12 0xa926ebd26432c4c2c6522c4a94c87d1128b5ec6c4b56225a895e88d822c92a15672d99cbc4b6268da7d1a46d362949ba2496a442cc6f08344a7e6e10715106892ce5b1b25b1327e09159cb65f33548b12b4a285e90b5b96a242a66ea50851bc7b9dc4ddeab))))))
(br 142
(br 137
(k 7 10 0x236a92beb12e420458b1d1b230fd2a4de265352345192e28d12a94f8a317298cb5deab04f8ff6109f57cca2769f44a4c4ed4b4f86728ebe14e7e775482769354893589945889da4d52891565d8b1089abaa4338f6a59d9dddef110214a59912855589fa1427e96937889fa057b19)
(k 7 11 0x2632d0ea5c97abf1522ad4b191de4cd522e4b12362c459d0666a95fa320e2a513354bd428d5b4fd62548bb28ca5a82a952cede30d1625f8a924eb9788b90f59b9374b662a90f55489aaae5a5fac4214f55897213b26f573f946850fe51bd552f18d8793c477ae49b93778aa49b84b9d4851569518e8da4ac64715))
(br 145
(k 7 11 0x4c4d1157210d111a772269a112a99683f89377ca431d1a548931edde264ff2d56bc4244a312e4c92278ad425da2a9152504f15a97a9b92c0c2d53626aa5206495353bad51a26cbf04b90351c7d4a8da693b137039e84da5c4c93544ad57b0112e5589dbc46897e4dd3413ea3809228d27655cf54a34477937428eef154891292a8a34123493b9294993f26e9f9dbc4468ef48aad5b15)
(k 7 11 0x5ec6c3bd5625c8907722676a55ac344ed2d558a9126529371069154cede3152360b552cee1a26ab516b1f0bf0c248ad61b3f04dc351b5f9e2a5818225229894ab516a06fafa34af9fc44bbd5a0ee1fd5b5f1169dbbd4af18984de06bf05fab5232d09107f3be267707f3be269356bc62b29))))
(br 129
(br 130
(br 93
(br 143
(k 6 11 0x6f2946885ba47452925155136a95630d04a526ad2465ba65a225a378871bc989b5268907b4ac8c1ed2ab7589944c8c22dc9905b937233cab5a2d50614b94a15b499887f25d62b9)
(br 119
(k 6 9 0x464afa6252ca4698de456bf2b14d69889252952dcfc1b4572d852d14889a2589b4b56994d294df2716e2d5321fc3c5126f2d54a4785acd51116aa52dd4737)
(br 159
(k 7 11 0x9b1365b1198887f26d4a1fc9b9182549926e46ad2956e790c6255362f4b12949aae4fe9714e3c4fe2651e0f634ab44a4fe9968886a544352a7f5885b15a58932529fd72d305ba3d622649b2dde21324497c4495f2dd1f3714a4ba6a265a6b91a60eeb15ba5652b5)
(k 7 11 0x4a8ad25662448b51126f2a37752cdc15a5ab4c97a6a4648c7f2de6e8f1136a972379134f42e67b235351e2645a962890594bae42c6464cab45ba54589e2a514a6f15b4545d1e258c8cfe16323163155ba3e6f5f))))
(br 138
(k 7 11 0x137526222dd115383491a732226993745a3c88b55120653fcdc3797e1fe6e8f0ff1b0fe3bd26d548ab4288ba4dd6e11e5d16e37b545b8baa71aa935684d9a71b07f9ba3d4ad10d3568ef15a5fadd22b90fe5191b4dc5bafca3049ae51b3fb4d5a28c77ca4195222b547371a6b69234ee931b468a32dc4b9466512a2fe6e77ca417e3b29e6a56d4f69c6cdab1)
(br 143
(br 88
(k 7 10 0x6b16d225adac48d221d52e25d73570fe0eb454b8d325c6f48886a6d6a7b1de4d95126d2e26e654351aa30bf0ea972266a34cbf52c6c2d8911fd4a244518fe3989586cac86a6cda28c6993737a444aad4f6b7)
(k 7 10 0x28a995bb44bd08b0f6d36886d1ed22ad03f88d51b4456a461aa52d21c54a16f3d4a6461de7ea8c69ab42455ab798ae44897a12e93122b721aa5688971a6ad5ca9c5e851cc41bc926aa455a045ab4de911462bcc56a2d75146c3e97a17e69b461a8d95d4a89))
(br 148
(br 88
(k 7 10 0x2aeadc8d370a88b59dcdcff6f16a9189137852c4c9bc8cff5f2b625c5ba466ebf05a8d34896b3fc354a16c9712e23522bf10e2fe9253b4e2228ca49fe4648c5a8b316d230d5bcfc9faae1265b4441fd5a46c8c46c352223546ef)
(k 6 10 0x95262b944c2b4d126ebe4793d2b49b4f97f5b0914ad13af838a95a62ce15b6b93a44a391bbc379a64b89da44a39b8b5c9c69cedde3444351a2b4a52da445c95a52b4c4da5e7ea7))
(k 7 10 0xb716e78a36bf0a53196e8f0698ff4f9193534e374908f938a53f85fa448f5bcdc938bf28d6e245a624cb70ee1d4b3230eaa53fae424e4e1463fa4e46ef07b4ee4e2e4d38b8971a2d30896992f351bc589a20c63fcdc5b48a9636a7)))))
(br 136
(br 93
(br 90
(k 7 11 0x12734c569133709b919194d5e225c9aa25aa294970d580a24df4f1462547726d6e464d31364c92ab716e7f26a8c97e8e2249925c4347d388791f64a9b24e9594cfc44932112bd12e91a664e21cbd12591a66320da99698b10c236a656e8f112146897891eef)
(k 7 11 0xa529a96ac46a89b47af41f552225624dc16d364bcfc224b1544fe11333544df4f12937bbd4a23c47cdc2a26f5295191d3c48d6e26cb73f08b23c999b85b4de52ef56bc410e4c9f55225a789b5621f444a530d528f14dc4d84cbc4ff3f0949b5024ad2d1132978bbc28a52225234ca3d5ad3))
(br 88
(br 95
(k 6 10 0x8f9ba144ace29b84d91eb580a241fd1a06b1ce528da6e8d48acc46c3fcdd1a4dc9bbc55a48d2924f011293fcde1aa50fe2528da49e297)
(br 105
(k 6 7 0x1014951325689d1c4494b3706d4b96a224ad236a721a92a6cff3f13b1e32b4994e4341b5e3294d893a8e9da4c48a6cf6ef)
(k 7 11 0x6f0a5869018da527f22e8f12948946ef08d949324957a1b65a9716e48d0d4d89b3788925248e1a9b2dcfe26f2512e9b92d434add34bd91c9c52add1e4dc21e1a47c8ddeb50b65a92e294de2b5251291464bd451256c4c368894693756a9cfe2d4892942d4fe4d91a2b67b5bc8ca3a5d1e4ed2329b2b12346891a6e5b5685b4dd2351ca5def1)))
(br 128
(k 7 11 0x9707f2461abf14a599124b87d112ef6981ccd60ce519ae668d5faa41124d9b48d9fd2e25c2b88929666a95faf4328919a71b1673b3b82dcec8ba78972957e2472521a6aced3624e9f2c28f2c2ef24652d3c3564e6992935493a9f0d91a6c5994abf358d317e69927a2c3413731aa845cde6abd09b9d88f3bd3225c9b11e7d5ecb512b5)
(k 7 11 0x1233c497078d255ad3048d22ad7883f8da48ab5a6ef1495697abf059c349b999194b84d93f3bca394ab5e22941b489294fe0e73f3bd22ad69a9c3f89126e779fd5a1fc1fe76d546d522a52e046db4ff3711a498fe0f27fa488d2a25b9fe6ead0fe15c45ccc5288ddb51a7f9baa57e4dc3bd3f14f373686d52422d6ea48a6a0447974a536cdcfead2a5a715))))
(br 139
(br 90
(k 7 12 0x1293545667a296a30bd45a3e6a2b25b844bc66a8d13654af66226c4f8b726d1e3fa644d8b726e7ad5236949aa11e6b1fe4a099359128f9aa3446d3626c9947af6464e51b11247af49b88d788bdba8899ccd49aa5223e82fd091b54fe4d47f9b9290fed52dcf54b012363c4294ff1b4d827a6c4d94a7f51878a6d6e15b3d927359010ff254dc8c52d5b3dadc9ea951eb1)
(br 105
(k 6 10 0x22532a711b46922a914d408818f87f46c818a85fa4652ad14e9487f4cae446dfa8f8fd948036ab66f313fa04d18aa948d9353688dafd223c47b26c29ca5298a54fd470653694b4f4dc6cfeb1)
(br 95
(k 7 12 0xa535428c919497a5c856d472952a4c4492213745cd445add0246c9ba0552252755c8244fead6a868a8c9110a478d52e6764d9358d9fd4b1506d5197a11b3f9128d2f5521fc8da44204b63f878cd4da26a6b1fc71469faa352c040a53fc6d360fe8f2dc36a6c4dc6d22b1)
(k 7 10 0x7b1aa54a2494a94568934054a12594a369b588d5058c55013fc6d521126ac7c2b4fe48c544493254c0424a6b47ac5472303fc4d5a1128d05ba455b29252a55382247fa6a945354a0a39aa251aa98084d89194a8d51a3c9694d3695a4dc80a4b5b46c7b46889202a5252ad2d9fd62f1))))
(br 148
(k 7 12 0xb348ca520268a8c56a4449e1a2e63e47d3549c234b624c7f3d9014d8d15dd7e462f438a9632971725683fa952e345462dc5bab41ad1aa548afc5d91324e77d354a24e1bddf13226bb56bc42464d87d4b94a7113557cfa56bc57651d5f4d4b709b4f8de9a90dafacc0ff5f49e1aa50379372786c8e02b5)
(k 7 12 0x911223a97a8d0bd3e972264e22a5a297109689192fc51a36a28903fa35524ec7509b5f9254dd1b514889768c545354a345325e85ea3c434bd38a656a224a512d44aa44ee32ad2321f64a9978aec4b8bb0d65d89716e46a44bb1fd34468a35fced4a1ec9b2ec5193e435373b5a846cfe5da5c077a4c9cef86ad43b89759a35320b3468fe4da5c4d935449094cad57b01)))))
(br 119
(br 130
(br 93
(br 137
(k 6 8 0x2ad151e2a51625588f5aa7e8a9142b526126b1252d14a90d15af125eab4496c22278a256a11311568a512a44c444a8ca568da93588498da99132ad255a34d)
(k 7 9 0x11155cb5049ac4f628ab12d4654481b5625ac34b952cec2b4e68689315aa55c8a2ac4589943f4f6514fd2d54ab925e3db1e771f11f569624445aade7e2d455ae43697aa6ac66234447ac4ab16288bc5120b58fae4ab3c54a3c424de2b916e5586956b44254891a69336ac62b2b))
(br 105
(br 88
(k 6 9 0x3fc8c49cde1fe4652cec93a46157238aa149389b80842912ad15695a468d8ac444ee4e2252914663c56564e45c98f1528a63a772791a4c1fc56a4491a8d7286891a8c9da4d8f1f)
(k 7 11 0x44ab4b92942b622528a517256c8d27290930912b9451169139a255a1470d5a8389230d528ad294a75cc7c6395623e49a8c7f5285598f11045a571144bc444d2b3f8f149b455a2945394a52456d0d2b49bc5731523e23d39137279191747c4b51f51c8d7301))
(br 99
(k 7 10 0x27aa716624cf6b10b536849cb6a5a9c49ac4f71f049c75111265196b1f588b922249ac62b2b1664c63e2acad14b37ae49a926b18ac4c2b6a7ad4ad3f8bd1e259ae52628c8f1ec145013d9fc51c7c236728a93b93a4d6323)
(k 7 10 0x7b1632b0f64dc8c44a465285759cec4ad72569cc3c48f5882dacc4792d0b73b27a789aa9b3fc8e02b50b39d84cad453512ad0f6a58f85ca96021e2a514ab911350cfe3c526ad8aa2c1aa898f842c752947d6215b11244f1126d10934691155ac62a3c5312954b27ea5c7c45abe2d9569f8d1294b1a5c562640442ac4449631f07f58889296b18fcfe46a3))))
(br 136
(br 128
(k 5 7 0x4dd121fd67270589369110d31d36b593c8c448894688d11b2758856d132709b93c8d6ad3)
(k 7 11 0xd318e9189b22ca35a89327ea28c79da2451ad4a969c7c918b5246ab03b912ab91bc58e31cb50f618e7b9dbc64e276ad937272533f69ac4549622256a242d33c43e912b5528224999fbc44fd122254ad389aec8a85ecad76112bb5a9272ec2b576234a92a2ad8acade222413278a255abb14d3d82ae9b3724e95bc512b10ab11b2b589172ad2b56c55a709))
(br 139
(k 7 11 0x6a94a892c56b1f0549622a44da8e03234691d23445c352d052a2e033b7885293526aa58f89b5ec048f97a8493b86ac56b330588a980c8d1a0b12a49aa96033b788a535447af4b15ac9c5c88116249ae63e48d1511f409268a91f91ac49d8a34563ea586849a95fa0265463dae43dac6971f16a549230675a94d78a24789b47b58cee02d3)
(k 7 10 0x16ac74a48a92731d27230b50b58fa8c5eb1e470111f52a7624e99ac64612358b1cbb5585888b52ccc26444a4d8e295773b7889329ca90a98f8a949a9447e7e4cd4a24c8fa6e46b16985daac4da56f111f58878aa44ab4450d5b8fa56b18ab4e1215214ec72ed7a2ed4b1917252b4dfb1d))))
(br 130
(br 143
(br 93
(k 5 9 0x6f16b5f2465dc8dced5f3b832972ad1125ca951648d8e7f1a2fd0ca2c458a961a2b572d3)
(k 7 11 0x9fa96970a886aa34b73b9f8b90ca6aa34fda5a8c2c4ad2d9462473f11b159d9231a21b497939fa93a5b1c979463d82525c9de46a30b12b4b99194a7ba593f21a162775c9ee76d310d5296a0979ac044ba4ca55c846a4c29b0d69a255a8b0b92c515378b128a8917a21a5f58a5e221a2a72c412ea3245625a97a0de15cb669d855a899a83f96277162ad13e86b4445946698a326a8b24a254b1b))
(br 128
(k 7 10 0xa50975c94a5b08d5897249d4a932f40af9fd3f2d5c83198f2d4444b97663a4d62172975e9949da9627ca58a5458a55dd7e4e46c49b1cbb979dc49855a5ca32ecd32be59a2e3b9fd624b42ee5e49d1f115a92715647a5cbb0a5459768d9fd7a89)
(br 138
(br 88
(k 7 10 0x9fa8c97a7ec70194da972ec47b1e5b2705b10aa724d2e4fd4626a91a147713b97a4d8e8d08510ac7978f131c9194aa39fb4c4d6365d98e24d4d2a2a6a464acbbafcb64e4ec639e32329246cf19da967e7f)
(k 7 10 0xde559a6294f21fcd331cc20b67f276d31a63f9e5e21bca72344598e4dd3b8d93b2967e7f48ab49391d2b456a445364ef13f8ad29428cfa5694af169ae45395634c24cd24d4932e9fd5a22c9728cd32924ecae1a73b789fd4ad1))
(k 7 11 0x3448996ddcfe93dbc788ad2f4b147d7c8897a9388716a8f699350b12655a5ec8c5e95a58c44a53fcfc938d17e8ab15a52bc5a72f0a763976464bb46c2b4b18891116d4ad397852d74ad26a27d262b4b12ee4616a6f27c1eebe7f59cb42ccfe698d3ad8b18d8ad4592f5dc4429cb14b98e459114c4b15daf64f29))))
(br 128
(k 7 10 0x26a9989f69cec52d6a2e4b125258d2da71f0479fd6a63af4559231468911a49cbb919dc48d32bd5a84c94a7f49c2d4fe459468d78b5454a36938bb91893a5e9708918e994baf44b88918f2f5d8b127c4faf4358fe5da664eb511b4f8892cc9717699aae5ea996825cca46c7c2349f44aa4328ee1331f44ad5a711)
(k 7 11 0x2b456cbe2ad5046b1cd32767f5884cd5269ac425f3354a4e3b0d044a52ad538b51374fcfe2249969ab452855cbd3f44aa5762674d0a52ce6649e8f0d22e31c9746a4e8f044aed529388969cbc1fd52156c725c568da52952bba8897ccda73f58c4414ad35385c8d169c7c2e4a569aee3afd))))))))
(br 104
(br 136
(br 84
(br 85
(k 6 9 0x1da4b9f48d1a65d87d1dc976290f21eb325d629911d778879de9527f1376b548d84b8979f51252c0626454fd3b44b94a2926b44c061e2c43e8eebb10e10cfac5087958774fe4687a25dea3)
(br 106
(k 6 7 0x1031469dbdc778b38185994b0b76c6428cfd7ba5c8a885bbd120ff99a354e1599d90f0b76829c8746ccc4a636224a58584690b319da0def0f)
(br 127
(k 7 11 0xf713645ccc4cdee62862c6e2f411164d8f23157e26d6245c99a08ad4a4991122249762844a2d771311262afc8b932b1b4b4c08b99a371318abfa68ad045acd6e8d94899c04c5166b14cb9c7e9014ac9b8b88d2b65214e58acc7ba5d330f)
(br 134
(k 6 9 0x9b8974ccb446a9ad312efd027e67234693369c2c0ca46ac63680b9c2c44ba8e9e25262a5c58b9cd39f93331452c057f031662cca5418266369dbf4a34b89da1446e9a9da8d7ef7)
(br 141
(k 7 13 0x44cb128c2652e4a515739fc10ab114a7f8a86962afc8e8bf28c89052addce28c994761eb146bd45f8950a34a9a45d1664ba645fa965a1a64ba646992ea33e8b326425c8939a8d1b0104ba8e1e25616ed16626489b14ed4bbf44c87f52851c8d1a0caa30998cbf52e112628b199d347f089988a6b14d215d4a46a8cfd5f8fd23499a6eed1464b931295173b0fa4695b290589952e59a661ef7)
(br 148
(k 6 8 0x25469a943dd4aed1ee7397e7d2b4264fa5690f2468593ca2a1ed30bf99a1e40d0f51cad1a730a3348974c8993e8f7568b33dc2f85fc0d66b714e58a642f92b4b89da573344a8d1a65)
(k 7 10 0x4550108d3f92e51c0cf70895190f4b8ff2b1038a8819749962881a274d26602234468d34d15a2fc8d51cec997ba2c8a9661ef152ce7634e9a4cc2c998ed879434a90b2170f5890f40d7e2ec132b387c2dee0b112ec5819df2b518d32068b2ee8a73)))))))
(br 76
(br 75
(k 7 12 0x29c89112bb0819fea54987fa067aa34819ea519b54e40cff5dca48f846c3dea2ecd381887a34468dad37fac4918b18da1e2c52143dfe28c8e87f4687f96a1eb1818a310a2163296c4dfac510f3e92734cfd368a32c439d4623562550fe5d90e51927589b6724b50f49cd33f45d94e8d1767d3cc0456cb143c7ea1e43d6240cecf6224a545887a24c51fa1b4fd9da1ea721a43d1a50cdab18d976f7)
(br 105
(k 7 11 0x29cbb0f5b2ca4949fe4b52981ac43f5032ac77a8d8a252ad5d8ef07356a3aff2269294d9bc0d627b146404ad4998a4bc8f5d887c0c819292acc73dbbd632307f58946214f52e8ef3fd053d481a022eddf2d368f51eb5917681da42c4fe51ce51a3ea2444e160f47fc163e1b43fab652a5)
(br 93
(k 6 9 0xb19fcdc1ec899ba348c9128323e808f74186d1cc8fb1c81a3d1b231fe0bf2d7789ba0aff25aab92d4490518f2d36bbe9a1137fbbe7e3d646ab)
(k 7 10 0x10f25616890ff44a024b50d7b89cc05ce55a9420699b9d0f8092644acc878b19187b8ef81cdc428e70f1036288558c8d1a0ef8fa2414f0377ca477912b11239c89bbbe07017383be72891deb10ef9cb1556a32020f6ef07b77a170f5888926e87a9c3d9662ce1e91ac51a0f6b11eeb3418ef146398db0129c85839c2dfe28c6d77ac556c7))))
(br 82
(br 68
(k 7 11 0x96a0a0f4bf4151ed312d1ac869fe63c4c8bac47fafc8791e3fd1f29aa4bb4930569a14429ce3d494bfcef0f72144da640447c2c3da5556286779a66f15ca18ae779a63bd567b1373be2a80a3e0a8b10f77a7240cef22b1722b057388dc54aba368ac043da721aa9bced1b8abdc4de2a80c0d7e2033520a91bbd563b4ad90fa4c54f51498abbda6a3)
(br 140
(k 6 10 0x3bc6992e5f9470320aa742c3e91325cc728e5b0110f458d363a265f89cc054628cc725c63c9c53861124ff1b82bb425c838d8c71da3b49225c8b30c6e0a1033da2ca325e52f7)
(br 52
(br 148
(k 6 9 0x9b23c7f9df5d20b1513f86c0c559a624d1a11e8d13647b4cfec70f7879031ee0a23da68b0d38aa06a313b8787bcb6863fcf79a9033fda697)
(k 7 11 0x34cab12e25c63c14c2f70c634c9712ec79d8ef40e2eb111b4ce9b010d31a70d0855f8f74bb5469b1e7634c42946572368f1ee77b1e0aed2023bd0b1630320258c6c69bfc3fda6c7a69152c458c0d011035fb54779dac79d9562c45692646cc7236ff3fc5451c0411595a46ef63bb60b49))
(k 7 10 0xd33dd2d2167f8bf819ef151a6b11567bbb42ad1650cab518819467108f91903869b5a7291565f845addce3b5a63dc24d47013b43dd4663ac51a3d47b93b4bac47bbb44354701a08a30ed87a2cd31a6971a68790f4586d4dd2343d2e1a687ac49351a344691e2068d24d4621e77bb4a19def71a6934589fa4f0d4bc165259))))
(br 88
(br 75
(k 7 11 0x44cd355bfc91bdc699ff03086c6e028188d3141960a969b5ef3b2561b4809ee8da1c3c4348da35fe12992a34c58191d10994a34ed87a3c7ba06112551c443cce2f8c679a49038e84b4e743e0241497cb50f7bd0c9fa0246dced33683de72594247ba068962a8c7aa064351b7b8c543863a367fb4c3b6570f828693d46998b030698d90286bde7685)
(br 81
(k 7 11 0x1de791de739a6850f2246ef34d0a1a6559e4276f79c90b234697c56a1e558ef09bc25de856985da072907b9df232cce481943878c72adde790d377a1f09469ec778b78d93621285699561a62570377a1c40a6cf20e79c964790ef81c251a6d0ef8782f9df2323695a070f468ef11b1b22a81a6dce21e8d3148a976ef55842c15010a69b62a42bbda689)
(br 93
(k 6 9 0x23cc72245b9b44d8891de834287793679568ef1ec8f2dd2a11e4a4dab746c14419121feb736889428ef20aff5686d4db4c7792a3bc77a555a11b0b3bd1eab)
(k 7 10 0xda9b0da3da340f70949845cf636a0536ad0ff26f034d83fd26559ed1a2ac4cc6d7fa6d5a7910544881c34ff49a1442dde2543c86149c8546a9e1e0ef42a4c2563d9b5de9503dd24f294a128d8283fd0a936988aa72951de76a8e8d0f6598ef4aab556c7))))
(br 86
(br 60
(br 118
(k 6 9 0xd343cc785a3c8c9a677a8c879a610f9bd260a1170f7bc5487923779fa465ee10e31d57238597c69a1e5648994577a1e5712b48dde899234561f4982843c8c8da6e1dea391c14439499dc3dee7b)
(k 7 12 0x3f5054ce7e0e6639a693c147fcce62a720642c36b4dfe1de69bfe0abb0a30c2c7918ae89b22cc33b878bb40c1a434cc4da12346d1a8540c77aee924d09b3da466182bdc34dfe4bdde1fe4788f349aa7f11e7f93777aee0a26cef0d59dc3def15))
(br 105
(k 6 8 0x62a2c6d2167688f24dfe6b08b24ce234c842154e4588522d3f1311362915315de1c46976a8c1cd265d863d24c21768d1b6520e24295c214bb34d25da0ff1fe85a49a62b05)
(k 7 12 0x1153b4f71317b9da4262a8b22a428591de479366936aec315463dd761847b8f787ccc87b14478f73b49ca12c551c8cbe17709063c150f48cc3491467b8a391b14f620682a4ced14982a1ef731d668d133253034998a7691511b2c8c2ed828a7207291df1520aed51b9c43cc22268162881102ed6394642cfd1164a91aff212349131b67e2548b8abbd76ab)))
(br 74
(br 85
(k 7 9 0x1e41ecd2c521e6aa248798a29cc5479aa970a7a19fa0e6ed287157790b40477a16ed6ab1c7f8794244dd2d95b1dde3f50b6a8859de7ec251ebb176404ed7e87688ecae2a8911e1a4be89aedde4258aa3)
(br 81
(k 7 11 0x10311ebb1153b56e4a47340c8946c3c4a61234909448b2912f717691c04918e648d76ed0699bc54f30510f11a34a92f7a19050f30f7e98a97101a1894c0dde15b81ca476c6d6ee725225e022062a0f68abdc4ae06b73f5261eed51150f68abde8729768f71da1a442937317bd0d124247ba0689089819a58abf)
(k 6 9 0x1da8a8354f3055dadc2dced234f24244ad3b3d9e58e0f67908f1ecf28d879ce1028510343e568da3c4edee4ae1ed5094c3e1222a80d0cfd3c9ed2ea7)))
(k 7 13 0x4287b5da9c0ef3fd09899ed76ab103424ff3dd4e44d56971033dd2e4e6462ec42c0c8197c6d3490317ef71233682fd237bce5033d90f4b994879ea77aacb23bc5fc0e12a305f8ef5d92e8f5584c5130ba46cdc9bc35ee25a869a44da128ba3606bf1234250f77aad4689)))))))
(br 106
(br 129
(br 75
(k 7 13 0xbf27e82854cfd4624e5355ca35fa4c3ed724d8932949d8c90f21c49a8d531517e87846936bf1474717e9391c0443d5226491a3aa92e67a1731d43891a36a94a8a514d1b5f82a49b91a244c8a946652464a98ea4d46126b982c7c26449d5f86a3f29529275c8ff13b150fe519ff0d54bdc2327e97c8923a26e469511f216327eae54646494a3a6d3f53abb)
(br 95
(k 7 10 0x454fe1153e90ab92526d4988126c8d44a8c8b88d2de524542de9b01127191131d22a53603171123fca546a5093949158b9191174a61223e6b17e328d918464b23ca4c19d37230754d9397ebfc1fcde5ad5749ca56645d151363fc742253646891224ff2909b24c7f9d9239487f8bc654a9d)
(br 70
(k 7 12 0x1e22560abb20241451ca424652f756894c4d0911f3ca124cc14478b73f5d9ec5b9673dd521b5760592f85fa6a4c8f91ebb27547232464253a4a50d10b48d294990e0bf2351c2552891234a47ea1e3fc2d5211943e53134eacc29622cdf1394923147170a32469b29809414e42dc89d7d472986a32a5)
(br 120
(k 7 10 0x52bbc5296e912a477a8c52c04948a39183be27295292954bdc2dc8c96e4dcfc415294dc8d5a25a4f5138ea2552bb059c95fe126b38e89326c5da3c77a8e462cca51174a4ff3f24a808a594c3c8ebbc92bfcb61124894a43d672927a7bc8cde9d)
(br 125
(k 7 11 0x22a1fd76ad1ee48cb716e475de9394877c8e023bc1fd025b8ef49ae62a25a8ebbd12a31123f88ac743fca526a911d449ee808ad0fe2767fa3926a915a24d52b78a85f16e8f20a809eeef919e44a5234e84e9134889182c544e9ee5dc8d5a24444c747bc8d524744e8ef2dd223dc953fca54a6f)
(k 6 9 0x5493b150b3858b34ec6448d4659c045b9662dc892322de3ebb3dc4996f155187f96f153dc4556e2649b23e46bb56884884a821fe93154884991f235dab4df05))))))
(br 143
(br 95
(k 6 10 0x3f5ee9f07f80846ca5eea51720879ed1b949430ff1b5cbdd4a9711380876ca41372344c14fd27225e52a51fab97ba8c43e027e816c758da5dfe2469da8c52ca5ee9d)
(br 75
(k 6 9 0x9da470111976bf45ca470527a544288f35f264549d696212a71fa9911b7eae60aff0fd768b9828994a50f416362ec52a349b2a646f7)
(k 7 10 0x2b4a9152b7141455da40646a32464cacc28dde3fc1de5e24e26c728c518bb80bde46152a70b376a1c31c77aa6531312953bdc8c82a5db3f29654a96521ae46a387a34448f61fc935688a9bd4e29c731fd6e05b499b47b14e49acc919fead638891de9305f405de8cc8c8a92ab71269196e8d518a31122dcf29508aa469b3c8a89ed1aad1fe91a657705)))
(br 73
(br 125
(br 93
(k 6 9 0x2a63a263578ca262268c89b82d5e475306d5691548c44cbd527705f519fa3694f969155bca6c9e9222a829bc8ca2a8297eaf2b2128c8a31b51a4d8ff0b65f54882c4cff3f)
(k 7 10 0xa91b45fa94225527322a5c90e0e3190d238ca494a2a8eae57e9712e25282a1a6d123155689140496a52f142c4bc349d89d9fe53155290b25297c343389f086ef48877c2cff1554bdc4553e2fe5612f1923329233019791923291c042fe562570577c56ae1530d10f1921a2a633291de4ed53159f90d1df151319d8f12a4ef918a9234ef94c4deea3))
(br 133
(k 4 5 0x101212751ef291de5d98f19112122ad8a96705)
(br 137
(k 7 11 0x202a30a994a02f72021d5febb07b2cdfa14a8d80c641298cacd16295ee11af73f546bf054c54bb978abaa527948a331c45c9c5198e5dcbe0222cc72edfe15a52d0c2fe872915a4ed4a7f0ea27e7604f96d4b5f94a34296521232329676ef1257f8bb4ee461fc9f276ef94aa5eef108aab4b34598e4a5011df155188d2b57705)
(k 6 10 0xc791c0427f294565631e47050b7998bf18e5dc743c89eaa4eb154ade231c3caec2a576752664616ebb1772b82bfc1733b5f8f18a89892f214560a2e454c944dbbc569362e602146ad77c1646f7))))
(br 150
(br 123
(br 82
(k 6 8 0x4850b14645952908a948d2978c4c42ebe1369a44d6d4f5319d8a1a6e8993653152764cd13af87da464e2a52797a170d)
(k 7 11 0x22648e0aa30de25ddaa70be53a641c491a344691537a465213e28c8c4392315292acc14f24c89b22aa320abb34ab41bd165390d4151520a8b4f90510e225de3f90afb2fd4650d2706f8291b76bf52eb90f14351210a3ba8d0b43e4625f0d43d2e534489bc5d21c4192e692469d9f687a162aa9))
(br 133
(k 6 8 0x14a2951a166a92961e31c8f43d56ed0fe2961e11ea56388aa3d2f5dbec242a190aa5878a707345512ab11a55a958eef)
(br 118
(k 6 9 0x4a9531312b4b842aa5670f0bb89a1e28c4fa4489a1e955c851c4c3be530f1464ecff1952852c641ad463f9771343c2924d89c5552fb)
(k 7 12 0x89b1ca35291343c1ad3ea3a8d52fb0c7246a394aa37da0aef13d277137d8a49e4b9829fc4c42a49942cf45484ca350a0de859ec4dfa13bac96f0577a9c2328a9a49492f136549be46246954b88b9fc6f44d9c82851a249aa3e2e28e464648948e5f510855192a246854c92f5497c0d26d5691554addf6bb))))
(br 66
(br 157
(k 7 11 0xa554a762b0f16653976828b326225e7aa787bf487a0aef04fa8d522a53a172a3414fefb18e3f61e8290f31df70b0832a5fa77863906b3106a58589731c4e61a1fca98a9574fe32a37d890d64a8a82a90fa11a41acd521fca717f4310635d3d0d52c661eed10f3c6421530f2fe1a1f7391723ed534109d106ed54bc62a2e45cc8e0af7)
(br 171
(k 7 12 0x10f3bc25d0f53976fd0978cbec87a2af710f8a9157d9157bc8c1e3137b83e941529234d54154c5417d765487f52c65f6283154843e95252c661eed2123dc89bb4bb9083f8f13187f28a944d9de9d06b46c9b7893d7daa62aff1218789cc55097d89d0ba46a942762a52bec5994aed8cc2c2e5ee1125c9bcb7538b70fd37946b92657705)
(k 7 11 0x1dabf7ec4c15277c8e2af72263f5238484ea7b238c9137b85494b19768bb2dca50fe51aa45496e26cb7a68f73ac8e2afb0bf2ee120f2fb16ebf1121e53a4cc89c6cf754bc62aff05496652bb632425190a5288f3157dc2c3fe3628ca78a897a7e8abec1fb1b9ea2aff5d8b329e1646c3bc8d51c8def05)))
(br 157
(br 52
(br 123
(k 6 8 0xfe975c87f3c57ea3087c84f246ab49a90f1daf18a89b20e4643476a6b0f4baa45483fc3d2e25d7e4bd0120286ca51a44c9ac043e8a9b6c55e2a5)
(k 7 11 0x9b14ac726aa33fbec3bd1663863becff0b0a53f8ab2cc788b75a51587a95161132f2fc7897e7d9fc52a2a3f9130f5194b49c3fc3d2f011161e2bf519de0fea9858455529731c899fa4667e1fe2aa37d83c516a512a438fe2cc78c5516a906ba59524a62a225e2a30fe9787bb47ea16bb))
(k 7 10 0xed08cafcf151c044694656952bb202ef152226a528cfe25e29696a38085fa5c52b1c456aea587f9fa8ddafb1526397631d4a8a8b7829f70b1154f9de1531312f28d530d0a354c55f61df238281fcef8989b8aab476a46174ed8aaa4224a98a88d1fcef2a626a57889726aa30b94b93551a957ef7))
(br 133
(k 5 7 0x22b051f682a44919665288abbd56c71ee8c87f3ddf6a90a98a8a911a47aae46bb)
(k 7 11 0xa55198f010ed63bfc4d95a548ef26e0af70a52de0240451afc0ea98bfd52f1415ef1b0fe23a3fcf55231cb7246a318e5192e3fa96021464ba941fe328aaa5da22aa97b91d46c8292f84c8c918439762aa95dbec458ef51851becf1548f10ea52bed053f88b2cc63897bc516a528e0222c8a95278a8dda252fb2fc91a523fd232972954bc5ee1569520aad08d7d92f7888d91aa57713))))))))
(br 126
(br 89
(k 7 10 0x7bc3c5f91b7bd0429ca49eaf787a644e9fe7a8c72dcff3c84bdeb353fd561524c87aa66d2132f5a0c3d1b0b10b0ab859d55221e4bc7c87c2d3221ef521e0ce755fc0d0b0511d57f1f4ec7440d3210ab909749a663e264ab2e41d4934cb1e160998fc6def050c78ca0a5590f10a25c858991b4bdef194e84650538a5c4ba444ee329d5c889afc97a362e51b7bc64468bf2363e24b4146cff42c3d52ed)
(br 75
(br 118
(k 7 9 0x119085539562ecd2950f2214938ca741453a43dfe4663621efb1ef1b1267bc4cce2ad46a920a46dee4ac1c69e7bcee1e14d8da1e46676690a39da3a937d83da1c9d25a4b6934d1ff310e29f0a39dbde26b9)
(k 7 11 0x11b43dee8d11f17713698f787a644653a5c8f507fc4e735b4c8282ff33aa42acf28ca048d9fe55913a694b44c97becffada658a0ea28a74b9232811194e9727b102a322606549c4e5a87a32998fc74215722063690a991fe5c8933fd331f53881a268f9fe991fe2663eb95d91b3fc8fa7624d3b7dae5ef05))
(br 61
(br 118
(k 6 10 0x146156733ca729511b8288ccee1e11963cedf629247ce7056995646c7bc4c1ce0a69c7e62ad0d33ed0f3c91f1399d9573f8ca747f845d2cbb8993f31d1b7da1eb9)
(k 7 9 0xc511a3ec3be028fb4d334d1a65591a1ef0f23ed34cbfc4c97218f0f53898c3cd34e8779feab11f4c53ad35d879081cfe329d1f6699569962c7456d724c8a32b439a06b91722349963a9e3e2b4254859eae47fa3e995d91b0c74ca9c98ab5ef05))
(k 7 12 0xd33fc34d4e17f1f4ec744c863a4c8dade3e7bc141e5464e956a48bf3ecab5ca72ed1563dc46def4146854902950f254a32465029d0a95387fbd44797f0347d3a8d10302fe074b47cf28d4e9b63a1fe851b45196e3fd5a215731f0d23fc8f9cd5a5caec3fd5a5cbde0a0d35387dc6d4655a5449a748997e7dae411b519a45b87dc6d46559e52a3ecbf23f194e9053dc699ef135684ac7cfb1f71b5c97ddb31))))
(br 91
(br 82
(br 81
(k 6 8 0x10afb1f62e50542afc3b8fa4ab9c878f173846c5c87a3ee73fc044148697277429056993946ac48d9de58485172789c61e236952448d1fc879e28da15f6ed)
(br 105
(k 7 11 0x1feb911f7f9f72122ebf2522b54d21573050854788ca0a85418f52067aa0b4d4585cce47fc844863e818997aa55053fc2c23ee78290f13294c2dea29b0581a9c0d2fb1ce9cbfc2e5394ac0cfe42ac4237198288da57298787f1523fcb486a324660a857d834a3c4e63f0d8589ca36e707f4f89545c7dfeed)
(br 69
(k 6 10 0x90b9c81a3243d035cc141de7a9d61e40e0b0b08dbc5fe0b92dc3c3c4612d8ef1b8289c86947e9b3340dcf012167885b1a4858790108ad36668da72ff21e8dc35ce05b5cc3c8c91f5cc6e0aed)
(k 7 10 0x3b4a70837688316d4f0f17e1bc8296d4f031ce20df64ec80bec76c6de24a894bed0f40c3791a215071b82880c5c4563694c157e7f0571acb111b5899d061fe7aa367d91b73a540bb1b7391ab121a8da1e2528bc6e064a4ed3c4b97dafcfea9))))
(br 89
(k 7 11 0x20a3fd0f76ab4266e77f8819eb0f8590f2360299053bfd0b11a73c05320fe0b74353c3c4dcfe47d330308aab4fe40d4f1b828ff39c5cc3dda9108d85825ee714923f013aafd173317f1b7f8991e2871ceb1162bf8185fa3a752523d4ff85a028d0d6214e753a64404f54184196c7f21642e4a8d9cd1ab103acbc8710abf458f112d47e4a7346bb61ea9)
(br 138
(br 88
(k 7 12 0x3c9b445dfe40cff5ca143fe7220b1b20aff848ff415721f681c748eca48e91fa69027fc244e65a4155a534ff40cdab93fa541e5f61fe86a0c3ecef3fd066d1a6ad49877879829b5360fe1fe364e5fe1b652fb1093f8849fe3640e522727f7fb4d2abb083868ff07f32c747fbb52aa905c9e4da0ef3bbecd30d63bceee71f682ae50aa3)
(br 130
(k 7 10 0xea8b2444594d488912e8a3090a1c748da6e246834d3a85b69284c6cff289e43f919425165245d94e5d11e53848eae8f5d944f20fe538938491b8c97522ad08b0b0944fe14526a33e83b43cd34a2a34a90a093459455ab9)
(br 118
(k 7 10 0x505398d8a394bec39e523494d4e4f2ff1e22149569843c652239c4ab4cd234cfb1f6f112f318d323c8b28bfcf2ad15a3ed0f4bd2212a52d26fb51ae41cf1b7d8879a70b23628c935cbec4e5493cbfc7fa1ef1a588790d69c2c22dceff21ef1978141524ea28ccd16ff3ed7ea9)
(k 6 9 0x428fab91fe7dab45c92a4ed0339c73cbd5a2fca72541ea73cbcbf86aa4eb29039df71b292ff3c8bb06594a123ca8d020fb51a05721fc3c50e5f8fb4a90d531d))))
(br 145
(br 93
(k 7 10 0x4aac4a92644a86d4c962f520a55ebe49d1b55c485326da788eaa4ad2c42156256c1442a665efb06d4c869a667a06d46ca48fc752a47d461a73f47c8f588a326c8f25484a36ad2660b031054a92511a36ce44692936a5482a6d624a424da6b123442927055688d08d4752a58a4d521e47aa0c2c495414794990d10d90bd5065113d7a93619479499b532ff)
(br 81
(k 6 11 0x9913994a54869e28d206829052360220a951de7da6427234a125b819528d94a4c3bcfb40c3d92635bc51a206fb4cb143c8fb1ce3bcf3033680a30d3bb9c86bec5cc150a1ac40d1f3da6d1ab1)
(k 7 11 0x82c2c265052fe06930e681932c52368788d8191b8083c846ca52b03498858ff99c6d0313342d070f58aa43d5054c952264a9809011058fc0c548f61ae96ff0a986a5208d145534d4a49ca4281a65ff0b498829529526481855cee496075b1330b7fa4d62d3)))
(br 152
(br 54
(k 6 10 0x535e29125478ab440d0f39e1a8d1731d23e5da521a6a70f2bb56c141cf1b1769b7fbb482a0621afb17f03296ff499052365cbec8ea0b0310aff4a84abfc7fa1afb253055d9031365cbec42c1546b1)
(k 7 11 0x3b442a9c48946c50819e63a29cbb829da951e2739fe948b94a4a71febb828fb0e78d91b485a6ff76ab442876a0a854a8ff12b055d88d1f67690d82a1546b1047606a73b52a40c94bfc53c1446dfeed568254fe42bec4e4854abfd6243499c7425652253033fd4e8d21a236d37f91b7dac5522a4126d37fab4505fe475f64bd2911f7f9e60a955d82c60a76a1482a54828a7316067da35465f))
(br 61
(k 7 12 0x109051bb6370516211f829e29121aa376c3c769763b4b169bfc11aa3948a38e93d4a4bb8290534d630314669848bb5090b976c163614623e7942577057787a8849731f8297e3b5cf1b2521a5dad37f8c50feed1da1fc8ba4d62d320246dda4a4ed4758a08d27cbcabbbd62a37d839d2b290810ea409e52b1d176525098fc1412b1d6990982ac6074d)
(k 7 10 0x1622fcd394c0c0bb4c94958b4e071d21a8491d12514f0d51ca606e70f1948995d84caec94a1ab169bfc39cb17fbb4848f234d3226477a4e522b44a60646dce46da6998f91b7688dd252921294a8d6252456ca44de0669a657705)))))))
(br 86
(br 130
(br 141
(br 93
(k 6 8 0xd33523ed31296988d34cf73f11e0fe79458b91e52a2c50a2549b23cd315136292851a646c0d1f23)
(br 88
(k 5 6 0x9523c8d08f5ca92850a55388a9fd36d311e0ff43212d34291aa3)
(k 7 11 0x1153798e9b11952a2c1bd4a11ab325278a95ee117092928ca449d93b5266a7f9a4524f15c89dd0e321bca796e52a58a9fc1a4fe22c1bd224589b4295c639722b9e27f9d91911729113948a55c9fc34e528c95e3e2329122c1ed22465164fd465714a4a62a4a5e27f73bb47693d4a4ed9fa2a1291c4b9265a67f0de3fa441c6325ca154aa7)))
(br 161
(br 93
(k 6 9 0x1273b1268b0de5191f231a63c4fe23e8d7b834933510fe90a2ca28ed90cedde7b0ef42d1fb59493c47da16899df29499313bd3fac89b23e466d)
(br 105
(k 7 9 0x1273bcff48c4a5de1eca55c9ff1f23e948f11fc5ca154aa71315ca121fe521ccb93fe3eb112652d271fe853c54a44d2347d2143c7f8571fe26f13dbb41e487946852b96221e855389a9da7f9ec1a6522548b5ca94fe2e4426520a28b5cbbc45bfd2715)
(k 7 9 0x599fc1a4a58a959264a553859d64b976c3c1bcef4994a3c4f624c7f59bdc3fca58a9263bc598b92162b0f768b91727896c455de8f9dc294c28517278a2a85a4dee8b05cbdc5cac4ed428e724649a3eb129e964ec525da792ae2a1de9329c48e1eed3dde2a3)))
(br 93
(k 6 9 0x31c49c8c16c849db4d3d88f22c37a4e2aef1de9da167d98c3d93245834a151e0efad9ec7d292852526d49b4c28c44cef7896c91b1cf68d)
(br 105
(k 6 10 0x39d17293c418e8b23cc27893f43d0b490f20be8551ac422ae73b4f21bc5ca950aa711621b29368911b4c22526d9386d8a9091b47fd250a3bc8acade293)
(k 7 11 0x6b42c294b6a722a7896642d4e1f68593b779bc8d1667796d26f706b42e1e1e286a34ef0a55cc2dee42c77a16f749a2c948ef588b9768848ef5cac4ed4291926e9497255bbe2a3dc3dd26ef78a8c7f88b7788fbbd6211a5b1de855387b14a77cedee4a5271495298448e92850da42c5616c7)))))
(br 118
(br 115
(k 7 10 0xa54565f194a4505298a92959a472510fac8459a71378a7246d139489b43c7f0a989a2c4792f45a1e3fb4e2aff0a30ff1b8ca2afb24e0d6539172f8788b44cb18d8a9227294e41ae5e89bc5a627f2f46c89898c66364bd0f91bc5470d)
(br 143
(k 5 8 0xf731d192928c8f794818ea0a1e4b233cc3c1ec9b22a529293da2c4da531b7f88ca9616d3)
(br 157
(k 7 10 0x2b2a90a92e4296be9fc4c4d8afd0cfe0a26f54c55e2f718e2ed564851909397c55a70b03fc86262e451cbe1a1399f9ec51a963218e6f07ba19fe2afb1498aa1a5950d46c28c798ad0e3222a8746c3fd0cd30f)
(br 164
(k 6 10 0x48c388f34d0de46ca5e3131562ec4cd4ba1a2de211677698792ac288f2a1a261a64ad38abfc166c78c81e62abb0f2c75589098e49944ab2941a64b1569c2c85a5e4bc91885c8ca259c96bf0f)
(k 7 10 0x85b4c90c3c028d7c93398abec9292589a2a4961ef10fb123289e6be31c63c2cfb21e7dbc50f19252252f78c8b91258a8a91772989bdc2a52989bfde222aff139464a30b698b921ca2877c64bb34e422332f5194421e32144f18ad5df693)))))
(br 115
(br 88
(k 6 10 0x46c1fc8f8dd241fc8f9ba37394a44e4ef51bec2ada6ff0fe4e529156ff698a8bed470d087818fe2ac930da9b698bea9a3c9b54709)
(k 7 13 0x53c2446df67fc544a90d1ec62c8c3fcc53be5f15488c525e24e271545939434898ff97c5443c8d3a272fb0fe778da3be47032ca0f649bbe46f11de9ac55472905497c458f11a69348881a4d467b2ce528d09d92a323161a3fc1fd0386cfc819feb318a44c874ec8e5299081c650d538ff1a6a71fe2aa5))
(br 127
(k 7 12 0x8d63aacf109b58b4c212c546869c54f75290f34d1758a145d88d55df622cbb12989bdde24252545521242435151172997957929ac8aa548aa92aba8605f5dca65e42d5792ac5a693052ce446963090934c88b52c8422d4a22e9358c55a71f1298784cc94899ef297891514a4cd3492ac49291b4aa2624a930a59ca367f58ca5a703)
(br 133
(k 6 11 0x11563aac8ac3c049ca56618e48ca54b1946bdc21a2a65251162b32951a2528f45429c938aac458a95a7031575d9297b98e55ca1cec049ae6aebb34c4a91ec79cac62a0853fb4c3f8859cb1d4afb)
(k 7 12 0x34c4693243d4af1176146f1468f148515698bb0f6c507b628499b576991a68aa9424ca51ecfe4787f14b0f8d852a8cbb97ac65a147394846989f5187b3fb14294fe0feb99cc5676fb0a3789a62472514d89bc53214e4991e2472951a365f14724c51c8e527b4690f3ec4d94e2e52684b4d623c43c4fe8db4d4b03))))))
(br 81
(br 118
(br 141
(k 7 14 0x10f3ec78a330514d699672024a9293890a0ff67a6d1c828c5a6cbdf623289a5c1c652a6bed057b83890aa548e1f2d27e414f1464d39792f7b87892e40519389a48ca161f3b2324eda62028cced29878794a444a52d30a56995e0b1f0a93fa5e295238792f4fc1dc9e3fd9df650d290a58f8959f95c5cbc60ae7)
(br 146
(k 6 10 0xb991c0491bbd131414a62a09b54972872ad2991c3c5f85cafcf191878cee1a17296a329713ef122a3d929274f12e4a99dafe2648e1ef7)
(br 156
(k 6 9 0x91b4c3be9645852a2e76e78fc045f9193be464ee1af727e4ed318c93b2521533f9da4e2a18a1c5a62a5cf0d1355cc665e15277c54295e22958e5cc6646fb)
(br 125
(k 7 12 0x2528ca1b3f2421f632a51134750f46572868874ede25d1013bc973c5121dc789f55208796a7f1343d736123a8689d3c692435055c85ccfc41696a58c94b43c436975b23286cfe52711720bb5ccb469bc626276893161b4d20a8c8a59ef1943de231489282a94661a85)
(k 7 10 0x1050a99994d91c04918959768f1a6292b191b1c91ae60aef1a6998585e25dcb47897e73cce02434466ae525199fae410a8969bc60b1302e676f18688d1e25cc8e0af71726385898a4fce33b3493b21b4b73829e0b2b4343594e7bc650b0f)))))
(br 130
(br 141
(k 7 12 0x80a548d1ee85206990952667a5d9ee808bb34d128a9744c8992e54942562224bb0975da64fa224b146cd440d622c5ee2349b5dc8c4d9493c5a63c60240cf17b84915c8acd4d38f84ba0678bdc50de301042cdde25253724c54fe17297112d323562a5)
(br 82
(k 6 10 0x3bca4a35151def110f3bde21ceef12d39de2d38a869ae63e8918e18e971def18087107169becef948d30c769bbe2a930fb4787114969a1572b10b94b846cede2f7)
(k 7 11 0x2e4f6a72ed1528669845cf5de8914e215762145d8bb8f975122ec7ba023b8b942a3e894c85ccb444ea287a128d58cd44c9011731f448429adee2644ca35762648d25a8558c8c4c84fe52fb3dce21eeb931c4fd2b48d73150b97daec8a90a48d32f1778589e22c43e90ab98abbc1b652fb698a4a5284ac51a93)))
(br 115
(br 88
(k 7 10 0x5d2349d10a44e726d1293693b1508d918a9868a74961e23497295158dbd452e3e47e262b25cbbe4647e760da4943d3b9794b43c4ec54699de4686d25d372392c0489a0213a9b8a9298684ec55de2521ae46ef15948cda9b929252a6370322e45cfe4250d4567e48c4e849ca4db157791708f84d5c84a1b3f9792f23c949fe36fb)
(br 82
(k 7 11 0x464f540c2730d7ac7c0ee8954a32899ea778a49e2891033d6762a62e7f8d845cfefb26f039cc547793b077448ef35aacba45ce225d321128d1e28abbca9a692f47d2312f89aac8192f8989bafe468fd343589d0d68d2257e22e3e47cff3b0368bf23d1b4ba882053a44afc7f9dc5e7301)
(br 76
(k 6 9 0x818ef7da4c1ec8c9a677c8d724351d4a5129d1e243dea5444bc641373f8ebbe06a722e8f9293bd254be464bd1f23e77a4c1ac9d77c8e9b01)
(k 7 11 0x44893294263a0ef94c0cfb24a9ca6b015c84e52581cfd230ef848d33be73151013c5124651b4e62b351e2818fb40e7e4e64626c7f1ead33be2b294ea0448d3a21e81c748ec25123d63e272898088b1e24b8a78d9c43d87a9b64640c81ced1229d5339206808a724d238490314e7b0a3234ec96528d))))
(br 142
(br 129
(k 7 10 0x1312948c9de8fc8c89a3e4c51f918a72ecc58ca5caf8b92ec40a9e9e4cd4748ddef108ac5d23af8b94ee9e0cab148ddefb1194e89326644e3e9d12e3ed2344b151a454465274b26c275371f52afc4694a3ed621f67f2fd522fcfb1332362c6c0f28111b318784a4b998a75e215f46a74c55f858a044658a934b88d23ebb0ef26c8d9988d2fe3e9d12e46ac43c9320f2398f75f46b164725)
(k 7 11 0x469529343c1e269a4c455a71f84bbc13a62902589e48914aa92764ce365051f91a661ef518a5892f5d83fa94bb246c522651d237794753e361e4654b65eb13b8a521e8dac42725dada46c522e91aec4093952c55ea2fc9f28eef48c69a6234c4a9734b8ac5c11b510be5cac4469528cca486a9ac5a5811b292c4bf6f25da6464ef2c4c5abcbd26fb))
(br 82
(k 7 10 0xf521e5f8f555c042a65280bec44894bd53a4a5152970149bc410a8a952b17da020a93fafc8d202f17a8bf236071b078cee021e28d34c699628acb480cedf608f80a34276324f54d0714e8db6d8089b2527f8aafe0739)
(br 88
(k 6 9 0x809df5948caca6a20223e4b033d6468d21e778c53bdeaab11a9c94ba693b47e02d306d276422533f7a82e5a6934d65a18b2145503252f58d8b922a80a1b3b40c8acb672fb)
(br 70
(k 7 11 0x31462a027b0c509d8cc0d019c878c04c592c8c225ea24b033d6b240e8e1f7394952640cf51018f95581a5b3909d24cbb316067ac96472924a8da623ecf1109629293c532f5404f625af14043c65ef544cd431449ca5f64c494c95098182a54e49ca494a242466d94b15ea2729da4c69a471f3d49186d314895fc0e034d)
(k 7 10 0x40c951e28f84da32bf81891a4af17aa747d8fb3c4f54ecd47d8f55586292f40cf505f32a4e52fb9f8f534c86a0640c779b602f1202629033d576314d349bee9a24d1f40c8fc044a5ea3d6031b1ea8190f80c964699))))))))
(br 76
(br 141
(br 115
(k 6 9 0x1ea7f834dff13948f58fa743ec2a4978e89790bfd56c510f7a8294ff6f1a68ccfe0627aa58288ea0b432a462952730c53ca5dfea721a2e88913d82a42977f84bbd646b1)
(br 122
(br 142
(k 6 11 0x85cb44cdfe13a5d9e617230bb29d1e3f9fe23c9f29616d30bb368b13fbec13d7fa9c34dfebb3cbc45da4648c1e576d31a6f17fc843c9e29982ccf254c2e470f)
(k 7 10 0x4a47d9e33521e52aa47d935478febb12392a4234c7bbc45486d7889e9b5a701a690f0b34ebc4b1106558fa3c53b219a8bb1ee970972ed628d12a58bec1fcbb2749ef113a4ab4e52ff0da4b5290a5968a92ee47331165d9b5564b4599562cd1b358788f27c1fd2a89295a70b))
(br 129
(k 6 9 0x34cff011a70b0d39f8f13ec5394ad3246b1479133c44b56289b4c58becff1d0b32e8b1918a711f53a16d352c14859e282894c4c25d7658c95a6ff)
(br 66
(k 6 9 0x176fb09f0ea4eacca58cc2c4e8c50c5276ae8309d62a5e42ff1763dd0d0b31fea74b94955d073d3a8d3255124847ba35233fd6305)
(k 7 12 0x26b215dbec8ca1e21e4fc8ca580c2c8590b45880a94fe18f2f5d82f9b563050b30fea548e020fe4ba95237bcec529352960a1294d60a90a4ad37fc7c174a514a2960a294a931d562a4c79192369c2e021fcc504bd6d238eac5f60fb06d85c8e3ab112e12f1d7db141e6462a4ba25cd3368912a51b010b169c7dfe14b191e2ff0b36387facc96a1aa5458b10fab94bc15ee77)))))
(br 151
(br 93
(k 6 10 0xfb20291c2c25e6a1566d31e47053fc7b84bc85f612f217f8b931c90bfe0a85246829233bca97888ca0a8ed5c338f3210e2779b5f619da618a69bfd2e93)
(br 75
(k 7 12 0xf518a43d622c526fb21e43dea48e0248493314a5c0431642b17db9c47e4647d4a47d1248d1f5883db9d4e2e5ee31c31e267b8b97d9c47db4d27050d37392644d4e52d0f8092114f0f629218f82971d4367e699b469b1c629a7210f539d4f0f589eeff)
(br 105
(k 6 9 0xb120aa7156414ff589ec1b49d7f9e243dea82a24878ab7fa0a152f585c8c4147ac2cce0f17fa1e9d12d7ac2d1e3d442c154ea5)
(k 7 11 0x859e22cca554bd41ea80d2cf14e952e7266858909eaff42d4e851e28785cc8c7b3ee0a0858ca1ab32527f8fb86aa48c8b34990f7aa7616f703bc9d56133899fe85aae9a1ff330f17aa0af721a434f78ca1f0b13a1dcf585aac89a328fa02e752849e02e71ea82c2d0f3fc43e1682bdd668b10d58a321ee8587885acc9308342a9c4348d4289336ac60a1fe8084b4da892c616775589329de2c7))))
(br 145
(br 123
(k 5 8 0x63a35667b11a9b11abb0ab9ea9d4192908727dea9d1525d93eff31d1b0b)
(br 88
(k 6 7 0x2749787bd4aba66638e787c045d9a6214936387a99e6639c8587bfc7387719c8f468870ce6d23a7b6986d43d2f03)
(k 7 11 0x1eb0f1670310339e962a52a40c1748d87aa455952d335c0431d6625d529312e40c7fb4c9754b1487869ae60618e69bfc69c2c599527390b0f17225d67039e81adce4cdea1de7b8fc3c7ac2c42c47b4d7225d6703a58879a6ff3c6269d0f585847d644bcf60631c36d649998e0f2d336cf4abc4dfebb)))
(br 89
(k 6 8 0x87c0c80a1e274b14049381b9c27dee819562144ebd43cc0c7acd61f0b025e267bc0de240dce14e99a16f5256a1a66e716285c0e1eff)
(k 7 11 0x86ca5170e734e062ac89a06a72ede31d1ce2eda655bfc81903738f51a7038e85894e7bc3cab39c5d90358b4dfe0195629369c0c789a634e071739c899ee40dce6992b44d56ffa69ec47d0f23e87c4c8712687ac60640c878a6a3b3d81a26a7226ab2c5ce2c45d9ee56cbb58c0c878c5909632b10373a1e3dc9d78c4dfe97)))))
(br 71
(br 146
(br 88
(k 7 10 0x1e48d7aaac77a1ec710f7f891a1effab8bf4988ac3c8597642e1f237a891afc3f93646915217233cc3e0640c469de4dc3c3d5093fc55ce9d076c3dce21e3b8d34925691bd43b636e77f87f0c5acabe2742c98a2eebe8d94bfc3fa4687c760697)
(k 7 11 0x40ce73c8ed48a9c739764baac25276c3c3d5038e90b76b4c84b9d4e4b41e5a64b976f51a64bb9c7f879859ceed55a5442dda34c3ca35ea159698df1d3fe064a48d21e8dbb5ce216ed2167f891bfd0baba4c7890b6991af51a646c0d769d0abbfc4eb9c4ec0e5239c216794ec0e3a126ff42c43d1b4eb9ddab9))
(br 115
(k 7 10 0xed0957688b25d8aab0d34ea52255024a51a07f98bfdda11976a460aa70ff1053f90569cf54e26cd320a7f8a8d3464951728c9130576a9476894a350d20aed3f9293b61e267094a48d22a4ba6c8b9fd3ab1)
(br 129
(k 6 9 0x2548d1a694ae40ead38e88eb4d2a3fe0aa71a63fd17404464d34e8ff295f823291379a70b82a949398a5d885a749225c82a2efb2fcfeb1)
(br 122
(k 7 9 0x29c3c912ab0bb558d353a5421f590a7584f2758e848c92d32fc8d94a7425e024a53a538bf3f90f09d94bfda652469d643fa5616a52525261e1fc9ab1c9ac3e2e235352b2a4c747d91a4eca5fe43e16b1)
(k 7 9 0x2122754d98bfc7fa1e7d8a58cbb4589198aa161378594f1976c1411ab111aa5808b116225d4b017f8a50718e91ab17d852962ff16248cff8aa170542d24808ab15634962234ab1a54b01858bb2e480869c15daa514d3490542ac5f72d)))))
(br 130
(k 7 12 0x4495984a9c1754eb90614f5ee7689d9f50ba48c71250b2168a8c79ea9c818a7234bf20eaef70c79e85720c9eed8c90b0c23fbdc7ba2a1fc591867aa75c8f123e85d245263e7bafd12a507ba1a975c886ae6422549a8c769a5c8da487fcf4a727a91a5e12b1)
(br 118
(k 7 10 0x1197ba948990f7baa4b1053bde32548539e5591663dd4b1923244ca726de2a9ab8a5282a9739d47d8a51eea978a3e44c52bed0b968a93ec6294a54bfdcf4d113529522a61e34c20d6652c661643cf11e287d6478ce487aa5ef3b)
(br 88
(k 6 10 0xf5084acdeb0f06f1fd4ed314d40d4e4552140cacbd434c1b68f23a6a6b094bb9c2753d84a422366aa0bfc3fda60a92469daca6a52bd49abfd063d4d30fe7ab9d4f17)
(k 7 11 0x975397e9d14e5985f1feb33a886cbc7fafcf72327a9132fe13354e87f88cbde6aa762a343c53a5394d7f8f540c34cf18abfd0b278a722a26d3a40d4ee70a747e424d4739e2a934e2aff1397ac2cba1fe3d4ff99a745493669899b4c464ea9b4e9173fc557e4c52122b412627abc48cc2deea5))))))))))))
(br 92
(br 106
(br 128
(br 94
(k 7 9 0x4657e9f112ab14b46e0a23d233f57e11e751ee6b10b9e90baa90b49e0a8955a443690b20a8cc6cfe1eefb0c6466430b408931fd2221c3fc14f74c849df6819057b98c7ba1e4647fc16367f10f9a90e82c2d1297)
(br 129
(k 7 10 0x2948c9de7ea8c48c894f9763f49199546fb1fa4591506b9bc8d464dd0d3f54abf1355183ba656626a7f3bc778fe9f14699919352829cc3485847c2cefa5a6b3d0bf4f6521f66afd52ad452a329a91f43dfa1b4868db290f65dd7c999191b23e1697)
(br 143
(k 7 11 0x1153ea1b051eebf0ef879158c8ada77352dd1907b4a922fd5fa8c82aec3d9760b6f72331b4f91b3dd3221c990bb318ee77a2546b50b31faf79d9273f5198d9194142e932770ed8c8ed4d50d44ace1697)
(k 7 10 0x1e61ea52fcab156bb1561fdf613c45c561e2257ea30fe22cb3879191f687bf427c2e960ff0f9aa5c3f9761fc52aec97a5e167782965eb52fd0548dee771053ed3e4147ba26bf459232770f15732bec55e4689a7622687a2b3b99afd4641452bed764143fc8cff08b2ce770f13efb10e82c2d2e93))))
(br 144
(br 123
(k 7 11 0x42c792fc91aac77a8c0dead8287ea8d7e2ed6a5f10f1de85cb477c8d562ac8d9169f22a7ea8d7e49cbb5a9b428c8b27a85216779dd563f57e2ed6aa5105939057ea4645496a3f05a18475294f4bf3fe5a82bf6364b496c961697)
(k 6 10 0xa55aaec176a55a88fcb43b89395c152f0b1464b87f8a895a5d4e2d42373d4ae5a53d2b87a5e1610b4acc64ccb50512e4f532256978fad576ff09322ca343cf221ea7558b32956aef))
(br 152
(br 123
(k 7 12 0x17e5aa4e77c4c879f64b4fb2d4ff0fb4990b0f54822c8589aac28d2642beddf1d11b12e5fcec94a76fb3f92d156879f71d2b55211232beddf150851dcefa082955277ced6a96c348d95611b9d91b8fa5c529232d5a94b25e7fa531b25aab0974994b3b878912144a61e657d845a36ff226ed12a48ca57efd0fd498911fa8524e937d89f0914f9c451bbe4705)
(br 125
(k 7 11 0x2dc3d522fd2e51a4c43d0e282851b41950549ab482af52243c931fd052fd2e4b4475028511d40a4d47151265a848a9697a1c9527649afd2e1232d24d46ed0a8c74fdab87fd2d134165a2b4a325243aa526bb)
(k 7 10 0x1135f32a4d16bf2d4539055d8bb12a48aacbf0bb1854a48ad5da0979d838a5c6595ca48fa0aa889da15059e89194a9e1efd0ed518ed7ea1e2264ee1aed5a848ca51f4560aef20a1da8b0ed5ba8d7e08951c7d6a296ed23e76a1f2b22a28d4e3f5db1b4b8fd0a951a3eb541576ff)))
(br 140
(br 64
(k 6 9 0x47c4994a21d2f0b14a42d6aef146276ed528ed4bbf44b8fd42d154293f54443bb44bc2c43c552645485a5d7afb07b45e7e918bf0eaa38a84f67e91ad443a5d76294b510f43a5e1703)
(k 7 11 0x48cfd1db0b40c879f72f21643dde1da977d89781a1c769f625e06bf1de7d8a32a4a514abb818ef0a949bec2952e1e4bf10e9712eb3499235dc0cc34110327efb5488297f033ed2e3bc2fd054bc0e3e5390320682a5e1640c919519fbed7624ea522c438fb0b349c3e5e43d3f89aa4bb236546761e487126bf7d94b85a5dda71))
(br 132
(k 7 11 0x10520b0b17a4ad264a63f0f22644c52e524a6570f49852d2f0b129b083dab45195f4bcac4bafe830f8fbb45fa0a4350a43cbf4152643cbf4157a0895a8895fa8cbb1419792ba5a0a5fa5e3eff097858815062a5444bc2d2912e40923154990b22a44aa4958ca5f90b4494e975ebec42d5a2441fd520fe6551c543f946bb7d849a174b0fea3217054b9271464baed0b5a95107194a4c244a33f8935bc557f03)
(br 72
(br 129
(k 6 9 0x504869de8fcb4b50bf8acd43d8ea3ec6b21a5b4fc8c8a97eb709f3c8895f82d9f45511f7e9952e93)
(k 7 12 0x3b4fd1151bdef0d05693e1e5f90f4367e2368aa1a5b9b53efb21a82a7e2b6461b46526a5bab62aef1ee9f9df1f2162fc4b9bc5abb482a17237b9dc8587ebdd7e42ced3bcfd8790f07596c342a67e525de4fc55f643c56a2477c8c4fd2b5255b152169782a4c43c9721e937d93f0f296d25ee7e89f8859dead8a92e9348e0abd))
(br 160
(k 6 9 0x51a0aef15248dde8281847152cee1a2768d9fca93be2af710e2a52e4a84b5530f10d3fa1e61498a95ebec5a8bb23e7f4ba462fc9e97ef711f4baed4a49c4b9f6a93bc4152e5f9c5260f25fa4d6f03)
(k 7 10 0x10b40c40e568fc3cfb23e25df72d2d448e1f551fa4a9ee5f8f72fe5a3dd6b0d1034b96a2d481a5df62570f12efb978fb14e32a5c87a1a8fad5ee3ec4bc0d7e1ee81ad481afc4f92e1fcfd4997a24ca3a5e06fb12e81841aa4959ee5fa5c5994a7e9e5270f0b312b3ea5d265bc16c271))))))))
(br 126
(br 152
(br 130
(br 118
(k 6 7 0x16d959ee17c571ce9da0df71916a1cd6e25c289274b9dc7c22e9622e4e4b54909d38a2c9fced2e254458d29d0934e9857713)
(br 123
(k 5 7 0x12f12e4285da748508f9953a974984590aad1dd4b3b)
(br 148
(k 7 12 0xc24bc3c25d277d9fe0e72b87af44596e2d70f2de5616f0f9dc7c4fcae4ac5865657878ff1176b0f65fade3e3fcb72947f96e529863b0307b1c53a1c54aa70a322d2a49c7323f034e83989f81a74f21fe87a5c879cc7fad70320639ab44ba06a5388951fe49df64ad3b8787327e069d0fb40e7645895d3e1ea5308ad0b32b61ebd48a4c0ff8f87b81a74a22d4d2bb)
(k 7 13 0x13a43c2dc4ebea510359a448984bc4cd244d4a40cff057d2f499fe8b4e94b1328aec38851a54790b32ea467a25e3da94c229430a1459a454e16a511742ea1430a95764eca30714b8ca5289a9957a7b1a681adc5193b43cf66921e69a0643d03a78e61cd0f34a4c52afc51895c3ca583da2e4f1340ed622c45c0c418a79c47b45d2dfe49c57cef959cd035b9453b1f))))
(br 118
(br 115
(k 5 8 0x518bb95c742eca37dc644b93b51c7c18a539752e2557627a6d5185da55330954bb156b1b)
(k 7 12 0x44c1de363be273b08728c3da5c3da2ca280c7c25cab8e93b14d2f52e1e556ff8d8952447b9e42ed565986952ad424cc23c879184912bea69c5fe4fe769789cb48e92e23a8fa2e667b8a5a8c95925a5a5c2f53a3dcc28b89afc95a7655843d2cab25f1b7b91d4b44592ebd1de2d5764bc5acfd2f3b89c644ec4b98ebd8ca3612e932f44fd2e194ad7bcee26fb))
(br 142
(k 7 13 0x29cc5129314e2a9087328790f665699f61c4515f8bf1e4718ca74288e229c4aaecf73091f0bf999ee818a38f944bd4e814cf26117e7b9c49594a941ee3e2d5195d825c8728cca8ca9c39cd32ac9a28cca21ca58c96abb032cee1e7da32f7a88e710ebd14a3292a39d035aaec4392a93276f7948e734c738eeb52067bc64559ec8fa0644d03698791948da0695ad5ce0baa79ee658788744cf78ca5d8a81)
(k 7 11 0x62a0640da640e1f2911f11f5f85169a1e9da691f40cb514b2fe06d32070f94a948f83ca5d8a0f29d29ac54a61e10ac50ca9d69929047ed31b69a1eaa96923f5545a757ebd0da1e44ba1ca32d48a146559b429e6d518519b497439942b976b59a83c92ea72769aa9abb21e8fc054a1211e52ea714e548465032121ca3a3e794bb157ae7))))
(br 128
(br 118
(k 7 11 0x47c5193a39c3c29b5322e1e47c5ed4d2f2f645cee3617b4b1474be5b1b2770f7d93d08fc3cca5acd42d92f438792469b2d899130d32d85a5c0792d6770f39e7a0bd4ee9f0f948a7c6ca793b9e97f0f2760f695a6c4c12e771a51f0b9692f46d1306f25c83348a33e83b9174b3ccec28d264792f778ca9444e5a8c9ce276498b573cf42765d4893b3ec661eb3)
(br 115
(k 6 10 0x43cfb40d352068f96625b0f0f624d771fa6a646989d599211f72f4baf49093b8c8a7a7b2d1599dc661e4d44d45192e5dc84ee8ccee3e40c7d9fc1ae96818a69ae66a312f2896a8caee2ea5)
(k 7 10 0x3ecd32ac47c32a4da69921e275a65faf45e95640cf2176831e5f64f45d9dd6a24d1f16b032f6322367f0ff035fa940eea7a057a24cbd25f350ee4bd1f3287724e5b4d4c85a9dcbd59812e8f2dcee9ecb4a7beca7893253039ec3d4b0b)))
(br 144
(br 82
(br 93
(k 6 12 0x4a49eb9c4f4d22a29ea526d1a4821f64bca4e212645b4c1dd16ab25e7fa5ce722f5b30cb431e3e2532b4f4d21172d3b83fa648fa569773ad47d92995929292618fc1519)
(k 7 13 0x69c5ce72930511769a0a28c8bb4df7291297fa2e45da67d9ce22f1f0978fb9d6a13b39cbd99c5e323bc586765ebec9ac7e0a9d23247e0a2144f7392b47cfb638a5b9da620aff13b2372b8fb9d2ea711b24ca71852e11b4bcb56a29e95a5cc77d8c74ac185162d58e2652f1f82825cfe692f42b65e47a4da70b10a27b0b4b90b7da3229efb2771f4660af7))
(br 89
(k 6 10 0x2144ba4c9d0392763f0b3dc8c90b3fc42e0a934b90b3bcff3dd565a9ce99046d2b7fa16614b83792f1f82a32275cebd)
(br 75
(k 7 11 0x11e9a9fe1a71309f49bee3a27a8fcd48693d3156b2973a04899f61a7550eeb50d21fcc53b9272d85846e9e46ca6c2cee95cb5fe12b4668f1b2362d65624e9b1f13d8d91d95bfdce99040b14f77d8233478db148dc7dce09d92c6c5fc4c96cadfe29efb0ee95cb616bd0a7d25fe2ec95a4df609d24e774f14f4bd272b858214bd4eeb22c33b49bedee4ad4312b73a169314f85cd42fe3646d4b95bfe3f05)
(k 7 12 0x7fbdc5ebecbf18ad30812654e1e53ae720a414799485aa64bd2568fc153a20c51b9cab538b516a81474738ab69af58a3ec55849bbd1f6997e315f71712b5d8bb5a97e2eda6ff09d5e88da56ff4cb9c4ec169a7b))))
(br 140
(br 89
(k 7 10 0xbd4a48fa525adee294499c43890af7a8c7446d3b4e9ee2949fa4e81a4e520ca40d2729032a756e49c7c8fbdd230512e4e90513a5a9524bc4c999298dbdc878b525e2625def513892b14b87a3646def292972f23613e1e0fe5d5491b4bced22ed)
(br 82
(k 7 11 0x23a47e0a9d0e72f68e8284bc4c49a8e76ed13e25e1e3b97a09f9fbec54c3d2625c3ee1e937bca439e7a3de521dcbd39c3b97a73d85da8113a8997e7b9ce3dd13768ed3dc4b97e1acbf3e8f69d9f873aec89bb4f740852d032ecf73e85fc7cf79fc7434d4640d7e7bca417b4b879ee52c9da5cbb89bb4e351)
(br 75
(k 7 13 0x62a04bd0933883ed3b87a4c28e0689aec10b1343d0ec512b51c7c8fbdc8194b8f90f40d13a89ef3f40c744e89fa4e527b9230513a4ec899465b25e9da7e51a1d0223ea3a52152a3415139dd84949f6898fb44e77513890f0e794a8efb44c51a268fcec948b517677610877da267bd4522ed)
(k 6 8 0x31412699206a31d05ba463f05051a645ea069da8893488732d4a340ca4205461399d9ce5ed453a52cb50bd7d956739cd22ed))))
(br 132
(br 64
(k 6 9 0x47cfb146e70fb9494d3ece7538d35d85ec3ce7769ec2ed1f7f8a70ee95c7c932c2bd8588fc3dda21b1b1298dc7c94bedce97)
(k 7 12 0x43ce72f425e7e7d9a63edce9912b4984aca29d8f84fd269d9488992b8792b82a4c4592e4394d4a61e43d7e4a60b1f23ee7768d312e7d9a6931f65db9d32710973ecd3499297382fd3a6287b2cc49a5e52795e88fc3c8fb9dda24c5353b1f2265363eed10f958ed0e6b724e3eb309ec7d2b87a5e0a91))
(br 72
(k 7 11 0xd32ace70d3819ce8125abd11f87bb49696a1e4b54097a3fcb721e938288fc3c8fad5da23e86b9c86bec7d8499ce570fa69ec8f92b87a1a4351b09395c3dfe39d2d3ec28c7b8f94f7d8732d6570f76849c3c9dab71f8285ea3c49a6616971565a8938790d7392d5e88f83dad6570f769030930a7739276187cac196c24f5321dcf60ca735bc7e0ab3)
(br 64
(k 7 11 0xf6739a628c819ce879ed6b1f0b57391b3eca7c3d2f250e74b87ba956b0d1f673895c3d0b4b84bb9d6a25cfb04ba3c7b4a946d30874bb9c28e3e2569773ad61b5107f96e3e8190b0938bbbc498b79e8ad2dd2a51c7da6294a925ca30c54bc0c28d2b4ba4e1e25c9340df610349a8c3891b43d1f43a5dcf61)
(br 56
(k 7 11 0x10b27e62c3c598a32fd4b2d1da528a585ad41a71f1a70339d325e8e75ac9425d2625cf77f8b534c9696af752c343f93a10f95845a1f2b4ea5c4ad3ab349828dcf1b0a3738a33dc7da56bf49c3c8d84acfa978fc15da032c153a7b20ab35e89d25c4ae1e930fb43d26a323e7dbdc43e5624df6bf0932f5f621687a4e5620c34cc2930fa978fc154b61)
(k 6 7 0x2568fa54bd0bf958b71ee3ea523e47e1e255f62fc9712eb3968a514b0b5ad24968ff5a885a3cf72fd4b0d)))))))))
(br 91
(br 105
(br 82
(k 6 10 0x11f27213a3f9612b517218f91b23e9d10ab198bfc42cb19690b2631542bec455fe1fe2162f157dbc44ac78ab5190b694afcfe22cb129c9e9294f60a5888bc551f12b295f9fe7303)
(br 138
(k 7 10 0x7892525a49a42fb24b03949d4121a692128e733b7d890ab451c7dfe0ad3fce606810f15189340c854e87d2b48fa069d28c141314e4cafb0ca3bbfd0a10340ab52645d033fd0511f2172d7f91724c5f95a95cb5f6474949b5250c6308cb39819fd2a07f4adf73b47c4adf67fa4c87c0d3ab1)
(br 145
(k 7 10 0x4cc0c84a63051fe82925868ff4155b2911f11f8bca5fe4a606263032631f82a74264ee21c21d3a4aca499416070b1e2548e745c2feaf0323f054e87d27a9d4cc041270d788951ce9d808a3216931268f9ec25662265e245c8fc1499429ddfe0fe9d09e96cfe951b42747fa567a20b5b569ee06b1)
(k 7 10 0x4a478a0a9d05fc5d297dac45893b47ce74ec0410d4eca44ec7e0a11d92ac42c55a49432a553a434db2981807ba5c353b290f64a53986ac5ff3f2064a5fe808a78e88509128a52ad29c809038f90140ca5a071f28a760a3ec4287f4ebfc127177d81fd2a254654ec76062448510a9520627a75fe7b0857f91d819b56331))))
(br 129
(br 95
(k 6 10 0x56ca41d647010a0cc47dc8e4a3c63a82a742764a15b2940a3a2444e53a5182c54236ad8a8da1cc1d52b151f6439b53ab114647d15404274e3293f9012c445d2920a8b93c949e26d3fa7672a5)
(br 115
(k 6 9 0x10d58859ca60a9d0b1368b15289d3da8c4753a2529d4a86d13b52d5b949ed462b49d2526d2cd63250a31fe7e414a32622667f3d5398a1fc7f8fe6d295631b)
(k 7 10 0x4544c5472904ec54feb1094a8e6221e778a3a1cda4ecc5631d1398ac1485848d3a759488ca62812c63a1d4a50ca56ac44094a62840d862a262651472b58c75f60fe538a52cd3b4110b1671f8ca44948529dcada4ac48a9265394122b314e8568ca28c329fe7a9d58ce60a7914a0f72524b17588a5c944ccf41b4b39eac63a0f7270f72346e0af1)))
(br 115
(br 81
(k 7 9 0x9d29b011013e8a93a93952d3b2913980a1a3bac4868ed48c2fde31b8486b1e28f93d2fe631b7f9f66d0ef8fa02204868e6759492927f1f4060a3ec4a9194889178c6dda7b0f107742c3442c1562464957684cbc44cce602a5)
(k 7 11 0x95bfc3b612808959fe0a4adf7271da17e915885fa7ab103dcfd3a1ed22ed8485697e7f7d89d13a1db094c52a2569d909627f7f87f3c413e7e9d0fea582c6c2b5622c4ed36966095d355aed3d8f10b60daf135c8c2d93d4652b35a9450dde416567b0b63d87b9d839c1656b34e8404ea76acc3fa95530f))
(br 125
(br 81
(k 6 9 0xc52c487bb4629da5890522a3dbb45fa54a390f4654e872dcb43c6622a4f19185fcac5fc5c272652fe575713b8b8ed95c3e2a930ca0cb236291d23279096c5c4e6631d58957829945291d40afe2a85)
(k 7 10 0x10545c58a0a76cc44a69a1453f2308147642474ed5f94d2b4ed22e9d58827a749f82c542fe5a42a94414b18a88717e7f548c517e7fa2e2460b1542c6c948f176849ca66229a9d4b48e91758a144e952938a8a92154b0f))
(br 135
(br 120
(k 6 11 0x2368ac148ea0a91d5ca5a4c0bf4295b154054a4356210ab313a56c55018291527ab10b159a2a938e88c90e9d29a8b22a59a4ddb3b)
(br 130
(k 7 10 0x14e85a448b0e60f6ef2d88d96d661cc779665b4e8ef4ad46295151662549da69315690152935171f20247d014ec3b4f32b3d858ac295256ad8a8a190153ec24049da68ba7959a4c2c6624ad238f92b4c62a4861685)
(k 6 9 0x296422c5091152d8a545c869b0b17e1d4f24550bab94b42d2b498b125685c852996bfc918bf47e362fca69e4a59d82c4f2b329617010529670b8c8bf534b324e1229aa50a58cace02ed)))
(k 7 13 0xa516652bb410d4965275262ed8a82963e8a9db4b090a14814c4d60ea4c5db15458ed296573351852a3e9d2c636bf022d4a59c064e0a5459231904ca94ef0108b808ed2747f8fbfe3652d1b10b2b1da8f8932449cac62a10a6b24d1f91bbcbf51c149984f60b4b9181d46b5188ad2425ea58acb51733262a48a1ccc4f5052c5067f0b6a796c6dfef1))))))
(br 86
(br 118
(br 120
(k 7 10 0x12548d2f4ec93c1491848c34548ff159dbdc45bfc44d1621c7d94387cee321fe87d04519133fd0f45944e217c829167b294fe224436462262a5154a4c10f0917651c364607198a5e92a8e2649c51c64a9058a24c643a0a7f8d9270f6279fd1912b43aa61ee7)
(br 152
(k 6 9 0x2f516bf2d4455465da4f050fe13d4648d7682b9c8d8bf4151622cb5236e73f85dc251546e6aff10d5a9438293b2d5053f8bf47e32f722a4ee321fe4a39c464a3514946393918f153fceebefb)
(br 140
(k 7 12 0x1f63d2ec879f68d8309028ba5863c2e73770f743cfb5f8b643d3b408fb39c5eaad2207120696a32ed4a4ecab1768db9c82c4d0f0e72bbecf73f07f4985f85151a4c5d8e751a1ce242c5198efba091f39c7dcec85ccd0231cf723e5e9cc5586f49c9c46d0e51aa5232321e21e16152937d90b3ed0f3c842cee8b20a2757e933089dbec47d3b51afc85ccd0247c7da4c828aa1f687d04f255af52315)
(br 132
(k 7 12 0x7111382ac45d895c3c45c4d7e9328613e4987b4894645d0e0a11222d0f3dd0c28c8744aa56a1fca32268b43d7f1f10208f87b1c8b3c89e8879ee8237c14a1aad22bd21e9392728248d0e3649c778d655ccc9387f28e8628c8754c6d1219c49aa47f152a32ee46e7)
(k 7 11 0x39c2d6762acbf29523898bf8a9513be1ef711b5a9153dc52ce2a35fa1e43c3f9469ac6cbb73bfc93861778a510f08ba1c6cc29cd84e21df4b49ca19de939ed2325677c552305151518912a4529fca349843cf6910f2c75e93f2ed2707f92c6dcefb)))))
(br 130
(br 161
(br 120
(k 6 8 0x9d9163bc8b3dc4c3fc3c28cd3498fe5dc8c539761fe855885da2c538fe85528d30512c97614516ef49c544994a116a548ddef7)
(br 152
(k 6 8 0x8ba26d3256538ff0f073b4e9639e4f291464ecfe698459fcd37fc54bb0fe7f8a31fc770fe9f2ee46f7)
(br 144
(k 7 10 0x9dc9cfb11624c6f5dc7c5dc2c3ecdeacbdc1bc937789ab4c6f8f9ec2f45f2edef2310a37a6a4ee464985dbbd3529323588d35ec545186128c8a88b8fb4dde0ae3bc6137a2dee0fefb0fe1dc85558459dc7ba14f21dc8b24c589ee8537bbd76a5)
(k 7 10 0x44c250b3dc7f88a3fc51a4e7e52ca447d128a81bdef2309345c563246c77d2d274fd230ef4997b1594a448f9292529caed4a1fd0f13a5d92651077a4ca2918ad041e5a61265b5d89ca2ad30a5308f2bb3f8499ce9dce4919e5464885dd9d0f21e7b23e1465dbbe6a34dfe9197e12b1))))
(br 141
(k 7 13 0x589fc28d621bd4e4fcc644cfb3fca448962524ff1508b3088948a431f11f94891ca5332723f0b2822168fa25224c873a3eada251548d623fca51c41e4a3448993fac491a465290b4c73a3e91a2a4a54a23e94cfc7bc8c1bd2315a48819cf2947c30a95234cc6491a2a7b92313b89c55a6f1)
(br 151
(br 105
(k 6 10 0x52ca51f23e47d3a58896a3d761126f2954e0e6911630921f310e61ccd238c85275f1621aca710f30a4cbb949092ed6f08b969274b8fa1749033c85122ed1f3da6421477a4e2af1)
(k 7 10 0x22a5d98c98a2613ef72edf7271767d871126fb7bc644e9621e2a34989db1d4e52cc78f87896c8b29455c8c8ca42fb7b915252a514944a52b10a59d9f72122af15dbbc8790f3992145831c85764b53524e2a31d0910f3998e5dc86461e48b2821bc6390aed4b0b))
(br 133
(k 6 10 0x5aa244851231e2a57e4653049c869a24c909a463976459441fd26b18a8589fc9f9185d90a459bc9f2823ee42589fd4b5722a3be422aebb31d628f)
(k 7 11 0xbed32323fda677aec4cbc448dde48c4ae2e28cef9197da6b10ef34d269a8d37f87f9f72112634dff0d9f927226d35292734c58bbe47291f614424ca3038c8519273b0b13fc0c7da26ff698a4927212f4511232fac5df150fe40d238c9151625ec8ddef7)))))
(br 127
(br 120
(k 5 6 0x13d13d73d345d9ee34c97bbc77d362aa5049c55de485152468ac95a6b1)
(br 144
(k 7 9 0x4b576ab0bd45946bf04cc7d76b512d5d85ec3cf212d44a2cbb558995ac2c5d8f216296aed565abbc2ad622c43d8fe47aee5a1628da8c8b8f87da3e92c5ca48fb55cadc7e73291761ea652623c9323e8b0f242d17391161fd1e49c557ad3)
(k 7 12 0x58b4c595a6282d352855962659a93708b9bb4d7b1505db9cab778b585830a4c4990339c939ca0424e5e28e72b1698d31a7031168790324da6a52163ba0613ad349ac45597e1028b2c5a6244d322cf2bd8aca42fe06738a32ecbf34d030a36997e930b59ab9e522d44486522526d30bb69b9d322fc0ff353be52e71ceab07739d5639c855191713950cfe48ca526d3588989626514e4488f589e57b09)))
(br 115
(k 7 12 0x27f2925258ce45893f1debb49e520ff1b28c4c94abb8cbec146812c469c96524d533040cf66abb13f2fe37298cc0c9e8a34492f25e871dea35d8698a951a9c496967da4c3d8998f4b544a46bb9483f9774724d2309d2ee47411774d4c8a75e869894bec9ac0d466d2aa1767dd34f28907f5f87f7dc8d6309035ccd3a0ff235d8bb5292543c45d1291c245da4e778852247f69c3562f1)
(br 133
(k 7 12 0x50c7b9a72f7dc844d56a699f7090969265ebee423ee134d15608f5a9a703948242b563bbc498b590bdca09a7034c8873ecd31deab58827dee27d8efb2acd35ec8c8189dbee6a1767baacd32821bc7f9da5a49bed623ec22deeab126d35ec544652145855e42bb1190df2145bdd5650c9f23c4652d24cde3faedf62428f40da6a5)
(k 7 11 0x1390992c5a634d7b0908524d0f5282ad0b0d4b469a4d62f10519a6194693fac4698fea58a92129431c7f93a6a29c3d91b529fda6b1968732530f232af9e2a32ec4852d9482bc84f18ab4d261265498e69ca4639a7155ebec2056a69854a6abf162d38a82ed6a992f45fa96327893d24729454f192813ab13fb4c5f9a7093c63703))))))
(br 81
(br 146
(br 118
(k 7 13 0x1dcbf15644d155f81a4fa3fc5422d2325cfe4ed7f137889713f51e268dc5632f72928f91f4ae5246d2b9692d5587111f91a5aa95f88ad24316362af230a234d36272d78bfc95a3e8c897153238094b2472b78c3c6297e4ee324654d13f8c9355fcecd225c4f99489a1e3fafc9193e2067f1921e2063278cad26fb246899f61b47ba185d92eff4047fa1ef19a9232027da5e32e7)
(br 142
(k 7 11 0x39cff3dc48e33032461a67da4c314934bc0ca8a32e74c9c43ec5fc0d5229eb52062a4857bafce3311238f8bb7382fd1973ca5f629cbb0fba89fc4baa4918a72ed2f19818fb2a44fd2381c65ee8112e558970f285698ab7b8654ed2b256937d81fcc591a5c4ba5662bee06b11ee2ed269d8f72ed238187faec9d7387bcc440c775d9ef233a849a7648e067f1fe9db4d62f1)
(br 115
(k 7 9 0x1039ea029723234e03231217f87f9a73d7893d1dc1de46d380d34424ff9e89e9b6033520680869c04da34e1a1019ea327b17e389a68cc8d3b290d34e8d34352e40cff0f169d3c404f13f8f169cf4dab1)
(k 7 11 0xf127e4fd8a80a2a2c65afb1238c879232b513a36afe52588f10da27e994ead436afe6b0312e47d0336891c7c9ac0c50479a491b8f862ad4bf819d6522d440d6a3155669cfc40d6a698f71fcd378c8c53849ca4e2699014f49ea03354a54d3f8851ec909f4711414b636959dd8a974c87d9e22526d4b9fc7885d4b90d4b43ba1556c51264c50a0da96c6c4b50aab3bb4d62ff))))
(br 141
(br 115
(k 7 14 0x4142c53a76c25213c44a4bf7da0a2633347c3aca5fe27278a25da711f64163e3b6624b47d3ed1d414f11e2edb09294152129a2c50b0910af19e83c54a9d5fcd42ee3a1d61211275948bb788878eb090899ea1af176aa44c5628f83bc7e0a1feb178b4c252994143d9d54e4149ea1b3f47d761e2a54e9232943accc9793587bc5db19)
(br 118
(k 7 11 0xf12623154378bdc80a330f1f61a4750752dd8602404f11f6988ff789c6861617dbc66a14d7883ad3662ff43ca0ac278bec1634da7ac301628a3a5efb43e332d0a952d6a1199db152e4d4c5464a908762a5e1f1f)
(br 127
(br 105
(k 6 11 0x13d425311624f5e22c6624c4ef4905853d42bc4ea1d4996283fbed315881529524489a69d444ac41de9a9980cb410b3d589120fe224be3bd3480c54eb1f)
(k 7 10 0x4750a3c44bca65a8f9c44b6522fe3e3ecf112ea712e7daecc63ec78ad494a7a8fa1e973fcd4038d0e5a7594829b3396c040bf2249b4d96bc54a17650d3d3abc41d65a2947897e75818f12948142cc63aa9036d34a0a422acb598c74ea3ecf125c9687742aad62206b525aab20287a5d32c5))
(k 7 11 0x29429602f116294a6a4a5321a6b114b157892362bec3c48aafe6a3c494bed8b0314e6296216315242c542891cc45fa142c52e9192398b15ee22afb3dd0f0857bcec1d62a215ef2d7885a94f7d97f3114af116a5f9e3351f698962c581c743c50a4047bbc54a2027f9193d47c47ce227563493c66a4a5152d71f246f704893b0394a02206a510b237b8a58fa66321e31521f0147da705))))
(br 156
(br 118
(k 7 11 0x559312c4b52ae0b2b0b182c8c1e25fc36764651591bdc8ea2a52cbf8f83fcc455bbca5c7e4624c589e3054345a9315fc7e56ff0894ee3e14b77c041ec6d3b8ca5fa330991b9c4fc9f3be468c9154648a8c78ccecd243491c744ed031510e9dc652647523465cefb)
(br 130
(k 7 12 0x2ec8b20695a2691bc443642089d85267d43440d4a91a74e32924640d237790348e32f71de8c8a527663150699de658e8ef9ea1a4f53527ad3528738ca7f4d48a8f62f9231ec5f32bbc328658aa7ad34eac44bcfa13323ab89a9a7131a677c8e5a232fb14b69c5c44c4dce1f673a469d22f354641fcbf8bb4e7701)
(br 142
(br 125
(k 7 10 0x81d6c39d125d1ceff24c8cc8c225192f8fe7b8d394a2aa51128a9514a5ce818f7456768112d98a2a0714ba141c50a819b4388fe69a969e0c6851de819b4c544821c3f2269798eae45e768522e77a4c77c0ccab1)
(br 129
(k 6 8 0x464a0ad48c87b2eddee71de4ba46f10a8c64e20e3199893513b1978a942ed6a29c9893177aedce224931167f5f843cf416d5249a2632811313165a3bde2b1)
(k 7 14 0x10d44c34ce789873cce12ef055cc6ae2ec52afe3e3bd31738204b64e976b517658aac4e926bf1def1296e7898bf1df3d918204a545529a5a4c6389e3d9164ca744e83bd2cab42ac5a6ff1195f9560ab77bc4b5c66262ec778c53bd0aab91862c4c78c3676f7)))
(br 115
(k 7 10 0x46436c0457cd31f46d86ca40ef238084ec24699df011df0d948699df090fb77c8489a1af10da48dde69c069a992423ee3240cff47e1a4d444aa48fa9a3ee2e13589a2f6f47e767f80a9444de24ec52a749a923779b6024f43edde252ef9e9b491a7a9d848fb13f5352936bbc52b4e1ab1)
(br 127
(k 7 11 0x4851540434d0386ca4919f62471f40d6a3bd564f52940480a1b514b91f23f0169a6423eb51135da56973ecfe22ef1113968ff019a9294542fe3e2ae5b0154886ca43d8d71f25a49c55a6a51f6226bb4ac4ae46f104f96becfe3c4ab77844d1542cb50d0fe0ca7b9ea75a6b1)
(k 7 11 0xd31a70d0a586bc4246224772fe9a52d2e3e294f12ad232fc2fe9ad39dc0440a026285f1e2869fd621e2bb31462ac65a21ab14550a14a8ad2c58a528a98b3f18a80a522c62ad349bec8c88129602232a57882a6029da957e4644ec042c4ca5fc55f703))))))
(br 115
(k 7 15 0x4648c9a64fc76a534b77c345d9194c9622c47895621ab14d529a5976892267b7794b232779ecbb76c248f9da5588fd0c3b4eea934cefa5976ff1e287a763c52947da70526648e320eb2914b2dbb476a5c338ee26677a6a95522965dd34a5976a52972377c0448480c2476c66ae2028489489980a2642efa59213b48ba123be1b2925276c667efb)
(br 118
(br 56
(k 6 9 0x2930521a3be0a4b54b7d8fb4ac7d8d2c587ca4879312c32d899493161af12263c5053bd0f20a145e313498b525cbf8fc2482a267b8934ee1e27f2d13e934d5f719)
(br 166
(k 6 9 0x1133ec7fa268791347e12226bf43e022570f0bb3ba131378aa43c6263ecb53c61a4049dbc61ec520223f095a880cb5f6ef)
(k 7 10 0x2d4bf09d1f491a0c64919238fc048c887a48c51f687c6676f110f415265063e18a9748e02095a1e46a922691b15e2314ef17f1f98854a97234c4879f69da5c48cea3dcfb43a76f18c97444d0e314fb0aa5498a972fd263ec8783abc6264750f7daa43c6767b832c26264b53f7dc641132d7dbbcb761)))
(br 130
(k 7 12 0x8993f7da4d1f1f6f71f638cd47d9ef19126406462528fa44b1ae8abc7c17df6f7429012471fa58559ec4256280831bee428925298962808772acb590a9576294244b1afa4d232ae2a05b1eeaf1348c31e5b0109344eaf15156f778bbc588ff14f137884ba4e5223298a4c4250ab11619690a3bd26f18a92b06b52d2c2fbfe3ed3)
(br 127
(br 143
(k 5 10 0x4ac112a93bcc5a5a5617d76b526a2027554afc2f8d6d3)
(k 7 13 0x2a4972fcf113d8ea424f6121b4c53c45fa46699f63dde31d9890d0b18e9e4f1a4a146288ed45324ae1e5f93d474549de2629ea56a93be3b4d265e2424908bb8ed4484a42c5133011df297d886d2c94beda69314d8a8b12645d98b4d898589330d3ee421762a4ef55d84b1113549df4d29a99808930b6779d47d9de808d33bd4a404d34d12e779a69914b2c63a869c6532d))
(k 7 12 0x2d4a5b4c24da70914b2fe3e0a952c3e770117624e024d469a4d622821de858ac34534bf49c054af10bb968c54289912144b1452bc526fb085699190b18ab4e1224d0d44c5493b49c3de248c98c3c869def1465ee3dd292c48492d5d9212c58a7ba14b090d21f61388c5588812c61213f2d18a79908f79887b9c47ba06322ecf778a4df71d))))))))
(br 76
(br 141
(br 115
(k 7 11 0x43c24258ca4fefb11f52c1478a0a588a7274b13fbfc47c810ff4748e1278c9c8489ea3f217f93d47e0a0fe7fac53303fac4bb2ea462ecb17fcf5e2d32061a65a8895d90f29b254bc85fec525221c47e825d9f903919332ed1f5291f1218fa960b19)
(br 127
(k 7 11 0x41478bdcb120a84a027896a41492bdcb14b9fc95a7a25cbd40d4e4852d40d762d44bc163e0fe832ac92a5d633515687a4617a96c84b14b890ad63e0973bcb44baf6030b0bb7d95647d035a901484589414b643250674b642425214057b0f4bb1441890d3d3d103b3a24fe13abd40d1e2c52e25aa4aac4bac4eed3)
(br 130
(k 7 12 0xf11e29723285acc25d0a5e93f8c894cfd0f69890a0297858938b38cbdc1fc87acd7b012030b2ed648fa7a25291484f13e834c9f1fd1fad93d9fc0d3a25d7b352167b8bb31cd31fc4be163f9dc43c9f7b88f27d0f8589f3faf6032307713a3f9c45e9847b845a74c319a08a1a32f7909e24650f31c7f1ee25e163f9dc25cef1f0c743c7f4baf602a5)
(br 133
(k 7 11 0x1192c48cb4c8c859a1e82b512343c28f254bcb4b59082eaccb6c8c96a949092287af632f712e21e4625c535594b97425d8e81c8c4852ea53482cca5a0ad51934d2314da384bcbe464bd4b2d3b923063e1519a3921528b2a9b2f14f282619ec3e4697087918b14bb4d7b01)
(k 6 10 0x48e42c54a46284bb14d394af42269748d8af70588fe977d8bb3dcc55a83fac5a7030f70a3ac4f74b9fcd34293d1ef2707f9eb4e06f114a34d7a789290d380af5f618ab50fb3fb4e0717)))))
(br 151
(br 115
(k 7 11 0x80c8c47bec58a02389018c98b0f1f6127019389329d1f8c895c842d61a8c8a790beca5c058a9703dbbe1213a7b2ac977f8b14a51f82b4c7783dbbe12242a5828ef1df4d8082af1d424be8916a9392162a3297295f61ec0ce8925e42c534dfe3ecff1a68cc2462c0646bb)
(br 94
(k 7 11 0x3dd0f1054598e1170b879fe43df6831ee7f882c9c539ef1921e90b15f621f0946429935398c7212961961e5552d90bfc496422049114b218cbdc9692748853e0a8cd2e421cc96a33512472522d8e4653d224730ff329134d1129ec8e1f0185a5c948499ee121ec47a2494a9458a0a48616977d8fb23c8b0fb90a5dfed3)
(br 73
(k 7 11 0x48c39976fb13a63862a165f18e675da0c7b894c3df61ee711ef19829294d55112158b15fe25b2143c87a5ab1256fb1622cc7724a87b1cbb0109143e32f712131c3bcec7e484be87c161697094c15de294977d831d629719dfed3)
(br 66
(k 7 12 0x1a643d2f411a648cd31fe67ab99448c140bebb7d90b0ef42e5a82bdc1adde33aed563ec82bdc47c2edf72d7fb14aa87d436827b84f18df68288fbfcfb96c2d2f211a610f4bc2df61669194a8314aab25def190d3538ef2267fb4d62414ef465eef1)
(br 59
(k 6 9 0x1e2f710b31462bdd56294f778a2c78b1c14a91bbe0214a598ff44b1e163bcff628788a582ced2318e9492d8cc2deeb5202588b1315fe52c58cb42e96262c06163142c61a8cc2dee97)
(k 7 12 0x31cbb216970f75a9a642c90c15764143ddde2ae165f4580fa4f80c2d2e25d8ea512e6398a588a548cff7b8808e6c712140535449fe465214054a8b101449629785831e26f120a85c84918a525e1701465772d18e5d85dc8445976ff3dd6a69890c2c31e024ae42ff3dd2f1f))))))
(br 145
(k 7 10 0x972ecfb0b14b96b033dc3fd6285881d447fa06b195c24639762745d8b535cf6062965d90b5740c4baf5ef192163fda643c972ec8592a34c9758c0c69a174ba7887b4c2f65a11f0f81c2e7a40c7389731c7f5ea1cf78cc0480976899011fe81aee7a1fd197b84ad3a5907b4b9b4770777fb4d62f1)
(br 89
(k 6 9 0xe31916b031ee81bc487a021271981b9c22d2b38bfc3de32558ff1fef71fe8090f7ba4c8ca7450e1e7fac52e1dd013fc48c0d6b0b)
(br 75
(k 7 11 0xb4a12b10bb438fb43d630311340e32f721e51c93899ee2c4f781bc48087b2ee062568c9fc58cfdf6e70bd4f8b18782d66b5723c90877a5d360214c47ed296a1e47ac60640cbd0938e97b190ee1deb28cd0def0b0a794d5067a3bd5e1642c2eb165655cd31a70343c4e92b62c84f18990350ca1c2dee1c48986d85a7e53106654ac4b6167721a0e24f4e9030ee969c4d3369ed62ff)
(k 6 8 0x7fad47baac819fee71fe40ce78e9039abc4908ff78b4c16ad381849c4c69c0de20d35ebec6996b038b849c0d4d7383fc3cc70ab39e56bb1ce5ac0c44ec2274b59eb4dfe7b))))))
(br 141
(br 66
(br 130
(k 7 9 0x2ed048fa1653a44958d31fd1f5f869bfe7ab113a2762a1fcc75289d2950b14af7388ab29d231913a4b883529fe48c47d4a91c65ee2471985c843187fa45a6286973f83a9fcd35386334c1bca53fe267f8a9eef1)
(br 120
(k 7 11 0x2a40f68a93cfe549a69d089549a6a721e7fa2e539131febf8a83fc3487aa443e6229b2da1bfdeea508ea5c7dcd4c627643e6a4ee869728e25e7a86b9cff45cfe02ed361a4b5fe97629032071713d86b9c55bfda6b1)
(br 127
(k 7 10 0x29469ac47d9a65faf4629a61e4bf14af7388bb29c4bb15021f67f21ec50975e956d358c7422496ac6c222e55d067a5f91f8589d0bd73a9c4b414d030f5ea5c10258c952eab62c84a08ab29d0248465102792fd7a1a633aac3384b8fe65a19a6bd1a7172fd6309)
(k 7 10 0x232bd25b1d14e5e94a22e43cc63a47c43a2e849fd62d32624087f5d9316290958b9c2133534d62bf05ea26423149591d5fac68e4c4a797eb110e0ca7f588529fd7f178abec91a5a878ab15643d2ebd8c87f14b0f21ec515643d2e85c863af7))))
(br 115
(k 7 11 0x82cd5190a578ccc20b35207232564166aff949fc4141d67aff94b4c295e27fa0a1059ea5e6a17a970e24ea963240d0569a9c3193a122631c52e174bd14a5ea5c2073d9194a9d3fac45a89aa5cc62569d1132c5059aa5ce221e9709e9d8c8a72943c6569d13ab13fbb458840ca498af4b181903102972c44b891539625acc42f4b14bc845395658bc5fec5)
(br 129
(k 7 10 0x10b314465f6a710b82a748598ab108598aff948ff42d7a2ec7f4650b3fe0a972025889d3883c66a9d294febf11d216bd2462ec143a8f6ff4e878a750b52b4c62a3a18b1d94894a74ea2ed0b8290142d4ab5)
(k 7 11 0x18a58bfc828829da5894b018584bb14d31fc25e030b7f8ed1dac720269a1662976ab12eb10d39985fac4fe0b14bc0616a534cb48c91987884c4d198288a8812452f198581fe0a5fa744153a4d62a85a2c2c5213fa162425d24696c958a97090b15564eb4dfe29c6393a4bcd484a53270a776c644eb4df61551912f0b14a2963242cff4b97e7f232559130fa4e974b14bb1462922414ff4eb4e02bd))))
(br 129
(k 7 11 0x14e9721a4f90b3156a4349f1ce1fd7e2972369a7417eff4ead4eb291a68584eb4cb52fce2275e22fcc59885d94e62a5d031d09891548e329d3c8a0a627923a7f94b91945a626234e468aa757e1fca74baf4274f20513fa757e0f6ff4750b18c4eca43f98a85af52eb1)
(br 115
(k 6 8 0x95bfc98c9c3b6569886292b3fa76470f07b2adfe2f602d313a52cbd5389590d012f58a0f195c3dda3ed6297)
(k 7 10 0x42c1d4b18ebec62a3a4e8ab58bfc4acfe639762169d69a4c256b11622c5271d7d91d21e23a774b976b17f90f2ecc713af10977fa167776d2412f01858972edfe12e5dbfcfb43c1a52f0b76cb44598e879565f92e1a6274b14bc2e0222c42a2b0f18a85a5c45a1631556d37f90f1219589d8cb1c9097e42d629712b85b4df6bd))))))))))
(br 88
(br 136
(br 86
(br 105
(br 68
(k 6 10 0x78a0499206868bb7f92b789052044ee92a1a56f177a4c95839c148bbc5038da16a71de7f90f2a61ee86ff8292f3fcef78a8c97a1e1465f226777f85f1bc519dddeab)
(br 76
(k 6 7 0x77206789fc819cc3f89b2addf230ff40cab898ff1fe1ccff0392921494564ff390fe63d347895663c8dde7b)
(br 82
(k 6 9 0x3bd0304b4fe9b24e52ff10a1367f2b98f051223bd1710d779ff294690d2343da460a5923e17c913f8ef40cf15388dbfc77bc5461def13fd3679)
(br 61
(k 7 10 0x17c2f9e43fe0a3fd568bc2431dfe2edde22aff22a9ca12ef1fe495def151a341ff5b819490ab2921a5246d949a453686adc25de931de22e7fce50338882a52ff252ef518819ff2547c3fa3eef3ca6c899e22ac39ca5fe3fd5b27f0d253250fe4a56f3744e0615c772b294c343c9052ae923c50394c8dde91)
(k 6 10 0x4dc40a6c40a4c848f2414f10a742d333caac428c73fcf13ca8d1a293053bc85bfc95bc5265f03c90539a9c789fe77aad221fc84a0455a0a794d8829a434ca49190598c25266d)))))
(br 93
(br 85
(k 6 9 0x11f2725e899fe23cff44a342c2b6cde2a17e470b08f8a94d132f104cbc6a23c64b2b11a4ccecf61bc8f39c8b895d2687052429d8f595bc512ef)
(k 7 12 0x3d503132f7109a48c74c94a4489b1feb70b615c8f9bbbcf2136f73fd1322a448c752bbcdf0512544ea21257b88123c3fa243fa962751468a50de7f9b53626eff5b846cac19cf63f9034ecf33713b4991a4496c8a889529bddef11de0f2577a836a060608981bbc997f9430fe97d4449932b707f95bbde24351b05f3fcae0ae7))
(br 99
(br 85
(k 7 9 0x92bc61f27092bc42ce66f53de1e4ad1322a59d0dfe8d1ea3b459a2af587839a3492c55ff0b11a1673b48d224c895a8c7bb7878a349912a4c9b48a895c54de1ef233da4495a46a3ac816de2891dc2b94e7b28e86ef)
(k 7 12 0x85bbc28e924cbdc449329384edee7b7788f2ce161ea7342453909518a35286b44967332163b50b978ef42eb22cdef490e6598f69946c3c9aa4e2640f6f79da568dd251a052a9cb33dcec9194a4ecb7c3cf68acaddf05097a1ea39d887c9c7f8a787a36563dc4790e2594729c873d8a751cac48cf659ceddef1))
(br 81
(br 85
(k 6 9 0x1ee9fa1e7f91203cbd6670f1332cbfcbe8d07b2c887c250a17c1b5e31344b144feb62473fa38acc8c919ddeeef)
(k 7 12 0xf72923f91f03252ef103948a49ee1240c73448f53dd3b45c4552995bbcf30f02bbdcff115a4c3e863fd49778449cc711e43c87b489651b052123d4f20c68922e2f90f3d9647b9fe4dc9da57494961f43468f73fc369091e6870f4d909048e5e7f9ed1a592258a21f232469b20a1e489a6a6e546064561f2b77bc440ea23c43c87f252ada1cdb034d93550c94d9ca1c3e36e7))
(br 123
(k 7 12 0x5248f9df2926442c733cc3c4690d21a5b9d88d8d8868af292647fa07494dc148d89391b1cd1b49314f6bf1de438c58d8a18f2949332524a9dbbcf6293051234eddf2926536f11133d82472544cce5f96443acd1a21e7f99c98a2a919bd360e633ace164543cbc4566466f1e2898218b759919eddeab)
(br 129
(k 7 11 0x4954929252652ef24a4ca9249cef2930b3cc3c4a5021e51e1b4b3328c546c9b16ece23c47c6c5b89b9c43e9a4a5de24f498685b2cc7b92848d27a4c345b9672505b94bbece236e71bc5b89bc498a922269bd845b83b23c5b77d24a8c365305039acd1a1299d96d1b3f90d129a4c6d2b5b98abf)
(k 7 12 0x1fe89bc482892c4de24144d9231133b2dbc5df27156225ce10d5bb9e0a18a5bafc4d956e77f839d9ca4c340ee891474a4b6b33fc4de31b115a4a36112a720a53c7c15eaa62cdd25768ae8e72b14a59ccd1542dfe5352722a44a9c1fc2c9ce2b491498a8a69b4b399899d9e4725788928f1a4a6c328a2abb49555e33b08a9e4862b31578cacab22b0b094bc6462b3158596ddf0f)))))))
(br 122
(br 94
(k 6 9 0x5f8972fe3625e46f716a1e52f0f085a2b0f63842cf244aad235d8405123cc3c43cf30b4ba3c5da1e22454977235a94342d23256406361067323c3c9066585c3d2e99)
(br 70
(br 135
(br 166
(k 7 10 0x7319d12f114e42d1e286f7454f6c727650e3645656528a73d92b454a1aa2539dea4bc512a310b3c91f448f747c43c2d3211b4de930b84a5c40889788f1958b785895224529127ba0c4cacca78d89928d56a9)
(k 7 9 0x8ac2d1b2b254cac47e56287454d636990f6292f14491b31d66224a92167b93d1f4ba2b3b10b9588559854ccca4bdd0b9193b48d334ae2aab2164cd1b12f0b4c8c72a2892d299262a8ac2a918f499d8a4c548a9ec54acc91a1697152a1a25571d))
(br 123
(k 6 9 0x2169d93b4cd564cd044492e3d97e2367b25d57370b35582950644cbe7653c41d0c4d4c73705f518f7498dbc43c692548ef2147798aa32a50e1ee522fc51bbd562873f3bd3323)
(k 7 11 0x22af1779fe2532339e7ea304bc2c3dbbe122dc7f11247a8c1e32b779ff578a894bfc5bb9ca196f239faec2ac1131595bc5de45616c70bf112f18b8f12cd32454892cd5625e47c8e16112a329a54512bb73ccc4d4a1a9f29157497884b98cc70b30ff67a78a4aae5f238585d94645d4a4915212b47d6a994b97c9493252addcf1b)))
(br 134
(k 7 10 0x1465d8c54b90b242ef4291b4cd2354aac9da3654afc9f853552658db9c5d89529497348c542c859debb2169744873246612ec62a5d3226642e373711f8db9c99c8d52b504cd1e3613654ccc2155262c6dee14af748ddef1)
(br 142
(br 135
(k 6 11 0x254276654b8a3286855594f50de2157435656a8911f9d9561ef3b7788925c8f859e485a3646d0b4384bda481097294b3b0ad31b3c67628d56a9236789563d9661670b4b8892cc85a5cba99)
(k 7 11 0xff4ba64bf1fe859337baac5486293354bdc225764b98f0b22aef5584ed2e4cd1b54bdcef292296670b5acdc8d8f746d0e3bcf716b1b4c88f3dc51bbd57231334c81568995b1c2a32b44aedde0f68908954a1477a65eef1))
(k 7 10 0x133256998978fc6c3891f84c3c5f96a788b53c532f708587884a15ce43cf778cd4246f724673c6c48d2b4cc3d2e2568da5d6a1468978b145a82cd2b4c8f29189931e129787c2c39c8aaad462d495aad8e256ab39d761472317610a3c9131551cade2ef)))))
(br 98
(br 75
(br 76
(k 5 9 0x1130ef0b46c32c3c8591b0c69fced0f3287755bdc4b51e4ae1f030ee55a3624a778593f43e56ff)
(k 7 13 0x17f3b4dc5e9562f57f237b8d3818ab7f87b8bf89cec4354d48a53257890d21e819ee7f87b789568d5196410f95aac87af5fe21eab23618e7655a8dee2563195713789512170f4a4bd13744cca78cee06890ee3285d4485d18c8738aa40da5f904891fe719490f3fd56256ab8e90b3c495c6c87aadda24a6997e1228f9bc0c87bfd7b09))
(br 68
(k 7 10 0x39cbf14d5261a76bc4276a6bc52643d56a90f17f9ee8187340d321cc87c0d1eb50bd49956156ff40cef3d8ff156ef4cb4c207373be1e4e4779fe76aa43be4623d3b9b8ef87c0d6a21aef22eff6982f8eeff26e91a1eef55886cdc8b91e4365e7fc4cb6891d6d2ba692386bbde2a3)
(br 61
(k 7 10 0xf729277c0c3dd36f10236933b2f5eebf2564d8ef14d9ba46652528493748cb28d788992147f9de4c9dd56a32027891b7f84aafc3ba65ee56d2b28c9187f9ba6c45c9991a3e06b503fa4c42a8c77a64ca12251bbc949564cbfcee5f93f1564c90d94bfd36d3)
(k 7 9 0x2152d051a15a61de8555c742ad0abd21e7ba1655851aa43fc5abdd5331b08b534c55a8cee152855f97c34cf10ef358ca3baae1240d0f10394b9c4dbc481846c0d36b55b87790a5b34cb52ac48cab9c9311e2819665214e38cac9b84a35466d))))
(br 128
(br 68
(br 81
(k 7 11 0xe725a157394c8d33bdda6d0571dc8798ca2a626d968d3868e734d0f246ef76ad48d91e3dcbe7f855d0e1e23e972a49797b9ba0af739d0f3188f43e06272991ce91ccca1c3e2e2728ac8c8792991c0dde8d)
(br 71
(k 6 8 0x21677176ef31c55891c9e3685d9c1cd035a98e2468d2f5764912e5d8b56397c3589125d362f491ad4c725e8640e170f)
(k 7 11 0x254e6f70e65f8bf55c9d0304a9260a55aecc718e7b9435d8490fe5fd6c1cd7f239393781ad424c93a06915e8b524cab46b4c34c79638a55a849a875d174818e6ae8babd0e6ed48c3c4b4da2f56a1a62da8d5d96b49248732f469873a464946956bb0652acda972161b55669b1c8697a1dcbd91ad67299)))
(br 95
(k 6 12 0x21ea512743e36971357ba3609d9568d02ad1b232caf692912523c84a92692b59387924c9125da67b0b516a2cd533b879a626e062541fd4b0d0a55a8b3488b354a3636b7)
(br 77
(br 135
(k 6 12 0x234f27b16609e8d2463dc9e8193455a54f69106d3c8134719493d031b64652ad4468a5818658aa8c5591e1b5493491b4ed0b9493b0db4342cf297166a9)
(k 7 12 0x779466d11e972cc1a647cef91a8cda2447959877bdc469465ac6c5196b031de3be06d33d92407f739a63be46a33696616b0313781b4cf61ef2342d034bc94698454da5292ef7a783dbde3e2cc8183cc0d39699eddf3b0a55d83fcf248cf68d5196ab7))
(br 59
(k 6 10 0xab25c1a6a94687f2ed4ab70f731cd34888d295760cb3b0e32f3fd2e7b1325e8c752873236ff2ad1ab308d2d54a4950b4ba3c176b7176488bb40c93c8d6a7b248bb25cd239d5248d3295)
(k 7 12 0xd3414da974544ba944ba2a52a0c52a3c46a82829ceb31694b96612e792a54a710da5293b4b90621697216a5478469b44191ea52369da169720d3c4c5152621fd2a22ed326506a92f93b264da2070f246c712a4cad43c932d33d90d2f42069c9ecb21ecf26d0f68311f43d4e47a652e65)))))
(br 134
(br 68
(br 119
(k 6 8 0x48ce734c519a628dce0ff271470391a3440e6e49d0391ad47b946272856985186d48ca6061461ec6333a95770527e28cbb0c73dcec5198f230f69dc0e8e4ec89a7693a5e9b9edeef1)
(br 133
(k 4 6 0x8523c47ad44bdee7fcb4d320723)
(br 105
(k 5 8 0x146e709729c7b25ea389bc43f97f0322e4fe0a4cd56ff)
(br 147
(k 6 10 0x236e70c7117479323d9fe26f112339cf10694ccb494c14fe25cbb2d51e5fc0c5f9e2828a92fd562ecb51367f4c905292f117eb51565aaecf6f7)
(k 7 11 0x266ff1053c52d2fe3699bdc78a0a9dc0c45de2122f75585a956f73c455bfd46a901fd8e2fe662a42ed1e3d9fe7f13788bb4fc39e7f2b11a5a8bb2ae5b337f9370f7050ff5d8f13d8bf4fd57130ab969e3337b8e72fc2fe5a7389991a344797e256968a59bc4ca73fbc42465291c160751)))))
(br 74
(k 7 10 0x1564b97e691561568dacd7ea9236559ce598ef91a643bd8e5d94a40c7fa075142d2e8f02fe76f74b863976ff1365f8bf89bdc4bc0ea2091d1d6b0325a5fbde4e2ec82a46c7779ec7f8e70296765b99afc1a6522175936ad60608336c141249936ad44a49936b9d76b7)
(br 50
(k 7 11 0x478975f8b742d66851a67789326c2ca8cda23695b1c4dcd34da8cf624d662165190b63a14519652f39034d44d33bd4612ea30b399a4e1b606b748ca45589173877a8c77b1cf640c81bbe4646c19ddf03156f707b7fa4e859dec759913256ff3dd032069dc9c2d5ee81c2d2e991de3de622d47fa0626d1b1373b7ba8d2e103b09cc1fe06b70bf39cab4c5223c4ab99a1566a9)
(br 44
(br 82
(k 6 9 0xbf1033bda65fcec77c5c4892e3bd171365fcdda645dce3bd2945e468d036a0d7609b1d9b4c723d2e5448f2dc6996f494888d23d4705)
(k 7 12 0x9b28d292dc991a67796e4cbc40f18d9a6b7549460a7819a61e2779fe9b5dadc958d348c9fb9d36a33683f877a2aec2068dbdc94b4d36236f75fa441df2334d36a31ee8da4695b1cf62369dcfd4f0f151cac1771340ea285a3c3fd224784167f033dcff51a6c47afd2e8d))
(k 6 12 0x20a852d434d0a39c5f1ecb34689b5a89b39c4db4d05528b325c82a94b534ce431ca34689b1a56a1470525c4db4c34d6f3dcff4dad54b2906d0e71de8a9728cc7469454756a991a634d4a26d6aa9)))))
(br 146
(br 74
(k 7 14 0x43c47a5cab054c2e1e63976ef04b976e7267372170f45c25cbb3daac2cce65da651a43ca0a1eab8e8a91669996bfc2cdce2cd7e252b71ed6a1fe949ec8590b94a3d2f0317e2fc59aad522acbf09b2fd1b293d891a3450cf691ad41de5a54aad32f7)
(k 7 10 0xbf095b4d4e1ce4a56a69c0c34dfebb4d9b481846cae1e2069b698ff5f899136f710f34cf74dc0d6a7b08d2658eb310b069cfd0f2fd1b29818991524ccdd297b834d0b3ca128d0da5d88d8587b95a65fe97))
(br 74
(br 152
(k 7 13 0x17f03156f718f0543c7f82fe5b3b7b8f73b4bb82d0c5f89dafc1dc6fab92d99a1eab7b887aadfea90bb738ed828c743d56ef12e12d63a1eff17e878bf43e7682a52f7a18f70ab2fcb57b9250f9384ad8f0518e1b576ab43dde7b2068783fbfe8631cbb77a3c9695241473a0a5abfcfe4b446aa4248d236ad6064142526d82b9c8186d7fad576b7)
(k 7 10 0x21e2ed0f4c8bb23c5d9ed568d0974694d11f1d5a8bf11ee789c0c43d2e43d1a26c536867b5a89d9ed7e2468d0f6b508d3dafe26f70f616b0b4784791a5ac2d8e0f70f09747c2c4b9771355bb43fe865b9091fe3998f1f44d4d2124798e16f1f4ad776d46887cac5dc4ddb05))
(br 135
(k 6 9 0x12b22a1a654aacaeab2bd99bfc34d4e2a6661362d4f6bd94c0c4286331e7646cab5481b48d63cee86f709bc0e2a0f22ad2247af6524edeeef)
(br 157
(k 5 8 0xd33bc91a0a0ca7f9b93f6997e4a53777c0c3be461947b5a97e1960a2a4bf3bd56f7)
(br 47
(k 6 10 0xd31a7050ab4dda6156a32ee0aef0bf8b97a1339ba8cef2a5568291741451aacbd69bfc16aa92fe3641576f7)
(k 7 11 0x3fc5f9a7033dd290bf7b8e734cbf8198c698bf8192d7fc5c7b9de871de31ca334dfe146a9246ef7baac2ed1a34dda368ab42863286699b421cdaef51c14699ce34e0a0ab69c15de31c5eb4d297f84696a69a1c69af41368f2fe2e0e2bf5eccc414d3146ef468ef34d7b298192946c48cf70517e28d520df2377aadef67)))))))))))
(br 86
(br 120
(br 115
(br 93
(k 5 7 0x368ff052128abd49fa5e3f91b2fc343c9093fcbe40cff36c948b9334ae2aef)
(br 81
(k 5 8 0x14948ca50c635a249da367f23652a469b0ce495133f9fed315b9494a44d338a88726e46ef)
(k 7 11 0x26c10e6d84c0c2d8935b8793bc84c95370f1254796e5593611a62c4cef2462ac9b8a89b59c94899de4cced09b91ca64a5b878a3a531b123998629df2394c96069113b9294a448455099997c849b53a16c9b294890da50cbe9d8d9fc4488bcfc52a272f14a4885b449bd4e2946d4d897c3442c9482cad264ec2960b2b24a9b13f538a54dc6cfed3)))
(br 130
(k 7 11 0x26c8dd2450e92525270f27b031039c9231a71ba4c344a54931c1ac7ba4a8c638529e4eebb4689194b5110f28cf643cb61dd77430ff3b6871b3f837a250314653a147713aa68b67f69c4c4be2629656286919184d92323176a59d89ea2448cf7a1d253924e95c250a0b70f122292919dbdc95a8c9d93b95b4c1bcd39791595aed2624684ce606ef)
(br 118
(k 6 9 0x2930f0c534d12a4c4ca4c944ed1224af724affa4c549d8853dc97c4e930d09ea26262570f06397c4e9309)
(br 127
(k 7 12 0xa4c553921e8ac946394645429e3689cb52524b094292d4947788524699a369244c55eaab11396925819257aa644b6369c9033d64b1702cca3a19a71ba491b0da4fd5b3d83f8f69159c960634cef4e43f94669d0c1a6bbb193a1fd672549925146638a331e2f430a3a1c6deb29)
(k 7 10 0x252fb4348aa4a0d352ce49cd661b3b15916e4c91224cb794a441fda61fd6ea57dcb44fca5898ad9ed230f623c4f0d6add16472992c0c43ca32f8ac9e4848f25f8a91526497a9b091262ed6e3be47293d88d3bc9b08da34fe3cca54a21e2fd0c5dbbd12f5)))))
(br 132
(br 130
(br 164
(k 7 9 0x48c8988198f0b1a68abfe47392165196f6387b31cab23e87a167369877cad0b1a713217235dcbc13e9642cab428e644d0f47d1551887aac8aa3eff698e70ab3d912ef5dd0c3f9362fd6e225a68aa161437f9ce3f1b)
(k 7 12 0xff233fd0b139779fe930224ff277da261b48a9f6898db9c3fe863fe36918ff1ff1b44c7c558768fe5b9cd392068fd34f61046d1ce498d37f97c3c8dab78a94d50d1b18e3f9056646c77c3d030febb1dea31ce8f91f398e755b4d133d0a334cc77d8d307769a4dfe3ec5d9a6ff43d7a1a72f8f893977431a651ce43fd462ada65da25ce4dcff17e7f94d5b9b60731))
(br 115
(k 7 11 0x9b24659c3c1e4db03089768ef1da5b8790d29a194da26d672516e19d371b81a4406d92c0d361b4890b7a686d92c0df6224454be8ba76367f13646cc644d337792f2ab3f3fc3f9ff03087a5a2aef1e4da0ab779e431a068d44a8c8d9fe29cab24cbe2969328c9b918931e426e367f1fe77a8e2a20618d1751c6c3baad12d325e3bd4624b332871f46c4c90e254993fc8cbe1fc31a8c51a047790e2faad12bb)
(br 118
(k 6 9 0x43cbf0c6d31a64f61eab21e43d7e1e44698da612444c3c7fa16919133bcffa19dd574914148d4d8787b18da65fc7c3d9122ecc743d565f89b21e7f88977a4da6bd)
(br 127
(k 7 11 0x1465da4c9923f1710b0f3ec8ba1e11b48ca606bf23e48d323bc98892ab67791c7c2b7318d836d5e4b0394b4c87a4a1bcef067919a7252170f10b11b416391b495a677a4aac5590f5987f1cd1a08946aad8e3ed760db2511b150da2fcc43bd5649a25a6bd)
(k 6 9 0x4da0493a6849d357ad302ad133387bd4479128fa625f83dd144c56f4d46da7031ea0c759bd61e31c879235d8b32831563bd5561127f6995731c5e9b469a1e63a25f70b)))))
(br 148
(br 130
(br 82
(k 6 10 0x43ca1bdd0311b1b036a4d221de8dc5539237033fb4c77881d251a3bda6a312a448774680c2ef37964771de699b526bb10b34d1b4891e25a5b1dd1ac7)
(k 7 12 0x2741fcc759dac52636a1cd495a1a4edde28e2622b49a1851bbcd397a4c9a8c728d2f77897cfc8dd25a6ff2372308fb1d6644ca1bbe46264791a6899e8b30f281c8e934508d34d2634dfe43cd35b88fcfc3be4623f3f1df23698ef7bd2c779ef15015cb6ef4996e3ec9dbbe4727a18b35845ba47492922254e89cd636911a624dfe2570f06d1cd26d31f6bb5b8f73fc176777bc8c93c4e8731))
(br 122
(k 7 10 0x3dc7387f7d855bfe6a85c6d0304f7f850d257f9e5f608d629deff558a89df1573a8c3bdfe16673456164d4ff22b0b7db1c8da4a7f8249de160fe1e67e85d0d1b495f63fc8a92b1de470b22aef558ff4341fd6e77c55cebb)
(br 127
(k 7 11 0xef0ab3ecd3aaa5b0b11347e6a8591f69c6c5f9a60c752b4e3e112d35ece442ce65da3e4fdce292a0a460631499bbc63c2c7393f49b4e5e0ef5198e18f3f699a424d0369a96730d25a34e061668d7389ba457a17aab2fc28cee5e94349b4c5db9cbe42e1e46c1fdce9d07f73aec525261fd2ad35b8e70d321e5054991a6e91819ce8d0b346af64b15)
(k 7 11 0x47c2de1e6997622b1348d464552f48b9c48cbb5591587c2c77a1e2cd151df2355bdc8790f519764c5592dda634c47b1c90aed7a1278dc8c69922931a6a51a65dade5a29463c5445522bd25e45cfe8798f2d8591b1153faec246ef9f93f57d3527ea5a4aef8aa8dcefb26e246262271ba4a6209d39c3cd31ce6984e91c733cadc234bf48c8e4a0fed31313f9462462356f2548b9e1b03))))
(br 130
(k 7 11 0x13b2dedafb47d3123eef0c63f9a64ad1f4edde4c48f176ab0ed47e865d8bb69c6ef28921a24dde3ecef1df0d3487d90b3de1b3b52869cec56da6ff276f798ce49195647da6992862154a3483f926d32ec2cca597b1e162367f2469b42dee46c5fadc24d2f98a3ed37f85dadc63bb497bfc8aa167bc8c2949163844a95766f1da7fa462ee86ab07b2265ea18bb49b4ddf49)
(br 127
(k 7 10 0x46c42adc9b42c4e4895d97a45c992f4f2fb11b629175bafc0ef41a48895e839ace5a1231b4d83d8a33bb1c7aaedde2148962aac99a1646d255d89945e3e13239c6c2ad2a4d9323cce4ee4e47da3e92c5c92a652624497a4c8da6d7ad3)
(br 133
(k 6 10 0xa4bb463bbc878a4d050f768214de3bbdc524de3bb1cbb77aac1fd1229682224f2d30d24ee72434c7918c718e6956457d8e4365e914488f0fe47b1d4afb)
(k 7 10 0x559a6454f30f17a7a97e2f4f5288992244cab2bd132f5aa9230f52c9327b296821a69918a69a265a0bd36a464c56e18f3b52cf49b9592de4b153cbec2449ca5f41698ef48cbf1563cc3dee2770d4c44983494b0d9dce4316d2892be6288f5e90f26f159d9e5f6ed)))))))
(br 91
(br 128
(br 89
(k 6 10 0x1271e2859370f03aa6dcf0310f9e82da35364157f1b10304696e5e78c3e763d50f8587fbc50f2fe36a924e3d4bf8d8e70939dafc85bd41d49d871919e4b69b8790f0674db9e069d)
(br 82
(k 7 9 0xa93b447a744e922348f21fe95549744ea064a44e9e57625a9520d52710797889d0ee5fa44274e279818831e269136795d88dafc8354d342a6365187fa6d7626c8f13abf8185f91f03073bfd1a39cff41aec39dfea32c8389fc46aed2b39)
(br 138
(k 6 10 0x8d2744e840ce74ed64f22eca31ce9d9c84ee724ee9ae71eb17549941ed1a1e48d51b143fc46da7178490339c5f9cf09488739a41fdcf094e94d234ff1a63fb9d5295)
(br 145
(br 61
(k 6 7 0xbb2065aa6c206ef47d36a320649ca6c0d2224cf529a9ec0cfe3fd769507aa064f4d8d32ed033d52a9d)
(k 7 10 0xe742ca30777f8236524cbfdea5fc6c9c9525fb4c4e87f9cf3d3d4774aaec2d532518f149d03488e70ff03176f527281afd3a28c39cd6bf1ce7aa065da3c9e0b54c9744c90349d1b48c343990346d22699768d3b84eb4c488934ec9c4e8911fc9c9ea9d2dc0c4790e418ee194a6a5af521a773faed2a51))
(k 6 9 0x4ccd311769bec2549d8faec2fdff1b0ff69845da73922f277d894bfd178d8fb34d0f8191b43c87a37051a61e33b3d61e1393fbecd325226cf30f81c5e9a7b)))))
(br 122
(br 132
(k 6 9 0x50c3c4b5818b53c5774d16a5fa1f1b2065d9f613ab387838a3c9d29a955ac2c04aa2a27d367ebb918b513f94c8c4ac5636e7)
(br 148
(br 129
(k 6 9 0x7fd244c94654d344e94654c9448cfefb29a1668d07f59a764af107f4a87f4694555d3abf038a651e21c771fd2a26c9d14dafa54f611f4d1c54ab5)
(k 7 13 0x12396a54398a72ccb61ff2317e739f63fe4651294b33fa342cde25f8737388aafc957da747895220c4c9cc789527f7f8a585ad4236f12d429e368d7f852c5d1509d235fe97a9f1b7da8c48c2d48d919ce41c6dfe0ee5114ab58592d484518ff1529e1fc837fc6df6bb))
(k 7 11 0x87a750d21e4349d7382897e9d2edff490b37394b2ed6a990858da1e7f84ec6c96a2b4d8b82767a8ac3c3abfe9224a475258790f3fe36b313a4bc87d352546887a4c9d09fa2f1bb091b59a34cb1554841964819774709d87acd32f1)))
(br 98
(br 81
(k 6 9 0x81c9652ff06d7fa060e26d26e1219481a6cf30f08d265fe26c4dca606b5103948854e5039187fc243686d46ca62afb1038b8a4bfe2a43c11b2992bfc81bbe46f1)
(k 7 11 0x86bfc86beced08d9cc1ed2546c55fe21f157d8a6a4a8d0517381ecb28d92c3607292064ac9b879237d88d92581bfd7f0921e8190d8d843e4a9b9190f12536a6d1b1173fbee2a12992a9b033dbc43ee4e262ff3ec7fbc6361366d87909254255366d29a23b294a9ee06b5))
(br 134
(br 120
(k 6 9 0x5343bd033d96634ce446dce45c73d36462770339d66a920a8e979919031cf0f59a6487a2e4ed1b7391d81826ca39cced4940cf62a499132246928f0bb46eb2a4a6e4659)
(br 132
(k 7 9 0x7f2eca6b4c48df62ecd37fd243f9763fda71f24625ebb7d84dbb636e712346dce535a60851fdcf4d5f8599fc6d4693111f4a64b230db4d5ac0c40d6a6991b7392f48df647c6996b0395881a34e711aa32ec7396f81ad53671)
(br 148
(br 129
(k 7 13 0x6997f411a62570f1f691739942453173826e1e7b8e8489b4b34c90f28ce28d13632839a3c1b4929b2686d1ed2a0ee4ddbca938ad47f871195462544a9ec38a956b3912a2ccbf4e8e712ad32fca21326d0431ecb334a628ea747d97e59aa47d97e8a899368bf59a44ca13b0f07d964da1ed36a3166a90995989b2ca451a52c4a9394d9b44ad2a4d9ed6b25)
(k 6 10 0x1cdcf2b8785fd252d999052d495b9d7614b4a8e33f14a4ace49fa1699c95a6ff22a52d222965b5494639d76ef29a1225496e1e3fcef29a8ac3d4625a4c5cf4b0da8ac9d761dc1962a934b5a6fb))
(k 7 10 0x1052fcd316a3fda6692644e90a5a8ff1fed321705126fb1268fa8ee79c84e976e70e791ad53271091295da34dfe0e74cc8c5da72a5a08fb0ed1ddf677cec76c7c07f5dbee9223e7229b234cb9d6a46c85a367307752aec9914a85ce60a59))))
(br 74
(br 132
(br 152
(k 6 9 0x29a2fe37032828da522d48f1035fc6e9ae711b8ba521749da0845cbb3d5a8d32567f2ed1aff11e10b3d7f8bb29b034ec140eed37f84db9e36ed)
(k 7 10 0x17eff1ff1f1364a57ee70bb2a51a4754d5ac0c778d32d5057d8d32d60639cbf1ce81ad67e3ed0534c5f9a60db3982c0c504baa6a0ae78a9052fce759cf40f6b5819032a68abed762570f39c87976fb14d5a92347e0b034e873c5485a467397f0325628a8647d7f058d9653b44cd045da34699235dc15ff49))
(br 148
(k 7 10 0x43c4c5a65da362629caeddf0510b4ac8fa5a455cf1b3f8a5a373122b25698d32471f4b48ab9d76ff1153ba2e53cff27b2d262e78d82769a9296e1e0a9a4a953129315698908249b4ef492932d1258ab9d76fb0b58e8b58d8990db390d39c9525ac767a16b1d21e6996b4d9889d4e4194bf4e91b230770f65936ad64b03)
(k 6 7 0xd33bc42d0f46e930513a87a3646c9d6989326c775dbeca49393f9150ef39699172645acac41a6d76ff)))
(k 6 9 0x21efb2928f9ceff16a6997e3ecd32d4f659c0c76a16274ed7fc8442cff5a8b324703958919ce9d1ce81ad5360b38e852eae95a7653030b52069d94bfd7f09))))))
(br 81
(br 98
(br 118
(k 6 10 0x7fa1e7d913968775aa247d91b87892aadfe7909dcbc2767797bde1a2932587831cf4a6cac4869a8989bc43489b3bc8f98cf225d521ff1f46cef011de2161e43c7b43a7247e3709)
(br 127
(br 146
(k 6 10 0x40d2b2069b0a7bdd298d90346e3e7725a8494940e533f23e12e8ba6e0226d5f0eeab45de22070d23653230ab1e4ba3692953c9b46c5425b174a63623c4cd23a4a5a77558d32d48d20694a5d3731)
(k 7 10 0x1231a61dcf74b21f2b13f3bbec3b87dcfc3bc8e123ec13c778ea1b4b90a641ded3a590f9581c61a7acfdf729026643493b8774290121e7bcc5157aaac80a429f90f98903202f58b88f226892155629281cf51f25a44c7acfd238ec85014c87aa3453a03610f59fa469925a4c63a40d1f246f5469c6531b))
(k 7 11 0x49c34296d348e3e43cd349c048793555a36f508f46d1a4e51b23d6b031ea5593924c8dc0e023d48da067ac8c46903329ea9394bec49a6a1125d0fe778ef44a4e9a5652d11a0bf592ebd62a1ea949fc8f43c77ce423e072591bc4236972d4ab7b92f22b3548c937d85aa1f032063bca5cbd0f7da4e5221a48c970ca55d5d0a4a5272f43c3ed122ae2aef125918ef7dc0e131d)))
(br 68
(br 156
(br 128
(k 7 12 0x1232048f98dce4eceeed12d435f621b3b7396a3ece776a948b92377882bbc699e3174984551f48dde4ce2e44cfb319241fe2f3b738f13ec8f47c94a46ef81a348b9fe22f4f0ab2fcbc73c7c91bfe6a53c8bc7c94a0a55a2effa1835b9d031fe90a2a8bbec3fcc72aeda76c8dde6d)
(br 134
(k 7 10 0x3c48bb9c7f9f63edce3fe0622ee729d375f0937da2e2960a14efb40c8fc4dce3ec3296a9b10339e128d7fd4414f1d7d9ce769172ac46ca5fea920a3edda129a59f65f253137fb4c828fb8e88bb4e3e1feb53c47fc160619c11e6b0ee4396c67a5c4c94c0c539fe8abedceef)
(k 7 11 0x3fd051de6d0852d5df1d0ab7fa0aed0ef3688bc0c82a4c82aa68d9fee746855a0aff3bddb09151818f139dfe2a26d7d8789fe6d898548ed69bec3b952175a6ff2f90906531df6789571d20aed10976ad4195ce204ff5a8ff425562ae0a42449a071d789b5df3d)))
(br 141
(br 105
(k 5 7 0x4147d9fe3fd2f2121e8f838cc5ff0907f868777fbc41dcfe878ed8f91f242389ddff01)
(br 161
(k 6 9 0x11373c84828ff4163e1f6a744dcf0914f7d9ce878857fbc439ced7d9ee252717fcc40fe5f43e2e4250f738969c4f17fbd4235ea828a6a470f7689696c1dca9969c446bd5ff01)
(k 7 10 0x4bbfc48d058191773c24479fef11ff011f64bdce7f93d5248ba767f13d8e97cff788ff808ff1fe76b9c3fe470111d3b4fe7fbc6daa90829f68540ce78490339c16cab42aa5e21ff2d22e7fa345592f210ba4cd1b0903b8c685268632e95b5251af17a83d2aa972ac36a3a651f67f86d84a3a3fcfb425dab5087b9e127aa366335)))
(br 128
(k 7 10 0x16a771f65d9b487a2643df66321e3ed1343cc64ce2e8d1f64561e1b4318ff3b98f2d296ed3888f9ce8798c33a1f1746d0c8fa1e1f6559ddfe5348fa1f3b769332767dc3e2ea914b788768f1a6d2cbb738aca9b1529a5261a415db4b9194b55df6ef)
(br 132
(k 7 9 0x1fe415265d5ce8d1de7dd343fda673bb47d8fb73842bed5241442bc455976e70a93c6aefb7792b3ed1f39c3c4be8569cf48f9ce3fcfb2267db9c7390b0f5489fbedde2144bc7ca5b9da70d29a42873bbcba1f635b9d1af5)
(k 7 10 0x1f677c745246d82bb4879fe8ebd45a9a70d1fe3fd051f70d3d51a3ec38bfd523ecff6991d4153d3d49fa664147aa36970d77ca43be2a2ae99bbcd389a1e14e2f9dea9152778ed2272369d261a2928d22e879fea922a86bbdeaf1)))))
(br 122
(br 141
(k 7 9 0x292f14242742ca35ff291358ba4611a38ca5fe3fd2e5252952d0c2052e7f8f139c3c4f68d08d54a5e6aa711e9f9438783fc8c94bec4054b0f8b887bc478a9478a53157388abc44b89790925789d49913a1ed1a0e2a524a97a1ca5fe9b)
(k 7 10 0x91bbc45666ab1297f9df2b252fb02155315789ce7d8959f6a94b87da5c7d9ed1aa70ff4ad23778ef22e7fa469b4e83c5297dc5c959157dbfc7d8ef3c96a559014552946c8cbe4a4ff1fe7921e13e467fa344a6467fad448dde879237fbc4789173fd1aa73d88aa132343c21ef181c74246754d879264a996895a87298e89923f2946bfd2f25))
(br 128
(br 77
(k 7 11 0xda5292e771f70325a81a3d1f129264ee45c2665a773abfc2a4a6a4743a9a2f0f0a51fe6d3b8738ef237787b1fe08732c8dce6d2491747e773902ca75ce4b45a9a71f21f033d887c0c69c7c87bb491a5aff1fe3ec43c0d237795740cfe40d1587b9cda23e87b9c48cee94bfd2f25)
(k 7 10 0x9712ee707db9dde698e26d2368a9031cf1525d3b0e31ba7a341ed1a4b9292a65a4d60643c8ba0669d2c829a687cec879fe77bed264e47da5c849529cc55ce6510fa48fb849039284b9c48d246659c8ed1f6930e32d097295f6e7a1849a062733326efb73c54a524a9c881c9440ccb399ec8dde8f))
(br 134
(br 77
(k 7 13 0x8296473a9e87bc487a3f0914e1ce6d0fb819edde40ce729c3fd0545ce73688d3dbbcb211a5b25a1dda67b2949d9ee416067fa5c3fe7e46cff47d2e52b9ce3390e732840c91bbcff73a12652d481891bbcff73a128d3c4da07fc0cb28d123252ff818ed78994f6262389a432aa4739297f9652f25)
(k 7 10 0x4acbb2921269d94a12fb16a4b9ce1649f995f7390b21ce39cff81c9473897296075f949034ae128d13f4cd4ba49ce40c10932d2e2ae79282966573c5672ef1ce3b5a64b9092129734e56152970e7779a66d0f17392981a768d8fb3c51f1ff0395a34b24144ba0b0339c69a0a968ff3bcd38f9051f6ef12eff8187da44548db3173ca41a71b73c24caa7))
(k 5 7 0xed2624bbfc24df624e0643cfb34c57e06977fca423f2381891c7481ca5fe0ff4ba6dcf09))))))
(br 76
(br 146
(br 145
(br 128
(k 7 11 0x5651f0339c20d6a32af499a1e4988f818bb7390f14b46d0647a465221ebd39c47c0eb34f05eaa4d2236d331c9716b03ac94d849031ecfb42c7fc6d227711a5e891599393c4acc0c328f77886581a4446e06165e2d30793faecda9b20620d525d88f2cc46aa4bb9985da34973f88d2f4a911a2f50659a761e2b25d2b28d15284af56af5)
(k 7 11 0x1dd3b47c4ac9b87b9c3146511a9b48c0c1763fc6dfe858778190b21681a3c81a16b34e94b40ca92ec3fa5c7fabe85ad57af513655ca4a3eff136e711a5ac0d2a12e4dbfc4dc0d8a24c1371f3b92b26d26ff39c8f89b7f87726cfe25c3bad51f03388972ec9b12f5a85d92e714683893cb34e97b0b7ac24699524d82a5fe87bd6f239c4ea9a43c7fccc1ba7ef78e87bc3e8222e9d94bd4b2f1))
(br 89
(k 6 9 0x49a130f12624e061270f7abc4809013bcf55590313af50e2329eb350f54e98e9387c2c25a777b98e236f5788959ea3d5525f31e1e1ea38cac548e31b25a3d61f0b4bbfc404933fe1e3fe062ad2ee7)
(br 75
(k 7 14 0x3ecf540c7da1e930e2256499c6070908da870f7abc486a027a8bd21ef55385ea06732ad8a25e773dc63886a5a5ecbd1f17a8f3bc0443d1f0321e23d6af5a5c2c29701ac87ac2449df701a38fb49b9c81a16908859de022a50b404ca1fc81a7eb5404548b2f1485ea42cfb2ec7d9777f1263b881ca656485ea7b38885d3c40e1290cf481884a43698d9219f9dc5ea1290cad8aff)
(k 7 9 0x10f1f669c0d093c4879036985978a4c78a3e819ea404fb1297da02d310f31ccaf149c5c4d894a6cca474ff4850938909127290d31ce8d2d652ff4a869c0d091eaf12067a8f578c5c6990a3ecd3a4a5a43c78b4e0611ab57abfcf73f))))
(br 141
(br 128
(br 145
(k 7 10 0x10b4b8833f90f54cf42a61e9b0c796a074f11a27b0b9786291a8f21626e2e7fa78699b48d06d349232d7f9dc19492125211fe9e0930b9782cc9b3b8fe497f842d074f21654cf454a6e1ebd09d2d61642e9e979172174f3f85492ebd8781fe7b591665551a5eca5fef5)
(k 6 10 0x2ec2c5e8a0d1c819eb5985a0b5b10f51e160ee969eaab34cb5c3c1e27f69c5cbb4d10617e1e4b86d2aa82a3482c7c78bd47d9a64baf6b6ff))
(br 122
(k 7 11 0x16a978592c81a172308973841aec7f12ebd10638a76462873f48c9711a27e97a197d6aff135878972d4565354b9670f859ce42ca3a673f0972d6172f17a9f9fc2f6170f91c2448ce22ace70833f937235d8bb3fc398478bf435dc8d6a48d352462b71d2f5fec54bc8421f2323a94bfd5243c8ea52ffa190f9a846a3ca19665f2424ccf78ea5243e6a26694d0c4e91b357fa0cb225a9a94394a3512f1)
(k 7 12 0xbd40d051a6ff23a42cd37fc84214bd39df68190b34dff090b5939361434b9b4fe3fda6f11a6919033fe3a3fc82d0d0b0777fb4e421ff1f0ff8fa6c235ff2b10a82a06175ce4fcb37fcf6129520640cbd25dfe26a91bec968972163a25d7aff90887a1487af44f455a1e43d2f2ba484bbed7a8fbfc8e87fa5e7b0384b143ece76292d8587729649df691c0c44a46e78485d48d2d40ca38b244b9de30d)))
(br 128
(br 145
(k 6 10 0x3b97b0b39c739262d49d7a8652241c53a54bd4cf0f1f655bdc859ee0753bbfc908ea86c2e9642e1e971de25c4ba4c44af45a92e7785b1c39c9e1ce5e9945ea24922673d224bebb)
(k 7 11 0x3dc5e8bd338872acdabb1e255b1c8992624efb73913485fe1dc932f449c145a9232d31c908f54352d3ad2e1697122548859cca9499ee42d8e17b350e744a4d761f693126e718e1dcc7a5c2d2f4d21e25cc78290f25dce25c1d52e1dd56c70894997a7ac3e16b3))
(br 122
(k 5 9 0xf116b0d42c2470b8488978c3c8587b9fe85ca5095a8710757fb16423ed0923a90bdc91c2e1e97)
(br 134
(k 7 11 0x96d647d9ce31c62c3d2e9311f12e63cb61677bfc48c937d8bb112ab1121a4e297246b5858e70774b5fe7da5c7f9ceb5628b51565ab1c3ed12bb77c84629de2244b9dc4ba4df612efb24644aedcf0927625cbb73877a4c4b976e72c84b8c78994f270e75dbbd12f1)
(k 7 11 0x1053fc24e42e1efb4b8b55d98e1de6d18e7faf5a70921e3ecef8e8d30da9339e12f11f631e0a34c9f9671d7f8ff0e64757669bee4216a69976fb08d5d9a6ff1766388969cf612950977f839bec5e8978ebfe421a60ee49c7432af52efb03ecef491a71f12143df6bd4bbfe12c5))))))
(br 141
(br 71
(br 98
(k 7 13 0x2fcf139cbd1ceed0f1739ea81ad4909e2859ce8e87aa070b202eda6873a5a3bbfcf13d442d237ac055639c495ff032163fbd65212590bfd03252f55e85ebfcf50717aca47f9daf1448ff3d4429eaab26e3d5014964624a8094e85bfc44a02ed87af61297)
(br 122
(br 133
(k 6 10 0x4b94ab507f2d6ce0b538d9e9f2312921f4d4b8b5528bd5343b85ad9dff2991c0425e975a9350c74bd361e4bc438a2949564be9a8d12927a74a3a6ea18b51e451a4af64709)
(k 7 11 0xff23a7fa2e45e9a92bc5091257fc04948f18781fcbb5951c274fe5dc8c3c4fea58b8a3c243f92f297388d12f0116a4bca48796a4b97145de22d4f10f15a64a97949fdff430ab25d1229a91d244e96442a25e2275031254b891c953aff94865234f102f6867f4bb9e1335))
(br 128
(k 7 10 0xeb4114b054b90d1565d236470b1439194a1e4897687126c7f7f8972944ba261612e7149c4b9769b14b0b34cb411252bec9ec8e4e29e5125c52a46b585c0c3f9124b92321e7b1fe9720a8b8971fdfe48d1787a26863ed05262ed0494d8e29cc8e4e16a48a24489123487784a5e16bd)
(br 134
(k 6 10 0x51d2d20b0312ee7091d64d239c73a74b24494948825cb252512e75a85356b0322e13132a6d223b56ae784c9d0b)
(k 7 13 0x40c9cc147f83fcd49b7dc842d6060eda6ad5ce20a912d47f16a9b5e85e9fc42e1e6342c24244b5318853f9034dbc422abd16a908a7398fee7474ed7d8bd2349b0bb5e9c5fe11a3f96f4d9fe8bc251d81cc4858969cefb0feff14939df681c9d0b9487fd243fca3c9e92bf08bc0ce793a173d84a542f5fe94894bfd0312ee7848fb216ff40c3b9fe81893a5cbf73c252b25)))))
(br 132
(br 122
(k 6 8 0xa7a689529e7b0f17b1fd0fa684a92f4da18a7224225e241a5e6ae72460951d8c69708d9a88da6ace1f0b)
(k 7 12 0x29c5590f40d0b05e9961eed1563ed0f5ebfd2ec50ff7d8ed3fda61a65f739593fca6bb61e1fe5f1ff0f82a5421a973888b9da7fa9c0ef211c5fe97628ab45c69c152b2b21e1ce69a1f4d1cf174152a1fe34d0b879bd561fc3f9f61fde25361ea925681a2ed35380c65fab994ab2862ad8a85c3d2e891ce2474d3887fa5d121fc8ba0b271033fcb63fa1ea91fe4f60ad34a8ab40d1712e55bfd8abf))
(k 7 11 0x12e3ed05318879ceff3ed053fa243ed054a88e9dafb4151245deb4312a4f50d44c2c474f73d4ed0775597aff1f67a9fe76a252ec514e9c8a74e5a629cb354935115295065387b94f0f3fd66a97a89129c7fa1e7aa5d8a2fc51d2e6311d3b52e7f0ff3b52ec50a72467a244a586b4c3fd499694d45ced5261a434147a6a9deb698eaa512f1)))
(br 75
(br 132
(k 6 10 0x3ecff42c16f3ba56161ddff490bf288bf3c83bc2e02bd16a91a1e43cb5a5bd43ed233f8bb24e0e251afd6d6a26ea5ad6160ff2b0752f6b69b1595aaed0b7fc0c7d894bec91a6e9626e06e7)
(k 7 10 0x13a512ace72f47f9ea3edce3d5e3490fb809e28185ebedda1593a97a7f7f8ac9da7fd252d406166911d3b5f61c4c57fa0639d038087a95f81c0616791fe10b87c057a27eff42dea2570f7390f314ad9775f21e566bee712b2be62d6cf62465aa1b5b4d8b55dbfc7f92387c2e0729))
(br 61
(k 6 8 0x3ec5e9cc5e9153c5ea2f41fd3af539c3c2f4f5878778e2bd3d5f6c722608d91bd5febb084a54fe7892213c488fefb11a3cc3c87a46f14e89c879316b3011234d8424e29d9a826c8d3762ca56b03)
(br 138
(k 7 11 0x21eff86d252d04da570f869dae72f42fd8a4da1626d0b2e97b0308d0f29b8784aa4c4a616f51de95b9c879cebd1597ac5cfe39c9b0f239c8bbeca27f0593fa36069d03cc847f7d8bd1de46bd55678aec878852f5f678884c2deac7)
(k 6 10 0x5d8c72edf6f521e6390b5d8f195885a749490b2f6123ede27f1fe42616bb7a8f142c7a8e64294939c3fbd5e30f09d9483f9de9d358949fdf62342792ab585c0c7d94b85b1ca323))))))))))
(br 84
(br 136
(br 123
(br 85
(br 81
(k 6 9 0x1ea808eea502fe6e48dea6b529f4294ee4ba541f4d21233ba14872884c8772e9f52ec50ee44d7e778571dd2a14a3d0e6529024d0d6438739aa343590e3b9766289)
(k 7 12 0x13fa49f44fcfac529432880c3cfab308b26a1e294b3a889892287a5487bd62a24a2ce327d16695768650ee4c4cb330ee9521f156286f2322fc9f1b91d3d52a3fc5d98ccc37c3c254de39a45128507d0fb29928a8a5230ace1a1947d25230ace321fa91ca5ea0fa3ba941dcd6b38089762a640eea525d2a16a0fd2d48c3427c91bbc8da666f9b93b48d3387cc512d5))
(br 120
(br 157
(k 6 8 0x3144b8519f62b250fe6287152c34134c54b9295288d10f46d262af51153ea1a0e2a50fb157a8696287ac555a292ef1230d11a56bd51247)
(k 7 13 0xf508999a46234ce44d331df2351d34a8a644c90e948f55287a98d124dc5fccca3818ad314890bfa192d9b8ff9999c5fa8e268b07fcdd0f2fc890e2869eaa599919494f513f55e4a28e6e87266469b0438de7fa266e226264fe46bb17e4494d62825ca52ccfa56ca4c50ad9490e890ad94bb6322643b4c52266e99d361a15a629122f7378aa1c44915314899ba6b4d2642934356ca5eb1b))
(br 95
(br 141
(k 6 9 0x2247aa2a2b50d2473144842a7d8a510ad28e2a2466912e8162840a2c9b44cec7aa023888915d462274d22a91bd434acd5b290f58aa024549762845ab512bd)
(k 7 12 0x3fe669197a67031cde9aa30226628aa166e225fe2253111219546224a337112ff1122888940933225ff57a6834ace5219c44d0d7a8b0ce5189ba8e0610f464e2a514aa3948855ea6c1fc8b9ba1a115329028b56901112289033709b1ac89328af29053a09ea9bc35473b))
(br 90
(br 106
(k 5 8 0x12e4d9c42453b91ab42450e21c9493b1fcde1a4a42b9023191b3b21e6289)
(k 7 11 0x62a2c4182bc3d36a52cc43616458812526299636970203293ea6d4a21d664ec41c6c2767740b152e6709b2cd232b8970f530accca3d44d9eb234a88ecdd1b1ea388ee20c8d9dcca9762a64438c545887448349322168d95d0f372370f59832cdc4c53e8597615d37290434fc6e46ad2524a88762843d37949f54a14a55d3140cdc8dc3d1226c4d8654486562c6d2e225291371b1129da364d99646a3))
(br 135
(br 141
(k 7 10 0x1ea56a344a8856295a8b1eb23095459061fc4a95d36a51464390621ca320c9b3184d21441944bd45a244650114980bd4e2525466a832c04f54c82e97a87204584ca8c9ea9962a5c1fd0a3d4ed40489a688d2b6522b50e404f529d32b3)
(k 7 12 0x2946a8f5534a25ea247facc0f2a52cdfe91a6c6283d4ad28a2e2a4492e405311465794856cc44c5159bbd44c89751c050211a45a2498ab5ab3b0bd2b64a2b632454a511a5689932acc7aa5e6e2b49709b4c95ab30b399844a2a8b9b94997bd5fe0954bc95ab0b))
(k 7 11 0x44899112a37a8599fca32ed5b3715a51ca47ac6c5255a23f3b2f512d5166225235d852967378592329451a2417ca74cace3606794a948518a3e91a25286c2c47d4f1b5984b4fda1a365752a6507190ff859193d4c58d90b46d1d26292c8daa464a4b55224c41f4654c98b0d0659d8771326526e37010529c443b146293e998dc65fa14e448872658b1b029cee069fa3e7fa6d4697))))))
(br 95
(br 98
(k 7 10 0x2068da2c9510e10f1b38a5c40d163f4969fb5b8d9039182adfea6974bd8a90d21eff3c489a1eed11b8184db4d0f7faf512851030b639c6d3e10f40d7a710adc6e0681098a060678c540ba22a0606205e28945ab429a852067fa24ba0ee9507728a1476a255622c869fe8da1481c8cd2a3)
(br 118
(k 6 9 0x48c29aa395884a250d04269b2744bc51622444a8d5713059ab656157191572b7e87f60d334943e91256cade20812ad4b3325255c8e030f)
(k 7 10 0x4a51b1465ba5492a62a4ab41755af1266276f187856cbe2dca28d8dbd408b569473346c17a8b9988b8d91b69c7dfe2b45682768db6cdd473181a242cca587a2614b2914a67818b30e2a58d848cb28d0ab468436664d40a9445c974689b09a81529fc25255cb50d528ab1573346a254611b59a344a5178da956f01)))
(br 137
(br 68
(br 81
(k 7 11 0x1232ac43a6e8ba5e4cd094fbc4738979f93f031ce34cab4f91b4ce5e34c699cf331a71b8fc0448e1a78884bc4e711a52902d3948d38b90e4fd0955bbc4588b0f15d8f134ce7998e78f9469a535311e269a965218b3718af134e2e25c5f1dd56ff)
(k 7 11 0x2363bcff45b9c40e362665d86862a169f22dfed318a4ec9f93f4d76bc44f95713e7fccd161bd76ab1a65a881c6422dfed339e6646c4fb4cae1264f9162ed0e552449490f7f0b66991621c7f0ff095dc5de2ad10b3f916779fe10eb581856ca4ed1171bc8756aede2d5))
(br 86
(k 5 8 0x40dce69a9c69aec699cec50a3768c52ede323081b9cf14989b9ce78ccc78c6ddab3)
(br 140
(k 6 8 0x48c3b50b3ea94970bb46c4b94aa380855aecd52027689762c6dfb2f038aed0b52966ef1515d84b956fd6291b2addb3f)
(k 7 9 0x14a2d52e712024ba7e7d0e73c5262a234e530d538a348c419329780869956a348c4ec8b2e946976299439cf1498ab34d233c5762469527e739a61fca378c35da1572f12e739a691a644b8ab52a8e02772461469723646e5eb386876a5d2314e146a55d897a8ddb0d3e848d772f1ce5d9db1b26e91a8d2a28c3fcfc97a7e7fa5d8b2b))))
(br 151
(br 133
(k 7 12 0x224ab1065594b1921a2ad2380c9c59844acd6a3d5019186aa25571b16a465062550155a2a40646bb202515ea31431516f58a91215645927013d419d06895286abb5013d415a8cb55da499128b1ea53912769cd670f15a44852c650d3148aab440a1a89768c517a56c540bd459ad5a89295ead317a3d54e434bd628bd2924490f4abb5aa435010c5196032d2027ac3dfa97)
(br 135
(k 7 10 0x8759c647aa2ac5202891ea3c48e88b56bd4fd6293b4adda16652aad2316644cee026b11259880da531456861da94c64f122af5406763f456bc5151e2ed12a255120f1769c52ec595a4c448f54049fa2480cc48c9ea80ace361497eca43c67eed45656a7)
(br 127
(k 6 9 0x12aa5224788c52edcf3f044bd444c04bb738f50f5405468955ccc55a5a788952b4989eaa72627aa24c573c6c4555a5d84f9471525d8a1ac436662ad8a5d0be35a8d12d3)
(k 7 11 0xab3d47ea322cc89112bb2ae022cd152adeb33099809e3230b57a9fb2b062c35e229ced11f4bb15fa116ad28c4b9122dca38aa9c5ab15eb1b0ab1673b9385a915789572b5185291286ad4f1112ab1ce559e32b5d8c518b230ad31547152943c90d3c4ba1755a4acab51a25a6ef))))
(br 81
(br 172
(br 119
(k 6 9 0xc529c8910f0a6a2576e79f8c59bc0c1e30f11778b4c62aae2a22af5529194dcd343c54e92424ee43aad132b2561e2f58a886b4cf12ad8b23)
(k 7 10 0xbb29c5da46454ed8d9fc2949f97d760a78ccfe5225ce78a8235cf311ce94c344fd7653c65123c49f93e9762c0c448f114efd9482fbc417ca795956f58a844c652576c3c5d88d9498a23695b152e434558ab9ba1f2b252116e71573743e6731448e743d3346c69a1f430559373350e1e69c942048d998f1a1bd62aff))
(br 186
(br 127
(k 6 9 0x39d370bb2629bb1556315a64c50114af573ccc98853ca4739e3157a93162a031b07d315563152f2b)
(k 7 12 0x112bb4fc9fc8c455ea2521128d8abd67f1b17610245a266614d8abd4ed226371f1e29b880a949ba25ce07d4494b3708d44889545154054b2318a4da5e9e2252311217c8962ad453a2a62a5c4a63286b9e7e40480a244b9e2c54fc0c5a92973915252bb31494a266e26eb51124de2af11764498aab18a2ad12d3958930993bb144d95689044a362a62c0c4990d449da62cfe46ef))
(k 7 11 0x10f21e8921a3fcef4690f39c7f9ded321e77c8d5a43ce74a81950256d1a8921e9753ca44a91a9191b43d2e1566b2554a46c87aac2e95c81a2e11a52c6cab87ccd130110d8d9de12a80a9480c8c4ce0295a261eed2768d8ef3fda65591b2ac495e21fe0677946461ded30ef76aad120ed95a3655c3d2ec5)))
(br 74
(br 179
(k 7 12 0x253233f891ade4f0b03fc8e4eef3fc99a522cd6a7392e252d51feb539eae2d4e75bc0c8194a9f862c0ca7c065a0fef53b5019187e9eb291fac53b5ce4c50118ae77fc6c4494a4b855c8d2b1122ac994a5664a501224ab3fe9a91c2eae45c9b4ac0fe6e225fe48d330b2021bdda22616aba192913244c2cc518aed14a29af54cc06370f)
(k 7 11 0x27f0317681bbc4ad7681895b9d3799bfc2b62a25e162b5db0f25243cef5585dccc25e6f0b7f8ab48d0f6ad5c859272edde4dc99b9dfe24a53656919130b454225566abb61f43031662e77e8d5266060ff3726e2667ee77a898cb4989eae77f8894a50b3b61f1b1762eced5a9154cc3b5172b115539db1b256778778691b27f237a9157faedce2628da5729094994f55994b0b1de7fc5495bb61eb7))
(k 7 13 0x4cc0a22fab417e7ef55dc8c22aad7a9fa11294a2a10a5f62bd4ed3f67f1b08cc6c224977acdd3e2331b22a998b325c8911b1529e36f53f69f0b053c34a7a7f193e91944c0c29c0c2ab3c566ed8c88abc4958859cc95bc566ed5689592e2ad670b13b4cd2b78c55ea3d4d544c3c22a7d226061f44ae2a45616ad1316aa261eef)))))))
(br 120
(br 106
(br 86
(k 7 11 0x29c9faec8ba52891f67f894a77133f9da3ed7626248e531306f94828a2691a688b2049f9d93b4bd0f157b9dc518ff12991a76f78a8ff84897a1d3b1460be651bdef298992b22a4a6633b11394a244392989ace1e9321225aff0be9ec8d7648dee13e37d1c89a1e84a4cb302fa4d467bc8e5303)
(br 68
(br 158
(k 7 10 0x156ef1da214938e89394c4c9d851bbe523bd5710e51a9e328a851a14519ef3b8ebecafa36245318a8a324e3aff0a7379569d821df695d5c898ba465db3b276abca5270f232256adafe5f13eafa7e7fa1f132d6195577bbbe3a55ca2aae518a377a1e932765303)
(k 7 12 0x43c7d9fe87cbc4b426c75f62ed157f894a4e1ea323a25aff99828c752ad0a96a771d8a8535468ea4e531322a3fe5a0a328a141f90e21cba938ebdc22d557689fcb51507f28e5b290a78d92e3f8a551bb5f6474ed1298e92976a4e1e5ad57226bb1578eca60719))
(k 6 8 0x29cbb2269d0b389bb443c7fc0d2ef723a538fb40d2d5d9294bc99a53134e891a7efb14a4ed670f768b325aa70fb40e46bb07f43e7696c54cb19)))
(br 91
(br 89
(k 5 9 0x17e8b99bfc739591db3d9d8496529329c92bb6970f10e5fc0c878bf7f9db1b)
(k 7 11 0x236ff08d80c5c10e3fafd3a29c7ac951a236ff237032355b291330fe99c0d3a40c7ac6cfb538389d5771d08d5d83f90e21d272911a1fd32bb56c8c5f87fcb45fcec5397ee7328439468d0a3428871d7a8933d4459768db9c1ae960d6a72ee5e1fcbe8d1fe879574edf6ed56c5476a027a8ed13af508bd367643df68dc057ea5))
(br 86
(br 118
(br 115
(k 6 9 0x25f0f0a6c3d1291c4d191134ae1f1524622c22e2b1b89c2449d0f4562624c87919130a728d348aa469fa1e370d)
(k 7 11 0x12f226f708b89bfc97892c55f64a50d29a4950f157bcec979157b892c55fe4952f53497a1e1e247190a328835c3cf759c947f9f64bdee4ae1e144879ef4b92c56ae525515648abec5262af721a5252f8ac3e768527e1132f86a2a48d0d277157b9fe48d3b4ac7da56293254ae46510fb4ae528924ab38786f25e8708797e46599132907112b8aa465999e1e7f9570bb432472f379462693))
(k 7 11 0x8dc0c52d4681a36f515b3bd13496ae81845947152871b7abfc4994f1265dd962a43d0944913a191548c53a26898db9c819fe5d8ac94e4997cff8a8ff12549977232267b8e73fd4e3dca34997c96a064bdea21d130fe77a1ea3739fe891eeb394a3443c35ccd3a4a5ee21c5f27a899fd761ce9d3dd6699))
(br 81
(br 146
(k 7 10 0xf594c8c94c5412e7d236824c4234c6236f540c9a979a88a8f540d2e7d09729dea8d94bfc3d4bf3a88d2ee461eaa711af74bc742f8ff3b88ca563ba1c43a14fa4d83b8d3491ee7fcb417cbf7bcee2a136710e23a87548b143fd13968f79d9f52eed)
(br 141
(br 118
(k 6 9 0xc526b192268c8ff62894a25230ba34d3438a9aa580cb41c61a31487a26261370f80cec8790f8c90f14e44cbe1ae7)
(br 82
(k 6 8 0x21a7a9f43884d17c949c5eaf71fe3f8525eaff4daec4a4fa2fc96bfd370122a7b84ed537bcc63a454868ff98bdc7fc069a1ea89a034d1c65289)
(k 7 12 0x62c8c8098a7ac543d51a3d6528912f2530f538a71fcbf8a887a3443cea46ca512e7018a34e027a9369a7503aa5ce27d94929405323d47aa9c3d69a8946bfc2eca78685f0714b8752fbdc2faec2f8389d52ea77a8ff1ce8d1767b9743de0673a049ba2629d0b3d1030d1fe4687140bd5131d)))
(br 118
(k 6 10 0x14a8ca1a710f722687c050d5285da1e464362a7d1f60ef4d1193ddf65da1e46c51f6898ff3ed1312b87a2753498ff03a8d6ae84c4cf73b8436965b2268b7389e909a49450a89)
(k 7 11 0x3d48d49a6a89202869eb1510d5d94d24cf580a94404f587896ca6263142965a234a5a6c0494bd62aff14a4b97e49845d2380cd452d093a8fa52d1b294490d45419d4a86a127fa25762ed4ee7091a2af57b97644cef2ecad9de8990a1fef77ad4d1223286a4c5db9c8a91285256225317dbd54f1d))))
(br 76
(br 151
(k 6 10 0x52bd6669d0f53589749c048ca0286887a5ca511d2ae1e8dbfdeaf71ce4763252aec878a521e978083d61e977b8e75d9f47a9cea7)
(k 7 10 0x10f44c81bdc538a7899eeff2268790f8191340dee40c4ea53132ae7aa2681bddfeb31033d41960621f3d7accd3a8087abfd762061dc9b38c749691d819f426e1e0b22ae6a9d1f5fef57bc8c8c9ea87889cece73d66639c43bd54e226a55d8a5077899eaff809032070d0fe2cd2387bd496897818778093d097294ff2d13a9ecd41fe87297abfdef1b))
(br 118
(k 6 10 0x23b1343c89c2421e872aeae9d843acce3250a52ce1e1fc55a4459a4655d5def190fe2447f7b95987843e9b1329a8773c3414512c5)
(k 7 12 0x4e97e262bf2fb144e94e2cdee8d21a22e7d2265fa2445d7e7f8a8f57ba944361e89892bfeae738b4bfc296c24deb30f7a816955cb63fbfe628917e448fef58a84f1d4879e459a2a875391522424aff2774f14a31bd6f64c52514a3fcc6f5ab9fc117312f94a14af55993144c3def1d)))))))
(br 128
(br 91
(br 82
(k 7 11 0x9488b7f93a791ceb30fe5d887bd4d68321e42d1b2d47ac3ce7458e71fe835dcbc16ce7408bb21f1b1ce2dbedfea31f6738e72b8fb17645666e71eb0f7fa5429b0f40e761fe40a8c45d3a7f7d82d906751063fc5e36bf)
(k 7 12 0x22e1f63ee36759488bcecfb17f1b468bf1fe73a362a2fc5f8d32068dcf4a3236bf3aca4194f54aa5e2367f1ad7e8d09581a3608397b9cb55d83b9eaff51a66465f03fcf2998789ec3dda24e8d839bd61f2f4689527a1fe4653b3397a2dce1034cd1646dfe8d08f9d5fe29b3b87bb57eb3))
(br 81
(br 118
(k 7 11 0x4647fa36559dcbf226272e734e3e47e360ff3bc6c47cef949562adff39918738d38d9d69a890ab89a3e1f6731237da96ff21eaba48ff23e3bc6c43df68d9ccab62a5c3a9024ec87ca4e239cbf43e9a1cf1f9c894c7c9989dca4ae55c3dfa0ab9984dc3caf2d05b5a92e87c7e36a5)
(br 82
(br 127
(k 7 11 0x3ec4b50da590f7d9d4898358ef2d2eaac96a1a38ca417f33a59761ad130893bccd574d0e73e9ea2acfb3ba6422e6b5f956738a6a521ad572d39e2644d1545df626c4da65290ee35aac8fc5e47392828f9ea1365f9c42d8e3299689723444aac4b6f64dafe9b1b)
(k 6 8 0x3b9eab514d44a3446e66bf10d3f56a0f54dc6c94a36fd5f95c97a1e5f9eaab132265179c9fa3f52f11f48e8246d361a0bf99c5d1343d56e7))
(k 7 12 0x8d1fe970790bf919268d0774cbfcbe48c3ed1b4cbfd2f4111a2250211a5f22444bd55622423e8ba468acce5e7ea05ce4954d0e78a9f4b52469914e2f9172974d44a35ff35126434937f87abfd1a535250ab3ea648c8ff7a8f55fa36461f4868a5b9caba689681ed35a6ff8d9d43fc7fc6e9a1ea4edcf339ca35122272f47c4edfb0f0758d83ad2c3e91b1b4fbfd2f29)))
(br 76
(br 145
(k 7 9 0x3d43fe6625e064a4ab26e1f3d21a27e067785f25e1f4b1ea4dbdc42c85d2d2e7b885cf4358a51ad56f5878328ff232e79996a5f5dcbca787f4da7627e064bc3c91a3de5aff09b7b9fcee25a9ebfc878ff4d7a8873dd7b1b)
(br 89
(k 6 8 0x830e64ea5c7a9deab12f3bad443a5e529270f21e8f82ea7489a1eab97b9c7b8f52167acbe1e1564bcb47ac3e36ff)
(k 7 13 0x14b23efd46c24e5a2f4774b54121b4b46dfa5acbc8da1e25e9143e9611332cb49ac3dfb4d23e44c87d365ee70f743e5e4a54121ea5d3636ff0fb3fa3e2561e21e832d4ab8b90f47c957387b8b5465763dc6b1cebb1fe9333a0c7710f4e90b43cfa979790f4bc55a545596a87c5c7d93d5361e47e823d4559dc4f61e9b12b4d96bfe36a5)))
(br 51
(k 7 12 0x4d481a1e53c24d1a40a6a5ecbc948a7ca535a6c3e1643d0b157132269ea9e2f47797c6dda9716a40d0f7385593b0f25f1b76acc3ee9e2d4fb2827aaae5e4bc3c8d73d8783ca6c7a9f68ca1e83282879eaab8b90b46c1ae5e2ae7b0f1498ca5b1376855c3d1721e86cbdce21e89bb57ea5)
(k 6 10 0x2f43dd2646d13252a0cbc97b9d021092e8d29d11997a049da5b1b76a5c5a8bf7390b44d0f25e87c6ddab3282738879ee5fca48797f1b2b9291da94c6473a1e25e5e7b8e75fd053a233133dd02a5)))))
(br 132
(br 152
(br 106
(k 5 9 0x1269594c3c0a244d24bd97a2a43c2d50f44af652fb0fd2d5762ec5dc7d2a25c569128d2d546ff)
(k 7 12 0x2dcad40c519fa454fd2dd2a454b356bfc2147fab62a39cbb10a2aeff56c55033507a9ce929d61a2fd1a103296e73a96b0d0715fa745fa356e47c28c46dfe5196e953a8b746b9dfa40c2fcbe5abfc2f912e70e75394b28d13498610e789a051259a355b290ff628ff448ff7e90317653912e708b3c89797e5f46bfd5abd))
(br 160
(br 89
(k 6 8 0x1de9935473bf43550e5fbb4818fd5f88dbb46a91b76cbce30d08dbb50a29d320ed45b9c3fd0f76afd6e43d036aa540ff0b469036a90f0878fad4bf39ddaad)
(br 75
(k 6 10 0x10d17a4bdfec512623286b9c46a1aff53824d1f4cbfd8a0ff38cad1b76a8c4adfe7d843652fb73a16fd11f40e1a47d2ad5)
(br 138
(k 6 11 0x12a5112a5f9fc9127a1feed5fadc17e8d0bf7fa06739961a21a1ce5fc35da514a98aa32063ed0386b547d9ce15b9990da5a36e7769aa5e88fa068d2f440d3346dce40cef8ca04bead)
(k 7 10 0xed25e2dced5fc344e9da1ddaa1db2f46c3bb561a95132214bd8db1476876c6c8f9da5dcbc5b9dabf868ff46c9d3b495b545f86aaeced97a370d4a8ed1f69921a475f676a8d8a1471f21a276965f947030e7948e746d0e5ebb55a5f))))
(br 72
(k 7 11 0x434ad08d97f033fd5a7ecd44bca32de1a2dd1a39c73acdfa2355b290bf4658a2255abd22a434954b8ad0b57fa070d44b544b9122dcd521e69c7c53636e7868fd62840b9c8d0e759ad55a21a40cbcfd23e5e93f73c6e32ed)
(br 64
(br 68
(k 7 11 0x45b9c73bb47ac5c9788d2d62640ce75fca43b6325aa1c17e5d8caf444d1a5a91f40e1a44c4397afb227038cb548f8d523f1d1aa8dbb6324a5ea2527fb4c8ebec99a530f1fe34dde87c7c8ec0c8e90d4648da9c99bbd1376b9ec22728d22e23652ad13781b56a2a3)
(k 7 10 0x1ab0d216819db1923e85bd449a165d9197691940ea2ad1aa3546ac65462dca37a85f97c998ed2f66e3edab191ce5f919ab947511fe949a64a5ce1fc3b57e3b4bd698ed73cccbf6156c54519261cea35388e9ce85a9e3223a2fd3b031aa28e5276c34859db193890b26453a8dea97))
(br 56
(br 168
(k 6 8 0xb386adc3fd471d2064950d7f845b9cb55990d274ff4ba642ed0e599192330f5b92b2528690d7fc8d46ed21e7fa064bd3f0fe97c8df6d5)
(k 7 10 0xa30819ff1f51a5c7eacc5b83fd2e65518fd5aca424e3a13a93858c57f90b3fc4e8ad94b9d669920640d6a24cff87894a2494cfdf6d502fe3eb511b9fc66e225e8db144bd2b879a673c3439cbf99a1e8d8e74be7f1928828da6878bf28d0f44d6b1f11386b9e52ed))
(k 5 8 0x246c50994aadc17e7311259ca51a0e68d5e839a35daad1038c95a21b033ed2ad5))))))
(br 106
(br 129
(k 6 7 0x21c12665598b34555b4112356877a1c8a9dea31768ac4d128111f42d2e42d2910f25d3b413c8bb4a62671)
(br 125
(k 7 10 0x87028aee46528a58ad045e97685a2a5688e90e93176a2a3abd44a04949da91849c3c7f0ed9faed4a3b50b0a0a4dda8594f2f4b9c414b41a270f28d261070f28e2a1466525c8d92f878ef45d46894541c57b29538899475f4fc23b5110b3dab85ad445f5ecbd7731)
(k 7 9 0x13355d0f44a04998a55a92e2961e7124e5ae1e5acb7262874be664c4b52ac55c8d460e2b3454b09fc55d6652c3e16ef0ef9884f52953a5c97a7a4be3e94accca23e24e522cddb0f0a5a0a632f1065397676c4ce2fd)))
(br 126
(br 118
(k 6 10 0x204911f43152240a8c408694e91f23e838d9c439d3a559025042fcf7a0899a56bfb0a74779f626cfb7bca4948a33de831b38a949d8f7a090f0eef79495627697a447bd0636b3)
(br 142
(k 7 12 0x2523dd3a710671c4a714ea3948a38f9ee8105d9ee813e87bca44a57e7ba74e2a513a8f8719494144deeb31477b80a3133290f3bdeb3317f1f23e0cf337abdd3a17d8a17e77ccd1f06745a267d899bd55631502f7a98fb3dcb71ee5196e17d02a71467b8caef097a38f7498935e853a5d023bcf7529c65331)
(k 6 8 0x5644ecef40e664ce7f4112743d770fe51cfdf681ca45d86294a98cbd7a25c99acc20d7e5da96820ea9314e388934389da9d469716e4992b53ace52e7)))
(br 91
(k 7 11 0xbb16652976296b32961f0b25e8d915878a5454b514b0f22a59a1e16f514a45682989664a4539671da591d15b2321f15087c2d1ab3438a7518ad1293f8b34ae669d5fc0c5da5249d1b42caf91b97aee464d5298a90b10651aec2fcfe9d52bec5647d244a508720e3687ace162367121a8dc55f6ed)
(br 81
(k 7 12 0x103102f50f540e6a21f2f94cc47d9ea2532581c8c5d9f6819ea3ee72a51154d5297a9154d49ea2a9497f1b8183bd4abb4549792f4fe37297db9c1ee9748c86a94e23dd0320739125818fb7ba5c5d9eea51257bc8d023ed0f3dc3ecf728871194899de53a25033998c742b49b2ae469c84d977294349caac5587196a3f1b7b89fcbd2507390aa5a1c9d9c67e9cc34ab1ce62c6df6ed)
(br 86
(br 118
(k 6 9 0x4990e9111b8592746df655cbd7b8fb4351b26e94a36f748c8c4a51b4687bd44d2504a2544999f50246c8d39d231525e43c43c6e16244244d2b52fdeeb3)
(k 7 11 0x8ac2c8589ec8d330318a5da2afb0e642e362cd3222afb2265fa4a2fe37033dd03352067b873448f7598bb29c7b977231ee93288931eeb34889339c21e067b8f7a1a37234c8978fb73cc449a067a8bf4bdcf1507921cf72fe063de863de372340ca440a963ee2e39c8ba3703176fb9884bdea810fb3d636e78a8516167313d2fe067b85fc0cbb3de4aa1a5e812167bc6e46bd))
(br 76
(k 7 11 0x87bed031f697bdc7db9c3dc8dc0d0225e2f636f748c2c898f78590b1265da16fb1334ebd4389f61230d85bdc5d9f65ea51ea274e781887c0c97bbe1644d034bc0c2490e27aad65e0925acbdde8791b09397c35230b7bacc7a9270b597aec3fc6df652c48cf43fc6e062073713e7797b292172f0bd4fc6def23)
(k 6 9 0x294f510255e8220cfe87859a34bd29522f710e1fcc55f9ea16c62a447f7db9c629023892f14e3fa1f417d8ab2cd2311a55d5c419fc59c3dee21c2ae2629d0efb11a4188355bdd22ed)))))))))))
(br 120
(br 86
(br 76
(br 123
(k 6 10 0x1252464a5271324a91c0c96a061298dd0deaff0919190386c147aa3277817cf6b531c9d8c73d8fe6e286f54644dc961e495130ee3da26ef558ef1774325e3f93e2f9df1913ea19dea8c964711)
(br 93
(k 7 13 0x2769792154656ef07f4bea24643dbbd56545a71301ecfe52c5cff2a3111fe1fe22d38990d0ff295a7134dc84bbe0b03077c14da1b6463bd25415a69314b484ef8b8226220f2ef94c85fef511991a9629b033fc7fc8e7a24b111df0d12591c265e23694cac8bbbe0ae7)
(k 7 12 0x119495133bc779252274d87a2c928ef82b4c24639ca61e699254647fa47091de7f8fe498b710e82a2693489272dc92bbe13298187fca5ea29b092064961e828892cc87c8e267a83fc4d2511655bbe132973a7443d26819ce1ad2952877bfc5bc14f539d3a4450522440cf594a95a64ac7fccd8ea7)))
(br 68
(br 136
(br 119
(k 7 12 0x10f34c8b31ca30df05147193d44590e34c8b8994d0b2424bb5b51b145581fca32ada62951705a194d4bca4a9a52443d4b4d45c1657150b6a954d9588acad3b979034ed2b829474ec6f14a2134d47b4c909174269aab89aec518be87905459135d851355190ee3791622cf71355855a44ab88b2ad22470512951622daa4098e12349559ee76f7)
(br 137
(k 7 14 0x28c19d1e37aec21dee04d9ba345b1bd767f0a331e521054a6367f28c99a2dda1bc2f917095d93b4a5ef43246378b631d56a88559294257f5b11e4f85524476c257f4d45c9c5fa7e2fc8717e1ee7eab7bc6413f298d95622c8b8dea70deab2a245a3d7627655d24534c655c24526ae93a8a5267f0576b4c0ba76d54fa116519646fa295b156da4888d1742ed5612c5)
(k 7 12 0x82c0c2458a13e379c4a793bdc919298d8c58b887b14d390845946c50a1ca5fed397846ccc43956c50c79d88b28d0deef507f3b60a1ce62a2d7e314d3518d324e40da75b2b6f520a5fdb4819fe20b153b61f492686f3fc2134929b6d768a362c3c4256d62afce217e8290528cbfb6d0cd32f8e749cd31475118e235470f53cac2ec8b244a30a57694f0f978c514aed5f88b246bb46c5d90f8da1c53aadef19)))
(br 106
(k 7 10 0x3bc28a72778ef94c4c31e2e28c52b1e52fb0bb8992377c141c5f628c8b3b44ed1a8caee263fd057782ec48bbe470507f9d9f648ddf151fe91a7615723969270ff5f292ef94c4dee771465d90e4245195f5d917131de234ef519170f9490f3dc8d0b651837ca516ef82a4c5da122ed238c8f78295127a43c4f6d68b89c9c49a4652c641166f8989313f231be7a8cbbe5303)
(br 118
(br 115
(k 7 9 0x147093fc20b2745818e13435185198c93a1299a2c55d0da71312f8987f439461466321c55947438488b50c5391ed3286949fe0a15651a26d307994a0a18d47437fc6c4267a22d43a48519172f8c88dc66530f)
(k 7 11 0x12328691a56ff1a6519294151697c4c869f650cd389cec3fd13528ab0d3a4c153b1c93d4c469ce487c648ca733b1056994609ba2e2ad37f8ab7b91541452cbe1f4928a147b8a72ce1e1577d9ee87c644fa347fa1ec5518ff43c94a0a18b0f49e5f13459294ec48e0a7dbfda693))
(br 130
(k 7 11 0x25693a1eef34c0fea50ff13077898ff23a88e73fc3bc4da64b452c5c28cf5debb097a2e261ff4314987cad370fe4693f275a713123a4a5eef1c84f9768d226d327a5ae92ef28c541be1aa1943236a1a94fe43c5dc8c8dc351a1bc932950309dda4a215691072244a27ba4c8ddef724e44c89cc5a61bd2f4f5de1fe3bcff3de47451fe498ffa1cc51a40c878ffa1cc4afa8622e4e69c4c97bbd4b29)
(k 7 11 0x44d0f43428c5444d215d9ee116d32da45bbe2aff019ddf4b31d761df698ac5c28cbb34d2645d092cb1b5360650cef069a8eca1a6a33de9aff7a850dff31146f524e699dea1c25ce28d2d40c97bd43c96a1df095d8989df0312398c3c97a1e50cef7ac2546e7272ff469134b50314677bd4c708b31e863d493698f577bfd4b29)))))
(br 60
(br 118
(br 115
(k 6 11 0xf64bcbf3105f14d459ecbb1329a43c8c2627f262a4976270503d8be538e3318da2a5245196769917314a62629b1b2931592bfc92a569f8a5a27258a94a496470f)
(k 7 11 0x1151258abec11b31aca331322a48515137237f88b28ca589d24a4957848a3a47190a38ccedf611b2f8d35bcc52513369913455235198f497f86287b92c4c50e47052ae4d845d0e931514a8a8a4a7e462b28797c65ee2335929a29aafc95438a87b1464652d261e8507126cf61f83f9471548ca5a4a4a296320f7435b457647197b91b17ef71172734c8c9a63dd233f1ee5d94623c9f69c8c4fe928ca962711))
(br 106
(k 7 10 0x4ee267d9138d9dd110fe13e7fa387f5b89f13e7f918b324a8cc8e669d24a1053fa2e8614a8aa2e4e103919fe4a623254d91520a8a9dc91c0c48c7b296528a8c31177bdc236267d889bdcfb3b85bbfcf788891d7cb713d91c6606bb)
(br 130
(k 7 12 0x44cef42450e1e50e3749292899de478be43d1b59a342f845cad437794950e26a52367385b87f2eb9e2a9d10398827e265b40d4a2de7a34c73a270f2de2aa70d3819157383fe47039888aa342d93ad38981fe5689c55debb25e0c28d49d2f91a060ef23a18889eca540c2444e9448da4c8ddef7)
(br 136
(br 123
(k 7 12 0x50c9b2468aa9aef09b24647191de1fd3e0ef439ed221de872ad365d0c21df498a93b56c8b2f89194d576528abbc3fadb2546491a76a1bd4f60ff43cef45ca4872ad668d129a1893ca6264a5de28a17c8b9689f26c8baeca632a5)
(k 6 10 0x26a2ca3a4c3c50d3b518ff69bd443cd32e90f5fc945664614b2128e56ef13f948c71134ad8f2952895c3ca334e2aa7046bbe5234c9b2268d9f89b2268d918ff08b95bbe2a14377a5e89a2d4abb))
(br 82
(k 6 9 0x10f3fc8ca73171598b87aa33171eaffb2aecf72861fcbba68f58b8699772f226a4d35cf150bb3dcee2ecf78191507fa1c6c5dc5deb29)
(k 7 11 0x5966245e46495311318bb169b031364654e3f88b629de0f73fd0c4eb4ca6bbcc57fbd4a7a7210e4d9469d3147faee4611b53cc48dbd491c4ecae707a9033dc5d7643d093d47abfd8a16efb424f52927abfe2a12392a630328e3beb22ee46f505f1ee7b2ce0650d170ff157abfc898be11369a1e6b1fd8a1ed4e146ff1467b5db9e528d))))))
(br 64
(br 132
(k 7 12 0x222a71236a9ce4bca8c4e22bb1fe738e71ea73a9c2067da269f98a4cda31c899eb4d0fe879de5f9cc7390339d76b53d8819ce7a89350e4aa344e47291ea24b29738f549495bbe23150be8794d24e2644e222332f44c3190e44d565f11b25f1331913559edceed)
(br 140
(k 7 12 0x89b14f722ed517e7bca47b98e4e8ab4ed22ed1ea3d65e21e47739aa44cfb76cc421ca3819ee226c52ec519364f85f4392555bde2222ebb6a828e7655d26fb12688bdddb2309490f44e5e9310f89cec87b9dda4bd3b6ac544444bcd7171ea81ca54e40ce75d89dbec51a5e88c3c28e1ee776855c45eea5)
(br 148
(br 44
(k 7 12 0x17c3ed7e7b09321ee740e473d0629267ba449d1dea3288ff3dd3b4444eb9e2a18e458fef71437f8fe77a8c73ad451a263bdee913dc94898ff1f7172461fdef1343d2644c38c6c53c3dce2467bc94d349e0731236146933dcf610e7f0ff8da069d3dc77a8e463ec45bfcf71467bbbe2af5)
(br 36
(k 6 8 0x3dc519315dc4d0f1ee3de2687cec92862c9493c6e6303125919258a91346c62a370314f4596a51c3e62e706394345c543de871b7f881a2c53a8c53b1e2ef5)
(k 7 12 0x935f90f7b9ec819ea3d62ea510e0ffa1c94ef518a1c94ef7bc8c494a5bbd463ecf54dd255f9253bdef15055c7faecc743e26445037bc96465291b45c519ef237a9c489826e8617713abbfd2609b5198f177a8f724f1b81853c6c87d3c44cfe5d90f51c8dcf31)))
(k 5 8 0x3d50339cbb1fef731439e1aed0ff768ed4464607aa158b1121a88bb4f659))))
(br 148
(br 82
(k 5 7 0xbf24713222ed22281a9c3bd1321f19b283ba8e46932261c68677881c9c9dd0e6244632f7)
(br 106
(k 6 10 0x3bc3be76f71f67ba2222aa71fc4ee22f77796c769491363fa232507fafc4cef7b9dc1ed6e3bc6f9192349cef7bc0c939de1fd3f0fb7b83fbde26bf0b79292789c3c51bbcf643c6f16ebf3bcda93)
(k 7 11 0x91d252653b4c48d2653adc9e8f729c93a4bbc438ee539263987724dee21c3bbdc939191310e5183fc8e26c51a621e77965469309340e6246d1908b7fc4c4fd1588bbe921fc9392bdcf644c50e0a930639c49387f77966221fe36f759a34929ee4be263fc3da4659c3c289133d966f749859c648cbdc59c4e2221e95d3c9588dcc5135a9ec4961eb310f89c8dceed)))
(br 132
(k 6 9 0xc54544958a3bd2f24a779762b11089b9c95a2677a4c4996e1fd668d8ac144e889a4e2ad50b3878b38991388845c4c50ce24148b9b90f899ec87acdceed)
(k 7 11 0x454e71fe818ff8ab541df237b88da3444d274315995a46ef8ac142274311355c9c0c33b2ae464ec5b2ae7eef7b87b0f79d90f2362846a0b0f3dc5590595bbe2b1122a7b891b1459a4648d56f788891a5ef71130a28797a4c4bdf65661f3b23627f2f87b9c294b387a2627eab7bc45db19)))))))
(br 98
(br 136
(br 68
(k 7 12 0x5f936b50f75a91622c5d916ef09722e1313478ef12f1342aac2e91a43cf72db17a1a3227697bdd178695b5b446bd50d3881feb5a69b4b69f47bc341a4f5a69749aa122fa366e2349dbb44fc8c1c65e4b4ed5fd6c4f8ed10a5d5f85d7fd36260aba69b44d6da7d43451495bd69a5d12b4dd762131348d2b55a35dea3)
(k 6 9 0xa721a8c88b25deaab0975391955c4c2327b55bdc4651e2dd3e1db194bad44ec7ba6cf624a5fa6d6e13695ca476c248d9ef1525d4e4a49b12b256ef46c545f9ec4ae1e76a5d4691))
(br 118
(k 6 10 0x224a72d5ce1e4e7534872263c8a6c4d12ab42c6c3fe629191b2269592d8da5d2217f3b12f86a36fb236ff069a4c3c349265350b1344a8c7da1e3fcfb43c519ed22b7)
(br 148
(k 7 12 0x1ce911ceb52262eca73ca345a8bf818b573a04498a72d606204912acb573c942621b69aff48d221133bdff4d4492d24b030e2a6bd425a7ac6ce2136791c489a690392bfd1aa307b07397f1b0bf4dc3c519255fc0c81bee9a6d488092a6d7f03a69b487a767a826e62bf8190343d23455ce9d408fb43c871195387b4d9e496a067a94f26cf57fa8d1ab7)
(k 7 12 0x73a062ad0b1b05fc5c405038bce44c5238bc653ab709a898793b9063fd4e1fe2ac879ac6d1e109404f68aa467a9e41c477ce513350ef0c68b9c51222a0718dcc515319e682ff5181ed165dcbc8ca8c87a127909b1dcf2ff39d6e8d))))
(br 90
(br 68
(br 106
(k 7 10 0x252918a349ddafb1de40636f70a39192952845aaca376c4c4f61e1df3d82887a753d1464fcfe87bb63225ca344d053dc4087f3be465291376c04ef3b1555f947111468e88eccd294e89b0ef4d6b691a8c949344a6264d93f48e320df1d77a767a2953557437a6b3d2524e54a9ac5c9a9ee1aca39ec8e0303)
(br 136
(k 6 8 0x3bd46f50b787b9fc4ea277c348e9ea1961a1def51954650c7d4748ca86f525e26d7f0d3dbdc899ee5f89dafd1313f50cbf3dbde32ed)
(br 81
(k 7 12 0x9aa3a4eddb19101739017aa3476876d5cfb3dcff3b8ed26b01435ce4747fca5ea711ce8297611d84b9cf53fe662ed01ab9eeef1014c863529da26280cec98b9c8e9017fbd6868c8879ff2946481a645bcbf43cff94a32719ac6c45e063bdce227033d5fe3d65244cf50fa23e2f0310d3fb9c475eaff1ea9aa0a264818ebbd763fc204a540c7791cd444dcf05808773fc7fa1a80b9ddb39)
(k 5 8 0x10e5fa0b033d44694327b0521ddae72024350140cf57b93543886a9486a02e710e7bbd65e99))))
(br 76
(k 7 11 0x95b9c889ce81aec4760688bdc45d232ce06444918e3035d88e8cb117bc64137031dee75d9030ef26cc2184e3117bc3423e4620d4a59943206b7466521fc9ebfcef29481a2e88933175fe164909c6468f22e7fa0d7625f193bc91a369b094c953646e86ff236919dea1c45eef514a244a59195d4f5171363bc8e063fc4685bd053a9ec8dea294468fe52cd649436cf5372312335acdcf01)
(br 72
(k 6 7 0x39c94adc81b548689d1f5aaf70b773a2243c7ba27118cbb4496067384d9ec8ca956e1364b9f4ed14a91c0dab01)
(k 7 12 0x1f5460faa301f6232938a5d7644c2de523ec0ce74ec943b6728189cbb5ce3b6230d1aa5d825ca37db55da1465fc9428d3a92c5c2753d5db5606226519f40fb292acf6f712e294e2ed88c64518596a8b717e8ca8c4f646d58183fa5c2fe124a64a23c7f3bcbf9ca8cb773c045287f9c652236819c56e2945196f298091928deef5))))
(br 76
(k 7 10 0x4150314f0f0a377c4c23a8577a069d0ee18e5192ea721eb34989d0fa4daee072504494e8504eace5293878a72edf62cca310f59a7491a7ebb81c64598bb12eb39189a9f54a28cb30faa53b844a5c44d4e6516628e467d23243d669d4991748ca513a4bace0701)
(br 82
(br 128
(k 7 13 0x534f32325e7fc6c468bb76c4c76922136bb28ab6a2a1fd367d3c94d3b5122321fe2a7d2267ba24419163b845a261e29a8b7789128d7f4b10f519ee5fcd477a6cd33b087ca4137159d9f4f21473b10f76ca5129307ba267622652272792fe2e1367922e94a269b03)
(k 7 12 0xb69df3b0ed2693ba1a4e10655ceddf1312907f31e867797c63cee261763f98e7b9464d8abec9688b89a3a47446def2d3191b44e9a8bbfc5b62a7ba52498f713b299dc3c8b8ed2ee762ee0611d43d3b334a49da1eed27687c54f22069d25281aec5d8fe6393b87bb4e24b496ca496c542af13518a363bb416d4ecee668a828cc79dd55db0f22e17e51db63a949135dc0d1319))
(br 68
(k 7 10 0x4153d46445a2e77c047ba1e22cf777aac2fc999fe2619c23313769fe1eb32ec48c77bfca255a0a1666921e5111b4fc1477a1eabab887acc77aae768526a8c91d4a406f3fd5d0f94cf49a8de43cf60f73d91c056647423e47011469fc657703)
(k 7 10 0x87ca45fc25494ec4d97659a267b929252b35fc0c2edf6252b3878bb2cc4a566bf81c643be2a7d9fe878f73fc5fc4d0f4983dc974daec94ace0622aa31269dc3c21eabca567038c9f44d97e43d6625e7faecbf1de7f93b87acd2626c9709b1368f5dc8c4f4a227a5fd5d0f94ace0701)))))))
(br 128
(br 76
(br 94
(br 145
(br 90
(k 7 12 0x9f8da6c398f614b19242f53887b598294ce4bc2d069d089966162929c8b3058d90b46d06294f74847b965367f09b328d340d1e34c47c0cf7928f797829e9e9451e3fc9cf711f036a9ac0d72f1c63217cca7a9590ab3d0e319035cbcaa6999490bd51e10e3f9593d51e6d4daec3092f3592f46ce63387f0f71e99d4a10f8da1c88bddea4d61289)
(k 7 11 0x7359a0c628ff354d64d84952f399ad668d0449fc9998a730f627ce6b346819e171b10b33c3c416367f41a741fd06c70c7496164d839a748286d4d9fe36d31f644cff4a4c7858a598f551ee9098f298d83f9f54a1ef1b21e7f9aa2253b0b59a5c628978c57fc84c7418c52668d24ad3478972423fa0d4abb))
(br 89
(k 7 11 0x20a87a7497a0a7fa1e8b0e64150f21e829cd3a41435616445ef2f43cff45a344e899c7d0f3fd16e7085a067324e81b54d620c46cce590a58c9c53a4bd1b22c2370f439cc3551b8799d12b5089459111fa9d35497bfe1605d85d1c87c4485bfe3697)
(br 82
(k 6 9 0x8b11b4e91b3f893a1e89458909fa9d5da0c63a3631e963dcc711b9ca067f4d89b25e8da0d7612f28a2c3fd76832367f98e9b18e8d87f0ce8993a068fadad430a4223c7ea1e8da0c772c8fa97)
(k 7 12 0x39d0534c7d83fc6da69f0c722c9ea5abb9788f8d885a4e5dcbc899272267daee5f358492f445eab51ce8292f46dfe1f685d0c1cc9d3fcc78592752d217dcbc354c73e8771958a2746d484c744c6d3e1febb1fc5d8fe8f10b7a885a1e12895aa5c738e75388d31c639215dbec5db9c0ff034fb4d1242ce7242ff07f9b5129f27242e1254539426262a30f7b88990a9d2f4d))))
(br 106
(br 73
(k 6 10 0x29693a073b18e4ac3d4a43d667913a3f98e5da0c389460a329836a8cbe7d5294e43c47d0f82c2d6697)
(k 7 10 0x1de25d665dc8c2ed0622ca32ed561f52ea51fe1fc9713ac791844a5d661193ea5d4b1f1f628d2e43c975990f0fa97528226b7351128ba956a0fa9712eb312ebb0d2a313607f4e9ae7a519eeb591c0c119859f67f4b8ff31c23f05859fe97598a30dac725c5290b3dd2e3dd473b5587ebdc3fc7fc361289226819feb30a5c7ca5ced03869faa512152d1b49d0386892bdc7f2066b2128946c8d6a77))
(br 98
(br 145
(k 7 11 0x1dcf52743ba1e9722213c9f25dea2423d1e4eea30e740d3a27281a343b9e546b72b24b4acc3622086d2c8735d3c9b738a5abb293fc3992f1b1232d23688c34ee0772524fa58479852e8d25e9ca529d7aad48192f2786912ee72431740e9e10339c9e8d12faca6a9d8c9361ef1f1fc8dbfc2431b2de9e7f93deabb)
(k 7 11 0xa339cbb1ce888a3236bb7faac4b62273889a3ee70fd5ac44ca46cf71fa4b6430b0ff909467bad4ee42d1b11f46dfb117a85394648c4428cca53a4c21f2f2767dc85135392144d0f55b9c770f75394647d1b1ff0f3cbd69a97))
(br 145
(br 59
(k 6 9 0x7fa36528ff46c9b7a91b0d394bd4db3d2367a91b3fc7fbd4bb2d02c9ac4a9fc89948891f67f7f884a24849fe368d0859df4b20b2797941296a7a76a4c163649ca5246230d)
(k 7 12 0x4dd294342cc9b48a1227a652cc9526eb32513e12b41a7c6c4d889ae89b53e5a2275156435a461b1107f2ec7fa3452dfe9da089d14f3fe36a5cf485cb6528881763fbfe5a5b42edff2d468bb42c38a16832cd3b4107fc6d255f53a2dcd31a66d9e90b96ca47babb111fbd4598f54a911449f63bca78d37ac952f25a49e1b113591110e3f87f5ba557607f7fce4a5a065dc9424f0dacc4536e7))
(br 89
(k 6 10 0x11b087c0cd60dac721e7319c9744c445053a94a363dd0f888977fbd42963e4351b112c7978c73dd1b8286b23e89889133dc1865b3312d5588d4bc6dfe7726647cef9389dbf51187a06e7)
(br 173
(k 7 10 0x1110cae71fe85bd446cfd39c4163697c2cff3a847c2c7fbec859ff1b3f9dc419364f49b7391b23697c34a08a0a3e1673bf43689c9fc6d868c70eb0d7e9c4ee3fd0b2367fa6deaa523e82863c2d053fcf51464b91f425762964ee79790b3fc7f94b058d8aca8a7aa3440cef9c8ef49e0a73c3423e26978a59ccb62289)
(k 6 10 0x25c9b2ec8940c859fe888da9691742d3a2168f7ebd49e83fccdea4d912e70e72ae72a587f8d9464bd1b4e54b6383fe367f4ba0677)))))))
(br 68
(br 106
(br 94
(br 90
(k 7 11 0x8f21c1be52910bf26c248291b43c8baed1a1cd273f882c9d0f77cc493893b1cbb8988f85831c8f35c9dde414878781de46ef7baac414bf3de4e414870def75d923222873dc88a46bf81a6c44616818fb42e1e42cff2630f82893a1efb40c4da331b5f92748c8da473d123294d5ee97)
(br 130
(k 7 11 0x4e43be463bd1393a363be1f590ab87cc49396626e2a55d4b43e628b2367baae136f722a8da4efb42cda46d0b3f885aacb387a5c3de5e7f88d42c9b36aae4c4febb22a8d88d9bc5b0de2dca64e4b848ddef72170f2621bd2394c9d5691)
(k 7 11 0x44cf71eebb0871763fc4c84a0d3b1911322a8d31d4f0f0f71229f6388dbfc98cbd7621677945192ae87a353afb1554d6168c8fb43d0e0fe9f26cfb43dee9701225d97c2d2e5a5335d891c2c97a331324693bbd8e11654d2e6318e45c4c46a1e1e44523236236469f1112673546cbc31e46ef11a77c3deeab1094653e4d9222331b06d81a1eb34b8512ae998fe87a3448d17b690f40eb284c653abf)))
(br 90
(br 129
(k 7 10 0x4a49e90e4f62e2bf479488f1ec8ba8e6a13651cde235b10e4457e222bf4b86f1ed3ab31119d887cd45fa1e0df6bafcf485abf0d949392729d0bf8dcf62ea51364e89b23c4e9373d3c88da5c9b7b84ea3c972764f4ea9b5f89ac5c1fe6a0d6bf4dced4723)
(k 7 12 0x4694608d1c6272f42d4abb20a28e5e5f91b48dee85a5c03f97a957642cf74bcec3d87b9ed4a4d94626ca32957631c859058dacc46dda634b84bc6d273dc5d94717146ef1364bb1c3d9365292eb32d91b3dcbb28c4a5ee85a5cef1f05b1dcfa24f59aa90f1032310543cc625d663ba36ba3dd1b4cc899ee5f87b2460b2786855c9c25d0f0b3bca2c3ddb11))
(br 82
(k 7 11 0x40d2251bec18cc2ab1f618e5dc2cef5589dc0c4ec9d7e5112313717819153ec9ea2b0f3e887c0d3a1f685ce45fa4687c9dda7910f8f85b17e7f43e063fcfb44d2345c8b8c64fc54949354a44aa8e4fd36465362f035181be061fcef2312681bed768d10f3c83b8fe790f2a346879454c713b8aa8c3eaec3c97f039e8559271574b3cb1ca3768a32ac3f946bf1465fc7c1e4bf9da528bc0d3b19)
(k 7 10 0x11587a5cbb21e43ddeab03fc3d66bf18e31d760ed94a26b3878b34bca38c887acd7e13ea722ebb145939458da1eb382c7c0def7469177d9158c8468f70f5986f1233545c19eae22a8d2af190915b6769b51c8d7f03))))
(br 94
(br 136
(k 7 10 0x15e36bf20a43cc77b898c6d7eb516a5f8bf4098ea529c2b623647492fdee24e4edee917787bad48b05d8297e4389b7ba461eab0b58189b878b52165daac85a5e5e0fe45ad493976ab099a2c9155b4c55a629789913226bb246899fed32728b89226d1625d231b2370f8288b2b60cb314d90319d4ab50fe699034da457e8f)
(k 6 11 0x1a6ff0bb55896a5f0b4b855976ff1770b699748c848d36b52ae1613b0b69a1c459a68bafc1fcd342c5d1c6d234c732ec97908d317471489431367d244921368b0fe4b9165a9f445a967305))
(br 136
(k 7 11 0x3b48d1da4d51aab10f76a6c40cf72fe1a43ddaa520a4145fa0a8d4d844da6811761b5a68d5590f2364598f3949c5fc0d4a8f21a3e8e743c91bbdda4349cbb5023bc9b1df1f0399771740e668126a779398ba066d069c7e6240c81d5cd3ad98d1a2ec86c0d4aa3)
(k 7 11 0x272ed14982a5ca53d43a91a52c0c409da2ec971025294b769dcadb9ec214a7fd0c21dce8bcd43fe9652c1443ce6232fb4bbb4e21d481a3481a949194b0508b8f8d33bbb6365f4d30699f473a069d91cd48f8ab9190394a348695639d038b9357fa94294ee295cf051de3fcef3b81de771f0ef2373bb672a3))))
(br 106
(br 82
(k 7 12 0xbf46c545597f270934ed7f0327a08da4becee20638a357e690a69e92a3ecee3f4b75f9e44b825e774b46c53c9c20e3e49c3d032989340e7a1ee85a5c2cad49d8ef81becee1dc43e6a1270f7ed2c46dfa971f69d96e45e1f2713a3f83592671468359f70f7e87f5bc0d7f29)
(k 7 11 0xbf21e2de0a48d155fc7c9321e8a93d918368a3235fc0c2c85593711136770bf4793d4f93d3dd3703918832069b2fd094bad412991c9d034d92e24e8d9ee8193509f2791afc974253e43c8f26c7b8f746afc1ac97949f556bd))
(br 94
(br 126
(k 6 10 0xbf2ac2fd567b15611346cfe85ad51e97035a3cb28c92913a1ad1e595fa944463628287bb4e78484da067bad50f39c54e1e73afe522763dca476c6c3b652889c632b3)
(k 7 12 0x1ef1b44ca5093afdeeab0ee43c9392e81bdd361a70f24ef75fca4558bf2ad6625d0352c642aa164143aafc974d84b9d49d698bf3f9051365fca4e20e2a5455238c8bf6284dc8c5a9a61a6ff5fa7c8a9a6ab07f5aa5e4a17e559642ae4e8185fc0d4a1fd0b4bc66228f))
(br 98
(k 7 10 0x1da88a3c7e8f7889ec252ed7e85fa3487bb476c6622970752052e4a51139d1ea71fe9192e40c8a9295352eff46903454818bf8a919039afe37294ba36220ea49a5ddaa322228cbf17f118187d9294457f1b49d033d892a9a8d4462ab7)
(k 7 9 0xed295031ce0f64b9d425ceae794c942072594a0a2069d3d817f2938c9d0352adc9491f768e72be41bb52e252e7252ed599194a445c7bca4ee819ce5952bf43d8ed598bf26c4d97eb3106971c849d034d9ec7eacca53c83f4ab2e9dab308f3f606a50fd7b91b42d3b3fa5e3311))))))
(br 132
(br 76
(br 98
(br 145
(k 6 11 0x43428cbb8ea145da4c5daf4928ab34ca30ee970a249aee925054b0bba0cbe3e4bc8dc857aff09797a4228cad2f622f5046a8ea24962303)
(k 7 13 0x206b51497fa22ab3ec818fb8e9fe26a7fad4e22ec3b9eaab34c7aad6422ec46a8c40c8b56a3ab543c899463bd13569135eb4e228913743d2f0bd4f85e8ef2197d6df6818bd1262457b2f43cf540c1493b97a7ad068e292773d6b249bf61643d0325669a2687bf6223f50f222b51565e9e42565d538775587ec456a0779297443d4e795ec843b94e1dc959f69338a8dfe97))
(br 86
(br 68
(k 7 10 0x956ac0ce7a8891a3cc788aec3d4e745877c458e1de3be0b115daac4aa2644e228c8710bb2acc789c451a1267323e918e3512168f83fc7d77210ef5d88b1ce3f1182b4c535057f8e7a8893976e740d0247cf5909271cc89a0a8b1ea3feab0b1dea893550cef2f8e745aee22b5)
(k 7 12 0x2744eb9c40ce74e9e4ab0e2b504aca5a620a7daf54e20a5ac0d1f0ef16a7f1c65282871a6b9d3a206b52ac58490a267194b4c88b9c4696a3bd5646c38ad5cf3f5d9ec5456a2f90f40c416a249652d34985597c928ab0f538ad4e72fca43dd457624c82c0c5a956f516e44cfe5db9d3b231294587b2ac791033d91320a7145b9d3ab3))
(br 106
(k 6 11 0x859cca32ee3f052ac5dbec54646878932f5f62d607251f67f90f3ed263fe3e07144ad6070d11f5992f25f2327e91d1d0b7d85d9942756a7116a5ea24859058face0719)
(br 94
(k 6 10 0x59a469d24653a0434cef5a8739a6ef16afb416a242cd32d64221677cbc8dc8632890a721642e1e9d97889097c2d2ea74085397614f1b44b9e4214f0f34d291a687a2622f5)
(k 7 9 0x12320425d4686bfc7ac4425cea1d4b38c949445034a9ea3bd1f40cf50957ac45130b11938912232710e2b3226060e2650e277a25ce112812427105bc8cb3738972ce17417aa74495fe22622226712529ea5488a26062524d8819ea5446d2f3fc97bbe1a8973812ab791d0491c842251a7ec45eabb)))))
(br 98
(k 7 12 0x16f3d16f0d1f66996a4bbf42dd0b77a062b456cbc23673137035b95abf262a084bc7d0394a8dfe8d17e5a88734c7fa06bf5689bafc3dbbc2367b25d7eff46c445b8972364b88f3fd1b69a16ae21c5abf4a30f6ad2de3e2d421626d343c87a5e22ed0890eebf8d888c0c42ca2d347822523879e48d11240cff91b4c7fafd5abd)
(br 86
(br 68
(br 106
(k 5 7 0x89ad50f17e9aa16ff10b5ebec2569bc2e0a21c8b5a824e53274d57f03)
(k 7 11 0xab206b511577a065d2165bc8dc9e3e2228b8a845dc5118188aa171b34d030ef519a681d4446e3e85c3cd3051564985865223249e0a8bb8d0e3e2628ca8cd322c22ccf1b15743738e734cb5095c3caf052ae22ed105698f25f8d315643c2c3ee4e8191b3f8ab85c145654376a07199b91540c45a162931b3f8ab69c1431e2a81c66261a634d57050739790f889e5debd))
(br 89
(k 6 10 0x39cab2fd1524c39d034e9270510346cb7829fe44d058583fd035fca50549a343fd1a5f926bd10f8990f43839c7e0a0d33743d4b5a8bd1df115588988799c3dceed)
(br 61
(br 118
(k 6 9 0x89c44bd21e34d6f1f08b89a1ae71265e9052d4d32dca0a470f8f88da5e93c348dc552373dd487895bbc69c4e222d4d320a69adc34d4344e9a91c3e3e2628c8cea1c6c87c8c87c4dce57)
(k 7 11 0x4445faf4d51aa2fd5b1c4ef39c146991a40d4649c735fca4205ce39d051aab5818e72d45ab543be1e1bce63fd6a5b90391c163e9d05bc1606738fb23689b9cbf24613546636a197516286955bc14fe3ec46b9c45c14495f67fafd2715))
(k 7 11 0x1493cb54bd10b7f91177aac8889b9df3344c53a271b7688da267f5eb9c16f036a97abf18e81a226a8a71fe3642d0320723a88d525e8d9cc5191e979191fe365d458d523e738e78d94d14f1b819756f051a6739239aa222adaa354ca206d529cf210e399a4e710e3785d5bc0c47d3d454baa712916f3f3990b4a64635477a2cb78aa4e0a6d))))
(k 7 12 0x40c2fe069517e81a246a86a8ea97226160f72907fa54f7052dc44b544483f6530d496962cc8993b9c9281ee0a955b9ab034e8b73546aa22435ce73039d367122273a54f626289b551327222435aa9776ad43c83992e81d356a828fb4dc25ddb133be7a4550b3b6324f5050bf55c650a27cab2d426d1e55c16221f68344daabd))))
(br 98
(br 75
(br 123
(k 6 10 0x1194dd2544c3fca63291b8791b42e32a704fdeb1d434fd4083d8fc919dccab512d7faec3ea4a1f4fd43d4e3fe26ab)
(k 7 12 0x53cac53a4243c6c8c897a9e570f05a9de5ea7a1e8f88f1a72f43e570b13f23e564fc9fcae5a1573f8cc4c91890a9c97a3eb58d846dfb2f85a1ef505aaee7e1773f53c4fcdd0f51c0c5a9697ea1e29e3bc950f21e8fc6c5d85d2f61f2b9085a956894ae26226bb23e87c6c968a787cad46ff))
(br 145
(k 6 8 0x28c3f8b5215a616a55ce54628d215dbd45196a0eea35585f13d3f5dbdc5a84f936b57b85f2d54703)
(br 68
(k 6 9 0x116d3045c4da6ad22624287bbcf745aac2268f698779fe5f55aec3dc3bbfc8787796bbd56a321a21ca321e8fab5ea254a305f4aaedfe43d2d117271567faedee43447c4c1fe6ef726e87a8e06b5)
(k 7 10 0xff504832063fdef370909eebb28dde256bb7faac5aa263fe364843fe432b5d82455a5ac4e06e7242518ff23e7fab626d314641896a32f740c5d9ea7ba07375a851bbc21a5acad76ff24a4965a9ba3289bdd561212d5febb1fa2d5eb1b40dce4848708f819ff132ac818ff40e26b528da73f))))
(br 86
(br 93
(br 145
(k 5 7 0xb717e7e90bd45451f0316a5588ca1c7b26d8ef7)
(k 7 11 0x3fc7b8a594cdc31e6e082d451e63cdd128d07b7f844bd43d912699bad42273f7b92b44cfd1130b7f8ada7e6d22c20b2b449cc7a9fa20a594ed13908a6cad8e7b77aac47d37495fe3d4ff77892bfe5e0aba88abc8652ef8287f23c2ac8fa89ec45929204ff3fa9455881d448b47a2626d302325f9fc6dea7791b4cdfe25244bfe5e40c1fc869b67f2947e0ae7))
(br 123
(k 7 10 0x26c9ba2c91b1c3989b22cc30f061598b34583091259cdc44c3c4487b26cc32363a34538309dd161193bce6891134667e2baef919858eab2322ce1e54529918ab48e4e4a47f818ab40d1207b4d91355cfc9ba1eb32ba576327ac8cc2b5)
(k 7 12 0x39c3fce6638f545ad44bd1341516d320649c89a0b0320a89c7d164a4ff3d47f9df210879fe9fc0e92245de3bcff1de738fc15a69320639cab5290503dca4f30f1feab63839a53053d5032061fc79308911fc7994a948969a9c918b31e61e22c22c7343c39bbd12c7559594851321e2aec777a0643dfe895a829e5e89a947aa4289a25a70b)))
(br 94
(k 7 11 0x227031664bbfc26e468792ef71fe44e061372343def2914e5da2642cbb7791381a0a0e669976ef0a782a27039490b2ec5da0a2d4d325e27034488b2ecc72d432a5c2ccf22ed6a2ecfa3292f290655a887c6d2e897bc6487877a16895a90b21689699290c246d0f44c2d2e08969c85760c25dad448e5243d1944a5deef5)
(br 68
(k 6 9 0x46a3af740c40cf746832bde3b190bb4da3e1769b47e3a11ebb0e71f46bd4819137f8f522699bfe3e1ff2d17681cdc4da3f2726e99a07197b9033dc4abfe1631c81bdd0b47c7b9945d93785bfddf0d)
(k 7 11 0x119113414c240e5232c344a61a953d49485731c40d663f4c2658c83f84ba44cb291362cc26e5a8c9dcca61869514a4948ff2709b94c0c48e92614a8971065992e4d985eaf723a7e84689b819ef299292923c7394a9b8688f1de4a6427b9c5ea1cf2b26ca1bd440c544f6e79582bb9d361de1ee86e77acfc958f74d90b7ac8d2abb)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [107, 97] [103, 101] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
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
