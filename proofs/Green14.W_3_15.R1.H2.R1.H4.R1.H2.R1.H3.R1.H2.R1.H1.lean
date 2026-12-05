import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H3.R1.H2.R1.H1`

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

def rootR115 : Nat := 0x1080100000000000000000000000000
def rootB115 : Nat := 0x200000000000000000000000007f040000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val ∈ ([104, 120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([102] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 118
(br 101
(br 117
(br 131
(k 7 11 0xeac11462189344cb2ad04c9269d12f4ccc64a28e1ab921a0ea44ca34cd1c5ccbe4a226b39485c9672d1672928b0dafa343f87f46ea6998952fc3c92a5fa757230d4e244c15988d3247f2fd2f043a44c99dc7c618b92f53e2f5931b51cd42449da8d135989512aa35c8439473b10e28e3e42cbd5a254809334fa757f19)
(br 134
(br 92
(k 6 10 0x2269703c8aa9f28cfa13e794684fa8cbf4ecd43c88f93ea3c4d1a28c4cafc5f93f134ec944d89f89847d364f9e4bf6391311f9a92792afd3a75)
(br 86
(k 6 8 0x214539e493a1c57d46186870f2a3938afa64f9899fc518d34664651c216635f34e2621c7928c4cc4e4e9f12e698acb4cf258cb348c59d0d0e286f928a99898d33e5191454f9e5471f)
(k 7 10 0x9d11f49d4650853657192653abf09d34d3e464d32742451a998facc47d464ad1b147433f813e798dd6451a37399a851c6d2326b1f4d8991060c69989a469f0f2215154c83c916859ca8e4e47c7ca84123398fa8c9389c9e48646cfe1e5398fa7da6bd)))
(br 128
(br 137
(k 5 8 0x9e8599f65a4b521b2a140aab34c894a7c8d16699608755c8b34bc64c755b45)
(k 7 13 0x2fc91a9cb32b250e5e28c51966b3c9592ad2565f89fa75661d44be4a9aa757210a6b2cd5b19286698a1a9d7a27c9b1264d5372f5c8854d51926a246968d09d28a5164a8d2a87124a8d42c856611b454944e52750e8a92a1c92a8b2f56813eb94eccd7e274274c12f67645ace304b92b68a3043eaf66a4864a6513534d664d57a56a15471f))
(br 127
(k 7 11 0x1e494a55210c15384ca543f926875692159c74324f94e55a5997e26d27064cbd5ad38a864a7aad27ab98dc942b4b949a460bf31a7453b04c7a1860a1d2159827b1b4aa429f0996393ead2cda71f061a757e2153d13b21598950f24aa4424c99978c35fa75722653b09350e7e8709f21d8f3d1264e895aa69330cfe2658e31c58d3a9343cbd5b19)
(k 7 11 0x24d232f56c6413ed35e96612e3fcbd5a5fcac8cc7c8e9424f82aa7d72235662145524b1b11f4dc555a1725ea7c10abd4d91ac910a46e4a8aab546594a697259c948cc552213e8ed1446c95820de4947d1254568e12e66854facc3f8c9519664cd290ff314faf5a713)))))
(br 92
(br 99
(k 7 11 0x11f10e4ac8c4d9672b13e5995a1273f48d2b192321d6464d428691a1e4aad1324f936758fc044f91a25e7ba364a12356a349f041cedee992a88fa56f70ad26a93a7cf3233ac3428c935a44fa5649d5b312cc1269f46b063f0517e7b9460aa9f2366a1e44fafcf73a9190994fcb52a4b460c9e0b0b)
(br 81
(k 7 9 0x48d1b41d0b21a83a741fc64a1c3ca7c41cc6454ec949291944c919831f8083ecd60e47cb30872ce9f4ecd616650c998864a6c4dc65f211f96c8c968db318584ee6b1f1638c92d8591b324ff3183a548d88fa4e7d8091b42c92c9d3e1264fa3f272370711f38b055b05)
(br 75
(k 7 10 0x11949c99cd497c7c9da4e49e461549d496364ac30e7695c95ef0d2661358fcec9292f9accd0e0ff310e71f4ac1c98a3e7ba4e1ee8d2dd27328911e43dd664ad0e1e5928d13e27cfe9d92849636f93dc7ba4f1f4ac4c4ac56a564953f1393859cfe49cafadd3f13125809254f94556c7e6649c9b20c49cb789a7c9e893a0ab63705)
(k 7 12 0x13f33c679252551333c6c8da264345fc2cff9f9354959e24c954cc92c4e0e7f0b38c893b3e1a33cb307f67cec8dbfd1392bdc8588d8290b44d3a10567aae36515254d44fc148fc1d0b256498264b32b5587549459e17054fc4ca1849c7e0289855cd6160ea9f1534f87549ab60b2709f9a82753f139287527cad82c6cfe0ad89c9411a7f56c15eec1))))
(br 97
(br 81
(k 7 11 0x232f741464a4e2b4c99d8c991856923191a44887f56be41fd5ac98dc3467a5eb388d92c048e99280880af4ad37860c041947960915215f2ad3f9013257f130c9918cf8d8bf13167c6cc646c80b3d1a404378a11ac711959e9112f37ab63307)
(k 7 11 0x41c2b2cf2fe0f330bf7fa1b2724a4861a8387f89c6c8a88d966ff8c88dc64c9868ad07f56c54b389bdc5685395a7944c5394256c16362b4ab93856c4dee46c4ec4c27636a722a495154163610c85164793e626ad3fb048091b21e1a4cc5bcbe0e15995c6e0a20b5f4bcc92623e9425996f3349e264645b8a12f49114ec98dc34598b764c4dee97))
(br 127
(br 99
(k 7 10 0x2869b2328093b42e6224c44b4e3e4747924af725686990f21e57e4ed2b8294b26443a0a8d23a8a9f58258c4667f431438c9158fb4d2aab0851a64f1192363e4049185a1c95c1446656f74cacc42cd34f9232cd0e22a7cd4d4314b3cc8c536621e6462662ad34d8d348c34e3a858a1cfe327b23315119a1be442d2b7bacd22ad)
(br 105
(br 89
(k 6 10 0x11b131330123a6d0ae35901348c94394256a2c226829bc3e9dc874c9134fa147b91d4047d90a74195259083bd16261dc8710a9ac2ca2c4dee91)
(k 7 11 0x48a3c3e898c2c9cc7cbe091a39313fc4df22267f21d829f26227e2a7c887414b390e3b93f1360aac22b4522a551f31d193314c94212abd23a80a648ea84d22ac0ff2f3dd137ca643a90a44cf792a849f8f64483fc6df29548adc21424c928b1e68a276ae8c92fcc49d91f4c696a9c54608998a9f4fe10b31024def199f9ed22ad))
(k 7 11 0xbd23295acc4557a1fd5a4557f2708b09344e2a7f5691526c915ec6c5e92546449c555a50d2b1f40cb199aa2a44c4c91b4392a4566f711a3f88d1564154e7322a9784f9a60a29c8ea56ab2b4989429f899fe3624636a2c2968741495afd5673256a9882aae867f9383997e49cac2274595a9cb30454fa7f49ab5eec1)))
(br 137
(br 72
(k 7 13 0x23e3fca5264c89335449d33152524ad56d32f8d33d88ca4c1ef29a2a3434e8a8aa652e23450e3ea37cab425c4b9191f2d337a8c3e5a69f4287725cf94a87cbdc28df2d3a292742e2abd1ee1272f1434f27898a3e50ccd1b2553e21b4d2bab3a1b3124a18d0a4a5314952af969adc12599be5a610b214a52d495ee10ea325c5bbdc29e8a92b4e3e4b442e5a4953aa325a2168a92b4d3eb3)
(br 77
(k 7 10 0xfead46c56bdc12ac95b842965013257a3dc2cc7d450f75e9fd5a970454f93fa7d7a23e792464c50d47c7d8a96c4b879266622ac3eaf43ea662a7f56b4c10abd8086f10b1f2627cafd924551912e8a9e4869158fb241fd0a8abe55aa3)
(br 62
(k 7 12 0x9f0792662a7f1153faac8390b8aafcb31665155a07f4faf41930d3de8a8a87982ab64e9707f3dd27a283fc2e2ac11f2858c180845c9c24c2d3e0f7a2a2a61274304fe4921a98915a49e4f956a8c28d7a17a4c8358493ad1592975690b47c514b222a638f9fd56474ad32455932265931f192519454c9bd6628a4c60a28a998aab445692ac9f23a8a4c544c68a8abe4febd0a3428c24eacd3ed3)
(br 105
(k 6 8 0x14e19d423e63a0b27f8092510b31216a14fb04809924c460a630b159509fd3ebd0469651d11a42b269e2153eb3)
(k 7 11 0x15a7f14d5595b2711556bdc0bf95a84ad0b22b66250a3e9f3f81fe0aa14049f12b3fab64e23e3fab5eec117a56847cafcc666ad105af9eeb3468ad29eb38c84faac98842d161a8fab64e97082b04b3808c12cd3e1ee8d08138af5920fea123485093c7cc6304f93fa042850d47eb223e7fa28a722a7f989e47ca2a598c922af9869c55aa3)))))
(br 142
(k 7 11 0x9734cb0c7c9f9664b8b3166ad6392711a7cd2d46166a36993b2652118e519a6871274b9a621d8e51ab6462dc51ab6370d17e2b449a8699b044b98eb3438650b34eb55461224e8a5a1e4a6aacc24443b1d3264ab647011665f8999fd821929521da60914386d5fa6446556950914a8c143ab58e2b44cacc31daa8aa6c4cd5734d6660a1d470b)
(br 77
(k 7 12 0x13b46c69cac6992f568ad15a7922a4555aa38d84ae5ead7bc342f4a5ac6ad69834e3e132d395ab5ef0511556858d398faac8fadc8aab58f0b12b5e96e23f3b4ad5a2b45f92e28d9f1f8086997c51895af5ee8fa5c4ee324c89d2b5931513a558a35eb3c404c99793e28d9e0bf2f56c8e1a2fcb710a94932bd1a68a88f9e52ead828ad2fc9892a4896e56b1c8f95a5fa8e1727)
(k 6 8 0x126ad23eb70b712ebd2b2ad8fc045189f2f8a34b88ac7d564852f1534bbdd6e0939197c24eb24ca5d5b0d11590898a3f213dd7a17d5a23f213dd6f0b))))))))
(br 81
(br 137
(br 106
(br 91
(k 7 12 0x7b41a84950891e52a8089564a6c4a88ea24b387b5c20cba4a4ca1ef313689b20c773d9250c98f9ae3267655d0432d34196c664a9b294c512911ae1168da16809ae51a692120349106a921f1921e9690f8d9ee899d836aa430a2556a5)
(k 7 12 0x234a90969ac53cc61622e81a048b59c40cf6495d7434c536af23e0fe7d8793e49c41c2d5ec10ad32536548c9578349328fa6c57c660214f2923a53aa42167a9dc661e1318ea421d6c996c7c8ea022b6324c992af85acc1ae8b93a3229459c0459a62c94d87bc8533159a5a671d13359c0459a624db2616bf))
(br 146
(br 100
(k 7 12 0x34c9b4c446d6e698b30c659a6d5e9114335c53a3e15ca798a6d7e1f34323b1f0f33123e4f86942b5c41ebeb904bc7ebe50e529da456e95081215ae30c8fa1e4fb5ce221442abd0d10ab34d87969ab45f8af0c6578815fd0d0d47d3621aaf69a7447c9f104876b89490f31a9d861124ba0f2920e995b88b0a7349232d28a7cb4d668d)
(br 107
(k 7 11 0x14a4fa1f1904c9ad3a4b63e87a343e50a4c8998f83da753ed307cab4a53f88c8fead13aa787b0c598f9428b3166854c838c1c558e2f94a9190e2f9116214d615cfe9952adc4c9070b7a5a4ef94a83fa64f94654a232a54eafc3c88724c9f388b70bfa1a1e710e24b4ca1e8da7f52893a968dadd2a4ec4f9264c9c4194722e93257cc3289fd3ab9)
(br 86
(k 6 9 0x8d194a50653fabc988249ac4da8652286a58c898871869fcaf7cb0c4893e2349b7c89127621666a58cacc1e49d358a0c351f388a51565d3f936b9)
(br 135
(k 7 10 0xaf2944e8a4aa2a09c49555ae40fe890feb93591950d4e20aa54db0c296925c852d2460d0d0d3885129452aac9990adc2dd194897216e99116a8c154a4149914a48a344c92222572b7a584ec7caf9ac2451a4c8995050552d6d3621c9915346ca5d6b3)
(br 142
(k 6 9 0x52ae4598b33045fa542cea29d94859adc4a8bf52a6d73032865851f999618d8954c46992a2dc34d3eb3468d34ed86962cc57cd3b0a968af9)
(k 7 10 0x2ccbf16eaf1f21bc7f2bd6e5f85bafcaf59a94558b35bae43788929d5e30cab5c83dd0d6e34c69abd66910912956e2957e23e950c29d23e655c8d3099add4a4cc91469ac6991aeb59882a9452b044eae42956e49e3e86afc5293a20aa5234d628ad375ace8e9f))))))
(br 66
(br 91
(br 72
(k 5 9 0x2cc5092a599063b9ec2be9a968995366282c2c7b86357a6c43d4e2248321e773d90f47d371b)
(k 7 12 0x7ba370d0615e94a50abc2243b9854a9f1421152135894a9d861414f5f359133454d890c34b3349194849da5f0d52c3c224d62249721e8facd36485274cc1ae9a86cbc3586b26cb54b0109ba288f96659cd72d29b211671534897a3eaba6e62c90992965e414f64bc4f97e57d351641d3334d5723286a430f9d90f1330d41636d7))
(br 141
(k 6 10 0x35caf1064f86b318ad20cfe14435a62c94d88aa1af969af425298a2af707f7cc355a6487cc361e4150f20a879fdaec3)
(k 7 12 0x4a5193e43d94d5288cc3df2c30af43e325489d7cacc16729a28af98b248c8eb3f8834d87ca44ad698d3103bfab43f93653c3c828a934e1ad76190d40475a2e86b5d7e152698579ad374525a8a9a457a453164cbc57898c2c8aa1f195e8949bc1174594a5a8d2a42bd0f9d9d7190a5abe6227e5b0b598649bcaf43d862163ea629f23301262c91528cb5d7f07)))
(br 82
(br 96
(k 6 9 0x12d1174190f3bc747c90fa48af9687cd8485953410bf99a5f598e9f443c87d243ebe62a07f4c87f2dd730196855ae4f9216998e9ac264b98e95a17a8ba0a20e16694fcc45b93e1f3432dcee27d7f1f)
(br 151
(k 7 11 0x5faa4569aed30ee184f63888935adc698a96187103d3588b6ba248da1e775b8eb5f90c2b4fe699721726b1dd864346b5b88bc75015f9bc549a65f91b5bc7c7c93b21d17389328786b29a7d47ca6a8b0d808c32e55a9b)
(br 141
(k 6 9 0xef1f1fc8793e3fb5c8c8fe15a7f5789f69af41de3a3dd0d56a1e25b0543daec30b3a8e8306b44b5d5e18471414359af4d4f86bccd218790f27c86b5e3eb7)
(br 131
(k 6 10 0x116a9153498aa333304f912bf8589f4587f2dd0b57cc45b9661261f616bf216b306ba5a16b74f85e913492a41f5528cd345997e5b9c42cd5e5fa660216ebf13b5f8ff610fe5fd2daf2d)
(k 7 11 0x13349d3124448666216891ae5a98a7c53e5a99c045f896a4e8957886d2cfed71214752d448951528d0d796a24419221af2d44926c21a6ab122bd4ec35cb44b6930538898a428087b6ba2457a469a2246d10f418da6b0e21fcdaab2c70b4c84ee1e9b21e6f0ce7bbe41c4ce7bae55b43)))))
(br 74
(br 131
(k 7 10 0x96afc4cc3ecb57e2872d57c2c5faa435e52292d78a89f2bc9135e5ab707d16ed78a8859f45796e91404c915e5fb5e5a27c85abc859ae64afe634b1194565e0fabf2de520c95c923432165f9f65a2449f264c92b6626f)
(br 141
(k 6 11 0x7ca7c6ba6454aad052628a929759517caf4475124187ca0a9f43d1d5c92f57c3ca3ea1c3d362bd0f26c7729c1ecee53c7d224c5156badc29c35ae44563e9b5b9aec9)
(k 7 9 0x5eabc6b9ec6bbe45597aeb08fa465a2465243caf8e8648c94d9aebf2be6235c9126c4749194dd5f2b71526992d123155b9171a66b15e8b2627c90f8acec34d7a2f454b257eeb378b735c8abacd38f8bf202568af48af48ea021ae1eb70d64ea5a8ab25372f)))
(br 130
(k 7 13 0xd726220f294c522b71314b60eb310643d86c1107879ae234a942d6627cd75f842e5b0746c4b6026bcec93c3d727d0fa2cd4316729182a12e494a643f9f61e41c94972991f6021ac839f53e4c498a0f5920e59a62b90a1c6cd32bc9a1c49b3eca522bd20e609661f4912e84f9c47f34c924c50730c57b04579073e93161d24f221a3eb0d5225d0723ec12169dcc572ad)
(br 138
(br 86
(k 7 11 0x871294c60e193318d864a6e5e811493268a8e8c921c9f989e4619669110f26e52534c32ce325492726c2e9fdf27d064d148c897b4d9331030b265e9b40822d5e4bd314d90ec9262c33c84dca43f936f92924be9b192a4fa351663e5191167f34d8612645b5d0b34d9265)
(k 7 9 0x1ae2ad524cafc25ed3b08d7a687bc3d52c31568e8a987b0435d861928ca444ca167d8383eafe5e30c879f5829d0d25790b34c7f3e88cc1c435372f0fe7d8789d1f53e525450af26d33316491942c97a6d2d13685bac43c9929af993a168c9f522bd))
(k 6 9 0x2f45092246d84619725ed345e97e2360e22d6e990a5a3e59a361e4f88d80b046197a5c9310d33d9d72f648af304d347c83a2c699ef3b52e52ad))))))))
(br 131
(br 117
(br 154
(k 7 12 0xbf30c8790680b0427d0135d26b92166087d27d7e404318e253c3d8645c9330d7220cbf2e42fcb931c95929d0a76189cc94834058221e6499492915668d13a5f90f618bf2bd92850d74984fc2d5645485a7d7e22abf64a544e4c98b8a1cb5458f89f4e4c98d8a4a5347262c98a8b325446d29a38ae565758f94e711fe1ebd)
(br 140
(k 6 8 0xd71328fa544e46bcb63ea50859ca3ea18af43ca4a728ac7e76b328623c489bc5710a379ae7624c529ac87a165ec32864565e40442b5e760b199e3e42a9672bf)
(k 7 11 0x42a3f0d1418fcb44aca49d915496a646c41cec64d4cbf3791517264c96963050d4c435cc98fcb44a90b29a19fc495824a44a4c997c95864c48bcb442ca4a5c95668d0bf3243257e61cbe2a2548594aa410a52c351b9c8265665f8af64c566209f4aae427cc98a8a58facc3262a1ae2eaf10a3252a4049f528c98aafe5b0b)))
(br 97
(br 141
(k 6 9 0x1928f2bd0f33c5ccc42b4e233c679bd4a0ba38a44ad828479c496a629ca9d0a0714799e9117253c3c23c46a9cc6c99ad644693538935414b94961e494414ce2a61a9a9c59ed7)
(k 7 11 0x6b8714799e35d7f3306b35c4151a389168f33c809920c7156bafe675b03097a46cd4389aecf202495156bafc4788f35c3e66ab1018c88f2fc3886f4688f202af14a215aebf8c9ac465258084f6bb3eae193352332f33c13a6b22dae64afe664960633d0319e1c51e8b192415353890513b35809ae1f3b))
(br 107
(k 6 11 0x19e33d1a54d2c4c55a4141ed22388b69fcaf418c992a144489f2736d3889f4189992a941fe3e4d61e1ac7f5790523f294fa556e2dc878fe8fa953516e4e8ff2516e9ac15731b)
(br 92
(k 6 8 0x13529454d2c96a4b0323e8ca5a5684accd4b98898c7c98ccd2d82c2c3f93e58d6e2555e21e8f1054955a7f1054d50d87adc9a883858ad3fabe771b)
(k 7 11 0xcf1823f96f0319e3f98227d6f1b0bf4a88546d070b11b38a168c91b1c5196791f43c23c6b80906cf6088f90d87c6c87c0d6e45c92c0c96a07015f85f99e8311967c044063e2a59e87a2c4691f33e3223f0185a75673b0a7a593b8c94b4ec94d0c9493b92ade0619f19034af506649fca38d6b70c615a42b24fe5bcc63640440b25194544aa0241cb41177f41c6c5648bc1506256360d69515aa7a5cc616af)))))
(br 143
(br 117
(br 128
(k 6 9 0xd35d54514ac117e5e8992fcbd4292158d2d22cc152ce44d9826b91917b355fcbc294c9235664864e324b99a84cacc56b25a725)
(k 7 13 0x1390955f8c98da4b1524a1414f5369ac6d7a26b191434d557255c91d24f2514f3560845983394944953a235834359c3c5994e5c8a2af4459a65144294ad35e9c45ea9c52ae6720a5216b27129c277395054ab98d93534c5291d4eafc5053ab992c343b966304b90a72e6aa650e253a145997e25a1bc8f69acc96afcc138972a59c85e9c49529c3bae63610f53acdab0b))
(br 133
(k 7 10 0x58c6ace51b05ba451260c9c4e4ca48d2a1ec22522954044e982a76ac7431e5a9d85b983310958ecb5aa1c45ba56362cc772fd0d2ea96d2490a1a4364e8e9c421a9993c0672a513587a5a2625989d9a99413a6b2b62e86a967221a96a94c12aa9acc636b9)
(br 141
(k 6 12 0x3e52a3e482b3ce2bd21a7cadc09a9292a915b95a24b0d64a629b10d0ee55be64e16e910e2ad9da9427725276a5868b715b3b82ae414b0d09952c156e4d49292f4ed4152c345b92e52c1572d7)
(k 7 10 0x24b0d297010c1a1c3c98bdc919254ed6680939193259382ce4a938b32b6770511d2b6862775b9c93992c354a20a52ab429482a029992acc49602c9038ab4c997a72bd4d88acbd4312e3dc9445d3b40672404529330592acc529569d8b38093116691112a582addaed3))))
(br 107
(br 141
(k 7 11 0x45d5b1d14a4a59ec322e9a8feb92dc5c94a75935494a567c6429573050a533ca78c84db3cd229d1229c53c3c7f071528a742b3d5222aa928e38a4a112af43c829332fada956e13b354544c55b256489d495050fe5b87fa5a95730d)
(br 145
(k 6 11 0xd30af92c5d1902953ab330ce230cb3468c319eb34dc3c5c887a946993a57852d2d9e87c9426d5e87b556612f43d3b2521e92a9a67a95870115b29da627464aa28d18664a6c06ba5a748d64b4e4b0d)
(k 7 11 0x5fc944957e5cc04929255cc34495f224b4b27d664bd191a633c35abea6ad92734e9725172296b992c35d71720233c9d22e4a1ac7f0cf80a2e760a98f631a15362a71756c94235354049dc667210e53c668656c4d91b4b13a53d0e4ab321a4d63213aa5264ab92ae5d70f)))
(br 95
(br 133
(k 6 9 0x93a9493ae420d0a20d4b39098bdd4a475aa3acd52760e26720e860e26713a7ba0e9ea59cc64528af3acb906b939554369ea59c859abc8e93993a95ab01)
(k 7 13 0x46602294528f92e53b2586bac26c5c93b0fe4dc5d4b39418991669b075d44da951822ac9b33a941c4b92bceba18ad9be4e30ca54da763a13675a5426e62851865c9362871d75a759213992a5e4bd255353993a0cc90eb26e4a52c761a14b1d052db6423546ad463b3b07599f518ea1b2f152294b34dc5c1aa8bd6d1e194853548ea7692a94d63accf86c9e0303))
(br 89
(br 146
(k 7 10 0x53c769629eaf9dc5c9d93b52e2e1a69f0d653abe1a294af33cb38cfa5c760211a9ac744e857d14d64759e9b879317bc8c2763a33e7615c8b2442755f9da951a5b88f2bc1eeb70f11e5161eb385699351a7c8c2751e1936d57ced37031512973534c69be5038b85b6a69b46431aa73511a4d54129d0e18d474cd0e1eeb)
(br 128
(k 6 9 0x15ed59dc851d2424855e485d627657b563b0b0af33d4a1578cabdaa09957936d58ec8c50da68e89d2bccf9dc5c11957b5491d0e7614b214a5d70f)
(k 7 11 0x246f713b9c93b4d6870f0f7474eb4ec9a90a4743790a832e54b4f9c85e8f72b54a8f10a52abc2766a4283395e4ec754b0fa194f23b0f21e26a9da7bac0729da7abc4750f75a9dab0b12123a465d70f0a58e91da7c2c4d457a14a5859d7179c89ca4214b51274af8ec2c13252c752175c3c2bda71748e870d)))
(br 83
(br 161
(k 7 10 0xbd2b4c910b2369b5b9831d10d4c6364c49b8182b57a64cc616af24a07b8ca6265416164c636b912512f69c364657ccf416364949199e8ca4b1b87b0c868c32f4cf8da06264bd8593548428b234288daf66b0d13561c644c846922c367c961eeb)
(k 7 11 0x33e629b13140d3669abc8da06c321eeb05eabe1687c6443ccf4d8215371b42cd35788daf5d60cfa39354c6bf1b13510b590cb1d8dcbd870d0186d335c0449426d4b92b25a70d91864b0c86aa4868c392a6e0643492c05172324e52561c3dd61833523a75ce46acc6174f))
(br 77
(br 167
(k 7 9 0x10f0b94961a31e032324a4960215e6b8b90d45d3b7bb4c8092587bac529390a55cc961e4e50115a4e89d19d4b256189135421602bd1254c50a07b35c95aac957c0c215924c5194e57a6a827319879dd6f0b)
(k 7 11 0x18e3ad5f0b14a8598675c3c2e4c32b60a15a8f2dc48932649d63dabe062371d236a548ccf30c6499eeb87c949ca3a14abd879921870f2b467c14618c38ea1e56a94e210f5b99e8516ea5418478f79789d1329c9b47787a95720f74490f8dadc49df2c313a0fe6d2754ab913ac992c3415f0334cc3448b742cc3528c32be461922157aaf758bd30d9f01))
(k 7 10 0xc32e6370518618c9aaadd70f0294d73b63c0c18ec33e461bae1e10aa514ab913b2e54ac785c640f99ca957a43c529931b618af0693e54abd31d062948790f1131b9c9f2c3186c99289d13b254141c6363798ea55cc345c95e61860b3cd321ec39d903558152a560c74415356098eb91125291d60abe162ac3290b43d4ac115ec926a529252964e87b0dd701)))))))))
(br 105
(br 96
(br 137
(br 79
(k 6 10 0x1478d9dcb31426287b3b966690658a9669888913134a158a14c7b1666792862aac62c2c1d4859ea9c558c5214f6b3aba1c3160a45525a4841b155247525315f2a525a14f57a294a284a3ace4aeb)
(k 7 12 0xb312b2af0b2af3343aac35a661aeae972aea72dc53d332665f1ad2e5b895b0c3e496a553cbc8e8a5568ab2dca780c7c4056e2668b17ba2a666b4b83ea5c2ca1c2368b012b5662ac92a8b1d09914394aa43aaae8b010aba2986ad3bbfc529152b44bd0635a56a54b8a1106a55b9671125f132264e6449648e95a80c7d5626480a1c1653a44b0cb4a954e7f))
(k 7 12 0x29cb343c5c2962af718629459a1e3b031ee59bfc52c1423c1332375a9cf242c1d543538a1a4a8d59c750e82c0429e2e4960214f2581a1622e20ca781a16871272a4a2be62af7106538834c92720d530552829cda63c0c0fea723e3705618a70ad4794e59c05d72b038a4a8f29e0a0aba2ce4272a52b4d72f3dc38a4a80c15fe0f30b1565647753c05d71f))
(br 91
(br 107
(br 137
(k 7 12 0x2cd4d236254891cd561b49147cf647c29485a686792ccd1628a9912198a2a95116a53583da2aad22a448f6a11129913e53516a53fbfc4593e1e498a252a29a7f529312cc3fa953229a8b1ecb348c143f922282a6a254a234916493b1172f54c3452d2a2bd4b4c94d4a4f651c4f8ff5f5344c94b2f4586b117332bd56f9)
(k 7 13 0x3cc952f0a93cced01131294b392a764fca5122b3a1c149d8ab0f92cca54592155ccc4c94a4ad2e3a277258a8488ae3fcee3225e8b0f29caad43115294ff3b262294a98ad2e3eff10a3c879ad885296328f9219289f2f28919325091484f64f9153fc7d2a07f3c922ad22aa912f35a961a2643d9129110d44a960b1b))
(br 137
(br 72
(k 7 10 0x12c7b0fe8faad270a13d85955c0c3da169f29a3d96756d478d8ada8f1b28e7b8192f45a0c4fa165591f4bd1622d1aa709936845a551224a4ac6df210444a54f6770f61edfe2143da7c4854a8290affa6833a5a5d1293dbde4ab3)
(k 7 10 0x59aa41fcee50d313590b224ab9ad669923aa113e405322cd524754220c3a9ec8b1ad2a6909722d525688d20c9721542c31122b4855092a4847f42d0628aad26442d5aa10fe406429535abc3592f2bc459fd061d41fd337c952ab2663a2674f3dc995690520a5394741c6c22c892a6424b4a9248a73fd353ea5))
(br 143
(k 7 9 0x12f2544a84aa260a236972251f2720a46e6246e2a42d1b1ee25d2a692622552e9147880a64a11a4d624b21266a1c14f759bfc858672b51d7f83a8fe474d6ff4a8ff4edee2448da7c4c525b4a4e992a60aa5)
(k 7 13 0xa51f28cbfc5284965eaf3fcf6244a555c0c5295e82852abe1a0f93252a2960b257fc6c7f8c3142af263033fe5e24227b0d40e3685abc92a869887b42d42ff3c90b2943e63685abc3fa6685bfd2a22c8acec29643032062bd211e61b1b12b0b47cdc989f240d1b091a7c2d1d5283ca0b1b61a9c20b0b216f7529210d71920a7bc95feb3))))
(br 86
(br 151
(br 99
(k 6 9 0x1fea53ac8315e464995298675a3c9da564643884ac55931f7f83d94b258188acaca2838a662b1f829251d40f34549ceac90f21d5928d2961a9b)
(br 97
(k 6 10 0x23c9b8c91b24c9b22daeff1312965703136489153f919324d60fe9b29a3aa9def0d1ae95c14418913585f1bc7f458959fd3646d034ad4f13)
(br 100
(k 6 10 0x21b1305b3c8811d5162569dd152e1d47b2268b7fb5c29e0612e3d926d70eaa7868a29ac5b2067b89abc2260d74592a5d230b63fcc6061ac8a9e41d6460f3458a96c1e6627f86a6c4753626e3eeb)
(k 7 9 0x910796b92948a5c3c92948a6ceb24e989fe2bc5149248b5e1a23eff35d3182a4c136f78ca943fceb8f8a51328c9f4911163d9d76389886907370913ad0635c4d5e25d1513744e525920a2bc959fe2a99131454fe22f2748c6536bd))))
(br 141
(k 7 12 0x64b5ceb10a35d2eff0c92654e6babc15e1fdae488ab75c358a262c992a2a790ff8c8ff3ac4b936d764a544ed417f88a9fc9b206af2e8629fd334f8c52a45793e4bb261b131ae488914b94a123295e8a94a58705)
(br 161
(k 7 15 0xc32bc44cf74d8955796c254f74db1c6b824a94c0c8fc5d8a9112517a64cc6067f4d8f744c3bbfd3f6192548d172073d4148b89181c4d5e2067ba3e9b30c81abc8fbfd8e7b14e31d3244c30d4e4d98ef78ca947f95e28a3fd2277046aa68a6f10648cd60d7453dabe261231324a31e32ff7b846aa444e625a64a94a460ab30ab2563225452cf23252b1d1564952b1f80818f1f5597a79868af43626eb)
(br 146
(br 100
(k 6 10 0x2bc91a629b28298b5ceb1ff3d2063adfe950a22bc9b8b89f2bc99a5ca61160ea794dd15333389726eae4cc33d5c5b3d9d713)
(br 89
(k 5 7 0x2149d0e220a7b48aac4882a923292ca3422ef78ca9440e2627e91829133fdee99)
(k 7 11 0x4d91952bdc2963211a489ee531307fb5c89bad567920a4b9325595e3fc9f2ac4aa65d61fc912543f9fe8f9e42c9310eb2323eeb3ca7c9887ba0b292c8819ff393ca34aa91e9887b3ae3e994d9034144ed1e4dbdd4ac720a14f949232ca6ca77b87fc64ab8f72989811e75234ce8097c82a7a469ec62899bfdae9891e513acf2c3)))
(k 6 9 0x4350b28a750af85b1486a16249928510d759014c6ca23f0112e234bd75c368a23f0111749d5e6b8ab23f4b75c358a7916353c4898e12263ace16ff8c82f6769b30c9388329e2e9da961af7)))))
(br 76
(br 89
(k 7 11 0x40c8fbfc80a061548fc85fe6b0854062e4c53b0aa36c76061b4857fa1c99a067f8671eca39af432784f50aaf157a1bfcd71304ea7e261ac8327dfef71335a4aa368b4b5d0b0509f899fe4adef15133438ff82848bfdeec7)
(k 7 8 0x1fe4bd2129e07251039789b29e4b132568f91e1fe82c7d3613e7f9058fa6d5620a414ea4c52b2503a9370392a3d5ec710620e26106a54d81ad93135791314a9b0c989abc3fc8fbad2a82898be43ec550589a7e36bd))
(br 141
(br 71
(k 7 12 0x13a3ac34529924f8c927652b5d5e35c1a4794692685bad4e14b394ac9f24a496421e61ad7558a93fcaf09f8fa56a50895588952b5e0ac5052cbc64d7d033fe42156ff40cf215e89256a582b0c24ea53887cb0c40cf67cabca59b847e7693a94af0a58fbfd2abd)
(k 7 9 0x1d61ae35c95231313e27cc909164c4cd75789f44ceb22e4fb5d4ec51ae35cac9af05529135784be1b134154ec313626e64a6c3ad063ac9164c4d5e3fceb20c7ca0a9b094d9e0a1e61a314a0c34868fb157cc4d3ebd))
(k 7 12 0x45bfd0320721113051ae75825f1d2034f81caceb61a9c40cea3fd034154a3fc9594a4dc0c7594b1f62aac192eb2cf437f8630b64d90d404c3325d7674f497a7ac7919211219bb0c52b1e06af10140c404c99da66ff908a514aff7b8912960ab3))))))
(br 117
(br 96
(br 137
(k 7 11 0x355253142254e475012c9fc568a1be63a80c7c94877149a198a8992c3c9895741cea43c8d11f7cc9e4a2a5276aa7c1123b9012b50f4318a678f92911a297295050f258789290b5725292c1d0b4facc4fa4a2854a28499226861ab2d858508fa1d5aa42ca5522aca5052be64aad2530f4058aaf09f94a5a29e990ea9fa28a12749923e9f9283bc7450947a1c954a225012958abf)
(br 95
(k 7 11 0x7ca942ad3b352a49294395c9c2aa9d2964e07b529354f8c5495573318ab38fc042a6022764a1ac9c9c495aa54b0305ccd543558ab27ce618b0159855ccc4ed4c4ccc6275573514ac592c1c8f841a949cc7e022963b0b)
(br 151
(k 6 10 0x404808d620680a3d5a093479070154b1c47a060fe678a51fd1f2b8784ad0f5494a8314a8f8089ac960ec320243ca1a1f014791726a62c960eaf)
(br 67
(br 131
(k 5 8 0x13511f5995e2cd3f2d141558c54d567250b34d63e1671f9688d13e509a49913ea93165359)
(k 7 12 0x26e29e87032962ac4cacc15485475459ca92a7a1c3c1aab37f8cf2cca7818b333c92935679414a460559428ab359ea9e1f2b092aaca711ab37f8ab05594ec59ca4a47525a1ace1e2aca1a9c14ed58eace171f1594794e19e8f2aea795966294752652915a52d66860a791a4b431664953d3143159f3553cae1e294af50c4b51da1a9cb38581ce86a731c0f3592987756686ab135859526294b46ace3f01))
(k 7 10 0xb329c5093e578715389f13e8d59c3c5794e43d6701085538b38fc2c4794e286ab85850d4e55c7ca4c961e1865493e579568f10b3a90aa780833d3e50d571f12d11b2555c1ca290b428a1c05079aa4a62a9e9679)))))
(br 106
(br 89
(br 137
(k 6 9 0x1434f54187a1c839bc8b12b37a3e4653e5054387a74a18abca61e25b19838a3a973148464cb616af)
(k 7 10 0x40c8fc2c46842c655f0f1438ca062b49cc7e1614e15ea7a1c661e15e54ca457953198390b20e21f1d8faa44b52583abe962a51905554c0c2b5398c82aaa63b0b15e1432aa9d530f9ea1c47efe1069da1895a3c57d0d4e132af2764a14c549165793a8f7f847a3543314a909da1c96060a7a1c3c325524ec7e1721))
(br 99
(k 6 9 0x2bd19136272838c841c65532b13654c7c5491d4d8a1a3d5a12721136ad03cab47524686ab8fc2c1544d91e7956847b14489433ca6d5e0794784191e7990aa65703)
(k 7 11 0x488ff4e9434795350ca1c0d366b89aa1697a4c97a0e0e14b98a5a6b20c6ba3a41aa494a4a1ae5e54e8622f3150e169b89abc43d9e4652922643a0c94a2c4651f123433992b46516cf5390341c43e324a60e2530f21ed789aa556045b5c91a86838788f26e072515a27f3d418a7878a727e837fc6454cc64a6064a49792d27070c996864c95294b60e4b448ca6060a52468321464515172987c4d5ec5)))
(br 131
(br 95
(br 84
(k 7 9 0x1414549bc64458e63f9133d94542ca42bb13948aaa64c38c945132419ae44d334f9f62b69089398a3aacfe4f8c30ea9f4587f0ea4aa2d3228a8b294c91334a53f39a7c95992c342d4c0753dcae1a27e32b9)
(k 7 10 0x8687122a5297299a89fc619924a4c942839565293888330d733509f3262a564c92e65b0b0e24c8266ab331322cec73f4f842d644c9548f91e5350a4ca9447ae6024cc41a9441aac2aa65af19092b253a24b030d74cc4d3550cfe253132529c993256284199315858952944c88e9fc0452932d702ccc2a9a154a54cb34cce632af))
(br 87
(k 7 12 0x25a3164b0318c5c98a9325a214c59485398685202c58c859c542ce1662cb42cd8b25a5a1c8588324a96a6a935c9031ae9362a544557a5c849906ad1264c92ab94d5433f854d87155484988535b0e322067b08610e64c94d6c311721c969362cbc133255c9295488524ab98c815a32533538acc4309925ccb61614792a24649ae5d0c992ab44b47b6492949a158b13)
(br 97
(k 6 9 0x692a4244ad9fc649aa32216530f08f929421166f2154a232855681c4ad2150e21c932ec64418ad3bc55532f)
(br 89
(k 7 13 0x2b438a348521e31487c66c64ed0f26a552648cab4468ce2aa167e294553151642d1911f38b165a910649c58a42856cfe3245d2b21e9fc7e1aa921e3148db190d4c5354967e24a9f0e26291b1f9688fc351554d2c5492d2a59219c8ca172d232972325465a9491992a753e28f25292a38a9a29454c94542ca61f13)
(k 6 9 0x1131528ca6a4b5254d52a2bf2d0994ec951989ae496a4a4d5254892d4962647c3dcd4a908f9aa16914a891286870b99aa529525a94c4d7a25456c4c0e2d74050e4a52a0e32989aa58aab)))))
(br 86
(br 137
(k 7 11 0x10f23e87b14275728da7c262917c8154e23cc9443c7f92a457246ca0a4a7962aac4c8439c499214ce4891621f194e8672a42664a9da1acc8e8bd254a531486d16464350398915314319270d0c586cc6364640b2754f93213281598b34c54364a6c7c83a8f69b24d92c5928b946445592a9021d16c924d0ac5051629321f3155e898a15450f635c951524ac564a6e5eaf)
(br 151
(k 7 13 0x2751543c1197fa028ba4d0321e81d0d1e26487a068bb243fd2719405362330f6babc419371371f8a8832868a89921e329b7f891cac4dd0c439331926626e871f8086b0f64d89b95c7606c720240d0f46463c051e31c4e90a63a3e56c3)
(br 74
(k 6 11 0x11f35c23331275565780f65515641dd60226c837f8a9326071d07f2bc8f859ff1963d0c43dae2869b57891c3d9223d2347ca1bfc3f8d647c0d8f25)
(br 158
(k 7 10 0xb33895e5524685a32850599873f186555495f4310f4650a234712ac948da1e47c4291b2559845a1447d0c465437fa07256391d0c519285a1c8c6290b1b0c9428553ac955e6b0af0c3939d4578479d58f43a28af2328fa86c70a78cb0d0a1563fd871915e639570d628b932430e323253643d0362abc4791f7f88f81b1e4a79)
(br 67
(k 7 10 0x59c7cce851e42ce1662a4453abc47d458091f1f27140491a9e1a47cff42c71404a78ed0c43d3f618c55987f28659c7d8e30d3a2cd5f2510b21b179b82456661c365624c216919ba02b38f9010c77fa161e6031d15e429863fd8e0f25d62c642ce324ae1e31e4e202c707148952b38fc368759)
(k 6 9 0xaf29c5798e23ec73a891a3ec742a6c18cab4db141fc7c8eb1f6391d0ef1f5591d5791d53d0c4f8c94d9566183fa3e9b638c5246173398ba6d5f25))))))
(br 141
(br 66
(k 6 10 0xcf06bc349ec3d9ea710d53af429c9b1929317a64a0e6e0a643cc931a6c5e99283a1925435ae1f29b262a1952c91f2498f964b1626af10d1532b419432951e1534743c7f92527b2b879e54ec3)
(k 7 10 0x4949519e33d4e1aea95586314a558ab9aa0c45e6e9357b145495e3fcaf928ea2bccf979310935599f1919e50d57350ab878a1aadff254aae45290fa1895a74a1abcba06293d534eaa795bfc95c3cf2c30cf24b132557229c9b5e84aa6cd7192454c94d9255cc4d5e99))
(br 76
(br 151
(k 7 9 0x26d72cf02067f2aa553620d03106155370154b1c8c89b52893972834e88e98c8340c90a3a20e8e2ac0552bf2862fcb989913548d703e9ee26bf8c83260687c944e5fe87c650110f4057a0ae54cd6356481ae8a755cc4d36af)
(k 7 12 0x8fa1e9b35c6ba87212868fa5513232484a1c4c21f5350e4250e26850ffa1a5536af11e3fd365789f2ac155ae9713e9d1473f936af89ae41ff1928f439089d26d1925a4e95f4389acc23ea3d0e1a4cd1f50cb37f9270ae9b1fe0654c1ae334340c50e8f135791346423d0635d5727166319032a2ff2ad0d3abf))
(k 7 10 0x22e81b3c67a444892b4e85349f2152b0c488792558aab18e234cf29461a765e13acf2ac81b1d2ab913a2949e294a6a450eb324631606a1821495a1c3e7a2073b21f439083159323246931fe87b0c43d8b0397abc40425a7703528c34bd3b50c9b93662c0d5e14a59987012860c7431f25cb0e4f0d13e25743173332cd4a4cc458b931c9d86ff127618f952c0d3abf)))))))
(br 97
(br 96
(br 137
(br 135
(k 6 8 0x1252a4529254e9ac529270fea9a28b0a92a98a9f45392e4953a11234a344f60a8aaa50ea10a58ea0a2a7695264b430abca68a11329828abaa62a2dc4ba364ab3)
(k 7 11 0x20ea92dc4b91d54c0c92bdc4051693a36414592568581cbc2a4b7818ad7b899aa4b745859d5d451423b967334bbfc52850adc2cd16a9a28528ea4f697012dabc8a8a9828b910c5493a59238a70a9274b2295f31d0faa18d6ad296153452cc06f6415014487720c9286b1f65298ab5ee7f))
(br 131
(k 7 10 0xab29c9d80cd44ac23cce6b291164ed5e16f258189716e9aa2e6602a516cf29e8b2b2528acee1f2f15e95867aa45ba6b259989986daccacad8d88723c9722c94cec14f599ac6c5666a4d545468a754cae1f05)
(k 7 13 0x53966f71298e91b7bbfc7b8b38ec0c528b956c1446cab1568fa18ab11b4b1574359c3c2ccc714e59aa6462ac52e46a704e9ae4692ace1f0112f14f1b7f95516693c96068a8479154d54e7908f29e5e166a129e7a6b1454d6b250d6619d1e2aca1358fe2859e53a1e1e1334794e564a7172aca3cff1b14a5094f2251e50d661fd4e1fcb32b2a754c3e0b2b)))
(br 131
(br 87
(k 7 10 0x43c62a1e8b2525b845cbd8b0317e49519a3856d148cd5c8c90162a44828c54665f0f358c521442cbd9f3b06b5683c95294ab44a5254b58a918188ccbc5b98a1ac8b5686b22d0b2918b2587c4c6485d568830ea9329d224961e15294ab50f19e53a460b1b)
(br 75
(k 7 10 0x4ac92c0c42ccc5e91695a770f256214234e242c3e662e4a997a1c5ec89978315932da78a0a26361525b90b2f0b322d6e3152b42bfe6646459adc8c9c48ca14a38b34696e324891e58b2587c4c14e38b16561172f4ec1e54f2b8785bbfc5464a8f43c92cd45ba16662dca90da99cac1c44f9f88329c5b98a897f91e9135c948a9a083894f599ac3e3705)
(br 84
(k 7 11 0x21c236666794f2b2524ce6a33ca79794506b158982bcec2b99e53cae0a7b038ccd0eab03d95b45256854397e0ce62c4e5a17f2b4be1b031154a5fe878831fe5399e910ad4ad266714f0f82c6c43491958bf4b495c360606f89a46360e2418bf050778a87782bfc2f86ba037b3bcbca9afc35d0a38b3e664bd13415470ad21626571052f9054282fcbd0538b3e1e8b)
(k 6 9 0x872fc2fe6a0b32f33c42afe33331194546bc95ff1b0919792589c0c8c9334ae6a22c4593595d6422e333b9785264a8d0854394e2acce2a2a4ccd4745c66270f))))
(br 91
(br 137
(k 7 11 0x8182450a3a94b4d7b9ec44a0a2451d35d0d8a84761a7735c8352c6c0ff2f21e8314d3aafe1a1124295b15295ae295668b236458afa3a64c6cbe122793dd361ee9b22d669702434742a84f6142b38a1244a50eea71b15a6294a8b41842ab44850f42a8445a94d6af)
(k 6 10 0xc726e6ba2cf71666bc3c465012334335e1f3b052ace425f8bf53422d7f2f8689dabc8b26ca720a7baccbf92c0c20aafa190308357c35059b890c35af1b))
(br 86
(br 99
(k 7 10 0x6b3c9ef2521e495ef3b25f2321a9784be1a9b8189b7bcdc3de3221e819ac46936f792acc2cca58786b8688f2cc35d2e4a2cd3f8288ca3c29515358fe9b97cac2cc9b465fe0f21ecea8f26c599f26b87919435ef43)
(br 87
(k 7 10 0x3dc22dee82c6c818794163643d1ba1a3c4f4f6a58549ee06565312450524a989e636a72060ff8cbde46b31220ea3ca9cb3a5881b152718a274a53fcec24d8a252b3a1d2cd652c4194f7b0916294543d52b309162953033d87b14a4190f2fcbd1621abd9ecf924e8ca947c94a3da9c2c8f78c91554887a2c936297e3713)
(br 84
(k 6 9 0x4fcf659c3c8689fa1e7b8cbdca29ee8c88b21b0389a7e46422e1b4d9190d09b8781fec30f45c4c87cae2b2f10d4288c87f869ed8a44d2b8287bcdd2b091509ae86c4e2b1b)
(k 7 11 0xf92068d8d79383594e9b878d750c929aef911b6bc54ff4b21e86a8643e321368cc96464ad0d4662b2f24e3e48c937158da06252851190ce3dca567251223e8d79393715878b909b1ad0d24ed750e4af912b46dae86c54ff1321a29cb3091259729b09b7cc9e4a22c45c4c1ee36a7048cdd169b2ce32f7))))
(br 141
(br 71
(k 6 10 0x10f8c83fcd61ab92bc50d5e274a518a4654b2b21f4327c846b8ab27a4698aa724ab995887a2b194953a43d25579e4226562e61a4dd5f05)
(k 7 11 0x869de264147b8f986913134193921a92c3d3644d056ba948690d9b90519e9b95845a0c869dc22b2b4d9fe262268cbfc90a1e4d8fe4849b67c35aea921a18dee8290f18ac915318d225a64264a1e8389abc0a57bd0e321e65643c43cf2164a182cac879434ac9f0dac9394ae620ea48c3457cff4b90d3fcad0f8989fa5e54a1e6793c33e1e79415aea7))
(k 6 10 0x31c4149d938794149d99bfc559164ea4616652a2c9d95c3c43c96cae0a29cb93c8828ea9b24282a958e05552c9c448f2808b38786b1e52242b155e136b94842e4f99387f4dafd3b03))))))
(br 89
(br 137
(br 96
(br 135
(k 6 10 0x3546a88712e7d6294b0f62dcd685a2895a160f290af94c144c9564396f1511a8a843aa5ab1d0f645835a7d5e252a4a3419e52a4b150e09f1ed3a4ba357325)
(k 7 12 0xad46952872ddfe354a9152c52dd7e27c3160e10b015bbfc839155496b55c80a564fc1d8a874bccc5498a494234a943ab4a89ab1d7f8a92dcc55fc0c2865bd16522529895a2a657578a86291a9f2b421d8b2b92bdc1262253ec5a5880896a24854fb16ae2144089f42b168aaf))
(br 106
(k 7 10 0x4f20e870de1171d7fc0c5387b438ce29d170f17e2fc8d11294a6ca395aa981894a3aa946490a4b4387a74a59012a50b2172d09b3e89b4096eae0aa2d9f4853148e94742aa68a27b010c94293a9b314428174859ed1cf6a90a98e899809930b909434f4264a51ee433b3143daa61eaf)
(br 131
(k 7 11 0x7782a2aa92fc2a57f0314e338a74589d8a554c5494a33254ec3c115415526286b5b85ba2d2b42bfe661459488b2764aab11942a02549154e9173b1525154162cae1e971229d8914ee2a4ee1e1268b1267b548a52a4a59928924a9129687a8a2635d5150252d22ad126489162b4c943ca5a44d6856282e53e64cb48a8b996a4616af)
(br 91
(k 6 7 0x214a541433c3cf717e214a581848a14a57bd3453e663fc4dd3dee0d645ccc4289ba89170f21ea3bde4a97)
(k 7 12 0x6725aa89ee4b6ae8d10f428c943d36af29627c97abaa23dd0f8c8af3dd0fa1a74a884dc3cce13610b3d2350f51ab8c52349126dee2449b4e82ad5d0f07b6482c89364d150248b1422e288912e9ef574090f244f69b5790f18af71ee9990f3de4a9d0fa41852d264a522c53588ca3b578590f4144a57a4986b4cd142460a193454c49162a04358ce854d8c9264499ee5b24491a4b0f3dabe86ad)))))
(br 129
(br 131
(k 3 5 0x9796a1aa915ebf)
(br 146
(k 7 12 0xff1fe5cb048e9727fa74132c722c57e96c1438f731d4a25c3db1c3dd8e8f23a8790f63b05723dc87c15fe8d27625c91305fe1928522434912a50d63da455ec51055ca3a2fe7614387c14bf3ddfeb70937fa622bd0f1fe4cc84d631d0e2450f828850674cb1c8ea757e11e7fcac579fe9111e1ed5e7fab5ee9b)
(k 6 9 0x26caf13685a1cf72627f95e2bd3d8ed0c9091d86adc315057f97280b04275fe33cc105f63c2c2f92e4ea6c33d0ea98e831642af043b1caf8596e2bcbf4dc7602d5)))
(br 133
(br 87
(k 6 9 0x4f5053dd0f52c2034b4f50e08563cc5ef3923ac121e31c43c3e7a2657e20d0f909231331d2872180b544652d17250d2ca5a2a96c152307)
(k 7 11 0x12290cec6ac74488d590bfc47a3a4ad077fccc5b91d25645bfc7fa75aa3fcb960c3c464b7305fef71216a90556905305721ee9117ed520a0999c97deead0f7569aa9b12260ae66229443ab42351543b042fd3629419e6e80a64a943b563a101a19168708550e32f710a909437badc2660264880a1e7e133010ad4397f2b45b54958bf80b05fec7))
(br 149
(br 123
(k 6 8 0x21e8b89722ec7a785291b4f4790560ae44e89b50d194c8a1a4b0f24a9c953878929074363c655a07d9aa8610f4392c3d82ff)
(br 99
(k 6 8 0x2b43044dc9433d36d58ec04305730f24b0520a5f9264e44fe873d4155a11a43e7a871194cafc4654a4c953216a91d23abf41582ff)
(k 7 10 0x90a3b01414828d5549218cbfc414bf2455307019ea95fb5e0e10e8d20ea97fccc4fdfe404ff18a86c1c809fe83ccd0e13f7fb56420a95cc1c92a0e41d255ccce0a9710e23cd72e64a2e50583890b5daa1ae5ca0b0714e33c3fd16a743b55521aed54e86b29ca1c142366a2364a82ae5830f)))
(k 7 10 0xaf0a1c7d8e57ab44961e80b04514a2aa4a2922c557c1c2bcc78093f22caf14356b1dfe50d2524a6a8ad3555e154b918aaf609ae1f3d0266726bc65fe294c714aaf057d0d329d80c841370f21e2871762abe4a26e62273193042667212245c655a26d5b1334387c95fef7)))))
(br 85
(br 137
(br 96
(br 135
(k 7 11 0xa124ac512b8a96750e3a92d848aa4a0fea127a94a4ac52f87d284ee284c5538871325d0fe579729f0c52d8b91f4fe3155e8935d2c8287d8a8d58e88713eb9929642268294a7a8d93d47686524a514344ae64b1f)
(br 143
(k 4 6 0x5064aa2c9c22e7fa1ccc5a4fe5693f1b)
(br 44
(k 7 10 0x11d0eb311434ec9492b1431462a2e6681880afc564f999a7e4e2d27cccd273fa1c3152e515157f88b40d7e31480b54bc9f3153f9f4938939fc3fab60a2b64ab924a18a9f1ab1dab92524a96a7d010f93a9ab1d3f898a4e75262939f68aaf)
(br 165
(k 7 11 0x62c0c95853ca49595b052631d818859f485cc516ff2024c4c51aa2a4ea629f5160d58ea033331606bf1272348591b31284c539a7c8e8891acc54f9011d462a7e8a3151d404b6af07d95a022e63a1f4992e82fea68e8a11f656750fa62c04e64051208a112c52e8aa5c9ad3e7f)
(k 7 10 0x46d270ea8d92e4c525476064fd5c1426297dfe0e6c54f8315066712b27e4e73142628d5314fa8b5fccc9683ec76ae12e5795a4fd5c7f8d88ea4b57818971fc5ca7ca2a4a8abfc08b3aa26621d5423eafe6761)))))
(br 87
(k 7 11 0x3eaf49292d49696c50fa2969f3aa5a92ae48192da591d35e4a24f05087a264a7520e1ac7344a5572991062258a2442f8c2278d689528d72c283136794a84cc8448cc45cc94a29642251d126912f8936b84998cd74b10190a1e26292a9a6348a6ceab720e4a8d7508751f5325281d4a541922a10f2955b8509ec5092b072958ad5)
(br 75
(k 6 10 0xe25524ea88f240ca896caaad07c9c4aa3cb145291f43c938c23fa7d5a2a293c357a1e41acfa9f62c6c6b8b25e84b552710faad62c1c8782b522592668dc7cbe21f1b3590f47d36b7)
(k 7 13 0x40c81c1c859191fe0e938a541e06d50fe294e2bd1194b45ca06bf0893f93e4a52d38b160e13e9b35c43daf071066ba1ea56a8a2a3a7511a4aae41155354286a3f1b40cbe91126454e641c4a9aa8945b5c338fe49e1a6b8731fc39c6c8b8fa956ea9))))
(br 129
(br 131
(k 5 7 0x60952bf10e2a57f4b21a968c192ae494a4a21e622dd2217f2918b25a2a1eaf)
(br 149
(k 7 10 0x12726c67b1cb91365ca3c3fc9b629052a5731b09292a82ae4c54b9312958ead067c74c75fb5449c8d929aa31525415fe08393953050e254a16bf5291d21ea590b5fa943c8a5a350e5fc945654187c1572c1)
(k 7 12 0xc13543058a3e456a1e790f6af11e57ae43db1d37250909ec3a98a4492152a3d5e0b636ae45914a1b50f5c9fea7608ff43caf6383dabca70b9494892955e8f868894fc6a8af4a89990a94cf15e47493a4b0f4394ec180d0c8e8c1132c7274528a5578b949d3160833a953b3918e2dc3e54a7160893937570ffa1ccd3b1d928b715e52b548eb0602bf)))
(br 141
(br 130
(k 7 11 0xc1182af21e28e7f43d7215585a0d5f07095549410e6c1136975cc7c3042254a2b2a69fd7248a3e5625c54a94304feb9172918fc9c172c1a185391ec5172a907f5cb06562e45655599a5c9294e5054a282935cb063e2bc2e6569312b628a56092b5491f5cccc19d722e5822e55f4383bfc12a4698d722649aae433e87071325cc955ed7)
(k 7 12 0xd70c56bc3c4d4c599bfc87b0486a1e43daeaf15e2bcd7628c12be1617325315fe2e4af1aa5058ad787883abcb90b953892ae4af839af570d75b9729123a1aec586a4b0fa59e423f0d43d4a314d52952557862c7dfe10d35552c56bc8457848c7e161731f4744a63e92b5e1e15f4335c25d732b22a4e92e2e5231f7f93b2e49593a4b8b948bfc94ab24b5525b8975cb5c4c4c6419261ab354a52da1abe0e95))
(k 7 11 0x9b29686c721a8fa861316294a12aa5a1c7d8e1074357adc21ea56297e23a9f94a2c739256631f04c686994d94abf639312634328680afd5ed521e5385c94b274757e18e6ad645f87d62bfc4c52711ea9828c75fa948790f9a8a1c3e0ab995831d273923a3fd8f438fb042e45fbfe662b33f45c4190548a97314b55f07))))
(br 129
(br 77
(br 91
(k 7 13 0x1e48510b2122644d059ba442450a6292a890c92f44c9d4852564248479414951252e9ee8297244d0c509731348cc410a4aa4a9189be42bcff43eb6245ee9723a2952a534f93c9ee224a58091d24f4d2961a25f25254f79890529a7ca62792623ccbc1e495449f21e49598abe6ec7)
(br 99
(k 7 12 0x12f414f746ae441449896f75ca941d4959195e17e7b9d4955c90d40480afd4a1d4670aa9693107f4a97e55a892b7bae450dfe1d4f6af92a648e91d80852c851d54880c8d5ed525e4152f14a7cdd4ce10c98c2c7c9924ad2e6b14a988a51ee86959fea2064c96b6972725464a97c8c52e4a1ac7f97cc4f93c897c8cf924a24a799e8a7b265e829ed5e2463dc94978a51327b92c35eead)
(k 7 11 0x2727caf4629220d69192b244058a5ea3c488755c889ca44a9313aae4f95e891d149887f1ae8a87cbc1d47ba6a624961f1364ab44a8951457a1d50110a25f31a2c4c428912e87b48cf32564a643da424e522246262427b8092f4843ca430124248c4d92d505c9b54a51498c85252a532295aabf)))
(br 69
(br 87
(k 7 13 0xc542c4968a3f8431652246ca915a64a8ac542d4e05f3e57a52ab4c113b62a16d5105488a53fa42b741cdc929aa60afc568569aa3fdac48c6e4e46cd53055232446e6ea692f43d92ad30452982d56282252290d1c90bdc2966e7f5bc4c4c9524950f1e4246629514798c4d6e2b492a6f3b12956a0313079569139bd141aacf3c92a226269143d8b07)
(k 6 8 0x18a60a950718aa708f529fe53a0e4c47f98a21ea986a9486a4626b714e3150b475424847f4e88ea0ac141d52bf))
(br 87
(k 7 10 0x5fa2683d6ca68d541c91649130911234da2c1e96c511e23d0d5490715a86c4d6e50d37123a5a8b0727b13629ec14a839ba0e1062fab62629d070b79294d829aa4154d4a58b13488a718b370c564c4e431b11d4c6860a59ca370d10556cc66f0b)
(k 7 10 0x14341c93a3b2b52b0446c92b068624a52a0ac195a0eb926e0eac15384b8d560c76260ea82aa4495053ab057229d071fe25d2f3fe371348adc7f835a654a24a9941d724746b23a2964e62cac8ea030b60afc5484068620ac195a3c24f2b42d326a880a56c560afd4ac7))))
(br 133
(br 77
(k 7 11 0xf72dc4c5322248b9ee86264499fc4484fbdd053da466e1233112a6292287c8c9bc555a54c48cdd4308ba6842898a7c8b3ad3643135b8abcf4bf48491c044651d4b5219192119291988c90915ba2e2b136aabc316464c44a98b232967ba968647c4c63e9323a3fe9a3fd4a2bcff98d0d6e49cff11e8fc74528f798a2a3de46ad1fe8fadc404f69babc3da2a52afdaac7)
(br 87
(k 7 11 0xad354c127a82adc31a2e638b4aae90c5c4f63ac7a1a3c55e7a0f31b868c146e6e27b571aa44a452123ac1a1a9c50d016aafc8ca2a27e870fe1728748d2c3f9230598c1c1274c4ea6292756d356e1fc3598b5760862cb460cf5431224c89964cc5aa297311225ccb60f13)
(k 7 10 0x691331d202474ea4cb043dcea49e0a27c44d27829d582b91ee4553244e0a9114a83933172405392029cc9d4a7f14a5ca26f760afc3fd1d23a8f5483dc80c154a295055ca3c4e49c9325ccac9cc054abf608754142553282c7d6ec7)))
(br 91
(k 7 9 0x14f20286cbcff0c992c7c2250d979fe2829121a48b263f1b21a358a0a2c24b53a0a7b1b8fc3c4961ef70f93250a56c9329af73c84cb244ac742169b0124ef790915242f705e1d47918a8918a8564d6e1e03ac345e11675315935b0f93193e93129b18b4d05294ee4243430a4ec5a6bdd22af)
(k 7 12 0xf735443c87be57a18a359f29109192c3d925151528a5cc7486c0422abd2dc3c42923a29672630d8ab2448a1e5c886c55931b0955c90f2865161a989d593254c82c9d43f8f69927c549f2164f91f31b4fb14516c616e1e1ee8653486a5c5754d8cc5442922f98daf44c5158681d6624bc34f91454c61b152d9250eb0d28692c8cf925e86c561ec95681ee9f3d87b80b144c4918a9151ee422432380b25aaaf)))))))))))
(br 98
(br 117
(br 106
(br 137
(br 87
(br 158
(k 6 9 0x232ad079568811d54339116c90459d6524a52f48e562867264bd4ac850ce543a386b1272b2f65f0306f9788b116aba388b64a470f)
(k 7 12 0x1924a9227d0812c87b64a744bd238aab4569154953a26c6b08b2aeb74148c3d8bd45d1c4e4c996c2efe35232254bd94864ca69a17b297a8409264388b21d9221cf2ad23264a529d92941136253074bd174f48e2a1172927294bd456833a04851e67224c8b64c2e5b5312d4e65e464c948e2a4c539a3848485a6ce42467264cb61661))
(k 7 12 0xc12748b10e8f8d751cbe3ccfe4f5414a61e43c51cb2799067f12d5293aa76091f21e8710620e1e799fd52ab0f38f823652a78788b2567992987a74deb309b5491f3cd6620c3d4ba5080b23cd1cbe674694b393cd56106ab2169b22d5ac7))
(br 131
(k 7 11 0x569295ed4cc64a4909ee062b496879a69193250e0e29d9492d26af2322762a2764a9085b5af3314f4324c2c91229d8254bcd0e46490d64f226a94c3c948f6d71194a53af34aaac24e2a928324ad8aaa429e33594382cca4a90a79aa8f0f32642b3)
(br 129
(k 7 11 0x18e2a59e4ec87ca566079a6a0d294f55f2109b6b879accd72f8af2ce6e2b30b4ec35cf72315e59bfd061aea1abc4189379accd64ac54b5d3727a5147d2969a83908c72ac95abd2b1913d04f4f68f2467fa6cf2c7569564bd211394a46995cf434849b1cf28f27a909929b0794a69648d299ea42d75791727694cf452c856725)
(br 127
(k 6 9 0x1064db2410620e6e53cf55b1915b8ccac0f243c655a15256a0e562b63ec715a3245793b2508d21e1e13747d0e7956c667a43c57b2642b3)
(br 135
(k 7 11 0x1aea904acf52f6b86ba872f0a54e97b21048d9e816b93519f2395cf506af1194a87311a6b23250cf39aa1e7a21ca54f49d14341a34bd90a9c4954a9a92909d9ac654e079274a990d0cf38f92f50492906a515233ca7a98af2a48ca7687356baac4a4e22a54e2764a45453c65251069288753cd492d1c4952e54b267a29c2755646d1ca532642b3)
(k 7 10 0xab29c90acc25b439093f9eabd3925a4a85653aa79ebcc598794789ea3d8e4b455cd65654343cf55ead15e479664e50e2cc539d46791b4a55e833267af504dab58e15d499d4ad1494392af3558489ccf32544893d4e2b4f32725665a79485671f))))))
(br 86
(br 100
(k 7 12 0x92c3c7cc544960e8092f47e260eb25227014db4c26292c3e7a1e4932362643c96a2a80a4b1f23e7f92587d150eb304ecbc41d15699e51e43c4953b0743b0c46d4d898808bd89d15312965e20f2f21c2f50242cf64990e42ea7139688f21e83a1c26d023c94d1d68a52cbc21d023a815d029b0ea8b0ea930a687a983aa6ca530c4e4a22aff24b0f42c4e6161372525f317cc4e7aaf)
(br 124
(br 158
(k 6 8 0x45455a1e3f92557c4c6395e3cc6395f2f8c9f4558fe9795e7f857cad2347c2ccc32ae872786d64599ae8f8ff0c793c350f4188fa4679538559e40be7946902c710297abe2731)
(k 7 12 0x6395e5584db1caf52cbc2ce6235d264c45a8829355931578c718e1c52f1f1395598e7f0e2af52c4c639665791f55895a8679d641673729eb31f4382ac7f0b32ac831f0e249abe73590718f98e4953957a94558fe1e48157cc6270d14a2bcab2f42acaf92a96262f489aac44d8e57a965f15))
(k 7 11 0x436264550712231c9b30c04638fe22d5f132168984194e9186d6632a5080a0e438ab0fed30494094aaf89cb415f5943845cfed31592cabe270d9c8b325c83abd1512247c3ccbe226978facc8988b226978faaca715b44d2e48d4eafacc34f2bd)))
(br 96
(br 82
(k 6 9 0x1f2464f94a94d2335d1569d9787d0809cc838ca757f3509d536322fc8723420d7e9d7cc9422e265f8bf1063cd1713aca72144978815fcd4419ae4ec8b79d66332d)
(k 7 12 0x14d15e85cf45fa262fd13a690f127139eaac10b9ea4d5e0cf79cb429e3abce1620e1f3d5391341c89ce414f139ec3c5f90f0ba4ec4e7af355820e93578bf559f48c9fe838bf3e9ea9d9aa041fe8718e3fc4c8f9067f883878791e687838aca1cac9a47980cd5568d0ab8785395e9389853b5d0f0815594553bce3214e47d570f9a84993d33d4e4e5566d27444d5659a364af9))
(br 121
(br 134
(k 7 11 0x2cc5e84ecad237ca9c468a72adf22aca75e9e4296912754e2755629d1a2cc9aaa417491a568f9c553595285294f5114f3d2b31f7ca1c528bd10e2a4de33a956643c5e9f2a0a731f1f2549fd56156f92958f1313a2d42ea75f22457a29b5946447ee2acce48c9257ca744ae9a2751b9aaa413f57cff5151e569688992b1d4abf)
(br 146
(k 7 11 0x27453956408a72acb5a69039e90f44cbf2453b290b6aaca78383ca9e1e16653c3d4b13155cbc22c9d5589d59c4e528d08d559a62268dd342ce2e2cca789a356a2ad3af908d24566c91865985955b8c8a3a9b0764cb57e23264c1da61234d40d131665fa26f96388989999c5d5fc64112671757ec92265fbe53aa5)
(br 150
(k 7 11 0xbf44c4697a9d085488854e838a766a0694293a4591348ca51a5ea9c639164e89d9a919227294697aab064d660e324838e3594a90141e5e464839253b11f64a329d10234892c75f824acc648e29d31ca6a2e26a5)
(k 7 11 0x29e3f0f17e14e951222953abf8cc2c4e97e12a53a2c528955594ed327633070539674b2fc59c9e162acb314e2f6b2954bc3253abf8f88d27633010bf2cc6993aab29e162acb329e1e0932acce8d94f43d16b511a64a762618f137c869a849aa748d142698854ebe6333d))))
(br 131
(br 100
(k 7 11 0x478e2a909d4792e09d80a3e420e2970e28754b0ca6a5a5e8c34e93513b1523d52bf12d25a97274d6455254b4e224263478710d68709d3592d22abfada3d862571509d2fc842e9034ec945e83ea469a42e5a4953b133d89593a4b49abc929524982364a81c85134b9132fc4a64b033893710e2a57e90c0446c951eb3)
(br 94
(k 7 9 0x1661a1672d10a2bce30d488af80d644e92225491248af2e8ab2445fa744a86f4d54f48abce2096af1592c8d2a742ca41fc7955852afcb3488a711359a152e2042cc6b29d0a97116a50d62fc80a266b3d896a9b4725b592b73538a455f39)
(br 82
(k 7 11 0x1ae45d232d1230d02ad155fa74e2891139686b957212fe1a1c66a1234b17e89a426f2433524ce42fc809ae489be9a4e4d70bf4895e4ec066a12f13abfa69bc6186196661579a64893b3547c6435e1a1226b9dc9b88738c368243443cd72e966619de6a1dcbf0e24797f010bf86a445592647b5e9aa9)
(br 70
(k 7 9 0x85ac8479e6722732161848c84254e225a34c4d0ad394a9c50cd38f817d4d7a9747fa1cb24049d1a72f25429877399864e5a68711980a1e1868f1ecd39c9e66aab12223d0fa582c9593cc04539570f9088524487c8487c4e52b3)
(k 6 9 0x579567d1745a94e55c945395e2a5862a4b555d34928ab2bcfa2142e90af517e48c953a0ef0115e44cbf59a465a10eb314b43894a7287a9abc2455e5392f2fd3ac30af34d2a4e50d5a9014eaae6a81)))))
(br 141
(br 66
(k 7 12 0x15e53cf45fb0c2fd3d578cf5384ae7a89abc43d2a89a9cbf94a045350d44d5e53be4678246523fd0dac9ad13226691e4f953a34678cf0459ee7abf548a6cad3724b212fc31986859ff3d25a3d69a4a54d9ec4d5ec913d9590d4d90d5f95929af93262622659102ac9e4f921a899a54ebd)
(k 7 13 0x5fd3426d5e5acf45f8fa2d4ba29c254bf0933d3e8bf86abc86ad66a811ae35da60f3355386bca56a8d21e47c8cc2e4210f8c953354a94d13b351070b24a5353541c357ea512b8a92513b354a89aa1a4eb0d7ef92421b49d5f8cf216bf5484aa16cf5a87a9f52d29a2ea4a9d0ff3e831a6cba4ecf55ec9))
(k 7 10 0x10f434988d28d17e9e93d408b52acaf2e93a40d0113b0f1a51b2921e40d2b43d1221b419c887a742752b7f90348c911a6034d8ca9423f0d9c8b534c67a744ea7a4349d4f526af22e99843a762aa5958ab294d314a9d0a5918a581abdaef9061144794e861a762e275fe2742fc514ea96022bcc32ce1ec9)))))))
(br 105
(br 86
(br 130
(br 72
(k 6 10 0x4c50d14f94892d24f22272d0be53a5226c9729cb396d3dd28d26693a6223e89cc6924bc8391c97d3e52bd11f49cdaa5)
(k 7 11 0xda811e4408f2af1523cb0c408f2204932f4da204795784991e6d11e45c1d86164796bd641366d1434d95e49408c30da3f95e8174849b0d52156d711a9b2ae23e66c33ccc412ebd2ac17d1398a34f227d5220c77926af22ac31362ad2e22ac71fd3f13749f409f9892426ca7a79b502a5))
(br 100
(br 162
(k 7 10 0x809ef1725e7487130def15045b5e5e3cd1711a378eb270754dabc4d92e4f445cbe8d53b5cf206b95a5c8b4ecc37bc3425e52a9d162562da143e94a8b152429ed3e1f52b13bbfad697a2c23475428de6b0d7369ed2e1f4249d4e90ea3e90a22c85409ac534de4091a3a9e53713)
(br 63
(k 6 11 0x1e60eaf26c40c98c3515579154354b3b22e14a8da2e7bd65318690d3de2ac31318691b262f39eb5c14b2f9293d14b2f3de2aff)
(k 7 13 0x246d73a4f724a48e1a505294ed4d2962b130979689320e8a856e5e4186a3d864b515093aca630d6b83de2a3dd1386a5d4a6d2163a4f709f25c7b26c8227dee26c4dabc9735c4e5a44cac87998abc44c234be799893113f139eb5c36a267ba961a2627f9ac4e92e4c50b132627992d5c27e5a22a97529071de97a9c838a58aa3d8623635a5c9f1134bc1daf33)))
(br 94
(k 7 10 0x10d30c4a60685abcff116578ff4550d4d90d0af38c1cd72f0914342965a869267212e3fa6c26c979eabc2cd0241cde2bc9791a4652216a527c35c9ca6c541fdfe2bc9781cf6331311f097488ff13404619594894b0d9c84ba94c322e2873d91a9a49cff97a6c9b95930d1396a4632f71134b98644c8f578b32b25651e56d2eaf8684bbfc47b0c47abe2a79)
(br 82
(k 6 11 0x1ef0d063c55fe1173720c4569a6b86822c923683da5c4d9fc63a2cc248d362650c2461af303ccfe9b24e7fa3c7998e8b3084188b8994e6f11ec708b53bcd234d7bc64288dae9)
(k 7 11 0x10774891899074bc57986e98a913515312af0b2269786d8dbfe7a41d3d3a46183dbfd3f133a8ff42c6192b488d7839ff2f28a98982186852c8711bc599ac1ae46598a1acd0720f2396965231307f41d8644c22d870748ba51b29)))))
(br 96
(br 82
(k 7 12 0x10b12b31e174d0833e9f22ba7d25e7ba76333510e3a69a3a435e0e31e268bbe51a1133dce2f93a53b2510e559f2419ae3e444df274ccd3a25e7b8d720c9f31e26a90c7898837bc647791e3dd064fba69b151de6b893ba50644d1f1d32b494548f374d34da4acd7113a6cc435e4af91067987f4fba51b05083c2d0e41cc7051acc652a27253a0cd713985a7e2635c9f09f9998e3d1b423c8336aa60b2d)
(k 7 10 0xf90ba275032b08d82c050eab1f229b052e9573e4349d30546a7c4d505559052cc5360a4e9250d32946aae023bc2260b1312524b137ca7492889a366982a353eff04ec2d5613eab2666390123e95a4cdaa982bd42048ba26f94154ed7))
(br 116
(br 82
(br 130
(k 6 10 0x45444cb699aa43cd470a9a6c9eae12cfe53479d76667d1e64ac4cd0b47e5741496ba3cc1fe964ae2a1fe664b0ef23e563bc8f419e648c9e9a6d0f327cfe24b2b3ccda29cb327d228d)
(k 7 11 0x186259f48d0a92bcfa46c2c53a42898ab85bd427e9a2741e6714e88356d2b14ef336d3607251063dd3e0972488f1fcef459f4a79ee6d25e11f2b7b88f2be16831452e21f9247f3e87f4ea7e9a04b91ef741e9a6d2759315))
(br 100
(k 7 11 0xa6cb5224e848d071ee5348cb51b130da09796c4d0746b0c26b079686d08b2ce45a5e5b132529a87f4fe5b0746bd412d89a35ea12546c0d3625b1342c8f25a85a7d22b30ba217213e90b12981a0f2d489254848ac2c3dc1d3aaf)
(br 130
(k 7 11 0x974fc4c1ea8b1ea7f2e84fc4cfa89083bcd8620e3d7a87f2629f51e268d098bcc9f468619b427ca68d48a9c0de47cac9f4689f48acc1bc93368619eb3d3a89f2269b1e6c32eaa444a4a256934181de89d5c7f4497477863d1e267d4f9471f522af)
(k 6 11 0x2ac0a72cd230341e5a42e7a2bc9109f55bd53a0f55589157c1c1f49157c2e6a8109ac1d8616396a46260911b6530b13548c1dea20ec344c8980f66b394ae0ef55590b41d1309f89bd5668d))))
(br 121
(br 82
(k 7 11 0x10b043d16330712a1365391f197b847893a3def2b47e162b2952b2d730e0f2d0f78184eb5cc383c947c8308e2f90e2a9ac9198586393b3f848b0c29d22d735d6e5e2768f2629b29c26e7f4d94ec37bc3449c3fb5e3621616d354b471536b72b8689529c712249692d248e3490e2a98f88910e38be64b05)
(k 7 12 0x7ba0abd17a809192f5f2828f71f26497b0308d2f4c997a7a7bc3429e562a45b8fc16629b046835a3c9ecc5930d4148294586be54e47c9ac340be9d4350246c1c92a2e45c9ecacadcbe1af912b1e4b649444d34db0555b5c4351e20e21e1ac9415520fe9b23225e7f86a3c869f282b5c21e5e24a7947c1d564350512b2ae5e82c1c4ebe54ec3))
(br 131
(br 66
(k 6 9 0x21a4e84b9494d435f2af048a9d0229df2c30f24bd863e62644c9159a343fd1359896a455ec904a9fc254963d85f4bc9ca3264cb50d35a455ebd)
(br 56
(br 87
(k 6 11 0x1eb2b25a49b5d121d55248c1435d3af90d786a5a246b243443cb48290b90d4d524b5590934d9c90d7ca9421e1a96b244793a4552d5152a3243c90f3910e37ca522bd)
(br 85
(k 7 9 0x1de3fcac52ce44b8ff0105299e7210eef23e5641602c3252294759c91f12eef23c5e94a7f95896c14274b24163f2980bd43f89997b2149499a8a9fca602ff0a9aa54a23652112971e60a1334693b2515b95c35f2d7)
(k 7 10 0x3791e44d054bb0c8291b1ed4a4b50d648a525ac920295c1586a9096b254a1239492564929534c99ca451a10d54c14246528d29421e5a21e1a10f2d46b25ea20a9113a1d522244972b46d86a714a42dfeb3)))
(br 71
(br 70
(k 5 7 0x272ab1fe2aca77a9d4272f53c8b324aab34c044392f485865992121d4ac9156d7)
(k 7 10 0x5d26a86a04618ab6bbe46b8b31aeaf4492217553051665787d175522bd3ac90b3488d2648c9245fe2849d24586404249d4c90d24d4929157af44866a415224154e254c33fc7c87d9ab5d56564f924a43ce49c9d443a0a9120a4a9193e64ad7528f52cc2469a2450eaf12521a75536424ad0ea5649845987a9fe7503f9a42a6667d7f9870123625666a5b5d5677))
(k 7 12 0x89a449c922c31139c91364882a269761a941dd9221c829936920a7761aa41df4d7fa2644cef7a819cbe77bd477b0c3a88d2cc4e721dec311a52ceef512a4e91aff808951439f8fc9f8eeff079276b65f6baac4e8c952922b315224c875284b626828c935cfe0eac990a951221cd714b0d508529f2d7092c84d6c94e852c5d29414584d69caf41ae1a75284528b364c9522af))))
(br 141
(br 66
(k 6 9 0x4553ec90f542d294090d09f899fdf227a359fc9164abc227294087944d1a13e46c4df2a71923bd1345486be4fe4888abfc869f23e4c98ac4d3ebd)
(br 130
(k 6 10 0x52a3e7ad1c4354a9123e56d229f0f90935794a5b1b452a464e14944d34b4a9aa4a95eb2b14e21a7aa255612236c3438a254ad7)
(k 7 11 0xba86aac3a8af2eca46b8c33d4ff35d568d0ff5587d27424e570d57be41234d6b886a35ea27aff24e6ba770d5484943fcf5deff42c244eb0d57b24a692b4c4f544a72454ba156d70c935cda324fe5d869253bd1f40d0d42e4245485cb4235ff354aa94348954893e7c827dff1fa383cc34f9958c3122af1de86a5c12642a53e6723d477cecff49c9f03fcdd5b86a5677abd92bd)))
(k 6 10 0x48d033fc86a528d0ab3693a1268327c4eb5e2a35cf786be42bc9f448988d2ab2cd1a48c147f8d72ccaf86b247c8368514ec65fe464f9818c91932f23f213de1a2348691a893e60aa5)))))))
(br 97
(br 87
(br 86
(br 130
(k 5 6 0x8f24cb896c1e51e2dca545c3c3da2a7c94a7f0de3c94a91)
(br 124
(k 6 8 0xf70adc9e721fe371301e4ff138dc5412624e4f132d84994b133fc94919578992b0b23c903133f889d2c3ecae1f3d)
(k 7 11 0x4f48792f83a1c092b39c8911ec83a2c5b91c4c83a2ae90920ff0343e7a7511314d45bde3274a944b5193a54a22a794781ae0e91a1c20e813588aa0e6b379071327259bdc7948af48690d89a0e1ac35c9444e028396eae45c9894b0d26e95c54fe257152067b90f0d07516c91929599252652c4e8a20e6b21c8d852cacd68f16652a2e1ec9)))
(br 116
(k 6 9 0x4d43e8839f66a910a9958a7ca5230511244d0620a833ea9441d133e81ec9b032529dc1c8992d839f5221f54ac912b4b895a5d0a236546568f20d4abd)
(br 91
(k 6 8 0x83b25054894d4ed0552cb44154252974828a53e4c94151e48505838a6a253941487be448b26270d)
(br 131
(br 66
(k 6 8 0x21a9143c3aca489be425e8a1d642236a78783dafc455038997e6b48af42469a0d69196835c3d3ac9)
(br 56
(k 6 8 0x90c352d10f8292d24d92a90fa51444c861a3265aa51164850f47af42f64215635cbe1e9d10d529298290d2532d648790799ace4438de2fc9667ca57a91)
(k 7 10 0x12d25b134144ed7e8292d324b4ce6265b0bf529395ed14414bd4a656296021f50d2f4ea2249d64c843e913324795983e97b3911b92c357e4ec86a46899019da4b7b17a949930335a4448c449932b9093b878359debd07595a76c94893b080a44c32b2569dc3c90c6e6a8f)))
(k 7 13 0x41452df2244a507b4b64c347c87f4854a648a58797417e893e54a0a2a5245929d10f7c89d24d9209389be47f9ee24626c9226bd4188b99e94a04f912ebd539290f6bd1224eb257e0f5959927f43c7c8fe489254f61e79135528794a53d5e90d64c84488a5a191595c147c85e94a7cce494a1a829f32b14a8321ac93f8752f4c9296424145ea2b0d48afd1f1b)))))
(br 84
(br 100
(k 6 9 0xd72628a9133dafc879ee2067b1153fa6c86a1e8aa2e5e35c3fa9e36ad0a7489264390d4b4538ee7b4bc1c87a0e45d071ef1396913236bf21c4387b488b345bde1af3)
(br 82
(k 7 10 0x11b828ba7707b48873559215651b499054b9c48d9ee3de261c48997e1b5ef4d86887a2c405367f236bf0b326c8386bde6a4c489d341fe272d29b0d82bcc7988299f2b3cc829b6ba1367990648cfc2ae6620b27959138199c2ea2c4dd138abde9ae9)
(k 7 11 0x2fc2fe9b073ccad2361231ba6833e6680a2cba22c4b9163fd231b43ce21f41be261b61b4d096256969170d379c44595b3dccf43c899fd365d7984b9266d0da1ea6d9e9d4498fe2fc779fd1644de65d748339ee3fa6c4c43fc54ba8b11625f31818918da4d5b05)))
(br 78
(br 86
(k 6 12 0x4f443e0e871079ca4713081a663fc4c43bdd1510e7bc3421c7f89a1e49d19accf4aa465153ebe4495152064561f1321f3d3deda4b414d979b51620ca77b8ff0dac848e2683cb4fac9)
(br 121
(k 7 11 0x10117f0744c87cf42fc91bec942461a232b387a0f3525248a3433e1a41d133c82cd0b5911ea6a4632bd11b43c43e273d1022acda3fa67252a91921f353ebe43db2446c3fa1f130a72fe36f71ee458f711e8b489133fa1f2f9c91311f1911b5f90d7b84d99c8b89b265a4350f2fc87a0253c7b17632f79a8bf0f740c641fdee1026d1fd7ef92762e8915f90f89b264aa5)
(k 7 12 0x48b2443d121459221e81a24c9909174cd035fa944a48d0b287af4f953864a9c1e5ea48af486a3222486b2642224c93e57ea547c6c496422432b458539ecab0bd978ab112a5232bd908ef8988ccd48caf57e8b998a52f4d714ec90c935d2f130a52ace62f516bf8d9590f2bd1ae235232914ec90bf48a4264c342fc5fa465244d2b14ad77c993258183caf4a514ec92772f24a454f542c4e1f07)))
(br 116
(k 7 12 0x5995629cb348a6a814141b56653b248982673583a273907147cad562444952d8992d81b25663d48192d4d5058da4449606899254b436bd636c953a349599229d1a46d2b2566f26cdaa520e41c83a068da9d133a8ff44d065251320e56bd)
(br 91
(k 6 8 0x11b20a59d4f7ba6c909ee21e8d82acc22d1b9093346e0b0709c9931b2f887c6c8b4196627264d6c87bdd3713)
(k 7 10 0x1b48d10f21ec9469e41bcda1e51a52c142f48d538c93e50d5283251aa725653af4f212b35d12ab29ca58289e9027c9291e51a4c52b1ff135ea9d0b1b22646447b2438c4d055290521e47cac1c51a5ea2d6635c770ea1357f9e51a529c410f19d1b353ca3d562142f50b1b11a3d92d3e48d2f50b131f3050da5e8592448d8f6c9469e54f07))))))
(br 121
(br 107
(br 129
(k 6 9 0xa70f953cf49e85396ec93565a192b592a5424ab7252cf5ac1424a8ca754a32552275263548ba1a893e43f90d54a9536bf)
(br 69
(k 7 10 0x305270c199a7f1f087256662965a4be324cc295f34b92c1c05d1fd255153ef993c4c978ad4f63e2b29f33d3d958cf19e8d2b2a50a55399ec98dc344f96e1b64e29c1a4fe9f8d88916e5653ec1137acb3c27d8267c9c23e5f5581f5021f4bb2911f434d3594f8895bcfd6b05)
(k 6 9 0x2fe5707035a7cb76089b2ae020fe9f2d60b270bf4e91a535591063faa54a0fea717e9b6482acaca7e7e7b1568913ecf0a5418a739b060b1b)))
(br 137
(br 99
(br 82
(k 6 11 0x969054b582bf10e3f9394c5054352533905608bf96aac42c87bdd0e24526b327643a16435257c96f24f2f53e9a51ca3a770f5990b3dc86a5a65244be8b)
(k 7 13 0x304f920a7c97ea10d541aa4304f91024b51a6a97d16ad0bf1025f9883a91a96ca449b542b68256434ca67a96a6305608937caac49acc4986b1f25aa2d3e3054d02cccf6322c87b06522b4c17ccf42f927599277cc1446a0b2d559f45b9261aaad4590512987a356691))
(br 123
(k 6 10 0x1257ca6c2453e2443f89d2d89ca5a9d24496a54185abe453552a54dafc08792ad49d7c97a1229ea9ca9648a6c952d0bf96aa54ab3)
(br 135
(k 6 10 0x2467ca6c4a60e7c90d549254a47d4e87ccf5056089d0be53a2d4aab052a74de2942447d3590f4b13aab048c7eb69b3394713a529ac3e9522a6771f29d16b3)
(k 7 10 0x275f260a7c1751241582305f23051f52856be4495f29d116c12f9fc27d366087ca6d16b72922f8a2aa4a290534ad4deb31165a8609f2b54f94d2a49d1f27d21aa53f83e56a9f1417c9831f5b86494a95a6c244b58fa7c5298213eb57c9cc224c18283ea75f20c196c150d529fd7f1b))))
(br 82
(br 99
(k 7 12 0x1279590524a829518695442d0d416772d09bc36b695a1643676f73d90d4ad168f03895267d661a8090d4b5198589bc649b83d916692fc35257b854cad251f254c9e0ab314d2161670b9dcb6324dd2505542cf73dcee1abf)
(br 96
(k 6 9 0x3dd0f8ca0c83a0a9329c8c91974874a63054b516b710f439d28291f93aac4650620719399193f881cb662bf)
(k 7 11 0x1ee87a6cb324a86a3211f190914cd07258184ce4b03464e6207254642ec34febf092be5563e492c64e959c9c47cee0cf0347881a6c833f90d8792d29b059388f20a83a1a46d2b93a4c86896c164e416364644c4bb0d7b8e987a6d9e4150d49c4360b0320b0f0919688ca1b3712747a1e8398bdd6607f7bc351923220e1b1b020d924926e41d365a1ee8dd348386cc57ea9)))
(k 7 11 0xad2dc2f51e41b3c4069643d0b7484697b0142dee4a4e92a49f82acc43c5fc35926a8cf3dc869270343e0a125a687f2260a495f2b5202449252b5f29d1d292a027c8893e60ab721e43dd2829053393d216e94151616a8f2f4b727deeb3166202c93544aa030554b3e4e9b))))
(br 89
(br 137
(br 106
(br 99
(k 6 8 0x47c418ceaf0ce9b0b741a1e8d12b49aa4808559f49ccb4459134d33a94232a54587d15e8114f47d6e339e536ad)
(br 87
(k 7 11 0x48d294e43d905408a527482a4cfb4b49c22e9da053a274ad2767d4d9254a5262048527a21652930ad4090a2533d3ea6c935709a4b50a528fa10a9b27d7a22c3e86140a7c2d90206741c932938a4c16c80a52493e87b3ca6d5b4513e5487d5285128e96d64498f7034ec8408ca055a6b4f84096c52902949ad3a51d170f)
(k 6 10 0x40afc4588b2accf271217f82967694d744ce76815fc0c27cfa485397a8339d3414e54b0f1058186f45845a1e1ea917e13a4999c9f93840926bf8189f21e1ec1)))
(br 91
(k 7 11 0x4fa0264a344490a0d6c946bd464887ba5392157a192795688fc041e68ac90ab35c3d1a9b0f225ac91eebd1ee3ca35369110143d1ac101cd570f2b51a43c35a34414f20be794688b20a7940ab5362342769b7492d46c152222491272a6a2d4ac7)
(br 131
(k 7 14 0x712148291ac17fa5c24d7f03156528975e9922ac48a34a53264a17b417a8672a49714a55a2cc182c3ca289d22a24e8aada99f24ad2d43c40922449274b828126ae9f19d0f21e22c9230ab425a4916d454f9174148733a1e1ed223a4f956d2d4a0a524e4aad0d281d340d33b52d0335a172d6493948485cb45155a3891942d4c8a90b969857aaf)
(br 96
(k 6 9 0x5799d0f0b557ab48790f15aafaba7c5693a1749d0af959f47f95ead4983388157ab49d4fbe44492e15e7b0b55799c2055ead49833a242bd02ad4fc145687d4b90f202970714b8f9458f2ad4393e8d)
(br 116
(k 7 10 0x12d15ead13e43d569d11696827e5a851edea8d29a2ad1510fa0c953a494ad13a5694b48d355ea524a40cf725c52abe9a252af5688d3dd0313b4a52256abe5ac912e2047bb255e1edeabd12e6395e15a9707956abc236630fa18b524437a2c2b6d2af3d8891b44fcb42bd024889152ab4cf05)
(br 161
(k 6 10 0x3dc5aa1e6f03c8faab7c896ca4f91e51a1f4915e83e8f29b64a5c4b44dbe51a52b1c40e4aa28a98283e85b40a6c419533190e3da457a4654a25ca287b5a8b6930f63e9454087b3ca6d92af)
(k 7 11 0xc9206878c916a2d8928157ca440cab4b840aad8e1c48116d3157be42f4c94b84086f206aebd092a5092c9578a563cb4528af5e838902af10331295f223e1e536970f6438f24c54540abd930d087b268a116c92ad6a638812341e52ec94d8f9206a2a04388f29882889321ce2408b68ac9578af2352222c338c221ce248abd4b25)))))))
(br 129
(br 127
(k 7 11 0x5ec64b715e4e8b52751a20d0f0be41a5c87a42af5eba41074d95817e7aad0a925c9d9e89d5e8790fa52abc90a769a838cb546a92b4c4448c1469232974a430513a275294152215ee91eef94a50513a52b5656048d354af74155a09d0c1349228d74ca435a53058799325)
(br 87
(k 7 10 0x1075f945748a2c95f23a4ad15a74c9e0a931ee1eccf4ee0e22f2d74b247b97e82848d350556851e9b218394d415d2a527a515ee4a50f20a91a18bf1163dc860e14b3b14a4a59321143a386f949274a43c8a740cc60b0f74af4568415033d8789d24ca590863a04276427b08b19e8390a96762572d3a4419923ea943c9d2ad12e232814daf68ad5)
(k 7 12 0x19224e0ae92dc3dca1c155a2344ed1e49c14bd24ac9748495d2829bc49849ba55a80a3cac992bf6a882d6cf715a829293a50587b1c82a456e43c9e9ee1272582ab4416b67b882c3d8e41522b7056a1f05324be11b0f414c992ba6629b07cafe764960e27719485aa27725748d520ae9549054ec7ba0ab720aad3558ea5)))
(br 133
(br 87
(k 7 11 0x27abd3247ba969ea0b430d20f6915f89182905122c920a6497b7125a989a69690c1c4f61e9a887974ad8289d10548ab54a10a4a62aad6492111e4c4cea193150e0a4c5eb0f5eba49e89f9a844ad441d0244a7e0ac11d213b019085494b2b4041e51643ab58e14a465029d24217a79232879ea0a4e456cc53d74a3e1ed5)
(br 99
(k 6 10 0x10524e7fa343de32a507ba44ff3d51a2460a2334d2acf74154ab7054c15eac12022b6624e50f2b480c9d3b528ad405fe4ad0f405ead5)
(k 7 12 0x4094a5ea746493ad508d4153ec12dc19dd214ae9355520a9529ead50d57f94a7aba53a3550560c3c6a9d241e6687864c84b524533105295d30f988b73049094a80b54ad8be4152252ba64e304910c974ad46a8b520aa6a45d32715220d393252b748d56090183ccc6a8d52f515415d30f7aa2c7f96e0c98ac9c9abfc5aa2af574882bd582f7)))
(br 149
(br 127
(k 7 11 0x41493852d35057b86d2349d879051f282bdd5b2507bc96328781a51b0f82b040c73dd1a52c963223c82aa48ca4a4ce0b4387ba4549194e91926690c152e04194ebda2c6449480d36332157880a4b1915246c158e23c74a0b3320aa712e27446a5ca7a19ae1ed52424164a20b259f85160292c855f07)
(br 122
(k 7 10 0x21e2047957a3c8510e1be7e11a64a152e41485878914e45e924408fa3ca3c8557c040daa92260ac109d18e8ba1d218088f91f99a4e972bcc782882a0c9ea4282a9c9cc061ed5105879050cf0fad90517a6a95b2873d82c3d06e9)
(br 87
(k 7 14 0xbac917e7ba0aa51191e6021927c8f34b4f61a1f25293d649ae1e14b0f8294d22ec922ef9286a2af5057bab48791743df245d0f82b04529928290525282af482a949ea4ac987ba4a2a4e82852a3c1029f568875293a6b14a4eb3c20a815e93aa787b5422e7e3049fa1f6d4942457e82c04d63a59e414c1988ad21a74cd43ebe43e8e956b5433d527c9d2a519e0f69122d6da3848b3e6e53af68b07)
(k 6 11 0xd51f26486982887b2487be4f715292c155a415d218e4ec05aa3245eab487a0ae948c9c3de4e839aa7487b90587ba42761ed55493b1ee82ab487b558ea5))))
(br 123
(k 6 9 0x2b54b2512587cc480c9c2057a1925ec3dd260bd415a74a94c9a697a3248714a64d34f6404b73a492ab536ff)
(br 116
(k 5 8 0x25cf512e63bfc17cbfa86ff9ea2a136ff928c93544eaf5eb0f)
(k 7 11 0x15e45c3415f3b22cf580b040cf9da455e071a2a453345c1c6395e514c714592a02af5688b0c9808d2a2abe0e234f960856a03271166a982f521e2b61a13ad580945494a719301202cf83abcf34b06ab249995e63ab5fe15ead8687fc9416e76192af359374387cf4648915e94a638a5abc534cf528af5ea2e0e325070a97ac3c275fe2755e528797ac05ab21)))))))
(br 85
(br 137
(br 99
(br 106
(k 6 8 0x11b472dc4695a549b45086d54c543c84f9f51696a2416b43975421f51243c2ea1d1ac117e9c94187a0222d5aa5)
(br 96
(k 6 10 0x27cad08725e24eae7d9e9d427cd624c8354824cd26d2b294975424c55956c143fc7d56be43a4fa1cdfe10f257c9314a4ac9fe8727a4a5fe6982a344152519e5687897d352d808f99c9393e55aa5)
(k 7 12 0x174a69d4408f3051319487ace69a8d04523672f912587a022249b15e6b9ca944543aa5e5226ca697c1f6523ca5e0a05f3ca043cbfc47c878fe8fd04ff3ca6c458f282a2a7d7c89691719071438873385f45be54aad12d4087d4b5125691a4cd2d14727cfa468469e55b310753e92d2dd1a184752827956a5e0ae9)))
(br 96
(br 143
(k 6 7 0x535696b4fc9c3e4a5568f54fc6c45d5a416022b2d5237053e53f3307d20a7ca955a29d472de7b0f)
(br 44
(k 6 8 0x9ea5af509eccd0f2ea1c509694488722c93549a445926418ac975423d47d4495925af51267d4eb5422a874e90f4cd5a43c49c54faf9)
(br 165
(k 7 13 0x579ac50afc5f95f391051267fca6ba2fca53fe9a17e939e84991a44c14578fb29a38949f33d9c9d4a6a5a9c89d2347d94c043e4fead11a2b50235529414ba035c14ba469fdfe1314f60a5d57a7c29845a1c82a527c9fcbe2948d15e9f282829f23fe5287359054a54f0f)
(k 6 9 0x216731de459b4b507ca9dde2d53f1b14782a5b030ad458539cc6725dfe1a445a1c419fe734f84160673282aca8e82a2d7f331418aa4a4c541829472de7b0f))))
(br 87
(k 7 13 0xe94eaf417b395bbe4127074eb5492889969052f4f930844c16d24553917b2113b25095acea5a0a0aaccb4e24a444ce435c3c45926d75b8204a69753f0513ebd0cea57484e92a0fe9d2546b071424e9ec35e5a4e9393ea95ab4b0ba829f2272815e843cfa2574d2ec1420662bd74854cc480c55aa9b)
(br 75
(k 7 12 0x7d13a1f487469c4234897a89cc7d4a4050f4dadc4e8ea13e2835d878ea7d8292b4e50f27287a754a1c47a8f55aca44ce564f894c6d6a4a53187c151a1d4184791660b0f035c6cfa9f5eba4515333c8754984fccdfe1473fc932f8ff24dde5910f74a7227e362d53977c7cfa2343cc148788fa4cff99be5ae0ff1b2dc53606ff4d919092a1b1f7c9c54aad)
(br 90
(k 7 10 0x3d4ba26246dea8d7488d1ae454fa815684491a731fc6710f6ba2d6f291d2839271d22360f0f3392f1aeb708987ba49591a1f4a0a53532361f074582b4fb150fe43d161fe562a47d4fc1e37052725b86722c3fa6c17d168a9f55af9)
(k 7 13 0x1030d77cd2c234a53e4e635d16234a5266f93385e964fe45525879c49991587883bd51a41d7a1fc4099ca0c3d4ae922a22a7d7cab47a8f5a0822c671fe9a1cc8b43c7f8a9f44a60ef5a39032668c89997e421fe5b07ac85f04ce8ea0964bf07498e921e8952b541c44ac9f8d9750f8292d29a1fe5a71528aea9a5d12b3f8aec161ea57484389d52c3c4e8ba9f13e87b5daaa9))))))
(br 129
(br 127
(k 6 10 0x485d29716a43d6e2d4975685a93a7b10f5793a89256539de9774ca42b632f913d8d9de252ad033ca61ee9252c195c144e9334149ebe460ca65650d298789ebe5052955b25)
(br 82
(k 7 12 0x4942a5ab2125677c1443e0a92a8ae915e3553a24a19e5a8360afc54a0a33c6a9d2af20a74a3e5653874c8485c15de145749aaaf11e49d06c15f90c96a4a23cd551e5640496a4b0724aef9d94728f2b14747c3c74aa487b06634b20a809d24e8d554a6c56a9e959217797ec7)
(k 7 12 0x25c7cab495ab2d517eb70b521f052f5d20fe3cb1cb556887ad56f310c141e5a182989767a4e89896e31d833d3a83bd6e609d28324a2dcc1779d30f13174841975832b828bf41c9ecadf209d2568f07042d030f9888151e8ae91de839074aadd7a4f490d64485de19f2195a0f472dc5f9de51c90d6657271524b52a41d7a3ed15aaaf)))
(br 133
(br 87
(k 7 12 0x7d22c81116d5305070d54d9073051f4310f50d2b7490112b2b6a89f17c3aa566aa5501838b746c9689ece50f949318d90795d4c1e8b24f4eb43779cc839aa338b73545fa56c141cea80a4c949aa4a5d23bc969aa74cae0a4c4a517a4c4a5a19deb714ae92b2528a998b564206723dd26acaca98e930498b567aef0cf17b319a8d59e89abd53182d0e1e83)
(br 99
(k 6 8 0x3fca5121878f52947a94b398f8a577adc3d4a577893902f52029c926a55fb04272672b66225b1f3bcbf5284b6861e6731f0799ca5aef2fdead5)
(k 7 11 0xbf2945fbd45693eff24e4d89f7faa43a4957f8954dad45a94a18274a7dea152831829f7f88fa5654b54c1939cc528a5749aa077a34e6b72b47fba56a1eae9033a0d4ad54e93526a82a944e9053567af560c3c20e424ac2fc1e664ce1e1d50f2033311b7790f74a0e764ae4e1b482ad45fc9c8d92b6a847cadd30f04d64ec15f8d53a65627c67cad0183ccdea8b)))
(br 107
(k 7 10 0x10d5a9334e89d2d51b351520e6955a8ad4b84c56ab72b61e13abf0a99a93539a560f2909ca5c47aa66621aa921eaf41a9490839a757e56425c9d9aca42a682ac8b6cd652734a8b72941f48d4b9522da7320d3b3587b542b4acb56a61aa73226860f65d0bacf12983a54a50b739906895785b9cc2da71164ad948d244d0d6b05)
(br 127
(br 86
(k 5 5 0x1154147ca748283ec15d2b527a7490752452cae0a97)
(k 7 12 0xbf47c99c1c1c4953e94a7ad0c478557495e5487aa0b5d17e36d35824144bba56a25c3f95e4b9c43f8bd579250faef4bba42747d9a8a782b04b224a1ac2953abf999cc7492a4d8a93a4f947ad4cf2b046b063e5384156a549212fd3b0711a5fb06669f16a13d47cce5612a9ecd44951e11252d05d260c16870f1de958ba3f8ce54877adc2751252ba55e83))
(br 122
(k 7 11 0x3545f9d3351d25fca44cc74ca6725f0bf949cc4fcec96a7224d4756e6a50d530bf4ecd652af12e20d4aa68bf2569c9fe6b0d13b988a3a7aaf2a46aa74c19ac3ca684997e0e11e7120d4a225075a895a9451e6a94c1d5e4ac5f20e23e567129d2e2d2ac85f20cbb3d2564fcb58305)
(br 87
(k 6 11 0x17313943ccf51ca70720e4f61eef20e26c8f3be1f431f287a1a3a50d1830fa19de83115959430e623d260fec141cae0a1068f86c9c495152573550c95a4e0e56d2520e1a2829ad0e1f31)
(k 7 12 0x56c344ad6b050ad8683a6829ad0e1e5490f12af95acc49c921869f27490d43d5243d824150d1053a439a563e47d0d3a45498305a19df0f1054bab43a4fe1fd7e77a0e7618256c550d21a8f8a909a9fd06c195c164ea5))))))))
(br 129
(br 77
(br 91
(k 7 11 0x8f43d2f3fc479fef70ffad9ef131d24f57e3a51a4ec2eca4ad5350d64913325f212222e62ad2263e531a1c3c44b5e0ab507bc950147a1e1ef19495fe1e5052632f9b856bfe26c712a7494d2b298cf4ba2263cab4859d32d0ba56d0b3cc359244cd7254a2ab444d5a916a8ad21e56cf5f22255921a9121f314dd1321a49b5e0a0f73a68a811ee56cf789a1487a544a9ee4c54d89a457aaf)
(br 106
(k 7 9 0x11240a94232ff25e749ff23568ad4054ac713b5284bcf5055689ec851954b5c96a4a9e8a9274851d27ba441453a269e69a3251920292a447f993214b8a6a7b2129a2568b190f21e523010ada292f254f748c9646af)
(br 116
(k 6 8 0x17663051021bc90a0cf6564ff2052ebd22e15b4d89848a764ac915a5789382b1c5e892abd922a54abf)
(k 7 13 0x13d3aafcf9090a5cf957af41231357848abe4ac90f924ca55f8a6a0aa56b8b509d7ca0aaf20aa6a764ea964a8f0ba4c6262a60a7c923226535237bc644bca4f95e891d143ea6224a809ae8b2f25e929255a82775b1f4de3aa5c5a9ee8b136483cbe5230f23e5eeff2267ba0a495f2a56383db242054e7ccf452c15aead))))
(br 73
(br 107
(k 7 11 0x8bb042be0e15ec18997f4d1215799e2bcad8bb2441d2a41d7e2bc57ab4c12de2644c57afd3d95889ab4b70bf2be26c1a5ca48996e0fb19608ad0d252b049d28aaf92be412157c8cea20eaf6791317e2b47d254914855f2b19e2be274b94b54122b7122ad242d55789497e57c4d8305)
(br 87
(br 130
(k 5 8 0x8dc4c51e4263a0c74a4496a4286860c9e1694860b1cb59ecac529f24a522262812456aad)
(k 7 12 0x1135149d226a2cb4339062d55b3d089d155a3fc31d83131135a98f315167a7527260a1a4dc86caca2c1c404cf83c842455b1311e60afce9a6a943a49092313a9848c4cbf3a64e6791733c9d0b589ab64a1135b94544d5a7533e1ac90b59593a44d5a15b139ebe47f92b41d23a294d242ff091a6c4c1ad2e48cf7453a84bbbc4e92283983130913e883c4d5b459483ec1d9ed5))
(k 6 9 0x33cb72fc20ac16789597ec16392b3bc6a86d1cd82bf182c793a944bcef948ef828ef63864a0a6aa441d50560a957f1310556885bbc549056a9832b6389113a4950560cad7eff)))
(br 87
(br 94
(k 6 9 0x9529452c9c569933114a7cc4c418e946438ca55a16f0d64d14748c23c993211139787d748cf44daa83c3c5b8a6c4d5a0d69499f2d8392341d1348489ce441d1337ca5aa91)
(br 100
(k 5 8 0x48456a9b2912f1ab1356c94245aa528fa2947f56cb46b81d47ba6d14408eb312955b0d)
(k 7 12 0x87c15aec141c9688335cad7c89124248a0d1325aef12a48b5e0ab721a7c92d25a910754796e74c8423e0e1a56e4655a74d169a3a47495b4d15a74a450f4860aa524a536322de522523dc4c1ee7694a9a67c646e4b52915a7b33c3dce9a6a94fe1f4a6a96420719494aad1025bcf61e294409f444c639686b1e4f792a0a94ab522d5)))
(k 6 8 0x354ad2dc5bc4c929aa415824152720e77cec4194e77c4d6ea51055a94a204d53257e4652513d409932914a5698305538304f982a9c82a956ed7))))
(br 133
(br 77
(br 99
(k 7 11 0x11341489a348ca949d8ad949131d489ca444e76a59c90120b3706b468892e95e55d4b7fc4e9ab717e4b63e2fe2647c9babc52afc5f89157c4e7244ca527e9393f7f9236786d47aa48a926678733dabe5629602263431ef23122455fe11998a2a8157c4d5ad5)
(br 87
(br 106
(k 7 11 0x8acad312a440a7498a54a1a6e89a5644d2b8a9374ad9e4ad3f096c4ea63de5723256808f541b3c93572262f66244c4e6c64b5ef2b45d3f3d8919ef2b0671ee56a9c4e2a0f73da0d2367a445e93a3e92333d2b21)
(k 7 11 0xbd2b6c910f40828c657a4f5928508ad5e2624e0a4e47b89189c657a4f49ca2aabc4d92ad2621a45ec6501a68954166e2552119212b3d9497a2260b3fa180eb3d4b422ceb0d6497b3920a5ed3626b709eb3d15aba1e083249227d9a86925455d4f2af134f8cf879f49891589ab60a43c3ead521041cf4faf54d44ad3a56a2715648811ec326861ed4341b3d7ae9))
(k 6 10 0x33a754a5ebdc485eed51920a590a7cc9549225ac6c325524289392b43d4aa974891122a96ab3c224e91d21a67a1ace97aca51a22c4ac6d924a48914387ba60ab7)))
(br 87
(br 147
(k 5 7 0x31c82a0c1827547cac529d26a8b5608909225f5bc4c1aa42a44b530636bf)
(br 158
(k 6 9 0x3549caae4a5055b8568eb5712babc1582484c722a1d583576ac4c484c7af86a95b13a5a364ac6abbc828bf3bca73ad0e7f3113a639053256a41582f5)
(k 7 11 0x5347aa0ac105f9f52264b544152264ba482a9a86c6c3a9aa90a2a4b483d2d210fa56ba46a95a60c166241cb7083afe5282b54e925ac17a93920a8aba4c114a3068633b54a5a424e898ad49156c1c3a8ad94ade2753115485aa20a908d563cb45bc344156aad98883d2c5a9398d9296aafc41cd596a370513ae9305ea4b)))
(k 6 9 0x9d1133fcf5948c13a60ab5294349016081a65282ad5ea1d493c1522b709194a0a17eff0a12a60af52329c836a1c93c151e5fa95820f248afcc11fe4adea3bd22a9295aac7)))
(br 91
(br 99
(k 7 11 0x4352d2b4d51236a9d42b496ce54a3dcf56acec8784bbd51a568b1ab53915b33c3e7a3548d96ca425c40c56524c4f24bdf229331455d30507ca0b6320b2dada5e1741851a459ad3e52c809e5517f8d51a45d11275578429448d1f2af13156a02ff1f252d3def4d)
(br 87
(k 7 11 0x4153916ac9105a69216a85aca4f99c8f98795b484b564cf4649aa82cb44e50f7c82a8ea2ea24ada45930d26e3a879828811e42c8f2916a879205f21441868a8121ea295743eb679092a529721b23a2a627564ab4a28834a89c9934524618eb70f4094d1397b9f264d150f4850a193150c293aa75b3dd22bd)
(k 7 12 0x47ca6a7c2a929414f933c3c535927ca52828c94a5053e53e47cc61926939c6c2260a64849e9ac97ca2c15b4d7cbdc121a79bd1641449593538f939324ff15a9c92f255931f8d87a9935b12a4f494c84c9a984a99d0145c7e1e294f9139a29019092287af5ee97)))
(br 99
(k 6 9 0x16a4553f0520a8d0ea8288119c3a8fa40ce5f20ff4bc143c9fef94681b69b1911550be54aad080c8c49903155792b0892ea7d52204ff15e2f93f2310e40c555a1529f4048cab54ad5)
(br 87
(br 106
(k 7 10 0x4f9ee9107d2c8c9288d3692433d2c64adfe4ec4fa568b9edef31127ada027b94d4b44b6ae5b1ef4513f212892b484f709f4aeae2e921535ef6913e958c927e433d3dc8c7b87b24c1ef453ca055a09b9ee46f79588b808510fe7d2045e8fa914f84096d212459315)
(br 116
(k 5 8 0x45422a5d56855cbb311022ec553f0525a2522ebd69a15a2eca53b5362ac929a41662bd)
(k 7 11 0x10d3aa4c1fcba86849d6b4d49be43fe9a4ba2a435f2bd11516729a2af5a6a5a43c5aa1f2b4867ac91028287d205f2262754143e902f9499314542da5e16d3d9cc8c3e8308b2249bd234d3e57a2047d1d43c9023ea0218c96c8c9ea1b3124d5c3a8fab525e2054e24b6d13b18cf240cc47c9f6b70f1013e8971ecea1ec289d47d05116e46813593148d4d2b6918adc3662753cd1592ad)))
(k 4 6 0x454a564aa4b514a8d93b45deed5))))))))))))
(br 78
(br 106
(br 89
(br 81
(br 77
(k 7 10 0x8e9af2324b291ae79b3c495ae4a5d71f0f32b6323ccad4741e63af526c2c9191985c0c4a51f2b70b1ac8f8abc6616818e8bf79842d5e8156c4c24f5b91857819572f61611d8981af5735cee468157835a949b9578b90b93a057e23b0b48cd722a5ec9e3f01)
(br 133
(k 7 10 0x2330f2331d11e20d9e8f91987c24878b23a4791e88f60bd43d5131c9231bd321dc6f409f40c22e8e4f621e7d4c93d45445d2780cd47acb4a1a6e8982c89a63ada071d26e9a92dac92d8489bd5d393e853eae5929eaf91e3b1940abc1dc670af43e3a830de47a36b6819130a2992022fcaf276cf41a0632a5)
(k 7 12 0x87a06810f6d73ac43d036b8813ad5f1d0f643cbf2bc9db3d030919e0af9da04512660222c99a1f3b899d6a5226608678cb8fa1e8184893c0449eb62329f2067665c243590243c40cee33133e95b4648c86b23eb701042d6cd64088e9ac7d10140cee33135788ca530f26a8cc7dd663091a6b0f7a8cf4048cc3c44c829f8490f13e1359e30c24e919e895290f21e84b3c2ae93c047aa4b0935a7dae8d)))
(br 117
(br 137
(k 6 8 0xad212f325627b19799bc3395a6b9214b5e71f054d1e7a49c8eaa68255c46d1e530f25243ccb3cca3ca64e4f6329f22a2154724e522b48cc7616af)
(k 7 12 0x43cff2862bd032b30fab9577fc644a61e7fa248f91f96887a131f8e884c1e2a5249d9e7099291d40d0f1eb0b099a7eabc74f3858abd661e2b50f475ff199e9e43d652566322aaa54755227c8c91a49964929ae294ff8ca64d63fc83a1f1f42c9ea9a9a9f51d3d4f321))
(br 135
(br 137
(k 6 10 0x99c7525129928a1b5cf59ea344553d9196d4f525456824f653270a58a8a19de3a15e7b32c15e7ba39fe37d5c1ee3b439eaa44ce3a51cff2af594741ecababa86799f67b19)
(br 116
(k 6 9 0x65c94466171d1565663292c2449d9e4955b28eab99856cbf1d85bd411d7f91d426327b09cd6d198ea0616af2529589924a8d1ee46d71331568cc2e3a4652b8a889266679e6810ab999c64aa5)
(k 7 12 0x4d4730e6f513580a4aaf22a8e899a364ad71014661642d9632cfa0a9464f74733c0c7598095750e330b5793b2ac8c9edae23c9a9527b1395651a54cacad956cb2b655c2dea2251912b464fa990633ca5240e3240d194cabc2a87b46b5c9190bab9011bc972be8656c8926596f535cf48183d9f6322647b2b3195793b23a2ae4e4ad0185a32992a54a196792a451d352a596ab7a8a90d6992ac8c9edaf21)))
(br 129
(br 144
(k 7 10 0xf34043db5c44d0b405362570b08395b3d015792b3cc949ec8c95293a6495a32cf6bd642fd563cc1cca5262772742d327d147a6879c2dd233d1949c95a030b4c92b026ba68f4d55552a521694a7a15f0b2a50626c9eaa62624c792164f5595552393a66031d)
(k 7 11 0x4752723b3d44c9386f24d36bf1133e8934d86f17e936bca449e4a4963a232bf849196bb3c26d7e44c93afe02294738588ca4ebf6789399f190bf6ba272908cb3c93c057e4a6271d04dafe0235d9f25ab9b46797e2fd133e92517e89c75fe24ae911911238c759e93afd4a08d7497c89bfc49afc24d7ecf6bccc2be3a49494a6c9289380c9c80c2d7e2fd0115f29898579af29495d2b5))
(br 87
(k 7 12 0xff22b072029ec8c8c9234ad298a901455254a6962064e24f15091c0686549234a64f5b24e54b5c9d94d80a529ec66af131290fa40c2d7e21684a06264551342dd2b51fe0a59da4e13b11c6330d36b3232b3138087d29480d66160a2792641ee771315295c1daf21)
(br 75
(k 5 7 0xf327266ff1ea4adfe1e49941cff6bc844ad336b9338486bccdfee9)
(k 7 11 0x19ee90c146656ff09f23c7f91952afe570123a1d25f7aa3e95a030b20217eab6b93e13e55c8440ad4cf131d23fc8f33c7a2049d91eff8c8cf55b2c2d6163fc8c9095ac2dd2233230f36bc1c32d2b8c9aeff1e614a3ec1dfe8ec2e421d30944c378454cf0b5f91935dd26d17e1e70b748bf89ad444e16266023cd568c9af21938839ea7f9af2144c6788ec2dea33d4a23dfe6bba44660e5ac7d85afe668b)))))))
(br 101
(br 95
(br 131
(k 5 8 0xfa1029a99e7f848ef15380921aa9fdeb33093156649ce6a24dfe42c39927297aa271b)
(k 7 12 0x11d47c1e6999fe3a7ac2c46d1f558ab49c244cc51c9e3a26651c76163262610b8dc75fe27c50d019aaac28cc679a7e8184a2449992404399474712b85a4cc94888da6651c2e3a42c7d14793a3251e16933262613e8091f8ea4cc98488c9924c93e49c6c3a93249bddff1525628c99a362447d51c74948a38ebd6164cc99c7c51c2c23eab3989f518e947d271b3ce12cf))
(br 90
(br 132
(k 6 9 0x978933fc4c47d5a8094d54593151462aa879f9670fea38fc74558cf318cf44c9dba444a1c67a86913f9233fc2ca4c44ceac94dc94878cfa583bb3e5e43c3dbcdee21c49bdc8a912a380835cbe0f35)
(k 7 9 0x22b011153fc2c4490f67889324e98aa4492a2a43d564a5254565e41c49891a3c54ff1325e32451ca61eeb22610131bdc87448909ee8f2269b21d9253443eda48c95d2ff1fe8599e40475c4c89d1c85a4e5228c7b2ac7fa1d1228c899ec930ff3fa1d931d))
(br 94
(br 117
(k 5 8 0x12911d4553244d1f94c3c27e3eff0833ce6b0726a35a8626e3f09)
(k 7 12 0x23e74c2d010cf87a028aa44839154d9232474d455231308728e324c91b10e749fc9199ea38591f44e1f1d080a464683899474918abfc0ff4d33eb27f9029a87f19f27175353fc81438a320c8f255223dca30fe51a0489a3e914dc245384748174c3d2e4849aca60e129475470b1d2a1c3d9e14f0f1d28b24e779d24da5c4259e212cf4da8e46f5))
(br 86
(br 117
(k 6 10 0x20e87c9415293a7ca38f91f7fc74998871551d8fc648ca5e264c9878a949d197fc54978fe4951944d3e20f6744c43cbe2a18c4fa8e3f09)
(k 7 11 0x42c49a4651c549188724e2a9108f9fd92518439fca385a1f1d11541cfe50c454fea147d3621f2341c93a17154884bc7fa6ca51d12993a17153ec4c1fe2628e3a42e2a1ee9312f44cfeab488971ee5f22a859ee3dde6899fc454fe4b9471f4d8592b25d1229311f3f8b2c92168f87f83a050f090914593f41c46d0649a27153fa1e4244dc941327f49c55eeff))
(k 0 0 0x0)))))
(br 95
(br 121
(br 77
(k 6 7 0x46c84bdd0305ac0e3a4052584cfc2330b8d8e9464479af01818e924b097ba948ca3a3dd3f46e12cf)
(br 107
(k 5 7 0x4cd1b2ac19e99c6493819c428e764cc9dc0cd619e52a8e367f)
(k 7 11 0x12146c90c2c8d85b19e4f1fe071911f4660247c418d71985a8c518cf1269ec6c464e952a8e16404294cf92d0c6790e528a580c2c4cd4b1981c742943ec2def1303f8cf8cc0c92bde7623274c0cf78583a616a58d86b11352c2c8ca2692c6d2623250e17031338c9298395580a263a64a7f5582960292a267f0fa5299f192024e440a963289c2d4709)))
(br 129
(br 81
(k 6 8 0x204c9232474fa6bb04495ee1acef22e35e4a206769b809011df2d106809df1d85a9452925848a546452bbe3a465aecf)
(k 7 12 0x35c43a4444982678ff475de21c9185ad414329404d74260e216b56091d424d7678cf2367791d8584338a654a93112474c919cf71092251e475256bc054a9b12244d0912760c76666790b405332030710b3688799b043be3a41e12cfac8911831328683c24608ef67c75261f474a56488e933c2c49e4a41a7249e568eccc22509a690983c054aab))
(br 133
(br 81
(k 7 9 0xf544c7aa268304f6099e8ac743a63a64abc4751533d029b050c4e2a0de5253940bd48ebbd9e91112418ef678c923283404f52671db381ae2ec91330123699a0ea21927f09e831022e8ae7710656d4d809ae76a5)
(k 7 11 0x1431437b87bc5489296368328713236a198223a9167a0e49c83ccc419f444d273f90744d169105d41abe8e04d95e2770748976368310e4050748880c1deb339a83a47d9999c578778da0d4aab03e8d638abcf7528f760852abd1e474f513d74a3315122475274ca945594a7a9fec18d8ff13346e52f51297aabe0e93))
(k 7 12 0x2ca6a8324ca526a0839acee52f51593982a76d39ca4899a899a0e32d709b1af354650624a1750729a18d70c2679ce6627e3b9165d1554767e459c52709136938d7057aaca541a3a649ae7f13b8a89135d9e9b84a8c2848b938c12963277899a36a39fc4255e147472966635d098dc64ac8c14983e9eac14568e4954b2714783bbd56404f723ea51ee54cc98f8ff50c553713))))
(br 85
(br 96
(k 7 11 0x20cf52521de3eeb10b7a881c2493a654a6b0eb8f879c24f50932fa4aeb8384fa5285bad0643ca1c250b2868fbad4e40dde8713e3acee216f577a8c0559eca52575925505397a88790f3fd0c35c9c43e0243e7a47667192321ac779383b9fe8747258565418e87717e7aeb13daca1c4b61250512f52e85f47c41942264fa7f499092643b87f43d4f4307f4c9f41f53254c7d4b13)
(br 94
(k 7 11 0x1eb07212eb213152028f92e44c8794384c7dd64a519838579eb072261dc9b8fbacbb591077a90725a8ea2aef488233675542ed0ce983a0d5e21648687070a19665284c4c538591ea8e9e5093bc7dd7470ef47e4e4663a7aa1223699bd509839432aa43e870729294c7dd735)
(k 7 10 0x9b35c488fb1304d974839ac6ba8c49e8e3ad2713949644d5151af2528635c1c1ddd71f9792923e94c94a4c5627090f36b90352879a0647d0f3da950e35c9392c92a3a50d27a0a962607752c4cef35d468914a43dae42c49ca44cd4b252531589885c54448e24dc9612e9)))
(br 87
(br 117
(k 7 11 0x51a9c2527fcacb3c1e6a85887a16790b32942686830ea849132ca6c1370342d07049c0d37139489b41c35e531384ad48981760e7f2a50643c49c1d1e0eaa1c4d3635c1fece6ba0c83a568f1fe95a269b8a92108ea5a63a1c4e16c9)
(br 81
(k 7 12 0x8c9df131ae3253677c0d0b232778c9202bd4d8ef8581428131a9cd71928b89dc053735e069b3bcf72309b23274a9cd7849193be1646450c2c5e96764a6cef89c544190b47a942330b5382c9d30b4d9aecf)
(k 7 12 0x20e7f1de938fb211deb50fa23c3a5138e9f53211e5f318ea1f46b23d6b0b1435e92b324e98a89ea4274b249587174ad4f650ce96783a4f73da44648c991c844bc49cf4f791892ba4f6b581874ad4c91394b51d40a4249c7b4884092948d6d2f64850cc67b5ac8c77859246ce4a4e95a96d296b6d9ce964c56269b)))
(br 103
(br 90
(k 5 7 0x1ae42527030a78e897c1e12425aef3042e3f0943bac4264a4254e40c92c25ae42ddea3)
(k 7 10 0x424d749c0c5388fc7497c654a84845c1d096bbcc35c834392a43c799070b11639a554eeb1093d6167593747d0342d1e23e43c24f53ad4e778a9a6b190ff1b0833f8834951b0921227640a8e838c9df036ba8c798ef0ef48c7447846e327353c240b2ef4794e41bd546074c8e3a28deb0b0e947d1b518a33a5e7094d90f424539372b0a3539094dc7dd6bd))
(br 90
(k 6 9 0xe944e124254ef32128991353bac12f9fc05e60e292ba490a7b0181a6c80844c05e629606204a589844c041d68f92c251a1d691c7c44c05034d91340ddea3)
(k 7 11 0x54bac3a47f8191f75a6c8ea06454eb8488fbad034da8c549137593313345c248f8a1c7d0e8789f43e26eb5388b40c4d61eeb2524cc6c4a61e405e643e362644089fa394a51286267f1354961e8090f494929d68f226128d13294a262652981bbd46c1))))))))
(br 122
(br 94
(br 116
(br 133
(k 6 9 0x32d1350d1f043b2e4649d1f1472340dc53d08ddc6469c92b14723a0c345799e4fe722be56267072cdfe2cca391ca467838a95564cc7f2830f65822d83332861e6830f5984094138a94a0c8d471d)
(k 7 10 0x8395e89a8c99a7a8ea52282a1c3c0ef438eccd2989aac89a5620e8622c41d0d5b22f2b2531393817e1f5b22e33cac48e72a0a53134dacc8791d4a6267f889ca6a244c4b96667c3cff21e862470d50489ca433e1e7fc764e2053f2532312387b3d36cb))
(br 96
(k 7 10 0x25eab2cc91a8c599a68997c23e4689a36c315669996870877f88728e161fd0b0fe51b4e271d1de48da62b3239e88588369d062a1672716651c2c44e76d38ea643bd2724e77cbd0b9e848d972711b5599661bbc9192347ecb0b9c8eb0efa1aac77b0c918a79651e48d0fa1b2c5187b21e817bace6b09)
(br 76
(br 151
(k 6 10 0x46c44d275fbac91906488358eea3a584bc743b97243a8cb2cb0f74fc45e028eccd4b11f0fa18a377b0c32c8f48906d3)
(k 7 10 0x2467fa1a8a8f787b2c9ea3a948d38ac6c86a1e89a161171342d0f9190b34c48d4669ce529839594e46190f5188b5fc75298d92710f9ec8c8dca45f92342d0f51c74418ff48cd634d671511ba1a1693a470d65d6c52852a8c4a6268ab4c47906c38d85064294a8cd3839214a48105d218b347069ca60e8abfd967f))
(br 101
(br 156
(br 145
(k 5 7 0x12144c40a8c42ccf51dc41370f33c12d669f51d6c20335b39094051f2f)
(k 7 12 0x12f1b44d070f30f2ca49e820d7094365e46d071670b1a659c4e522ce3a19e59c2c89a1b2f16685c76d646c89ca489a1f1d087a670733cb32faca0442d1b44c97a2659358cf41d7e43d072830d3cd1c859213dd2e4347bc2c95a870f6790942c519ee3cc3d6613b999866991b51d9d0d242b383cd46191b34e0e2432743c89a42d33dd66ff))
(k 6 9 0x86d64f21372121a8da1f355c935848479669142459949744553521b593c867d0c8f0cf8592b8aa26599490743c43d9f1d1467b8f721f2f67c357271))
(br 131
(br 56
(k 6 9 0x17eab24611ec3aca6aa305f43e4250d15a488faacd330e7279133a1a3e34ca386ae46998655a5e898ab11ec35f91b30c9a9873b5191b2bc57b0cd328cb329)
(k 7 10 0x439eca39aae4172d39090b1474ad015cb4e8218659946b94266a21677a8c2cb4e525d0f22bd6656490a5f353bd860ea509e5a610f97b0c97b4d1e4a494c2c8d91a779014a5a7590efaca5234cefada5f2313b524725c861cecb23c856d872397cd54739))
(br 81
(br 156
(k 7 11 0x4dcbd3526b0b11342ce2b91018f8a089b23ed38ea535b8988fa8643ca1abca4afc5940dc457ad6528f79ad6e16b302ce9e8fa865fcd42ccbf93a3e812528ebbe16cf07bc3d0ba190f42e3e2947b29caf23e949be2643c4dd1f3390fa1c2c9ba8709b89291430b15e77a3f0115e67a3f0910b235664d9df0fad9134065f23)
(k 6 9 0x42444e531533cac85cc06c3230b243ce242449c8fcd57e61c0489c3cbaeb1723acb21d62cd6487a1a9aa3ab914347dd691ca4e20b95291f75cd5291355ca535511f90a7a9ac3cbb1b))
(k 4 7 0xbf02eae54a91a2ac314a4350b91a2ad3)))))))
(br 76
(br 142
(br 96
(k 7 11 0x8f1ad72c321e7fb2c358778997eab22687a8c3fd0f659565997e51c9c9e90e32ceb5faa49eab2519fe0ef432cc1ecee51c7e26d315924d56539661a6cb438d33ae260a1a4ccb3f8b345ccceb5f82cd9d470b)
(br 89
(k 7 14 0x2fc50c67b2e1ee924e698b2a322669a1652cff3ac75c3d13246a3257271fe89b4e4a24e858632361ea3658a949cd312243cbf0b74d6c939a61ff3342c85c3cd37492734c2e9ff0f65aac50e1e4cd0f749464064e549a6d7)
(br 97
(k 7 11 0x1aed323645e6644c77b2d1b8a99e43d177584194e659aea934c99946879aeef91d844397e0ff2b46ceb33d5e4cd153ac87b3d5648c87b3d721d667d0cd319e91bbd46590d72e9fe32d524fd233accfa188f29c7fb5da74b)
(k 6 10 0x48d461fc898ef51d6c25e3e7fcbda624c97c8c4b92351d6c87b3d96b914a14a7f8d91b2668da4ea533d5642c8da16a533d4613344c933f9471533d9646c89d0d2710651c2dd6bf))))
(br 148
(k 7 12 0x4387f6587f3dc87418ef1ac8f578359d54e4054641d1320e52e27470af34cd6ff5591b15251c1daec30559469f5541fd97478a851c2d9e226ab126a3b2c9fa2c559871b2bc859dea383913153072370b75afc7fa028385490785ccc89c9c4f97eeb05d4f9fed35591715222d2569c1daeb3)
(br 160
(br 105
(k 6 9 0x1394ac4893e4cccb95cb46199647d57211161668b1d6422e63f071828385d65c2c59a462ce4a2cd136594b44c91a3e2476792a8e0f011018390141d661064fccca3608a32cd9715)
(k 7 11 0x17eeb10d25f0f5cb2c8b9214cc47c3c87d2e5e6bb0c43c8ba1f3321ecf6190f65aac3055621abf75880c4c679d70f61880c4c559730f659fc2e489afdd614a47d83135581d65d92aac898d72acba55598609724555659c4d0f65c9c5c875cb57e1752332ce959824d96b91074994649d96bf3f8eb3a474875cb496cce0ebf21e93b2d5619c95a0c17cba9f455830b))
(k 6 10 0x47d2f4047f34c5990680c2c3ad7e61841ced5610f4068677b0cd39790f4045fa3ea93bcd36bc842ce163dcef34c5f95623d830b41869c1daf2d))))
(br 82
(br 116
(k 6 8 0x1232bb0b1c40ceab85c34389a644cd39287f1669b1570b34e1b411462a4679470b5591f4cca315651c2da612624e664ed470b5f93310f28e171705d879a6ab15b85b3d671d)
(br 96
(k 7 9 0x559c4ef42c899d685cb442ccf518bf758ef2fd4355832a8cf761cd410b41afdd62171751847d0c519ee899fcef61885a0c89c75a6b91134d51d6988310bac9f41de3b135591d3dd860e71d1352871d3f8fa41aad7ea9)
(br 81
(k 7 10 0x49489a1667a83391ae27d1733e4a21e85b3e72b320e4d901479de33daec321e23e0233c611d68da0485a457e185660bf26ce49c9842fc80b0e2e4bd9e4e50143d5671acc241fe026997e47cd342d664f90e4049988396a1a17f339a85fcce3b1b1872f1ee80c962eb9)
(k 7 10 0x1a6b89eeb325ec310f61c2443d864bcbf759a6b90a97b8a9ac9ae0d74d986a95f8bf22f595c8b925e8ab0c499862770942dd6bf47c6c1d633d1799b0e5e2a4b990855c6c20d72eb5f838aacb319ec315643b4c43d862fdd63ae1614e479d495a1da6b9a0875a1e89b0c3f9d6bf113599535faa420dd6404cf6196669ae6b307))))
(br 70
(br 142
(k 7 13 0x1a6b919e758809b53343ccf5cb0cb30b235d23448539fcef273233ac87b3d860cf26eb66bce566a316606b28e72b511328e72b32c8a309cc8cd651ad44e61e7f8ba51acd12548598d31fe765d0d34793e4b89727a9f9f9664bd4bad9ac3fcfe872165661ecf5cb2c67a26196cf878479970f10fa1a8e1633c97216d319629ccf3dc3c4f99e4da8eb613e85b4c2055965c3d5643daee9)
(br 154
(br 89
(k 6 9 0x10f1e42da1ef711733cab90c1c80a1e3ac55c3cf233c5599f0f90848c2cb885f1ccc367c3deecb22e43c85ce59e21f252468fa1e50e1739b8880c9491a3e27ccf85ce6b606b9da7c39b3daea3)
(k 7 10 0x21a3ad1e21e0ed309321e0e858a19fd2f286cf87843a5ecf86b2c3ae1e29cd70a775a3e361ef0d1722a463539560bab967c3d9643cd722e4ce1e75cbc9794355c860e22e83c046591741ceb33d4f0f1128391741d0f67b5d46c3))
(k 7 9 0x5d55c1c0598dc1d56e91073ac26e4b236ba8c44901478d60d651db5252c91342dd2cb0f744e3624713658eb2a43590eab8382cc048da4683b5d46c320e41d136589cc2d0712384a2e3ae0ed75182873948c2d0712e42d0769aac83b5dd2b3)))
(br 64
(br 148
(br 116
(k 5 7 0x65851c1c4197d51b3e16bf04fa8d33859ae4cc4fb4d56b3)
(br 101
(k 6 9 0x41c50d470b6790744dd6bf10b67828e17330675f9471b34e0eab0d62c8ff44c3fc268644c48e730993883aac7b946cf85ad4216cf519ee24e69c4d56b3)
(k 7 11 0x3ad7ec302cc4d563ac871de69c4d865988d8cf99aac46eae99b0c4f9aeeb1336189f75a157f071d66789cabe262367f42e0e53875aaccf1fdae4945587f3be36244af85c1c4d672cf0b24966a42d9e4fbad7e216cf35d6644cef4742bcef919d61575fcd4d33be0f012461579aafcd383b5d86a3)))
(br 142
(k 7 11 0x224cb304599a616653b0e1e0ef6730c55d0cd3898ab29cbf17eb385861c3c43a76305571318259c2d46156518d389ccc55a1a28d670b65ce4216a30fe4cdfe87887cf465a8e164ad1369aad820a360c2d7e26cd3146ad9830b03b8cf0f8590b69aad66e9)
(br 96
(k 6 11 0x13383a162ce1f4907f4cc1969dc8d9e8fa8e0e858f787ce45f90f618cb2fc7d20d9e33dae107998bf8dd5487d0d56216bf3dd6621e6b1eeb323675b5d4f09)
(k 7 11 0x45d4ec301c557333ae5e2ad6642c61ccc559871b3ad7f07156272ab85892ce59e525097590714e77c3c2772583a46267078bc04918bf8390967b5d8624a3dd674950f41e721273dd0653863adce616cf59a8c28ceb20e85a1acf5f899a1f0712587b3d564350f14643def7112528d3f3b10b5190d42c92c3deecf24e2972587aad66cb))))
(k 7 13 0x30c6998667ae4678bf548879a7230bf85a1ecf5cb2c196ff2cf135584bd0630dae53a1d13156bf5482cf0b3fcb3c4cfe87b2c879133fb0c9991361b4d72c11961395053f0b698859a741558cb1262ac9399c2d7ee901d315499571b15649b2c57833ccc33c6d561571b65c1c83825d453555bad7e2265397e2fd1f1b1563ae5e34e2615e759c4a95fc1c3f84b965563dcbf54b2d8729))))))
(br 138
(br 82
(br 116
(k 7 12 0x1131464cd2b559471572b6088324c2449f9da8d7f0b34c4da32859479384c957478990b1c49395ea934c38a7c85a46762bcd313e57c4c4794733c9e5634d1313669c8c69c1daeb32166984dd26585470b5f855c2d0f59c7493a764d8af099498adced46bf8581aca38ba25a6c9)
(br 96
(k 7 12 0x25e0833fc6c20e37335f84ae4e7f0773f8fa49e3f331f2b52968f9413ec3e26ab1ae21f19424d60993e4fe7d1521fdf2d78988329deec32a64c8d77c841a3a6bcbd1399b4c9d90135e9a4ecd79a9274d4ef17e9f22685a0c93a3f1d8488f9dc5f9ac226779746535a0c85a267d4c8bf47c34e4e61bbc3ec4c34cc238b5df2a3)
(br 131
(br 100
(k 5 7 0xa8cec28d5e2a6a35fbaca92265f9260999d9fd470b15e4194e4851e15e8323d46d3)
(br 76
(k 6 10 0x51c9d9d75543c08f2eb0e5e30c1de32b3898af1fc59bad7e19eb31199dafc9123277c0546156b316661cfc2a58675cbd2b90d342fd5228d21859a741)
(k 7 13 0x7593b51afc55accc317e10b9da26bf51966619a74d0fe2ce1621cd769d04428bf28c39a68b3242c30eb0733b59986a32366b8b330d332ae55d5b59666a39d8d775afe6b1902fe3609f2ce76bf4bdd689c648993361bbe9a3ac75afca30b3a8cbf2cdd7019ac24898d70aba0c4d662cc214e6eb33d7ea9)))
(br 141
(k 7 12 0x2ac64b4c95a3e11e6bb0e3234c9b9aec3869744dd86f717a2567f1f4d7618c34cc4c4990d35d8622439aa50913639b25d61cc8324c4de1a1fc9b92a32c3478a3c344362641aac7fa269311e20e1ac34cafc4f91f2335508f26e6e41a270d5e9864650d23284d54226471c63277a4456e127c8f91c6329f4757e2128f2fc419364dd255fc3434d1e5f9371f1371364919325aea3)
(br 146
(k 7 12 0x20ca7868a735b0c3fc3fc358621a8330dd6bf0ce87887c4ca6bde3269acc579335f85fbac87a6d195984d9de3be4e8924e77a644da4ec90ef0ef35c9d1264c8495a661672775afd8624ec31fe93b25a68f27693a263de3284875a26bf1138c9a6b34c92720287a6cd31a699a093b276611661a6b32fe774707157a3e8b9135f986d77c893bac1165161a6c8989b35c8f61b4d92a3)
(k 7 10 0x5fbacd322677a563291e3dd0143cfa2a7014acefaa8bf21f1949e1ac309b0894dc045f9366bc658626c711093253701135809f261c65d635c4dc8386b25a6132c3424f9779013245a9936717f1f232649f2d7212879f27d14d938c969c3626a3))))))
(br 100
(br 101
(k 7 12 0x10eff15aeb26c434fec30d325e5fa1e9b898ad2fdfe2fdd620e7b9ff6d435865516789828d864dd6c7f0eb549372f808265d7518f9d31d26a23e555355361abd1d64d926b59389917ee985a4447ea21079a9359eaf4a9428ff48c3f9530712fb3c4c4bd52147230eb1b9a843926b5226bf30e4f0da685f96a9b0755ac9e4a23ea909dc34fec31263192f2d4eb0c33c9fcea9b0794d85993a1d5b09)
(br 105
(k 6 9 0x7fa3ca30a35792956c1ce915e2bd130eb57c1d0a44c83186a74c91b1ae35e2707099a0cbd5a0ead70b61ee42af74954569138d9d31d)
(br 97
(k 6 9 0x1272a44da8c938d754889a8d0f4dab42a4f72fc6b94e29d36a3869410a34d9534d08554b5e271b2122b486afc48a128f35e4e0fe87ab442a8d372517e5192f35d5307)
(br 117
(k 7 11 0x8dc7d25085c1cd620e85216ad216a34184ae7a23b2b9792f89ab492a8d3649449947072460f31d49cad1eaf21247913216834c8738391f44d1b13693c943fa170751afc48d368d8a9838bf2364264a9b5188ea8d272a44992591a6d5ad7)
(k 7 11 0x17d13475d2af047656af7488da5e5361aad27697ba6269b24a539255f92229c26b07496127f5788baa29ac25ae4351d29a2fe6a8f8bf92c2536074d6cc64357e9b8982b73b57c1c4d8812449ba271d57ba616a3)))))
(br 94
(br 132
(k 7 12 0x137404ef137231225454d80c4c89a6a40536eb05fcdd860bf47d13a39748989186d3546434a33ac579d69f42c6c44d1ba68a3146c33ad019a8ab30ddf0707b9d47921a4be268cc8c9ea02ffa68eb0ff53453d67b8aa3352cc050a23f894a44aa7c28c04bacb157899135987fc0596205462ac16602cb4389ea2677ccc7f14247a8d86c1)
(br 142
(k 6 8 0x4aca699660c4cff23e51e269192b147b0c4e36226c334d82f90d397a362cc699bed61a661cbc5fb2e8e2f24d0af30cd397cf64644c65c051f25e32d7f554f5fe99)
(br 72
(k 7 12 0x47b0c26cef619d61f3273bc48d47a6c6626a30bf6181c5275fc642eb477c8f975c7cef1f2a48f9939de5363313518bf09dc657e8f9de3bd1989a8cc34cc6c42d46598b37f8a3a8cb38982e93319226ef6192925221abf2cd330b75c1c254f23ac3ae6b0728e85c4c46dfeef9482fecaaa8e47f913949c49388dafdfe284b389d363249ceb119899d628c792fe4f4710b89a4e75c8c77a324669aaabfd32cb)
(k 5 7 0x42a0e1c5960feff30d831910a60be42cc9eb2dfe20e7fd558699))))
(br 76
(br 142
(k 7 13 0x4f55ea377a26bf1137f9464ad0144dd6153012462cbbd872f1a60fec395a3e2acc32cc3b8fed38988730d46c124e519a62fdd6618d33bc7590f27b592725c54bacd328e462a4d3146ef24675a3ea5c9d2647c17553138785fcad13858d349cef21e69c4d1f7fb2c146bf2c2b310f59abe16e9)
(br 72
(k 7 11 0x89d1d2329aff1d644cf793a4c658ff24e8314151ea64364f135582ae36165972715f134990b276859df13216eb226505290e275a26f9a3c9d46bf0ab4191e21b473fd7e3fc31d052965886a9c3eafc8f0ff11c63a69663243cff3e5dec30e9226cb41e5244ceba6a3e1231d28cd1e9b133acff858f91263e68e7fd3424d2324649c2e9ae90ff2c90147d132ae824651394b2e4eb3)
(br 62
(k 7 12 0x2fc75cac30ccb7fbbc5b5968da5f1314775c1ce9186758eb8fa022fc939a68797f2f0fe51a1ec18990b34e0e0a380a1644da72307593a4c89a4e8587569bfd974108327d7e3ae5e4be7af911b499465984bc9f1fd5acb0ab28e8e20c7549afc9192637ace26196a934cef24e936192b41c27c7f4bd5acb2cc4368ebf75813e262bcab77b0c3ad5acb1ee579d6bf20e464d380acdff4d)
(k 6 11 0x559965f966ff11348d3b4ac8cd5d210e994c3d66af129485663fd475fbac80a2634e0e44cf79485fa3c92acdf2c3))))
(br 124
(br 96
(k 7 9 0x11f13eef44c534a28e926d721228dae49acc5191d5fa5647443dfe0d75740a1c939de7d89aac1f489c74d799946d31de43e7a2cdee3bc7f9df3323a3ec3c6b8fa7f898a721f13226d72264f5133ebbd46c3)
(k 7 12 0x8189aac2ae26a31562add6bf17e69849d2275a7d661af4b25675afd863acab2cc35dde24f099e877ccc49cba869fc3fabe264649b1fdeec3568a39de9f0baad0a3bbe2691b5c2ac93898a39028ca7d661af1926c44daeef61a45472509b3bc8f4999e25513558899de9f1263bc9b89c7546089c752644c898fb191223ebbd3ea35f853a8c9bbdc49428cad1ebf119475460be4da84204ff0d56c4d871b))
(br 64
(br 142
(k 6 8 0x4a50921289c6c3fd868d89e9872f84ab45b62684b04156b3146bf8585582ae7aa385afc85ace12e9)
(br 148
(k 7 10 0x7d4248487ba4426cef89c254725077b0d132b5221df253ac6b98256c4e132f17e6b848afcd78c9093fcd777a5613b18747b6bfc1876da3c26271b1d661966183136b8c13e8b30ef92a8c59986ad488ef09da8cc35fc6ceb1df1384c1c6b8d742d7e43c9b21ed711385a4e4da4566e9)
(k 7 10 0x1d7091273ad7e618ef84833ce3096b87f9d66bc646bc240cf5fc25aec342c6c5f946465662cdfe232a32ccd36b84ecab3890abf758a3215861aea31665fbacc384c1c619ae43c59b0cd78c84fa8cab30cb319e598a361b5e12c1)))
(k 7 12 0x83982bf15a60aac56982c320e49d0b89b2c65956e9049c1d7e23d8644c759fe0bf1b49d2628626bf30d9615649afdd29103dd869b3be4a30e0e3044993ecb28e6bb0e2709055c24899011ff294265ec356847d5661c246992b35d861aec355c9eccd0f89aa5821335fbbc85c4c3adfe4f64e49e3e46c56ccddf091861dd3d898ab33d2a4cceb5faa5961962ae1669b0449afdd31d)))))))
(br 134
(br 82
(br 133
(br 116
(k 7 10 0x46d1f46448506146cf26593410b59585fa0e434d0b31e651afe43650699672b15b59d1e9b2704fa56af3f9394ac57c8557130d328d5e2bcd328d661a73f8c82fabc49d2620d46bf3f8812ccbf33c5fa8d571d)
(k 7 12 0x2b71d49d132268b11f44eb73b14e2e63e7b8992d42bd06c92e5460852329975a0c49d32930c926e6e1d7435ca8d7f1b0b31720b94f8851733541d5d1b8c91f4b51b64a8e76172a3106bf173210835fc65d70711e0d6a75c8818b975c842e536f7106a36795640c90bac81a32a33dd661fc41cec4fd7741a268cbdc1fe76a313f5954d9d93b4e63b0305d215525c93b4b51d4c93b123378cbad7ef3))
(br 123
(br 121
(k 7 12 0x119599466994d25f594dce441890ae5360acc853651ae5a606f81a6c2eaca4d91f519fd7f3b017e6b174949bc65664ec26e6b175fc2424af91534d3fc4c07f5fcec3f97c3fbe65a2869ba267f908b942445cfef992846e9b392b25a69b378c89b86fa7a6c13e9aa795b43eb2a7978a717e1367514f5b3fc5c4d94e1fd7f1b22ea79662147b53c3e6ac3)
(k 7 10 0x17284c0c49c41ced72d307f0fea6c9d2f61a6432422e835cceda60c95fcec2fe7697a6e0617e2f6b69d9fca38992e6820ff477cc9626a3026d7f3b818a309ba0ace2669ba433cbf26e060ff131924db3c20c9db24fe4dafd460a39ca1e9b21e4ca9c3f9364c86720d0abf0c98182f907471f30f3fc4d871b))
(br 103
(br 116
(k 5 7 0xb6af24a28267adc3c35d4635e1f23092afd471b0fe388814d97e11d466770f59992f3)
(br 81
(k 6 11 0x599c44693620d0230cb338c249ba4a4d8819d67f1c49bb3941908831c49b97a241fc716b8f317eeb41a64418799fe762fc92a3e3646d36c9)
(k 7 12 0x216062567f1064dc3d862e446d0f4d88b1367f43d865d79cbc81895a8691b0ca1c0ceb4c887b0ca3c0e0e2a51918655d0d1f8d89b23254d1c50ca99d8b975d351d0c321e81ace762e5d6224b94dd942ca3f975366bb25e7210b31272d9193fa0c2d8ff2b2ae0611e2baa8cad433fb0cab1e69b8d90326461c6c176321fd861fd0647d2b4dbcdd6bf)))
(br 143
(br 105
(k 5 7 0x9094628c909468f64af446546b30c935e36838acc85e63cc3fb249db5d46b9)
(k 7 11 0xc93a536f30e23ce729299274a8c3ade64988d9fc8d9c546b909da7e9b7984dc4c35c93a76c93f9371b518730ba8c936f30bd3ccfea375afc226f97986ba24aca827151844ce34174889bcc38a8c518a32267f38ba57a2271b24a2e8799dd32eb10144cfea35faac83889c3cac943898a94657eeb7984fa3446936d70eb38c6546b3))
(k 7 11 0x7f4bd2193884cbe1ec3172eb0bf8484dd057303075c9d7e0a9a5a4ec397a6413741536265054d819230b993a1eeb11a4ecfe0a2b917ec94dc0e4a137231370312d93c4e5ea31ae4b9092346ba267f17e9b51897aa31d0c32ce1254890b0d934d0fe05b2eae4c94dd644c88929a6129ac94d94d54afe06246a307f4c97254c8496c4c22495a64fe4753554afdd6f3)))))
(br 154
(br 81
(br 100
(k 6 8 0x29e371d2969d880d2e4632e4e212cf8dd34538c3ad99635cb98f9078591b42ccb67ce4ad8f691887a3693ae63e474205968dc259f25)
(br 124
(k 5 8 0x3ad7e35ceb599731f1a657a122fd86f70bf849366ba3629c92afdd61745391586cf)
(k 7 12 0x75afcb3224598d730e0e30cd71f59f392722ccc342c641872321eeb809ee16ad71258dafc26de6b30871f49babb2c35c6bd455b9193d56cd78da9d9f0907599ed71236ba9e1226c8cbac799d70924644b5d6614ecf0eb53c2484a25868d067b0d1d8c867abceb3c851c75936f3679ee80d3459a0e67ce47b8a732c4d9d683678eb80a161242c85a3ef3246599d70116675c3d72bd)))
(br 101
(br 117
(k 5 8 0x8dc2447d7ab92e2a58cfac90f52c81599095657a79232870428feb95e90946502bf)
(k 7 13 0x1e4a916691091a173f43e3254c740febf679ee0bf67c6d0f13f87bde3243c2b30f7ba3552c323616b231665ec3e0248d2725e30d7f1b05d9ec3d9e33cb324e1674387af5ef092462fd9e1ec93b4c1fccf4ed59aba1e790fe870c33f8f34b9a72f4688db3d2f12f69a4493a3633c97a9a86619a67f0cf97c3d7ab917e2fc698fe878e84397ecf3de120f334e3e2fd9f3907f5f92797c95723dd86c9))
(br 121
(k 7 12 0x2e45991b34d7230cfe4256a30cb987cf44d96a2d4cf8490f11b8fb4d7223645ad5ae21ecf61cbc3e50935d6a43cd35c829e1ecf61a1c7c89b67afc17c495370f59852d0f848f948a9c87acd86f7186424f95988dd6d1908546b5d7252c4f95653af429e1e4050ba5accf214387a9cb54382f69a1d48152e4a6717242502850b98f88ca45092e4c2a59757eeb)
(k 6 11 0xf721ec31eed311f5fbac0a76bb4d1a678b934c848cf29caf5cbad7a3ad7e2fc538a787bdd8633cbf1725fbac3acd74693d23eb96497ad30eb5fb0d1f1b1727591f1d70b438c334e5e42cc33ad7f07))))
(br 90
(br 100
(k 6 9 0x24c6bbcc44d5a7488fbcdae9b067c6d2711f0b5793626c838f64499e8d6ba8c8e8cf9d91d0d6439eeb94689fa1f012268ec7d3644c33d471d8592322639926970935cb3e4ecb)
(br 124
(k 5 8 0xad0f61031356aac3ad1ebf0bd9393646a8c3ad7e2bc84bcc92bad46cf09b798a313646bce4af7)
(k 7 11 0xab24c8784867a4ccb5c851a24559d65993d798eb51851a4f1f4f597094081ac87448cf0d73d848a6913a8c8c935cbcc1266b21d72cb0711365984892c8d12a346c746594611e1acbf26de60b2815188ea5e2cccf93a0597391e628c913792f1471b14727a3a474d848b332ca0ab31307b2ceb2af065a5d232cc25d2bd)))
(br 146
(br 100
(k 6 10 0xcb30c21ec332d728d196424ea9b097619972724248d46d31e613683afd46136ad0974da4eb965897a26277659092351ae5a71f0d79393626d5e24287bcc8792f93b2d72cf)
(br 124
(k 7 11 0x3aca324e35d275194b49dd6b309b8d8a39388ed0c4cd1dd6bf11b28693bad7e49d1b24f0951b3c26de609f2054724e26911e70959851c2449a8e2bc34d4e6fada442b4f3489133ce127f618b30de3fb0cd3089cacfe97a4c5191ba0d1d72f7)
(k 7 12 0x12759bdc7baa251e42b9186678eb48830ccb3acba3ad267f5cd045f9462cc65cbc59902a32fe125c83ad26919470926451923659a6b92fc6990f34e26132eb5f86ba128d1ae9951ace3e2bcb90a735cb3848c34ca8c28e7f4cafc46ca35f8a349d0f59ba59f1d)))
(br 66
(br 124
(k 5 6 0xaf1eec322643deeb31f50912b7b90746e5a25ef39e869c1c9fa468cbcecab9)
(br 94
(br 92
(k 7 11 0x1fc79d94b2d0459ae2a09bc8fa0e17d3b43d6624ebf47dd61d6659fc79a6d9e2cc41a1ec334ceb10f3de3228ceb69bccde237170cf8da0e3ad0f2ca389fd973b23233d3628da6f325d6425c7f0f70f61881cec3dc3d663dc6725c2345d5992f0f27661a267f65837acd075189edc4a1a4f59505d7471d642d4633de723)
(k 7 10 0x1477bc64e9059ba62651d23579191ee99619d65508d34dd630e3216667a6c4dabdd210f74a6c33dd23a56669abc33cfe266420834cb3c59bde1ec324eeb2ad6475a4628ceba3832e5f3d8793b51d2f48de709))
(k 6 12 0x1d63ad6661824d7e2473b599874d3e90b1663dd961965995f1985c840bb1b61893659fc809aea3216eb0eb2e8d744ceb498a33ac419e76585d057299)))
(br 58
(br 170
(k 7 11 0xc31d6bf244758cb3ae9a12749b3c41a8eeb5fae433c65bac33ceb7990f17e7f49c5fbad97475caf433d7230c75afd3234cc3568c312667ae4265d6bf7985cb3c84972759ac47e7e75a1234d728719e0fea9465d6bf658f334d0b33dd31d07b698699ef2f61883a5e20e36af27e67ae6763cc8d9e667a6c8fb4dae848cb18665a5c65b3e4ec9)
(k 7 11 0xbd3e41a6d78fa4e90b243de9a11f79be45fa642654ec9192cba0a4497840992cb9ec2448da63dd867587bb0c9199f0334e5e216d3242eb839211f267bdc8fa4690b4c8f8cf9189990bade63dceb246759475e9932765ae46190334c879d6c35690b12e6985d2b5d73d1a65fa4c5cc8de62fdd223ea8cfc9199e5fc9c5464667c3c54a122b4bf8cbad971d))
(k 7 11 0x3ae1648d347597e35ceb5983ad2185acd5e61d642ce3e2ce16678bf2ced628cb337874accc3a38b33ad2728c48552cf49c744748d92b599a759578991467bc658647493d65d6bd0a357861a4ef7a68f330c35d5ad324e1fe1261b2e7e8390935c51abd9ec9)))))))
(br 142
(br 90
(br 101
(br 100
(k 6 11 0x7f9fc7c24d2e67bbc3ae5250d9e7781d74331a54a38fc3c14f3f10eeba1a46ff07f9089b24d2a51c2c1cc939f851d6d2f9195b11a1dd372f75c0443ceb4a8eb26e5f13)
(k 7 11 0x47d0b3fc8fa17130c1898cf3061610ec110e5fbacb37f90b40475c4c24cbf75bfcb3291fe4390110f3bd36a30eb7fa1d1a890809fd0b6090f67824cff0b0933f8c14952f0123e92a2659c3d1ab9028cf52659c87678ad8933ce7e7f49d021e67fcfc97a4c870a31fd5a812f60242c9189ed0c9ec2cb196727408288ba7f26d273f8f84bd0ca32f44ba4c438ba5191b49b3ddf09))
(br 81
(br 119
(k 5 7 0x11b8491b42d72a517a449732310b14a6bc6e12cf226f9)
(br 137
(k 6 9 0x12cab44a94bd11260845ea2b9528408b3517c9fc59859964c921e896ba34164f95e892c7d4a64a6c798b96091747cb3286730b)
(k 7 11 0x50ccf06bccd27798d733e468dc242cde650c9b91929325d70f0d703db5d929b126224eb64d0e5214ab32fca199252b5e6649c529f264d0d9f030496a2eb8485ea6c3264aeb1357594a5c936f387a171f1d6204711664952f75982598486ba34a54490b26d7240c479366bc8c6bbad9301)))
(br 121
(k 7 13 0x13f3e47c88f9fcbf130c128646be44f63eeb408f99a8c11c54aa71127c90144c5d2c88924a56be63e9b0958592b8183ace28b26a4a9ed4ecf13f43c4bc0d3622509759035c90119e80c0e423ac469362349b559830f89acc4a4b99e87b4959e224b98094b06b469033d11655cbccf071559020ba40cf51b0184b5c2f4e213eeb5982e91e7f4982ebe47caf4449035ca9536bf)
(br 96
(k 6 10 0xbf04a8fa9e88d9d5730b5fa4c4253e24a53a1c7ca559e212a18f9939cd7eeb23e21d4e22423e6ba1be626ab08d4488d2f612145722f42f9127c9728d42e262168124d7eb3)
(k 7 10 0x21e7f8d733d923fdf24bc9b27a9999f350ee319674384bac4d9662fd01528b31727cafd2648c9ca12a524d9f0313d2fd261de92a4cd72fc7792b3bd26cf8186b9ac952fdd71b13642c4aa6c85bbc48e87134989b3adae1033ad030923e59c2cd0d1f89be5562167cc4d66ad)))))
(br 82
(br 116
(k 7 12 0x234b3014f4338af55610d670f051bcd7e46567090a31394fde70f559a71f077cde36304bf2cde62ac4dbcca1ace1ecf14628d32678cf1064088cd8ce2a30ee339461dc77a8ce2ab5e89383bd0e3699a0c8dbcc11b3a9fe4e93133b39de574418e3670d7179da8d7e244a5a12af34c4e6baa30de33c3c272a3ab8919f9099982fce61f191a619e1eab598ab33c6999e831a68f1a667a9c24e6651afd830b)
(br 81
(br 143
(k 6 11 0x2133b43c3ebe46981aeb3a1c3cd3898bf304b90e25cc6617390c975838bae120e2eb44df32f1378ca7226602232b3879f242c87a6cd35cbcc2bf4b28677cce2632602132b32e4c9878a8bae1325)
(br 128
(k 7 12 0xa8c4c778894dc0c3bc9b2f49961c8c448d724ebf4c89b64bac2057e598b3216bf448c32cc3fa16bf4c972f308f59d7e42c289fd7235cbf4cb0405161a3c9b35ca5ace461aec32fcb37994b3ce2e4650923459d7e324b96b9fc35d865057e9b81891b0ddf25)
(k 7 12 0x135166273035fc2440d7ef316646d7e1925cb5cb3878d72963fafe072521e34d51928b306b9fc9f69a4af921c4c30df224ac384bbc3ad1e4d8f33ad7e598b3878a39c60617e8f2cc59c3c127848718cafd1e4e5ae52d3b1c5670392884c0ddecf08f6097226ef34e4206068bd0c4ddd699d9d7e50d5b4dc9bbcd6659c9c85fce632b38985ec24b94dddf0b)))
(br 96
(br 95
(k 6 10 0x93156cf81d5c1fd0342d262028fa4b090fe9923e3eaa5573311347cee35c85a4e9f20685d95062028fa665120467a028fc24f911e3eaa4e6eb)
(k 7 11 0x80bcc53bac758eb49441cae0620e16cf07cd0d4e1dc79a9e3eab2967fa16d314e6b869a9c619a6d792895c0d9e08f758bac380829e02f33acd38fcbc698799ac2666b3fb0ece2064187c953333baacc30ee5ca9e863ac30cd327c87336b83b9437c952ab34e3f13))
(br 121
(br 95
(k 7 11 0x2accf2171b0449fca967a16106488ff3b42c53eaa2b7654c95b9ccce321026b8fe0b655d3e333392873132479ae7f2768595235cfe772e603030d64ac6bcfcfe4ed374fe16425192323f9530147c89a3e8cc2cee0928e273a1a771942c92c259eeb)
(k 6 11 0x7c9a66b0717cc4c8190b02ea432b81a4c9b6790b69ae42e8d792a4223d21678eb04ca3dd65d1332180a26c30cf8189da87038091f05b496869dc3e26b3))
(br 76
(k 7 11 0x3b8b323ed35cc4c0ff4b61a26999273bc7f0b32d94355b3c8ca4e359275587fa5cce0650c50d9e99c647f86f81c9dd6bf06b94ecf95849c0d0b5fa271b05fc0e9624e49e96c31562566b6187749c895fbae02257036785cb4e3f2f)
(k 7 11 0x1759f2b0d3818d32bc93a063692242489325d60a2c94266667b0e5e4cc99b0c67c6c388fe224b94d8712444ee325b186849fd9e277090cf848c35cd2e67031092260693927998849ccb38f8546130367bad7f25))))))
(br 94
(br 74
(k 6 10 0x34ca31f234d72f319e11b679d6a31d6f33c847891a8e871b0cf0971faca46f37c9c414639c7e1223eeb34df2c112e43c99830a6e1e971027f93343b0596578cb42d9ee9)
(br 154
(k 6 8 0x799470b146c907f4bd72061b3e1ea38c9c451842d9ebf166a38c848dfe87b2ca38fce410f3aa1e3218665a1ca340612c1)
(k 7 10 0x11348c53937206a7438eb34e3ec1119918d32fe168788fa7b23304eb7f8eb89b2c204ff55885ccd0f3fd961fe85cfc9199f0f4dba4464b9325462e5e610f1921687ae4c90d65f8eb43bfd9642d0f28c758eb818ef879bc75a163be06c90bf21d963ae5eff4c8232b357c2c15f0b59bfdd21d6cb3041a665a1d8319196b919626e162accb7fba4eb55)))
(br 146
(br 100
(k 6 10 0x4aa6d336bc0c999013fcfe26e1ecb20649e6635d238793f266f93fb0c25cfe99b4c9192726df2a311fa88cb35e4e47d3611e8fc05a6eb)
(br 124
(k 6 9 0x2671949c8fbac51b5c4d89f51ae44cceb9e8eb09f8ccce2651acc819d62073d0ef22a8e5244c2f91e7f9de20443a4cff3fcf477a8e66c3)
(br 76
(k 6 8 0xd32067f887b5e7e43cb99188f75b0c3ad2335a3e12f433ae1e47ceb7fb2c18657c0cff15f0f9e83bc647fb4e26b3)
(k 7 12 0x34c57a4c425267faac3fd5646509498499ff272133343849c25d6cb13349ae4818793f8ff40eae206933fe66879033fd0f27b339f9134a4878b3194243fe66b960933918a1aa29ec25d6c31094650e23284a8dae3fd2921f190954d91f48cc14394709212eb6581fe667f8d78189ca334335e1f3d07fd0cd79c90343ca38c8aaa7acb84b044d9de84a33232a228c53cf632eb6196681))))
(br 74
(k 6 10 0x246d327c6bbe434c69a7daec12125487f27d7243ceb09b8798275c2502cb09b5191f758379b53307fa03574dcfd232768bbada63fcef44c43c7c4ec878fbad96c9)
(k 7 11 0xd33acc31fecb10b74acc7fa168190342e7e1971f75b244fcc13ad863fd9626675bfc4fceb65c3e5e29cb927e609d6c323e3be6675a16129a59fceb7fb2d0e34dd20a78cbac69b5c42d5e25e9369ae4878a19fc3fb4d0f3adfe4cd233ae26cb21e1d70f1af039e92f7790348c8783fd0e66f989b0eca75))))))
(br 146
(br 90
(br 82
(br 116
(k 5 8 0x12b35c5f9aef31af1328e79c24c9043d5713a0c7c7987f4ac26d7ef381a262cd0344e82f7)
(k 7 10 0x6b97eeb20689aac38acc2fdd61f28fc4d56c10cf978999cd7e09b5cc047ca12f733e061d640606bf24e84a06f759a3c93a9a35c7bacc819669b5c88f2fcb317f4d84847b3d9247cbf10949deeb37cbcc44c67bae1e8094d7989f4044dbcc43d36b321e46cfed75c8710e25d0cf389e74d84830a7c5f9664dbcdf233c30b5d92a3))
(br 100
(k 7 11 0x2b43a6269b136eb0fe4da8c212819ede6235d648d0142503075cbe12f34d8b90513d9d70951b5c758a723cd77981fd1f0951b3c75891c3dfe43cff8990723eff2668fc4d223ac51a3f070eb3d8eb0f136ff44d721dc679fc590679fc95288cf48a1c7b06b9ea260b28fa6cef979d467a4e2546b19ea33f89777a0612cb)
(br 124
(k 7 11 0x28e569e71307faacb3899ee67db4598f308f7bc0e4e2cdfe45dd62b48d9ee93bce269114622679a4c759e71f5f844e4e9f235663cceb2cd9eb917e8992344d4624e46ace8e05c9ac8f288af2ca8c93acd3e3dcb3102ab5687f2349fa6d33166f717e12f318ff3549d1e59b3de709)
(br 70
(k 7 11 0x799fe75a2479921599273acff41c799670f65ae43ad1e3cd5614e408f64384da2e5ef30cf8d8cf1ede633dd6a36b86ba8cf759c247486b758891965989823dd2596b91314e5992f44daef325e166f77f8592ce26cb24621e91b2dfe6b8ff59ba52247c75a3c79a3eab0f31ecc1899ee26d46b32067984dc0cf343a5e2acb340c59d9e2620481a6a12ece711365951b5e1329)
(k 7 11 0x35c65bfd1317e89a86eb3a40fe3ad36cb4992f44d57090ff3ad121666b99eeb0cf2bc1c59ed78d90135dd6a32024bd3d5585197f391d70f67b2c6794e5f8a11ad96598716bbce1219679c4c3fa4416643d96639a9033cc679651747539855174509d50ecb3fc265281)))))
(br 100
(k 7 10 0x206af3fc83b0d133ac879d6a593316475d0c758eb99b5e265507f26d4626dd612e7f23e9b11f4dbad960ef478a69eceba19e4839f27596586206619d6799fc61bbc79a4675a6daf092063e5863fd9645c6199743758a330ceb0978fb2e4e0879ec973ae87010959f8c71f4d859dd71f40c8fbfc28297bad1e3fceb8f849ccdaf072668fc4da6b9)
(br 124
(k 7 13 0x1df093ac51b5c7ba6675a1223e57c4ca324e49bdd22b311b1ff03898454254649cef1de0d677d0cd73f87f93c4c3f82ec25dea3999030ea49c8e35cbb099e8379463fa6c8c936a10fe419095387f4dd0c3dacdeec309b7b89313ea36b8eb2866b91e226751ae35e265d3fccc29c9b22e7fa1bdd86b9)
(k 7 12 0x24d4225cb24db2c3de8e44cf7498f77f9133de46c3091a8c91c4d861dec32cd221fc659669b0a311d862668728d96ef84a04167133de521fe75cbd133dc8386b75d4c23dd7271ee43cf77f8a19a677898d37588fbae4ecb129898d31a693d35eeb3488eb30c3fb2c3fcd689b4c83869cf5fe898d37bd357299))))
(br 150
(br 82
(br 170
(k 6 9 0x4ed278cbcc8b8ef8d93b3051b28ea7a4e9dbce330327646636465e70b067a2e3242dd642cc925e5f867a0d0151c667707)
(k 7 12 0x3e51920e8dae46084d98546205e7090a37ba16799de23cb3808a33ce3f2705526c7ca126b1c63eeb0613b8f742c9f2168cc044cbcc69b24d63043fbccbe17d634049f232f338c4c38db42e42ce767c9c60e41c8f91983a7c5cc04808b3858d38fce546106a3202c334d8242d2b0bf85a0c46587014c830d1e599c447a8659c2447ce2f90b393a328588f69a65e665))
(br 74
(k 7 13 0x10744ceb2261ad4375b24798ef8da3e83be48d99628c8f47e0eb915948a12101289d6a314623da70721683b2d721ec42d1f75a0e6797475936511e593610c98991b41cf95782ab24f975875c1cf31e664b2e123ac649f31b1a70725664b2d7285212c115e32c91a6caf89a12e9)
(br 154
(k 7 10 0x119075c7d96b90a35c92b47e4e47dd70b16648d1b518cb25eadb4c9996651ced72484a3233334ec519226795599d64b96185197f2910ac9146a196617e3eb975c1c3dd9632cf341c519d64059683d9c3deb61e6f78ca0eb350d0a3ccc1107619077592365d9c65923519d7430cb3cdee28ceb83acccb09)
(br 66
(k 7 11 0x166679f2a31961e6593a4c94dc4c325363f841eb24151abc5982ce32f3819194a48c9a759839597cb0c32cf341cc92a847da707acbac465ee32cf33f8c93ce663bc8151c9f136f3226c951879c4d1f75c2483a0621755958f94ad130f9a3c1d061d665dc4a3d06021075791b5fbac899138da0ed32268f9d67ca0ea322647e0eba90baab2d92b9)
(k 5 6 0x83d648c91941eb2c3107acbac81a162cceb518a3c2d96b9)))))
(br 132
(br 131
(k 7 10 0x276f30479435b51c8c91c3c1868f51c6c51996565e63ce2e43c22d4eada8e47010cb4a9465fca459d4f46d462855628c6b0f643a85962870f07947a8c31afcaca92286b6176872f10e5f86b5188b47d9d862fd6733)
(br 119
(k 5 7 0xa310f1422ca8d82c30a513e48942cf51c6c8c8c1879014f4a4a7a50cce4e4f4c114650b3e36cb)
(br 128
(k 6 10 0x4d91e85a9414e4db0e87233ac8cacc618a33dd66c10eb5f8a7a191749d2347817c9b7bc8c26dee51c5d2759bcc28e164cc4b9467ba1f431eeb38c840ace4e13e87a8ca18d618c6547cbe46cb)
(k 7 10 0x4f4bf61a3c273333de463de16294cf8da8c50d5621ea7618f759b0467a164e6660a1b0e672f4f61e4cc59a4459a6625cc12ce870f7bb2c679672fe1611ecf2fe361670b33e1e14360a9c9e8b930e5ecb19ebf998a72fc9b97e4dd9e9b19e6091e50b2c9185f8b88529ccb87acdeef3))))
(br 128
(br 92
(k 7 10 0xa52b6b3167adc8c75cbc9d96625f0f6182551e5f69851c7dd7071214b8b31669b5191f2429728c2560e484a391a3da6485230f6254ba42c7dd6f317e5191fad92120e75c7cfe10a4fd331336997cba87d64518c8919870f28c3da5c8fbae5ecb)
(k 7 12 0x10222f3338a8c6590f3dd66245a6ff21e9992240b0c579fe618b31ff074882cceb48b2d07948b6922c30c32cc60b4c7bb2eae87922ff8c865936b320eaf1a63dd0f65bfc8b8d328c6994733839073061ec320eebac9645295e20e1854a20a8c8fb2dd6c9))
(br 140
(br 127
(k 6 10 0xc325ca50a5619a68521630e3646d39215a70718669a1e30cb37bb040bf4898707306364f52f485a62ce1e1cc87a9cc31438787748acdeecb)
(k 7 10 0x10b17e59947071e651879afc87a3617e7199a8e0e0e260a72394848d9e64cd1b1ad46bf85a94699461a6f31a6cb166a39d8a3272d316646d473b838a3136f3079c7d2e8395967b2c799216590b51ace1eb923646d9e4ec388a322cba48847a8c8b1427b79d6666214c110751ca49e9070bacb9787b304a551ccc2670732c8399671306b2cf2863054e59959182a113facd0c0f638d6686b365bde1ec3))
(k 7 11 0x34cb34f9de166560eb2ccaeda48ca430d82166ff30ceb2e59632ca53ac1fd96b98f8c377c3c1fd72182ff3acef0ff65a46530b1d64cd1f64830cd347967330ff0b0c975c7d722fc8da8cb30bf99996599a6ff0e22c82accc2ad0f3917f2b0c1439470fac8a32fd22c317e908594ac2fb250fac85d17e7148bae5307)))))))))))
(br 103
(br 94
(br 81
(br 119
(k 7 14 0x1ec22b4b80c8c151aca03278e88ec1461c1c22a9aa46c69ca3b099989cbd4305ea13634d464f0191b2c3563284a3b030e95290103ccc535b1a473326691c54a8ca458e47397a86092d4c5358ba3f6325a183579ac047aa6b39849432329c9d33327274c8ca58ec2c4da4e11a428fa52a7c9126a2c67d4fc561213284a944dd39489154da84a8be63b1b)
(br 77
(br 141
(k 6 12 0xa5adc3486a0a43e6b1f0851c61a2133513784b550508b9bc35e68e9935123215387cd484c163f290da25485878490fad5254857988564cf49b96322e3e8e90913252c359315)
(br 121
(k 6 10 0x91a4f010eb56e470d1499bc2c80a4f1f08ea6b1f809378691f4143e88fa78a5255058fc064e0952bc7e1e8b12f868a58cbdc4dc6d12f4de1a615291925e26f3593c05aa26a93c050b09)
(br 133
(k 7 9 0x40a5a7b891216126311f489238e88ed2c57917270919ac2602d51232963a262f523ea1c161ee9080a45099a848cd4319332310980a05aa47c8fdac8fcd4a996629d1f4dd17237a90f25a4248b35c048b9168352ce420485318a510246881a99661c516f59c90d47430bd5d2c9)
(k 7 11 0x1010f5296031743c809019d90142431a1245c9e3e10a7b98c8b87b2c29452a2ac986832dea5b5276aa446ac747a94a42b2612116cb15b50d1f4f5eb391eae9878f522c4b54a0409beb6b37ace426b09429eacb212459274244090aaf59b560323032d931f84845b2c57d0c22e731f8790f15387a2f398689a9928488d256a31f2a3232730f212a8a4e50e1f5312747e721ad1f97a2e02eb))))
(br 133
(br 82
(br 65
(k 6 10 0x4ce334f11684cdc5f90d4049ac669e43501466869bce44166ec1266455ea4b464c56770720ab28711a6a2e9)
(k 7 11 0xa5a4e8da54809013252a4d5394c496935193154b6968dcecd70708e9c6a241e2a1923052d34cec84a050580a3c40846e3a3de76939c51e20442c049c93575a4e9d9c4d611b3892b1d26ef309a454e24ab244b67693c04febf09121c9ca2c9a08f9ca0457a4e4d4479d9ae0215e6b21a8aa0b2709135c74e2b3))
(br 100
(k 6 9 0x19dd223e8619d436583cc549388d8eb2c98ba4d2f51674197eeb12a8e826a566a8a88f9ac8f20c33c1c98a869aa12cb7aa4442842ba422a6b9dc1d662654eaf)
(br 154
(k 7 11 0x102a70b34682cd0235c050b0904fba52af51024e6ba2fc55e6e8315b59c04405024fb2e1220c79a72bf759f450a0a1fd1921ec19890f182830cb2ce130140a1c4aa023a5074184048345a04852554e2029ca0420ee2ada028559abc2fc83948bf23e7aacd371057aa0c839eacbb890959420c5f9ac8f84c0419d96424672bd061c57e49d1f29ad8794aa3291)
(br 145
(k 7 12 0x35662af10153bac8f880d35aa8ac247496a8a8911226912257a65ab1d11a59d491c96a264690911f672848f23498c53906a4a12475719c8e6ba43ca0a7b0127a22d53b2abb3940874c7422e9684c043aca75091f45ce4d6f5)
(k 7 10 0x2bc5fbac478914057e4dd0643d0127d97091378a91f9e96343c878e66247e72f51058f8a724e43e62b322a829aa835784aa032d4549cc35d627265c04d52628fc151584927454426628aa52910a732e628fc3c9390941e53010839b9415963e9491fb5ce5ea81)))))
(br 140
(k 7 11 0x40c405aa4d522207275282554e59c0d5e45d032fc424f3529233de6a6b61d6c30e4641cd58189126ea530de68b115356023561211580c1c48a02bf6183eb549130ca8a1220d824065aa5799591e7452548397e38a9440612d581cec4a84a8e2bf528c34266a6a8839ac38afc3892a9f8ac6c918818488dad691a1315489452033506b48c5586cb)
(br 70
(br 117
(k 6 8 0x1c49540422e0245e1286a0c48d0650e1e435e647d4380a9c90a3a1e4c99a93d123b3a6b317a96749c9ac3c9ac7e0223e6f4d4428f24cc8e1acb)
(k 7 12 0x9d90191b2c4190559907405969116aa28854e4e99a88f8fa9f43d016a86ac0507819011279b93583935809f4419cde63249ac1c4dce68f29e37091093dcd645886c8d070e622e770f65bd41ac8f1e687cd49ac060e297013cca5c3c79a1f1b5388ec344d4cf0720e91c049a833c1d16b3c3d96c3))
(br 63
(k 7 12 0x4550d93a2eeb093a2de622aa530e3646c80b0e868f04352d9da9602475e621aa58d838c74f314a4cc058624f0124e46e6f0d75afc579e61159da94af8dc1c2028521c43537ac8879a9f61213b86a2ac941c9dc3dea10a9ac351b143b3c3dd624f0143d86cb)
(br 56
(br 154
(k 6 9 0x81122544f7529ac49e021ac60ced4af323a21a87d15eacb22a4554a47d0d93a3b1b202529074892942b0c22c3e922cb8f92714e65c8c1936765c3c648831f8082154e65ce61aeb)
(k 7 9 0x46d22c323646d5e514856188546d1f48dd70d21e43dd643d96f510d75a2e122cb879012a30d91897c0606436371d236415e621aeb418f322a86c6c14a6b80c0d1e434e909182bcd6612f80bad0320a8ac6d7e1ea4763f0f414205ea246993262a82c040f5324095942c359727))
(k 7 11 0x80bacf3101a5ab622b378da3c405d6bf26e3ce02adacc8290f4045a90b0dac848c050da38651228f255920a69f5eb09091478fb0110e564e93ec3646cb14e214912128386b80d2e460b3809f42ce02912b6c3798579870721261a3c1e49557986a78d84292abf7589510ac3084a0ec925f01409428723a4f87945529878a190fa5966027d03ec8d0f41e528a88f25e7d80a459735))))))))
(br 87
(br 89
(k 7 11 0x12221696123b2a2a94d14e3351459d88b90c6419315486970b01e52742cad3e404854d879203030d6464f32312191c2d32d513510a9b20e28a7187a640e241c36a2a59588109f9aa143250a52c847a99252c3e16e9)
(k 7 9 0x354a72430708b8589f2947ca548593540e56d541bac46532488a53a40e3354652307418a521415465296329953b0ca187320a90a0c4a9ee90c8c3f92290d0daa1ccc91571ee568310f4188564d0dd214380c8c86c6c85b55d69b))
(br 90
(k 7 12 0x212a72fd0708f2fe3a20e6b23ca75288f2fca784bcc798d53b86a9e71f4f820616c13541a61a84a16f3143859aa870f9609e695538f35fbac759160f785a12914787523ef312a73087bd666399e67f0878e90d7590f48dea8d11d49e028293384bbd2e42487a16f510f3cd1aeb53b2c42d162443dd1e0ce34c2d16a57984fc25aa10e4a50945a8596b3)
(br 96
(k 7 11 0x26a2471d439d6cb08b83840e566747822e570f3ad060678cc5446c144b91687cd59677b0c0839ba2c82907415d28f61a9412774a0d4a2133348c85a464abd59643c3984d616f335c7c7aa1213591a1e02cb75a7c528878e945a95e6424f56590343c8ca5d8640425603350e612d4768673a58811099aa14959ec2dd6a7)
(br 75
(br 101
(k 7 10 0x20a8d1ee46d3582a142161e9521e3be4e12b0f27b0941666244b921a8fbade61d70126b0d29f27123193be469f18612179bac80a0a87b0d1a50d1b2461d4c98d9431eb2387ba4214a1a46e987a5536a711f87a0a8492330e1a2468710e90b0e323f90d2470913579bdca19e61a5ab050612a8da424eae94d899c25dea1)
(k 7 11 0x29c4d94e1072f4c8a76abac5388f11f2b07995a9e3623c9b10d95a0c21a758da9dd2c309da9606405051d70d07ba1b5124f0152a3e560d6eb0eb80a9421aeb35ae63e294234f6b923695b0c1ec6b9e86b90bad4e20a86c6c74c3c49e0a4be1a4142aba61e434a2a4f197bd0c5c9d27b85cbde0a435274fc5cbde032b1d22e61a254869aa49ceb9ac860220221573631732182c7d36f3))
(k 6 9 0x10179a0d4abf0f38f97e0f380c9c4a9e684a033565a7c4d5158d87a92b0f17f0925e5fc059647484a0335799aa9b))))))
(br 106
(br 89
(br 84
(k 7 10 0x20ac712785a06a513d2693d2eabc4685d9ec3c8c91a26882a12a34d8a6935191d30912128c9b2d52bcc22c2eb1c26a8d360f68b0a197606935788a90b43d12e95281b45d82a1ef326e1b54e26c2c1744d1b6570343c7411727798af8388d1172b8791908b3c88b43cae06d7)
(br 90
(k 7 10 0x21e81a17592068911a4051d85a949a8a322e4e40ca322d1ad707d80a0e1299ec3d074165614a499472781845cac3ec04348e243c7616af0c62263a5343e8a344c764e0aba263b0185879c148f8288b3358089f35c591ae6992a8d1b09)
(br 87
(k 7 10 0x10706b3ec3c96a3a1ac9b3ec8c40490cae4e1f6330321e2432b969238e8c7079acc3c48d3780a8cfb0b01e66b3d87a0e4ad2741e4613d2ac66064ac1365656e1e55c989eb0f4197428d0657448d0655cbf3d879f40f34387887638a1a0ca74dd471d85a848c9461c51981919233213a65621f1910a4586941c84e910680a8e16a5)
(br 99
(k 6 9 0x91c76029b05d2a8851e48ec2d3643c474f29cc2deaa11018191919d0185919404476028cc2de640ca4c2c8ec06422171d43c56c3088f3b42e32f3216213234dc0546a5)
(k 7 9 0x879236ba34202794b5eb0b24e26e8b918f30f30185a6c85843d070b7a8f34d88cc0daea121e1170f1170113e4d6028192343d2779c251a4042032784bcd361e68e9348e9174750f7a896a3b51456328316d9a93ba693b8ec0616a5)))))
(br 90
(br 142
(k 7 12 0x7d21e85d443ecf4519ae53996818ef85ce479a028786b9230181843a8455a461632ca194348aaca32566bc0e8e404819fd27291034b94a5592632c81a4d0e51c9382852c2c3bd27035f9351fd0b236ef51a24488ea32cbf23d6744923032cfb2f9a8d732e4ef340c1ad470b80a3f0914621d051166bc0e5620af310943baccb10953996a38f82955621d470b1129ec0ddea9)
(br 158
(k 6 10 0x4f95651c7c46a9c53946cb878a329e16eb11a1f60a0fb350694691305558a3146877588dc15e624e779528b08d9291b77a8e06d7)
(k 7 12 0x3cc85bac7791554b5c41e12758a53cceb2aca36bd3480855b5e0a1ae65c3c94c1c3ce0f09197019a80b6a36b9970111595d364e294af2ac32e02a3858a5206d7779f465844c9451c054a146a747c8188725e6b79c1e124248788f29e1325758978a782bcc81a12eb05d82aac818592260246e0a236a747d370f39ac048194f2584a8dae8d)))
(br 96
(br 117
(k 7 11 0x4d67aaf1471f0832563a284959e88ca4b6d1127a90f1d13548ece21ea73d51b5c4a8a95191924651aa67aa7139476322328f2a48cabe5646492a32af11a3ce32a36bc0c57956548d71531f4387d46453aa441a3e20d3726b256ba3547091395189ba8c9bc751e2ac254d6a38f879cb41e69526cf41b50e2254622c734ac754f0b)
(br 121
(k 7 10 0x2a451a1ea710e5f95241c36a1d4f0920e53417f3b85cb63229cbf12643cd645c1e1212b8188b0da8385d463a4d42fe334d1162770349e3215481a4e6b4c8a784c7602a502fe3303206499170152883a128b5491b5388d11b194143e9070312347e6a40e3293c0546d7)
(k 7 12 0x6b90912a4ad26d7548d73bc0e6bf1532b8e91d6ba4d4a41c38b5d5f0317e7784c8d284a344950946c043ea13193bdae29cbf3bc9285d1f48d9a846c94ef81a0a23612d78d8ef14a849ea8343c2957e2fd2a10e6d538872948bbd5071d10e4a8578fb234c91f1ad1a475353bd4b0185a8c17e83a3e6d4491a28cbf3e83ecd5ea26b0b41d5e43d0310347877c2d06a308f20e162028f2128381afd4aab)))
(br 95
(k 7 12 0x1f49b3d4103779752221681bbcfb1d11981b5c1f61624e40c2d226b90108fce52d49d1d3692d40c2d3699081a171d77879a4e1e63b0b4d81e63b0b7a91b40dae952120fe4dc26363cd0935c84a3719404ef8188ad74779214650129e9bce4db4d0ef4891f7993b41cb4348fa4ed3953d06488ef44c7616a5)
(k 7 14 0x21e571d77808f2254a43c7616ef51895a0a85a128f79879849cae0684a3dd62561dea326e4ad0c3c92b238ec2d363ac48c3da8d2b12280923474eb4385a6d5e12214b1d80c2c4e51a4a84ac752228651a466a28c672454a12343425d71f08cabe072b0a1a463a146919a8a3528969013cc741dc7d2263aa581bbd56c7)))))
(br 90
(br 101
(br 142
(br 100
(k 5 9 0x24c49cbd210869c491893d8602849f52e8712529e1e85a54858897590b46c86c24e62350ea3)
(br 70
(k 6 12 0x6f1829321e1668b3ae0206780a0b2746c59a870f5597443d6646d265389348c45bcd2e0d2a7759ac8d92679a1629e1e950f322d4e14c9abcc29a1b234ba1c4a50f19cd259d0d405d61127c99d0ea3)
(br 58
(k 6 9 0xef42c29c9739d0c3f95285bcc4166624497a1d1c4cc4bbce5e29d7e12ef343cd4538eb4f52e2129743c8c75a4e3e493c2482c6cfe2670513d8dc25de4155293)
(k 7 11 0x1534721c4492a3ea4c167acaacfa4592a284a343895c9cef2a5265d1152263687848a4d0f3ccfe24ca30511752733146455271b77be4549de43e86858973ac54c3c8d8a9878baaba38999e67d0eb3cd528b2542ccab2ea441df618f92279a1687ac90b426464250d109508a3176367f05ccce0a27b1b84bbc8493d86aa52669))))
(br 122
(k 6 9 0x1574e67b0b10151880a8cf785a344b893a5cb242d2780897112ab24e8113d564d2448b35ca361f05077c249e8fa46c3c91c352e42d4e43c9ea1b4321286c9c87a1a8d08d34c2d46c9)
(k 7 12 0x3e5053269a10335125399e7051273bd0e3eb267a1c4519cc919e68703ea8e363ccfef91274b94654b261b09024e9764c3d1a13546aac8d9ee9310e7c9272764392b7ba35929786846a3c9523619d2a20295c9d1b0e70f46aac1532b7ba362023a9fc7329a3bc8dcae7a8699e4e932661652649e020fb332361e23495c9de69782ae443e4e0b91a52a51c3d1a0e20bb3d53552c98a880a8c51a3446be61aeb)))
(br 121
(br 134
(br 107
(k 6 10 0x29636a324664a5e82909325468d1164f45cc14bf8d8872fdd608b8fa5f39324919d709212234a54488964c6d473517e59838a1d161164de36a532546a9)
(br 117
(k 6 9 0x694d44d53e4754e8d063cdd1e48d372871f4ac46cf54e8721638937478811a48d53a8c4761613751a9552bf)
(k 7 9 0x893e453a0238aa49ca6aacc2c9c88d91739448599c5521ee8f2066392145acc448bf2cd522cd92a39da947b97ead9359d84bcd75b1665fcee3a21c0d7019aaa2a3918a7152bf8dc240a595bdd1e4f8a93dc54c0d3b2067bc2d0e2067bcac469531b4990326a9f10e5f90f46e0aa908d9d87d2351e53a5cf6b9)))
(br 142
(br 128
(k 7 11 0x459f42247d93a4c85a4e5c9525d056d2ed729e1224e935c8d72fd527512e51829cb3a594629e5f099a9092a48b2cc52d5184a8e46296b921240d725d305268d0b3175520fb2b0ba6b2cd7229c85afc27f0338ace12a5)
(k 7 11 0x24c7b12749c6c54a2c53b0454a662b249db6524a449ae493d667b0518e40d6623c71254a745c2c49d3f46d7222ceb2b6b38791b1264394624d7f394a6060b393a4d357c859d1e599ae8d1af270a33ad4e6b8a35997f3584c9445a7e93846a54b92ce71276ada7c59ce2a314375a9c45ace1e4fc2e4bb752b2c114a9ece6171f))
(br 130
(k 7 9 0xfa4ad4a8f0e23ea9a4954d52acc90a3ea791b0ce2dcad1f24a3ea9a9eace4eb90f6103a5a368d5391b5f88d49d670914b40e1290a3e5b48494a8d0a32e8fa1176d1470946cd63624a8da8c4de9a52c959ea2e4ed7)
(k 7 10 0x2964e8381fd1e6b97e5d84d346b9720bf35d03358490964cf422440676c95288da3f2714e7b2067bacd72146c940c6494f0f75851c1dae28c75a9c21d46146eb538f68f12f3586b4f88b5389aa9d46d708b1edee51ace128d))))
(br 81
(br 117
(br 107
(k 6 9 0x1f492a730d9aa044ab24a693540e3a20246e1244a04a5869c484864c250d8daa453a3e7a834b264a496064a464c9460c76022a32f475351239ac961212346e1244cd61a8d)
(k 7 12 0x296730b23a529c42c8ce4f89acbe028d14ac921a11b254f90309f5292a4264b1f08b4254b378e90b425922730b49c9c9352364b1f0c931a074380a3c4261a7c885952698e84963a6946a9c80a1640442e730d9a9f224a9f4054a10b45912690e244a963abf))
(br 133
(k 6 9 0x414599053260eaf21e80884bbe2a32464ce61aa527a529018388d2ba86a967219caf11e5994f3964bd429eae29c8f0bb29a18c94dca7084a3c8b2254aef8d856e1a8f9aca73be731d)
(br 141
(br 107
(k 7 13 0x8d324a511b0926a2955207d9ecd4c984c543252a928ef84943494ef81c74287295351d388fe43d514951b050d214e4dc7d29e1244cd50214f3522592204a5324fe1a422b092266a8129444a4ec9388544e28929d1a23438a9438b25530d)
(k 7 12 0x13e4dd9226e38a7cc946a3c8e93ebf1378e992a71f24f5378ebbc4163e838f927b1d779f4388928719bc744266e9f1258487186b251e224a9112c929a4566b0903ec553e24a86a3d933b8391d27d7e4541f62b092131d77a94868fa43509388c910d38c754eaf))
(k 7 9 0x1ae6494b3521a425922770d529098e9c4a912584901325168d1664355e0a94261aa58084256653c35922cca715e52846acd932524e30687010ab84bbe3a1df1d41c9492764c943da4eaf12792c244960a2128d8eb05af03))))
(br 96
(k 7 11 0x1de4692b1ded78284ac716bc9d0b8e883a35270303be133d2871d42c5292b8ec0cd611f2b41d1f12b8ed0c4d51247c2c959df0382aac36880a3cab27cd74690b7a88b24c5388d499ac24c9f8f8a5479ae42d4e8712b47df2952060d28b85afe3aeb)
(br 131
(k 6 8 0x10922dde282933261b0315e4841c687058d90914aef43606ab15246a166b88d19246c842a5170587a06434a190da2c1482c2d5eb3)
(k 7 12 0x5d2048d938b952cadeeb31ae224ef528a57b85992655c9c8ea0aef84c0c8688ec05094366a405034364e23a86d4481c251aeb17e7789ec15ae3bd26046a5c93216a79e9ac9521686afdd629493b5c528b9294738ea4c20a5d0ea2ec75220ea40cbb1d3e4a1ac647c2ecae4f055c90343481a1b21127a1a3e49e5705528318b933c15aeab020449a361b3d358f94a8735fbad1f1b))))))
(br 82
(br 142
(br 96
(br 133
(k 6 8 0x4aa3ca713340d1eab0e9478751b54e8b12a4043fae509828670f3999fc8ca6e46686eb5f92b50c1cc8b3abcdd28312a1f4955f89f1d29506935c051e2634f50c8acdd06a3)
(br 129
(k 6 8 0x3b8eaa9109388d746c9420d322a2715c86b91f5154cac418a3424e24242dae51a23cbf11651b5d53011d6958eb31cf34a9464ad3324c99aac4e565418b2d0ce6eb28d7f19)
(k 7 10 0xbf22ad724a43e8695aac3a5171d31b4792343d1b53891a8d0527645c3c82c6dae17254c1656c323220c8ca8dae0d6a38f85fc653724a3894f1f8494311e23ca7a19192a5af230e649946a194f1f13229c8323cbf8c9532b80bac5c952585d2a885397f198491f8793f12349cd74b12e2a50959d473b1ae53a2c4c8bf54a3284bac2fdd663cae02f3)))
(br 81
(br 89
(k 7 9 0x98cec1bcc79dd6c1ae3271296426772523e81a122329bc25d22bd095449b92c8c26e80d8d3621e9bad89aa4f254069640c466caa8c24368d7019dbcc41a6e574639aeb647d370d7017986d1c42bc8bad935d30b)
(k 7 12 0x10b0e2d710b4793640d0b77b1c8d91643501a1837cdd251c422e4679c053608b36a6c9b833916a9266027d2028911740ea2435038d9c5ae1172340ddec313b8b9e642438a4e9f758e909120dd3170672026b4492741a7cef8592f29652e5e55d443ce32809df2d21a778a7cbe0223c892464b09819314dd0d06d3889b44c948a943a890944bbe36bf))
(br 116
(k 6 11 0x1de738daac1126b8ef1b558ef0e31b4d8d726684bbd16c327685848c2c37bcd1610e45934504e28987acc3cc4dc8c9993f86a2b2b10d95943539af1b61a5c4ad1b618a189133ace16af)
(br 121
(k 7 10 0x2028f29c92a32466124251980a16bf20a2766b46d2b23436a6d72972568d84a9cc974d845b5c1fcba9b618674148710f0f2028b5982dacc4fc80cadd69b236735faa40a8cad26a92023ac4b22e5e40480cacd682b0d1e4ac1553240d192ec2c80d2c0d2a922e032111a2e61654c1566c7)
(k 7 13 0x1031865fc2461a5c415664245cc1586c70b930d2e1360b68955ae439afd531b2064a8a1c0d7e08324c57c8e02eb15e59cbf4add61163b88b479365d638af256c7868d787b0c2ae865492b156ef63c0e5e2e44da42c310d54afe3699)))))
(br 134
(br 81
(br 89
(k 6 10 0x43ce33b49451d0f84916e90a945820d0a849c4a99dc0c6b8a94590f4d8a6c84233093893610e45935535906b91a1ee99dbcc19e7225b3b7988922d924e55110a89193154195749e030b)
(k 7 11 0x42c47936c7071879e60c79bbcc75a87014784be46a1c04f34d90f0d64dc8cf327645c0c9b91e4dd1214126d6c8acdd3604b5138c6daec311e35d12236d72168db24fe324f34d8f3236d7236c911b6b9929b928424f7546073b1ee93c2ceb06d85a6d06276f313b54c0c93bac9cc2e02bf))
(br 99
(k 6 8 0x20ab324282b0ca1a0626dee08097536c397a643ac45921759ef3711621c8b7bcad1e42c1c6a32b27622e5685c84429168594d56445cc656f72162e4a995c1566f3)
(br 87
(k 6 11 0x12f619ae59a649592b81a1630d03979192a50b90a0b07050c6746506550aa428b67108b224dea919290c2d6620e95a0d86e9)
(br 84
(k 7 11 0x5f8f74db0c26c4f9ae8f5c882a4287a6c45a42d76189b09b4cb0d7f1b156618c32ce1e21cc92fe07071033dc47c6ceb4990f3ac9711939bdd3622c43d1b8287f1bdee9b6190f2569da1e29b0145c8487c148591695bdd6646cc31eeb31513f8959fdee23e8dcd52b75a6d7ef307bbccd724621c8b95c3d6624e1d6372b2567b9378dbcc45a4e2423fd04ad8ff358db5d86e9)
(k 6 10 0x206758339aeab26e360d72d93b35cd6759c435d268d0216b2f7958853ba6de6b908dd0d4e6b8f31e6b9829ee27ed71654dbcc5397f6bc6c2fe839f8d78dcadd2c3)))))
(br 130
(br 121
(k 7 12 0x12b0809a5864055231d732146c5998f25051a6e4a153211d249c9b84c969a6d0e942451a25019a816689b6c9d1f989f44589ba03274954612580a5d7235d2b1ae4d916a3166a96198e203351ae95a3f3160a34a8883a3f51ac8d721693acc45b0d1249cb38481172b61a2493c05532d)
(k 7 12 0x21e57c1c57ba46082ae2ee941d2241e1e15f072661de8b0faaf8aba449cc78b875176660feb92a6028ab0656c30c711284a1e6ba8e4a21f314ad2560c0c116a8a02b35195e0b941a1e4b602ab2628fa1e80a8d8228c46a1e43d46c125687acdd30b04dd469f478ab26d7224aa35f8bf09f51cdd1f848449d260a8dae41d0f2668a9132b22aa8972175d244b5d871b))
(br 138
(br 166
(k 7 13 0x28e464adee3ddd22be0eb313714660c06761372f136779aea33a64629e1f4e99bcedee15e45aa53383863a64c115f0795b0c2fc47a8e6e2fdde30c3591e4ed3e2768f648716ba8e0e4ddef1b0a98090992a36eb182305de8385196657c1c5995ee9aa857ba441b06570b)
(k 7 10 0x92a8c838eb20f0b64a64e911b51a0e41cef4c982424a90d72a57f1b2368495e2ccc354c1c878a36ba1230d52c11564ae163dd86e99a9f48d859986a38383eb5c619af190fb096090b2648090b0fac32ce0ea9a085fbacb3202297311ae0e2563692a8d932d))
(k 7 12 0x8b43c9ac24424f7359170151884909286f74b602a34dacc4c925519824cc80c5c51c8e1208d6ba8caf8387d2361ec31466092528cc1878c122e8fa8e12eb03ea7d1f5f90153d1f2028f94c234d6338de1bc6b808a6a6b2741d6d66405392fcc9282ac9634ed7e1acb364cb496abe0e2ccbf2bdd21239ca575d1239ca5648e034d156418834e50151cb5830b)))))
(br 122
(br 70
(k 7 11 0xa30d741d0f5198eab196132eb20a4ad23868436c6a8cd486b261ecb4b98eb9087cadd243c35e53093dc809164065a7ba6443cd624f2d1ae764052d425364250d40516c914e41d4341896d6c34a0ca76494b4e6030b21e0df2d858794b64612d91c1c1ce5a7ba4f0b0e70f64b2d46b3)
(br 74
(k 6 10 0xc9519d221e8121e8ea65830b1321931d43e4a43c2027f42d331d60bac1330b4151d13349e16c95190b5597221687a6485a1f0510f5cc7582cb)
(br 62
(k 6 10 0xb321620c61bbd4630dd2a10ef1d641d967796b2528ed6616bf083404cb85acd4613723136eb42d5e99065ba50f559462aca3216a18e90f11543d972715659c41c5d470b080c8d0b51bbd32c1)
(k 7 11 0x42485ba67a94982811d20ba5c8a760cad86658e92e4c185c1426e1e1466f859011df0742e5a32c57a6d0b869070809756657c2e5232c2be5649d2b868eb8b857c550d91a6cef25617ea32bcc1b58a32ccde1eeb32bcc191c2e9a990918589ebaccb5c89791751a6c74a0f0b57841e566598c24a80a8e469b1010e6cb518a39ec2d66c9))))
(br 130
(br 70
(br 96
(k 7 10 0x3bca32ac3cc479de41c2ccb51a1c43e0e7791d43d963bc87b2d4643c8088395d64159a1b2e1e3a480d6438ca6573555b0c22e4e1171a6b6a5cc5258191d4249ba4a698db5c257316188ed9c8f9d50f65847c6bcad1b49bcc43cba1fd26cb4f895ccc81a365b2364d6167f1962568fcf4ba20cc39ac3d56b9)
(br 92
(k 6 10 0x8d8c387c1c3aa1ef323a24c731d64e1d63612749cadee2161ecb20623cd78d89b2564d9bc1ae3e539ae93798f92667ba37251861c8df0f65a5c8192b2cde6c7)
(k 7 10 0x3a421295a3de6a90857987ba129108b81b5d4612243bcc43922e954acc47433cacf3748acc7465a0f0f3ccd7518ef14f1b2364d453a161f0720e1756610a6f53bcc4acde43d0a46d2b24f013cc448ff0f2eb2c3bccb46e3a26a751df3d958cb166539973579ba552c3)))
(k 7 10 0xf31d2ab11d6588d8bb1d7991b2168dc743dde68da6c224698db5d46bf0a949895aa5e605d54d661665877a9cf30ef8191d8da8daec123a475ae4acd7818e941e16af0a9609365590b0ba49aa44ba6de61d43f9367790a92a5c3a87f4fb0596b9))
(k 0 0 0x0)))))))
(br 83
(br 94
(br 87
(br 117
(br 133
(k 7 10 0x50c3d93121aad3550745c4c4344854b433dc0c389aa295824f55a2fc8b2950a8320e4386b4cacc214d24c887a02852566a20c8b29e6b9191d106b30ad0cb39a891687cc4474f59cc3480a3a474f59c9ad02a3)
(k 7 10 0x2372b12360c0451c3494a1a2a729405670711341e5210aa32649580d0c2b49928e726a9134363620e87a8e6a43c9525a28e6a8ec04429324aca6867f101429131073d4548aa648aa8e364351d1fe50c811ee473d4555a3fc28e529ec4daa9b))
(br 133
(br 81
(k 7 11 0x1e49513134a149903d967092c650e1f314290720287b052b3507aa3a711e4a19aa694a87b1aa87a026942933230d24a52d21ec111396c8d158493913991c049cc3dea116652a24b4d545ab4a7915a3c3e622cc89919a1b04a791b9b86ace68e8b1d21eddf0f8ea0420e9cad483c5459a0ef540883c5532c9)
(k 6 11 0x4f50f46cc13a46a9d2a184ac8e36214ad1133fa425ab544090ae93da6c35507055354e98796a8f4088f22c21c8338ba54a20c89c0482a7a6a93d74c3d0a3252114b31923294c93dc3d32b3))
(br 97
(k 7 12 0xe277c8c8c9df030f62d8855188cab51d2523aa3a7b81847a86519c4ef91d6c2267f3bd0a1df234791313d87a03432024a53187bbd334b080c3e6a778871054553d878fe85295821e487568bf21f150ff010b256cf5332b081609d215b3d4792127a711467f428592529ed0c8ac65331b)
(br 89
(k 7 12 0x4c9ec4a51d3dc0c86a1e0d6d580c8c809826acac41ce210b294549ea2a35a0a43dee428f2c110ed595cd422ed627a553d8529ec329aa5293d28d0a8b89842b551d14a1468b42c06461948524289b565719)
(br 129
(k 7 9 0x1073e48eb04839193bd827c882b06a31b077995323bd0a7b14632430a955a748651d495294858ca2c91895214c94c8853e442c8d461d495204378c6a1bfc3ab24a288551c8d5a24297a530f102ad325d29b)
(k 7 11 0x1ec8abfc3f9311028dc54aa4a90142a64081979662a43d3948e6248e860eac948c64c561aad0ad8a87550c3acc67ad509794ba42b4c90c677d2cd64a448ea30113263132428f543d02ef3d88110b194593112f4099315192f90f5355022b52a1ed0b234d8f5038a2cef3d84255a9560cf44752a42864a64853d89923a9560ca41bc779ed0a56891bbe3a23a7a9c4a8ab49964c5636a3))))))
(br 81
(br 97
(br 86
(k 6 9 0x879ee94d1421cf246c144789b464ef40c541ed233e6a24c4eb3e45461a7ca1f239e884cb6523be2a85)
(k 7 13 0x3bd294d5051df1511e424f545502545091423d6a31b4692c32d1e4384a583351831508f6091346d233ae72f54091522a592469b4c90d4d5053d51a20e98cd53d1964d9df1512f1233aecf1b9ea2b0d42c3c5451a0f7458c95125ea6837cddf30d21a435313e6263e6333d428214df518286520e75a343084beb23da631b43ceb9ea166af30f5918a8bd41c4ef9187f75995024141ebd51b01))
(br 117
(k 7 11 0x3cc91c0457e26839fc408f3388f34690d4244b2b4476869ac05971f2462563a3f9514a4429ab3d21d1a1433b8df234d88185838a0421495389a48d10221460a04e20f26f21d1ab39ac3c41e6a26ea3c4d1b1e71f50c4250b353f822d031347c79c6d361a42548534cd49c88ea6af334a0616bf)
(br 77
(k 7 11 0xf748d0346c81929456367bcbc22ac98d9ef1f1318d90b40c1b4b598c6e3a80bbc26474ad4f5369354350a1b4b52541445b86a16460c29525ea1a1a857ca2b0f0b742877c6c81a1644d0b40e3a2066a90b51799b6622dcc942c255931b8a864a55f2bf045cc464c54f989a16131564dead22ac98d92f47e461234098c1d29531a16426467722e1ecb)
(br 92
(k 5 10 0x4065a8291b7aa64545193bcf346cde918b39a90d10b46c968998442d1b878b379cf43dc056e85)
(br 67
(k 6 12 0x21e64a2c4260247e3a3d61f0b26689a169187b9168e9ea849b44263eb33060223e988f98e90b48e126d20a8ab055a41c84c8c46c4d92cb)
(k 7 12 0x106a122a6a8d536a041a4812584964a548587b3f9de3cc87a3e77c2c9ea2b1b5ba1477a0264864a1ecb1063a5930ba788d32c53e96998e987891a5298c251fb1c2c4c53d12b15648812548db1c6c961df333a48dca45ba0c23b334f6b26ac3c46a163dd6f0112f2556e4053d46b262644ccb08f59883405830b12a41a1e43cbf64c6ce6f5))))))
(br 96
(br 117
(k 6 10 0x8ea5423e94c3d0710b014392b35079cf61e1e71f808a53d62623e89cb44052b4f50e1f2849ccf34ac7686266a1986870e679a566a7f0b3a58f54744a94b2d898814d43c90242ace7b0b)
(br 97
(k 7 12 0x7ba1e4ac46dea814bcd47b91b3dce622a9ec3d0a0eae91e40eb2974875405ef35454999662d859b2d1b87cf4328ea634bc648285b87bbc20a3ccc42160a7b8f343117998f78983abd636e94b845dd282a7b330f24f5d31b4788320a8a96482bcd327f)
(br 101
(k 7 9 0x256259fcf71029a9171d135459017b9192366f10b8e9e6812023a93f858758dcd4e7092462267f0958e8e9254ea738d88aa6a8522c899fe1e21715101a9966404e7357bbfc99a262667512e45c3c959a84d6667f3dc478ff0f40616f5)
(br 89
(k 6 10 0x22c8116e27e16851ee87811735429030b8485ac0c8b8ea1c4051606980a2e66818e987811f5910e34c0440d0e6b2b7bbfc8788191839917235b85a901998e987a2e16f5)
(k 7 13 0x1cc82a2674a943984cdd289a9516f30ea22d0221e5aa0446ce950d02737f844d333f916a1082c2d133a51644d2e817a881286ff0e24f4fe2061f1323a7fc0d0e40c7c9033cd0b34c1442d1981a1c3f84e4ff0f4388ea5a98a3e359fcef4b8b54e4b74650b45c4c3584d398879e7314d4d220d1d3883d4ff8dcd47987199a171d3aba54aab)))))
(br 90
(br 117
(k 6 9 0x1fe9b11a4293517f2938c1c8f88523446c76264a884a157ef3087ca52a21cbf25536113879a44aa27293e51acb0694250e26c8d42c46c2626d5)
(br 77
(k 7 14 0x8f9ee691c47badc348e2434eae916e40ccb16dee03d67a9ac8c87cc5d26a9a43564671458d51e6e90f574894ba626cb4ba344590f13d454d238b25964750979843e62611932974a54246cb8790f8da0621e7bb2c26a754a53d454e71b40dfe10f34a2c749f294bdc86a524c67a4ae2b1b8990f27af32161ce360e6b789a0645535436464d523799661285)
(br 101
(k 7 11 0x32464bdc325171d085ac9374099222b1b9a8811e687a156e256161fd1d404c943c241928b17e7492a738d84f62674a2c899d24a9ce1e50d1310eb37bbfc325293888b25c879c90f26291ba474b252a2669fa1e691314f4d2e91d27b90f4344592f13ac87180b251af5)
(k 7 11 0xe64054ab72368584d4d28b52bcc12ab71163991a3aba5fe46c8dadc46ba5ea40c87ba4d5439131c481a3c45adc1a516f30e22270d3aba54aab041ce945bfc819eea5388425d27310af70f5325d244de6424ff6aa2e1635445ba41a5d2f51ee45a1d1ab3))))
(br 101
(br 77
(k 6 9 0x44dee415131eb0f74a3444d052c882cacd225687b0c87a3ef39a887ba6468520a4350944cf57b8f7246f5226c92469f9927ac3dd28122632442c3e623dc94c3dd21e7213263e95)
(k 7 10 0x3a95a6f2044a92c40840bcd3221a750b39ec3d0a266f30b67574b0c3252a12d137a823f094a9cc28e9525aa71322690bcdd62267b899bcdd2851d2515ee3a5ea81619fc0d27492e6691875325018990d41d1f1e495272948f334879d14f51035f2f93910b293e4971375843e0a8520226ab387a1af71e489a363a93379ba5868d))
(br 97
(k 7 11 0x50deef31e41e6ab27b2b3c90527a798da3c43c754689e9e48ac4d053dc43e7a7bc3636485052263ae1b3d2263d936f779a149587b964f3a18593cd1a22b1b8ca6489a0618c3aa347fad91308d99bcc20683a128bccd1e7555842cf50312f79bdd36474479ff6310a5291d3ac844189b2b7353abd636e9)
(k 7 12 0x14d4e43d49cd8cff8da3c4a86b4343fc051f5285f58cb947bcc2c8f52961e3a875818952943d51a4a94b0f1d62626c2aa95e6e91e6758f33ac614ab545c9d6234951e4b9a38751d6797f889a0a6d050e7286c4cfe47dde6152ab43dce9408f20857492b6abfc42ae63220ae93547490f4adaaf520210f25a15e6b921e11f9ea15357990f6abad1ab3)))))))
(br 86
(br 130
(br 97
(k 7 11 0x11b10d9f8adade63032668d90d9f933434cb988998a9fc98bdc3be062a5ee294fec10a93bc528d6434f713a592908e47bbc23a1aa99584c94aa19fc4c922a98dabc237431366591e42944de2bca93bd262a277dad590cb99a1e8dc1d1aa311a2143691e7520e8d3790345d070c24292236a1b2b25623a1b1b499134cc97a274b22a83a1b1b5b87791c42d3c4cc542e50992bdd4ad3)
(br 101
(k 6 9 0x205827f1fef70f2609f23e63a42e12a30f98d8f37b84ae62f71e64cc3d5244d2e1f28d205462ac49c5495a268fcc5a69b)
(br 91
(k 7 9 0x24c8b2e42127f558771c5163cd036b894cfcf70a2a625181a2d36b51312fa0e8990b27f1f226a7a1a53e7f075c845c7c74a0e27e3e5f0e945a174f0fe4f8e945c4d4a40c97c4c458369c5439fc7c9fc6daed3)
(br 92
(k 7 11 0x2062a4ef05b3ac2d5e931329b0ef7ca8c3a8388eb039f83a9fe361d47910b44cea7f608236b5468c23c87fccc899ff3d38d0cef4baac1fc5b1072fd6447d1322725b28914ce9f47468910de974c860d9c6bc944952b1831f41ce24297c35d82754983a8ac984b6850aca146f309453a9fd4ad3)
(k 7 12 0x4243f86d45a044248da13133fcfe42d023fd0938a441ff03848ff8da6c20546226a1aac25d1aa38d81aa97a8c6de6103094a606d710b49abc8190b45895a12f309f40c4cfe2a45488174a130b5782d9174ac2dc7d26d36b838aacef057cb6b2a6c2c28a5f8f8a1c7d25a786189b4c25d563ccfe77be47783aa2c7f1b6162667529e8fa166d69ba54ac1)))))
(br 106
(br 101
(k 7 10 0x3262684bdca31160eb094a4456261d662a97b8f74b8811026d51a6c898c244d1d0ab1c90740c2602263131265bbdc46d0f89c1c84a5e524a47badcab21c24cff7ba662a911e6204f3132455532387828e3f1d0eb23849154f5feeb)
(k 6 10 0x11314649c2c4da16eb0456128151889c25d64952979b5c44cd73ae8e3ad26ab097799174951346d0f5184f50126274c553713131899d2184b54989898d1751c2d5ec9089bdd3646c45c4d56b7))
(br 142
(br 81
(k 7 10 0x464ef12932a2ac31ae4650b5791f658899deaf5a865a36f90de252f93accb2521e7cc55868110f759f24958623625d230e2eb84b5d6a8d1864390d0b54969b033d89b0638da06d74b9252d49286d5aa1e4623f5122636cf5f243d0b10e4da1767226f923685c5e2ac9)
(br 90
(br 137
(k 7 10 0x4dc3c46bac4b9292a51a64854a35d65508155926c1151469021727caacfe1f264cc455b5d2a4a4b91223f8b6f9324d71b0933acea26cd72044c4b28d948870a63b8be2ca355226cb70ea8d7c88d21cd764a2c1de8127a5c9d526af)
(k 7 10 0xcb11b468fe45bcd0316e26c57c2d2635caf40881a6c425e681b5c3ce12eb469933d07f848a946857a048d7c881a6d929519687849c2c99b2cf34595e157433bd0b25623687294044991a4e50940cf6064f43891a40c24f92a5d687))
(br 105
(br 116
(k 5 6 0x8aa948b9d43a94a186759ec341d49127e6d2354b0b)
(k 7 12 0x3a94a64c7d1740c3f92e0eb4591c3448ceb4692342446c0e4a25cc10b6859b4ea0c236b262b3d26e9ca5e435039e90d40491a061d61b2f0c13ad233acf68a11ec32dc30cb99190975a3480a64c99292f8a9e440dae4649ba868fc254a20420612d7212a560840c259614380a6c8ba06d764a548f8919dd170eba1c7e02294ab35c9ccc606247453ac8112e759d425e8ac907f5ca961b13))
(br 87
(k 6 8 0x8ab243a5923044a9849149c2c122935c90f129a1d1593030814a90b4f4ea0b6951854aeb0e9778e92588ca95131e4e93083088996d52750ea1d6753ca3c52cf20b7232aa667ac3)
(br 75
(k 6 8 0xab2362072d46e26a50ea5587f113559c54ac1045c4e06c908d7588d3252a2349911b4c91a9111a64a6e26cb)
(k 7 12 0x871024c88746b2c4c586658958d846e7e4f646c309b4ab2e1e2dc46c86cbcb6c316e95818cb0cb4ab251621ec308b89b2e2a23491a1c2352acb75aa4116934a84996c559867f126206936ba2c30e467f93d42c8991f9eaa526eb3a8d730c85bac21e75a073d4388785a2c22679a1d56619fd0221c819d71942c85a2c44d5610e74aade6619fd4ac1))))))
(br 138
(br 82
(k 6 9 0x22674aac3dd13849d2d3132a0adc579a634e2634c4292319264f97b9d2c30227333a92b2271b36a5c3aa2c4c92f3a4f78b9fda6c9)
(br 100
(k 7 13 0x3c94546d2f358b5988319e61a74abc1d297a051b4da8c262e90c68b916a357c2c24643e268b2269710ea34db2c95891a3645d0f3ca6d4610e6d1ae790fe5788dcc5ee7554b0c28a51c8c514eb2f8991b4bc4bceb4d8487f22745165408f2a3578b2a041fd2f7ba643de8a25e8f849d58607591a2e204a5a5622e267597d15312464f65e1d6361c47522e79a6c25aed3)
(k 7 11 0x51b0cd308b28caf858af28d8641da7650a93fd963dcaf619133a4f769857c2c43b2c57b0e6232c57a1c35da72f246f713135d2713849d424624d2369a6cff15269bacb28eba6a45961d6a915277abcd34a43a5a61e55e1d67bc94b748d3586990af28d86758818987bb0cb71d63dcaf89a65221234d8c3779d612f9)))
(br 134
(br 100
(k 7 12 0x15942481a2647de691d1425ef761845a6d6ab70a36184f56a8b13d4dabc4f5369727aa38987b96a7f22c9727aa379d7c4f4f76196a4f52e24ac351889a7a9b0e2a30753d94ac357d0c5c94a44c5acc4a557c2c12f6b9731f4f48bc068a4064a0fe53cdab909792a7b0906bc7c579af2f4b827cbc4bc4ce94f647453a8751b43aa2c749fd0b2561d4fe45bdd4ad3)
(k 7 11 0xd722648ca2c4dd6cb0559e9eec3548b94b8759d480a7ac357a6418438d4501899ee1fc3fc4c45cfe3687f25e799b6b2f76991321648ba485bdd6e2bc8b8611d65e45d5ef761a944e4a8c6e26075a18b5a8c4dd65185bc4cf31312462684b2cc37b861a8caf23246bac579d67af9))
(br 146
(br 100
(k 7 11 0x137031e6659fc7fa1240dae47c4dcc4d789a2c818931de8b8991365a5c2d53622c7b43835d0e022034b4f5861aeef13da1a629b89abc5ca8a2552f81931838528eb2f2548386f20e759794d1d64679848839e48b13d4a48fa86659d68a296669789b4c578819edae619454c5091235368a3e57240d1b849c68630c87a0646d2e7cb5d1a1ec8d10f6ba6284a55361366ba5c61c1da6a3)
(br 124
(k 7 10 0xa308b99c4c8b9fe4e447d465ad0e26f71138d9d63052f071a3a9b13998cb30dee750f77fa2611b61a8caf9890344d3f2271b186af0ff65986f748846964810592056e77a4c32d0344cf728e9b4384ca41ae35e470344d722bca33ac8d1de25e86759d6133d)
(br 148
(k 7 13 0x9734c87196ff103117135a98269b5cc31822c986af0ffa18af4d96f310f66992e304b56b95e2bcc16182addec143c241fd0e32cd730d82122c3578d7077c8cca1fcef22b0d46810438f750d23133fd962440ef849ed0aa36188d9ee1653643c4cff21e89a06d704bd0ce21ae6b3dca32cc256a8d1ae618f744d224b82acf55e99)
(k 6 10 0x212424b980cbd132266186184889b4d72f7075b2d2e40461bdc1bc7f359af136989eb0d5e9909734d7211b40e7a4f62665a5c61abc5ca0e30ceb80b4d3341))))
(k 0 0 0x0)))))))
(br 70
(br 90
(br 123
(k 7 10 0x2269328c5344fca62681a6c29b2589bcc3fe5651889a169f43c4a5eac97485454f95c347ca9f252529190f92c24a692992c4de6b325628e1e166f315f79be47cc3443e52324f3a6b56265350125280a1f2521e80c15fe26659c3c94c04868a6c4d0b94b25eacb)
(br 69
(br 116
(k 7 11 0xf543443e2679c143fe37351fe6a9ea0f391c247a9ab13a6879c266a4c4f382ccc7aa0a868ff9ac2c8489f43cc97f885a370f325ea20a648a31ee6b1b6bcf4878b724c87c1452e9a87b5626415fe40c828b76ac4dae1ff1b44c9f99248c2deb29)
(br 106
(k 6 10 0x3ac899d66b20a13616414a3a56649455761f139490543d0b1922c8c943cd3139ecc49f894bac64a1e1e325feb30eb878879dea38d8a39925bca4988eb34cf626d7)
(k 7 11 0x4142532144c7fa1f0559c1c92a1a202718ea2621a4de3b131358491f94cf5d62cca520a89d3489badaef309385882cc50d35e06434529f31d35de60dc98c3c4c4d7a69fc34a543893135d0d3493c24e366b89adc1d464cf5018e8ff21e9b828f512313226eb358f33252a23e9fc8c48bfc80b250ecb19243dd612c38b250e3bc21d29919297c9d70f4d889a37291ec87acc87badaea3)))
(br 141
(br 81
(k 6 9 0x10f324eb1de7991f64a1e9b117879354163e0fe979df4d212f31d26a95143d2e23d2fa6c167a1a4f523d2f47c89c3e52d7)
(k 7 11 0x4746bca48e9af3d08f354e91d2ff06b5b9ab13558f5286ff23a535ea4a507286f948c4d967f08fbcd363cc7b12ab18957f88298cf36ba3c849aed513d84894c1626245ea245fe0719a98daee95584dc7449bd425895a1e48d65562452664c4d96971ae79865c746b8983cce31d1f221e4fc4e5279c952aeb))
(br 132
(k 7 11 0x22621ce979aad0f07b7993611799bcd56971ae79a1a27b0d2029ea1ab78e8931ec8eaac29a8f29ab78ecf4358f655937291294bd570192c0c42d92438ef40d3611399a0644e1f5b0b60a3232ccd610f289b45b3dd2daea310e24b350f594c4e0e2869bc7487cd49525243e3b3d0215672992c4de620f2947d2525217e9a92c4daa10f0f22e919178f9174a53587b5d46eb)
(br 159
(k 6 8 0xab1051aed53a52eb311d3d52e2cc7490e1ecb21a4a50524aff35dd211d7faac86a0a8ea6d6f031259a859a1c956590f495aaeb)
(k 7 11 0x354e932c4f5d30f0b78ec0c79939659aaeb1133cd5644d9611d35de689aac89b2d2e32c559e63a5663d5969716655855874cce0af526d9643878879931321c87a6d462cd0711d9ea26f30873ce3a44e52cb27ad50f3087c75e694b2e2641cd51127c95234bcd0e4323e21d2987a8dd751))))))
(br 106
(k 7 9 0x11b43cff1ee45c4d962531312989a449b11612387ca5058db5d46b70f53fcd79f8ff44cd71d21ec6943a2e1e43cf30f32789eca61f130f3379fe87758c912b64bfc74a0ad710f90bad2e42d0121689c3c809e644d0b87845c4d9287109799294d53d0de9aa1e1eeb20a8495b3ac8b87b5d46b3)
(br 130
(br 97
(k 7 13 0xb732ce9286869d31b25679c0c94a7a4cc3c79a3643d96f7252264d74acf34a6063cdee20f013cc79cac80a3a79b2e6629a389650d21b1d26a52bcc94b5e36494a1a6695a368f23679a0e711728532c8da661e971e66ba4a0f33dc24f70df1b5088991d99bbd6e1514269665cc50787a8c549ee8090d3a507ac895a5c8941e6a1ae8528c3ca3d2635cf352c6bc6d6e1e674d3c893dd4ad3)
(br 92
(k 7 10 0x3cc878f37bacc47a0e899258193d35e3642444a7b1b3dde6970f33c8f941d2205f908b6791ae7f47891101489bd3235cf31f2751253e65646dae12de73d12583c050a1bc7f47c47de68097c2ae6652cab8f9210f31d85d3c4887cc75013fc4c89a368fb5d6ed3)
(k 7 12 0xff43cf321e25687bfdeecb11d1173187ba474887c4d2b7a9073a4f34890f40dae9711e3d491122a583889a171d35dd22024fbd596d310b44e1e25289c3d224d46f4390f6ba8c22c45acd220f722e174f1de8d9171303dd2c8b89a068db5c7790f81a6d4614d8ea02a923e2f8258b6378bf0ba787cc74a793f47406269129e27e3e899137c89174912a508b8192f89859a7f4b8f8a51133f8db5da6b7)))
(br 122
(br 81
(k 7 9 0x10b12342d928f19235c45e96c9928d79cc7c8593310f3d10f398e91721e6b0f0ef8da263be161372327b1b0ef96c2d321223bd371323e77c2c3253641d226bc6e52b71a68d9524cc8bcd61e80886880cbe1287c8c97a1a45c9987c6dae09f2325f1313257cc61b51341e531b2628388791c3c3f9362269623c7f43d078dc5d92c3)
(br 105
(br 91
(k 6 10 0x86c7d070d60d627cc94049f4f45c8c35d2a35cd71b12a53d237b88e9b42f9fc9174c2c22e42474c9369291052251d3953529474ff13)
(k 7 11 0xdf1323c44d0a20c914cc1c23d0d91a0e8989185ba410f354283f879759d483c051d4790107536c7532b921248c91c4d3244e361ef0d23b13749351532911f0183b0c41c21e0f2b42c61c6d1e1671342c92a5b074c91342c8386d89b0dd2c909f227012271d20e246161bc9f89b2566cb))
(k 7 13 0xb932c7583fe4689bdc4594d4d5d7071ee22e1ee9598eb0a1434d78da147b8eb8383aa1e6b9924f8da647badce9618eb43ca6992792542ce524c9134369af712222e3a87ba596a91135c99644c75a3c75a27073a48395f326262ae1ecb598484eb839138d93c4c91e6b89941c87a26cb0999ec6d927910d8d889a1ac965bdc9988eaa4ea48c4fdfe86c6dae44c3f95136c6c8da2683a2f3364ba58697)))
(k 7 10 0x1f28744cc321679859c2dd223e2727f89aac74bcd6ed30a8a02f35c9133a586971217990a61879a42899eeb91e61363dbcdeec34b85b8d73cd72649ac5bba46497253d135b85bc75d30b0c374845cd6c3798f35bbdda70d)))))
(br 106
(br 54
(br 81
(k 7 11 0x14d3ac9b20264a1c4391b3bd02d70a8c75028c90f5492946ddec11322044cbd4870f340932eb1d643c3e1611d60c2c1ec89b269e8fc2460c3d52b30f664a323bc419930b7a90b4887ba6445dee814dafc859298982fe3643e17093988fa52f523f0920a43cef47d4f94c2c849ee41487a5f298d90f45c4d2212b1d245360ef3d894c3d171329a43e5282c6daeb7)
(br 96
(k 7 10 0x295e689aac1ccd77987aa24a555c6c2955659c3c21d6610e4ac65e60d2bf254b5a0e798b39fa1e8785a2c7aa56295e6f72523f9523ce1623b1f1e630c2c83a1f29ac879927094a8948d73cebe7f43c1de871f0fe8fc2e26eb)
(br 90
(k 7 11 0x55c3d0b26c8d90f45880a6cf37bc4c4487ba4c9b2088b3dd7e43c89bdd0eff16679b5c83a1e8590b89bac9f8cb84832e67094b885cfc899ae1ff0ba9ccd1626c6b12b4d9e6bf35e361af0942d137582fe269b32489bcdef4d10e798bf448828d6971d69321c4397e8917e8b258eb0d71b3093f19689c3c89c6c89bacef1d)
(k 6 9 0x35c74c65669704850539c6c4fce70f0f564889a634d48bdd9623c8921d0925c898931bcff43bad66a9))))
(br 142
(br 38
(k 6 9 0x896591359aa424e1675818616a52a566af156799d60eb3bc4cbf528f30fe0ea9354bad2ac116e578af4c835d12b754826c8db5d1291adcaf15e44d176bb052aa3)
(br 30
(k 7 12 0x5292a2551612a8b87b04244263154886b2fd3d49c6ce6266ab32c559371314af33f83cd132797e4b2368591b899dc5f93644cf36bcf516b5052953131529560885c4d6aeb16a2d49e9225553d5aa4e1629420a8b85ad56627b13255d6af1322bcf675899598579ec93126692169c91764a056a48ceb11940b052aa3)
(k 7 9 0x75abca3146578aaa116e910ee2dc2de1eb3828d721635e36b751aa432c8b548915785baac4ba1ef3152898a99ebad82750eb488a35495e3cc94912574ea9ebaca360a542168730849c2cb7948a93a897226eb4883ba2c4b9170510b3fd1375a1c42d16bf0eb498bf43cf643a8d12b5)))
(br 150
(k 7 11 0x32e52a91ae758a357a6428cb35787aa266badcb35487a9af333ad82851ae5195e3cca36088ca16c175a5444c8b3ad821670b57a9415e75a14519d6990af59aa442d8259a95063acbf14a42c7f75b05e6226a9091a5546b71133cceb8484a932a382b05ae2bc84a8d924d)
(br 90
(k 7 10 0xe921e1e1ee8921d92ff21e799923ccc94a4d3130ff2530f2524392945c4cd2d704590f0f2266bc14d242d64898851fe878791382d1421e1e21dae43c2ae1e44e0ad721e8d8877bb251210f0f10e82b5d0a20a7fb2ceb0f754a8677c4c4590e5792b3253675c2ceb31)
(k 6 9 0x26d32af1d6658cb5baa442dea1531375b0413646daea35b95e3acf31053ce26d760a542a451b5d6e0eb7f9ae21e1ea959843d5226616b357887acc59bd4d721e4652985bad8285)))))
(br 90
(br 134
(br 100
(k 7 9 0x2266badc40d135ba4c42dd29b20e4d50b74acc52d3d8490b4053d458e98d93d424b97bbcc46e7a3dc7ba05ea4d83ac4d0b11b44e9b151ea5054d89bdd2243b2c8aa7a35c9b21ce21cc871152de36d709ea2b1b9aa16af408819e6d726cf713685abc8e9ea45d5e6bc6d12a3)
(br 82
(k 7 10 0x20e748eb29a9abdde6b3074a5ceb798758899d52f1fa1aac40c9ca1f135591b4248b226f7799fc27d7e35dd23ac8b26b1b0bf75c04f779a6c26ceb5f8af17eeb839372367bcd42fe3645ce5e644dd30b1ae1ee45c4c80c0d3644d035591b3dc44e729ba2de6b7)
(br 124
(k 5 7 0xa33cc3dd22cb196799fc3dd961ee9342a6c24498a3a9b8d9e613648c6d0f3de26b7)
(k 7 12 0x5994646de6d7071ac8bf28e72eb23640596758eb1d73d3dde7092161c67a1533d658a95193d2256e4f45ba2475838cf5e6659465bc24659d615e43d0e7a2acf35b8872bc51bae1739408ab3aca6a464b884cf4bf75bcc459d654a12cb20644d16359035fadceb1d107799660717988b40d1e74a24815584491b172f72bd3654a1457ba5263a48e9ea29687a2e263cd036ba256f05))))
(br 142
(br 54
(br 96
(k 6 9 0x1d647a944588f8b2a1c4c52bcd567f0ea20475438633484991e3590e81558b952c2c44d5623e8b798bf35c45c4e061ea6935d46b7)
(k 7 12 0xef84c0ceb0b9294d755c6c4247f42d024988d98485936b952bcc23eeb4d84b9593e61f512173f1fe4dc6c8f8932067f09559392274d21d92cb272549de32c65a17092168b1af1b64a8c659e626c4c4f94fce6cb14a4dbce1e156799fc44d2624cd624cf35f9ce3612aab27e4953d84a4c1a67a9b81849c4c6b94a6b0d29522681afd1644c3bd1f226127306945b5c79a6d46b7))
(br 30
(br 81
(k 6 10 0x692e4eb12346dde2728120a34a2616af1020a9898c1819f2630f989a0685ca4f334adc899ae4d8d74589b21ed78d90327b1b42c8188b40d178d93985a255ec9)
(br 96
(k 6 14 0x81254799d62866920556711054787f9cd123fceb08f93e810d6759e9cc1844fd5757cd73d409123aabd260d2bf0af408af3a91b3ccd33d45857a052b0b1132fc8997f033987535ca52265f9a516b7)
(br 101
(k 6 9 0x42479a2627e7cd0ce70f1133f8255f3431fe9fa4c2dd26bf39c6c5493d1d41acbf8f9a56e226770e64d8d33d64a2c25536eb)
(k 7 10 0x77c0ceb10b255267586b255571b10b43c5fc6ce6534f906b2fcf6a53f87b254bf07140cf5d62024b246255d73d45bcc798a1a26ab3ce1e1fc7c8933597e738d827f4344ce6930f92968689aac44a6e0627a29672a6c2c4867b13092cfe024fc9b1a4d79ec0ca694a47d137cbcd16b7))))
(k 7 11 0x1845f9cc9722c9f97e4b9d64584abfc4dc3c975588d917132548764b2c5c92a2247aa049585b0444c3ce265fc6ce6122ab0e689a4c9b819033cc3a92c4a4d23a9dd16b71253ccd20896b9a56e23657a25923cd1b15e2bd1f60c2cef08b6badd02a3)))
(br 54
(br 130
(k 6 13 0x65956ff0e985a9413d8d9ee9b42982558f952cac7fa5274843b044dade7b0f1fe8994b0113d878932963614a2956e295ef252864994d26d6f3d84bcc22715749561471324a8d89b94c0c8dbcd6ed7)
(k 7 9 0x2dc3a53644d095b9d43a89b212b779be4899ee3dde6206d7212f310979bde9aa5089adce93a855bbc9b2ddf21af4d3a54a3a428ccb5496f4d64c542dce91d2d75354a1962dd0b51ce485ba4598b71eea965d3592f5))
(k 6 10 0x5bc24798ff3a898c2c60cac4961289bcd2640c3d51221498a86894dc3c1ccc184bcc428f340cead75bc146588da8c39b2cf34a9134c4b90f75b88da8c43b2ede1de5bc4d0b49bd512c9))))
(br 82
(br 134
(br 105
(k 7 12 0x831ac64a168741461972f311306b97bdd862271b20cd720a4bc9ba56979b5ee4163ef35ca1421cf741566485861ad0520b0b06d79bdd728f21645d150da48c2d6645cf30da42cbc45dae64c5586e90f335a161ae8927cf74550b2a86ba3cda414f710b799ad0a0aa36ba47baa235e2a692428945855916e942c47d2f44d164151385bdd22b7)
(k 7 11 0xf380d0c90c650b30c535e68ca1622b1942d32bf0f3137013dd723cd1b48505236e901dd5b97bcd3643c44c83429fd2f04c93e1f438dbdd86970f7618e924a95a0343598eb11e286bf4c90345dd2c33f874c6c8dbac30e36f78c899126bf16664c1c215062cd22135488ff1764ba616af))
(br 142
(br 96
(br 54
(k 7 10 0xb71e71925e3fb4c2acf33fa322acf35b9dc3597e3cc8ba56d343ae4879051170f798f31f238d0c4a97f19759090c30569c7c47da6749394244ac64c223c69a1d730b0fe4c90b8488b40c4aa265fbae3206b619fd7301)
(k 7 11 0x10b0755c8b999895759cc1f2953a4773aa2c478d34990f41469a166b4588b075c7e127cb4d2a6115e3cd1f0eee94b88fc4c44e86eb30c3ad0f8fbccfe1d7091d25fbcc799d71f8c87f1e68b5b845a0b1f079a54fe47cd73cd16610feb9698930d34a9cc39a2655906254e969874c5d2b799fc0fe87bccc274a2e164d))
(k 7 11 0x8f88b85bccc327223e7779afc46c8f8daf35c88f3cc8aba586970e95998609182c7c47e0a26ea7a2c3f9223acfdd30b1058589f3f8ab3cc8fc148fc4d16615b80b6348f53207a995b9fc40d0b478359fc874c9b572d320a42d320879549159c2dd2af))
(br 150
(br 54
(k 6 9 0x829ee7f26d86970489930759905133153dd86244f320ad75b972d32262fe166b90b809090f98fbcc265a6d74060ac1)
(br 38
(k 6 10 0xbf2e434d662cc34d6685488699667164c1c324fe3252e0ff5335d5e22b531dd229907f359054888fc15aeb71a6f304782820b2b44e2a44e175335884c2c99c7de60b63cc7c972d33fc15aec1)
(k 7 12 0xc3132bf166618695c87f4c9071ee8ab0c82ae50a41c8fc4c55c2c29f473ccd74488fbcc9f35cc3050d73fc556ed320a0b3489d71523705428953dd054790b0c92ce2b534cabc42d5e185a617e7320a8b0c242b4e6627d0134dd6c1)))
(k 7 12 0x1de4da5c909d292b4c98a82c116e18697192d34c9d3150f95b890a3e35e4ad34c91524a619155bb4dd22268fa5741109419af2560c14778eb44e0226cb77b841a6280b061642c89c9491a5f09698e9425013dc42506959e680899cc6163cdeec124a9892249531799ae1e7093a496424c2d38284ac74a6d8697084a3c993a58622c8320ad75b8e964b4e2b4d))))
(br 74
(br 130
(br 91
(k 6 10 0x8eb4c205460e940cb47cc75a691089a373d87836cc5e61e4998ea6c22e060efa5c4c87c0c44c6d4602f8749b4d73fa5c7c459571322a2658244c6da6d7)
(k 7 12 0x85881a371d4da655e23aaf13657a6546bf0f5424ea6b8ff202f535d3221c44c9f43d964049f69bd449abc79816e3e932369969b5e7a3cc69a7c06d69a4ca234d32d7968798876587328caf49d0c49aa46594628c51abd270b1023a4997a83692b2d946936b8145266d43b4e3ac1))
(k 7 9 0xb73046596e609d32d10728ccb5f8a31ae3ab4d6f290699d4d736a640da4ccc497659252642256f2d16e6d518245122447f2fcb4749b5a6c908d9d6a35f99632c22e264a4998da8c3f8e944cdad35b8cb3acd32245199642da6e90d3749d4758d751901246d769a65831d))
(br 76
(k 7 12 0x59d3469a5705186598b35ba0cd7136518b7658e96196642d05698ef34d0b26d0643c8dc15af3d20a415226b8b31363048dc15962dcef17ea9618a09cc9b699d469b5e7a1865fc6c3ae16c1262f714735b4c6097e59c045993612651afe1669851c6cf734d6e91236d7a69b45792f12f2bd271b23657c8d0554824546bf1d6b30eaaf8589ec1425e83414d78da8d6f0d)
(k 7 11 0xb72a45b8cb46d533d0ea60a52810ea24e568791b6b91f2cd722dc549d2c111b699662ccd349986692065a0959cc8735da6c106ba56d36090f54b0c44952b73682dd3e2ccc38791b4f4d22dc7bb0ceaa911b7b83ac6d265bae61b05)))))))))
(br 123
(br 101
(br 94
(br 81
(k 7 11 0xc31931f17222a6348a3c649f2bf0f945676454f9899bc848813248091564a1e3e21620536778797e43c8a92a5cc7c7ac6c7cc4c21b2f4d98211b0d7cd0c8fa26d3379844396723f5321a90a3f3b80a1e23f093d5920fa3d5333b0fa21e12ad1eb0f0997ab262a22ac320287c244be0259d3587bd58210b0d30c2b443b263f0911556c4df27f)
(br 75
(br 63
(k 6 10 0x1227313682bcc34c69a161a40469ab60ab911f43e8647da646496a0b1f9989aa0327465e70910f426664ada6f530c809e63d515878f94556754e3f13)
(br 58
(k 6 9 0x45469c3449e1a8cb0c8796aa28d346547324b78ac4c64a329a8811e7354d8ad6989b1cd6f09226f5)
(k 7 11 0x2ce6b011a70d24e9d890bcd018283ce3f4586ae4999e664864c7c8fccda65bc24a1a662de36f528e5b92d6492d454de514c13e5158fc4c56a8e648912d5023d489ab48688515a3e50b45899eab3468899e72b20446d8643cad8992d798b5254ada19bd3624486ae448a670912a8ac4cf5698912e4456022cca2a1e48cec96cce3f090a7d368a4a8918ac4ca1a2659bd56e61)))
(k 7 10 0x4547c8c98a8915687324542b71f28a8ff15a6f309354544adf2b9097a52ff8aab4fe9b1ea8f8859dc50e02877f9424d4f5488a130acc22a9121cb350842487ca62a2570d7cc4c9f9f2f34dad407334dfea14789923d66c1)))
(br 86
(br 106
(k 7 10 0x2628a9fcc722aa323e24e4e970da639155187f13f8f9c52e8703fcc626424c249489d360221285a4cb714347d262de267b047e8693126b784a5e522644a64e85a4c8991349ade2a9120a85825de72547e1246c54a4c2d47b3f98f437f87f93b3cd293fcc6262dc26626ff0b29487f54a4e2a9b)
(br 130
(k 7 13 0x34c2568a9fc8ab4d26ff23e182932cdfe87079989594b9f20f33fcc4c7256d34c8c75b895c54166573112b98be40b38be5d1d4ff2b98aa495b4d269b0c75b8a92d52607f49ad4a37c849cd32364a25627cf5458fa4d8212c533cc3fb4c69a64b72364ae4e54ca2a4f2b8fa4d2eb922a7c898c355224a8da4d82c3)
(br 124
(k 7 11 0x11a4d96e37a3e1e73150ca1c7cfe21cc30933aa6c20652b78484893d1264d9d613431231329b1b7fc9443a129d8b78998628cb549895cf44296b513f9091264dad4c73ac348c8934d81669194c4d6f15)
(br 100
(k 5 9 0x594a3172d3a28d328a43a5cea24c5162693a5c49ae43f91a93a1d6b0d03fd364e1263faa58715)
(k 7 14 0x7521a8989144cc77fc944d98625cc71fcfa1ac934887d12635a45ff15017e62126874b840a1d8207750c93469a65ba45671309b34d265356e30c9b2dd03091a621263d0ca6c4c48b4cf607f43a4d8224411a6b24d23134ad66ff9288490b0fb137fa4c4983fcdd52c30fe1f52e0fe7d2ae30cff315487d1746b1133fcca9348a662b29)))))
(br 90
(br 70
(k 7 11 0x101126ff0c99e931a6c4c80a1e0f34d967290b352de6f989c9422526898499672b85a0209dcf6173122685ca592f5047d272b9890f24af324b010533cd2e5985f26c8fc9d272b5c8932cc59c0492a6259c3dea1366325693256b37fc14548b3256975c8e99a89aa5c4adea2464e89d347aba5924ac1272ba8ae421f314ad0a92c4df30d)
(br 100
(k 6 11 0xa307d84a5c44d0e48c548a8fa57c4c5155184d1f52f3b22a870a92f8fb299e824e4f0924e44d6e126479b55315a6bd43f96e44c89cec89bcce221d46093a6bd44569a3aa45530d)
(k 7 13 0x10d212212759e8f53eca42268dd35362267f26e2a2263cd0e7f0ea79a6e1af9058493d34b33105d47cce4c4eab9182a6a5ef51822a69aff958f5182b980893ae44da4f0979c147a87cc35221e70522679be536b71fe4d88707589931165264251379a6e9a28444889a2c3aa4cd224d52ff08949849cc4ea8091379a6e7a22a930f384a5c42602a314d499130da93958a324d138090544d0979a6cfad5)))
(br 106
(k 7 9 0x113127151324050b42464c4d12122993262aa31222261133d7fb1c9150adc7a9461d536216f53fd090a69b663132271549893a1e4b63f0923eff11587992535231306d8489327f29858ff8da1e89bd56ea9)
(br 122
(br 84
(k 7 11 0x4c4454fe7d10f3e8855b8c10da27a6986a152612b98c34eb0510d429013691541495a034d3e89129a86a0c95499311615a62a4ae634d4a4ea990752172941482c3e6223d661d5294c895c35d24a4167278589146e1a89d1c5998f2b4069a8d05f23d0a5351a4242648598c2c2649ea16630f09946c3411f4d42c54fe25c6d2345f92e7d262a6c34eac9)
(k 7 9 0x26425e0a8d082c3d2a11a7f2266d20264c541acda8690f22d1a974cadc6490112ac98a899112c95c83ea6582a320a43ca36490b16e8597d0f07721da621e7aff4c82fa1623cff69a64fa226972168f226ff26a24a9982c3d1ab3))
(k 7 12 0xeaff0c17fa4d521a6f9304549467c982935c84bae56e18e126c154854cad66ff0c114d90aa6023044bace1ec312147c3ccad36598f92cd8e47d0f6091f12d8f8b390c0449cac32a570f4b8f31823054d448eb2b25a53643012623067b0f54ae51b05))))))
(br 89
(br 94
(br 48
(br 121
(k 5 9 0x13685c8444d2f2b10149c5bc4d224d84f96f135290128b134bcb447e0243d8643493c061335)
(br 116
(k 5 7 0x10913e2b55f132170d0a2abe1a8589f84cd426d0243d1a12e8d1464ba06b6435214a626f5)
(k 7 12 0x2032340c8190d52a8a26deb132269a8a1bd53543c9f26aaf91d6c9390d21aa58995b2e45fc4deb0b15e2bd4649d0b44d2209f89a8d4a15f2b2270b8689714a4b8f6afa1ab4699270d37fa13354560213648a1456a94404c92b50a48c562610b9ca0440a5c296728b26a94880c8c94c4c94c2e7244c50ce63dc8e9a917aadc919274a62685a5615f2b10925d0a4251b019a895a5deac1)))
(br 121
(k 5 8 0x11f42a6d4f080cd62e91c24c327a8c89f95a3e1229f80c9c51456d2f2d8f8a52d53f13)
(br 116
(k 6 8 0x48c57a1b031fe8484fc9d234a5eb0b14a5155e7f8af21a5f7acac3255e192af27e1a08d94b2494a7deb13)
(k 7 10 0x10d3d457c045793f1324e8f8af9187ac8c91abc8c91a9f89d6c49e1a8992917f2753d137ac2c93a12808a38994a2a3134061a14589c7c47d014bbfc434e24b6262950580abe86ad19214a7ac8e725f93e2e5093fc46bd4454f23fd0b134b8f512e5f20214b5b9cc7c4290145bfda6b715a47cf50f27ac4d3e3d4ff13eaf9587d2149aa348a9397aa6602c1))))
(br 86
(br 130
(k 7 11 0x28a7157cac14538abcff95a3f4309491e57c24a1bfe0695c942571f93a12f325649c7f89ea527157cac7f8ff38c7c8798647caf939ff01a192b1371f203277985bb0caf2963ceb63fe069b186264f9939fe9129493a66a394b94c264a6b)
(br 146
(br 124
(k 6 10 0x79c24a507157a44b5a8e528975b90911a4d96f1349e3e26ca54f9134ad232271925651c9d5e4cc2de2699852a1686c7126a1a45fe6b)
(k 7 11 0x7998428cda4286b4890348ca3c4c63bcc4298e57cacc319071578971fe91093a46324dabcd699145578c32bc918c96e26248a12854d87fa5c2aabc3ba453240c2461ec3186093a2ad44f96e554d8b71eca5a2ea19ac9348c4c48d1340d3626c3d954a1a4656ff23e48dfe10a591842872335955361224393e5b9ac93a5c251b29))
(k 7 13 0x4e5435152b34c8cc2c2b66b0c79b98632f324e4ac57a66a280889a4f0924e9582fbce6f1930d354a4ac4991350cd335a571706152c2d922bcb512b43e62f313124ea29ec4df30d1f234d0b0914c92751485cc4b289ba2923134089b49d132eca5d23246995e3e8af3fc6b48a6496a6e95a969b15)))
(br 90
(br 121
(k 7 10 0x47c95889a688fa4c9f9ec9c9384260a9b4982e86d13461225374d52852d3c534f98ba0b2704d93e49d16531308f4d8f617ca5a7cd60d69f0da8f49c251b2508f9ad2b4688fa56a54d8c915195a4aa5a784491b5b26b25848a6a9492be48fb26270d)
(k 7 10 0x1746b0b995895c1536930e24ad0328d36a520287a063fcf5294b99590f27d468d10595a164f851c947fa125cc040d6b992a7d1ac104dc9485a2621e5715a691342c10a44cf66b8b90f2b868f526a49652910ee3091335a7c3fe530f4688d45d0b2172925689a171510b9394189c3592e9))
(br 82
(br 121
(k 7 12 0x8f97f4f16e4fc4c425139694d2133542a241ec9f23d1a4d913859844792622f4f44d5b358649128d0618c85f0be612251b5b3d91656423d1b4d4d65615b3097d1385b1c4793544aa487a3e939254ad8e23ea94994d4850f11f42e6293a8d1305)
(br 116
(k 6 8 0x13ea38ba3445d2384895a0c4889136d6e1607a369232589d342bca92446da6c548984897da624f1322f2b24f0b578328d242c2dcace2af49885d344adea27c54c3e274121611f2795cd5130d)
(k 7 11 0x266b71340ca8887309130b123ada16f521a27280cb423e6b89a170d4c8adc0496c4c85909455019184fcb626f52261133985c369a4350110f12d47cf69144a034382adc4794d8c92d434e20b9a698446a2443c50dff014da644069a82add8e10e8f20c5b86147a4416d0a534c29f6988f27c51df21224fdae831313682c0c80a1e4f95e23caf4590f11a9f2bcd64dc8d4725)))
(br 122
(br 70
(k 7 11 0x47d1311e4fa1f2311f0b08292ba6bfc82b4d3244d2351c9452e3e24a0bf3f27e9b0943e461ff4d1362a491a5ca62626453e53391224fd3616b71222570d42c4fc5e6a1227f93f131470b94817e570d43d0b25225c9f96c4d92e9)
(br 62
(k 4 6 0x8990143e4685a6429b1540532c1)
(k 7 13 0x49d730b5b885a573d60c1486a0a48cb7a68af12e82c3c95a1e671fe21f0b5ba0e7a8a93927b2b16e839489b1fed32dc6996f4d80885cf45e67b050c327caf2e9fe4048b26d6f410af2e89b7f92344c4fc2d6f4d4489b1d2a6aa43390648c2c4849189a16b749a6469a1e8989927d358592304c9ae8294c4d0b2268591342e873d0adc564689d356e43c2fc2c698d389cb5d2c9)))
(k 6 9 0x43d0113e80d3480843e7ab995b042de1e202b9424ff69a06126b9182ff95c9451c8fadd7261a1225c4f17c95a7e4e0da87aa495a5c84a8d12256b926d26f3))))))
(br 95
(br 121
(br 82
(br 134
(k 7 11 0x899fc3fa4c07b3f9a489b48f93088f215729b216256536267f07f89c2d26c709a99d361b5061074d44844ed29b20cfea90448b71fea33116e3fc4e3640d174d896a6313858b71848189bb8a2498937a69fe76a3)
(k 7 11 0xfe7b1ac9b84d34495090ff1342eba212425133fa1628d366da6b540773f937099293121325368a947cfb0524a8f98e2e2895489b42c85c4c85a26c76acb43a480c266a2028fa263591f30cb48ca3e45d1f80cd546bd))
(k 7 9 0x47d4660adc5bc244d93e28d6e305263eae48994624b0944d262130514d928931d61af94dad45089dcb44c6427d5183f83ec4e16a38481b62f3106d40a24424f642512b54db548490913786be53622680a1486a4489a3e8cbe546bd))
(br 97
(k 7 11 0x192a311b6484350a325331b3a4eaa907d0fe4cc350620c7b5b91503fc6d070d7487b1924181c6869322e7b4cc6c8a841c6e1ae957844c3444c6b968b786a4446d177a87f86b240db259d892a2b3b35881a6c1b69b3b86c0546a512229486a329109b52c0546bd)
(br 129
(k 7 10 0x305272b1367c84951e60cae0a21a915bad4a688326c849b426e3642d832b8291b414429d30b1d2808e95493b63a6c8da0a4c5278589132492c0464cc676a386a94414b52ddf23a4b74d86489d9ad0d80a9546bd0534b74dad42dd2225a911f62684a8d12216af0b780a8d8249490a023a64b4d13b9ca2695cb54ad5)
(br 133
(br 81
(k 7 11 0xf6608951b515305020da60ce5322551564bd4489297a8938c97ac6e2abd106254536528b9ecc17a8304bd3ece4989128aa444f662c989b546a9378a84de9b158c93117b350c996a631b0c99aa6296c5c74993157a8f517a64cb49c9f432444d35aa8acc6261927f192b907f36a0c9cc4e1aa5)
(k 7 11 0x52a0c89adc5a94a5e906e9122959060a563ce42d4f72b89b5407f4292a74abc262994e4ea4fb05ea3d49bc342461ae909c86d749d66226e95d362a50d310db2b82b054a17285113a6adc5353e1730595b0452ba56a294b515e3064e16a52d35ff2b15e5292760bd45287b2d4a52de621227b2943aad4fa0c13acf51550c4daa93))
(br 137
(k 7 11 0x9fa0a9aa52f4455ea5297a990bd4353e80adc4ae6222aa12958e4a5011594a542226632b5ab5422a60a648ab25ea3e56a29a277393ebd43e4fb15132325311f6768bcb42a47f8d9360d2892027f9dc354a0f98da86712029b22ab710d52a2a7f5e8809fc2254a5e8535231b948731129113ea59dadc276a694d8ba267280a6daaa3)
(k 7 12 0xbd324435f2b90a6a264a47d258a86926ca93e5151927f86a94869822d482af5f21256a8c9435195ea462a13e5364b0504aa7cc98fa4a8cc549a892985f2a6a2b0d52c9c07f52b262a2721fd92a586cc41ee9a2e483134615289913ea513ec182852676bd17b2907f9db262af5))))))
(br 97
(br 77
(br 86
(k 7 10 0x813fa14519133fa9428d7a7c8309bc7f12f3fb4c9da2e1fe5ec752c343fd8e18eb902e9fd8e99529312469908535a3448cff639d6520f63f91350dfec77cc940a5b8a032f9d82965f3b12f50c8c2669a7cc6e6e3e529536271522e4be1a4bc87bcd3b0c73ac0e4a4bd030fef31593fc6e6e0f67f28c1fe4a495318bb4e8705)
(br 94
(k 6 10 0x3791721b373fbcc5c9192e50114b13798f374a5c48d152966e113465e680a9515a791350e1e2943e4a59bbcc52a870143cfea3)
(k 7 13 0x10d4044bae494a0a4c8c746887c148d5c8851d27526552f52768d87fc4c2269aa09321fe2e418e90de3fb4cc73ac367228686b1c63adc9da0a3fa8e0211b549471705b93251d047acee268b10d4962643686c787889112a3286d3287011469f8a9112e934e5e2fa1e1a69f8ef4313f549034fda7373fc35e6a5)))
(br 137
(br 122
(k 7 12 0x16ea90b741a9a86841adcd39c841ade1e2bca6aa4fa9914251894a034d54a34578772354646d52c90c15087f43d46bd236608c97496e23464aa47f3b8e90d31fe72a324ac112129b2d808994ed4d9cadcd646c3fba43a516b707fa6b0506a5)
(br 94
(k 6 10 0x6b1fcaf246ad05f3f87f0fe2be86ad3ccd6a503ba15462bc1dc6f1fd0aa37c83f9dd2e34c28cee14396ab4f3359fd4b0d0519f4a16087f34d5b15)
(br 86
(k 7 11 0x7598b2428cafada8a3cc9dc5cfe28c69a2caf648af09998a4e7fa6a942be4e1ad6e1d454662a53fbe48c9720fe6b31caf4c86996e1327717cff312841228d2669a609ae5221c86943359c4b72be17cb286851cf44cca4d67f7cc94748b71fd322361fdd2a6a64498e9459d65221c46cfa7f2ddf246c69ba59315)
(k 6 11 0x10f3246b28464ba43e582749f47489731d6e22ca308322ceab73783b9d5013f85b9d4c90911d4c9a196e6b1d25ba0d5e2729285f8dd045ba373b8785f04c676a335906485170f06b11677af9fde70d))))
(k 6 8 0xa90e919282c6d52f50e90fef34584edd28b57a944bcf3459050a934e5f150619795e4bcff0d9d87f1f282abe36ad)))
(br 105
(br 94
(br 77
(k 7 11 0x2447aa2b2b22e26b011134b86191bd4a59ca8c9fa9a4251312a6191919424a1c4c4e626849854a2861be762e65ea6a5c4e676425379788525e7f5ca961a1598f9bcff12e3fcff3f25aa5052c5e3e95cbe0a3fc8fc8d2b8aab4829393e61a46491a6b0123e7cc164e4ac3794b1f10a234854b830a154b0d5c891cd4a69434de6b191438bc3612f3)
(br 71
(k 6 8 0x2961a8a8c14548aa963f3b3fc568458f695529435b852bccc1182529e71f14a7acad3e751fe23e95ae55a21ab90c9adc7c435723ce4f2b5288cbfc2e4c6295171f5b9466b)
(k 7 12 0x7a9ecf34f93b51820b2b52b0493bcc48e122554a3cd235c9fe2e4ff64ab4849ea2b7393cd4a0f3829fe975cadc4e4f349eb6a335c7c3a94a06ba1b242e49150c7b35d355a294285eac14f83d4f7431237ace49c8adce4de2b4fe6b518509ec25c95808a36495a459ad6f13)))
(br 86
(br 130
(k 6 7 0x11f5ba44186062866b8f92b47d32a524a14a8f9584796c528ff4996e6b8fae4206627f89952895a4c970fe1d61a928758fa95729b)
(br 100
(k 5 7 0x9744cb28eab90899ac8f30844e8a9723ceaa506b8fa5625689a5c7f28dd315)
(k 7 12 0x26c1fe9b3692eb92263fd37150f64c96e262424eb23133154dca408b9fcd7135c87f85b98e4dd0e266b103137437fa3e321ac63a6c308c1184ea8f8491f2771323284a76465094d9098990944eb2c706d1fc75419270eb2b4786108f3aa143f88f289b5361fc799173ccdb511264b8c71fd363cd3b47986b2b986847b041f626c709b3066e436270912e3f946e92662aa5)))
(br 91
(k 7 10 0x40c81a9459cc784bd449d4b0d0910d6b982864d2c324da8691b3b2b62648d809926b7a89f0ea7b25a86a2c799ad4b1f0a3a76830894ec53e9a759cc354a1922453e7b03ac369e7fa0c2851a47d924e44291b013253229b39529adeb13)
(br 92
(k 7 11 0x9b79946608379fe8fa6d3224a23e9379a6d1b051466091a4ed0b6486b42c3fe46a6a0282a6d32f50f34da3e304f320c9b0f3308ea8f958c110664a8c24b2b82a168f7a93b14d414ce276c71b4eb2b10642c1851f3b64a8c418639133b42c515594bc2d94d35d3d8f2b4784b97c548da6f03a9b6568f4dbce1aa5)
(k 6 8 0x4d9e7051e6a51d2f511a51905080a64faa37a8798a3899ac456561b4ea4fa3c44dea2563f9f4a38aa0d4ac1)))))
(br 99
(br 121
(k 7 12 0x2b43555221c205165f0eaf9216324d5a19ed5a21621e867b5aa3c42454c351942c06156c941128d186770d3dd0c4a830c36772b47a943e55a52849a948314b2b8692b82ae4949f213e3f9f26b528a524d6a3245abe43b88d1fd0b2dcd6a586896aa5ab13)
(br 129
(k 7 12 0x529aaaf4dc14a82a3d72435053555e355ff2b1ab1315e41442e12d5216a54786b2be26a313148e521437f9d5f21fe186124cd354a2dc7fa568d15af9202a55a80a25ad064a5b95a2b50197a961a07fa6e7b4ed5b254ae0a24b09256ff1fe8911e579ff231254255a80a95aa9b)
(br 133
(k 7 9 0x579728482be53434adea8f1297a8a53d5823fcaf6ac4c609aa294d5182f5a18f51395fe9aa519215b4d528ad6aabe26a3094bd47f8f54353f135b852c35154155a45c4c515579397fc4c478931ed5e7fcadaa9b)
(br 77
(k 7 13 0x4a56ef5143468f95bad4929233fe2a0a19d647251325bc56521227fc95157cab42770f519434543fe872513e455ff4d568434eb410434e7394fa1f3b2762b5017f9314353f4d5ba942947f1154a4fa4695256a7c49abc284e992a62ffb68af24652ab6861d44c475226733b0ad4c63e2b55e1134b4fca44049f5287556d356ed5)
(k 6 8 0xad3d4d51dc276d55ba2c09137ced4a296321258b9519da9443daac14683267694bd443c9f2be76d513e1ea8aa1b0f9da956e6b)))))
(br 91
(br 137
(br 77
(br 90
(k 6 9 0x89a0874a1af3a6a943ce9a2b62a534f546ca486a4a49652435e63ce9af924294a2a404d6434eabd0754f87511681ca55a47e02d5)
(k 7 11 0x46bd4488ea7cab4868753ccda3ce4287a943d4a6ab48fbce8a06b42c04809d64240d221ea8b87af4529aa3d4a50c6d511522e02254a579af63e12a5e94a8b87a8c1d3294a91529a3a48b59e2b293e55a2844c49248ab5aa48d153e450c568c2484eb67919f28a9444a90f4850a21b213a90d48a5d7aaf))
(br 65
(k 7 11 0x59d3e74d341ae9a8aab4649f21168590ba68a6a2b4f9da8ca793e43c96d3d16f352c3429ea5035a1aa53269f3b0a7a95164fa64a7ca546f50ff8189f14aaf14ab392da78aebd52187cec3053e2849557ca546d5)
(k 7 12 0x5356a4a49156848ab4b5354f58d90d29af515ed585a4c354ad2d55e294b57988793e43c4a97b0112d47d12c934bd44a886be4c95a8956a8609e5015eabc1235350ac97a87ca54919f2855eae41ea8b8787aa5a86cecbd1174d808449170d4b5e61aa8d276798952494d4ed393cc7b2d0930d1154b52abd4fa95466b)))
(br 77
(k 7 10 0x254d52f48b4888b87c7c518908ad94cfe870b27e878f9434a08ad23523052024164e17305a29011d2952e642bd8f90f048a560a528973e4a55ec7d46435250449f31f82c9c80a1a5353b50e4b095abcc2f4568bd80cbd1e7f94615b2510b94a5e6f01d69aad3ce4a112a580a3d6a2b4b54144bb54242754baf55f03)
(k 6 8 0xf30ff182b916a56abd27031159d8e60bd93a769f5290520a7caf5722763a49daf4d6a502157aa335ae5e71f)))
(br 77
(br 94
(k 6 10 0xf926a28e2a286f54ae470b048ad6b22366aa44355234d1223ac852e465f214d80b564703143568b525cf92529da1b158d82fadab3a863ac8c35acf156a856d35d313)
(k 7 11 0x12a0ff253a8869d526ad10a5693f05098c152a07592be55a990851f2918d9d220705226f9569053e4828ad4950d7cc6ce94f842a024a53e3acf44f93d03dc4e7b2912989c565622b13809f43e848e52593d87d49840e4729227093aab5aab5))
(br 137
(k 7 13 0x74a94ad2d44355a74af4d50c1528c17a864ba56a4a4f902fba62b0b568a53043d9821d41d67aa6b05062fc2daa9308aab56a13eb524a8aab5f24c8a6a4aad13e80ad54a40485ab44fb05aa294d52b45a94a6a95b0b649153e4a530425aa548d2b714e452a2a912468a94a60c04a68a5859151f2a538ab4c95e8f9085c555ac910b64a9415ac985b5506a3)
(k 7 12 0x86b2421ab52b59245c8bd0d4a14a7f50d7a8f0b56495aa18c93542d4eac1115414fe4556aad958435925ea2c86d0d460a6a95ea4ae0ac103eba4a37a8a51d31556b245187acad82d541c2c1463fa4d5a060c9d0b9590b56c1486a956a2532b24f01216ad146c16a894a44751ab010a580a8d7a23ca33a4c11371f260cae0a1d592ad0e928e1aa525660b550703))))))))))
(br 128
(br 53
(br 90
(br 100
(br 87
(k 7 11 0xad3544992327e935693d24ca56aa0f0b09b568a51de9312f91a6dab0310a0e240c768683843902ad13685a6a0a29b48d0f42e7a7d6aacc2f60e1372508fa1c755aeb0eb2cc47616ad40897c75122f50aa3)
(k 7 11 0x11b0720640ceb79a6c8788d11623612f39a8eb27af3a8a8c819031156ac4d361438ea4aad758eb44de6c70a37a8a36b9234fcf318e4561f134dadc47d3f8e8eb11a252eb8789b8fa8e4a42c4264a8d838759ae48445cf5373f7984391f4dc7513116a8b5c4da6a47d254d51b096aacc10e9d9e6b9246f509a9f65e9ec243a91a236671323a9a892a3b5146bad2e42431ae546cb))
(br 132
(br 106
(k 7 11 0x20e2cc59c2d47350b3818b6aacb72dab389883aac79b5c87ace6a14b6bbcc6bc0ca5ace4a8d11383929205661c483a1cb392a2aad20e918bf599514d62abd015f5751d6e1612e638d726d475b7985455951cd64653d0b50c5785154b3b5fd6cacc8e071d)
(br 94
(k 7 11 0x17e59bcc9aab217556cb26a2fcb379857aad6e23d96214869eb390e641d2f57925468111a16e51a3451a050d1e6659d651a1659cd6724553d1468596735429643ea7a4f62a47ccb2ce3a3ad0b32c46ace6ac1)
(br 142
(k 7 10 0x27d1aa31665b859ab5462cca355d830b14a49a462952351840acd5a2acd717ea51666ba358303136469232871f4bd4650d5a2945190b47d668d60bac558ef42d260919faaca340b2c7589fadd36071b38819ecfd6622c972ac4fd56816589b2dc938fe5596e811464ce7a28caba58ab123a8a8e5e8d6b8a30eb978a3998b99fa957ef3)
(k 7 11 0x3896e79c34123519d6f332c48dd60a338c5d2379a961a20e4dbcc79aac7592310e2893f3dc95e6d71177989e89fa5bce4ab346cd44fcb3216eb9e95a2073d3a89b206ab1d625eeb4fd4b798a381b5ca5a7ab30eb838d7519135bbd51b29))))
(br 92
(k 7 11 0x4f9264dcfc26d5aaf10b49b045995e0974dbce7e0a34a97442d267560c140974753579cfd561d73f598b34744952e24a978ecfd961354955621eab21e976592543d6705081a26515584fca29765847ca29759c75828d06751905085ac9055667f0d0ce1767f1d799254d4145562acfe0fb5985c7582a5)
(br 68
(k 7 10 0x105354528a31aef332e0a0a326e7b131564d89b59b5daa7d1138294121635de675a833952c343553643505529ea1aef31eab732e7e16651b5d828d1029f982093accdec1469aa3cccb15e9f91b253548591ac149879cfd6f1d)
(br 148
(br 44
(k 5 9 0x1253cd0724cb7354759226b8b74da342cccb7a9d6234b76b86ba34b74dcfc8e8853557aaf)
(br 36
(k 7 11 0x11321f070818987d2448193acc40840a8ccb5ebac7592317aeb1e6b393875cd5234d8519aab33cd078592341d6e8b08eaacbd3882fde665c74f5858f34d8d73d56f3f0fa474ea216a347459ab4b74090706f24cfab30fb236a8b7166d51eb075eabca29271270b2de3a1274b8af49b549aaf4fac1)
(k 7 13 0x44d072264da1e2064eb30a35ebac8394621d5a24641626759ae7d1363ad46f50cb3cdd71d3890718e5f996eb11ab348a2c7596d4f4499371d7996e4759608759887658b32dd371d56cfc474598f583af4e24fcb320f0556824d6683a467d246916aabc8e8499d55e3ac25c9f59b5d1ac1)))
(k 6 9 0x4344d4fa4885196e57c4c5195f237aaf45986ba26af91b54758b357879b5c51bad1a304af6a82abacaf0cb9395e9122691881a08a31466095f13acbd57a59))))))
(br 94
(br 105
(br 81
(k 7 12 0x11d3ac30d1a1248b3ecd445d235790d89935939357591f0b98990748d5e75d9c5cc355a8522644d09919822bd0983891a531f75860a4683c25273ae6a48ceb3063a9524e89a4244c65c9caf599820af94c4e0f052162bc37d3e260812560e27281b3abc2555e47d3c4e6ceef9188f2bc91982ef938a0a6a4d5d70726b398fbd453d1f3e81f53242d3ca7c4d17a687a88f61ccc52e1275cd60f15)
(br 86
(k 7 10 0x9e849949731d16e4097225d9229ab98689b25cc9091d34c94bae67a851228497213675bcc4ba46609d7438ea540fa4d93313a691383c5441d220ff83a44922bc3f9f45992d83a453213d5066696a5d7305)
(br 91
(k 6 8 0x1828d17244cff42a5c9522a3488a982732423f955ea22691913ada5d729911e41d3227e90c1d2aaf)
(k 7 12 0x1d5052549ea0a850eb1052448d226858fb2c42b052e3ac44d2f1f116429bc27290d9c8b7a8cb8290732e2aff4cacc4692e1ff350923fcbf0512990a72f54884aa5c4a89397e0a917987aa3446a5c485137aa45960d3050d284cd582ab1d64796717c90cd490bd50548875a147aa6a4265a494a90545532af))))
(br 87
(br 117
(k 6 10 0x14326c3d62659e4650c2949559ea31397a8c89a4622a9b97891923324a589cb51da1ab442d6623a42e5aa589b044a8fe485ea0a5326272d8586198450e423253b8aa8e6b07)
(br 129
(k 6 9 0x2950709ca9aa55691983a45211823bc9d8f70727283acd0a41cc14a92f12f42c34276858c88564939536132d52a8c838852664248c859374d488ef091a6e9e779ecc10fa42acd46d5)
(br 137
(k 7 14 0x50cc1166d52170711650ece3549ca95153069e25b0b83a8c214d5a688525a953d4d591a2a2449ea6586324a54543d6168cc1cc113d4c936d55993915b91d0c3da4648cb34d860a46d58c86a92a42c8c8132616491072cd0a43485a332d52a0a48daa4862b3b132455025292a2cf2f42d44528a53052a4550ab751d5c4d8a521b23454b35684f49290acdaa609215b8d525a86a949c9aab330497c554727)
(k 7 12 0x414c12ae4864ed541c3567a1274cb564241c2b735466cea888ca9535355159dd5c7a9aaadc9d4723056932a58b9054d60e45c7a8a39ac1c48932b314b51bbe462b4a50fe4f6ae93a6483a4656c31212449ba18d54f46ac86461ab210f583a45661449cafc91d3c60a46ef1233069e3045290ab3abd0c969397ac1d470b))))
(br 81
(br 96
(k 6 9 0x9513349c8f9cd32f512aeb0d21746f4c9f41fd3246882a351ec311e0e28f61896a5f1323e7789f89ccc8fc9d6ea5)
(br 69
(k 7 12 0x11f91a0e85cec9b0fe4fc4c4be46c30bf489077a94a455093d4a5a78b722a52a7e262fc5fc1d87331664bd0b1fd4b030d53d6263d5963d62a23f213d54a2fd67270de0ca429eb2712242cd59626b2f41d86244652157eeb)
(br 132
(br 91
(k 5 7 0x11535491a2b57102a52346a8b926c92951668a92342eae25f354566685)
(k 7 11 0x2048d2544b8ef42d7e910eb5fa144091a4552a204da4550b5117e1eb1fae8a59688fa6a7f26c6ac9e2a08156c54a69239cbd42fd02d536885a9442d7f35119a6c548592f5251593a6af512e91a2ad54894d42cc94d4b325a86a7a8a9674566abf42cec4d8ef4d49192f9abd43d92ed54885b3249ac1c22a75dd65e41ceb48e72f5166d54091541d2a16d0b3244ba0e75cd437acc838c9a69d68aafd0a49))
(br 150
(k 7 11 0x48c40e0e1df1529646c3232618b926cc3a891548c9248d335bc742cca197ea585865a7c65d3e4629ea1a960640ca583cec2e6465992a0379f5030782897c662a27c7f0de4f8c33fced4a294215724bc9f52d5d6f13089add4a16eb94d49516ea59191309948b2e2a244a50b9296a22e4a55bc7cbf59c9c658a532d3e2a29ab2e5e18c9f26b6710a52ace3e244652768525e9da957eeb)
(k 7 11 0xb9474f526a409668ac9c858819392f1671f9abac93adc296764d92f899864bc8facc8fa5ea54543bc8f61c8e961354769e89a949194ac3998f526a6ac8c5cacc619eb151322872f34a964e26aa524e8fbd515758991331d13293a94f512ab92468a94ac30bf93a5e27cb38fbaccf51)))))
(br 96
(k 7 11 0x24e99a9443891a265b1eb3310e7f4fb2c1c50e3fd090d53f9a51a0d29752aac414d53993e55c49dea22dff334c889d5c4f88ea6b592de3e16f137fccd2eb326a23d5a4c8368fe8f0fe8b52b0c4d51a6187aa6566eb)
(br 75
(br 101
(k 7 10 0x4863f3b3cc3bd1948a124d5722dcef7ac8c8f92f48935415721df237a88516f2f4f61251cc92de273315a429222cd133ce8e4cc48acc59bce6a2b4246269ea429f9184cbd44689a9a50ab95bc9c568f34d53e23eb326a9f469132b4feeb)
(k 6 9 0x93a264dbcc4cd5a5b9094cc2d824cfe43277989523a84b547995aa581aac8aa0a227191ea82a360e24e899d68513693c15e6132f542499bfdaa24690a668d12344d1f5c848cd3337fa156eb3))
(k 6 9 0x1ea8ac9c3cc6990cd53ecb08fcd5e632c292849a66af34f885bcc9952afc7f90e32c52bcd3e4d4529099abcd7eb3))))))
(br 86
(br 130
(br 92
(k 6 9 0x31caf34c69cfc7992d51a944d96e4b69a1373f7988d65863a7e99943a291453e564b6274d69a5c43c87b0c99a1ecb468c332e4e4b61644c4952e235564b54549c7da6c1)
(br 76
(k 5 6 0x3e922b310ecb11541d8624f4559abc5993623c7f6187f2574557857acd22d3)
(k 7 11 0xcb1fe5bcfc34d870705160e4717522b31566595e3fc46d6586c10b732d2e30e0e20441d5e2bd03452164d95e7d0ff558ab2ea456624e93196ff22685abc49b0d82490b3469364890b16f13578cb25699accd37f84d96e512358621e9fc7c43d6644c9b639a62cc9f5788d61cac4693e2cd2234dfe2968d61ccc5b9969f9821024fbcc43d1a5bd0cd559c9eb279)))
(br 106
(br 87
(k 7 11 0x45e469b14a4f48b4ae4683c2c28c91a6d930306324c9926c5194b1330f55e7b0b13e4985b4cc9cfa1459492930a4f1321627e56266061330f91cf4e24f495d1428b134f63261092ced179c8a3918f5021ec4da04aba3293a7c2575725691c3e7a2b30f93a64f2b3)
(k 7 10 0x266ff9eacc49e3a24464a4e8784b2c2170924e85a459627c8f93f0913e46a94a5a6d66a314a4d922a8859c9cff0f35296713459154742cd1713166ff2490b3fc42d1713648ff1fe89d343fd36b33c90b3cc51acc5192243b2c59a9a8ac4e12c7))
(br 142
(br 100
(k 7 10 0x2668188fd0dd6b311347e6647dd6cb10b256c32ceae30ca1c4c4d8b326e8703a289b12e479374375abc50dd650d865ba160f25529489a5536c7206899039da2e4bd36494952761b62ea5a18a585a8c7583ad33432aa2a48c9b3ad2a2573d2465991f75d2e4ad3)
(br 76
(k 6 10 0x23c52a4ab332c2267f9d65559821e7ef310f1f44c49caa799598fbad969712e22a7f23d865b915495661549165b4c69a862dc8acf469ae6264d93d1452ad0d66af)
(br 92
(k 6 8 0x2442455669996973044798e578af11ed3609d4185560fe4d9b54628c4fca29b136799858e11c899fc3fb0c79b1d82a5)
(br 60
(k 5 6 0xeb30c31d36b72cc63863a6d6e619d448cacb04eb618f346559495668d)
(k 7 11 0x65cfc245969724ab318630caf3ab044b8af49c57c2cd36092460902304a32064a18657b04ea1469b14660bcc2048b288a38b90b226a1bad0e4b495a2cc179b1d4a25c6589721d566195ec10c332dd68124c644ba46758619a6756086396e612454a31c25cea31d4b434d850dd6c734e3e5148109f47d46a5598c108760a2c38a5c488eb51a059709)))))
(br 138
(k 6 9 0xeb28c63c4c83923598639825b8e627090cb4b8b3578659f5a632ceb1d6af34e9a991862772b30ceb18e31d872f4d913226c32bd6e42491bacff21307113a293384d35a6c9)
(br 134
(k 7 13 0x47dd693b2cb74b90344cc33acb357a649782458f2f8985996e21cab1849163c4ceb2262dcc73ae3f45ac830cb32aabd323cd132dc75a0650d2f53626619e6c70c21b53685a8d72a5226137135b913658a5519033cc95b0c14b2da1c4c96c2d8e40d1312389adc819034b9661854b4342d5e2574528a84c95a6c9)
(k 7 11 0xc728c09b97b1cb31cc24758c33cd8e22f4351ae4990c363828a6d4632cb31965ba5c7598659abc5cb4d33411022cd3218248d3c2bd674561887a66c3116b334dfe1a67123441d86659668184ca421eb90feeb658b314a59b0c97a3eeb6390709ba1c0c4d831a6e86eb123b3936b357879bac5798643d1f75d0c43ca2c5e868fa6d460a38fae459a3f450a35163eeb3fc8f8a315f4b91c25a6c9))))))
(br 82
(br 96
(br 142
(k 7 11 0x40c759464594485c1451a2681aac4992e2dd16f305f9b4a23ad1f08b2890ec71865b90359d46639034cd7ef31cc6442c63baece818eb2ae3e1e621c8f24f59819c4798a3859a57f0912e819164acfe30cbf758619fcb73b9031572b206bf939190bab742d0351a645f8b72ad2e30cfe2acbf8190b3ccc363855e267f0d2b713bb3c2d46b9)
(k 7 11 0x8cc4d35133151e63496e24a69558b982a349ca562165b9dea3146d59184be269da8c95a26c7257038c9099284ac4cccddec318e4ccfe4cd6f138ad34425ea0ef91c541347d3f8c74cd6e1fd0b18eb77ac4e9a4acef1466d186939465d22631ca385ae60b2d))
(br 87
(br 134
(k 5 8 0xb3a1a1630cb393a6444e4e3248f2ce863fa16a3226b7)
(k 7 12 0x30cb322cc307097a469dc64efa69ea82a8c64a4e1a54649c34a8d0a324b330b5491a0649d3214b59986819d64b0c32ce9a64a0a6183913226c35b877c8c97a9a9d96f1315648d0b4cbd485c15472d186819d61552f25f274c89db0c2258f135b831e26ab19263c0c22c8730acdaa2648cc9484a32599923e9849796e48d2f2ce97cec85c5e324490b648f5471d))
(br 99
(br 121
(k 6 11 0x1050b75c9136ad352d0aa458bf44ca2a9b2b2b74f226a69d7438c8b310b48afe12216bf448472dd731d25623e864ad13256bf3f85fbad138596f0d)
(k 7 11 0x23b030aa11684c74a6a0b2d1e8b936b0c535de26c3be4b1d818a690d4b556829c44154d97a6e2685a8c22e9a09f9863a96aac476434d4161610b0d4744cd2d449334590b4d89adc1130310e44acc3390384aae3a19c485334ae1689a2c4bd3650cbf8592f89c269ad5))
(br 81
(br 132
(k 7 12 0x6f43c3e90f49d572451a9f23a4294f3bc2348589d5e9a79adc2af4d4550d898b72360e87848992a6a2f4347836d35dec32160918ec0ca6c2e2e2166d21681cb436c7475c367609da6767176328593b4cd5142cdb1d22e97c35e6bf23a8685bc4e2a30c77a16355394964ebf368859de81afd22ab)
(br 69
(k 6 12 0xde9b2344d8df0f226798d54150d8786925a8ea244b62a8529a8e98666b7089264c943606878f5325052653925f4d3ce2644d274bc8ac3dae2dc8d839252644be062249999d35dec3)
(br 150
(k 7 13 0x1130b315375a0685afcda994144bd722272f41d86ab0a6a3d864757e47d66f316641d274658640c59c8d7248cf364c9411340cfed75c88c9928f139899fca1a3250d932f6188d2456641d0342d7f3b09f4be2627e4627c8ebbe16272a4a246921679a2a91a148aa3a829864e113a4a24a4a325c98489a1666b7)
(k 7 10 0x7aa0ab720ac320ab3036cce2e91a2a3ac36b0c3f96f1397d342368a8a82ea9e919a445d92891e8c92e49936c749ca2b0d29a0c91ec0c3ce4eb78e86196e22e79c7489d34ba89061a369a2e430e2ec98ea1a610f3648b323e476669390397afd324742663b2f5c9b6a267))))
(k 6 8 0x13b21c9908d8f93ef31e6838426871d4351ec32324d612233094b60e4fc8ca172d4c84fcef1d79afc10d36bcd5611f44e3a86bcd6e97)))))
(br 106
(br 96
(k 7 11 0x8ea54839f6ae1f58e0fa8ea4e06af12a469ea42cef3e844e3a951f55e14d46adc7791b030c63f85b25f4d46bcdaea30d7518da3e8c725d0a35caf12649dfe6d11d4f64e859f53213f09089a4ea34fa3e25c9aa8e1ed71059990587bfd1ab30a32e8f5368633bc7f3e8af1b4579f5320fe7d22681c251aab)
(k 7 13 0x22a42c9b36a641134dd6d8eab089b1c8989b91a8d2ab721e6b93d485fe84887a3ef521e8fc248fa1ed7519190aa368553ec9c3cd236b843efe83cadfe8d08d2fd360de4f9e4faa34cacc2fc93a5691acc919671d13609dcad0bab891c2e1f3d216a32468a8672f8a348daf27599f53223b2341d2aaf))
(br 122
(br 70
(k 7 12 0x83b4c47c9b69842d13a6b4c87a269765ae4123324ffa192d4fc8b83a5c4847b8f8379ff2522e0ed34c848a5c27e90a8a997fb4d9643c6f2a20c989d5ca9aa31f49e5a9f51acc43e862ae2664287b2e46898971af232cc2152f649330f0b3d6e268589b35e4659d5d4644c5996c4c913133234bc848fa16266267f29e8fa8da6b7)
(br 74
(k 7 11 0xaf1a634d32156699a4c915e69a6546b920a5191d4f8af21669a8d32c10af156c722c91982325059684d8d257983578ea8e2641cc73049198283a8e1648c90a471320e4a54189851c1e163246b95e9991cb425cc1a1c75a6b7)
(br 62
(k 6 9 0x1de41da60379e616a311fbe86f47cffb3b4d66123699de1bd66a357a64146ef0ff69c4c51c2c939a65995e2176751c7532c1)
(k 7 12 0x968bab905197572b70cb1b52e226b74d82ea6b3b45c89a2f4d51b2420eb32de521a6b32dc49cef42d7e5ba8c5bca4ba21647c6f69accaf15785a2669ade0a17ea3182455235191335da6b70c1859a6af08a82887a8c7fb4cbab39e86990b5fa8c3aca3858759bc91a4aff69acc1fe7a42c77c8d46af15e42e7e42d131472369ade9a99))))
(br 130
(br 74
(k 6 9 0x2ac799a623b0b57b0447cff69863cfc4b8d726e7ed379863bcca31258f932d360ae47993f44da605596a3b130c18ec2d5e44cf34d879a5c226b69fb4c47d13699e64752d85b0572b7)
(br 96
(k 7 13 0x1a64cd0f61a645167e5b9fe4f8ff458ff698d7256ff16d334b86927c9787acc3491d4484a68a7327e93a6643c7444cfe253454cda6879a5fe3fc114ff2726a4cd357fb4cac9599ac3d86ab11e474879e64d676a59a5aea31564f899a7c89a3e93aacfe24ecb3cd134b90b1334bacc3fe3a898969363e47e4aab6984bd5659cf61eb9)
(k 6 10 0xd3196798de41dfe1bd462264d9af1f1bc49d96ff69acc2cda61aed32aadc2dd6616656d3b6b96f3f799332272d658b311f4fc9b2fbcc8ba3e7f8774d967251325991f4cc59a9b134badda6b9)))
(k 0 0 0x0))))))))
(br 73
(br 106
(br 87
(k 7 12 0x95419374309581b5c26d0b4c96ab314335e26264c1182952944d91eb5818a513641d0c5296a8f858b559c7490a0e1e6462acab9031909959a6c59982b6c9e2648455c7422cab9e8d78ec9c21545a3c649b246324b58ebbe0623ca514ac92cc31e2651b04518a38e8b39e90782ad6167d0a33e91e23d078589b16ac98988290e8120a439c49498566ad)
(br 96
(k 6 11 0x5fa94b70f5216a55f849d165bafc4a91a9f116f340daea307d6388d11b2b4bacc17e8c932a58e90747cbf84893c2dea2863ecbcbf296a2933aec7e26ab)
(br 90
(k 7 10 0x4f447d5665966670cb3e9668b21641512ff15a5983f996639f4b345c4c2cc6597e1fd0e244894dcfe524a45993f65a1d931d14589859c4ca34688987d5591321d96915689b08fcfd9659a1c819e6bf1965fa8e3b09)
(k 7 9 0x424918fa1cab2dc49cda3e92146832ce28756acc1223eab596112d75b893a448c96e225e649d1d81b5c3be3aa55fa8c48822536955b81b5371d44c44a555607924ebf36a6c44cff3c9f5661664257f4d09fa06ef55c754ac7))))
(br 86
(br 130
(k 7 12 0xd323e1f59697226578af34d8707049e8a75215965788f61b0444cff49d2e20f1342d5eb307d2456665886c4d0b578cb20ec369a6493a262bc59a1ac3a2885adcc315eb3488b721ac332c65a3e47b042eace3aa910796a7e41c859dea551847e6693b2d2e27e83c2d5e45d1f25647d969724b07698cb127859a68f1964b54569c7d82b9)
(br 142
(k 7 12 0x65b0465bac5b93f3048b3ad96b508ab2c5aacc2e5971f99a060c98fb2c4facdd6434b357c4c2e45c9d58211ec13ad862956621b2b42c48acc9e92b47966eb5783aa5c5165247e325cb0596424b90c1859deaf14384992b303960881849721167d64b2d6a871d65b8a1a6c60ae5a6294c11a6859d68f57a54172ab8f90b119289a679bac5c9a71f18242cab52d0d1e30dde4bca1bbc43c7c3ad0e3ead596a3)
(k 7 12 0xd328cf62bcc3608a3528c13ac819d6af15ed30a555883b25d6a347824f4b438c951b2c51b4c34d92eb8f8af2644250ac915ea559c946196684848b2c43a274d4c84d90ecb1234bdd68f28a89acd9315089a5c43bacaf4c82450eb318657a6421546b95285aa2c32e4e971452d686af1960ea32cad5e8711e65a8d930d)))
(br 90
(br 130
(k 7 10 0x86a16b710b3ec1c89a4e4fe3af31023387d45b2c44e0e4fd13167277985999c8b65974598f332cfa42c59c4e7a3cc65c9c958cb93a5e2ccb7adc4e1a851fe3cccb938f527f1d949274fcaf5cc94216958e91242c859123ac7425d9659a3572c1)
(br 142
(k 7 11 0x408eab717e40bcc5f90e27f29425021f592cb1d62ad6e13675166ab1669fae43ad030916675ca5963ac599d69fd7484a05e65d15e32e7e7596632ca5235721df0311e4dbac2057ef30eb40b2c5face12196a364c9421cbf449720c73eae54a08f51a248985d25d9659ae51ac1)
(k 6 10 0x16f132730b7aca5021b47d21484c95933d02dcba51ce65228c75ae4559670912a51ca44a946c992a345788f996a3758bf8491a17ea317e2e6b2f35288728c938a384c95930d)))
(br 82
(br 96
(k 7 12 0x21689d348588fbad0b30e6b2d07d898d723c899327d61c543ae3e8995e6b97e17f0b2265fd7c639ae8997e7508f6394642d7e9917e4cd034ae26aba38464fb1335d2e35ca30fa40d4b6bc4d871d11e0da8f958af2a296c7c97a5a93b5e2617f1f23a93b5de625b1f09f8ea3e1705)
(br 81
(k 6 9 0xd723c479dec70eb4963e24eab4151e54482cb5ae77ae46b91e0fa8b77b0c11d8ba1b132a2f33d8388db5140d1355882cb51d43616bf)
(k 7 13 0xeb214536124165a3d2126d20aaf11382861c55ea414619d6f59684d91675b0c2ae86c70ab30e87272e63a28aa90c34fd2d6395f43868b325c41566819214158623cb326dd6c7206af92a646187aa0ab320675b0d5220ac34b90520a610eb7aa0a7d57c1c06fa3bad662cd136390942d7e25e3a156972ccbf0a98ea4e2fcb389b1e0af3)))
(br 122
(br 70
(k 6 9 0xc3075aac55c1da6b92cc20ad310a3ca5d722147954b2c939134b883a3f2120e8f91f85c15a6b718635d6ea3)
(br 62
(k 4 6 0x974cacc28d32af0cb49d0b34d32c1)
(br 74
(k 7 12 0xc720eaf09fc2d23579a6b70d382a3ac11821a69917e28cc734d6f2916e172d38398305152518d35bb265a34c639235c97ea3113639a6b7132c18ec7c14657c1e163042e8db076988175a3c2dc82b05a6305d6d7)
(k 7 11 0xbf28c82acc146b9828b72cca34c97494885adc59b2d9214657c2cd30afa18a32e91cd72162dd2e57acd3244e0b3d0b92bc34cbab72cc1a65d5b90759ca44b8a377d353215e7915e599968721665afca364835d5e44cb3a7ea6c2d6e216af59a64a914634ccb16e659a65947c57acd3234ae60b2d))))
(k 7 10 0x4896641d862270749c8525c23c9b9290ad35c847b4c54b2cb3166c312e69899accd32d91f23cfeb916651b5d822e45b8b7799a6d71a635d0b5b8b935de73f45434d6e25aa3125468a1b5e5ad35c86bc4c7d57c1c4390b578f312d8fb4c8ea5b0b5c9573cc47d46d36bb052b05))))))
(br 63
(br 82
(br 97
(br 81
(k 6 10 0x4be1a8b1033cdd640cf34584262eab21eeba1a3c4262e868eb1d75b47afc4591d49606a1bbc4b4c13d8306274d3cd16d721e7992d1f49b88b93a1f0d89897c752526e97c36069b)
(br 95
(k 5 6 0x86a6486bcc40d6e25675c35e6a921a24b2b40d1eaf)
(k 7 12 0x8aa3a8f136a91de1ec95a2c8a8c90a295a663aeb4791d4351521b034db1c455dec129a4aceb4b44acef97a2c4f4c96e22d2d13b3ae5b4311d47cacd779c8460863a9641b063a305ea2b4f304cd362a2e63ac13e860c75ae136c712f4d95ead14d45adcf386c4c256c70efa585d4d895a265d4358f2f4c8b956845c4d6e26495a26a925689b1de614b3b9334ad074314b5cb5ca1a76264b995a3d8305)))
(br 121
(k 7 11 0xbe84a4e8f2128190d9fa6c28cd250ca321b1384af482a0e49c969f6261de3ec110721a5ec7e4217b1f5189fc7c8fcec8fc9e0a20b2789adc2a2849d67b22d1e43626c708b5189fc85054d8a322d6e11951b543d9471d1330560b5c968eb5ea3a2072d1355ec248194b639471d26e95bad1e3ae3e4b45498251c75ae14b55e12a321222556c727e849022a8832252ba3bae1abf)
(br 117
(k 7 10 0xc1106af0ad8997a23b1360aac43492a1a81ab5361cc7b242242753dd0c0f72f92c0d1e11f43536ad30626c713321a1ccab47c0e4a22681cb4bd8384ac7b99a271d60afc44d1f868a0c7e5a4ed25535ae23cd7648a6a5af523e899276bc758253447d2fb3a071d06d559329d92792c357e23f0920ca18e2349154b53583abc59e3e86afd7aa3)
(br 129
(k 7 10 0x226ab2fcaf226848fa1371949d0947a8c2b54d479af250c73255a10956a3cd7928b731cbfa6b541dd562b457b544d9dea33e8af2ac9b136a32fd1e28c9b6bc74569135b8c74d890a3c47cac5b95b13558ab5f88b4b43790b42abc578a1d365e5fc25470d)
(br 137
(k 7 11 0xa18fa869431324bc355a50daac718263a124d90623a4ce5ab71338e90596b048eb549692d9cab63e264ad18ed51498aa5a208a9264be41b04fa18ead2de1aab16e578ad454bd23a5eadc96afe3e10943c2e8a28b3baacfa2734b24f092bc3badc9c909a6afe1a4b45163a96a2ac125a6093e23b518b9ec4552d4750560a2daea3)
(k 7 11 0x2b686c710623cbf0c141c1e6623b2116a6095f05a1aac9396d2434d6a91f4248fc9e5a8688f47cbf8e85ea3c7ac1c4b50d9c92d83afd0215f4323e96a7707828424c19aa3e96bd499c75de49ca1abd5aa3))))))
(br 94
(br 81
(br 97
(k 5 6 0xcb204609d73518305182878c189bd426d323bd1332cfb15)
(br 71
(k 5 10 0xc993a1e99a76cb0c99db4c5c9ea4ecd31eb0b57c1c69c54659a61a5ea1a55ec1)
(br 188
(k 7 11 0x25c65993150c98a92f50d2aeb09b8a91a0ebb3cb4a69d70d29b15428eb18275cb5154ac243091a1b5322547713975a6d02f5030b4ceb4a832d2e75c3464a9a44d3b839d72d42ae44d9131a73b659d60d38989da650965c54ebb58d33047ac1eb21a6cb3049da0b0710a4abae8e7d)
(k 7 11 0x10b0737a972cb12f7aa6a4d62aeb15e26e3a1a685255d60d336a65ea10f75a14955cd541a6852557220d5e26a851ddd6182f52e4eb658973ad37430cb26d2e4262a12d5ca128575c34608ee839de41c9abad5e50c9d9172741c93bbc4d5eb0f42d967d))))
(br 105
(k 7 12 0x27dd60bf077aa4483a2a991964f8b73d5324f03eab4b732d2e4c8454facb4f83acc14fa144c9363053ef51964d8b74cc54bb1309b244b94fd5a44d156584da64c37985ba658226690aac55c4c56899c842e4bb354a556ff11eaf83c140faab838652147d0e220b594d4ff3eaac27e269b65a1c136ad4b9d627cb76090909b8fbade6172b72563d6164a53575abe0e95)
(k 7 12 0x1e64252d51e269f30c65afc2e9064d57e5685fcd5e6ab0f34d8a19e73f658899eb0709126e7e590fa4d86ac562643c2556b506ac0c82bcc56c4d562658618675d0c968c34b60b33109ac96f1308f94e6661884d66268765a5c0d28d113439f55644c5d15a87659052b586c108f26e862448aa6e2611696c1e0620f0305ca0d2b4321aa1c4dd62fcad30586af)))
(br 106
(br 101
(k 6 10 0x7aaacb71228491d0fb094b84767ef344d364543ec2546b51363d92e25c4fde689a6ca187921e6679a269128e3e22ac71928e8c984a5c8aa8cfaad)
(k 7 11 0xb70d7458f61ae952356ec10ad6395e9b0ad63859424895a8ad5b836a643d4da2ea248d24e8a9f582ab03db1d6a44d5e15ac711344a0eb511a3eb055616e5fa244197e4788f3bcfac151c2c568a31123d8d764a6d6a35d6e15ac72dc9f90784ad5562d48f2b50757c0c458f6112a327e9b5a889ab58e0d760a8d7e31c8ea2644e12b521252d27899133eb0556f3))
(br 86
(br 130
(k 7 11 0x9b2bc0be911f5564dc4c44d8e41d6ef305d5b9365784d9074091b593c87d26caf4cb4c305158fa1a50dfe12e998e82662b1f4353641c46aa4469e44b897968ff69a64facb0997793686879478ada5665aa4991328f8a88d23d82c3023e5dacb04839831355851c1c97089c7d1ac165847b058645d3f132970755588f46b048fa5a92c1da6b9)
(br 100
(k 7 11 0x23d1f3d88fb2d2e47d2b10e2cf3b51d0ccb2869575c7434d365183ce5e43a6ca37587fa0ed30f2c3069c765634eceeb47825d46cb34c5193b0a39dd2da6eb8fc944ad8641da608ea1d46cb1094db4e3f1504f461cbcea9b32cf63ccd31a679b2d2e30c8bb4e2b0d)
(br 142
(k 7 12 0x60b4c2a4b989b2c2e68e0f25cd0cd3173137faac758ff455362e47f9e51ec30c332e5e4a89789adc6591e9f85cb4c43946cb4b85cb4c47b0c5cb2d8211ec323e54b2dd68d08765a2a1433cd1ec323e21ca384b2dd6810ea40cf309b36b4ccb9f8d310ecb4b82ecbd131a641a544bd1ec322643b2dd644cd312b3fe5ec31a68fb2e2a99)
(k 6 9 0x1867b3047f9868f1e669c7e4b29113534eba288fb4c9715e7fc1c7fd3443a9aeb928ff196eb34c32cef97b0c3ec4c758d332dfe32d0d89d362a99))))
(br 90
(k 7 12 0x99a26ab25d961365fcfde660c748a8da212a386857a2aa30d79fbcccb8ea041ae86add0b5187ac1c0ba7d8398313558970a9226a260aad961123ec4c9b35de70508491660b5d463cc84a3c44e0b07079a271d44972c15585d079c767e2248ea0ab960aac898892e50e97182a365a3424ad742d4626c4d946d77980fb333cd0e970f343a6c4267643a8d96c9)
(br 122
(br 70
(k 6 9 0x11e0bf0710583a3da62ac9734c34d574323d96b92564c99656ceb0f2cb54844a1ecb23d46c319661897898d7519071471f1398fc2c1de868fc4da6b7)
(k 7 10 0x17e57bac26499b2552cb15e42d135bb4c2dd3225a5d22a8bd3592a308126413264cb60f0b51857a64548d751b25d611f5191f41d32b90a34cb0444d1d8f88fcedaeb769a5413264b2d8632c519a6995589920ec95787fab2ab15e4acd33fd56518ab2b2a38ea65827d))
(k 7 12 0xb93050b5186bafde60af83ae5a62e4d71aef32268f9134edaed35b84c9e61ff4d65aa444e0e6194d14796a5d9611e2fc1c2f9253cb2da6b9226659e6618c332d2e0f6d7518489ae99092c1d1347d56b969adc5b9464747f9dc83558cb08955bfc0ca9f6584b5252faada6b98f82ae66cb11f2f96ed30ab69bfc3fd3555946c3478b70d2a36bb051b05)))))))
(br 68
(br 106
(br 81
(br 71
(k 5 9 0xa506ba168b11d85c256a2ad827d0c9439566d1095a9828d)
(br 45
(k 6 10 0xcb08d4756a60b5c858b3182d746c3c46a7c8590b26cfa18f0b16a9b8e884d751b1f04251d81accd747d3629616bf0fa2fcb58e9ea305aeef)
(k 7 11 0x60bbc8ea4ebf1822fe125909a2e89f4691d52acc216b332e1e4f8c1779f45b9274f85bccd0349d7e1563da34558f63d67ab7879ded708f97f0b26c305ea6bbbcda16665cd48fa6c949968fc2c5a8d760bbcfa2ccb72d4c112f59d1f5b9ae47d0f59c251a26c182c7859364ed6f1f099c4d6e9f26a5b89dc0d362949185afc94bbe3b93)))
(k 7 10 0x65adc43d0e3fe0ab3043a349f08d82a5d6647443c2451cdaf510e899f556c1085a269b32d6e0fb351825d089c752ab7122a5558136bf8e9fe23a6d1f6269911d8991d5fa9566c706bacccb26c4893f117276b96eab82899a3ecb13546a3a4bacc599ae42d136388eb26069b08d4754aab4388ea6d7eb5))
(br 82
(br 81
(br 150
(k 6 10 0x16e6116e5491d818ab235d6798f3476174729223f495b8bf2dde616eb92274985c143b88d26d1e5781ec739daa4b726cadc9d7ec311691a0611f5bbd4a6c7616ef)
(br 142
(k 7 10 0x4ccc720a55bbcaf1154264681a16426674d11fa5a6648c4d9df0363c94a5a6e9991623f33a8899a16bf84bcc55ee25d50948c49d4361bad15b0861baeaa206b715e84d0c81a66efa6877d0c2e87a8f246899e675a66d722a75c7ea32f)
(k 7 11 0x266859e70524a4852582a3489a1645d251e685c860a1df3311e6b9672325e4d8d75bc4e2b4d08fbce6a9c83f16e42d7f474150a4944797e48dae4e69697cd5411e7055a87597e61a6cb709b4ed8616f4d89cbe2b0d)))
(br 121
(k 6 9 0x2fd1d2067585997e619763a82aa443a0a40c5fbae1a08b47aac378ceb313645adc75afe3ab5030d1f2f484a6a16bf44e1a18645a3cb32a4b71661ed7e40c2e3ac7)
(k 7 11 0x105136bf16661847d5b4dacc45b0d8e5d2346196630e5e1368586830e5e8b8e861a06ef42c2fd8616d672757a645f9860e6ab2fc43ceb8a90f82acc43e0ac35484950546accab5a881986ef08198655c84eba3cb496c2d5f0720a61a060e2a69cd564148ea1b2f206176674d45881a26ab5a90d20623ad709f0d89aacc35789b2ac61a068588ec2d57210ab8ea542cd4d4594d4750d4d92d4351d55c4d8eb7)))
(br 90
(br 100
(k 6 9 0x22c21de6b30fa3bc8ecbd0ecb1e665a6c1038ea6d6e9504ee1e89a173d27a92a35ea49465a3c6b9372f038b5c9b97abe3aa3)
(k 7 11 0x27e876598244c4fd36bf5bc7444e0e23a9722de66591d60889c34659e71d5bc1484a1a4149aa72a33e838bcccb0af389dea38e8559471d5ba048289b5b892a6a25e0b0712ef322651cff1732b82b05660b347e6a976588726a2dcf3829258ecfc475357996e47c7fa1e4b0923a5c8eb23aff43b05564745b9ae670b78eb0492840a8e8f1516bcbcef8e92543c6bcbcef9ac25468d))
(br 122
(br 70
(k 6 11 0x2ccab1965583cc942aa643cb2d6643d6e971965baa45353941d250f29f24a9cc7d0f5998647d0b2a43d8e642cce698f56ea3)
(k 7 12 0x1465d82adc5785d1474127b0512320aff69d356643c5d11f899a685a8d6e9918e44d6e44d6644d5e26b3d20e8b8b30f6af2de274d51b24578c755843e16a334d6e182638d364a8c63aac5594641d4369ade3e12341d1f69addae9502274109789d350569acc69986a3016eb72342d46af4c8cb54828e9a9ca65827d))
(k 7 13 0x5791d12748a3b1f1e6d7519822164ca8c57a5aab1ae20e5d0de9996b4d720d7519a65d1ae42c909ae8fb4e5ab921622ca379c756e1970f0ff4cd664cd562cc33b0cd70679eae61ec107fa3a5cb055641cb724ef326618e1ec15990f4cd8616e99a1eb965a5c11e7faad82305665b85bad333133215cb4c27d0f8988f1e63a6b91d21ed760935618c35ba8d1b05)))))
(br 105
(br 86
(k 7 10 0x3262a42e3a8f12764c3423e9b22a43515a2a3d9247c8f8ed2c2e51e26cb98f864c262a2acaf26c305728f17226ec74dc7e3a952861564b937438f91d09254d349923aa0c7e2a172bd16e5cc7423e97a2b261b1319632e3e5788f6194511e8fb1caf1828691ec38e88a84b9bc65bfe8aa93e88f91e3791f5bd157305)
(br 94
(k 6 10 0x2ac4f956cb13ec11ea57847aac9f798915bc8445556608ab10d429229f6589f25c915bc4c213151ea75a125ccd423e6aaf838b913eeb12f1d7998295)
(k 7 13 0x107548474ff47cee3fd1eab6081ff254d5458388f60aac9b5c84cb0cd72441dc8f55ae56e3cc798486baab83ae45c9158eadc54972c14ac145784dc7c26e4647dd68f5c890a0a5351ac307723d3223d72ab2be0e2ac415134d956b965882a3aa92ad8220e8fa170509093d1b1310b4790748dae8fa556ef5)))
(br 117
(br 86
(k 7 11 0x9b6395ec9119a68c364a3c64c7c25ea9a08a9a68c33251e0c997b1c64b2e3f15282424792a50e49c22e8e9189b52b1c8f9454fb2caf89c342270b49d8e0af85a3c63c7c559062bcab30d1f4314363a6c4db2e1211eab11ec332e3213ec730c89b2d531d)
(br 94
(k 6 10 0x5595f0b4542d48b25d56618c312b4357cd426cb525d5609ca6e1a2e66a915fbcc2555e21d1355b04468bf11f898534397eb54d85fa26913053ecb)
(k 7 13 0x1212fd870723ac10f25fb2d522e446c1c5fa64c1558609f51d57bd485a261868f0a961c1e2a17ec34244d88f6192f5fa642324ca3d8624447ceea95fbcc5f9868493220cd70f641afd52c18e8bf18e618a6a6aa95fbce1aa513623d1d558559dc55b5c5789aa1693bcc40d0d568f20679a6c4db2d0e136659831d89879c748ea957eb5)))
(br 101
(br 75
(k 7 9 0x64ab45e90d1823251f799f56a0939df2f84b255a8723a2dd862a5eb0511a4cc5a95b050a93bbd6861ea5ac8ca1a4e54d1cc93e9231525aa9a49e8ac921e3264f47868828c986a3ab5136bd19222cc74d94748cc93eab63f13)
(k 7 10 0x2fd5315156c11353ca2a7a846c1e0a122ab23c9b5a85697a9f60c3c474c31f55a19261915414faad11a3ebd5520915b992a91138a8c944c8791a6d6a8b1526a8ab1138aa469b5a88b2e4306168721a8fa8647e261e53d21b1323a1e5ab2f91a6d5ac7))
(br 97
(br 86
(k 6 10 0x10d81a1c9b21a26687cbe2a83a2c4592b23b030f28b47b040f2ab4c91620a8a9f487a5f0d4d88ea4a6d4547793687084973233063a790b799c151ec70794c8834588aa3a794151eaf)
(br 82
(k 7 11 0x44c20cbf998c125dae152c1264fa325212fd1f15047cad136383e91ec7304548997791e8b99c1417f35579e660af45c8b9116a95b835c9e2e97ea97989797f271e6971de4d92147b1c4797eaf4c8939525cc14418a94b9171360c7426cda08b2ac9c9b116a94c854c0c47b1de631caf20a23c8326e4289a2d6f0d)
(k 6 10 0x16e4ce9aa915243c43d1eff55b042dcc12bd325351548c2655e1ff054594d46c1cb730552f511e6082fe6a913055ebd)))
(br 85
(br 121
(k 6 9 0x4145fa9440e0e26c8f52ad42fe0644d1f45b040bf1d5291327ed723c9b5a9132269b5e884a4e8f5ba5c0fac1296262957ec7)
(br 129
(k 6 8 0x84972ad294568975b88f52847a9447ad5831d15a25c4bc4cbf5b82de422de274742d4b0d0ef4890911e911062f4b547abe8e2bc9b17e4d90747a456ed5)
(k 7 12 0x27f1d6394b4328631e9a11d90d0c2bcc790d354ab718e5a8b55bb544d50e4187947899a3e7a20c87a668f8297ec11fe7a85ac14bd57c1c23a86a958e09b4252eb524e85a86c75685798e45a9b150e61cd8e5794d45a9447d36975b84668e5bc55aa13e5f9094bccc2347d2b56a5ec3c5eabe0e2f51d099234973b8af41d0c4754a4551d7f9f45e894b1eba252c78ec7d8313)))
(br 121
(k 6 10 0x82b044cd1621c93c1536b51824b90305ea0b3f8fa5d3624447d2e9b182d710d476428989982a9516b7054c754a11d5aa9536bf0b95689f1095a97242d4a8f17252afcf62b449d0b4ad1ea544d16c7)
(br 77
(br 133
(k 6 9 0x2968619252c4e1a82b1c8997a7a92a5a8af20a4ab1cf6414b552adc5f89ead444d3d91ab58e2426396b3d29a12b2131cb59ec8d5ed5)
(br 129
(k 6 9 0x18ea505fa1ac75296b25089c359214b1d14a48d2f64c358ead15a2945fa275b8e83ccbd212b7132fe1ab711e35cbf5a84ac8d5e4f4d713b90a267b25d6ed5)
(k 7 10 0x11d4354ac72bc48ca1895d169ac986852a46a188ab24a597c3482891d061a264c98ac7d8ead04563ead6384f4f74357b54638972c8af20a8aa3ac7ad83252e458c91e52757905474a7a5f4d29497b258f5b8688ac3c43553a1a722f464c353987a5c45464a5ca586b1e3eb7)))
(k 6 9 0x8ead4bd08f35e4e8c8c977860a3e16d5091242a54793b4260e35452c75de43626254a56badc354bd83982bf))))))))))))
(br 133
(br 58
(br 87
(br 106
(br 158
(k 7 12 0x7b304459324a91e2548f5baac2651e23b150a990cc4be23c475319cafca92b489ad4f607b7aafc2d6632b07b55cfa49c8ed5cd71360a4c31e562562f6424fd373bc93c4d6a51919312632b1531d3262a1de819fc81a865f95758d039592b898c92a5df210f25495ac726289ad4f69b1434784aa6ef54d83d9433753d571174707d499314db2626eb)
(k 7 11 0x414253135a8ef44d331506396b31899154c60aad2629489597e4ad3189a6e2abd049afd32126bf60871414bf41cef1563047b4987b4dc4d6a11e5f86b89a443fcb78997e9b5e884a63052122d6631356d349b84ac86560c14a98506414919d6954d85ad353f50c4ccc49fa2a98c15de20c5aa4d7e1334d574639df390932f8a141986271d))
(br 131
(k 7 11 0x172a9a8721106eb090ae51ed31132fd4a3042534d89ad4fa4c42d4eb98c4d5a2fc9524275a0c10a56cc5d71311ed35ec54898995f894afcfa22b4b44d7af508f2e4fe2d5562e4fa4c4b956c1411eb93c8d617a832e64225652e6290ae60a16a7a972930eb52a0d7f0d)
(br 96
(k 7 11 0xef0bd9593d778932d57e2d43e9275789c54478b5958b55f875a54458c2a50d6b589c7447686778a1caca189395a3cef9e9154e4639d71d5f84e6124cd34bd117a1c7626f51ea988992e5313d6562ac4c46b8982f907312ae6b23e56939e831d1e41cad138e85497289a4d5b05)
(br 86
(k 6 10 0x2e45ca6cef075d0e3a5e82f87b5ca6ceb868c94751595923455df3d09ba1957136c718eeb2d6721374314b398690d8ac4c77a268d8b52968705)
(k 7 10 0x64bd486af486a068ba3c5e8bd4a8932d60b3702529964cf5ea1133d5a83dcf57aef14a09e86a945ea15064742662a0fa913d94af516a52c3526bf12a828d320a9320743478a1c84247434abd42d67a90a0b0d4d905083255ea454895acf45a8a59089340c529274382c742d49526e7abd77848e86f5136b514a4c60a4a5eb4d286bd0a950849d2e621acabbbe871d18e2af1d51ca3c9e9a2d4a59cc3626b7)))))
(br 99
(br 106
(br 86
(k 5 9 0x22cb59fe8715689bac2569ec7531a192b8188ea5646424eb0fe959ff311de7fc56269b)
(br 85
(k 6 9 0x1133d6ba3d45fc4e9a9e8e4183133f85327e60d0c98b2e3e23a891226d1eac15f91d3d4455131377a4c2463e13150d231d1398ea52f57789123a3d4919cbbe26b7)
(k 7 10 0x1121fd82931128aa6c44d8244d963d4911231d1e4c923a954dadc44d8227a896591375889d743fe5622d63426274d272a6a623beab1d1d6164693d835c75121f53164cf536b50f63988ec7c4753189a0a9eb2c89a6210e778e882cfdeaef49882a634d26264cf41e5269185d1e4b21e45d50c7536a9)))
(br 86
(k 7 12 0x4dd0cf304a9729ba19a74b2866988726cb9958a19ed2377cf41b4ee54972306520f25f0ff4d9166d0d33f85f4fbacb5051285363fd5669a2ea59cc4c9b972474eb1234d923659d669ae44db267a2e44c5365ca64c917264a72a589c342468765855b044a53e4cb2e27151de898a52e5822e48711589a6d9608f5c94b2b0a54fc4de705)
(br 101
(k 6 10 0x89a1a0e6930da3d982871fe1feab60c4c1373f21982bf8ead45c8b94f961305562551323a4753ebf54bd48e8f349c2de9b334266242484ad62a12b093d41268d4fae58305)
(br 121
(k 6 9 0x2e42e57ea505ca7c49afd4b130d35c860a7f1d5f824e6b6094a9f2fe27050b5256ada6ea50d352ae51e23a3da94498b51b45552ae57e2d42fea245a96270d)
(k 7 10 0x9b12669824e3a95a1bd413649a55ea434f59cc7c2244dcf490a963a24c957a8819271d82bbc2ac919fe9b156a58e89b29434d4b0d21a8e91d52bd6722629b1ac0d6a58e9eaff10946936459053d526efa6c4c07d89d354a2e45c94a4ac7c1729352afc2e54b138e827e2677c2417f13a6a944ad1e23d1f44d26b982822b13a6a9444d2ba6c14548935cc75eac1)))))
(br 105
(br 91
(k 7 10 0x13e50af4284305424a9a57aff21a2550744e0a91036ab63a226ad86860c7d0782ae40fead4344fd071d749211d30d1d31d24e49cd7058f9054342b62aff83856ba48fc1413ee990c749cc3626a511f22a9aa53670bf3d4a89f51ccb23694c1e0a1166d2447f1229f2a62612a5b29a8e9b49f93f8e8958f9fc8693f8ea45d2f5)
(br 101
(k 6 9 0x3d47aa7c82ae411e3fae60a0ff054743fb05eaab0478fe1ea8f60cf4244ff13558849ea3ecf4919828ac4d3ebd0849fe0a1327f07f82a4d72ad)
(k 7 11 0xf51ea82874a3e3aa5074c154aad0f5294529d71f8d8eb08ccd52aa5798959ea8f47d8223e8a9eac189af447de63ad2b4790d08fa7c160e226a522644d5b1508fa568f529070ff1f5c8a589c1447626839492e51ef560893bccc1182474eb79c7c55d831304acd5d67a91512a5c983357f91589c1d7aab)))
(br 101
(br 96
(k 7 11 0x10eab1d284a7c5688f2269f5ec543fd5621c674f84a933439fd5a1564243fae5273d5ac745590947456c9d0e29a8ea3623e54e634729a9ea4d35939fc479354fc3d730512609923e4e7f43d562f53ef5)
(k 7 11 0x11d15a6ac245fbd48f9fe9f8f5354a9a570520a3d4f29fa126d266829d22b626192f55fc54ff271aa7a9154746a9eb3d4a9d22664749ea1ac93fbd57e26c731fe0b1b1564545b992f53567a0e6d57489b13eb9172b782c3c21e3a89913848ff0f358dd33f1568722a8f11517e74cfc74c24da7f9385c8734dc1426e7ae9878730935c93705126bf1094995626284cf50d4dba636b5))
(br 95
(br 117
(k 6 10 0x11655bd45e8ab2a5ea8696a5309f7a94d14a9986a0c4188b5a8712949f16a45c557a22a94ccc94c4ca97a8b920e1b0714d4d4918685cc357a09f9ec756af30991529cc75eac1)
(k 7 12 0x7faac79a6c5b94d41ce946d4a21b1b4d88ea1aa5798a527e296369304e6628ea4cf38da6d6a23aa50a17a9274144569a9cbd45ca4f1d52a4c8a9278e9aa2728eccc9ca3b277aaad827f1e63a4f31e71d0f34d8f346ce941c354a2dc2e63a2e61aa51aa3fd1d4c4868b98ea9636935a85cc14295725ac7583031ea10d8d90799bd5521f4a91035b9136aa6d6a8b))
(br 91
(br 96
(k 6 9 0x23c2f5d2831065093f1320aef1aa3a49544e3aff1135351d46ae48a877a274d8291f3a5138ea9493a1e20a8e9b423c83a3a728e9fd26f5)
(br 90
(k 7 10 0xa50a545ba44246b3988948886a0a8ebcd4b1f156458e97fc1c4754a13d8ec0c735583a4e70929a74bfd26ef0ee93877cc46b29ae949d17130e212709475de5248ebbe421098d93fa18a579c7c81bbe0a27c8fa1a8b8991304c67aef39c3c20b1fa4ab648dde89a2c90a6277c0dd29b)
(k 7 11 0x3d52a829d29311d52bcc7f87f9ea938d90d3fcf545c1c17d152ad333f8999dd17130a1224e6354f51aa4260b034993d1fe52a265360a772b4898a69514a8eba516ef13d6a88b1fca14a88eb54f513f43d278ea95d283)))
(br 96
(k 7 10 0x4f8fe831ea2e60b070bd4f9163cc4994a7fccc41e66833f8a3b548ebd5d71321e26a52c3d0e46d431ea8344cfeef1de7a8872e49a88740926f53ae7a4cd15474458fef574856a9424c52926ad3fae60a8f)
(k 7 13 0x7aa0a27d0d04f3b93f0579aa44aa261e68997e0ebd03fc357277899bfceb1fe75c550d1730507d45a0b138389e8b9868424fea582a6d0714a8ea12758eb5ca3c75c4de623a3bcb97fa1c21d1627dd7131363be1220e7f5cc155a23c8fa264751377a4daa3bc9a91e8f91577c2513266ff11e3bd133b97a86a95d2b5))))))))
(br 68
(br 106
(br 99
(br 137
(k 7 11 0x12d65afc4a53950860accab4c93d54854cb4c12fc4c952ef51c748aa5a28c9928496a96725e45290ea929aa5cc43bd6f291322d5421fd1752ce63a670932953d47452cb57ef315645529ae8559f69a4a45b94a5188b55ce63a2dc1a54aab96a4422ab72cca39e8b72cca38e855dde9b2cc52afe5ac9)
(br 95
(k 6 8 0x2959247d23271363ecc4ff123092063cc4d99cc99ea4e19248a4c648da33acc5293648a8e3e091a19dd3d28ddf1d)
(k 7 11 0x16e559932d16e245571d064d0d365256619212aab48cb44d89b24cb39b89b4ac763e2ac64a6ddf4b0cb8795d2127a992156b748cb40f69bad8a52449b4a867245971d8f89127287bd454922246eb1d77a8c8f8a92ccab1fe2fa6e563fc5ac75de4acff3ac8fa52f516e155665496b1d339e626cb50794dacd933d)))
(br 95
(k 7 10 0xfea106799acc3ccfaab0f34d8f33684d99c4152691226f33e87f2268b2943fa069b8ead4204608ce576971d23af389898ce4f3474c94d87b1a50949c8aa9a3265b131964a94f77c7522454778b74ee272d23e8991b5855177c754aa3)
(br 91
(k 7 11 0x3f9171306d4d9230509b46ba450887bd556c11ea3a54a14a7ad753d87832cef829d2899cca58e855d349495682a272d0ef829d289c7522a9082bd61e29436a4464a3a93a1eb38f89ca6c4b523130ab9ca1ef51312ad294894a26f574dc75dea3)
(k 7 13 0xcee941636932369b0878e94d43d1d84a8c84a3a4e474cd47791e932c92244c1753d2fa263d5de5911a2e90e8360aac45a062271d75865d74439d31d1d643cf61e475090cb87865ba4879fa127327a89bac3cd1d82a261b5d28b10544cfa10f311f67a21d0544e3a675a90f1f4733ac82a3c8ea0627af327a899ff1d75a1e87608f314ac912d79a1c64a3a938397599c1b4d23e8835290f0f0c965a3d46b3))))
(br 90
(br 100
(k 6 9 0x3cc4360eaf089add363bc89926b741d5e6b1964756e952722e51e0fe2361ef56589b5b889c750d57a8c5988dced965b45195f3d94857cf62a22c44d36b70a32cd139dabe1ae9)
(br 142
(br 96
(k 6 8 0x44d5e93226ab23e21d964e626a30b332c7f95f132fd2647cb316ebf32d466905cc148744d5644d468d)
(br 156
(k 6 11 0xf30cb4397e2dcf389a4c5790e89aac2fc5597e59a2eaf89887658559f455abc8777a8c898f332c35a26b75591f44ccb3bd468d2422dcf35f90d47c5fa3eb94dd4611733a8c31cfe5fbce26a5)
(k 7 10 0x3cccb16e226f3559133bccb51a043be3679a943bd5613651ca45193705091a1aad6e28648aaca194633a359629421d02485555454aab09b9fadde6710ef55852bbd461de935f889a95e62359615e77a8cbf29477a2626cd651a356f4d)))
(k 7 11 0x3d5354348a8e99a8a33ce9a10e3fab653627390872fd13a0a449d8c722e26236a32fce99abce1aa50a34ae52869393a66a8d1665595e2ccab2bd822ccab2bdd249d96157073a4b74888114174a943d67ab71966084dadd290cbb6cc5d28d878a6d2417ea59dae4116659572ba68b99ec9c9ec2493c4de705)))
(br 82
(br 142
(br 81
(k 7 11 0x2cd033bc12ddf631223bd06ab18e7790647c33bbc7a9913e579214357e4c4639addf4d26e2ddde0afa1a6eef5fc6c49d2d5463e2433b2973116e599215fcb626f329e20e1a9b8b315dadafc5f9c45587ab98f88babc3ba2ebf0b7276bf31ebb5b16e45d7e7f23e57916ab89ce410d829e66713e3baa44ce0a1a556ef5b843cce8488b8f55f5b598a3933a191b2be6e8314da1a6ead93499bbd7ee9)
(k 6 11 0x2cc4e5e6bf1e6226eb22c6713345849ccf5b87ba5663a446e429987775bcd7e2cc3a4ae1dcbaab0677488b2ebcd6ea917e24c43eb6b374812274a434377a26ab5babc2452144d562fc5fc4de6c7))
(br 134
(br 100
(k 5 10 0x20e4c81fd2155c7b2acedd2af17e89b1c23c9f2bcbf2b75d45676a3)
(k 7 10 0x5fba4908bf8d89ba8e0e28cd374a7c34ca331e7675bcc484a3598e924ea324f215b9050a39d93793ba55e1d2af28d7e830b956d468d8b32bca3748d328c2ccbf7599c5195e4edd25fa0c57855b4c4fb1d6e17e7f2154713a0863947130af908a331caf1fe265fa169b3914d414b73cc90ba4d220b0727689b1c28ceb8393b3ae36bf17e8985f82ade8291))
(br 130
(k 7 10 0x1e696a8c79b4c579a60ce9f518af34ca4cb5222448d7490343c48527a691a47e5aa379acc81a0e20e3640d1b4b5e60932ce0e74a455e46c8d9f44ee0ea3cb446e9a44e5af351afc2beaa2bcaaa8c89b4d3e49d2144de64c52149c41d13b1d052244d1f29aa9135aea9aa3468af3bca911f519a623ea3b1a7c22749a0a4449e3e89bce5ab7)
(k 7 13 0x28f1317f1b1a61de4ed3f2d518af34ceb28d6614148abc96bac4ec9abae3628291578cea35f8a32bc4ed46bf64c1c4fa1e55424e3d57a7c57cac91a6ba415669add2a1a6b30c996abc0d727a6a7218f395365ab7898c72dc3bd6e91059d353e0b72ccaf2ed35075543c438834c8912268355ce42371796b2546115a6adc578a346acdd2f5))))
(br 122
(br 70
(k 6 8 0x87966e90cb3a56613e44e72265927f5bb4c25a9f5990f3bc4f966779a48789ca9a6777a6d6ea31924a49cc759632464a3b750c9899473911d27e2623aef51d356ec7)
(br 74
(k 7 11 0xaf0a394adc94a64839962bc96a7d8246c2ae83cb5469f25a9143d6f051965184cb4c50e7a20e9f1331f96a8d6ec9051cc417499578ab638779c4579749951d0d6e172a331d9626451b2d8209b51adc499135babdd31d)
(k 7 10 0x1a651acc5c96657a4c8785c9a75b1fcc12eadc1bc699469f5983f975294143fd355e20d0f1a71313e41a8c4fa1f055ba642cc63adc83abe262cc45abc4fa3eb7518a31a651accb707f4cabe7ac909909989c1c28d32cb5985790f2731d55a04518a333a9a2cca38ea658222634d1374abd927d)))
(k 7 13 0x25aa304c51f96a7d46cb1e628cab96b4d721e61074fcb57222c9f48a8d7e1de95a6225620e3a93a1b0428e6307126e9579311de50d3196abc898a334e3e1469f96ae43bd134c51f96a442fd033bd362a52250d1309328dd2ef57c756e21ecb21eb314d5cadc152f35cb4c4793e878878a6c75de9b5ba8c598f35b8b34d50e23c7313e5b1fc152a1aaccb2ce7b0f5cb051b05)))))
(br 73
(br 106
(br 87
(br 86
(k 5 8 0x77a0f051d25187d948e94cb2474a269e89e8c31375acc7791321d054084167a8aa53133bcfab5)
(k 7 12 0x9930656419921832b4a96a2d45492a5acac3acc14aa0cbb3d048ca5ea304999e84e57e59a64ca2ad4a48d2b4a8b306b6397e59cac5492a2ad4a830a54cb249a2944395682cac124eb3052a2ad4a8317e912ecb4949522cc3da8d3211e1e566a92e871083348e2ab1469952859c4cef5a8eb083a191ec14ac7417d321deab4a56a23aa6a7ac141877ad52216b2911d576529ea65927d))
(br 99
(br 121
(k 5 7 0x2957f1d11e5fc249bbac9f8a54791d5fcac244a512b60a857f13)
(br 100
(k 5 8 0x2a4afacc5b96a4c4ef548851f5672911396a7a0e67723c9b8e896a3aa55f8eb44d6699)
(br 72
(k 6 8 0x1b49b2fc8f97e711d652896bae3e455fe147152957f1317e2dcda14721c4e2acb0c21b6524b51d1f62aef)
(k 7 11 0x11f0794dcdccb3bc5a982529663d53d50c4c8a85fcfe628993d7f89ea52a97a89510eef13d8f8ef9fa6d132722ce7ef514a4cbfccf2b1d6599820bf36aac45acca34c89e9e465226779966d548899cc9b25260a12459f56a0ee4daa44d9669916a27eb30d6c12ea8454936369d660a5447d5628d32a533826ebf3be9aa129aa91424256a1b552871425a8951de6d54c145494d50ca4971d))))
(br 95
(k 6 9 0x11d3fc52cac8ea2c52a3a799fc7fa128e877c74fe2531d24516b51922267b16b152528ab0430626f33e9132626d1de89c55221928ea6489bcd4aa3)
(k 7 11 0x1fc8f1d71f0ff132262963aef20e226833fa3e40d273ad1ec10489fd5a09121cdaad518426667f1d23a50536c6c424daa35ab2c8ea126091d4256a0a5378be0ba56aa432952b543cfc41d0eff4587944c799744f5139c83ea1d134f63a1bde6c123e9e833c7e26b575acc6089e8f8a377860bd49b0be36a45560e660946f526c9f93f8f9314552977a460ab7))))
(br 130
(br 86
(k 7 11 0x3bc3fae445acc3fb2c3691f3a54a5c88b59849c8d5c9fd96c111f4d8b78189b44c89a3693b2cb73f859a448745ad42e63e7788498287182b965a8c3a58265885244959314f4918fd8c8fc9d72d30a5cc60e50d133bc48c1d6e2974341d6626c8f1d3152cc98c1d6a2a4b91671308520663070c22634b4250242ba582af)
(br 90
(k 7 13 0x4343cd07949f409af334884bccda41c89a12f33ed3409b3689b3dc74915b88487b454b333a371d658b92bc3391657c4c94bd60e27b3f1172724f1f41c93c4de65d19617f1b41d3e2fc57c1cb7488a52cd0924f1379a145982ccbf899971d2273d508f31424ac748eabe5211b3d3cd1d8483ccba42cf44ac748d5cb0445a0619e4e57859c9c3eabd3e167277993509b310fb150b346ca522e9)
(br 82
(k 7 10 0x79a0ed31073cd163a55eb30c28aa26938f30d29fa89073a51d2455ebf127958bf89b1c5f92d578611d298c56561fd1f34cc72624265abf7980f6a25491f1e713849732d113348c28d4f88f9ac8f13174c54a18bf27e268fd463ac1)
(br 70
(k 7 12 0x44ccb0d32fae415263c751e17228cc7399371d7791f14d8ebbe7e28cd313677a445ca144d922e9988ef52c4a522f52e60eb711623acb226f363acc8f89f8988f1fc3f97c47e3a79adc6391f5ba7d72c1)
(k 7 10 0xa315e991665b89f1670d0b39eb2d5246d2b4fcb341d7215f2b25a1665d9ea7d828517e7991f3d56e18e69b2ce91a61b58ef398827e1228ca98eb2ce98a869ae42e6564f89f3eabe0e2a443c244fbd444d074f9572b32d95abc47cba1749f96ae4142cb398a9438791cd2d5c8e908f20eaf4357c758295)))))
(br 122
(br 100
(k 7 13 0x2bcbf1a70716acb0b557ba42fd2a9c9352362be0f2d4f483c550a2d4b32bdd23ad1b166cb14669c1c5a95ee9af98c4a8fa2345ba54e231caf28c136b74a9465fc6c15ea3968a346c1d0a23444cd651ad6722bc339168d95eb574ca414aa35f8852fc428fa1c61aaf8385296aaf74c5c5197e2dcaf9e83fa7aaf3e8b30feaf07f57afd4a34cbf0be36add2a99)
(br 142
(k 7 10 0xb52e4264da52afc3dbbc529462ac77a8d6a2944a94aa32d57f1b1434a96a22ab51de59a35564cadc5c8b96386d51847a555251d334fc99a4e21e7e670da28c6d6acb1320b741a652a1423ec4ccb4e4b95a8991068728c63c4c4c972bf52b0414abf519a608748946a557851a5451a9582e9)
(br 82
(k 7 8 0x44cbf17224e9f132915fc6c34d723acaf5984cabd7f0708f9c81ca26af272bf41917226214a35fd353ec108d998559a6a257459927579275fd361217f2717f1b34c8da4eaf869331a62d49157cae2ae9)
(k 7 12 0x21455a124258274a5415e839d29f4a88d8a315eb732e733d5aca42cc48adcaf122a3968a307f42abe1a34caf20e7a07d48c1e2a1465fa27394ac339073d17e1a6835b8eb59c5415eb3489f69a19c831662cd6e27e59ade9a2bcfa9194a642157259865ae4b32de9a8b8a928c913a5561d20f75165ad474acc16a9528d07534e94f8a30d6b59cade528d))))
(br 90
(br 142
(k 7 13 0x2bdde15e5fc4c91bbe72a3139536261366d55adc5993f46d7e3ad2a23e5457ea52cd7231c9cbae26f31330bb3f3f83f9748997e430b32e93d2355258c4acfe529c99c455df0963843c8c77c554628cbf0ab3693d454a2ef8db2c659de89859a1caf948cb3be121ecb33ad1a2bc57ca51764ab42542be7f3d9493d12b515c84252a2a287659733d8f8358fa1e67d34ca49e88da8ae626c1)
(k 6 9 0x10923644e0e44d5b29059aa60e6084ae2615f2b93d35d2a50af5691315aaf74b243a51a1525cd348997339226f326e2be26e952832d4632dd32711657c4d930d))
(br 82
(br 138
(k 6 8 0xc951afc5784cabdd65f8d315a75c5c519d62be269964c1c57822d22af599094752705d43522af5fba4518ad475d224ee9958ff8395728c41a3a56aacc78987f27c74c757ec1)
(br 134
(k 6 10 0x2264cabc2b54611ea369ae41219f93e9175889bad161d70723a93ba55eb31728fa262a24dd515ca3c90acd1379b1c939518981b465a8a3a5ca26f363885072911855ebf)
(br 121
(k 5 7 0x34c8fa8c89a3e69b047592244d16b31662a28f95a26c70772e58e4c53747d5144d46bf)
(k 7 11 0x2267797ea317e89b045f8bf60ba42fd46748ad28cc1308a323ec117e34ca3388eee9b2d7c2cd5a0db510fa61609d2870af1a6b92fd462bd5a2fcd30bf51abdd221ca33a5132fd831708b5995e5f98e3bcbf518af31cbf28ea22bc5fa8cc1146e9b2a64608c15685fb047785fce63ea3146e9268c11821dea35cab4c2ab))))
(k 6 11 0xaf59ba4a307f659a65195e758cb212575d2af60a563a46c7f8a32be270708b2dd5ee9236848c11825babdd31d1966985b997133a5220fe48add5e9913628ce957b262aad))))))
(br 138
(br 105
(k 7 10 0xaf304b71925e8c152a8c4a9468f0af648a55bba42bdd32b13227d7a568a3528bd294ad5b851a9456addd3130a55b85794751a0d7a226759311f5febd132a5568579ea14a7aa62bd2b5d6a364c1c2dd324a8f52ac849fea128c7f8a1439133fcfa9f5e87fa655acb)
(br 81
(br 101
(k 4 7 0xb52b49f35499212a3a6abd0bd7a936c9)
(br 95
(k 6 9 0x264bd11e3ea6274a1a1750daaa945b8993be366a9d31d1075e84c90abd254e9355362f49943486ba4758af9dc1d4ac9)
(k 7 11 0x2d4bd2948305a9a4849827da394b130a57aa124394b89bbc5e88b5291722d924d856b246093b4f86945a9506254ad0abced4a5ea0c5e852ced3156b260e2f445c7452ab4254ad295d2838bd295069f8989521ea521e7d2b4848a574ad455d1ba88d587af5deaf1ea3a54a5789f2bc2bd92f58384a9055286b5ea7e26b7)))
(br 101
(k 6 10 0x12709f64c6cc10f5244c95f899254bf4144a97ec98d8d563d4c21e3a27c74adcc9848bd325eb330bd4f89fa396e27e660ad4fc1456a6456b558f13)
(k 7 11 0x44c89913419930704cab626c71925e85e9328352857af4a53260ebf1aa2f4d5236bf4185f94b27b5714aad63b56269b0d546dde17a5295b313d4eb8389117e74cac608ff5a89f244ada4c1e6615f071075e9aa21b1b52afc83adc568fa2fc5fc9d4ac141815331a3b54e90912842b58ea56a8529f452ab5835715a16a5ed1cb3070c78e92256ade26ab))))
(br 82
(br 48
(br 81
(k 6 10 0x13689af4bf0f39b91d3ce2643d1d7790f13144e0af3a49a47988f8e91d5b97f19105899de2b51e1e7133bd7a5b889bcd7f0921e2f53e20e47b4d5ab925a2e63a4b60e4b51d2f5ea475274ee1ac9)
(k 7 10 0xef13989890a3c569ab136397eeb10563a6c2fd2b15aef8185b9aa9111d4358ead89aac44d6a4144b64f136096e20b2b11682a3a86c4d8e3552d27689a130513689c357ef31564e56e4750d23a829564fb049c88ece4d6b78989caf4b927264abc7aa0ab7838952125cc151ed3))
(br 168
(br 38
(k 7 11 0x82b0456ae421b3989af428e0e779052f506af1a686851c7d135e826506a30ad8fb4e0a1d31f41d1379adc28669c748ec4d3209b8eab50e304ad829e6c723a8287726d13339070bd8f9dc9b12b8ea1a31e5b13798bd1d29591d415e6c141823e8bce6271d18e74c155aab08721a999c84caac9b117a1a3e86a8e3a3a44cc350611f8ea64bd6488fc14899d72d14663a262a4c775c346391f51c75e6bf)
(br 28
(br 81
(k 7 11 0x4d43bc93a2e5ea0e62f52aa3be1e44de7052263bd355544cce5062f53e47c4667675afc82c4de63d5932d27699a621931717f1917a7aa0cb9a19172e63e17f17898bf77c74226bd324b99685cc4cef8ea0aad)
(k 7 11 0xef0ef4358ead1a70718ef30af6a8d37a841abcd386ba44e41ada6ad3ce5a4e469ba4698b963ab4f38684cb1c69b04b73ce3b130c11830f26293a26f32b556182832b55e2ac84a0c89a3ed320e4c63e89bcd6e2b4f363c142570344d5631d360daa930506434c12d436a5a8e89986b1de6bf))
(br 105
(k 6 8 0x4344354674a0c74cac2556e518c92b52b31d1f1f0ad82c1c436568e93e2f4b74184c9ad1d1d3051d25cc355b13)
(k 7 14 0x5f95e83081a26ad63a6c7481c68695c0c95c4cce41496a3a869c46097c8ea5a86c4de643411e74c34d2af0bac141889c75052567790543626c756aac7a97a2f43d57ec99687a9c4951333acf54192abf17a4ac7c3586b8bc4c5ebbe3a1c4838690520b2d0494093534af6921c45caad5aa3))))
(br 178
(br 38
(br 134
(k 5 7 0x2fc3a56e49d7e831564c8a5a8cd374c74c90e944d6e639210eb4ccb57ef3)
(k 7 11 0xb728c5b9a65197ef3146e9156227393ccada6b542f63e3a43be1ea398bd42fd394184cb1d5a132bf79879afd932d1135784dd0c2ac69c5e73136385fc7c5f95f435191f14641afd8228d132fc5f8a959e26ab17e898d38fa656e26d1f18f130c7a18c78993f8fafde620ca5a7e7711a3baac47d6ed30c18f937418ee77a8c51afdd31d))
(br 134
(k 5 6 0xc72bc559a6b715e69c1c579a6e91135b8eb5f8bf44d8e3a5a6f3)
(br 142
(k 6 11 0x8344c81a8626e26c72fcb708f74a3e3a435932b789b4c22ebfa18e92b66e2dcad34e3e50cad5c89c9d3370eb5f95f434186b50c5b96a5fa3f3916ee9899dea304fdd33747d135b98e1dc89a8d7ef3)
(k 7 11 0xd383c84bf0e2a315e51ba420c5fbccda10689adc89b1d1a56b5444e4e2f63e2f420d466d98bd42ad6e6386d5f83ae0f2113b3ae0e1c4b98f9dea316e798711946d51afc5b9e7135e8c73cc8c9925ca8c3ce325c863d0d1f9cc4d5b2d))))
(br 130
(k 6 9 0xb72bc8da4ebf0ab2bcd374cac22686a3e995b85b97ea334dd31d23e28c95b4c8e1a6990b996b04baad15647d6e638c131ce94257ef3)
(k 7 11 0x79cc47497e266273917e6381ae9b139c8a35691331c63946bf798bf64cb4534a3988bf4ac89913a0ce45f946c996bd42acd3748999c9222dca3afd0631c5fa274d798bf24e96a62a364c345c8a33a4b955877a8d5e3a51f1a7135b889adc89b54f3638c715e63aaceb15d548ab63bcca6877cb55d2ea1a9ca8d7f1d)))))
(br 106
(br 117
(k 6 8 0x2ec1c84923132264791341b045e91e23c839b8286bd90a0e0e14241ce44e5022128ba3af626af0ad3da861593fd5b434d93d2ac4aa7aad8f820536ad01c9de8eab26ea3abe26c7)
(br 96
(k 6 9 0x77c3c4797f1d1428ec4c175ea4ce268311e0af4ac757e4762613157c3dde1378ea1ef50bf3be671306f4aabd06a302ec4d5621d7ef3)
(br 131
(k 4 6 0x99a456ecb28e7aaacaf)
(br 61
(k 7 10 0x3d53718e9b0912d63a28deabf1ea63b2c28dea2bc57a84a98e821d8e51c755aef04dafd462845ac74912b55f130f35f909474f527a849eb330b543a12f365909192f518e2d67b1d0e957c0cf34dcfc77a26226af12a9eb1d3611e7331c5f9de244ad63ccd9632cc77989b2fc5fbbd4731)
(k 7 10 0x1135798e9b11e799533ce6a2a4ba226915baac264915591356882d4c74ccc56a671354b2c2a59655855ad42b686c74d847adc1cd6e20d564db2c4dad42b5962b5362dd56c716e1f49b5f91b15a64a1f091093990e49d375165a8e626d)))))
(br 94
(br 117
(k 7 11 0x1e71f44d0726a7a84a8d24e5726b8fa2651cc9434f54d60ea305c9067921ca3838a37aaac7aa6e20490d1e2643451a272d26b2126b2983abc26aab22632652af839e610979992851928ea55352721333964bd546bf)
(br 96
(k 7 10 0x26acb09f659565bc4c4f9355588f5b8810a347cd597091964f8e9558d312acb8ebfc44d070958494743e62ef11d409373bc4ad0e6a8f51abc9a96e05f9994641a3c4e47220d139ea855612b47aaca327da61d21f67aab0959aa8c4aa7d96f5)
(br 131
(k 7 10 0x11b21c26a6196cec5594617d6ed31054191b46430cb52951882a0ca326a8694b4fe0ad398abc408d32bd6e09fa5cc529102244af5bcb60b1315e2bcab69bfc1ff3355889ce4206af295789f2525bce457b25464353513228d933110e51a2739156578c951ca5a6f5)
(k 7 11 0x26e06e932cf31357989cc7d6e10546922ab28596d3084b2cf355832596192b95ba149c992b515a798cb2ddd3051365b992f551844d46854145b89965bd5a66d17e658414e94dc0d5e23a7ab2da60d389a125ba142de3a84ad4215723a6133519669894a8e6a17e9fc749fca56ef5a689b266cb1362e49b5fa8c4793627a8f20a74a6e062b62626cef2fd46af22621d3f65b4e627b))))
(br 130
(br 96
(k 6 10 0x2649f1e643d1d3cc799756e2bc65ae53e9508f558954fad44193e798cb43825b2cb72ac35899ced0f65a7d728d1091de89d6556257274cd294259620f313a55e08fd655665a7cac95669a3572ad)
(br 131
(k 6 8 0x16abf2dc568b52fcfaa334c5a8a334d6ef502ead5562b54611aab296266a5cc626ad69ae43e8d34a8a35a8b934d5aaf)
(k 7 10 0x1325597ef30ab468d356b2c3cd2a32cf3468d332d5ab70f32b58e2a4a35f8b5136ad55874a34659069f8bef55b9b4658cb5b8bf2e4699ea5ca26b74a865aa448adc658ab5bae51a2fc5fa26b717e21e5d27d36e913684a26f326687b2d6a4dc9b32c6397257cac8ebbc5c9965bc4c3cd373f0b72e4af478af34c5f898c74d895cccd365cc55a7b)))
(br 122
(k 7 11 0xc11965b982b516e608c12dd2a32c60c756a810955c828e3a41d645796575d1d7e12b3ed344e4baa6cb49e8fb1d60841d3434e9b3d0bf292528ea556e9909ac1d5628d073a56a34c10d5651ad5962ad8e1d2cb44c13f74ca5423a5564cb4c83a8d6e8d1d206393a66bf136b5658bf10aaf758b7132af698bf17e658e66d16a4690d5c85bcb4e62155f0725a578994f4955fbad46c9)
(k 7 11 0x1923243cd6e34cc9368c70f3639a6cb3d865a358231cc975a563aad15e4689b32c57a8d92272a32dccb1564dc6c5b8ab21d33136f365cfc2be26479365f933266c71e73f659ec5191e5f851a35960d32911ab989b063ab5))))))))))
(br 138
(br 73
(br 86
(br 105
(k 7 11 0x3bc4de5eff0bb0725e4bce983907849d43bd31978ef9488bcdc3a93d65bbc5b9971f84c746183be5ec30fe3eb2dfe990a284932519d220ee960a9491a2e25ed72bce93aa6228ce95280a3b3c8e4a45e5ed711797c7e1229451a5ea59970929695b5c11d094c65eeb83b24749de8394d95861c1cd75b893ba495b0c749452552995b5d824249907f8fa6d9705)
(br 117
(k 6 10 0x1191135992f29aff65a6484c743fd6611d8f8a8a337197c2443bfd96d523e25e89abd3625f1f17135e5f1354865a8c84a6229b0997aa60ec9086c4d1f658b52bd3630cb3938c322697b2e32f9)
(br 141
(k 7 11 0x2527c8a264ad48ca26325198383ebe5dea31924355eb70ff44c44cfe23e899fca338a958244c7cbbc3a5de910e923a849225d3fa6d6aab2129493277895414829fc8292a20a949f25d324feb54d8ef28c89a64518b70fea989b5522cb2828e9312846495f0d8991d7481d5d2c120e509072933774aa60a41c3bc4c464de3fb2d46c3)
(br 137
(br 87
(k 7 9 0x755aa6cada561d4b3325365b1dea30a9598a345883aa6561665b244428f93e90d3aad5376305b7c83a5de6ba8d1651d4d41656324e91927cc34416d6b34dc9c35cb3938e905b388cab35496e324b71933115f64c346aacc94ba5374b)
(k 7 11 0x32c84ad44159655b0432e122ac55967829f2cb60ccc9785f20e772cc48b2d5235c915b88716dde2cc0fef960dac77886ad5572f1ae48adc6a99223e871f60acb93a2c4347cad5562644c8fb053259616aab1679791d8fb2e66970fe192771fd8618c609fc8294a64a7dae142a93e4d5325960d7ab8add3435cbb3345b0ddea3))
(k 7 10 0x7fb5d070e920f054588b14a414bb0951bbc4b905938e924f0541d5e20aef0c1829fc7c8a982a1aaf61cac578ff2be7a748ef1deaf618ef51c8c30c9490e3be0b09998c31de87087849073bd87331fe4754d9e90d9792b82c9d16213274148c93d425de1aa64c2495c164e874b8ef24447e4e4750977a1c648fe284f977b0d46cb)))))
(br 90
(br 142
(k 7 11 0xef15277c4c254ef55854c4c4f6120af9bd35f2ef51c6c156ef8d8f906b949f25d094d451b50d3626b71662de26c1084bae6e77864c6cb72a454bbe26d51de46e0a548ef848951f5f249c3d513368eaa90754f6122567d7cbbe9a5344dc14546262cf133d6372914d99a3f0915189a3e4154d77be4ba0fa7f6091346c2371341552ff425aacb)
(br 100
(k 5 7 0x42c245987f0f5a6aa5965b9b474a3612f4dba41d536a6ade2613693a9a74a45970d)
(br 149
(k 6 9 0xef2a47a8af89a4ee91d646ccb3a61b350a983ca4d515e3551b3a4cb9388d8d53a55e9b0cb9eaa42bdaa74bbe27051133ae360fb276084dbad96f9)
(k 7 10 0x3fd073bc9e9d2868d52dd123ec4c2a5fecb1aa83996eb166838b313659d8e263a4f965882ba4778939deaf89b543bdf2425aacb3e85fc6cb732ce916e46ceb44d96f986a44748868fb093d41f27d77abe361098dc1459a8f4d129425aa09b94abdd21f2ef0f957a6e367d0a32ddf30d8989520e6ac4dd69f))))
(br 106
(k 7 14 0x15f071ff231de5f9314748f8915fc25571b23a7f91d3fd422dd2247464a3b0911d8dbfd52cb0244d755c9c449d26ba2c3991f285231b5b9660bf99a4e1f51d3faad821aec11debf1222ad056badd462cc59a641b65aa9152c111660bfc0faaba3993096386bafc268ba9b1325284d1ae5d54acc35d2b49d827d57c4c0eb138495620ec95791323254c1c8ebfd66eb)
(br 82
(br 96
(k 7 9 0x715fa7c2560a8ec4c82b5c8e9064cc8c9f449e0a7ccac54c7626ab132534ea35c2e9063e4fb133f87535c8354b0c8d91b4189f1d31d8f893a3c4c5274191f059592b8394b0e93ed1493ccc3ea8daed3)
(br 116
(k 7 12 0x9f3251d51afc4750d23b1357acc4bd2b82834daf053e87f1ae8b25ca309195abc1fe562a47f6b92b35cfa3bd3741c83cacdad3a68af07f2be2695c9c6b87f2c6a2a4e6723e56d3036cbd1769b248d8d70ff2b0ff3769895d441feb69bd2e2f3586884a468d9a7371452464f2b11b3b93677c4e3ac3)
(br 131
(k 6 11 0x1231b084a329f8da8c758a37785191d0d35d5256d2b0af3591eeb1d695933212566bc14a369b0c8c875c655e256af3ad52b30bf3acfe1dca3548a314686abda6c9)
(br 141
(k 6 8 0x86a8d131ea51a0a416561467d284a093650475264ff0d89b0c434fe2250d4888c91d77a443e5de8ca7c868f538b2546bf)
(k 7 12 0x23a95a6c7fa4e8ebbda647dd61f43bd750d89b1c9695ebf25631c8ea0ad3778af1423eb1e262a4ef34dea24f1386b0c3bcd7698d71dec3919d630cbf0bf31dde7cc74d732626a325689897bbd2b09b6395f1361966256af5f90d648eb256c3256465d6af12b638ef4ac95c8586d347877b0c89afc2fdf2d724e69b254725)))))
(br 74
(k 7 11 0xd3074a7cd796ca45fa36132d344c51c6d6e6092926447aa5960af5bd2dd31d2365491b23a2f9aed35bb2428d5e13e6ba8c51845abdd2c709f4755e2baa36badc578f96bb062647d2b1365595ee91aeb70a36bb05a64251d2dc47e3a34e4e3bce9849fe2645b94626c702eaa63a43b059705)
(k 7 11 0x86a520b226cef35a1aaf0d644e1ab70af899365b8b732e4eb3a6a649395e599135b9529e8af226b71365bacc5999628e0e2ce26a9a6b244754674982113558579471b5f96612b60aacb365c9c57bbc57b4d327d))))))
(br 63
(br 105
(br 94
(br 131
(k 7 10 0x23665bfc51bac8995e22ca17582ea943ca844dd195295e953ad1c7a9d6529135595f2b05f849311f6260d75314d559967d7f84a94628d1f1b2124cd2d2b5789912fa6c25d6ad0aa5b8955289923d5e15e43c24a5bd45e5552492f4d531b3bad46c9)
(br 101
(k 7 9 0x1053243bdf31d1354d992474c98fc2425636f525e0ad64c263eeb026c7d56cbed65b84fbac2ce9f7c9f68f1315651d1d5093147c8990e850f243a8423e514d9d6951618f9493e6267d4f8eb0f24c9f55aff)
(br 141
(k 7 10 0x1e45ba5475a8c3989528d5e61a3c1930d51a6c989d67acac1c5fe1364fcde127a8ff23c2e9464aa6d931f14a2b51d8491d07da6ab49e93d4aa7dfeef1060ee993bcf98e897214999585d29b0d5686f0f9524c251a943badc99bfc508eb8fd1d3f13)
(k 7 11 0xef4ac569423bc4b94ca33e96f130eb418ff4d83e5329b958a532456cd655bfc56946eb153568ad8ba4aab4a5a76a364a6e3e4ac9b14656b0c56bfdde14677a6423be4418a375d1c4ccac5b8a33aeca4b4eb1f4ba86ab6272f))))
(br 86
(br 100
(k 6 10 0xd745c196eb0ea8ba6e5f1f0849d65e26cd732d1f4b6760ea52a6e2f0d09b23dd612f4dbad960759ec95ae2969ec6c759962e24cd4d372f8fbfc2650957835a95fe1295ba5494a2ea36b89728dd707)
(br 82
(k 6 12 0x7fcbc0d6617fc4c41cef1de8f26cba305463046b28497c36264ec4dc5cef8e8c10a6cb47db3c4c26d1397bbe0b090ef8290723e77a0f05a9a643048125840b0546e9)
(k 7 12 0x7fa6c32dfe9f30c9fadc26d3b74a5235e0a1294d8facb7f8899d7471824a47965bfd564149bbfc7fa3d8642441d1384ca474c756e75226979fe2de0e1aeb78291b4244f93627e6ee98ea041ad5e32c65a6caf2267796ec3828899df2f2dc77a6ec314d47497bad36535373eb2dfe99)))
(br 82
(br 96
(k 6 9 0x4aea651a0c51b5c7c92b4c5d251c748e8f96b874a7c4fd4c898f96b8d79da8d065d13b52e1253489c75d23bd137c8a6c648ec2497a26f93087ccac83a99134ec89c747cb5d467d)
(k 7 11 0xe923d2b1d2d70a396a1a43477071de26c8f92b1c0faff3d5de8989b20c95a266b23e4a41495c4e3644cef236d75188bb5c4351244d36117133bcfa4b1de35cef8ba8dd2c311e14d436a70744d0644d3e0d67c9d3138e88b4cc8391d415d244ce9a6d2ca6a0b1b20a51a4a415133fe9a21b1f74cedaeb7))
(k 6 8 0x55bfd861fe7d608831ad6e9920e5bb2420ae957889a0eaf23a949298da7644ca5c1c8ea131b82b5d6e95))))
(br 97
(br 86
(br 101
(k 5 9 0x28c3e936a90ef1e54648be4474829f49b549d41e546bd05d0fa7954a6486946c9)
(k 7 11 0x26cff11e518ff97bac20dd228df2828e928e1b1b08f4f5f21525d26ea58283a54a4cd34f98682968f57c5c47baca964cac878e999a56324e928d058db5c11ce923cf6534a6cf452a8d051ff2f3a51610ef90a91f4ba3a54b0595bbc4d9325294920b5335ce9b28993e4a4aa7310a6cad4982ba45483ca1d4648b5cba3a4bd10f46e822969a9924a8dbe61b13))
(br 94
(k 6 10 0x97226af21ea30af28e6e20a5fa9485265061467d1330d89c6c20aa541882a3e56087c654a7d898a528ddec1256899de43d46cb)
(br 82
(br 137
(k 6 10 0x16e4cc74146890ee998ecc4878af4c899216365252b5051d3e5827d16e494a4c6d462145d1f27d60b5c878d78d9257c84ca2c5bb1c8d916d71332ba6c342574d1ae7d828a3236a59de3ae9)
(k 7 11 0x1924363675cbd0508da6d92a32763251d21a838dba48690d4945794699ba62e22e8f1f48eba42a506488afc5d930d1d27ad6e36bf064c94c151a1e304e9998bf3a5058db5c2428f1922bdf2bf928a69927cafc6bc1636608a6c9c5353593c35d32b06b9065d1f582475097492f20ac114d93ba656ef))
(k 5 8 0x6596e32e3a32d92a91d2a6864aa4b73685fabca32e889ade1a25e65bbc77bfcfa99))))
(br 101
(br 137
(k 7 12 0x2a4ab09155ad45461ebd29a4edaa8e8872929b8284faa6820fa9f7c8a931cab4cab45496a18e99568a309b878a343c8793eebb5d457a6f0488faa903ed352ead4c951304265273eab53e13248ab4d51524cbd5562b49f4a549034a8dd7514657b470b52b5563053e2d44fb061e2ac3a9aa4cab58eff16a398bd265ea23ab52b423aa92e83ca851f56b545faf522b7)
(br 81
(k 6 9 0x4ca5447e3ab53545590e212876aab422e1e8e8ad476127a887ad64368f514d5d6bd10f46d3623643ad449d3343ab48faf61223643ad4a8af5ea10743ab449dea83af5d6c9)
(br 153
(k 6 10 0x2acb510943893aad2275ab46a855c9e3aa91d6264bd7ad1c6a884aad6a474eb13f095ecd49395a212975a856c24f554b24474ad2f447e3a649ce12b7)
(k 7 11 0x4c9aa64aa46aaac26cff3acea3fceb6a8eb23675bfd323ad92ad10f49e563263627dd6bd05e9ab093d56e17a9f08763906ad7f883aa59220b279582f66a64a6c2b53e5e8735b8bd2b45ea55930916a354993255a5ebfc4c8c15e85faa592f58d8a913ebd2b5d753))))
(br 117
(k 7 10 0x87a3e45d3b92a3645d3b83a8c4184d60ea51176b8a583ab546af24a3e441b252f1477c82ebe65f1356856c4daac702a68e991075489951b25ea0f54cc4c8691e35cc951c942ae26435060ea64a14e6474d7325471b106a984cb25470752afc51841a8cd5898771c48328e0e1468308325547071022544fa64a3a5eada8c4d5e1f2649ea89a8c1070d4c91d15f7ab25471b156528c951c1d7ebd)
(br 137
(br 85
(br 86
(k 6 9 0x86c6c174fa4254aa32dc1026b4fb04545273bed614b6f3fcb2bbeae14a5d4365e1ac4b4be915bb1c4d8d5174fa46d090e98da12d548884a1d02b5)
(k 7 13 0xc10ff60a6422582244c70ba3eb068e2456ed5109579461d34d12f49d4154c341de1b0f026aa4ef1d5b87311d3b9065d10695a1e8e9f5821f50d4ac4bd6f1d63a944094a448c13a4a31ded53e8a33a4c1354529dc839d22bdaa609f49b8787d20a52ba4c1958af1df1b2dcc10a52dc5296f6744952d58ead4164e20fb4720441a954620c97284915b887a949f20c4fa84a39fe529f582284a396e93a45aabd))
(br 81
(br 91
(k 6 9 0xaf1d246e1aa511f528ba276a5868955ea7c578579170d52c3c1ad675791f23e4c9f26b15e4cd16e952c74288ba474aec156a1944251241aa41a4ee44ad4a16a887a1b3b25a7494d4b6927cc154ad7)
(k 7 10 0x4fa54d52b4418fa27d5aa523a569051def93e8ef6a84f9f51d52ad4878939acef236954f86f0e21f50d34a95060b26f262794355abd2127c87920a32a055a087449747d6a8f94141753f3b529050ad94a041f47ba3902d523aa687d828a99da956ad717a528d51de7caf4a58e89da95aebf))
(k 6 10 0x7fab4e923ad50991ee362623e9750d3fd5a232ff6aaf446d4a6aafc4754a23a8174825ea97fc75aa354f903ebe4b69920a7c89dc25aa810876a932ff1093e44cc34b64bd372134d50a955ac7)))
(br 81
(br 107
(k 6 9 0x40ab44252940a0ab50f62b50282b544756a829aab729a534a94d62e4ec7497f17869491d33782a944a96a26b175295a2d4952528bab612494a6a82712b49aa961ac9)
(br 87
(k 6 10 0x2b46aadcc910a60a94bd10d64a6c3e57a116a564a3c2254a3d63a21aa564afc214c15290d5e8b522e82a94bd4f88ca955a1175295b514d5930703ead4bd4f85ea53095685297b373e63aef)
(k 7 10 0xbd77aac5a9aa2fcef5e85eafd92730ad838ad475de1ac35c1c83a0d6e49c86aab3b2631d0ba44a1a45cbd39b257ea508b932bf5297a4fa3a20c5e8bd2a7270ba5e9333b52afd92f51534ed4a3be3a25486a9486af5929b)))
(k 6 10 0x6aa0b093d482c1c938c17acac6095aef0a548afc416aa56856bfce98391d3d6565fccc5e8bd424829d2a53d5822f498a1a5787d60a957e83)))))))
(br 106
(br 117
(k 6 7 0x54b1c63887658a3c4d56043aa626d751ad452a7a5191d4f4ff93864bfd364f44391f51a7a89c7552b3)
(br 101
(k 6 9 0x3fca307fa664eb318e18e7d48aac63922b70c99890926cda26cef3e86312728e3e9b226b710eef8ead4475363a4559b4519134bd6e31ca35597522a9)
(br 89
(k 6 9 0x7fcf49291f84a8ce924e35e0e1c4a587cac6390f13ec1136a39381edae6094aa323a87992c75b86f0ba63bfc988d721e3a52c3d5313)
(k 7 11 0x8eadc8e99284b1c5f8bf2dc6097e5bc14ef6b8a914a438439747d60bbc77952c713626d4777afc475ae1b45d48858ebb1d4f61e27ca4a52a6b5e12b789a8c95a3e6b8d78385fc1d1f8484754ab507da3b0449cefa394ac71228e85f9de8b212a36b8aec753d87ade26ab))))
(br 82
(br 105
(br 134
(k 6 7 0x44c3258f2f20e35d6f2112546d3e276b76b92526e89d353b64a8c64a6e35e6a90841cd464ced46e9)
(k 7 12 0x33acc23ede1af3333b0c8991399adc5b88f2cc89ade668510790abc5bb1c4f8479670764899c1daea30e944d3e958b741daea908f6196620a89a7cd75b8c32363260eaf7592f638598b342abc5b92559a7c1671f5260a13cc32ce0e7cb5c0d6af83b25472d1136b8e908f8da0e74cac22dd23bd46d76198e7d))
(br 81
(br 141
(k 7 10 0x579ded70d74355ec911ec30d796a3a35c6bcb47d113a0c351d5491d35cc94d8a6a7d1d77afc83a2677955358a4c4cef6b87cafc5f9de8322644cf535a7c5060e5260ad7968bf17e910bf93a765c6269f28227cbf4bc3d8cf37a685f84397d3626d78682cf5f266ef35c4e3ab7)
(k 7 13 0xd743c87c1c5f9ae2fd6e1d31d35ddf3324a26b0d74864a6c8bb5cef61c8c8695612f8791f4bd92c72fd3625b4153430e3ae918e5fcbd5225ea08d7a69f46bcb45f98e74c75de35ca0a7627c6717f5749e8e22caf6ba1f0d14d4ec3da77054f81de4dbca934d6bcb498ac25586b4c8d703d35bd69a2669899dd31d5bc4c2fe3e2a62617e9b9290d21a9aaa60eeb))
(br 117
(k 5 8 0xb37ca1a4dc9461844e3a7126ca95fc6c59a1a2be484bf86d055307)
(br 97
(k 7 10 0x1af2f0cf13414bf06b9751707236093a1f136b97516b70bf8d86f17cef0be4746bd35df3345ba492a36435d241c51d0648ba5520459ae57073a5de237073bc3d8d645c4d6eaf067898458d7135b92b16f132568ebbc95a26779ae5ec7)
(k 7 11 0x43d1d5bb1c418e95f95e414e95a88ea1e4853343d16b708b7496eb51d221a1cea693aa52d5babc8788b9790f4756ec789aac29b2b578bf4788791364b1d3644cc75b8b710f89aa60e43c48d134cd164761ea915b43d524749ac364e0f6a989abdd2b3)))))
(br 90
(k 7 12 0x19660c744d952778d21f473053e4748c110965ba4fa8691b2127cb2cc18ecd43ad663066630626ff10d11397a371d388c123b1b77a04474d711d415aea38d89115e3e4d2435563e5370f156d70d24d9571d898349eb0f244918bf9986989c7596b70e95987aa3a9765838bac24aeba8996872a245a36d723aaf5191b236d708b1ae26af32d6e3d48d82dcd713a6c743d5318d9253a41d55f4d89c3536c9)
(br 74
(k 7 13 0x46e0ad711b489366bafca90ef24699519d669abc23b13519d21524c8d72a5471b5f9474d4639a6ff65aac15e830918f91d7a9aea38d86b1928ec7c6488f9760a9111d35abc2964b8485d4892d2fe3ad712225aa36b8970bf489aea3146af31e3aab074a460a4c4e920b1f87847d461ad1f63cb5921466b47ca78c72be96e98ea6e261ea44e3a9711d89b1d964c494992f506d08fc25472d82b5da6b7)
(k 7 11 0x22651adc26ca6b4d6626c61946ef34d5e34c8327d0f28d291474d5ba644d89b69891a367593d536269b1d6d3578979ac2e92d5990f35c4c44e5aa35bb242a4c18e8305972710f28d82146c357bbc2bcea4f89fa6b4d327d)))))))
(br 143
(br 68
(br 106
(br 142
(br 117
(k 6 8 0x2d44250e89946cb10944d6a32d0944d52c70a3608c14bc9528e1231cc189aac318e256ccb548a928e127f89b2a626b3)
(k 7 10 0x5ab2c2669fad5967f099c156627f0965a5c0feb7304f35595b2d4c12a513598a90fab51133a56e55a45970f058d6ee924648cb3b1bfc5a95309658cb0915b848d6ddeab29696a7a9b89b1c1670f7985a95309658c118e9b15d87aa4416969983dd7c7987adc2b655c3d6e2b6ab63bbe26a3))
(br 150
(k 6 10 0x2ac4f992b3064ca4ab518ab63adc2cdea2cdae2acb375c1c09f7aaad8254879cc498b5c6bbd546282a48a389add23050c10d75989b5f8949ecab5ba8c2453655b1e260b794a45962cdd709)
(k 7 12 0x135109638afc256b250b37f8b784a1e28c4ed1351adc84a2644d8e5baac4e626b37a85b9822de36a31ea244c189aaccb21eb382882a6d3520aef3e8166eb878c72cdff250eb639670911346dae30487ace130546d7459982638b33adfe14659b5c28d9655966eb14655966f58784b946b70d751acc4fcfa44ccb98ad428dae7ab060b3d)))
(br 90
(br 142
(br 96
(k 5 9 0x75c3d131d7094090544dfeab1965990544cff558cb2ccd751a34559e6b7)
(br 101
(k 6 10 0x11699c956116f395442ae26136b73252a325470f1f219e72758bf93bfc544e249ec222d5192c14a19fe2a428d3da1bbd262fcf948d6f09)
(k 7 11 0x8490e599565fbac12b0f2ae26b71630cf754bc2dc93a58a526d16a8c941edae339173989838c24898ab0cea521ec938ce4458c9a895184c95d6a317e51a2614ad72acbf2b6a31729c97f3f868545f327252a0aa33f828a32c2a8a72a50711fd024fd3952aac4dade1ef3)))
(br 134
(k 7 12 0x6b98e156e987c4c51bac9d8d789c6c9391b3cca36b8b346c559ae5fbcca35c8294b96ba8cbf7592711b5191b79b5dd3350939ea5caac56cb951b5e36048aacd78d874aacb787d06262e450637132d25baa22dd519fb5de70517e41d660938d9d68f558eb226ab1d6bf7990f05cd45d6f35189cc4d6ef91134d844e1ef35987b26c7a94a8b1362b6636bc6d46c9)
(k 7 12 0x9c9d264bd47a855c6c8d91b6ba8c87b2c6b8ff35d133bd5665ba4fb050eb28ccb3387fb2ceba388489b899d729878b944ceb798b72cc7f972cb14aa364864ba5257a865cac5ca270f0e926ca38db5e0a8d05bbd45b9d65243c7586735deb29468599467ac3c59936ff648399731b32c267311fe9399d972b11b50d35205563d49b5bc3c89874aae36d724e35e7e46c24d1ac124f3f5cbce0b3d)))
(br 122
(br 89
(k 7 12 0x1830510d9ca8c69a4251a0a608a52367241469a944ba360eb90c929536324a56983d4684b5414a5465d1469910f829928514a4690d234a5ad848a9557395b983131322e3134f59223a64a8cb734d4a1925b8c934ceb4ca5c5bb1c3ae1e4eceb4f92d64a8d1b25)
(br 91
(br 105
(k 6 13 0x324848c9898a1b5e0b3d052b5c0d62989631a8d2ac9839410d6c9898a52369f14346d2ad782cb41fcc728e7246d3e6b9079a8c728d9227cd782a344e51a4bce90ea5767655d054a27cd7829930d)
(k 7 10 0x4a8972460a4ec2ad4a469933520f2926a9e9224f8956bc15471b0c9475414a92914b4125a4b68212a46cb65218c754ee3b5b6382463687a5c4694a3063ac755905324878a0cb59243e3a952463487b4da344b68227655d45398ea954713))
(k 6 9 0x204994aa8c4ca0a1d44da3451a94828ea9910d4d87725b0743546c95cb4c2944db24a9192d351982c712e759a64748ea954647450522a534c8e91d4691369ba58e4d489c7582ab)))
(br 130
(br 82
(k 7 12 0xf311b5591b79afc1fc8b898524ba4aa2de6b7045c3de6b31e646dae434a8ac71d1de489ae4fcb46b90d2353f1b23a5265af35b89f2a31d49cf31221ddae2dca94fc6d7e19c4b4cf5b35c1ec949da4e96bcd66a30f34d827b5d4613e7989f22daf2d1e622daf0d5b8d711e244a34fc94488b9147496bc1d66d3)
(br 70
(k 7 11 0x8da1ecb08f2655624d1b1273343d96970d755936d31e6398ab32c79a6d2e1ded7518d71e66bae5a6b7038c1c87adc929722e67e0f24f4aab987bcc4cd0f5cb2d2e35da627c5b88765c744dbcc69b5d46b30658a8ccd671d7f9353fc959e687acc93a6651b2d0e23625e663fa1eab09f3fa6687b2c998958b73d87acc79b4d7234c69a1eb314b4edd23d9e652d3b699098da8daec1)
(k 7 10 0x4b5091e71d6ba8c24cf346d461de54a8d56304849831d23a26aa34fcb59628cab13651a6455855b5d332d69ae42452732cf32125c89f48c6d46bf12e25c4888eba61e9b898b96591d35c4bae49179909474f346c46e123ce3a9b0f68e899969e61af2d8dae44b496bcc227495865b1b2ea454642428de66b92196ae496a45a6b7)))
(br 134
(k 7 12 0x71485131e63ccb39ba26bf0a0c6cf355874aad6e485135991b20e79bad7ea903f88dd0552d75c846c944d95246bad2111a54c4d6610949e4a2a5731b1e6505721fe4aeb0fe54c4d7e13e6b8ce9390987c4cf3113a0c6d6ea3125918bf485d63242a3414d99c5591a4d952a312d4589155ade26c717235e5e7484964289acc15739898751d251cecab6badc29e8999e722dca36bae68228c51ae592d3)
(k 6 8 0x79afc799d2a9059bfd0f045aaddf134c84d89155c4d6ec7286779e62874b4e40f4cb5189855d0ceb16644d8e6719244d2559a2e1e2a2871435fbae12a3))))))
(br 134
(br 90
(k 7 11 0x212cb286458f9848a1a72f9a8c4c558b97990910f1d65cfc2de26414b19364fcf943c74829f31342596c70929d3058984b9671d1670565c9c82a12294f927a2464b05938a0c1450556a52722dd51a0be6271b0ad14554566f31518e951a0b2e264950726a2a6a255bcc4da6a7cb2d0e1534115246b2d46eb)
(br 82
(k 6 10 0x38aa5560eb96aa2d751ae489a36bf1e615179aa5d6b30a8c4d46212a8c4c47bae4ac709b8b9e63a98e1fd4531d210f37588b9e6eb359aea328248479a36a1d64c22a48515b453ac1572d3)
(k 7 13 0x26d13489aeb70cb63acc1c4854b98e24a42a5d0769ae444d7e46c474c94151ad344d6e18f1341d661d669c1c6995248adc44d1b34e0a855cbd49385cc16361055caac9ea0a89acc9383ac748e9fd2743a2649cb982b2d2e3cd1b105215f2b919221d137c87cae60acb518328b93ac7428e4a3ab2428b691373f2961d68b075cc15a610a51be49e8a8bce26b305190e651d63a7cb2dd6ad)))
(br 130
(br 105
(br 86
(k 7 12 0x17ca1a0e41cf350e7ed727a238a2cf6d213d4a1ae4d8853dcf67e2443da7aa31ae4fd367f2e8f327e7b1454ccd655a5c4b545558ff5169707b2ae417dd256d2b6b9451846bcf45d0b3d15334fcd6a59576527a3fd27a087fa29d572c121258d272c693da4a98590fa3f90a5f95cc4a2945b19ff0707f95b05721fd36cb)
(k 7 11 0x993a4cb19626dd2a913292a9432d1a27cad8264db3f41e96a1b5d2ab712a2551d7f8957a8a5946956b8d713e8f52b043067a8e86b8ea799ec96c1c2a4ea28dae35e5a1845d152758eb052a07517e7ac105f8392e4f42d9d582ab26d1a4748ebcc3f9466090ad7051cb5ae304f34963a610a0ae2c18e9d54ab9))
(br 101
(br 86
(k 6 10 0x12746d6a07593ae5827f12743a2c1c63684a4e212ef133274384c91b2d424c146c95c9d72970973e61241cc13e4ef4383888777be572a3)
(k 7 11 0x1525a9a45a9f48d98eb916a4b58e2d4c116660b1dfe2344acb53d11b5a81c64f3d608c1639d5732b0c15c8b93e8ff26c6392e4f582b946a7c3064ef30b949c1fd728d6082e51b334b8c151854b04544a9988a959b54929d21a43aae5828d63899cc449696a8be493863a4eb946b056b1d))
(br 121
(k 7 12 0xb726e7ab90a95596e4d9171d046accb94bb5c2fcb78e846952ab2dd73330915bc6c4ad8211a56a5c05d2b4beb99f8a8ab5f2b52261dc4697d72c1558c112e60ae43e55a9126d6e15b7b2d45ccac2e8d7246ca5aa2d6727)
(br 141
(k 6 8 0x294f9938a548a8c2e49151adc1b5821f4b95a87ab0493ad44b9824f4c15aae6562e4354fab54884bae449d72c108392f294893d5cad55aab)
(k 7 11 0x524c141c54a4e1c58ed50748975b943545831d18225d515aab408d55ab6865bace663a4c107cad55650d66ad08b56ade4e1af25212f912e7495ab524ebf091a492e7cadc2dcee5f93e5684a95a7f2dc8d1d3276bb054649c166b7aea5a910c1359369f0971aab3304f95b92d515de28c994945291ac1a8c758f13)))))
(br 122
(br 137
(k 6 9 0x13f2d27a272a596d046397e5b863add67290eb639661d49f60b542ce529e8b716eb396b240fe54b0460ace6625ca897ea52a2c15183ea8c6aa945bacca896e54b058e2cc54b05d71d)
(k 7 9 0x12e5a9831b1725b82652a31e971d60b4c17f290759aa52ab8d85a972ab14b46972b37582665ac10959684aca494b251ab70a53265ab969c1c9691b166eb12f28d72246955bb4d920a963956eb48daa27a55c6c0d68d2556ed316a59bae5309))
(br 106
(k 7 11 0x1825a9971b090acd2ed70772d556232ad658a923566eb27a63890a7b2b31d6607541d6b1b09991966c7658b515212b1d60b1c474f260acdd6ff0ea5585b9d4ab9284a58f13152cb1471b16654baeba146cb15251bac5a92e32d4725568eb48c659d6871d6ab0ad659d72996825e4e51b2c30854b1cb32acee152cb51bae3b09)
(br 90
(k 7 13 0x1828d845a36911273aae55a3cc754a51b1308d5c9d70713389927659d61d2ab48636ff03aa3592136ad0ab8d9d68d94c24799d6304eb183331166096f4b07b568b732cf332d46262a2eb166ad2dc58e4652df259a4e2529513693a1dd6cb059d1a5bc4d5623527659d6c17f80872e8a21aceb439f87d10e1ad8e755c894aa2f92a47cbbd464fe4ecb15224a954694665bae131d)
(br 86
(br 142
(k 7 9 0x59a269711332d222a31960bac75951898b955996a308b19221cea97182544ef7ca8d9612a3ac8c4a8cb3ab0455a2ea5698a934c69b04b31514f50e4f4eacb75c24305565999627ab307560952cb758304ea529d75d1ac1fc60d145ccccebaea55a6ff)
(k 6 9 0x35ceb13d8d9d6265a6ff42446dfe25ca314b6b9363ab4e1329146698d37592928c1d72f3a89b94b4e12c90fe9393d237134b93d244c175865c2465c4ceb35c84bbc9ec9d46f9))
(k 6 11 0x5997ef3182eb34c798ef17f515195160c4c1132e4ce19ea2c7172d34c9d231cbf25ed32261c56526913308c749ceb34ceaab60bfc2e48b956a33a4558ea8bb05a60d6559a6c10d360a8dd709))))))))
(br 106
(br 131
(k 7 10 0x2ac97b2c5aafc59854ccd962ae36f506113e8d458b312b45a12ab818b507f5ab2c3f922b72fe371305b9665fccd162cd2e2fe06d724689830cb47d16a95ab6064b4a69f484ab636af16a44c872d5561532144d6612b2d1f55eeb)
(br 129
(br 137
(k 6 11 0x749ae77adc1849128d9226d6aaf16a63828cc78e922ef5b8a11364756eb51926ba8d7e890c75a8b54647d35d5eeb0a12d57e2d4ad2a55eb318e5b8b32847d146d75f86b2ccd724e8c9f55ec1)
(k 7 13 0x9712177c8c56acc5f9668c8c72fcaf77c9c21caf5f9662d4af2cd362ccbf8c84db1c54936b313f5aafc3592e2d5662d582af95817e51c6e864dadc4dab6c727e4babddf1d11e2dcc72bd36136895f8ad23567090238d63e8c12d4a947abe564852546566eb0a35b9665f8b728c22d425b946bf6095b0ad2464b4b0a9909232b24a8cbad5ed7))
(br 132
(k 7 13 0x57c8c2fe36f50cb5696a1ae57a8e4616a56b2c1b536bf8dc949c9926ba5ab695a2b4b3378ad1d6d73f8cb35c2b662b72cd3e1aeb69f435cb4ad578b5146b709f44b1c4fb04b31820b53e95b4359abece26c27d122bcd74a95ab71123ce622dcaf3adae59aa6bb13)
(k 7 11 0x75aacbf0898d86b3bc3bd131b518ef63adcb3077a64a93d8a9759272a566af2561524dc7460b5d277984d8bf9f9831d17ef58d851adc5fad45b98e16f4b4cd27458a59ed5f310ad2d4a957acc3f97e2cd5e15f4b6bb062705))))
(br 122
(br 131
(k 7 11 0xeb17f1b51b245d2d4578a32d6369a9de7d0a34c8b3264a916e4f86b2b689c6ceb32d92a34289f35cc94acb428c85618d30da44c953f89f90905489471b5b88b3ad66116b3212ab0959fb2c23c7492aff5584a9fd3f3fd971b19659bad6a8d)
(br 137
(k 7 13 0x45adc4f9dea31223bd462dd6aaf10a9c89b92896d9ca111d579ad6e234b715e9b74b1c2dd6a2dcc927cef5187f9deb71deab63851a14b5578b72d446ddea30fa5aabcf74d077a8c2553635add5f2315e20ccb1ac748d68d5b835adc25ee94687f3eb2d6a970a32647d57996eb0638f68d7484b9168d2a59631d6eb3)
(k 7 11 0x54b0c52d6ed30a96994b49c59a873f5ab2c2a58619654cf48d06d8ea556e5f8953a4bf0e92f912cb5ac6c699276588eb0c5bb4c639a6cb7f865ad42d596974fe370506ba8e462a4b51525ac8d961fcaf1465a92a8f0a35bbbc548c95ab2c3e8da5aafe3709)))
(br 130
(br 86
(br 141
(k 6 8 0x2bcc33fce915e7f9872b0c33fe56cb0af5a9961d2af608b50facb27c3eabdf31315e618af1f45aa45ff07)
(k 7 13 0xf332c519a67f8b54dc5aa6c2356ab30bad781c94ef0d37f865cbde61ae59857a6c46acd6b253be06186599362cde73f15e305a74b1b4608d330597450f35999657ad6571d1ae1a7337fc1c3bd4625d6e25d6610e971f2a36582f9fc9b15645936b70fe4d8facb08d99a4e81acd6a16f59ca13fb2c3fb0c117274fb5d822cd2b1669b1f216d8259d2c3f96e3e4b34dad55f13))
(br 90
(k 7 11 0x48c0c196ff74a0f1b15e494cb08f5597e305971b7fcac26c8d84bcc5b90a235d22150711ac13a53e17e4f9ccaf10a749f474a468e41ccb0f98da6c659d260a365616660cf44da34939f5e7132263e8f3236cb16e6596650d512ddf3132e89e8b3284c73cedb13608bf32c57a3c8d15eb72063e6363ce7e9b0ff46ace4b1d)
(br 70
(k 6 11 0x30c2631d7f8e9619134d892a84e948883b4daeb71d23a4da24483a1552b322615659cac659669f1a64ad135587f31d9659c75fe12b32d3731d42519671d6184b916b32062969f89a8daec1)
(k 7 9 0x23b313e50711d98a0ea91e627cf313e79c2479a06d751afc8e8a5c4d031d292a0ed36badc2de268d91b3a4a32dd1211d5bc4c95a271b7ca0eaf1525196e1971d7f889aa50e4750344d5e52c51bcc49d461462dd2d6f0334daec1))))
(br 90
(br 142
(br 137
(k 6 9 0x8d2369b2cc4dace90adc598af851aeacf318db2c658c72cd1a5bb045989b578af5182f9315fc6c52e62af5b8c72dd830311b65895a88659fc65bfd514688db2c8d95ead4d85fa4463a6c2eabd6ef9)
(k 7 10 0x59ab4c117ef332c254ba2cd5a6081769a60b1ca6bac19c7f4a97f1b65bfc2ccaf569820eb2ebccad3052b0311b4d82bc9b5fc6e12136eb12b6389b75a36cb7f8bf1668d17eb713fa1863a3caf3590e3252a50cb323cb75fa6e0725))
(k 7 12 0x192ad4d96e46c0d0711b838569929b81cc483bac3a51a3a4bf8dbfc368ba2bd5aa882ea44c95b87c9d6670b356abc64c6d363ac4f9e6691318da6c26c6b3a6369118e5b32460848bfd16b346c4c2fccb3cc2bd1e7f2dc79a6cba44c5d196899d489d1c6596689b243f93f5b936f39e8b307565a1caf05957adc3aa6d5a23c40d5663a6caf87726e8626cc7b3c4c89acd1b09))
(br 146
(br 137
(k 6 8 0x8199c81a2c3f93e77c251b1961f27f3bd86a31965987f618ff1fc51a7daec11362dc9b3592330686324b71929b9883f96f4b6b821e8a7126d66af)
(k 7 13 0x186a3146af0af34c3be668da8d8628c95b4daf070ef518993e4b7304c913d38936b35782ea4651abe621668726c51b0c48a8a51abe3a304af21c57a546091e7795ea36bc0c22e068d865cbd820b3a2c0d1b5791d0ba65cbc60a55a6ff2064b9a646d235785d32e5e182af4a94b32d0e30c6195f0724681b5ccb0f965bbd4709))
(k 6 10 0x3e4c151c2461a3669996ff25677c0d13065cadfe3be0625cb330627452063a5a62be262a586226a925d964ac619a7371e681b5c7fb2d13609d40f70326d6e65931192d769946578af0f34fb5d8295))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [104, 120] [102] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
