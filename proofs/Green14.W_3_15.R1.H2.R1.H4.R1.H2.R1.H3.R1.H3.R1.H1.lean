import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H3.R1.H3.R1.H1`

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

def rootR115 : Nat := 0x1000080400000000000000000000000000
def rootB115 : Nat := 0x200000000000000000000000007f140000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val ∈ ([106, 132] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([102, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 89
(br 128
(br 105
(br 88
(br 77
(k 7 12 0x56d47123338678ba4ebb24e264a19761b6b6bd9190d16c299b43ba8d219dbfc7e87d3384a5234ecea36bf5214b9450fb21276fd3c87d0ea3e9bc3c8aa368ea9751c7c2ae1fa512463da5c1d1648d571fa3e95b073c91744c37c7c568fa2266f36c9d46cf)
(br 86
(k 5 7 0x28c859761de76970773c810d966d1553e4644fbc45513e679e5467d)
(br 131
(k 5 8 0x10f08745b3c3c91632cab19e8b368bb879f45d91621d2a4baf4b18bb25d7243943296cf47ce6fd)
(br 140
(k 7 10 0x43d1f33c9da6e8712eb90811559d9cc36ae491a562efd2763fde24b90a1cc9726a854abb41cd0a27c9736842a8c428ff36a5d72534fd4aaf442916277430de56ccf0f0f236b3cff4c87313b7ea9b1f3fd2a0cf3b24e4d6730f3fc78a4ecf5187ea14792aca1aed3e7d)
(k 7 12 0x811d45c89f8787fae5467ea1427c99398a31fecb438975c9b43fd4610a36ae49dbfd2e1f4659bced13b65bfd33730a3898559b64e14633c4d1710327438851bca727c3389e4fa8c2ad8e1e5fa73266518797eae63e26a86a1498a4a5110a36d0479878c711f9dbf44f99c3ea8d9e10ea327c27c7521d3bae9b491bb40d2851b6770d2f5fe89)))))
(br 116
(k 7 11 0x92b3c8124a6f13337867a6e474d0de2429b91a348ba463b9234d92383c741366daa91aed0af8ba92928899a8a72469b176359e487a261a2468ba6c1372345e621dc9b90a6491a1e8976ad443cd624a9b67a9a20eaf13542b3e3a19e8f25c578aba159e9b868a3a6d072bc3ba0f0f13b48e1a41e6acf46ae40995ac8cadc9cea49d3e086a6b5b9194b56e4e7967833e8e33e6a790995d91726b2767a055ead)
(br 137
(br 103
(k 7 11 0x11e7904f3ea8c4daf4558ab56e1a76ad44688f538869e48510a6d4dae40e74d90927486ba1414a4f685d2c4d9213dd1cde22e7b26f0b15a1e6bb3b40826e2b4929b2107928cd2add764651c5196b3116b3710a57485518ad5acedda99)
(br 68
(k 7 14 0x26b2726b0b26b4707922c4697a569da40cecb629a949d48c91a3ccec8b36836a64ad63894a770d15656cd56b6f0c15196a3b62e534559f4ad638c71da55ad61b1f09b5e8ab3c94660a7c5694329ca1aaaa6ccc0d28f41d57479a8a1aaca1a829cd6c2e50636cee1b0f)
(br 83
(k 5 8 0x1073d51a4ab2457946991357a8857691f26b0f3eb042aeba574fa2d48546a1ab9)
(br 53
(k 6 9 0x793ea644cab490bd43c9461da993256a28cde63a6c2e5462ad2a50d330f17a2f43e88156b2440ae536232b94a94d1f45aab4288a37886d8c96abd2425abb532af)
(k 7 12 0x304ad0da8f95e99182243193d53212986a6aaf56984435360afa2a1a2bd1f90a6d1a073a6bb50d4a8b520e8d28c9f147a6aba95608bd0fa7ad74578a32549b90d34518af16a50d5b37c7d370d5c8a2c854911b6d09536a42525211bcc92a857a062547d39c868f4d12a3c8fa1dd231bd1b5d0a34d87d3b9218cbb5322d42529ba3f4d86b255a75)))))
(br 144
(br 76
(k 7 13 0x53c8d0b20691a4e9f1471db3781a162324dcdc8c8bb7ad9e4683abc20f319183caee862bb439dc3c85afa52d0b1fb3b4084ec793e89b46d74bd13e42d3b39d368e4ed270cb9da4e7d1769b6493b2767326ddb1f28e918773d481c66761374b24aa6aba409db3b8f898c8e0e204ed24e5dc8e6ecf12e134953093342ca29daa68c91e6bb3b3a9333585a8f33b4649b41d76ff)
(br 92
(k 7 10 0x28ca7478bd23eab21d2e7d2323c95d1acbb64a54358822ac9b304da43c5bc7ccf398b51b55e1ad2e574ab0de8fa6c7f9ac50d074baec4db3cf28d11f42d2a4d89526cd615f4b25d4e26c5790e955d99e81)
(k 7 12 0x4f9f42ed1f3ea6c20a662ba611e55e25cee3fcaf2971f4d84395ebb25c1e5763fcd69b83a3485a3e359762ee0e47d3614e35d350736a545386912e4f9c45d8ab359dc55c1d1a0ff326ba42d2e39c7cae94d6489dbfd1f39d1c878971cdfe6b0c93e90e39a9c468ff438734faed2ac1)))
(br 81
(br 165
(k 6 11 0x9b24f0b10e9f03aa6c928ea6badace8589b2b62eaf11215f6791a2ecf0449ec4b04b204eda0a1b3b161a4a1b273e8409933b49d72324ed25c409928f0aecf0551e4d6679533a9bd371f)
(br 179
(k 7 10 0x11723e10ecb8bccc43c9f33c9622d1f1adfe0adad9ed5f2315e6782babccf8b91911315232224ad8a95dfe0b5304992792e7d2e63f3b06f8799e47ccf9d8cf2670f4393515a2347d21d135d135919358cbc5ff0b)
(br 172
(k 7 10 0x1a6764da3c429924c94eaf0ad34a321353e95b27adb3c2b48d93937578ad15b3767c2c8c84cd0c4c97a86cdcd61ec6926e6318e9913785a668744bfc1327d6588749c2264f0dadc3c65a165250d9d927132cb24f0b0a722a89a48b586cecfa48c19d274c91267d4c67ced371f)
(k 7 11 0x23293bfc939964dc7d0f116ad8206a71f65ccc3fd1607d67c9c254d6afad8ad1025a97a4c9f4879123aae59608126f51358adcdceaaf0d6ff14961cea2f475bdc7c1d532cf4dc8c51d0f2929ac9eb607da4d1d538f83ec6467a2457ab66f0b))))
(br 74
(br 165
(k 6 7 0x1331fb0b29c5850e398bb4da7ca28a2aed3251cbb1ad72af13699a8a4ecb908d1e676730ce37a6dfb1f)
(br 179
(k 7 10 0x207474cc43c873fc40e3291abcd75b21e7fa2c81853abe2e1132528b197f88f2dc7b8fcec56a529186d186322ba4bcec738f843a14a39ce1e51491d5d0f31dff0b11fa291f48dfa27e6650e1e27ef6bb)
(k 7 12 0x4651f17a4c8adc9c56ccc91a1b371579185ec8e67077f94341e1e18e4bbfd271cc2058e9b8f9ac9da164661e1833b8fa0ea724648d3383a4e49d3e12583ccdfe11afd8f95b41d4387aec2145b4ccc7132439b5fe1b48d1cc878782ae869d9cc25dfa63a6e3e89)))
(br 67
(k 7 11 0x24e8114e3fd274d893d0d3310f5d94f3b46b2440d2741cff1079ac3d0a5850746b0443cffa988accd27a491d16abb1ac9db3e06991276793716b2722b337f927878ff27685d748147a24112ab8ed5aca66e11337858cf93937192af8b9251725e96aaf33e0f4b)
(k 6 11 0x990991d4de9b1925ca662e5fa9715612351d36b532455ae4ea8f0892ed369f0ea2046d4c90d1326b2ed5a0ea9b5c8ad4342b5326b5aabc26a37a6d720f541c9b919b4814c87d0f6af26d5acf))))))))
(br 93
(br 70
(br 144
(br 96
(k 6 9 0x25caf27c8fa167312e4f9dc124fa1f5233fca21cc8712f4dc9eaf3fce31909abcc57c8c9e4d57a7fc1c246711444d398d2bf)
(k 7 12 0x22e97c0c97bcc99a7ea1931b5c2c3e89f33cf541ce620e731ec8ca0e5b57837af5372307d2bc99a764fe1687b387b9b9239795da1bb49394d5f92f838bf26c1ad3125e5f07918ed2474d85bfc5f852936595a8768ffa69350a1bcaf1dc57a6ca1c1c8386b5f9ec91a16ff3c86b21caf0ff1ed7e534fd839344f94d8c8fd839f4c2c90591056a1643fd0d979ad0a4cd3b4bd3750d0729aff0d64a9ecf2b9))
(br 151
(br 154
(k 6 9 0x39afc2fc7e56abc83912a70ad0d65f8fe9a5e8bf799bc5a9277d92721c5fabde6431fa525075aa1e77)
(br 134
(k 6 7 0x4ca8c9fa9622e92b51ae52df616eb6276a3276b5a4c9c9293b215465aa1f4313b43d121bc894d97efd)
(k 7 13 0xa6b244549b28aa1c0d936512750e4a1dc6f50e8ab513a26d279291949e2a891461e667c94a8c56062a3152a27ea87458ba049284b90e39b2481c8ca73fe9a1ce8a7ea5426856913518a8b526481aa6c192879a2481a65590af608af1bd332324613334a1c105326fa9bfe9abd1825a84ee7ea34ce9a2976549dfa304609f69dc7e8b49)))
(br 95
(br 153
(k 6 9 0x22b0345c8ba049289fa2f0ba6873a29fa951278597d91883df571099b68af3ddae2e5f56b23307233454567622f0ba6d243fd4656d673d94d2cf3b4a60f35)
(k 7 12 0x1e737206839e73b064c5de64ec8acde0622f4b4dcb5cfe164907b3ce924d60e0f33793b35c3532b523e3cc22f15358df039b8183493993d039d8133234ee931f0d726d3317a5820536630416b9ec4d9bc6092a54482253237d9ce7e5249c899a8a764193a8c8f82bcf70b9b82bcf73591a4efd))
(br 81
(br 179
(k 6 11 0x5926af530425c9f40867c5d1f48cffa4a6a8913b8f9fe2b29a8573ed0ba6a77193d4ad9fdec48d9e2c72342d334ee3e7f93387891d4453646516771923294c2e7f61)
(k 7 12 0x33c495199bbfc91a764949dd26671f10e42cde149435326f21dfe18c9dd85194f92342d3b67c9c50c438df6b8c85ae331f9dcfc56a1623256cfd3599c3c49ec222e1be4e91d453b133259f91726e6bc9d9e10d3d5ae4dc8c78a930b12e4394f3b8f88ba1b612b61f4b))
(br 74
(k 7 11 0x15e9fc8c41e6a4d481c947b332168389fa6f197f93b8fd1491a4e48d274f93b8fbf43d93b8384b8e6493045397a6113e3d9e6870f2462a285c96664651747e8a4cd438792921e57c8dfa1354ed5a4ecf38ca5229a9aab55d3f646af0c635887d0d0739a7ef76724a94a665761ea29fa20e9f12779856a932383abef74b)
(k 7 10 0x5355d51440c9479a1f0d2169190f8b93545ca683db449de7150731732735cde2b55e7b0ae95b3f40c5ea929acccf64fc9fc2d2747c86a6a56c3e861125e88ccee929acce0e0bd85d0c294ed859eca2bcc9da2e2d5339ac1e9687))))))
(br 77
(br 90
(k 7 11 0x4f8fb21b3133826a1d1f2fcd69902fcbd1f3fe1ab91f43790e0ce874c9433b49d749c40a51fcbcce0978fd4a675f8ff438e92fca8a96a48939acb63cd5120cbcde890c93e93a23e17e5f430de4f9ae1a2655a79)
(br 60
(k 6 9 0x4c934147413fc9a9514a504e93fd1f4ac3418e6b52851a426b4c86f1fe6792537a8d627d0fa7f845529261dc5f408f351521102a337a741e66f2bccf4081350339a286f33c7f99f3b518812658ead)
(br 66
(k 6 8 0xf340a7428e82bd17a2f5fa51a24438318be9740ae43f44f97e5ba0876afe323b49797efd10ea317a7f8ffaac84a29909f4a8ff9085b1ff2128e3a484a3769fac9)
(br 78
(k 6 9 0x1ff21458e23fc6f3eac45fa5e7488bafc771e26f5183f27ea33987eac52127e6395590ba43b97e155514944937a8e4681074a052e5f8491fabf3a4de89)
(k 7 10 0x1cc5b1d248d2ac714111f51bc5021351214648cb681568bd05fd051247d02fd4a851af4890672d8de99324fa490bd408b13e87d448712648113247c5b589f68a16341162bd7e85fa945fa658e0ee494de25c772326f5ea0486a241dc5124a6f5888ca4a6f4c9f54655)))))
(br 126
(br 74
(k 7 11 0x1ccaf91c1c418e6438f6bf12387a5e1ecb15fda45f95e1f53e246831f4872249e5e90f2469f182bf3d94491a0e49d235f90711738afd622948744d04292a8cbe42a9816d3e818b8bdcbd27799274bdf62f44b93e5f95f1712fa6c864719)
(br 68
(k 7 13 0x2f48590f99ad4144528a5a48b1c5d3b40c646bad63e23323232a523e93a7643ad59e29486a6ab513a52b1e1ea30cf8b8cf93a3e45d2747ca0c3eb66089d96cbd8cac45890e5294d1515062e8106f3990ebd06f4e94a1ac5b1bcfb498c8bd28c40a469910237a7443682a52883ba940732ad453b338ee29cc6811275297a6b0de1550249a1d6b2f13a4389d26b336b8adcd5494354abf)
(br 62
(k 7 9 0xa52644e94a4f8c924f194c8c912f49ae48fa5e5ca649f210856498226ac97a8a4cbd218c93383a1c1dc90c65724bd8216a8cc7ccf4be76464c12661ea312113dea4d44fc860e2aaa6c863224e56d438bbd445d031919e9ac1e82b1)
(k 7 11 0x2f49a8a32fd214ca745f848d079097e992c53a13a8306a86a1d4a7114a4bd074e8b52f50e13b8fa5e879dc4e8b92ac65460e69d58a049092126917123aac84b2264a521c2ca8c52a6abf09b216491f4bc871ea8c91997919435354be1ea35c83bae44c93e73041ce71726883a0535434e3412f56285))))
(br 133
(br 162
(k 7 11 0x26474946b904d2a91f4fccb40a945fad41fe8fa7f1939a549092a1bc4bbfd461e48728cb13b9212c49523e67a7e4fdfea38c851a64952c5ea7d0a1c3d465884c9ed7e2fe3a3242fce2a1ad642ed2a69f92a4fd1f3fd4613cff588b17a89fa3eb13b8429063b8f3392d45aa057e9d12a1fea4955622c4611c430996817889721caf26659e7eff26a32d027fcecf20e240a1d6aad)
(br 32
(k 7 11 0x31d0f0f2ad0f34a5269d12a51af42fe62918b12149d27e958c93b4fd5d90bb4a89555745196b499ba8632676095264bea4aba47ea36b50e7f1d27e475fe3ed7e2fd1f0bf3ca333f1199fbfd460b1788f35d0f28ca54bd8788c9f460972850f24fe32950f212f3f8ca76434d)
(br 188
(k 6 9 0x2fdda811022d5daa509f9dd722d4a376a1409a9728d02bd0f24388524d622e4c1182f5465467d0e6474ed16240af632192ed246bd7a8793b57e950811c440985e25a83da54f2ad)
(br 19
(k 7 10 0x2327d12e528894e95a7917a5285ec3cee2f51256ba4a69261af434b85ebd4ad143879dd3ab1089528b69d2673cd3abf12711240ced4a4dd9e2961ccbd99d9d438793317b374edfea309320cc21e4be1e4e61a4730f2349ec8e3fcbf17f2128c92ac21e69a35cafa1c3cc695)
(k 7 9 0x2047d0e92f88115a791fe8931a5c18cf3408fa3fcf293119408a34292a204a5449cc3c87d3d4ad1027fa25464a899224955f9ec87a421632947de2486924dd3f8e89724dae1d2b51032121e8fa8e7677)))))
(br 140
(br 42
(br 94
(k 5 10 0x1332f0fab107d58833d3f9da4e21c97d8cacc9cde7f9f53219e7fa7e97a3a9a9f502a3)
(k 7 14 0x9928ca514aed1494c8b918ea4a665e102b91594093f4bcff1ff3ba4a6546132a69e69321e9f0de9a93ba4a8d627d05293e8906f2ca641cc835393e378ee20c6fac86b99ca71dc6f97a054614d1fe8ba77452ca929913e4954a891e630a2e815f89a9c47d22e8158a742c4892d85197e43a24990b6a2ac69214abf21c9d99e8b8cb43ac66aad))
(br 56
(k 7 13 0x1e87d9ce8a1ac204e63d2da542154a4c94512e5b28a4bd352a29a4fa15627d12a54c99ac50aed0b12d8cba29454aab4a689f9d9e624c7b28a87a669fb38a19965b31d1f0829f3fc839970f5896b267073cd7e2c48122a92a6b3326b0f1fec79785f677450ff9dc94565553baa7350a2589534cd36429d)
(br 49
(k 7 11 0x5fbb442857dec731e815f23409848e8a391a15da9514625428887a4e9f3ca8cd6409f43e88115e438e6408f52a2c4a31464850fa6a550abd0b24a91212a449a463a427d132af358952252e1621dc511bd467d12a29c775197e73246af40a74408b13488917e51a0457a54c215e814d457a54f2ad)
(k 6 10 0x5f946850ff35a54132614a84c96499a550aed12a29a9aa550abd1622257a2669dafcb1162952247e48c58a545fa24d69d162224953084590f351323da54f2ad))))
(br 147
(br 45
(br 42
(k 7 10 0x102b52941f4818e8a33a61a9923a2053e2e4b14b892a04b14e9dc51932588b58e867ad61a1fe4fa8ce94ea242f54650c9d2f562f513226b0f33d123cab42250d5295a2248ba053a204ad1031d43532bf)
(k 7 10 0x2e49f10a9707d40a743ebd44aafc2546bad61a0815a8eea33e84f92ee9254b55e83b92a7497e814ea240dea33e95ead0951dc52a261a2945fa544b97eb58e87492a8925ebf4e85f9624ad04792d55a71))
(br 32
(k 7 10 0x7d15a3e92a649843e90f21e97102a32555a791021e8812891d454f29d0fa524bd17b1d25e51c35121f451ab49d40ad44e95a40c4c92a2fd3b211434b93ab58e8952b4338874b93eb5869c45697a2f4ad1e4c95189d6390f2b49d0879bcfabd7a90313ac7112288f264a8c4097a50d2fa4ad63a1466397e5c887569e4c90f24c85e9dcbf4087fa8c9921c9344ad61a55)
(k 5 9 0x28c4c9730d13244a3ab5112bd06f519f47a97e950e94bd127a97e9d0a33c96aad)))
(br 154
(br 49
(k 7 10 0x214952467da744a8a1a749587bd45c93a0b72315e4fae52b070f2ad107399fe2763a666ff1466396b2f14f0f1384ac3c5192a4ea04ad2da242fc44cbca5a7707799f64327e9da0e2fc3ccbd3b798a34bdf62149d31c7497e97ad44bce69d93f6ba8e4617a28daf231e283cee1e77)
(k 6 12 0x2d51d25e9d04aa9c9fbd89527dda1ac812c43c9ec9da7d3a21c952943da74c22959f071da3cc97bed3abf19e4387b21cf25aab4588875a8b516a87c354a14a790f2a0ac4979e6bf4e95a77))
(k 6 10 0x12f48487a3e8ea1a76a545a87490f1d10eed52843dd28107335eab214e9dc4aa4a2d63a2945290eb586a244a53a12324d2a90a769a3a479484b58e85acbc9f43ddb0712e528952c4be438f11e55ead))))))))
(br 99
(br 77
(br 129
(k 6 9 0x2243ca642668ee9127a18992043593a7b24e6e32499a3abc2049924eae1266d2764e1ac892766ebf0c9c1a46225562f73750d272f)
(br 125
(k 5 8 0x1321e4c98fc4c56ba42a8da2fc79529133a4bf5aa24478ab5f9230eb2774a741b6263c9d2cf)
(br 137
(k 6 10 0x1534999e991124ad744bcaf33c754c8753256a7d02b68f93a256a294956487528c49879324eb270f2cf4cc34648af3c9394083261b27193153a89924e7967ab4479d22062a9d)
(k 7 11 0x8111752a245197e45dd29d252930ad28c95648b51277fd6dd2750933c893748bf0bf368f2930f22d479749d64e3a4ee1fe3c4518f97e890f27551a641b5461d4f21b4795295acf112264895a8f149c734a83c87956bc4990eac9518a52541d4e699908f11fa224da4ec9d7f0b))))
(br 133
(br 127
(k 7 10 0xad51a249d089518c94a971589d45292a60875448226ba6d26aed588b112e8956a1c12e95608952fc4b8e75944d344b8f21dd6a22c449cd2a3b43a93a772249cc654623e8cd156249d474cd7e3b49f9dcbf4664299)
(br 61
(k 6 8 0x44a9421de2224ad938649d43ca24e6951824c89913a89288892b4f20e69564a8c528769cd32264ee132ed2763321099254be4dd3f4cd0e2d42c8e2a508f264c2ad57844c744a912fd2b64ebf)
(br 171
(k 7 10 0x162732de76a1d130e68990f19162b3a8627626f51275883cd3626439daad089254e6438952c4872fcfc3b54a3c52a4e895275ea28c4a68aa6c4d5aaf043a254a56844a943cab56213f4dcda1ccfb192b532cf)
(br 39
(k 7 10 0xea21cda28c8f24cfab108f1f5629d0ea768fa28f0f2bb1328f273b8389b49d13328f39a4a427d8c88f5fa644390f47ce68c839c7dea5fa543e94a27499d343ed7626099254a5b3c3d1f39899254932949bbb50e89)
(k 7 11 0x528e6a315b578af33d4a8b0793b9161e4a33e95e1db190da7716251a24588f27d39a642654628cb139a5c49d164b87927f19324e695043a255a2d46d17e518f32710e4fd7e51bc46791328d12734c8790aa2b54747cf27d23e54e4ea39b5624fc899625fc9d034e83ea642d47947ab43255a2327d4ca8c4cafc224da1bc288de6d23e6791e793eac4736d)))))
(br 125
(br 147
(k 7 12 0x5f3a421cad9a8289e6892b68e0892b4eb1315d4368ea0a92b13a6de8f13a948a3255498ec7c4e8a33a4953a858c353221a99254ad1352aac47543bfc4c92a3f54a21d5a10e991fa950f28f58847a953abf)
(k 7 10 0x13f08999bfc9fa8e2249d99afc2254acf266898952c45693b138f94d47c56913337fadc8e99e2fccf918a3254a521c919ce3efd0a3afc449394cbfccf919398f8b144c5693abf47e6613aa329a7ea545693abf03edb62a9ca4a0e723a69237eac67f19))
(br 101
(k 7 11 0xad0e921d2e10ea356881226b7102558e944d6e694e83896e23e4f2f1272aa8c2dd3a1e55b1352a2443cff3b91321d5a1f44eab61e471499dc4e8871563a89226ad938ed146899b43fe423fd4689a7443ab632992263f6463fe8644d4313b2f2ad5b9381c686939b4938e6fd4489d2dcfd0fa1f48123d3b277a93513ab7146459561dc8b21cf327568fd1321cd126d0e29d10617d1643ab632b1)
(br 85
(k 6 9 0x528ee56d0c4495ab733c9bafc93927978fd5fbcc4495a4349d2b64e3d4bf2b431a266a14b2f1f444a7444ab632294ad27244a756f13)
(br 69
(k 7 14 0x930274ad3abfd6e7e8295465892a5724c7f95e47a66320f24c9631967d9c2f88f2fe4e1faa5678ad19efd19f1957cdc4999e434589dc3aa244ca523aab4bf938952c43fcafa4a6517162cf8c8952c433e4ea517eaf7ed6c15f2f8c9374bdfa23c44b3e4ef309d5f95a4bcbf147506d699ab68f0898693a21d5a719392f48d390555892635dec7d2728aa749194d515494d4aaad8c8274a32f43d6f13)
(k 7 12 0x2bd4319f191d221d7e67c9c21a891465292a4ebd443ab64e22493bd431ab66a294951465292a7d10f33d12ad22e4e69a9d8cc4c4d48aa731921e5ef312a2745fa262e274ad15a953a8448ee5697f2717efd4c857d0e0649c8795ea33a48a8a530a4ebf15e2fce98bbcc49d9e57c0eb67b)))))))
(br 87
(br 133
(br 95
(k 6 10 0x2649509536a34338da8111a23c8d5694a4a917263214c984528610da7e96b274c94710b2714a5a97a56cdd466b1274fd3224a7e96b3751d1e4fde6931025a82ca8c38a3d324851d13781c95d29d)
(br 86
(k 5 7 0x14b3ca261139a9e5d2cf135358811e46d11e6151a26c9)
(br 122
(k 6 8 0x48e924a67f5908d4c895608ed2f48d5c8ed235922fe2e48f5b192d73cd2c99a4e4ce2e51cada665755b51c9e6b13)
(k 7 10 0x1430abd34fb3708d6089919e8d2749b9827d5189924c4cc748d4ad6427533ab8b9274ed26aa6af687211398ba8e274ed2f6de486af132ae9f8fd4089fa8e4628c6793ae90da5a99e995e842a8c484f2135468d059519358988d1fa769347d90ad5921323d91e26481519b41d493318b53588eba4be8516d5351d3a86349851c74fd359e5729b))))
(br 77
(br 129
(k 7 10 0x24c81076a146d359269904deb6a33586d2d532bd079568bf126794688d908750a3aba593aa343aab54615a499e415ceaa314752c49cbeda6b5ab243a4da0b51e5475b0b5518b6c34f3473a8794983b4eab5102273373d9b4d6b9)
(br 137
(k 6 10 0x9d10a3c48d40af490a1ac9272b90bd3a8bd33c86cc6da33c46b24adae66b4b0852d4b91e2815e86d1925c932492d52621a51a42992e59e4e8b924286b24eb27)
(br 121
(k 6 8 0x2e4c917264c84a388a90b2fada8c5f92f2731749dd29d1212fe462165e48497ae44e91abf9fa4e932424bd7256893a654649dd2cf)
(k 7 10 0x254358f21e59ea30b516a5b10d428851b526bf938214826b1d54610d979e4134f3210759b9aea367a642966b21a4ca96933c88d5f83cad449a364210a6b2ba3f6424561a569d546c921a9f83a8752049a79126959089524e6d27228f0d939d455cd6855186b24c1e51f5b41e96b9))))
(br 157
(br 140
(k 7 12 0x5cd5c5cccc4c9835919e998ad28f39214a6c567e4d48acfeb2a313a35afc33dfa5666a0f2b9a876fa6c8433ece5f8cf8388525d4390a4ef317a2b4bd2746493a67a3546304cf2349d2f6b213a569ad7e0cf469ec92a9abd90c0c5399e324cf3e9214d5154686133c9d13a55dda5e91c9a87529c6095d165bcf68da388aa748aaf478bb50230451b24b9192319f49d3b45caf4d64e5031934545430cd55b13)
(k 7 11 0xbf10264ab4539725f835b255b3524e1825393a2959f358389d5f807b30cd4d6c933d5a712469092125e3b64303a190d9391521e81d0c3a54e3a59f3583843592751273db3d5a1b49198430cd490a4a93a757e8d24248d82485921e60efd))
(br 165
(br 70
(k 7 12 0x12714e1e527230539250f24e6a1254999f357993149467cd6470712a3c8a39b49d9194717a8189bd48ba4e4960e2547991838a7c8f24d3589ab43a8cf20e939a92989864bd43cab449afc33e6b07918f50c2ad0cf9ac1de68b0bdcd60e27261568a3a6b0745c3d5af27798f541ca315a792fe4617229d93352fc4d68e40bd4388f24d53930ab6267b)
(k 7 10 0x133274cf0fa5e93a5f95a5b0bf919ac4a8815e93a5697e2e4cf83883a0464ab443798569f4791264ea045199e5393a7b0a3648c97a8cf839ae273505ac750d9384a96b1d0a52d66ac916acf8391d24e9d5f8cf10e0db0335a1a9a8bf93b255a71))
(br 69
(k 7 13 0xc912aa4a42992f45a836c65324a95a24d7e71192608cf3c8f5115648fb192b5463052a24d7e8d27e464bf939213d5072fef64649abd4bfadbf48397e568bf0c2ad1479ac1c5697f5b4688d2b4bd15b3f51c4a97e0ea8d51d6e33030a309342a4f212563256935838cf41d470f52b507469fb3f1d327b5bcc49d5a3d4205ea5f95b35468c1264711f4ed246ad2f491ab617a569d493b5a363313)
(br 173
(k 7 13 0x2364693820691a36ce5920620547b39f6323255aa311a56ba426a61135bda4e9391afc389ea9a84d51af52529aab64e4cc8bc9ca3cd633131723f57a49d0d4d65e274995f8754d4ab94993c6443d0a93bf5461c449e6af50815e9824bd3349e2e9ac662617ead08551af433e3226a94a4f13569275f9c6066b)
(k 6 9 0x8d10a3896f4cc93468f54664f21046ded274cafca693a5693349c2b6673546c4c19e6d4c87533d6a4e95a243430cf40913a3c6499a4a91a6b070a330ab51b03)))))))
(br 96
(br 129
(br 95
(k 6 9 0x5b8d649d26851269513e4986b5764e154449326b8ca166d216ed06f938b12ae322ad6e49cb742dae9d08b6b899bec99aac9d9ace68d)
(br 151
(k 6 9 0x23afb24e13e867124a4966a5b4224931ad57353b843887accd60e8d073a397a25e7628c897d956b7)
(br 159
(k 6 8 0x49a16b523a498b544d64449358391d5343990f598ca54839254d46b8fa3ec7736d3632b1089469474ed6e586161472b839d36161f4df6710e1b51a4e97a3ed6632a3)
(k 7 11 0x4d451c9c93846a8d1344d1c44c2c3b53220e734e893a3347242ed0f646957358990e07d8c96d624648381b4e74d8cd1d2b6f095938a325521468499c4b72428d3b8d721cf10ed43a351255d4312a438d68d2de0e26a87135484872c4aa484b12568e274a1a269b9ae6d35dbe329f))))
(br 81
(br 133
(k 6 11 0x3fca27d0613e88fc9d3f39a3426aa4a1d6a0d23fd1f39adc47d0f769fe872b29a9fe76a3d1a890592544ba244b9f5fe21c90a6a7d8793925e7f1921e9f92e13a438fb0f47de264bd44e91abf)
(br 125
(k 6 7 0x1f4fd1fe246a3ccce7190a39d53b398ff23eb70ea274b18c9bcfb2725ea388d1f62a2bb237e8a6a24a6a54b90de7f9f6333f)
(br 121
(k 5 8 0x1f45fa7e8925e5fa340ead721e5e35d5b9fbf44ee5f1908b6b88b4de7e3793f27)
(br 137
(k 6 8 0xbf1130f0fa4e97b2721e1624b4e90f3e87d43d7b1913a2f52a232513eadc2de9aaea2a9a90f8c87b12a9d9cd7e8d)
(k 7 10 0x2547d10f7896a890f62247d1d4d61f4892ac9c4a84b09e4bced273e88f97f4b09fd86967523f3b39bf43a97a274289f5162545fa74289f676b70ea2644ca24da1062897f3b35d3a0bf9d9cd2a22d1f3fd3f3ec6422cea48493d24d60d67d8c91f23cff49d5b296d7448254f6127a4cecd67335d7e8d)))))
(br 75
(br 74
(k 6 12 0x52d35464fd242225fb271726b890adc8d1193191a939fa732e6764d527234fda5c8c24f491faa6cfe32fb21e918e6246513c4c97a84767e738c8f1235130b)
(k 7 12 0x4ccb53f41aefda58b53f64f491e73524e1f43f50750cfa6bd2e461faa187acbd0f47e4f4b3587f97a7d21435a344684f3ec66172111a7ea4e16a7d23444bf69624ced224bd1578c912ff85a1c3d616485fa0773493491919399c53a0ea4d2257ab1))
(br 135
(k 7 12 0x3f52a7b2426b0a1d2e424d49abd56229b434d498bf52a5b0fd234b73ea2ca684669b3b52d279088ca249514e2aeda7697a852aa2ae329d234274f613aabb699c22443c1ce22c67d0fa5e93a695b91a8b9ac4c255ea464f543921255ae1eab106f324fa950bd9c96a24d12870bd485324e931224c94ab5ccf0b)
(br 69
(k 7 12 0x5ba323251939a544696e7e8731f42f4fa39a546b21e332f2422c51283bfc5b8c23f5f60e634a74909349546afc3b8f36b8fb378f52f9212c49521dfe484951fab147827616d71214e9a434a3d7f2707751d3a498b75383a9faf5465623d45ba9c539cd2a0d29d24d7e3f44aa4f4724e7ea4de64648cac4bf7d88728a7ea54891621cd2a43c6443acef50d243afe173f)
(k 6 10 0x4bc5f2dc7dafc2d4b14291a9f23e55a168990e1f4fd5884fc8cff35a6451cf68593526a1b6ba418989f3fc2d4fd469572f3588523d62292fb16eab5fa741d46b8e885b248dae86f2ba9aa35fa95))))))
(br 90
(br 129
(br 77
(k 7 10 0x87192a32464e8dee90f251885d5d2751dd21e492ba6de8f090a4ee9a38794983a54bb6a34236ae93943b79ccd69f11e4386b51cde4c8750eb4710e4b9ac935c8a1947b69d455d4bb69ac9364cbc2353a24c9d3c84364e6b4c90d0db250e637dcc92899234879d9ad12bf)
(k 7 13 0x13e4eafc29512cf12e52d3f432423b50d94827d165e9292f33ca486b33e96484e9ab8c9aac1cad1d2ac91e21d259792f28d1367a243887321c28cd73b44afe6a8d25e8e92f25e938699e1ac93324ee4bc6f24a388aa8f1ae89b3d1223cc919e8756899a2445b3c9305314aa3ad9ad7f270892b51e146892b59e3a49d93c8735d7f0b))
(br 81
(br 77
(k 6 9 0x91923aba4e6b5fa6411b1f3587e9db21099268a5d04830d3ab2410b0d8f9da0e6a58ff4286f3fe4f0d3aae49a8ff23e1a19c6b0d636a647ea1a769ec39a357e89)
(br 68
(br 133
(k 5 9 0x8109d2b502468bf33eb73517e67d24a48ff33e6a5327298a6a55d3f2fe92ed)
(k 7 12 0xd71968725e7f8a78797e1cd1367a044084ea066a17f4919f358e8ff1ecbf33d133ee1a3fc33e474905fa64cf919ff0d10f3512f7f8b94797e494ad4359e8131c9c8a8ed9f915a492350c6795b899f7278683cdae6b2667304f359277987b1ce26cf9aa3448e5e33e2e0ed9dd250d8f8a4c7cbf999231f6918d78fd2c8512f919f6731967da5e7e102cb8781654b49435350cb5051e3cccb67a064efd))
(k 6 10 0x325433ec4683599f218e8c986c9c909215cbf43c86b275022e45511d5c9ac9d9390f3ec1cd325cc8dfa264c913f76ae6167713a408859347e9647ea4ed74cafc43885a1d02ad)))
(br 75
(k 7 12 0x17a46b5c9b091c9dae9913ba18777e93b46936c90fd49c9b868932ac8d9aae41adae0f332d3b7ea167d26d922644688d4c9ad732112741cad4c89b0d64dcbc49ce27eb2d9241c9b5c865c7c4cdf61c5972f21632cfb97a1e0aa7da168124ced8fd2d1287246a1a4e858e212742c870da9b9287d90e49dae8d1ae630a236a6e6abd448852428689b1563ce97079aa3572e9)
(br 135
(k 7 12 0x32c21513131139a89ca9655c4c49b2e1b2704d4d6409e487a5bf43a48952844a75ae43c2c438772b50746864932772249aab64e1e4877e899224ad85a2c86a42658469ac9ac4c5294e4e955495454c91e276870b14a40885a7532cb3b844dda4e8cf1926b46cd4fd838793a42ad43868a70e231aae6b130408f6558c69d2f66a7eb2c3f4ed2f50e74c2d1273)
(k 7 13 0x32ccf1ac4c93e19697a053a770f22f5d24e89f35a6c1be7e8f99e2ad0e35e2614cd774855c4c43bec4391ecb226cf97a241e4814e8fb136d744afc85856a34fd9793520f217f88d5f81d2fb3ba0e5697e8d20e35ccf3c90e5fbf45fa6c748f2449365689b5fc2e7e264379e4873a43b9ae2f81ad3656c4cdf2f0f22f4ad7490eff1364e9128f112cf0f2408d726d1226cd74cafe4e8b)))))
(br 81
(br 120
(br 129
(k 5 8 0x2c44693b5ba7c14b3b5b93723b278581ae775713b2717b374dafc49ca527767859192251acf)
(br 154
(k 7 10 0x50cc70f1364cc6ba4e6b4f93b136bd7f877879192ae9ba6c2b33b26e32a50fa464dab167c8c26ca567a2e93bcc3d49bab8bd938918bd8cd5c5ec9dfe59c464f3438788911936ac446502bd678a526d3317a4ec9d7f0b)
(k 7 11 0x91b3c8cc3cff127679238788d8fbd48fa465b95b93a33152160814e8b742d12bf8989f0b7a697aff119368815e8ed5295746b3e46276b707d2f64646a174b8f8bf33c4e8cf46c564f4919e2669dafccf8c8f51ea811eac923293b3d1a067919931f24e79afc9388fabb3d361928f07364c3c529369995b93afc234bd4091d52b3e1717)))
(br 147
(k 7 11 0x33c81216b708d29251278f617f3333e82a50951ae3248ca55f89bab70b2b61047d8cc8d9e992664e93314ca1cbccfa0833cfa9b224a25b5413c953505590fa33cdb558cac44286d4c5552895355632204b713e7b3cae43684d87726d2eaeca555504eac9)
(br 135
(k 6 10 0x2e4771925c97b5b2b65295b5ccec4a840bb4951de96732b699a8646533398a515b3ca32b12e43a90a464dac99d9aecb1295c8b90f2872feb39ccee4d48d12a79448b92b64ca34c92729a9e5eb0b)
(br 159
(k 7 12 0x29ccf13b8cc7c4d91d1123ac5eb62959ef3095a59961f5165b867a94b925867973555851912a8c8f31f9d8750ea7692a7b08d4663e33cf33b3984657b1f33d37230a79193b4bc1cd4f238c81d4e64dc8c5649b4094a64cee3efb1625848926cbf288894687326d9225c7a9366f0f6cf2fcf30b)
(k 7 11 0x5f8bf8ec2c26cd732485a257e67c5c4d88710264b5de67dcbc13b409b5722169da04ed1372328876a46994693b35d6d0ce7b3c8d726c52a1b3b64c7c1cd7e3ee5e273173ec8c84b9031744b2c2891a3c89097a673083da950a4645b1448d3249e2e4c92dcbd4bcee3f33)))))
(br 75
(k 6 9 0x4ed0b15acb2f44d8879aca76490b26d7a9524e4da164ec4e95a4ac2d6e4ec6326aa6c2c2ae4d4092a36a6d7ab12165592324e91cd499c757a24e87a7493af596e9)
(k 7 11 0xb13a5131d289adc9f9fecb2fc3a41a56eb1918e92fd133cccb938e92c4bf085a3d7f27369131d3270b75890774cfc3a60eff21693afe668b13642cab1ec26c77589d25b5b83c90244a6c4d6b649c9c9baae13649d5e4e6d0e62947393ccd7f0310b589d2899132c53522658bd57a16eb13a4276a1a967758cd5970f)))))))))
(br 116
(br 93
(br 133
(br 144
(k 7 11 0x611d44b8ff2bd2a0f230bfd323fc77125254f34f24aa4a86a79943ac649b40af403d2d4e22bcf29b0f238902bf928a3a7f4d2661868f258ca742a63b9c56a274991945fa7e87ad6861d485294a9038cfe9a9d26a10e61a6a5632ed)
(br 94
(k 7 12 0x28a9ac8c3cc94918b5195fe43c7fad5133111d7f87317e463fd351fe9ac744b933233cbc44fcbe4961e17ccf9a8731459f97ca6c3c51b3e4624a877fac454e328e91950e6a929713c44a96226731a9a0612a7332e7f1949453d3f2fc8e8a25c92a328723292b3d464c4b8c961e81)
(br 118
(k 6 8 0x40a661473f43e871d1519f881a48b1a68aa96b3f2665196b494cc8c998bf3fd3f51838afd3508738cfd6b310b19994332ca1c3c539964aa8e7f19)
(br 78
(k 7 10 0x3492a3ed3750e8b2312a5ac9c4a881518a3077b8c3e871d03dc3de22a495588acc7491a77452866586f51d5503191234566e12aa38c8b1444998bf0f34f51a064b0313b408e29183b97e712047992888bd4589e288ab419d023c8e2bf998790de6793b4957e815196b49)
(k 7 12 0x3c4889e33322278a8c0f34f2fd47490a39ba86888a921ea50c29578cfc163354fc81a7f378ca3a50e461e47f95e95111a2aaaa68af21e7f3720a205e222af1444f3499988310e9587893a1c4fc328f2ff33d0f370d27f85543a0c9551854a6a871e25fd256aad)))))
(br 105
(k 7 12 0x4bbb42668b2269a514b51db214c9bc4d890a6d332f14a485325aa7c53cce26e5ecf09e26d2e4395115190d2c56ccd5e15252933210a5459322b5372313256ccd9f0709f2d8a99096a12a52c84b5868b50df2f2bd5a29f2129f2324221d6b2f76c0c26495a3857a563a53c2d4614c8614ad0dda4ec12a7b9d89521e862bc8797bb61b0f)
(br 84
(br 118
(k 7 13 0x96d0c5b67f19242ff0878899f0725e2d62a4dc3796b4f90c0c4d86b9de1e7f828e929b37833a1e932549b2f8398f695051a884a8ee7b24e82589c41ae9326e82909d69a255410e2a510ab1051a9dfe50cbe819d8c727e878e6a70e66b8714d9bc28a5a4856a486325f4c883a3275232839368b13583a149b9498389b1dca237a059f23)
(br 86
(k 6 9 0x4488aa66873c85f26c81a66873ac4487a0635c1bd1287998a9a6646f12464cccf265ae26e419ed5e6113343ccf6b9154384590733578c7454a3a2b2310f9ca9e91cccbe81)
(br 78
(k 7 13 0x97bec465f73f19e102fb4dd439fc8c3b89b37c0c49dea0e2cf4460e4747dc6419652bee327aa0e5b9f8d72be073320ea19338cc3c1c4814db1c24c6f2aa8c8fc30d76a229b07222f59985569b431323a9e648d9f0709941d43919e6f51ea5965aa6c668f21)
(br 134
(k 7 11 0xff141276a69193ac84b1a383d99625546838996bbfea243d9f232420b9a89366f1724db3e462d4a3c865e0eeb92b68706fa3aa2af87bcc4d84da79fe5a8379fe97a1d8e4ec9dabcff0a1a9f4d2f883378aaa146157d1e4303)
(k 7 12 0x242992546b91643936b1067a6cb6255218789b639d453cf51324990e3ac1e668a95b45483a87339887fa1e8a99f610c78a923444cf4ed0f99d3c4395e8ac1d022c481106990be31d213aa1e93a39347d827a1e67c845198efba38fb09321d2a611d43fd1950e7e899989398e97a7e57a0441c9b113c62b1d)))))
(br 77
(br 145
(k 7 12 0x22a992c44c9724ac74242755457231d214c9625456b0d0789e4812f8794aab417d25408710be9da0692204aaaa2719085f4a892a0441d2740d24408e32167a74255624484b97c5149d2fa4a6f0becf40af44c89928a51ae5020de2fa7667a0463a42714e82933145a656a2545a9c44aa650aed)
(k 7 12 0x16b3b23b3f27f211120af40d6d4386a8a59551276422a3215acbc568895e8af4853a276a22d62b270a8a56328a88cd1c5ed44b2aa3452d65e24a2fa742fa927513a28cb55ed449f89da4a6b1593bec9092d26a27623259f87997ca193e5255b379d4519e63ce875193888a430715a4e9db4929f0d0bda8c946389d908bda88b5215db439784097c9549d212435110d38a4b150e290bb67703))
(br 140
(br 56
(k 7 11 0x30c844aac51d01d68f2128f513090f31caa31c85588428aa5b52c3443d0a4a90d21a48e42614c88552bb424699d057113b33cf657a0416ce657a567e4ccc7819234ecf333c2bde72513b3ce8f2d13b4fee6a199e3ce8f4d123b2923a6bb6429d)
(br 42
(k 7 10 0xa32b4a5083568a54ea241fe76cfd03b889d29aa2d457a224879274dea26186a6443e1a768b2c34ed5290f25ca728c32ca720d46755e96506a1eeda92cfcb697192c0d3a811da5682fa74ed40842bb444ab66a0854c97c1fe8751b2d7ab1)
(br 49
(k 7 9 0x12d10b0d05942bb43b487c350ab123a86887ac499a1e6176a544089922478902953c90d0de2fa1e57ccd0abd12340895204f22bc8313357a54c2ad069789621ccaf40891bc44aac424a53ccce657a067e1e43498476a06429d)
(k 7 11 0x5192abd2429d1e2ad15a5e8f14ea24428bd9885693f76a54a387310f3719727a8c34c2194ad1032ca741855a8ea544eaf5e23fc30d1c428ea30830a168f0d10abd073a386a2ab233fd4720a7435d4791bb642990750e6434ed43a54c2082751a53a51420e7ea31db3317a86c3d0ab1))))
(br 147
(br 56
(k 6 7 0x22463a1eb1454a4a431d1122427524263d46070d10220512485493b840c0c50d034913392c857e9d)
(k 7 12 0x162a327412e752c4895e8612d55a1ea92d25214eccc9181e48532a6430a5487a6625d6a895e8891e44a9855a2f4955243c8d24ac853b5104d2b439a75022756315112112ad20abd988bd2b49d017e8692d1eba5457a86a64c21351d43486ae486a9451af43ba5a4dd25829494de829d40863a1e97264a7ab6a31492f9493ba742f95d4d66e1d692ad03d6665f4b8874c88751af56255))
(br 154
(k 7 10 0x8a8792248197bcc4566e97bec5450a2f4ad3c9513c51222441a0e85588cf40c8c255da20e952825a94e895e8932555a2f4428f25f4ee5b330328af33e0e9342876a156207b2d3b52a4354a25c43a7c20f23a8c344fbb56a71)
(k 7 10 0x93205230eb112928184c9347590d1c99c745061e90883a07212b64ac8ea30d12179896877a6c86064450323b490798eb4796a3aa6c860e9d27e8689da9a43c860613b1ce436f31c2569a4ccfe464fca0c343bc861eed))))))))
(br 133
(br 105
(k 6 10 0x14acf15e484eb4743c5799e4dc90d1d393aa1e8d28e1525896b39a795e87bb42959e3a91976c7447a1e26a792959e09a9e46146b3d5ead)
(br 87
(br 103
(k 7 10 0xa9264a5152529514c9b42ca9909a418caa326d02bd27249531879314fc9ca7681232a5233357985957a54a05356ba343893778a428893743cf326ed71ea495364fe333940a7424e49d199ca75154089fa649aa34c2ad)
(k 7 11 0x28ef323a992d430ab4428c228d5a46445daf31475214cbb43c5110f392c84f21e6419b5490d73ce4b213889b8be465214767692d3ca2a664dc83495473940a7420a49531485e693468618e84e50298c5c2226d32c75dab90ff4c8c221e42d9498985021e4612328ebc4475e290bfc2fd198ea4a16992dc521a2a053abd))
(br 90
(k 6 11 0x6bbb4ad1e251cea7995b3f112788510e628d035cd1cea09db8a07277995a8f26288a424c48b40dae56bfc13ad745892a2546bf0bd91a4217a4d24c7517a899884cc864b0f)
(br 120
(k 7 10 0x568cf8eccc6d0898e9338ca630f0569e727459198194f52419e9b03272568bf4663a8b998224778ed0c286739f8bd32d1d99c661e9d17a568ad24693af49253c6591639cfc8cc0cda13a5ea0ca1c74ad9984eb2c48e862c49ca763298af61e9709d08558af51e2f481c64ad475fe29433ab40ce699984e5034993a757e55c4e88cd5d07391358c834cde4ef326f1d6791910252c5e1ea3)
(k 4 6 0x119286733fcad29ad71dab9)))))
(br 103
(br 105
(br 86
(k 6 8 0x89a462064ea32222348f2f9e43ca941854b4ed02102769ed321022268bbb4c27b46abc204da49d233c8be2a440c54ed2c6269b)
(k 7 13 0x61106f1214751024d0de486468d11748d3e879b4486471d26e26e464862644e1eed08bbb48990744d37473a84dc8c1d697078e9072771310f5b87aa426cca53d072688320f0f27c9b36a1ab11561b53213986947369d5362770f46ae44f88bbc5063d50727d0fae9072469f43d1a20c9f2b69dc3e1a20f158e842c749f073216764fc4c8e93f170a0cbeb689c3ddaa5))
(br 99
(k 6 9 0xa908156a6c2744ea36762a5562644ea2aad4dc4c93836c6491a353246430a352756890c6457c9d3a4ecaf54bcc4746d2348ea6d322349b56891a6d3a474468814455a113378ea1c89a6d52fb)
(br 87
(k 7 11 0x2a4ad20c5484ec64a99da04569358382053143ce7079da3493a326b13a274e24653526aed46876c3c4e9daad549ec7684d5da8aa055a9b26a8ea320f2429029b14a194869c5528b07145d2e5e11a2a48d3dcd62652d252264ec96d6e1aa90813c4a99dc661e52c3d9371315136892c555151d3e4ef3)
(k 6 11 0x2332312345e3333116659e7272330f1ae7989dc653187aa40d79a8bd236932779887c9c8d232731520a7494d51aa50da4090a4c93a5491ad71ae92a6e46a3))))
(br 118
(br 105
(k 7 11 0x11d132752b4398994dcbc294998e95b4f27c24275a3861214b50715aa6a90d1d3e2d55b1322615e1d69f4790a460754dd1c2d5323a8d6ad97c0c658ad29cbe31cb51435a5331d16aad9784cc7453d02ad5785aa9d3f17266054c865b434cd562669528f4344c5490d153215aa9e762bca1d749189c9168797c36b70f)
(k 7 12 0x9da0c752b43a88383947899cc4194f4bcff3aae47f835d1a65a5c5c952a3918a793ea38983aa2238aa61e13654c441ad3e7181ad4185024d51a4d90f548ad2e41b5729b0daa981abc4e6321cd39a188ccedfe23446ce49713ba784acee867310210d479d68e22a9c9535b0a94adbcae49a6e46090d0d1a5b8873fd524bd434d9d42be6e15f17a1a0c11b378a899d0e2e91ab606c7))
(br 138
(k 7 13 0x14a831d4ad35c6b8cb4e86b95b330b65fa7e35e669d458cb4b8cb2fd46f109aa24a9888892a5e227cf31164ba06d738ad48c9364bd260814da329d79abca395a4f8a9294b55390d043b2cda9f2b562d306d5889d57854bec46a1a2053a9b3a830aa413b8cabd3a81043aa4da4eac67213afb8e8a920440ac4264b52a65e93a4c1c4a7a053aaf7984da04408fb88a242aac55ac7)
(br 153
(br 78
(k 7 11 0x2b4d7111938d738ad42fe4e2fd6e3fcbf4195a464ff45e3a08ec64b765cfd178788d26487aad176bbc4485115496225c65aa43dc9d0223afb27293bd4d2c706317e71358107038ca4e819d88d15aa91c4f6af)
(k 7 13 0xa910f54b2c3fc8cc3d46bd1526b8972248d2f4a987ad454a5a46840cd430a357aaf2762434d28f2d3aa1e8eb4c32d5253c44c3cbf6390f698c722e91a0f3f2fc63bfc639526983d552c734ceb4716e8c8ab32d5269c3cd79690f28d7a28c28c973489a9550ec734d5ab1))
(k 6 11 0x146bd21e1b6064b9471910f28e76b710343e767daa44e8275e6568eb271c4b73487523c9915295226ab0a93abece6c71361ccab26e5e4fa1e43c9f3695ad3)))))))
(br 134
(br 88
(br 105
(br 103
(k 5 7 0x56c28d0252c3c5291940c7cad93e26d77230bb2b54a156add5d3f03)
(br 143
(k 7 10 0x48c51af44853e4852e16c9b3bceca59964d9560c741a549b10aa31564da5e76ed26e12acb13e4baecab1764ba6e8614a2ed734f13e730f21d5929ba58448894f9926d11210a3f204978ca0e76fd14b2972d4de2e0839cd6c9cd2c17cea55d0e8212e5220c309469f15a409fe76a5e76eb)
(k 7 10 0x9da474f2469dbfc27e2e83830c65237fbf4a1a0f0f12f638a7cbd231461175b63cedfe44c8ba7ca7ab69bbfdd71502fab28375a0e2dc41d0ec99784dd5cfd29e8bbad3e12b4f56c564b7a7a0eeb87ca48b8c92ee4648c5dc5d3e2ec9095a56c6d649773b7f883116ad2ec45d023e90e22c8736b265e14e8bd0d134841dc89a1c8c2ee861bc6323287adcbe1eed)))
(br 99
(br 84
(k 7 9 0xee43cf38ca1c20d0f3cd0e890977a8fb44c87449d4324bb23c93388799774944a947f8eb1ce8e43cf31f675a0d2e28ca54495143d261e63ce8e67beceb4799479a1e3ed92325da1cc398ce30a1d7644caabae3e1d41f6f5464d2831f623e76559ce8e95)
(br 54
(k 6 10 0x22c41a24951121bced4c875d6d1f4b8f33ad266321e19f19798359169525c93648a521d5a7121e48c937989325d9212acb1fe9cbae3e67bf44b87d498fb1f620e77194a8fb3ad1225d5ab7)
(k 7 11 0x38a544b895399d4176734a846451519267d3184792628c93419f4465415da55fa10f27196759774314a77143176fda0897286bb328a564d3c438bb4a8933e94b19116ad389841d6b721d122254a11e4b8732968e7112e6332881bccbb16f5d116519266b047bed6f473e867d6c5290e7111f4b98c4badd5a79)))
(br 93
(br 126
(k 7 13 0x38a949aa3e4a6829514f41d2e399232826f3fcc94d9d4504e24a8cf10e4f0872259f413fceaa914a20c713a8a327c933e8879ff511559d97b1f2a2bf4a9842869ba9e39a77518c8067b1a0e9f232de94cbc5f99f172862569e21c5f20eb70f17e9493b67c1e8210e955e84ca0f233adfe85)
(br 84
(k 6 11 0x40e8226d077f9c4950de2f92a17d2619f49255366504d106754480de838ca5e7309a9b35ccaa304f0c31f20eff439033fc3ac5c135471f37bac21d3205fadb2d2f0be43d0d0635c4aa1e0f0f)
(br 77
(k 5 7 0x19ef3a4994ff0de6786f7fa8c41d3e2e63e7f8beeb)
(br 56
(k 6 10 0xff50c3e9232870325ef3309071fe8342c64a185447a9690b1979c3c8ba1eb589727e0e43c3cd6b41c7a969844ed1747ed67989727e0e858c88fa1e870618f8969056f5d61e83a7c878618fa5e86eb)
(k 7 10 0x1064f9d443a54264a3358a3a38a3569e46585f4a8ff5c92715137cfd465bd3f75837d0ceb3ce1e8504a98476a16465bde693842c8c97bec8fa7e3092f47d3f42c642469f4bdf727518ada86cb3b4f38788115b5924c3e92a6123e76a148ba1e83cd5d663)))))
(br 84
(k 6 9 0xdac909764a1e65c7c56ccb87b3c1b49da9475a39ae21c438ea949bc4394756e76ff6486d1d443916f335d9f0308f3fc8cc7d067988cc7e1e1270f47dae51ca390794c3c0f3294492a49b5d6eeb)
(k 7 10 0x4ed2d4e63efd28e41cff9da2e465438793b272fd26ca3881224714f87118d07438fae415aff9da8e25494ae61eb70768ed5cc7c56e2e87cd4c61e61bceab94d93f044d1e269f3fca39478986d53c3d6e43d3521f231f64fa1eb732443e4643de6cf21e2159614c4ba731975c7dfaa3)))))
(br 84
(br 144
(br 103
(k 6 8 0x1231a713075a39470e25cd3d766bc0c9fa6e196d744ec218eabcde3240caf10ebb839071773744d36f3)
(br 118
(k 6 9 0xbb9d94f0f48d130ea34d038e83ac7c931d6a7879ae1fe81a1d76710bb4d90f2ed1a43c288c2a3aee3226c5d9059295)
(br 93
(k 7 13 0xa6a7679934498819d65f2bd321c4b95288329d1a1161fe5f418e6990e68d4a9848190315ef38c8eb7f9d40eb41758134b93b94e8d14e9921c43a56771f08d7590f7981ed0728dfe4ecff7590f799d63224c75147236b85f10632abc9da6eff81843e76eb40d230751ec87288e228cc283bfd2b5112f9da9611a651c44fd4f4ac8c4ab247e0d740d065399446ae43d926710ce2f95e46a568f29)
(k 6 9 0x65994950eb3aae45c9963acbe3ad6e3ae1e411d64b9033ae8e710879af4175c7c1925124664a8cca1452a5c851e1eeb1d707388cb1269dbae3ea7))))
(br 137
(k 7 11 0xc943c4a52634ceb43dda67ab4938b531ceb94d1c7689db4c34e76a32770f67a044a8af43d2612653d3caf09381cbe2a1270f1d63e40c6495ad329e8fbac56abc3b89792641448611d55b0f7682b65f031e63a95ac72b676c3d9f410af648772261e31ceb1d70f498eb3ccaf4be2a43d9f31)
(br 81
(br 152
(k 6 9 0x8128e5b9921862aa724645d23ba9279f9fe12a998783abecf31e7151932997aec55c4089b3acbde6cf)
(br 64
(k 7 12 0x6993b75c7c1a73b32c1d676eb8fa9c87a2e52ca7919418f89dd065eed24e48e7e9791f09b3294f2f27eff3a8ff1fe8fa9e761066f21c224aaa78787509a768eb3f3fc52e771f22a768ea4551f9dcbcad9db0fa0875c5ca5a072349c93a46accfc21ca79dc7c2e71d4ed357591d465e70f276ffa8aec6584d29c87bf64626cd722b2f43de61b4ad194b093606cf)
(k 7 11 0x1a675c7c25676ad972ed172a724621c8d11a41d3cde0deeb8f89911a464ab598788919420d372ac65febb196cf10f7690f5d8891d43abb63e29c29512cf11294aec41a1e6b976ed1da48ced679d65e3b49f9fe2549921e1ebb1d61eca521e771f24681b3c9f8bba78ed2ee1e132438eaeb8fd2c12a734c8cf2ed4a176b943cbcc341)))
(br 74
(k 7 10 0x31ceba38af43d5a711963ad8e611d65854f41e1e64a9c48d8e29da60c35175c7c7598e64830c66a21a6819b50f0c2c7a0bb43a8879da524fc4398f2f768ed5690f3ae8e52cc70e643a9638baea20e20e69915e9321cc30f25ec7a08c73ac2bc87a5c3e62bb)
(br 67
(br 165
(k 6 10 0x7121eb9192a71931547c6492f5a85ac5da675bb437879d05311da7197a3e4bd1f7e876c1c3aa529da831f758b909a44a9c8392f799c61ebb)
(br 151
(k 7 9 0x3b4cf0e2bb14e3b4a71167db3c76a2a32652bb38ad4819e633e765db1c0e2a764a2a3ed9e2d4c743d773117619e5d9135b879150819d916cf21e638715aaede622a7699e4a576b51378a99e5db1e0640ccf2edf741)
(k 6 8 0x8d5049da1e33cbb2945da36a2891763cc5a95b3b67a043fd299f85dc7c76993299d93747481a76ed277150bb9dc7e8240cf343c465e62b5d6bb0cf7997656b1c7694e3ed9e50cf35dad6a271)))
(k 7 10 0x16a75d445a9d74114175c7c579d615e711730f948eb8fa4c22e8f9bcaf7582e512389bc2b6f38ea0e7787aec18e879c5260e30f276c75d893294b531d0f2b45aa1e816791f0af2e652931723ba1e26d8ebb0af79a0687b3e832f))))))
(br 100
(br 93
(br 144
(k 6 9 0x75286610ff3aa6d190611d5a71f13215e819851a2d4fd3e87d0c2755c92726cd34aca42bb374696aed)
(k 7 11 0x2533f18e7e96b3b2547e9293b56b4b0ed8791949d436388b25c76a1d6b2f1f679a3e465da0e2b58a876c3c49536a317e51a344da544bddab5b0a0451a327e96a1d4ed0a32a96b2f5c92a10efd0faa5146b93089520e87a3e2d50f3c92b4b10f31cfd4c94a25c990973aa1d6a4acbce3410991330f31e5e31d7e0ea991068d0f38a9da5ca05460a1a1ce2468fb4d820a1da72f10246a8d6b31))
(br 118
(k 7 9 0x4cc6440a428d0a34863228721469845184dc853226f214692a484979c606c722621c818e7433888b86b9da04899c51a4850306957857cc53313206714dad44f94625c5a9171305798502a35688ba76a31c445e5e52e273126e97a529dc851a262511c52ad3)
(k 6 9 0x12e81ca515071286617987115a618984dc860652d038aabc103388c35b94838bce2ac70c24088b0e290a5ca35a8611fa710a38cc555e11a4aa5c3892b29455a6a7)))
(br 92
(br 93
(br 144
(k 7 12 0x4bd3b48c11a293658ccedd6276a53fda71f0ea3fc612067f9d64e3cc819e6610c21e765429d633470b53890a11a411e45050a1e67fdc4d75a9c48f8f2812684d9a6811e681a14b53a89907b504a70a39dbfe32850858ca94319fa21da69530d443084993f0349c4287b3ca349ba38711044a9864729)
(br 151
(k 6 10 0x14b29ca3bfc8fb4c7992a0618cd6e1e26c264ed2ac65464a5fa26aa1bb5291f74734d6b3109326cf256d4334e1e0799db632ac640ed3792e812a90a9b51821c9738d0c3b4829b34d6b41)
(k 7 13 0x2a9fb0f13b8cbfc91a4e53d5b51e1e7fcc449d3e8f891d4414f518ccedfe2b69889dc66a25587a0487a3e12afd34c2946f3b56a24e8fa1f714a4f27106334d6a10f14c769dcaab5518fd234d34a87b34cf281a892748c4ac1c4495e2560f0f98850cf2712462d4eb8383cbae3e9b34e834b)))
(k 7 11 0x4b88d75ad441ce24d4c2af0874290f468ead31fa6996ea310f40d6a0eb26d0a41089bad0a711d66157a4c5a94144ca094e4989390a5c3fd0226e821031953a8dd628c4099c56d4675a0c506270f0d61d68151a9da71f113486064ec9b09b91a07211ea4dc4d5e0a09e676a52ac9b20721121141adc3deb1369b3c4c48fd05195189789b89a043ae326157865a072f102224754da8c87a6a4dc4d6aed))
(br 93
(br 144
(br 56
(k 6 8 0x1fe2dd452904fd1d2a1ff513b50e28f19968f341c4a94b232469dbfc9dc7dfa6105335ea250ddab5)
(br 140
(k 6 11 0xa72550b470f242849c8795f5335a147932d44208fa9b8be0f24290506538ff47d474a9d4758b190646ed19651c43d0cac88d50ea337246a732cca4ed2313f4def6ff1d71f3b446d1d2a61)
(k 7 11 0x48c2be8e2074748e520afaec8d0f768a3a53039388710e851da2be4610e617fa56a28d0ea768a1aa2792683cea2949da412a276cc66e1964a3b5511ff2723e27c2899c5fa3883d45fe794aa6c9195147e9213b8fbfcf31514ac8c82fd)))
(br 56
(k 7 13 0x25a7e9849ba4e49cbe4548abfced9da1e07fced438fa6eeb31cfd23e93ad6a2870f287823f473cd45437581bea276a1d6a47dfb4b055358f246543878f310e610f3b2a52796391f4a4a0985fa08b37a6c7922a76a1d6b2f)
(br 64
(k 7 11 0x21c43cca3fd12a31f681afc919f66310e5f897bb448dda27c6f29cea7d1434194e895189543ceb076a1cca21ea73e92aa331c643c97e2fd2a254a19e5d626e92afc31a1c269bd469b23e54497a250e08787d6d1f22e3fd3b8fa475151891d452afd)
(br 152
(k 7 11 0x21e7e96a43cbc4a4ed3e912a3112bf0ed0674dd1d0a95107759fa87879a34c72d494bf65e2a2fd1da44ad57e1f4731ae751fa48e4e4d8eb419966f24e48ea24ee2aff04dd2e46ed519047590e48cff5197e3ae8648cff2fc5187363a1f2f8c851c8c638ff51bee4e54432ca5fa61)
(k 7 11 0x4dc9546491bf4919fb4b1f6a18898c9297ecbc4a9372557e21e55978adcbd2317e4a89591ca5fa3ec5fbfc9b8a32fd064a94b2fc7fa56c23fd128d24648d2a47d2344bf44ed474a89b94e659949551856cdc955fc66a261)))))
(br 99
(k 7 10 0x1845fa26ad2265fd1c44d2f48d4746bcc2b4f67e9368991375c7c75820c846112e2be067194a2a9317e17f238c8a3c8e6243d032632f3887fbac4da33230754764687d0c1945a9d6870390bb4819377d903116f397841c0c8cbcd464dcf327655c0e4226e26cf)
(k 7 12 0xa1c7d4e76c8453887a3f1976849e46cf7ea8c185263cceb8a86ba35197687e9ac8b23a569ae9b1164dc8422d1a7e8d74da8c22b3b8c845cbdfa4bca34dbcc4851a38c0d1367abc2fea22b64e44ceb8f9154a5262349b768f310f448e2fd056e527181c9d9eb5)))))))
(br 122
(br 88
(br 99
(br 86
(k 7 10 0x10f44c3485d91cf244c9aa0ccb22e978cf45e664730889a673522f492ac643c88f349022248f25c44ccba4a74c63255d52422627352ac9c4488f3c88f10237a2c891c81e48e44a3ccfabc2c3ec94c4d0b308cb24a8fd75275253a2252eb7)
(br 62
(k 6 12 0xc92ec99c3c4ce264192a399e224aa35dc644994632d3a1969317679a8c65a74ab2706f5d9e66494919335574ca326af0b10b878956487d98506b724e216f32ed2a43d964a427c7d06fd)
(k 7 12 0xe62a4ea950971e6322548f32e4e23c23cf2cb12e4a91e73858298ce1e6fb47d3c47b2d52650a49564e1e42aa24788e64ba0439a56162245264e5252e755b8659f685d5c858cb87a3e4f0fba38cb878935d9e6655493411ecb22e97a3e833a896c2c49a16f3141308eabb4abf45d8a98fa1e224449941cd7664a5616ed03caa66641842cf2bba484b9a4750ea830be41996812088ca0c811d43a9a52a9d)))
(br 93
(br 94
(k 7 10 0x4ce330f12e3cc7c7d9e650cf39389525c3f858cf27d37472169388597e7e2748967899c1d274f899b2d071064a8fb4387cd46b8519fa778f8319de1e25c9b264be0be9926d9e22443ca32a9f53f2310f47dd649df650d273f44498e66196339471928651c9cfd0ce51a6e466f)
(br 50
(k 7 10 0x47d47272922561e43d1f7593551c2c484f29b133378a34863e1be1ea923e4d50b2a66645d1f42dd627c9724c952a61e3d11942d27156929a832d472726d0bae9f44844d53eeb233338b88514690c649b9193f22eeb17f338590b26b192422152b4341e1eed)
(br 160
(k 6 10 0x99a87170c935d96a493347d0f4a8b9524ab2707d2553a26a61292555690f76c6412a9d3a89512128e4693d24fa48448d27a3d24f29b2ba2b699a14999f467a266a90899a7c93a2ebf43d2afd)
(br 182
(k 6 9 0x1290bf27d2b332472d125ae8429cca2a66691d52a26675a74ed54cfc444ed8ba5a42c4e95a76cfc3a8cf8586f17d53339183cab49d93d2476879568794e91733d0b35)
(k 7 11 0x12a99d15312169389f4a9533f0a1c666642e4a51467a8c8cccc249432d86f51cfe4628e4f49136a1a4e8c92a215fa76927464fd3ec8487a4648e322ba98b2c3b50e95858a39da1473f54c8c92a464b5239fc2e9225a4aaa483bf64247d43089659722872d4ac2c96a8aa188fa569b191fb211557da8648c4a9130ba78a7b2c99d0e1e1a47d2260f3508cccc3ebb6460774e9a47585d27324f)))))
(br 117
(br 84
(k 6 8 0x2dc6f25297a3f6d1ae8b91935e664665e94d5c444ea799330eb2947d92fd1198792f6b88ca5592ed)
(br 75
(k 6 9 0x10f3b44f9e6fd15d3a8b9428fd4089b42d2a05fa78fd5ca14959ab24a39478f9fa8589f2170f9aaf48394f858b94861eb7)
(k 7 11 0x16e612143090b1716e8cc3c3e8c94bdfa5eca49488bb25314a69e3246f9f931083a1cb61f0b042a0dfa76878a055d648f15ec7c87899a7dfa45d2f13e6bcce322329527635e53354848992d8594797d256e17c9b26a9f26aa49bd7a9d1ae2253e27d0f768539cc9f1f41053e6ba751f8c89f3241033b4f9931f7e92143c97c4c89bb56e1926ba1f3517b3127e87cb451cc99fc7e16c1)))
(br 96
(br 133
(k 6 11 0x35c9a834aa6929f93f3a93f7987d64a2c79879cfc92324d7999fa97192a3123a2891d14548aca5465438bf2d29e8fa334d9f876d154d8b925232a1a4b592464494621cbd45d9e6b0f)
(k 7 11 0xa49528cc8c2a4b791a5c11339916bd90c9c1345f48d5217d3a2dcfa1e7195ec3c2773f2f5462a4fd2f61e49e2624e730a941992a37dc7c43e763250f54829c659ac3e26ed0c9518a72f4898785509f35e929d0ea44a8e879aebd9387d0414fa1e6ba746ba1e27cd743caabd8c84d0fba39d426b24d714f0f075a3a1e6ba74ed5484a9cc48d213ad550f325fb33))
(br 120
(k 7 8 0x89997270ad45ccc496325e88cb2e6b0f216938c99984cd973587aa4568ad6490f18c9b5e848d7aad15ac91234d57b0f85a5c6484db5d9e2b50f5e8c923e4fa1ebd8986b99f2349c99c3d9619f572b4c923250d199ac3e16a3)
(k 6 10 0x4ccf321607545cde53ccd970f0973ab248f9233ed0b9f8b93ec49e66cb4f893b3de62e53b1235c97b5b0b929e5a2f4f30b0a7a0e165547599ab68cb2e1e17285055209d592a3))))))
(br 96
(br 118
(k 7 11 0x176a375c5c75c3c878a32fe77230855789f75889126359128587c4c43851c5c519931f485d6177490831d65a64a8e461d63ad550f07b2166ac989aa44861e3251f2430f25a97bae26b7176878a1c3c4d61e6512d4c532c9518af25b39132c9292bb5f89ab26270b0a7a8c5393e5dc864626aa34bc538995dc861e0839da8c4cc863e23d2f27c47a5e2144395689878612153f3528e54c8626d3)
(br 133
(br 78
(k 6 11 0x125524b39442870f9abc45d93317b35879e61ecf3acc64b39ae39cb43c5272ec4cce4f337a8c939d68f89998f4747c4c2bb279c9439688f31e4b051339c9ae20cf3518f36394920a79a4d76bf)
(br 68
(k 7 12 0x12a829b4fd1d6639764b5e625a752f4bb25af34a9393cd46534bd2872d82cfc1af2d7e9d64e5464e58f1f20a2ba96bacc71d663a1c3aa8d059ca3c0a38c9e2829b69a4c5fa2549cc157a1464d15943946829b65b0f)
(br 58
(k 7 10 0x1f4974b4aea5a6532448ca232836d75920db4d12e39af63211d23102649ce5a950ca24c8196896994c9518929446506daeb24918e72d4ad2ca684ad34fa2557a3251f10264abe5b131522062e47e7e54ca396f4d09328e6f2cd74db05)
(k 7 11 0x146bd17a81146499b4398da950c9478c95784ba5a818293f1030f3ccc95183d9024b3cc99a5ad725ac94a87d2144c896cfd493da55764b442d3478a642165af3415264d0fd4090a12d40a1c879e664a8c5fa4cda29c933e8a3246995e88121cbd102438f453e6af326a96b5c930fd439355eaed2a61))))
(br 143
(br 105
(k 5 6 0x9da0c9f14b969fa7512a2649590aec558ab20aa0af6a689)
(k 7 11 0x1f45650653ada9d1465d93abd0bd5d912121aec1489d053b270bd2562e446424bcac9933b7d890a631113a499932f081ac9933b758c91929743c45d2abb91bf418e953a8eba68754ed0f3ad4e53512184890c9899f6919d65a2643daec5190e499b49d8f643a244997644a541067351891cb52a14eeb439d5fa12d63a1f1305d9cc8244c143da553aa91538784493b3b2f54628c4e956c789844b1df6b7))
(br 153
(br 78
(k 7 13 0x1391d69f2ec4a9462ae270f1054f8bf5d90544e1e28d13176bf414ab2717e16455dd64b97d3e17f239c8a34143eafd7644e1e23cbf20a5fa8e3ee72879055d97c5fb5c8e127131134fa5e879ac9389dcbd0f9c86f5da8c27df62147d5dafcab190e62fe4e28cbfaa9ae87887a8c4f85f87a54bf5dbf48283a976879ed2aa9)
(k 7 12 0x254890812548922e979d65a20495087a8cfb409d4895ec6491a26224519d44a9464d96aa447a0e9791148d47484ea64855e266d4f93b2ae1ed3146908734f9ae4d5176489512e54a8e1efd152698d32a4ea21e51aa49a17f2734cfa4847d099909d443d0e8908745cc243d1248d113aa55fa1aca321c7d18469a0a8926a2be464d5237e90f69a557abb))
(k 5 7 0x12143c90c9c48ceb0ea3dc3d2a1d43d94e9d90aa44f9212561ed3)))))
(br 120
(br 78
(k 7 13 0x2eceb43c67977494944d61ecb0ad2ee161773b176bd91854ccceb8f919233358790b2ec459d6b721ebdb38d70f6bb24a2870b9ac3e969529e4d6521af354659e9384faec35e46cf8b93533c8ba6b33878255368cc5e3e19e8323ebb2b44648c9e66b0f85a8c21ea949e66758a4cb6170526a177330bb4aa662b64ea385afc9ca5249c4f97a116815fcce922169389f99afe2f13)
(br 68
(k 7 10 0x28cd312abb08d42d9e146cf69913638859a75d4b44aa3576a50a36b8d743cda35c10e53d463e37aeca6c3d1aa902567675852d6ceb2ae26c78f8a334c22287b389cc7e26c78583ae9682cfc51a0a31c9721d2b1f222a0c3d76ad)
(br 93
(k 7 10 0x7d12a8d11721ebaa4894a352aad14623e919351a47d292168ba1f3511a4d4c294c8d2abd12a147352551ac904ce2e50cd38f9bc5192b235e891af495464d312a2f68b0b3089189ba19a6516165994a642684cd0e21e52795690528c1cd2a2771f439464d4a51aa9)
(k 7 12 0x3ac6495275b1c32e1e4b95e2a4c963c2c22644dd6c957895638af47ca1a0e2b5973f54ca43aca312e4cc8fa3298c2d470f5e90b34d3219646c3c65b5d5206d235472334d130d325d2a1b44c55e8d51c2d92a717e13546106d33c89f10f578859970f51a057a1199188343e16a334d32cf))))
(br 84
(br 144
(k 7 11 0xfd47c3ad8e35c6bccd969d10f35cf3a591f43cf39d89d23efd75996a71d691a266b849a3e9529d1387bb44a8ea45d0747c87a0e919e74726879d1c8794557c1c998b929e771f23ea39233aa522bc57a0ca730cb51a524cb254658778391950e464f1232f92a7b19648e0e1bde6a74e93309599abc0c2a59dc7dfa53d430d31073ba7895a1c3c4fe920f69528e9e15e95a1c8ddabb)
(br 136
(br 118
(k 5 7 0x43a4694d544a8979d52945d461d685cfc297335dc5d0e8d)
(k 7 11 0xaaab4648f2106a3254db5d08332d495192afd1d6478aabf4ad9fa1e2dc4392a55626c78fa245590e2548741489b1e3e1ae64bf652930c98590b216d33ad1a43c7535c9521c3a90ec97ea9c3a8754392a21c439e5055690f2bc948fd43e96872da7ea5426a7e20ca78f88387a8c8ba1e8fc151abb18e4a90f0eb9791f89b1c43e96bb3c84cdd6891294cd1f279660a9d))
(br 152
(k 7 12 0x196a327e75a1e63a96950b3ab6c796903050cb47896a55059f8a30a2954161e14a4390651d2ac78fa24a48eb31c6598e614a8eb31c65a060a930eb5b99212a51c2eba19287b4ceb0c951df51a968a321694addfaa70c95388d3f41eca24488730cb448d5e8fa1f4b4a821e4d17d8ba9b514a51a6f06f29d1ac923e4d61e10653a34de61518a6a341bcd244ab60abb)
(br 64
(k 7 13 0x414a34b491a2efd2261eccb82a74b0972439234fc9f9d453a3c8ca5a5c55b4652d4491953c3d4645d274b60a17c96a3c4e8eaaf89c2c4389da240831d677717ea9d46828a33ae2e28c874142265b1363c7c6991748c8594f0f22e2e4a79d869ceee31f5190f25aa28419ab2626ed)
(k 6 8 0x29f354fc4ee7e97c644e8a7a8e1628d7727051a9dd625e832558f1f13aa58a73b50e2b4bb3b52a11a56c2ca711a37aec6492f8cbb54717)))))
(br 100
(br 93
(k 6 10 0xfd0b932e962643f4c285235462648d45d7f710857e8bf3e9db5d10e5187e9854a1851b350ed28a2295)
(br 118
(k 6 10 0x43d1721644d1711e87c2c8ba831f409132331725b0b47cc2a311987a2e11abf0c256ca740a8e461726122ebf85896a6a8189abc28902146ad44cc2d30a3308612768ba051a1a6859452ac7)
(k 7 10 0x172af44c698989b58e9515d3688d2544acfe222b4c21b4ad3f502a3093984ad9b430a27350f30f3adcfd7e3ce270b57879afd1311330a9493a558e9313245c87a7f0b0972a8b930c7d024cc2366b1313246a270b57843e770b0c24aca5a6a7)))
(br 92
(br 93
(k 6 8 0x3c8ed518ed1db414a9842144a9e50546c4434cc22fa6b0ea94aa2411e51a234952a294a1450d3b3291f4291f4a985fb21)
(br 105
(k 6 9 0x87888d24eb0b0da9084be771347d0b4192f44d2187a9c4c91a4bc3691b13428a5234bd11b4743cf22648d1e642cf)
(k 7 11 0x43d1f11f90a4c43e1623642a711a4abb41b4bd8f89f88987cb440af61623e8121f112223090215b40c2e1e4848179a9dfa25a4e4978c825e330f2aa04409066176a8c2151a7e842a8cf311b1352c7e9211031346bad4e18cfd0f68d10a51cf2898409e5e69b6783a90a3084b4da752265e986e252ea2814461611346c4428e4628e16216879ce26810eb8c84a90f51a268185985daaf)))
(br 144
(k 7 11 0x1e6cf2527687e936f32324dc4d9eaf079bf54e3f53a76bac49c4087ed96461b68e754a4a5a7615e8d10620af68e616789dc3ddad303ac9cd33e891c6437a4694b4c19495699857a1a7451a64a68624f47799bc3090a2565a51d291868b234684d0d26bc9c144b224c5ae66a3c8c83194e88ba4733246a1ca4195199dc7dfa4cd3b43d2334c525455764687d0ddabb)
(br 64
(k 6 9 0x42cad90f49de64b53185b3c1af1776882c2d7aeb0fd293274e9197680d75b91bf428c799192789a6d9e20a9d079a593fac9454ce26cf24e4fcc2bf85abc43c836790b246ed127369273cb3e92d3)
(k 7 11 0x29c7e9a6cf1d67ea748fa4e3f49d5291949e8e10a7ea547eafe46bb176196898da9d8c933246cf052a8cbf2562ebb7e92347da66101859efd3b5462327eb3ced1465e88bbb57f0b578a7292cf3b5a61da2f60a5f8754a45ea5b233b546552ba4a91934d0b76a141555d3e91a5e9fa769443f4ed5192742d175f8918caa35e849e2f233b442e7f474a9857731)))))))))
(br 140
(br 88
(br 86
(br 99
(k 7 12 0xf309d3b90e16d1f3b13a43aac264ee4391f0b13a4187943aec43a2c9293a308612750225c8744c519e65ba0d253684592f3b18cab21c8f10e47b3e6a106479a4874abec8293217c2fa2dd60c23c91536a2d4a1b4792e2a48bb9a9550ecb)
(k 7 11 0x13329b0343c97196a3115a793e29af10839ac55961b48322a5263ecb518309c4389b49512aa4add2eeb13621f474cd163ad2e27c41912a314a8b65b4c1c4694e86926a712a9353082aa1c30d0e6624c49a9497a6c998f19194381b5cb60f2871359792f7fa5dd620c438810ea551e69292b5c448449550ecb5193535c37a2e9ab2e1ebb))
(br 62
(br 93
(k 7 13 0x85a6a9094f8199c90bcc76d0c50e0626de65b25e798611549d13aeda1b1c4aa42fd1fa26b474cceb3f65e31de620c13e379d4ab4949546fb06f3899e494ee0ed75d95474c849d3f2fd0d0f498a196ceb4d8cf1dc409fe76a1d46d719e48d7e26aa49f6bf33e6647e4221c9da869f759634cc99c85fa0c2b91dc9d93599a7e1f07)
(k 7 14 0x8b19f0343c6b89f43e26eb0fd7d843d2f76a3eeb6ba8c3ccb74585fccc649ae85837d368e6d22aa396e068789fa934720cf335d4647cd71926ba1735535d61e664bad277eb04758eb97a1e679473250f83b4c89a165a5064ed0b6491542de623c4e68eb70a3d352ac913b8aa7293bcdf6c7))
(br 74
(br 118
(k 6 12 0x34c22e7fa3e6165b1ca918f471a69f12e34d0a54b2415229e6aeb83c3c2870b3092f10eff0c242a7d960614393c9f2fcfd43c43cff3092e4fbae0ebb)
(br 126
(k 6 9 0xe6c71feeb34c759a69f43c839f691a2e3acd325d3e32e1f330878f92f7d875cbcff48c5fccc388c23aa771f909232962ebb)
(br 94
(k 5 8 0x13513697055cca3ad1ce6c10de4fa1ed30854389b26687839f6bb)
(k 7 14 0xd3156eb1e687c2c6998f4710e9787598469ae5538b9030bb258972a4bb309730713efb9d81d5772f1d7178f96b55cf31a6638875db2c5d992879ce162a49b2e44ee0e31df673a38bf27e5fcec5fc5c2dd2e69a7c81b250f097758c77dc7c698b9649e687c2c13f03156d3838c131df74736cb432d075d8bb17dd62ed361825fccceb1f65f8eb8fa7c415f65fd1d0f0fb5faece69d))))
(br 50
(br 118
(k 6 11 0x45d02551b44546127255214f165a8c4d53e20c42b249f51b4c1b506c713227628d0e2dab2cbc9f43e2e5510e614091710f4b93e51cd40bf4365c850abb)
(br 94
(k 6 8 0x21ea321e24e81d1ce625daec10ff518a325c9ba393e87b4c679ae43d0e4850f4b8429fe874f93620d250872a8ff42b2d46bb)
(k 7 12 0x20632dd6a919e5c8eb65a8c819d66bb0467a3ea393e87992d310621c831e687a4d96c7242409521ae971d67d8c69f242992a58232da641d2f06133e0e3fd7265c8432e42a4bac5555b65c3d763cc79a3c2951e49b2d8e2046f3fc454f165a8c4cb044fa1ed30f343d96c70a5419e6878cb6baa4db2d)))
(br 92
(k 6 13 0xfd2669795654c8fa1e7fd565a6d23e768a511f4cd025510f99a144e44292e93b250f5563e43cfb999b5faa30c943cff40cda485fa2147551c51c3d7ad310a4842949769a42857e9dabb)
(br 68
(k 7 14 0x37a0d0f12e519a643cc7498fb32cde871a69b2064b98251b5c7590b9c90b40e8e798a325dae28cc13ac43de6c70fb3ad066593c2dde275a9c83b4ca38d331e16ffaa839b04d331e4b2d0732ec972a85399733196197559f9d4ad8bb4193f45d96a5548cb0cb9ca1e20c7da9c564e6cbaacfc37a471736bf420c9f43c6589725e8ba8dd6d71466998e34c41b1d975536bb4399ae304399ae855d89b32da6bd)
(br 78
(k 7 11 0x11787b2c35d9f03103a38fb4f8976bb044f89f1bdae2669f20ad75b91f1ae43cf34793f6f11ea945596eb21e32de6c708ad347f9963fe0f3b45c39916cf9a8418833b9434bcdf7320f47548aacecf30cb41e764bd9f653f43f68317408ff0eb97941a1b5c3ce4b072aa22c9e2668fd56827fb2e42bb)
(k 7 11 0x7db04bb34cc726a909f6eb1a632481484ff5d8b73fdd67512743d0360865a1d8e699372a72f42c7dc7dd627ca3bccd713ec918f251d621ecb3fd8e69d565a6d027ce66d608c913ecb698f324c97192a563864bac3267efb0e652b2d521925295233c4fb2d031704fa3e7fa1597215dbf435c649aea9759a6638a921576ed))))))))
(br 96
(br 138
(k 7 11 0x194498bf5d85fa0cbb21c4b946d7448d720a51aecca8d10389a0a266bb5f85fce4bb518899d481bcd056ba74439336baf44ccf335d0e49cd340cc72be2622caf0b66b9e7031494caec26a9d79b1d7e17e992f4751321fe99205f73923e9f93f7f8995faec5257ef30a4d36468987521e0679b5d467d)
(br 133
(k 7 10 0x1ae5c92a194955da345192abd1462be2629a7d5f90f3ccbb08d5d9e72d4752a61147578952ec82cfc3feae535059fa8df61479687fa669b21415ae750a31e6c70a3a6a0b3f7d86d43d13415ae2ec638f3475467d35d7e89176798379cd4623e264fe0a1324f3fd7e24b4d45cf31e6279f51341481afdae9d)
(br 143
(k 7 11 0x475590bda4a3a9d8bf1464aa04c98bbf50512a4fd464ed8e254a32fd7723176d3044cfc4b51d44d250e1fa75276424bd1d10264c5c7ea3b3b4a92f28c3a92f4993b216bbac0e6955d98e5049dd64acd34a68a6a26b2a312abf1123f4ea3f573059f89d9cc2897a9d1d64b9d44696e0a2552dd3a48c2aa0475a4eff2dceaa30734eafe92fb)
(br 93
(k 7 14 0x25e5789fbee8a87a5481c1448d35a2afc13b497d84c93579afcfa5c9aea3095579725e879cb43eaf44b606d73a87d206d74ec8427cea27d3a2349da743f642991aebd9790f1fb2f1fa5052f3a846d65130743843c3c565353f4c23f48d399729f0c24b4fd2f4eaaf0734fa5efb4a93f0fa5ccbc87b5d464be0a12a8d12a611fa1551a3ea242560a45dae24c81a428b9fa993ea757f33)
(k 7 12 0x9dc1c4d62627e0eeb04f992734a93f51bec3589f4a90528c5ea0a957d9050c64696e4fcec82beca396eab5f84ad1d0f14651d1d4abec4c93b264ab419033ee3abf3e86b4151d0d64aa7dd612f35badae9d)))))
(br 120
(br 95
(br 93
(k 6 10 0x206cf28c448ed454faa523a185da950206770745cb58d7033d268e7383b3e662168bccc10b9999e9e9bc0d469d0c23c86144a92184790c2ac9c52a45c8bbcd030c251c2d02ad)
(k 7 9 0x12a3e95b0b0ad89bb44c899678abbb5031daa50813e90b52ab512a30673cd12224ed3e8ed1e689528ed4a88994a43c2c44bb55ac715e02a9033babb3e0611d938812ad0b67c0c33d176ba2e6622f130fb0b16750d332674f1517995b3785c0d469d))
(k 7 14 0x276cf26e998569db499da6abb0ad5db5c56b2c4e896a2426b3315e4f8af4cd1e5a6113e9d09dcb4c24ed657610f27e6609e21dff3b75aedda1844fe3a2ec9ac3ce69d3b5969517a264bd398ad438ed19e1768d448eb76aa4678fa9d117408ed43996ad6ba8c40d174e8c78585691e2753e2f55f498a8d328caf45ddb13))
(br 84
(br 144
(k 7 11 0x1963ac2c75a16a70eacf040aecca2ed2a33cda2e465254eb2d14e6792d0af21cc2955d9728d196324d747d4e4bc839d42fa76254eb1f5d8458ead73cd9efd0775d90f2ed9e2ec49902cf6b8eb19ef31d6d707b2949e7f902bb0974149f556582ecd2cb4aa7413d76ed)
(br 64
(br 81
(k 6 12 0xcb6ba9cbb0fd6bb3c3cd1a47ca77e8cf1fabb6b87335c13b414ea73276a58f8d767bf596890829943690f4cccaa70cabb7e87576ae426ebb6b996ad)
(k 7 10 0x2ec7eb3c2ee3a33dfa6505f45caf5d99ead1fa3adda1d4ed0d3679b5121b4fd3b5722246790f5dcbd5a87079c5457c2c87b3e5a33c894e85f15f0b4544d90f43b3d5a2aeb934ceb10e67c3ddb130eb0658e95b391d72f1768f85dccd3f67bf5f63ac75c5cfd2b456a759705))
(br 152
(k 6 10 0xeb1d687c2c899472d115224cf898bb3acc7828bb33c895191f42ca6a5abb4aa3433e7efd1514552621d7621d9e17687448bb19f130d26ba8cc2ad)
(br 56
(br 130
(k 5 8 0x2b43ae3a33dfa56a244bd3375879b3dfa752d6978eb65a749788bbad9751)
(k 7 11 0x14e679b46bbb42ee2a2eccf76912ad1124e856badda0635790ebb3091d43d0b2ec972b59613a7eaec40e3b517da5435e3e4991d3f59e0eb43ea31d5d8971f7474e89d15e5d99e995684e9fa76d4c5db2cfb4a82edd71d0fb5399e6d3f4a4aa2a09a625dd6ed0ed225d67dab50f2f13a3ad0f76863a74eda390b10e9795f153b44492643b3d5b13))
(k 7 12 0xbb4ac7467bf482882b3dfa89147898a3ccceb2de0a4aa7451a264abb4758cf7e86d1dab9438a733c9f8a535d9efd3b546112ed8993509335caf8a9da0f6af67c4ca35687e95a4768ebb23b1f226ed4a875ab45ca1c4485399e658e91a768cb35d5aa315a42ca3aee9a45d038e8eb76a56a261)))))
(br 92
(br 93
(k 7 12 0x510fd42a0443e3a9693f769fa611352a902475753084ed172aa04617e843d025521e9f985daa307559502214b09842547a2550b518e8a3102891d4613e8814d51a272a8a04a8d25fa26a45d0f409549a87fa82634a985db2f0fa9891d23444bf5030507529495308613e91a4ed3313b4ccf342d4497a76a69334eeca14643a04a521495a8985fb21)
(k 7 12 0x1f48d90c7c79a0aa70d79790b82a241852aed0398c21546d4ba05fa8583267efb23eeb53813e87a04da1b4819c836a052e1024acbd3f4d4c2eb76a8c4e4d7759131e7211b55105ea062640caaa1642750eb899861611a40d2f36d44204da751859e113288abadf13409b410e99368a34091342ceb4a985daaf25a5e9fa828bd43c758583aa1eeb3f54e1d49b1e59ed3))
(br 100
(br 93
(k 6 9 0x3b4328fb7107d439465fa0421dda1d4ed3ec843e8909f4c226a871fabf38a9418535438815188118440a6a715f88524a9b9233cd4e6112530afe428d29aa895328dda95)
(k 7 11 0x9528c97a422fc368812fd1a17e7117e6156c555e42c46c54468fa6163a4c4c9026988aced0b29485a355ea7153579a66394612e7d90828cbf40a42af10e8992e51bac30a16c74689726a8988ba6b3308f85b1d7e44ccb519855a31c65a5c69a152aed))
(br 144
(br 118
(k 6 9 0xcb15e195d6d72468594748dfe0f697a869d04fa99467d13730995ae0a6bfc9e67a7421c9f30a54a693750e5a4299596bb)
(k 7 12 0x18e3ac2c35d5e34d96a70469c60635cf37eb3c6591f75879b2d8e216bf3ea744687d1957a4ec83ccdfa19432af41ae85329074abf6a21267f9af2d1267f955918ff6bbf4ea1966514aa390b7fa54919fe12aff5fa3421c24dd6d7328bf4abf4c23acff1e691a66a3abc57b3c759557fb2c49a8e9190b7fb5caa9237fafc246fd99a1624e71a39f53abb))
(br 64
(br 93
(br 95
(k 5 11 0x22a7d0c2ad13927e2e85a46ed0d724697a4e28e76a19f44b69e50e4f03b2851b5e2e17d5e9d)
(br 130
(k 6 10 0x54d030eba9c2c0a35163e7faf49da98d70de7321e2ecb0a72567e146a9cc56b8f8594fa5e954850fa9d978196a32f47dfafb)
(k 7 12 0x5ed94613f42f51d3f6a22b4fd30876abc9f10e6118e5ae7efbb3a541ac6716d5e4393f30887679332a6a4bf49f9333b69230aa6eb6b8ad274308872152b1d1d72d0874abb59606143ccceb2a64abf5f72f149a7a3e9f8ff1fb1f4fece3f53f9781d65532bb59627499bf432bb5aea3)))
(k 7 10 0x28e3e45d1f4e91325c4a8caa376bac4e8d720713679150a385a748ba7eed5fabc6788ea9c7fc2ca9a2627d46ed65b4c3e91540d1222c568ce79c2d3a22c9b22a254c30b768bf44c9507d17e0a5f85f2fe269d0f389b3df60e70b24c9d3b596c7))
(br 56
(k 7 11 0x8ba74308f38a93a1e72f2071367abc42c3695b4925e4bbb596d328e8785fa74ed33d5a24c9d13b0b33de6c72e23b69214a41d2654dff710deb29da3c93a13a6b7ed265e2741849d2ddc43ecaa4ed257e28e8e95b511fe8e8ff4695a7e87327e87769852abb)
(br 48
(k 7 10 0x5197e9f35c6ba244e8a38e863976ed9896418d965f85fa748d5d89d3b48d638ed69844d1aaf34c3f65e51aec51a2665b1cca44c40d5e294ff3b58ebf56dc43b55e3b5a624d0b196ed63840e8f1d081d45fe8d1fe528be57ab4fd12d8b92d9fbb57695)
(k 7 10 0x51d24fa3f52abb33c429055d8a32163a2ed7a524950aacf7ea2414e73518d75fa2682828cfb99afc2fee249cfb28e92bb33cfa9d226369964a86b99eaf34c9187ecbc4cdf705378fd28dfebb5e8eb42c42d5e69a9ccf1465fa0a4157a4aaec5d8da146bb4abb62e4547d99676a8c224ed638ed5dafc05f2d946bb5ec1453a1614685768ed5da567f31)))))))))))
(br 146
(br 131
(br 105
(k 7 11 0x3c92b1f09092b4743d1d75a9c4bd3278b3c3c92a25c25dfe951597fa22874d43095e3052f2199a964dc5792122238ad50f2f81aec2ee92818cb0eb4743cda1966d43cfa1d49b43c3e8ff43936bb5e867a9422e66ff0de67a6d5ab1)
(br 91
(k 6 8 0xd72670343c254ad43d0358a5c8a8792553aeb0d79984a963334ba1e4ed3f454649af338189522622c9d4aca5d6c1)
(br 154
(k 7 11 0x172af2d411b1375b044cd7e2acbd1d6898d75fca5829d15e25d6a2bd9278894bad82a7038a74bd60ac42fc81ae56a11a4dae55ecf2469d8b1a593f48d3b9496b05ca347179d2c878795ac8ea225215d46a56765ebac2bcf22bd0f4a97e90bce8e10eb52b49d8b19499e9d13b4a4bd4a97e908f118278ced292f4888c27898287bda344493e17a3d4a8f14e98e66bb)
(k 7 10 0x5fa9290ad445843b3e96af16a121499e572eb0bf408bf4be921fefb40ceb246a5bc47d9d6819852a324b990aec8192e25d035a91533d5e2525aa4c9d758eb0815f962f30812c65e91c0c8ea5e3072f4fdf6485e60ce57cbe0691d45769b))))
(br 107
(br 86
(k 7 10 0x27467ad48599eaf1d6818eb17f033885a8f282c2c9b40aec2bd26c90614555e49c9b102b74e90f40c51c8c81a469b24621d054090343d233cd0d76f105b8192e5192321e99c2c4ce163fd3653d2338c0d76b1)
(br 95
(k 7 10 0x2168b1824cabc2656acf04a9327d42e06b116e4d8c185885b0445936f14a8f12bc8a8b59ac5ba2e6649d9e2d6170338a746089d26d62525214c8b111a948f167a74819037fa64e23fc82c2d2308d21c816089199d624cc0d2abb)
(br 77
(k 5 7 0x408792d4e2bb15e5ab2447d3a40d235d99ef11463c490c2c7fc0d76b1)
(br 167
(k 7 11 0x4f92e33d32b50bb4c99260a3433cbb42d3225c9321ca3608bb28d627d0eb539032bd9e58899126c124258a5e1612e7d23576b90f3938c1468eb5b8b1858c1176b520a3ca7427576b1388b53ac46aed727705c932cf2ec60976b1938c12d4eb2ece22bca33044bd2a24e9ab0546bb468c12c41823052a58ccceb2d606909d61665)
(k 7 10 0x22b2709360adc4cc2c1fe23ec127c14792c53a711268599e25d76b905d9e5724a84c9462656acf10528e06bb0bb38a764e14ec1206759e29d5b91f20a3c8ca48572bb2424a8992f4f2af2743e90546890a5c990af3fd7a9532b061761)))))
(br 125
(br 96
(k 7 12 0x2c4fa771468198e4bdd68913381afc4e8328eea35d8649f423cfa655890509528cb1a39d49f23f1d146bb4488ea248e93e9d2c451aed7f2707d5188292a519d464ac4bb328639473947449d4623a7363c7c474e65d9621d4bb51bfd12324274ce264a35dd257f0b)
(br 88
(k 7 9 0x4bcff26e544bd97a6c79a5e7f97a8ac9d332161947fa24ad9391f4bc5693a5ecfd36a30bb324fa08f9388f859f4ca0bb2a9f4799b512324f35f8a322c8f11647a941946d3193b2bb0b193352aa1d5ac7)
(br 92
(k 6 9 0x24ca728c24ca733cca24e753cc9aa071d4484bc2d36b50790613ea8e4e1e51a1f48d08728e4e46d84ca2167d12a1c4f28d4483ca3536bb)
(k 7 12 0x2ec8717a2247137bac63976ff0cf6385a9513c9c5769b04397e811c692818f347c9d6392f40c2d45b82a5e1549b0c6bfa49054be068112a9797e715dc9c20471a48a292a38d25761c456a044095b13414950bb388751131d275034963c2c1029329d6a2558e0f28d2fc4d9113c8995f9f40ae715fa5576c9))))
(br 101
(br 105
(k 6 9 0x5d96a4a95ac907d539213c5769909925576b90ff30a220faad78a244c8612f46d4a8ab1494f932651dcfa10f27caa7d2f44fa1e6d4494b3c427c993c94645bfd5ab1)
(k 7 12 0x3ac5193af133c58844a749578aec20a892b63e2e59e15b1f4547995ab16395348458bfc2e4ada8a2af35d8952b47988ead443ab63e891054494956a746393a5255ab10895a93acf78c9c879054b911205469089541427692b10ee23e7fdbd2732a9f215d82b5030512a90bfc879fe1f4ca44843bfd5ab163c2c07387a24ad4e84aa75d611256ac58eb7))
(k 7 11 0x3697b0b135758cf81ad43ad4e85b0453927678610bd3ad3e1608d1b4bd3ac2ccf4dabc2d68e8794f11aa726a5ea25d681b4c60a4e24eb16384eabc8aa16c779847d47a1a4f49788891c48327cad0c960ac45b9922dd5a3265f2916f1533e06bf)))))
(br 92
(br 131
(br 93
(br 144
(k 7 9 0xb51e53529ad3286194951d5a60eb4334c9b2d132678d33a83a993439483c8d33096b2f16b49a8c7443e5a9a8494d6ca94852531a6d0c3ca92d33a90328e97bcd234d438a634da8a3412e34e5f4b50e3e94897126661348104c93d6a7112fa5841206669199464986a2fd)
(br 88
(k 5 8 0x21f3534c0f2eb4d8eb43e6a69cb445d023e8c2ed19296a6afd)
(k 7 12 0x9b2a2a1857b3e6a9326a40a5c578ee18d2e8d11746a9a4448d9a8752763abae5a47c8796b518ed2c8e89d9338bbf63e09f8bccdda2228d3b46991a54a6b3307325ce226cd32a335328a934d3533ad4185529ac3c40881a4a62fd97a1c6991f4a48ba46306536d53440983354683aa3e94949a896d0f8e89d8ea8fa525b2762a4d33accc468754dbad0f96896a8230aa5da09f0c367b0c5c8fd25fa95)))
(br 88
(k 5 10 0x2dca3b24bd0c6a48b6a9271a193643d6f2d064c5e6aed192fd14d2f4757584aa5c9b64a1ed3)
(br 118
(k 6 10 0x4dc756a60953030ae308931855e25b112074154a5439a0687a6a27c13cb74d53eeb43d8207b4ee929aa3436a6d5e1d4d743d5313)
(k 7 11 0xc1a59aefd43c4abac4ab4c2a5960fd65c852e304b58190357881db4fd4851375890a5c54897a53217ebae3e9304c97a468eb473cdd634d0e098c3e52eb89a9c4748e9ae4cd0f6d8193523ab684f5b66b035a9134ec469520e31d236a34b1e69b578ab097d46971d43da6cf))))
(br 125
(br 93
(k 7 12 0x548b593d3c4388751a4e0439d67ea385d8428c3ac9d11a38a38585a87551d263e16ceb1ea6c91a522c50520a5897c5196a81aba2d69275938492d4438dea3859f45b4f23cd2a47d2782888a4e4466a492da939d43792e4a89aad50f5197a345465e151a7a5ef333e6a1365b0875487560a8c3ead6931d25e49c30437c2c4dc454682c7cb29114485a8ce81a8cbe92fd)
(k 7 11 0x8e93f7991d8f92653a5c10e82c759f0308914e44c152e26acf81ad453ca71fa892167ea552e2276181b048992f44ca72c6522c454888a5e897ed263eeb0a6a3b4f60a7e49c4fbf45496e16ec1938812dd117ed243f496b06923cc759fc2d124d4fd304369e623aa94fcea895385bca51f09f3ccc99fbf562a3))
(br 137
(br 118
(k 6 9 0x32444adc98c2c97a1f3509e51a1e42c85d2535398504ea9f4d606b5027a0dd623d3525eb7819030ca46cd4b74f86187b0426a75d3d1a196160ea6d4dabc8195e759033aca49d68e0eeeb6ba1ea9)
(br 117
(k 7 9 0x4d4b70d344c7c1d51e5b84c66b0f0411b61eb7948a4d0ca491e51b4e3ea716e1b4bd4d842885449366f69ac42c43ac869a0eb4d0c951cb63e324b7090d3c9ba6a5a75478498c37d0abcb4bd4d9d55f0b)
(k 7 10 0x87ad4a48fa5ea8c194a9538a926d9e102a49d616af09c9be168f99e1128325e99a5a75a4b4c6095226b2942d4624c9b03dc9d3532936cf17a534ca4dc2d5ef316a57962234b52a451ec225a75aab4d9f03)))
(br 107
(br 143
(k 7 10 0x25c4ab2c8789790b82d25214bad42429785b0409f20512fd65a8c4b66642e422430b82882c2cb0ccc4692a3b88ed2d2f41513490ee264933fccb217eaec338ee499620ce51d2c225fb2f8b8b11024d254979467715242e5a1325597b2f7ea26922a50b14e25e6549bf642eb)
(k 6 9 0x15eed14633d5ef30ed5ab2c242ff9985892aed91aec2ec5dcd4a98b85e90546ca61eeb21e242fd3fd0f4b921121a5935a1c3dd621d052c425a7e9961e7fa55764143a8f679c855f0b))
(k 7 11 0x16a75a4c54b3c2052182899a77210c2957eaec5a859d3b40bf546ed0bba48812a4bd0fd5dc849a33c8e8857eaec325fa265a65dac4edb68d31fabb4a8aaa928112eeb1263b5463b52eb5090a52957eaec3ad264baa45892a4bb4ccb4f10f4a84fa54418ce1853eed51876a0a6743d6a10625d3efd7587ea0d0f6989520a7d10b2a60b1d1554b5494abf57689)))))
(br 86
(br 125
(br 152
(k 7 11 0x4bca32fd0519f3522a4d49758bac588b52552f12abf414b11d69788725443a0e0aa99f85aa1c519d6b19aaec64aa62a67e2169ac4d12043c7d3f82aa5762a50567821c8b6592b5d0653094d4dd3b54d3f36c2c254da25ebab710b48c3195642d0f27ba8cf89cd562c7)
(br 176
(k 6 9 0x8716cb53ac27479858bf938c20f30b26d02c7126c911d758cf4d8892ed4647ccf40e26216205118fa24931159f9418f9fe97aec819674ed1363b3d0ea9)
(k 7 10 0x2d4a089b21ea2bb082a269d93a1626ea2c718e226935ab2418f1f0debb18ecf4d90b47c94a669f84f0df418faec4458ecf43aa442d270c66792933cc3355d8972529998c43843cd4e32710e3786d328877fc2c24e94a26614788325e3e25c837fadd8eb1)))
(br 131
(br 152
(k 7 11 0x97226b525e44887255da26ac92dd6245425c8797843cd626ed5a84790f1554bac26b138a8c9768a967abc4be264a99e08975a5d62d310e5f8872fd6a50cd33087684b55f4334cc2952fde2061418eaaf034bad6a8754875cd49a98562bb)
(br 164
(k 7 11 0x5dd0c5d8af3ac9191a67aece35122a5d92f67b4c1e4873b88767857aec4db3c2bd9f1316a67a1d022ec4a936579d42bd771733c0f2eb4cd768788aa43ae2a5445dbb6462fc9d3b44396e225a71599823666bb152eb34e3ef11164b8b71155ba5dd648d1f25a3c8ff444cf9991175cd43c9d69b5d84d9e4979157fa2c48d364bd1f75a5da6b1)
(k 7 9 0x19eaf13576ad478aec768814457667aa4788f194a3e27475aa5da13669bc4438614455ea95da548196a11aed5784fd03a1a6a715dafc78881a22a9126f19489aad49aabc57aa5da09b579a616e06a967c4c4b89aa5dd60cf4dc5c879d7355d85d8ff4bcd5a6b1)))
(br 137
(br 120
(k 7 11 0x2242dc93949db030d3276668f9da2668b112a385c5c12d63c2d122dd1747d0b4ea2a76d8457485c5d1276cc41a6ab0b75fb5c14aa3222c75fc2c11ad75198e69c7d1213f3342d1f24e2be16bf1d6b74e88b28cd3286092a322e1669a04a9768b717e8b3ac4da16a3045afe165bb1c4f9164ab4d6349)
(k 7 11 0x939273ae9281ad44ea2a7699e0f23acc3614c616af13a67882a053185b1c8aa1676b4c22a30bcc94c0cb5498a32bc818719a902b576b244be2a8f845abc16d5e45bb50325e878878fbadaea908acd4b76594608b939c4b711547cab1bd97310393ae165ba4e2de2a4ee07496387909f44a8c1be6676a2da6b1))
(br 107
(k 7 11 0x32cb52a44169232de2971e265a8c8590b8291752454ccc1de2e45d05a4d0de2bb0b15d94621d522ec6491b5110ea942e2e2ec88a5c58a6c25d630b0ea2faa692eb21e42e3e78823512f1518cb19647c4ccbdd6ed33c759164bc2d6a1da0eb0585a645f9da85b255e42c919178592342d6aed23e8b8ed97bad0513543912204c2b112324681a8876c5e86f15d875c7d0b116bb17675a1c21d7667a8d5331)
(k 7 10 0x162c734c5d98e6990b2165bb1c4f946d3589530510b2a5761626d2d4318dea36987b16e69a86830b1a187985a1d8eff0c728e1625ca3938971124ed62a3698bb18e51c9c2d57612abb639470b43bc44392ea4897548b1112163493ca7c76a5da6eb)))))
(br 152
(br 74
(br 107
(br 93
(k 7 10 0xc10eb60d3487a1647d1741c9a9332f75d7448d0fa1a4e549213ad0f2fc99a1eff85cb4939621ff2d4d4c24d527147829ff0b60af448e861861617f0b21562ed25a225291fe755491f1ff3314944c2d82fd)
(k 7 12 0x93b04fd1faeb296458fd758cb22c87a3eeb5483ad1a7eb055e9314b519566585b9bc737589ab04a93f43f582eb3282de96c13f49697a7ebad12a70f3a584d4cac12dcc91935d28e4d96f2d2f5d6b10fd2422fdfb271ff3314f50c9ad2cca44c3d82214c907ea256ea921e1bc5e91a4fa790f44b05d62f482899204969fa753297ec157c2c11f75b254642d5eed))
(br 125
(k 6 9 0xf328c5495d2c592eb2167e8fd759273f45253f3a9930b39b044d92d3f4f34492d16e7ea0c85bccc958b1c859361834d5751a2c4613057a49c4d97f0b96897a3f5311fa9cb5fabb)
(br 131
(k 7 14 0x21efd3ac87b4c609162dcfd2a5d657a4c5493b22d823cd5e1fac121e79aa5d669a9c878fd609352dc8fbf49697a7ea5c5b9927eaa5d632ca3bad0f29a45e5ac969ac422ec97595eed16d4d8f39a9a6057c8c735492960d155d0918e6af54d351a26cd321f355e82366687aa428e759092187d0c4cdfe87b4e5a324f109f4291b333adda2464be3ea8c85fabb)
(k 6 10 0x5d8bb69a6442b247eaa449c76976d34c90f31c699fabb5892d3f5523b5934f12718f0b34e5a3ad7a42c4fb4dda54c5890f55415fa8921e31c63a2463ac457bb57f13))))
(br 62
(br 125
(k 7 12 0x44c4fe16a33a99ec722a12f4097b050a3a6d264e2fcc727ea3859537eaec9a98e49d352fd76c914e13c63c2d124fc8a9e6574f3859fa8927e7e96ea72167e91abb5195d24cbb5fb04759fa2dc9fbf441b054628c9982ad2547270771bd470b1d61bd4735252fd5d9490f347d745dcd4368551b69a1e6a3aec2cb7127798a35dbf58eb1)
(br 131
(k 7 11 0x7993b4d577151a713176bf07eb3d5e1233b51b433f5760fd97a42bb69a64578af34d4e48490a53355d846abc8ba6abb76b24878eb34d0e5fa263cceb3f5264d4b734cfd538bf08d57c4c3265e22626eb768fd17b3526a6989aa25fa871a67ec844c9fabf5db042dcfd459352dcfd7588b43cc96988789f75cd49b34c90bf576b1)
(k 6 9 0x938ed69a64c92c418e51c2c76b4d32214b564d8420abb859fa0994fa8c5e96b052c5a6890d34c8b742cd358842de6c72d48793ed344844ad43c49f3cd12a31e6325daaf112216f358b1d7f13)))
(br 107
(k 7 11 0x1d67ea8c5251a7eaec51976b114349c379ff0b9685dd2535469434d50b7683ae3e3b617497ead49396e858b116ea3a488b26aeb21e75c2cda28c51d6c9ad2ceb0eb43e869aaec4bc2d1a4cd0b7eb0443d0e21cb75196243c4d996a33acda3ad13176455d6a34683aaed0f2668fa8dfaa9135215624151332d6a43d0b1fb2f414b15d882c9cfd42c7e90f85a5c47dd69f10f859fa5ba9d82bd)
(br 125
(k 7 11 0xa90ff51aec608a35dd241833f51879c4d8f0b26a5a823ca339c2d8216f1f23f132fc79ac58e6d27e2ee923ad0521c21d76a3548a32ec28d76730a339c2d828d0e65a9357585890f333acb55daf42c4bf4152f9c85faacc12162ae3e9b24e31cb52a5054463e87aa9290c185c9de6293052c45290f5b0e6c11369a832c7d27a4cbd76fd)
(k 7 11 0xb742cd32a4699622aceb5496a6d0a32c5a6ed16a758733ada6bd20a55562fd0549a72f2acb53697a768469daa31e6c75fc4c2a6667e9e621c999fab14b858a2735878652d4c117a5a95247caabb582871524d5825e84d53ec176c4c5e9353f58254ac5d632c58bad0f69854ac425c75a1e5e5fa3443936bd25e9abf57707)))))
(br 131
(br 93
(k 7 10 0xa89da9b34c51e428d0971ce863acc60cebf4dac40e24fcce2e5147fcce462363ef113b4e88ea2e9d18e6a1d535468ff1cc7fa1da6c111a8e88d998439d53b8f911222eb76839a9c9091a88abe8ea91f647d521fe498ea9dc7d82fd)
(k 7 11 0x96c0cd324296bac60952578ff4b8a94e94d4b49d25a75a38af1d64ee6a4696e7eb053e304a91fa5488b5ba75af331e2305fa0737eb049d88ec44eaa9758b128e750eb60c75a71f08b3acb7788f14b95e3ad52ed))
(br 125
(k 7 14 0x1d616c723a13b1fa094747622a912d47dd62a45ba0cf363ac42a43297f6d49c88bf666127a3a3b4f2fe3e474bf1ce16c105f93a3a2470b49d4d474fd18258cb47e91da38752c65a5323a2a65a305fa65a786721d514d431e3e4b5ff0b49c979118fbf51217c9f0a37fc2c9388797d44549631f4d8fd544b111639b057ebb)
(k 7 11 0xbb274f10758eaa4518b169888aa63a2a4f13f5774f0da4e9524f875aa63a3f57689052e16c14b8cb519513c4fd266445fa8926c274fda8afd764b48e92d859fa5494688a245ea6dd6d71a6798c11d72f14675c7dae30460a244cd0b78a741cc8b6098eb114657bb57f13))))))))))))
(br 101
(br 99
(br 88
(br 68
(br 84
(k 6 9 0x96c7cfb0ab7ea5a2f6262f447ce6fd12239cb5f73108f1e6fb39879cb4fd52c643ccda5e94d11faea632d48ba4398aa4ed0b45e62295fa23d7af5)
(br 120
(k 7 12 0xaa11fae8eb35a44bb2d091a68a6a2b251d6a6c64a6c04d628caad4c34e4b5d8f95516e2deff4d23e9d8d389d75d26d24e6987f42cd320335bf9f40da8327e3242d272ba9fc7d2380bb43e848c9ca38f8912023ad5d899ac69a52939f43ae5a4ee2b1fbf88f8d637a452aad)
(br 93
(k 7 12 0x1f674a621d224e3fcdcf535a44bb2d115a49159a8f25a84ce033529227c939ad34aa42d351fcb71e451840d24ca3c956ba7d0875197e20c5b8c66f488633cab420c992329f318378f23d4a2912d4febd1264a906fd)
(br 57
(k 7 12 0xab0b598a32670f210e4928cda8315d3e8da5e8f5465fb0f11f1328bc9d3324e8fc2dda28298a048ba4f357e97a24c8ca8cdb011fa4fc9fc9d2624d02f314d3e97a22f01768951b48590ed31fcd61db1f2dcd30fa7f14347d3f8093f7ac2eba16a452548595d229f4bd0bf969b66291)
(br 138
(k 7 11 0x3b4f30653ec04a4a624d632ad2022f5e6b51d298a0226b3325b491da5a8fb47e92639387fa4679d245ed448095344e63353f87d3b441ab56e85a444b63e3fd391a6f39288baa63ce4e85cb4b598849cd332a7c69bcdd210e652d43296b2726a99a82d38084fbac51906809e63fd3e56a1e326d)
(br 39
(br 174
(k 6 10 0x654f87ac3cad40546550e93ed1f439233acca6d0ed4f9014989f9194a7923e498759ac93202768ed4994d8fc9cc650c29c8c833f83f98c935b8f5404558a25fcc61691)
(k 7 12 0xbd4b42b65a911d63acd6408ed2f662b51263ec48c8c8ccc4eb3189f3f8935b9b491a622a66d8cbf406b47d3e5260256a8caa2f53513e52d24f214b01126f35a81e53e7d05b2ae62873692d263330f21d34d329b48093342e6317202749f62d46d98cd47d9ea25aa6bee163d6028fd252327))
(k 6 8 0x568ad3f89f0d6ad8c9544f8a327cb61da8fcb519559b44f95a928bd7a86d2827dcd436d7602791e61268729602b5)))))))
(br 82
(br 86
(k 6 10 0x1bc770519a7173cd029f01c9b479a047f9f6869e6322273b5b95313799a1a89c5c7b8ae2fcec4fbcda68b1274891f3ecf21e4e287)
(br 122
(k 6 9 0xa91438ba4e49ca999a7c28e7628c938584ec644e9c4a999c3c26aa0a74fd93c041dd224cd16498308f27143aec328e23f6024fc8723e1609d47c2c4e9c447aa666f3)
(k 7 12 0x872623f6027d13e5d9e69523e7d83cd264fb4c959289321c8f8688723e026502ed6a7d98887bcc3ce169592822e770f24497a92bb152f38688988f28d34939278992785a1c85a4e97bce027706d3f45a9f662176255e70b92879a561a49c859943b4fd43933479267180afc4087736843de6931528f328f310d87a4c4e9524cde68f0738086d798611e576873887ec3cf31e6a91fa54aed2b19)))
(br 117
(br 86
(k 6 10 0x3ca44950794c9230c71f48aec2467f4653217d3a18d22830c68706317d2221ad3464c244d197893143443533198aa2c9ca2e9190d27689cc62a50cf50d713106fb99830d0d191068893b25b4e3e9f)
(k 7 11 0x4792d7da3f4f13e2dcd3488aa8d3ae984a94b4914acc4919234791b48d270d0a94553e11e86c55e620d7623c436a2931264786d3b50e23c832fa7cca184f1276a927678a7cf3143438fd4ece6bb4ac64548f12ba789fc3eadc4997aa948876c5d131e254ccd3e23254ccde64cc21c7d4fc5d76f5))
(br 138
(br 86
(k 7 11 0x50505369c4869352dcdb374f8551274f9b53211f44e8282d253a7d0e24c91347d3a1061be26799477f1139a93251cc4da870ca2ce7dc043fc34a9a27319a88b1dc559fc36a1e4e25b250db31858a6a0d6e91)
(br 62
(k 7 12 0x12734c6994985c94939a6e90d343c0434e1a42e622dcd3749315cd2f5d92f26285cfde634c4393b27809dc38849c04bb22e9ba449f74a623a4bb1d298bcc194aaaec064e0a282ba5310a3015b849c04106629f69d3c8689f748bb938f30f3a4c9616bf)
(k 7 11 0x869d4438789dcbf489b44785f3b9069d13a10d3fafc3693a77488d43b49d5d9e63ce32808f34661a7112624c435e680a3ce61330d2026d4385454d574a6d264e1746d3b66a54ba45ce4e5ccfe2e73754c352265)))
(br 145
(br 62
(k 7 12 0x8f24c5da4ea310b3c6c63a67242e1e7989328e0228c5f5d9dc3ccf19290f7484f9448fd75279893503290d1e4f927273c60209e8327c6f1467717d774f2ba1da9f93885d744fc9eaa3a48589f2896b319c8fd7986320c31cec31a2c748fd49d3e4c97d76bf05ba0d224e8d349d1649d3347d3e2865ba173923e8598422e03270d392bc4daad)
(k 7 11 0x22c45cec405164aaf474a0286883569013ba64a688f768a31fc932ec938fe54854a0d77732fe1a0febf09d809da7729a49c9aaed3976995d217e8b16e83106459b52a27278a4ea322c1fcb741837cc50d4597d5a91))
(br 152
(br 54
(k 7 12 0x3fd1144c48bb424cfa4ac2c97a16898ab24e4f010a1a76f742e4a4bd0f89849c044992b0b93e14388731a6ab099adca6914a89120a93a7c8f8ab3cc9127e4e533e90f09380c9cef4f0a94189327ce221c799cd2b1912224e9f388911fa4ce4e9f3e89f244f34aafc3e9224b49a9a6858f6ba12251c2d192de7222c8593531afc42d0e5b2ae4ead)
(k 6 8 0x152f53aa7c20dfe2edda991ea9107a97e614f93349c77216bf17656d0b4ce4ef5489f41f64e4ccc24c8859a69aa4e3d17640cb522ad))
(k 7 11 0x3ee032720224de72524a868f7749278088dc352524ee924a93c04cb7312547c79c9e0222c8174d3c1ee7d3ce4a868f32449f748fb42d2780afc4a89f4041031f9c9e2834390120ce7190b77ba3e28e16464c226b5b1fd0b47e4e4cc93c051910643c7de2ad)))))))
(br 84
(br 116
(br 138
(k 5 9 0x11d1124caec4b89947926f314f32814d3e8924cda1618ea24ba0eef386a4427c933691d2e93a9b)
(k 7 11 0x1e7273d92746d124341fc895ea6e460f5489ec275065f11d2f4e62fa2666bb1315d9534fd1d2a74d44832aec9689dd74978ea252215191aec4c4da23a86c8d767529a4ed238ea248ea469d4dc7c3fc779d89ba1a6612a7304096e6d308773aa44a1a6e7e1032d4d51d26a1544da065a8ecfc504513c6ba4b51d2ad35121367522451926479513b8914492d7a8754d9b662f7))
(br 122
(br 123
(k 7 11 0x20c25a9399a268b9bc4194649883117a1a6cbf3f26615b294867e7f037ab66286cbc4c499a5e8ba76eb418534c26d2f5228f0a1a0c40a8c4b4da939f89524c8f52839cbd2d448750f6950da8f12da1a4c788a245d3b96a26630f)
(k 7 9 0x934851120a88bec909213d905499844bd0620c889ee660f7112dcc22748da26869d5272921e29546434bd46d313ae423ac4acc60abb08292b4d20b313f82768951d0c4aa0b3187894a5b670dea39f849913448c34d1461b4bd82cc51f0b))
(br 134
(k 7 11 0x7989b56c4c4b9d68f889bce2a9312252875a64a515132a449b9084be2a91295461ec9f9fe8fbac498f6a8a952abb05ba44933892a20c8f242294c35d14a8a8eb90dccca2630f14a39a873f22675cdc12d227f8912548f52cec3696350c4789151ced4b2f3b87f4845d9549ccc5362629b06f1ed76106b73fa455af7)
(br 140
(k 7 11 0x1cca8a6c4f88f7989926d5b1523a8790f8f9393ce2a93098a7cf32b6262b5461fe87a8c7995b138593b2ac8e95b2f0813984ed02fd52a8e3e8911515b1f979158989745454cfb99bae0a1d73314a27dd71f90a74529d68f8bd14a75a7642454ad82915294ad1264f8fd52a254616eeb1ec7ea952abb)
(br 86
(k 7 13 0x28c9f2167ba2a9b13e2528aa6cff311065187ba0c0537bad56e7f1129728d220f688a472954426627152ec9d1153fd23789234c50228c953dd05889d5361fc953dd130fe4b93e611363d93e3dc953ac45d71f0bb3ddd6216b72ed1328c1bd463fbdd22fb)
(k 7 10 0x10b3dc859ee1fd76fb1361d4894887b294eb2232346d055d9232943a87314d129115625ceb118ec7c27c969571f3683994b1f7e824d064ed11559554b5f66d13b54e3efd7b87bd3426cb4558f3479364faf62610f89bdc2252287c7c3689a14f29a443fe3e9b3a83aa1f1f44cb45d94f26c446aa898fbf52b31))))))
(br 76
(br 86
(br 118
(k 6 8 0x2932f0c2952460c317989170e349a1afc2065e42d235fc04439ee5f92b1f0618c8309ec8fbac4397e63a1830afe470d)
(br 123
(k 5 6 0x1027f9fc7da270b28689a6c1fe52cc5161fd36d3)
(br 93
(k 6 11 0x2167f8638fd4d27063bfbec25e3e8683fdd66310252bcd0f2f07f7594a9508ad4dfe16a3097ceb40c14286a098c7d449312f90d216613ecde7f8ff2323097d279194abf)
(k 7 10 0xda5ac9c6125c43bc42ae2621e326982457f233fcff152263ed198a88ca4e81998eb48c46506ff8fa743c52a8291f898ab27440a467f5fc2c246a1d34da49e1a28679c9c7dccc99c7c9987f79cbd0e13723296261f7192669fc2c91c9d7f01))))
(br 93
(br 140
(k 6 10 0x1052548728691a6c404aa4d84da0c86c54973292a21c6944a8c408f219428d02892563a0c23c9c430a55da1847186a947582868731a05123a47589352c84e29d)
(br 77
(k 6 9 0x2a69197a28c913ecc48e97a1e4f1244fb252629f85f0bea5a18a391c047f9daa18ed8d82faf42fa922d642ed91ba48d92f45e862fc79919430ea17cf323938a548d470d)
(k 7 11 0x2fc2a8bd5aa245a97e0a2c8dd29d4b448dd2ed11b48d2fb9c34e34307929876c050d1dae9388a54a880954950ed74897dce1a713285ac052f2544e9012aa8c2a8408e25b4e83faf56ae94487d3fced28693126a50c62f8ff235fc9c0dea3254bf25a899886524298afc950ca5aa264a28c43d3f5199451a2498a465553199876a1c5f9fafe030b)))
(br 90
(k 7 10 0x10f23a879e725129455267b84d8933ba45db0d21a4e890c9dda34c43527278791579ba4319a63b4933281fe4f0d097a9a4eed38821e7f0b0c63f86549c9d7e0935fc9c749cc8a97a103273ee3a76a1d1224c8aa1a48dda710c6498e944ce67f14a3990f0b1313993143b4cee287272173f4544851e3b5d224c7f86890bb6a63bc8c44c5fc8e1a3a4bf76cc53701)
(k 7 11 0x13e859f41267d85a4444a6c8c9224644e92549c2de613a8f28c930ed9cc2c9b0a37693a49c9e02a522a20d3a1849d232449367f4faf4748fa869194350113643cee5fcc4da17e6d44886a3e731f52e1124ebcc698952247d98a1af709336a3a49c9b868714ec054a13b5f92b311064fc648fa362fc48c7e770d07d8f87d196425fc044ce2e26e3622a919dba5daab))))
(br 72
(br 86
(br 93
(k 7 13 0xf6bd0f72948c833cc1a56e4088b528592471f2869385da8c34f623e7da24eb0fb449d7430ff3ee6a831f6f343d647f9d621c7f798bd20449de66b4c4418863192735d0e023ac9b0eb31d0c31ade3e2dc79a86972961b2f08726cb74190d42de6f714a24f3350c91a76f33d83f89892e16f343afc25d7a2250e21c43c2d4aa3)
(br 63
(k 7 13 0x23e44e02768eb194c35d0f79886144811fa69e66669bdcf63b41ebddd739226448f7270879891f1e6bf1333ce7ef73d9d6222870f6378c6b71ee4ccd38fa26ab44bc4768878f90d3ed0110f1fac901246758bd3490f1f97a5c3ccbd246999e72547c919e70d979ee0f7231019acccf35f8bd2dc99aae2715)
(br 78
(k 6 10 0xb71f67691316f2380a3e85d743ed2344e0223e5f8beab8593644d6f392465b95618d0e3dc9c49d0b438fb47d5644d6f15)
(br 68
(k 7 13 0x44556f123e972de999ee4b9313ec28df68998e2b3507da3e534385f94689c7d5621c26b0144cd629a8acccbf44e3eab388ab31c9c21d5614ca323e874bc2c379e22ac6f4bb4c85a3e4cd1f97a260de8b0f1999ec78a0deeb7)
(k 7 9 0x1564ba541dd4aa303b8dea3858528f64c4de8b2ada60de8b20d6ef71a60c2d39c9e244d0b8a92f14669a870d12e25c40a95471f7687892e504979a9c42ace222d3343c9c3d92ed3156295464bc2e026b)))))
(br 90
(br 116
(k 6 11 0x4548912d53692869d48aa62a186317e46bb24c20931afbb44360276912113352dc9b8aaac8a8ea4569a96901869232433376a5ca487b93843a24a49ed764cc5bd262a9d)
(br 134
(k 5 7 0x971772724e7d06b528874852e651761db214b9dcbf1ee226ab1ecfe455261d475a4d769b)
(k 7 13 0x2ae26bd09b899ee5f9f48a9763de6e2fe1690875a267b9dc7ba6cbf4853a1359ba167d1498a87b5da742dd561ec5d98d3a4baf5132509b9aa1622435912a52429b0f329f3350d2390a5e3a4d54905f1c44498c6b9a92f2fd218ec9c2dd121dc715292f91aec0d67d9a913a4c553a2472f24625ccb217689d24a9b0358ff214b9367d05fcc5362dd564ba257b01)))
(br 94
(br 68
(k 6 8 0x1ee4965e6326c59d133f91f69a7c969018a9251eef5287010a3310c6fb9aaac7a9f614e3e3d5019790b47c98abb0126280c562644cf5495eeb7)
(k 7 11 0x136145465fc2c51aec3a9ee8a8f3250bb3dd0b7d85dc8c973ae3e1eceb0f64bc2cf70611ad2ebb9283abc45b936bb98a5428c9b7b84b89528cf728a6d770d29e0a2a33b90b5f8bf274bb4d92129eab24e6989785a8c27d76454973fa6cfb0126628cb78587b12f2fd5651cc43f8979473535a5e021d7393c5ee26c6f0514a880a667d909ef3510f46e427badd76f5))
(br 82
(k 7 10 0x3b4274ed808ed3dc938690124ced275ea710718f9132f8769c50b2171f27a244bd123b51d3d4891da958589d1217abb50d38aec92a1a4750d809014b449cbb7aa74e21769509d47513251554953a27f278ec04574da968969c53af585afc3b89d2ecab3888fbb4bb4a8929e47694439aad12b7)
(k 7 10 0x9385ce49193e49c9d1512726c80afe7e18c7693d121369ac04e98aaac74a02226720f7013a64e25e8922695113449134dc0489bd4a21373f0f6184c6891d31555adc919d621df61d6792fc75a5418cb73ca264a2dc7726c34a5e8913638afe020f6449e438936bf7485b9213a4f73f2427bbadeabb)))))
(br 116
(br 90
(k 6 9 0x97115434ea5da6c3b97e454bb4da7410e498f7272ed3a247012ed36790928b78ac0443aed3a2f4405e61f4bd5dcd52e262ed3c44d64e274bd3b6a70126a2e2634e9315eaed3689)
(k 7 11 0x17609b4baec91a4a9a85dc8d370151a041848724e1fcb730c7c43c053e4da244f89b2250218501136815e84da5c80a22891334b8f38a9c5561013b97e8105b1e4c68924212e8740c643494d14da0d0cfa7111222217d024bc7e8645636276812f6469b5d87a912486323c9a41ea9749941414449e4c67d09f92f1fa1a260f30191a6d6e9d))
(br 120
(k 7 11 0x7b25ceb17644e023d4f72628caec9189b34d2f0151a0421e0247c21e0297176809437b85dd0d7e406269b44ad4a191f4048f9d48f9ee7e11f3aa6e4614385bd4938f397a47012b276a7e91c7d2e47c0ea9b8fbb5d60ed4f9f4988ed75a1c3f9317b8eb5d9231ee89cc6021e5da9b4091317c2fca393840a8e1625e2ae2741205a67d0889113fea66b11588c7ce228cc64cc37902f3223133fa1d12ad)
(br 90
(k 7 11 0x9d0814e9ac18d3af722b132264b9cc3988b8b935474fd798f744d56a52467b893c8d7e456269b102769332672f267153f6a64c5553cc25f2536a3b433ec85cce7e227314ccacc9c8ecbe92455132624793189c9c85a267715689bee6a87)
(br 94
(k 5 7 0xb797aac1f62634cff43a7c54d238f84553189c9cda9b1193488c98d0e24689c7c4bd0d369d)
(br 86
(k 6 9 0x5b9a6898972acd3519f4a51273691350d271b4c63cd133fa1c294d6898a55190e13f53686878f82aa94535259fa6a877dc649a87d11f23f27a08de7fa1cda79)
(k 7 10 0x26c4f885bfd0e5045110e5fc649287d9acbd02bb1361f4fb9a8bf76aac3ca669183cd0dee29a512ae26b70512ad6e3b49a927a4bf4f214449dfa4cddabf1277e8fb50e3abb2a8b70d65924e8a977491565f845945761c4939468a9765135cd4798a25fa053aa5))))))))))
(br 84
(br 134
(br 123
(br 86
(k 7 10 0x1a43f92e49d2f8a99e9b3ac679d681096379261366d23eeb33d0223e7f43cb51358ba3eeb38d44206761a4750ea815a85f64cc49693f16e979492f49e2a2d66247c40c5d290eb4090f47d271fd26650f6538f3498f33fad6a291)
(br 122
(k 6 9 0xa896327262649393251e1fca39fcec1fd13758bb9f93164ca4588eb5d93164c5c1b4b10d3ab9473164cbc2fb31262a1c867626a98ced438b93b24298d0e5f0f)
(br 77
(k 7 10 0x11597d042c4931be62b512e41d54409514a44886f409d5721d4409b440995633916a16a9729451b3e764fca333dd71d25e47cff4be2a2866f5282e4df1f758a33ad9ebb0759f89d8ea6d2945aa5e5e0ff3b0fe9093745cbd9ef3)
(br 59
(br 176
(k 7 11 0x11d4a44a56b271225acbc97879d7c839f8eb2945ea4677790bb308949763aad66243d274bcbd14e8aa523a94344d26b548d349f959204ff176a59d929a1c848e9227f94a20497a4c4bd06a55d9c4244f64b84d1854ac9)
(br 185
(k 7 11 0x204a59d8b91c6522d4910bb5a9c64f510a517715938cf94ac49ba523cc7fac63ce2a9197d0425ebb09348bce8224cbb1fe49aa23fc93a6c3d6b31162559262d66243d433cc9d9e66124d2e4bd131773b226f3528810febd27e932edd721141036cbe82918a92e25f414854a28d0f244a6ad662c9)
(k 6 10 0x8ebac90a3aff2b658d5b79929a5a761267fa1c3c50d3b9090f14b87ad4c998c4c3a9768e88f3fc4b9fd23272c6a993756de6242a525c5acc6872f)))
(k 7 12 0x5b926eb2ca9c5b8b72625f16e7b0ba974884bad4b7759c44b9d69511e4188323c8b27e933887e9eccf2943d92641bac7594b21326ba294cf13b8ea42eb408518eb4ede6b54b83f85f97a4c9712e950e62f9fe50d3b4dd1775a0c498c267897a44cf106a522eeb58a3ee665)))))
(br 103
(k 7 10 0x2c42a3212c61ef303fcbdf6126b9077979cc9ba5e4be429b79aec2ee46798650815da6d461168d97679a6d62fd1314d830d044de829aa04ca13e4da055a07f9bd06264fc5867e9b9dc9b835ea3239fa6c9d9e691c664223c4f9163cd1f191235d9236b9e61fcbb23691b5cf332a6d62eb)
(br 93
(br 138
(k 7 10 0x2949b35c7f0feeb0f3282794d9415acbce903aa6c4da14324ea4c94a8328a8c1d6830a9a46753ccfe9b3284c9ccf306f45ad44f8feeb38ac49d9e68384f8ee4ecf33fd25621dc47c9fad9ae97994ad519d291)
(br 148
(k 7 10 0x4bc9091f1e70f4a9ec58946878b12e451a6c5f3f87b2e43fa6d2a3d5af230939fa5e1373f07326d9249cbde6254d79183f9c46527e87a552f9dc1c4c926244932e8419944f936499c5622763acfc9d8eb1f2e70f5189b0e21c6c2553c92aeb)
(br 143
(k 6 11 0x14d09b5a89b518b10b128c954dd452226d197ec8c4a93641a768b932a51414be4613eb99dc1c5684fcee4248d3b4a883185624745ed04379263fcc74d45c584ad3fa33230fe4fced46eb)
(br 127
(k 6 9 0x1fe772114b2712a29a913f93f6bac32324e16b5b0ca8e9fc9527ed791a6c52e423ec90ae42e64248a5647071f69394d9b853cdcb9cfe4612aeb053a04ca4a88342c8453a8e7719)
(k 7 13 0x1eceb26a79a470709b918a38ba4e838589471775a7c799231e7073f85112341d2a48ccab13a41fde721489463cd075a88ea4279c1ca5c5c5889b162ae994ad3f94d243616b8b11563213d2b2375cfc45c2449520cf6838d328c8352cedea07fa5a8673090a44ef3b7992312341ac49883bbcd239f8912668620e77212762b5611de460ef234ee869513b8ea4690a8dd70f)))))
(br 88
(k 7 10 0x21e69c1c27c9b24cca10f478fe652086ba1f352dce2eb10f34ceb838d75a993311a63ccd31368393179883a7daeeb3886ba8d1b1364993ed31264d9fe20cf326ed74789aa729dc6d3eeb32c54528a58d89327c419ae4fa8dd649ca31226bbad361a66154e0f1f)
(k 7 12 0x1132462552193a2615af344e1e7b1a7071fa87a5e21e775192350e429724289913a087520f0f3c93f4dd13254795b96aeb131758973ac75c1e420e290bacba34ceb4a88ba4687a5c5abad46a721e4b9a6255d625c409368c95aeb51841c4a9467569bfc4a642fd0755694d1133ad05295cbad271f1462456a15aa344dd60b5505d7133a430922a3538d72b4f344ce91ae64882a315a898ad51bacff15)))))
(br 116
(br 94
(br 103
(k 6 9 0x78c750f10f3b94e47bcc26b3344aec4092eb935ca29463dc8da46f1b683faecd713f3fa42f31a891aec93bcd1f44cca9b)
(br 123
(k 6 8 0xb91e69b22450cee4751221e8ea5d724d9217acfc23cf513a3aa6cf62870f136750ee4dbcd2e16f4126a37ac5134d)
(k 7 11 0x23c479aeb109fc3cf3399aea70534654e6b9721632725ca34d8d744c7c479123cd362628f26c8925dae075988b70ee9729e7e7323a9b78c2c2a3211064fd467f4d8fb42c22d6b5324e87d0c87a0c45ccc418837a931242814dc8cbe47c91bd4f64fc3cce70f23e25b534d56298ad44c48f9357dcfce66bccd12bb)))
(br 78
(k 6 8 0x26c35d561e67f4dcfc2168f9cd33143449eaf79fadc0ee83878d71028908340c64f526cb63d54d0bf230ee38a94464ee4db3e42bb)
(br 142
(k 6 9 0x408c23abdc2263e34c575133f85a2a1339fd3c897badc2be1be9f334494f8a88a9c44894699a259e245112668fd045551250cee1dc8926d9ef10cf78c667e216194f66798642bb)
(br 150
(br 138
(k 5 7 0x1f6bb26253d62f3065a796e194bb29ef32ea444fd497983de72b1162f336a6c2c5e6d7)
(k 7 13 0xf3244d71aeb722e9fac453e46878459234c97c7b16e88902899faec2c244937239fa2f1f24e43cf38b875037ac62e8922e97a69179887b143878b7488ea972244a95625d721475b16e5892e9512eab48d3ca1a6c5ba725d94387bd439936f39fbdc8b8771969e12279d3d19399ae47cf74d89143d72126651f687a46771226ba6a8912779a468fa6d76cf))
(k 7 10 0x30bd4897ba2ab722aaf88327e766789f1126ba8c8a99e9b8b8f79fac426ca71d489242935a844c7d15122245e228a420ea9125e7f0b122448f17abdd6e106f710f49de21464dc9d1f7bcfc35c9120d464f8f74dc5d634d)))))
(br 122
(br 123
(br 152
(k 6 8 0x93b254d09dc3e164ee42294c98bcb42c6aa20c6f5da1efd12743d29648f1252c94b67e2667b204519bc53b262ead)
(br 159
(k 7 11 0x1294849991722f11484b35509e2b4bb242932f852a8c93878ad1769b10f56a4c3692145c87cb54aa33785ea041d45f49ab4fe1d4489923a9265f22e968bd90c3d2e48420c8e2fcbc2f52d4846d2f8ff275bd0c5692e28c24d2297122569927f93856ca622fb)
(k 6 8 0xa191396c5c0befb1f7279a95526b438bd6c2a29124e87bc424e3f52ac66a1bc489635550c879928f8bd349489aa675521e64a3e2e4cc912ec9d861274bda1c3e42eb)))
(br 133
(k 7 11 0x82cc482adc23d0f58c8c78946192fd43d62112b11468f12e518d32eca391d3c988bd518bd58c3ece23e273514335c2954731878a32c51f171f609b569fc9712d278febbb3852d9d461765f0be7f2aa5ecc45dbed633f)
(br 148
(k 7 12 0x242d3090d3e464860e82aec970b12a92e4d0bb4a832aecc951883aee422871b4c562fd08f35c9f75844dd69f2463c5d6d75b848e429f97c90a0a9f5da743c94689a2e1e4a28f2f19fab42c458c8dae177210bb35d12b13c9212de0a274a70a391aede2bd)
(br 153
(k 7 10 0x13f2626bc5c43e0a2b50f5191e7d9aebd2328b917a8a22789051234d5af2121ef15ea743f90f27e7f4a8a551931223178284d14a1953efd1224d5236baf45393e9d90aec6b8bb2f94a3c5210de2fcc49a17c3ece29f12a22eeb0be4fc8d06d71d68f4e8514ecab4fcaa88147c5c17ca723c839d671aac85317e840a473113efb037c8d764fb5c799aea72468f10f2ecd71966a98a257ab1)
(k 5 6 0x28d054d5171d64d61e0f74322ed790a743d86545dd641512bd)))))
(br 140
(br 144
(k 7 11 0x30c2c8f9aecf2c41c498a0e67a05760815292abb308a541ccf216ff58cb45d896a9b1f23cd758972bd13347cff588eb1236bbfd761ec53a665363eeb4aa7453e469d89f3ccbb19423de65da545dae46785d93a67a062ed7999430cf82ccc4aadc5899220c51994955dcee3efd)
(br 139
(k 6 9 0x11f3f4ad5dbac274bb26651b3dd72f19f130d33ac4d9d6bb37931262bb176cf176eb40c1411ea58785ea060a13e47a75d623c4a8a5a18a54151f3347dfab1)
(br 159
(k 7 11 0x9723e47dd6ad0eb56aec3ad5a17abb2b43199e7ea2502a320e91885d36860e62f9559d99efd98812b719dbf47ea9aeb8f92323f41535ae1fb431fa3f54d75c7c9694114a9f325fafb0bd8db5eb2b11ae8e8d725afb67896bec24c7319e8b4e9628ea5ad799899b5e2b2f)
(k 7 10 0x16f051133a93a19f0544a0456bc46b851aec8fa7ccab1266a6a2a1fca72ec56b3d468983fd1331131448bb67a060a176fd11f7ea6cd725aa6995635304eaede221667a045ebc5462eca09e2891417da743acbe87916cf1ae35de298c565e079ab62a0f640ab59eeb898d73ac318fb67cb43eccf7592a9d1f66b88f3ecd732af56335))))
(br 86
(br 107
(k 6 10 0x9723f612660a7238fd242ed36498934b849cc479c5533458973ccbc5d84487f75aecc625c8b798bb23eeb49a5433d15759e24a48aa533f7d87545e3ea3146789174d51f03f99f319ac55d713)
(br 125
(k 6 10 0x9128a8abac252911eeeb11324deecfaa864a8d2f22b131d624d9ef798cd43ad2a2eceb97891276b93ad4622a53d2722d3b96aaa9114649ae5ef3f)
(br 143
(k 7 10 0x9728c4d8fe489d65198c78a7c2047f4d8975191328cf748d4c252b72764c9453aa6c4994eeb4a8449069f0ca3c9927f51849a671d16196ca42dd0651cedef3f176445a60d348a5c445a69b09125cdea37b8a70c6516269f0f64450691911325a69728dd717)
(k 7 12 0x33d2919f4904a56ebb489294dd544cc9a99278ca52b310eb1337599f17b08a2a6aeb42cf71eecf03fb3d2315a493342c45cf675bdc3ae22126f748b3eaa0fef72172313e7bbae8619f1714669c2c9abdc2d66b290de324b59ac566313))))
(br 92
(br 143
(br 131
(k 5 6 0xa0d343acb4699772f09f5d8fd49c848e9764852695)
(br 77
(k 6 8 0x1d47b98c9f54c24c75b3d224f8a53accf5dc844b99e698829bc675d8892edd623c89a866f7bc5c4aa4251921254a37593b0de2fd0def3f)
(k 7 10 0xab14aa30a35da7c75a9a4b4fd9fa4c0f27367921498811067f24dee9712e0bf3f4986f27d7627c8f24c3991d38a5d9e12ef706b9cd2ecf13ebb29a4b51d3f67e9332d3c3dd224f89f35ea64cc206774b17669a67050814b8914788f55bdc9cbae2e3f425361445fa951d62cf617ea8cad8b74a9562672d0ab24d228794d4ed06fdb0bde7e89)))
(k 7 10 0xfd40c84a309585976679dc216fd4b52a51a2409ba68892629b5ebad9e262a52dc5baf452a621269143d9f2d7bc4c54c972469f67851c2ca786f1fd1228d3ebb05d97c5ed465e89b3e6a2ec85a8c67d2c5dcbc9da522ec88a0c88d3e5af79fbec1d72f9f8d79086b94a49cbc4b6626ba5494a6224daf215d87d9af1b13f0f25e4c4d790aed9f07))
(br 74
(br 152
(k 7 10 0x3250b136f70fe45e3e87a82828449d755414d75b875ac4488eef764d3442cf7294d75b88fc1d622954f21e8926cfb11744b5c7d8751eca535c7399c1d772d21e42c44c7c47ca641bdd2242d336b882c857626caacfc3ce7efb2528fc1d62fd)
(k 6 10 0xf73cc75b5c2a23fd5576223336bc1c7b92d58835e46839d64f3fc449d6839fd76fb06d4da0e529d65352d488eb6b8a72a23a85d48e768da0a7f5d8d71af0705324e8d98d2220e7f6bcfd6f1f))
(k 7 11 0x1627baaa788b1a69b47da0e8fa1649d07589ee41489bde2f2d20e6b94617679c9dee2668fa52d71f6223558fac4aa9298fbde7efd2822d6261f6758fb7e8eb6bd0499cb437853bacff9c8ab8784d5d8ff09b23c9b356bad56213f1322e1bcffa99cc0bb535d9a689a6e0abd))))))))
(br 94
(br 105
(br 88
(br 79
(k 6 11 0x12a1b55a44cc44c62a4564a22e146a9d6c289fe474d133368ff15809f40fa2fd4dfe2621b55a4d9f62a26c3eab646254a4ab5d6244999fb5349d131f07d26cad91a2a2b5d70d)
(br 77
(k 7 12 0x17c80893c04f73bbfc116ad9788ac36b6809134bdee46c4066286c8d766f23292a0222b2515d91c04fa177671fe3ae5e4067679a262ee468b246455017f91583d4e6207a5da440ef153ead61a7f05c947238b8bb246a62ec80d4cff1f)
(k 6 9 0x6f12d4484b839fc4490e224de9907f21d120963e9fc8783a5420e449fd22ab11543c8a9d70d0ef313e90f27287c8ceb5c87f10a770ee1f4871de626d02169a6f21e9f1580823ef1489b498bad5aa3)))
(br 68
(k 7 9 0x10e9f1e65dad412ead988f5495ee43c3ad2ead8fae49696a8390f27c37d2dea4b5138584aa4e9f0954fd4c2553f178f83f91e6b25c47e5aad7ba445593e2ad6a26c48aac1feba98a7c262ab9aad6262b454d354785bd363eab26a8aad5ef01)
(br 92
(k 6 9 0xad262ab246a323e972ce7a92f8691d24430ab63e0919c90d42a8c86a3e970813aa6dd6f7083a45564c9133dc7f4d847cff212fa5bbdd2e1d4611fc478fe989b40de6ba79238fa5d4701)
(br 76
(k 6 9 0xa32b43c55b1524a7a89756bdc56856bdc871363ea8cfe22ab5091a2a6fa79157fa8cd70103d9bc48a5d5a22a809f53ebb)
(k 7 11 0x1193d4758a4c54faad03dcfe9b5683fbd4f70fe1ea7f9891f4bc05468107b23e974a8a37a95a47c4bc942149b7589b1dd2f0d1d64bbd40df294b8f13f886a5cc2ad7b84d9214f9f42627b25d3e95094c8c918fb214fbd42527b25d2a16f0725e5e2dc86a3e977bab5762ac9f1564f9465913644d3e44cf71ad561b48f93e97519f444e8229b5378ab60291)))))
(br 93
(br 72
(br 86
(br 60
(k 6 11 0x5f43c6f1f68733c4585f33cc7271e649448d33b3bd50d9a8890f191ca6863cc37bd6a27f09acfd230fa6bb3dea8f9f70b20e7d9151d64bdf751929074547bd461ab7)
(k 7 13 0x1514a41ee5243d2c4047f95391a6b313f898cd4deb11011e7073f8ee438874b85f378fb29b0141cbc0de9b79bdc5442ec55019a8771626f4d848dea8a974590ba308b23d3f86f0f6955bd043d85f33d0f2dcee0b192a1af33f89b42c3fcc63accf2e9fc4aadd0621c7b4a4611752e3dd351ef431eeb737cb43b8de247012a71fa185f23e9785915252953dd6ef1))
(br 122
(k 7 11 0x17c1467d20e164db3c4864e9f08bd05fa287174d9bc4399e1447d0a23e87f2ea256222446cc679a66954853e43c3ea5c18cfacf51cd40fd94a7d2a12a3ea7c4aa6e421dc6f0514a879505127f14349cfa0d67f449329f5884da5c3eb3d47231414a4c6418a09e3299192950494c8e4225deeb7)
(br 74
(k 7 11 0x4dc8c3fbac4b4fe4f96e890d2358a6971d64b8630c69f09f318ee41add12fb1fa5b8fd0c6b78fc1c9686ba0e7f2888fa5d463f44da4e7ec8cff4d53e47c3eca6144c69f5bcc43b9234f8fb0f6595b831a7c298f64badcf249d0b12e9b2a691a66b796c9428c91a7cb73b83f93eeb25d3626c91bf494ade0f0d)
(k 7 12 0x19ea313e145467726a929467ba6c1d6a33b8a33dd370d2165b89712f0b13eb72983c92758a7c289d693a16a33b858a429f1214fade0e16b210f350cde67bdc43525404dea313e4352537ac5367d0fd107289fc4f8de9b588f75351d13e2c4fe06f2e87f1bcfab13dd363dd6f4116243ad60226c2eac4318b13f96e7910e5b92e4dad64a89))))
(br 88
(br 77
(k 7 9 0x54cff1f07f67ba42061a2031f08191ba5e24906f438fe3a4ea40426a6567ba5020a27f07f289014c59ea31ea41662eb3e9543ad2a33dd29d1237488720e7f246759bcfa35ca1aa725236a9a6ae92a691cc512b5)
(k 7 10 0xf2428ff85a0c319fe870fa1bc2ac8d5a1bd530d2b5449fc7a9d205f91885b5d9ef511967ba5069d051224ee2247ebad0e35c6b90f072247aa9220a9698662eb3fa541dcfa8a8ad0fef57587ea32859cc85a1cad07f938ad3d6167d67a8c4a887448890a21fcf23d4ab350c22a8f53cc9cfa9f))
(br 76
(br 127
(k 6 9 0x16a8909d3ee324da168320242cfa26dd6a324e0fa513c48cc062a12580a62b54489b75d4c27e4e254e928c80c86320c67f8585aba44055137a8d3723)
(k 7 11 0x892b40e66144d0c1cc7598e861d32f79915262893aea66788fa2eeb51a6c3c4f33ee5e3c5d282a4219e7321c9b51c642250e4b99e29ccf0aad70cf5188931a1e3217d3f1ae3ea5ccf8591941c952243c90ead3f9072a2a9baccf0651bd9ea34da04569ea2b6a215a970fa9f1fe4e12e3f9f47497c74a42d7858e94849097c748a790b5e320fe1bc7f5aba4204de3fa8d3723))
(br 68
(k 7 11 0x14e4f98c9b2162756f0f0c2419fc3f96e2dd3b3316e4b91f4d8b74d45ba5c20a6e62b51ee0873f96e7ea9c9f308f71353fba47ba6c9f4289b2dc21e5f1916e2ddee514e8b721c4d5d21fd0ea71ae43a5c4d5d243a6d6b01)
(k 7 11 0x12e67a8c3ea7c5b83bc2cb730a743b9ea1d6a327cb74a854e3e8ca5d5af1025d365b87314cfe958f842cb726e3e9523ead9884da8c9fc760227e516a71f50c4fe5a9acbe321165125c29e93c2c874b90b2167d67a8c48c92b3cee12e67d4c4594f3f8ca7447d1b0a3988a39fc2c97a4ef34b83f8be78d9451c042fa76461d492c049d67a6dd281)))))
(br 90
(br 116
(k 7 12 0x246a32747989d6b83f9372580a645387d216775191f46d3626a63216772fc80a6e6229c40485c3cfaa327246de293a6e46b11ee2dc246d74d8a99cc975bc7c0ff3992f534d5ae4fe1f0b9889a98c6b9e69a9fc6b9e639a6d6212f5313153898c9d361bc874bcd60289)
(br 128
(br 68
(k 6 11 0x216a70e6ab0f74791613139c3c8abdd4e21e7bcd55663040afd3a262b11cc58b5c8753841cd644e6335559fc49d15898999cd7e7badc50cd70e689cc64e9b014ea67f438fd2dd430fe4dbcdee97)
(k 7 11 0x9728c328a70d667a8cfb3507322d4e4e81959e8724e19f2742e9e7d51837851a4f317fa467526249e46838f749e2a7d4dac4479563dd362dc7f41c8596e41cfe971ee22cfe41d1558a6cfa910ca3b97e28c971464bc96161465f964fe0a32c9fd3699))
(k 7 12 0x3ad363390787ac43f99e58a4444e6a2fd6e2fc33ac5139c9138787f1365bcbd134149a8fe1cd274dac5ae890ea26c973f99e1fc8f116a70ce87a8c6b9e69b588b11d6910b71ee632ac26d7e7327e9748c744e9629fc3c29cc62c454cd61ad564ba44fe4dbcd1325025cfaf748851b3ceb1fc3b97e2fd073f9f446d313ea6d630d)))
(br 117
(br 91
(k 5 8 0x2b4f52e42241e513569fe2a27666045c966689ab5ee91)
(br 77
(k 7 10 0x19e8312a569eaf101d503391e6977b8f367ae447d728691f454f1568f54eac44d46f0fe78c8d6222486ac426b31589fe2a2b40cf391cd62b928e3e3fc7f0735c9bc977b8b944c5895a48e3e89cc496aa29ac948b83d25c9abc64689bd59e91)
(k 7 13 0x9d22a44edeadac41f489bd522cf1621ea917b848bd4ad67a8c3c5ea3d4494f28992a1f4b98388ad248fa2b2512d2d9514553528cc51222735226b3a87237aa453e26489132255221ac8344a7c788771078a9ef5348ab44853eb94b87abc4195ea2261e63f494c55ab115a7a93912ead7bae5467f1124a8951ee67bd5462250d0894fbd56233c44ac467a5c0ff47e72917ba8d72fd)))
(br 120
(br 81
(br 154
(k 6 10 0x19e792c47b92e204879e459e1653d674be4687a459ef51ee678ff27ccf58ba41b4fa8a891a167d6793106d3e8a71fd372307d93845a6e46cf408ada164ccf78a9f49d1ea2fe166b21697b3d2301)
(k 7 12 0x48c1164fc8cfa6d1d27a9013d4facf097216cf48dd225d2333dea3e95a33d2380a0411f3eac50b91821e3ead8a9193d59e792028f87d2b62a3d59e404f747c809eacf4d897454478ef2320248deacf85a443fe024c5193a426c91a6c064646442dfe4fba442e46f510e4d922ad03492323a683e95b274662b01368ad2168fc64e92468ac052e136e912791bd424659502e99cc644087ac9e4685c059f53))
(br 75
(k 7 12 0xa49323dd22ad41c4a95b3104ec7d2a13a952b65f1923e49c8714349d5a91204b74d65e26b3324ef350def011674fe1646d061233527e4d6ce7f9990142cf7a189ac04cf2169591bd440956087c6502a72a87714f3f27cfe1d4f3405362056ee9)
(k 6 12 0x48c9a8f71941c1ac8744cbf17f333fa1e7b93f11640cd49b012864a5358399e0d6809fc47a2c9ac3e46f508326cf50b7409ee7e1063fa16f50fe9b918bf3d441aa71926d9ee9)))
(br 123
(br 81
(k 7 11 0x5f95a7dae4a896226b3b9c8a8ab64f25122f50654088587896ac4a0a0672e92860fb27b487f26c5f8ff27a0c0424e4da461a4348fd2485a455a2644da443fe4e9a946031507f26c8ea1f0b409322b4405fa6f23a1fe1e0ff4180a057242c80972569ea550de9b48a5c244ad928b124e4ba45ea15ab1868912644364e7ea05351419387d2466b1380840a3c4096249e027d13b42d028e91380a6dd2cf)
(k 7 10 0x898e69103f93f5ba45132513f33d2250e1ef51025884096f338e85894390c2c7a912b78790b50c33d6240a6de6e90f64b8409fc4890244bf4489133511240a6c44ade822fcf526c25ea79a8733f93650d13286730e7335ba24a301))
(k 6 8 0x10b13b1f43485bd41ac35966830106f5f9361ac590b2797ab3c26cda185191e5eab121e7a897464910fe81808911398c9b562b9)))))))
(br 134
(br 90
(br 59
(br 88
(k 7 12 0x7d294cf09135e367b9a71513628c7fa6c87992933685328c9352c9c21e8b918f72870f49893a7ed71f4fd518289f4870fa936993c23ca32961e14669a1c5baaa51a96021fcb734d2228dae8504d94e711267d071809b66209a26ca238c054a838ff4bc7dcfc56549809ae64c9cd309b6bc6e2a43d9e7316e438a521d460be8394a652527d49848e9283cfc8da6283cbd36bb)
(br 128
(br 76
(k 6 9 0x731ee458e64b9c41ff219d93f9193b58c8ad4d1309348c8e4e06d49947311472312691a5e867f14628d13147233f94344dee9b)
(k 7 11 0xfe49a6cab16e4da944d8a72ed4a4b9c421d462aca5478751e467a05262143fd0a754d8510fe814bae453976498bb2047524e462dc938a850e7ea4aec9b3d887a9c97a3abb24d4a0d674c8c94a4d2e9110224c875386d518794d8fd26c439c54a0e2408eb231467bd0d2ec9))
(br 118
(k 7 10 0x5254abb136d709b3cae4137213cb2435c8232493b5e42991364792e2949735dd226c97648c91163fd2c7b8ff2711346cfe7325d32710bb25ce219e93264973f85f1eca51ee97939a6810d63f85f3acc61362f8ff1b498f71ec5da94eba192f0bba18bb24e4f21132e991835cfe9957e2648c7b3ada691)
(k 7 11 0xe92a2cf192276266870f2b4bb0856992691a884d926b90e2990d37f87b3ac9749a44678fd545d64ba041472798b24eaf70e29192626c971d4791c5923dc934c8971a625d922fd6ea71d63ae3a83aec3da0e4fdd63dcfd0d27f4ba4d232913210e34dee716486b29c31a46bb16e3fcc94c9fc4fcbfa489b059b195b274c92f83a4d2315))))
(br 69
(br 86
(k 6 10 0x1153b443bdc81049c9d0e1e53701136246899c443c064e990809da499ee961ee7f2fc49cd449ade2a1265b9a72f0bea8a1cbf1a6f75d88710e932265d8bf499ee4e91)
(k 7 11 0x2448a92780992489f44c9c43899219e714c8a548891bf491a2e97852b2546d313223d4a4b92367c9ec26508a9da34e5e4a642a7488a9add1533c539c563070bb589321fc2de46a71329348afc24f495d891aec871d4e21aeed1e6f71462467f93c0448e4ebb4c9150e2ed0bb3ca2651c05920998a9fca720e265d27b97ebb4892f13f98bfc1e67d8a9fc5292f4fcbebb22aa30e23e94a8d87198c9d629b))
(br 118
(k 6 10 0x2fc51ab44792e7119e44cbe2a6a725c32a8e7615b1b176244b9a5c8ea22fc5d8f6ada19fc25ca34785da649328d7e24467a1c33cfe9328d5b270eb176a532853a455ad3)
(k 7 12 0x14e4b9471f0973295af70f7539323dc7b90ebb3889321c5d85bbacbb49dee91568bf2b45faec5fb3c28c9356bdd73510a57b99e1a639a9c93838f33dcbb5fac4a9a7e2469738824ccf9396e973e834e469f99ea728c9714a499464bdccca0fe9119e8729c698fe176a59fd0e9319ea356851927272dc19ea39d9e633e263cc99132b9919fd7f01))))
(br 93
(br 72
(br 79
(k 7 12 0x6490480c743b8e24a927328658e8ed64845435c8ccb274cd84589d2484e92c4951d31528832a4274c9c589233cdd33f2f8ed1db6745c91c7dd69b0d349c822474349d32236938b18bd242e96241a891b1332376bd49185f4d94314b497eafc58e36a5935252fd1363f8e25c8634ad46462973509b328e25cd45e707)
(br 59
(br 135
(k 5 8 0x64a8c13b69bdcf640ab41ee71a893b80a94418ad2f94a2469dd460eb1)
(k 7 14 0x973ac9b89b2c647070f32871724e294ad80865254753cc58df6a323a4813729a1856d64e99a9294eea3231434d4b776c6c50def174189b32476a944a9eead8e93b58ca8a6a930ad294b1a8bce0f3f1622b4a5388529262c4c74d45c2f8e28715af39a814482a4ac48eab476a02a4a964e404ed24c28ddac907d48ca21d4ad2fa0eb14d9152032341c49d3b28a956f2f07b56949528933f8a548dfabf))
(br 69
(k 7 16 0x11d22a9b26420e7f2fcfa26cbf06b28c1d2ab109aa46699bd629797e2d27daa6968872fca9cbd3f8acd43d97e0934397cfb41d1748c41cfef39f8f387d443d92f2fb4ef23cc7997c799edeead1fa21c6f6986f05939ced6ea5)
(br 74
(k 7 13 0x8fa5cb712e759fc50d2e4383dca43addb43276a18eba9a47513f88394b1b48cf717e87ca49da471f7e96e4f0939ed2e1cd0e10e3dab483ac4fe3ccb112e1cd233ccfe754d8a9a0d6f3f073528812947b4b8fd34d0e5fc5ca8ac243dea5396e2475121cb729e0e0ca28ac4872ddd63b41ed44f663)
(k 7 11 0x29c7d162538d352994528871fd6248cf334d4f070a73fafc9392325e5e8f8378be9914e4b8fe24331324bf3b16264bce7e29c4dc5cc7dd66f065909925f318972fc7592e6f8ba6c5b8fe26d3226c4dc9bcfea27f798f34384c50e5f1da196a2eb1ecc60de9b34e2ead)))))
(br 88
(br 66
(k 6 9 0x4385f79a4ca303f9443a61ea5519dc4c87d21e67a0d4a8b0fe16e836b90e43cb73fc54d3f8c8ca7f75a54679d6276a19c4be4c4eb3e87d43c27e5f8cbac824c8a5ac6fd3ae0e9f)
(br 60
(k 7 10 0x21cca9320e3fd2347dd61959e1be2e9b14621f0721ea54981f69283cfc838f32d9ef2f33d367705f568fa26c7d296422961e8b15b9da863a8eb3e82eae426d9e529d665146759f6921f53221f233ce0e9f)
(k 7 12 0x810eb4c4a0b3d3675087296829514620e8749897a7e34cfd8394a933b87e9f4991faa54589907f1ff195c9d47ea94a19a67ea0e7d4f8b90fed70438e67f43e324ed413fdfa172399fc8769c1c8c9a641dfaa50568ca7fa18ff7e91f3fc9da869f0a6cfe767f8cbad2a61)))
(br 76
(br 79
(k 6 10 0x3f879758f310a5a4cf3cc8ea29b0631eb53518bf242f526e47270eb09b42c86464ed371d7237988751c6422ef3137233b6d248e423d61e25d465452143c51c7dd743)
(k 7 12 0x17e569472712e43a1e909d60758f92f4fdda26e9f94e65a895547190749d54e2fc2f9e55a7f0fe1d5512468ba4e4c65eed4054617c4396cbf14665428e919475a2ead3ca6c1854e1ec5198c3ca6d7e2324ed23a8c1c7b0c22d8a226cf2eb3fa544d87bc3d5a8b))
(br 92
(br 79
(k 6 10 0x7d25420546550bf41cfa464bf2a3074094349c83bf49d877a88eb194a9843ad2a277511368cd4c145d24b9d7431215452a41ba891bb69217ea5d0521137a0a6a94a4679d460e79)
(k 7 11 0x308e29308742a6c21cfa42a8c21cc23a438937413c867d941474130d44a0c050aa517e233213a47ea1d4a18c4b9fc3a4ee55518f70febf0fee91d21bdfea3202505da0ff3b0ea6fb29231feeb41e963ae2e790ea8089722ea9b3ca6854da0421c7b20879288755443fbb4b2aa285408931d64b926a31fa69a94c295))
(k 6 10 0x10f28c09b4589b2dcee5176c845b8a34dc042145516d0f3b9c4ae90a404ed2aa044ba0e518e61db2141c974d9154044398438936790e23ca7c308f28b2554ac9)))))
(br 105
(br 88
(br 79
(k 6 8 0x9898498a146d4544e4f24289bc550e0e2790e21c5068552c64758eb9c8798a8909e498a464e9b0be47d1526cda1e476a8d4a11651c548ba2a8f9843fab64ed398f9e5d6ad)
(br 69
(k 6 10 0x28d2317c7f9274ee1e6d1928ac64324f73ce5e48d39325017fa6c4292f43d2a8ac1c8a88a9fcff2447fa6cda24c9b27293a44be4e43e8be611367fc55d62dc8b9bd4aad)
(k 7 9 0x1fd0748a9c798eb41d0e93262529192b5d6a30838e67fa987b9be2e9b08fa2e6f4d8871cca99561bd4f4b839190a7489e687c1d0a48c4d90f8c86156bac97a820c242d4e53073fa544552341cfe0da871471541c51a2b3b0eb237f832522499b4519272341e1e77)))
(br 92
(k 6 10 0x5055a6115a810839d6791d6614aca4879362444b9855a29449ab48ba6d021926d13b45d464d926eb25ceef711f45d362b47f8fe9b0c936a8c8ba5cef01)
(k 7 10 0xf73b47b9da911da41d4e1ee769b4972452ac90790e29b94a2a1e48a9fc30a5c4ba8dda22c9711636cc4817b89f2628b28c970f251a6e02097a2d272922e93a524a4774b88ba0437a2c499dcc2f708b1dcf62826149cda4bc048f8773083bbac7a45c774bbb522ad)))
(br 117
(br 88
(k 7 11 0x10f23c7aa7c5692a3d4ad458f54f9fc8f89f22ef77abf446cf74a5ea0f28aa2d5ab70fe4a6724a4e61fc9f3fe2a0ea5b1fc6f23e2828b9d50245cff47cdb3923e4a9cd729b10a33d15568428ca3cbd432939454f2ad3f88327dfa19440a0c569e457d173fdda27e3e6d23e8515b158c88f8cf47cf78bce456a2d36a3)
(k 7 12 0x89bb4389ee5445351d87a2e8f8a89fcc2f709329cb77f83cadc8b3fc545396e474a1c8dfe8f91310e6512e793fbb522ad13629689a7e5203fa3e9b27cf34b0f54f96e4dc4dda1263a88fa068294a2e9b7b8a5a7d1f08ca7e76cf2468f92aed23e8bbdd2e46529087a06822b5fe245fa4a5173fd36f70f540851103413f8a0c7d368cbb546b9))
(br 126
(k 6 9 0x91c0452b24948a8a6229676ff0c99d92e917b85f93c28a4602b90ee4d830a04a09f54a2e493c042773941c647f9238fa6cda13e20cadc3d2791bd436a6d9eb1)
(k 7 10 0x489321dd92bf091324eeb919248ab45f8c91014d4c93bac62a6798c6495a06d398fa773d421e729389d9b62a67ab56217e51324a1cfc64a7f391d27fc9c4ecee975c9fc0ae31ced325687513928cc4a51daa1a5d721dc8b0989fe763989f9fe4e6d1271ccda4e626cf15a89c55629b))))))
(br 139
(br 105
(br 79
(k 7 11 0x44dda538a38f8224f2519f602ad042cc475ab6662b41855b31768a70ad3b663338c87695b311794c69e2154e0daad999f6022443b50a3b4da272ed48a9dd20beed48c4da948c95a61444224fa224ad758e91f433a24ad52a8e3eb112a264b10ed58a96321da1f6429907d44ac602bb)
(br 74
(k 6 11 0xbb1da41d76971193a54a2ecad3b4c9988e94ba0ea71137b8612455a29297a0e74a449b22d626f14e14a75a9e330f0b954d621d452ab54632448ab54e14a76ab4225022ed4ab907556b252f1f)
(br 69
(k 6 10 0xa5131514ed80852a9ced74ad4448a71da5da263226c4d9348921e7d808f712d7b9bc3e81b69aa579cbc405128cc3ced74ac414b33589da14f2f2c60e3dced89898a44879f602ad)
(k 7 10 0x768ed8c91d3b602990ed3f5218ca94131768ed44a9ca380ad44650e0e6891da3b6024b5d2915383ecc48ca94eb21e895188f97c8f9ee809766f4dac45290b262f721f012331f5184c4def747d3620ebb4040de9b5d9131f4bae43dcbb4d8529bd461b4a313185a454ead))))
(br 93
(br 74
(br 140
(k 6 13 0x20411687ccca33ccc2a5324294c31d0a72e451a94c2ad1d664a743095147d022952358bf49093150e5e54c98c8d3350d3e0f7434c57eed)
(k 7 11 0xad25a28bb412f4348d368584492e7594a2fe46b97ec7c999e64d8b97ec1c6ba62a18d74c54338943858fd1f4d726a91992a725c0f69156cc43d94a4bd0e1e3cd234c42455a7b0fa122a3a189198a957e16250d6748cd4ed26659d27919357987d274eda19c43b4f248a6c91a8654d43a88a4a83671e74399bf53ef5))
(br 79
(br 140
(k 6 9 0x26ccb2110264c7475bb4759e621e661c4897e9dab12423aae448cf317244ccd7e27733116ed3f5620b285204155fa8951a944854a1dc7a9ac592250e9d)
(br 122
(k 7 10 0x26a3cd23948b999cb4a190593851ac66a19248d6301ae9f44864e146912c41c523219aa7416735a86a5488a326651a45922457250c489126b123a7a86afa0e50d55999f562fd2363aea612258cd5279187199a86ed)
(k 7 11 0x4b44d60e7d13620491515fa2443ebf5330faf383ae40e244ccc35bcc28d4b438e858947350a33b8a7270a6a456290a6cfa1233ccee51cd5274e852bcc2771f52ccc519722956229593457e8b920e913f5272629b0a55fa0f330f252d0ddb01)))
(br 64
(br 128
(br 126
(k 5 10 0x286f70a529c52d46979d8a714e43a949706552a8e6691c7c0dea525cd751c3c26d624ed46cf)
(k 7 12 0x9112f4b88742d46b514633d375d14a4ba0e08909eb6c1de72f06bd0cef0f11641d23b38d6bf9aa74858cf4d85198c33d225a9f428d6b310de87d0e6aad0d71471f2fe660de7d79851a5c4386f51a9497a433fa1c744fe1620ca71bc3ea5c8cb3ea614648cd49b17f279184d60e4bcbc6b9bc5195552afe662448729c29c499f93c3d94a9f9be86ed))
(k 7 12 0x1e96a50e0aad12342cfa0de9b065225465453b53c894b936fd5c90b1d69b56c7c999e64d8b17ec1c528529464d1464dac5d610e6128cb91465fa963a23e87a8ca514ab17e8eb28ca514ab117e4ce5e2fd46b97686bc84bf09e45ac45f8eb82a253a26651afc1bd363ad3ab109d4499e75c155b19))
(k 7 12 0x162f30b13e92f2fcd756cc40f6ad274a5488914cd6213299afe4e162bf0b191b3d362fc3799ea5324137235f843d2791a667d67ac5faf507ea959e17efd9994f3f5270cf5897e9b91826d4a64cbc4d9bde701133414bf48532295922944e94a6b4c56319))))
(br 90
(br 64
(k 7 14 0xa728daeed0a547844c7d2e35d0b3dc42e263250b8fbb546b914e42d2751ab44b839a9c9d25c3dd4e0d73297e569b48933d46639a833c98a7eed9ca8c768ed51a5e1628c51ab46ba743cd2e0ca4797f5b42d471d0bf4592e13c42d128f2fccf51bb64e3cc33d167ba9c33ced908f37ba5c3e8973b8ca043d2d27a4bb51252ccf6ba8dfb01)
(k 7 15 0x3cc7b9db1319209b48bb476b5d1226453a455b311125fa2a7b8b1136911124db5ddae90d721d4667897282a48899aa749aab499852a25e71d0ee0e9aaa62a4a268f4495a5f99eed938e92473f115aba7ea30ed919e72708f79bdd3632428d0a48ca39392f5b19e49d3f91a66ed35dfb01))
(br 117
(br 92
(k 7 11 0x3f444d9e7690747dfa9f0a5bd53144dda44e3e3cd137b839bd51367a6c7e827d631908ca7d62fd8f913136f527319064a05fa8cc7dda3f5eea313e678cf3b63219ef541c28d024fc7dfa47ced33d3697)
(k 7 10 0x25c409ee0ee4a8c2ed4b830c653ac91ee5399e146cf4da4447d3626d3a44c33e2628e3e9b568a315a2b41bd2a73455229b9891133c4fa74678e642a8c4888122ccf39a6c478836790223d2a1f46b5553efd7a89511f35c6b4f8710e28b2551f6f0ad1031f13e5449f3295aed9ca8e32b1))
(br 123
(br 81
(k 7 13 0x136b110a93bd42c53515aa514ac99dc045fc4c2fd124b93243c48afcad529312949764a5420d1221ea510687b3dea13541d752d06548906ed7484499f5d11267bf602192f510648ba449e3a1d3274ec057e1ea8f2fc899013b6869b12d7a91d74c2c1434eec29732936448c9808969bc8f7abf5721373949d5a81)
(k 6 9 0x419e68174826d4a8180afc26cbf2060229240b3dea33ca542cab2fcaaa8296a6dd2b112e8f8f380a26ad))
(k 7 10 0x59d4a3d452c052229592bf09f99a1e9384d9b44db3c289415299e26cf27d0da898089f2044093ea52024190f0f3014093b4cd3ecf7aac42956223c9f3b63209d9949ba5a0427e324dac444692ae89f4a94b4fd02898f93b43d27089a5c7c3694a4492f3327226b0fb39274fe4221e4795d3321f5b0ca4d9131fa5a0602b9))))))
(br 144
(br 74
(br 93
(br 131
(k 6 10 0x13a7eac6eb0ff35c4fdfe353193149c6c4cc8c1fa7d35d1b48deb29151465d67e85c96e2c5fb4b69c7c464d32de5a2dd3a2749f282b12e5fb33)
(br 117
(k 6 9 0x2ddeea88633ccc94ec941fc2de9ea1a7e4616f435461ef509dc3cff4cd3a3fdfa264ff76c6458d434d8b114d4ecc6b97e87fa763269a9d3f6331f)
(k 7 11 0x3b537190ed4dba43b52d1db6557549588ed4cbd43247d2443c9fab94f83b9e72509f91bd41daa69a632c9122389ea20632e94e9ec26de649476c659220a4da0447dfa9f5ca5c3d4c21869a8e89d9e6f721e7fc2c43cff85c647bbd442dff1f9689128698ac448d3358c649693b8cc7dfa48c10e614cc644669a4deba1945148ba5daa5)))
(k 7 11 0xa72e40ed5fcc592193271854a0e6913ccc91d264c9c5b9ed3a030c150252992b94bbdc3b54e18d3a2329d6492921e649365b9faf75c8399fc9f232ff13647d2da49070f339a6e623b55d2bb2d7aa4562eb06108b48a9c18522ed1dac95b83c8eb294c29319252830d75d61226b24a8f9852ef75c89f1ee859dc7ba3e9b465232623b63248a948793e8fa32eb018d231fa5c1d62d3))
(br 79
(br 93
(br 78
(k 6 9 0x31a66b707141e8a76c047696e14a67afce2e907d4894338932164b728671a2893a87232871b76bd429c648f2409ac9a10743b24b210e410d699205d21d23a499a1bd474a94e319)
(br 62
(k 6 11 0x1073d45c8eb588b91928517291172612c69a2fd074c5fb1f0eb29f077aca441dfa24ef31933b1fb33299074c45c932973f84ee870f41e8b0124623691a65d22468dac491a65eaed)
(k 7 10 0x136137712767fc64a19437aa3248dd2ed32a644d90a2627aa14e211f1ae332d1d6ed32ac43f91f8c9074063a107b88cf41cfe917e87920e50e5a3d5077ea44bab923a24e83bd5fa2e44d1c68a47c388cafd8c9013d448c9132ba5daa5)))
(k 7 11 0x324809eab11628f91f49e02b9232494f5489072ab190fa1f4714eaba1194e9fb33246ed42bd562544a7a3f2920e7aac436832c7dfacf0fd4663ea311f948f51af1947d9e975cbac4c8a75286d232712328099426e3e47e4a809f562d3))
(br 88
(k 7 11 0xed8c9367ea0c47bcc294d621662bb0ed5a91926d7649d23177077e89b69c04799a62757619e4da0c47bcc41ccf4eaedea07349cdad309b9890726dfab52462ee0e9d809c4768f74d97e838f321e5d89b79bde4a1e6418b757522eb17e878fe2fdfa5253141d22bb7a85a8f3292a7c8d761b523699dc5766297a4e8992734cbb91a6c7e8768ff235dbd47e8ff3f57669c1e027d)
(br 90
(k 7 14 0x1ef2520e25c999e73f1e6cf07f34c9b2ec1fccf478d727488fb231e691c1e3a4ec4dc8c2fe6313769270fa54c7733cbb2632748c8c91c1dfb0113a9989d43cbb0a527536f37ba021941369998aec4c63689b5c2664648d3589c05dae9)
(k 7 12 0x474ed93a32990cf7ba743dced4054a1137bbd480b24e94eadc4643b522f5123769fb0129a8e9310f2b734d1976ba54a4643fcd78c891afcaa8fa51489231367d64c04918b717c9ac6e7e8797e67838c6532f50cf5f96e3cc40c8c3cd0238b3d3619e810993cd2e3b59e718cba53abb)))))
(br 93
(br 116
(k 5 8 0x14d2031d0fa33d5f42ac48092376ae448d1596891ac5012468dc54fa4063a0c6af99f1b48dda91)
(br 88
(k 7 11 0x194851c55d21f43093c05077e9db3107ac6ea643e8641e661444a9124889d28d343292a4eca47eb3e466b083ca4cf29e67cce5a254759c53a2e5011123887199bd494a66957ebec1566633e92224772fe6249c67c8e023c41e34d21d1255274154cacf928fd2468dd644ec99ca43fb3e4614637677a96919e7f3f54552c9da9f0f0532890e67cce0e7d)
(br 92
(k 7 10 0x8953c87a9f014643c83f512531299198cf348824512fb21e22647013d547671514a496a3a7e94f99a25f629a1950e9114f999e6021e69121c768ed404fa7983d2c28d33448a3409331fea33c85d2527d1517da0e80bf522bf)
(k 7 9 0x474fd0a38c8891c492a027ad9c519f5e29d0b77da629292311b7ed9dea0cafd809070f23e83c98d2b2511252e0e5fc0479a4643c518514ac8c3c8a31bb3bd53a910bf928328fabf7a919266f50a3428f3015282c8fb014e89d5441f64a05131a46632923283bb52ac9))))
(br 105
(k 6 9 0x7a8ed4a8a752adc1e4fa3b50164ab492893a6e02206323ad5a1da951fa36a2436ab66216f98bb52521e8993193a2a32456e9e28d3647013e891a4f0124e8aa3691bb5d2b1)
(br 117
(k 7 10 0x78a7453a465276a54454ed48c4c4c52341d1376ab444d9e20e33ecea7c4dda23689bb54652c91bb4cf4bae491891a2b4f2b5f6455292ab338391b48c33e4659e368513ab3bc5ea3c51522acf09dd3e2aa38c87aa4443a5299899bd59e8545626b1)
(k 7 10 0x2e53125267899a152758bd41625c9db4f9193119f4f9383d4fab12ceb987c041234ccd74aadc51afd3a25448d33929337a907809f43b46d33cca1ace921c2e91936b5d124cca5d6ccf2368aba433e470119ef53ea8d62f1))))))))))
(br 95
(br 129
(br 93
(br 134
(br 72
(k 7 11 0x4fa244c94a1dd13514044d60e29b3f25f278089dd262a264f315b150f35893722d56891125687749cca4aa945c82ac872fab5164ac1ea27f1513590627c56973518389b9075124ea8c054a4049d8659bd462a8d11b4f92f3cd2913b2663679d46461724ed2b518392f13e325033f1e6979934f4de2a9b)
(br 88
(k 5 10 0x67c649b0fa52b1c2b4b98399e448c7528a520e52a54c22550a7f0fa3f936b5)
(br 64
(k 7 12 0x13f14b2714b4327e97a869b1724c901544a8c1ca8a2515172cf568ed45501091a7737bdd454a7f17226d328399e234469848552c8426e02a882ad44799333f448993262a20d3f454f30fe4da654a2659ea3101455464f8ed50d32b5)
(k 7 11 0x29428d069b8854aa643f9462ac3ea7caa1fc9b5aae494a6a8c8282953f8a563a64224a5518a5276a0a54feb9a8984254a5648a485f4a8af9bd444dea30712aa533d32544a8c1ca1aa2a5085a0b3d732127e978a0cdc90cec23572147374cc8ea210ab915914b639b8b9294c72d69e7914a5698e4bd3f4dd460fca35aa266a13e46ae4c90be9933c264ca74a945a4ce5265e51a264f01))))
(br 116
(br 82
(k 6 9 0x1e2a310b2126a4e8892469a7695422491568ada69da7f14d16b494853a48543769c4768ed29290a74e29f08cd144c9375523226487858a34dc953a1124c90e7f569432430b49dda81)
(br 68
(k 6 9 0x489744fa9a2f8552d4589e34d1335d929f49fa2a3fe9a26ca32024db1eba4049b42d192c8a18924b4aa8725a8cb1c4ecaa31936a340a7425aaaa9a5f2c927ae83098c7f40899984b528c41a466aad)
(br 131
(k 6 8 0x122ad25e3b67691a6c91c644896a10e9156cd44649b3c92d3b49d388ed3ea7c2e4b19684dae4997692313224cba919fd5a03597a469b4653a81)
(k 7 10 0x2d449ab43cd029d0ed5a93a9f23242d27a48ed24e9d908ed24e9d40a64a689976944568ad8894911bafa7c46e929d3884d56a7d13e852756224a7d1c5014c8ad18e46d3e9b2fe3b91b2775d1de4b0b0fa17d5b35488768915691b4bd0b28a53d8f194e97d0315))))
(br 140
(br 86
(k 7 11 0x294505260fe611554a7fa248a9e25913a48e2a5c912809e22747d35d4358d2431c8b58cd424c4cc8cbe09930ae487448f10fe6152a5421e0e4543c8c2235474f5284cdae93a77391474f6782c8c2a517c498fe51b3e462aaba8ff969844398e51a751281)
(br 78
(k 7 13 0x67a043e92ac90ee528d767ac43590e3e96b41d1641c8396448dae579c4a198233d272d9f44593e1f65b1e6839f6a198d0e89408fb4accc9d81f676c1a7a862553333e8248cc17fc844d4813feb65450111ba09ff5b528b3c6c3ebce461122cd9cfb1f62ac70d61063bd9cb26b8814d92a0ce358eea526c2a2671dd02d744891c843fcde33a0499bc45641364a6340b04faa3)
(k 7 11 0x115224c11211644f9ac4ec9e7fa2a8126a944cd822948915e51a867db0502950815c93360844a02fb09f809126b042c049a44a054a41c893054310748ea280982fb4ac7448452b24b9b28c21029926640ae51250d62484b6ccc204aaa3608b108151b062a7d04ac8d152a244a2aff4c848480964c2a564844aa28126a338d7014857222d3513e81254358fa80c84255153ea8d828d)))
(br 128
(br 107
(k 5 9 0x2d53225499205471d1073055e5a94d51a340874090b5ad1733484ce112815185acd53348e0e9d)
(br 125
(k 6 7 0x4da6b251473314f9a831a8ca6d3d3723051a2492a966a53ca0dae3b2726a939352468109b48a544ad263a26e4b2f)
(br 53
(k 7 10 0x26476a94a4aba4cd3b4bd2340ab48ba5e45d2f4388148443c567622a91d2427522811334bd3b48c86a28d14f97a6e103519191d3b49d2967620f3720f3b1224eadb23aaa6c528714e8a32e53617438a7483a5e38ab522214a50a36096a8d0c240933484b23888726d129d0a6235462360e91aacd4298a52349d1825294ed623448a754727)
(k 7 11 0x1946f1222357277107226762350722666304cf9389126e463f11a135a7a0f17048cd6b620c9b839414d69f2349c7e49c79c8d070cf41e2e3de4690a3491bb5022941dd4b2125f1528a12348a74a5a6c2ece59))))
(br 125
(br 146
(k 7 10 0x1334fc488559c4bf4328644505123359fa5e87046a6b079982059e60a35359f8a3a1b5c13e2452b29414b998c4cc8e7e2549189d44d465e9b29a1325aa04b1328a6a3b6b56499cd5220cab12454a2444eccd8327)
(k 7 10 0x2c47baa2913044096220493a464cca1ca5271173548d54e2244a507f21d22894aab43c85f3887914648a66898e9514694349c5196a48cd4fa136790be2471da89fd2a23a7f24e330714f8fe4d97c469078ed4502b9))
(br 131
(br 92
(k 6 9 0x14176a6c4955b5266a7d1494966a087204633fab48da8b5c2548196a3a205da4452d23b51282eda4840d9c7687f27e525f12a409da8ed46db43)
(k 7 12 0x304910f23fd0c8891a769648891a769f4476a2d7122116919a891469356b88dda48d44686544204893fbc422ea24192a4688711a88a2ce291aaab44a89b44887091d453545a44e2102ad08b438819da341c52216a4e9c44e96a8908b38a46ab3514a2e93a59d1a275129b35848cec5749594a6c4e96a6089f48aab353e93511a9accc49a224a5114a9029acfdaf25))
(k 6 8 0x9910258c545893228c30ab43e8e29d40b3c2355e4c88d518409c53a20a4099d1b28c4886351d0d2ac1)))))))
(br 96
(br 128
(br 53
(k 7 13 0xab19e8b156459462ad0a4e98c5566a4ec5191655cd53a0fb4991655cccadd2451a92aacee3a56c4e8e35576c9c2249da6a858e9334ec9c9579d9579bd34da11723133559173514a43ced3b1926e24c47aac24512a33685aa649d28c5a8ca9145c2c559210a32ae4b350915591949d473b4f806799a6f555597c4d54d328a349d19aacec2669b93741e77553ed5649d0b2254649c94da13b4d53e7128d168d)
(k 7 12 0x4892a42d3a3ed1aa31da7d91d1b4194c335aaaac679624e921268cf0b748a74b24aa2c2354626a5bccc9ac9c5b86d46bed5616e912349aa4e7d9ae9d23a76a6a2751a13a915bccccf0a6a75af0b45dcc49841c2d4642c49e16216a523676a3479ae234a6a248ea4df65514610a8f558a34584e926fb11eab0cf47a2e4e22c9a836ced1eab3ed1a1268b26e9faac7bced6e28c328559b5228f12645b5e175d))
(br 140
(br 103
(k 6 9 0x1324e94a3ecec1ac79c6d4a930fa8b11a4491d528aa9b572474faab1ae46c4c9ac8b089cd53a3ccd78aa04faa3)
(k 7 12 0xab3cc6b9e72d0fa28cd62650509f326761f4958ea0aa37d8870a38e9f4d7458fb224399648e9f5569d09a9028d498f3116d74e846a8c9f0d6f3040a748d51b5d1222c5b31c4e8d649a8c3ed2651b5c519568d8ad8d6a39dbccfb150faa18a31561ac6d102359f546898e8a3648a310743126439726b26a28e9a8a9f5e615e9322daf0b))
(br 146
(br 107
(k 6 10 0x26a4c89a9c4b70715ac2d3a8b08d67a8c4a8fa4e8a1a96b70da4e9c4ae92a1c4da8d9499e2362a2c49d2be1693)
(k 7 11 0x8da3455bdc1126d26a8d55b3c4592a1228b38a745588d11238a76527bd0c7b99e4982459e6d559168f13a4a52633cf7418b74a4679ef359c894a4d927d13b67855a752911a8e823512abaab3e6a4ccab156935bc1c488915584ea4424dee44c94a66734eebe9f3251a112559173322a3245f99a4c0cf3b51956f75b81cd3e1c495489929d14d2753e1134d20a9d488ab28cb5089255469d8ebde4efb))
(k 5 8 0x3ec475f6f742c7b8236aaab678b71569f7689ab3c55bb60e16f1d33c4a65a252718ea4df6b9))))
(br 99
(br 82
(k 7 11 0x156ad1265593725115122f72c64afb1562b4c90fab18a8c91e6568358aaf32b512f12c617191921567f4889d8fe917b9da58c347d937858859ad260d67d9c44bd1225f0d3ed5a7f558813248923d0d26e9c9371f686c9d23ab97c868c94ec953701)
(br 138
(k 7 11 0x235010912c6770d1321b5620fb3b46d3b190af9b83ec64e91230d8d8c985a4c17d9dc653a15a81235921f532465411cd123a50d3ed0b48a8c405122748924a7d5887d4c90111a15b379aba446a6b0d0fe53e220ad38d3e6afb48aac4e89f4c891a7692ba40d74d4dc939cc35224359226b170fbab935a7c8c47a1b37093488a34493240cbe029b)
(k 7 12 0xb11eea346c26eb3c05470b1224c99249d3afb1ee8c84cbb61a274ed7481fd7a912047da66029b0e94356246d0b216b54989f13e9d0fa990d67da347fa030b5184fac458ab43a6661fdee85a44979470124c80bb5564342ad227f92609f92ba6b691bdc33c2c20dd2ed1f65192728eb62d4a391c053689)))
(br 90
(br 77
(br 128
(k 7 10 0x22415d1a439b4bd0749c4794e90729562448fc22444a74bd9a90727723246e9768651ae898e88927c48df66b8aca75d26d928a548c21c9936a261a550da8e9da5e892d6c9f5293b2db2f22e9dcd62a56d4b4ee0e24cb12522fa768d2645bce69f091469325b53e8b16d435224750b4c88b18c85a648d44af6466b)
(k 7 10 0x22a9907d4e93e5ea441f53e7988aa0ebd12942cfa6d6bac4107378d2bd489e6891ee76ae47b8933b6423b5723dc1fc938d8d71548835a7c7b9f46ba25630d1214952379921123258582349f4897c1e73583835d63354b692712166b93e0e6f335cdb258a8459addae9))
(br 69
(br 128
(k 6 10 0x9397c5497b3c97a7649c1c498b12bc86a464635d12244d767c9c3c90733d021e49d13a715885111b1541ccf48851b5d13351266b8591c4ad4884eb5d12b70328d691918d74499f0b)
(k 7 12 0x5882f99e814e89d33ce22f5129109324e9d33d222dd621f69d2c49a9357db3ce29f04c9c53a1224e9327167b5c8a8912aa6ba2626245f626a245272916e11a5ba4527151e2ed83ab43b64e1260ad9a97cff150fe5b912f74889f58c342253a568b76b844ab5ee2b5da22249a4410e7f24d2258cd41c5226bade2a3c4234714962a44a4444b5e16e9))
(br 81
(k 7 12 0x76a2a9915a6ba243cdee859da8a8d74c86bcdd2544ba413f277b90d76a16b914a296764086d2957253c7313740ced120899ac945284955540a24a54ebec274d6274da2b66b5299e2753744cee4e2256e0da20512b90ee164d61646540a961701)
(k 7 12 0x15527c67ae48a9158dab44093e0b78a9da67a055a46d730713e205222057220433d029156bec5c8f33b5154084696f15488f358c342de2a859151b55a23492c2de6123154fba426a948e68d35814cbf3549cb77d88910e579b61701))))
(br 87
(br 131
(k 7 11 0x1fc264a19b4e21b632475298da4c464953a53a264918a919589da2648f3a48c8915e9ae02ab0ad4884889194ab5260993f91aad76895246ad4d45e95b190fe49a36020db1958a2c12a914e86d2f562868935c879a646bac4c91d23261a918a8c97689d84e97a4b409fc408daa5a4c4e8812457a1224b369ae029b)
(br 82
(k 7 9 0x3dc7f46c58a0212c8174c2c29ef3748e90e31913974c2e363592a931d28092a1e656ba413a5135c050224427502e910301468813c420cad3cd02e90ed479061d24b568991b4d70185a8c2461a23d0d0e26b808f73b430c052aab)
(br 138
(br 116
(k 6 9 0xb109930ab43e91a2349356a44126ad1264da444da74be8108d26c4da4d22233711370140845a0442d0293568933cd014c89d236932028b2321e73f1233b4bc9649501b4a6d626d)
(k 7 11 0x6ba2c2b48da345e9921b5629b1024997a6489b0da7158c2daf2506d1f5e60c29356828c8da4cdaad64826dae6d06d7989326dae7d58c641fc93569e60da816496224c4ecbe7f0da2f4be64a6d230d1225184ca6a264bd4ee32a3358992c4bd2324d52264ab4869ae8d459355588d2149d17a911624c9b53701))
(br 145
(k 7 11 0x1369d136b11261366da7c2c244da588c976c34518992f6162f46b9e66d58c644989909924d5a5e91a91458b9264bd27486a453613a858bd35a8c3b49d4086b5ea6c265da4697a8b28848a8c93048cecbd4082d2453218c99499ac11e9921847c2d228b04fde6d71e70d23d022e433a5eb10b931af49935a6cdb01)
(k 6 8 0x2c42875185963190ab76c341069d1e6b1859dae909328e164bca345858cd4931e697a05364355701)))))
(br 81
(br 120
(k 7 11 0x8c859809d26badc27cfa4d8936ba644f86349ab44d9ae4653e1293b4c713244d7568933b5335b02de77257b9da0814495a4752b0b8c88106d136206769d92bdc3cc9a2044e62e6d4195b0b748ad2042b6811b4fe4d9ac1b64a93ba602a50409ae9d2944c97a2375b4e9f63235c85a9448af602cf)
(br 128
(k 7 14 0xbb8812f54d294c9ada6f3b2668ba464dd219da342ac40bed1214f36bed92224c9204418da2468bd6d37359567da354a1949b9acad48cd45e93a5555b4dc4ecfcda4dc9d44891678ada3cad9acfb3a49dc342ac744ec954b2712a5287da7512b716e0d6bd12a9d9189193a8110248af491a64da13a8121a995289b93a81123aba7eb7265129b)
(br 116
(k 7 12 0x3b4bd2471509f20cf34089f3cd7a4c95a2044c903235c91516e61171136f3929069d489b427e2248879cb525408f34c88d56a2426ef327e42888419b4b72352215590a2f434353715511a4edc6764c90b79c9502a5)
(k 7 13 0x8948c944d96e485115054ab908d48ab44882c2514e92a16e9d44a464a11a915691d2f44082dc81aaa3b51919b49695a2dd278ea244f95a8ea948eb2572fb1722645bae6824889b3249b86b9da462a3249d91da0ae422a594696e915289a927a89844c9e6475419fa2a8114aa693650d3b4fd6e914499f0d))))
(br 123
(br 116
(k 6 10 0x2b4b74543ee461630b4184895b2742cb74589299d433ccb74d9b42832349e9a8a9439683c516b72ae4a89121a18ab9b927808912872127c42c9b799b44da064aa5)
(k 7 11 0x2863e84fa246790291aac9416e7d5587d45516ad10522cab488b1136559235b89b2ac41516b7449351266d3892a91928ab24c5556e4987f19e6755a455afb1265585ea3d162adf623d552ac939388aaad1a0fb44a2d6e0911b516fb22a44aac2251655adce61f6931f62caad4a0815bd545e88945a3c8a822d6e9116e3197b5791bed3701))
(k 7 12 0x4cd19266e9126459564dc044cc914588993b4a54d80a4448a6d6e3a5011133a5015b9db4d55a243e8811b5338c89b1361b69a6b8091949c1b48180c95d2a50da126b74884b444fe09b4aa44554d75b9b42dcda4ed1b4a9fe4a0fead769294d494a6a9784da44479fcae9ae77258085b24c8ca2c80a4aab446670713b389e66b899a2cab0aa40a0e32cf))))))))
(br 99
(br 93
(br 82
(br 128
(k 6 9 0x49c93a8c49cf64dcb3cfd470b2328590bb48aa94d2f939f622e2ac64b3c2d4733089518892449b1f95b26e2e26cf74cc8c56a1a3ec5693a719a8552b438a76324dc8ecfe1616332cbc4cc8dfaf3)
(br 134
(k 6 9 0x3e8b21e4799fca224e551124a9fc4492afd30a643f47f4a8799fe92b10fb48cf31ef4392851c57523a8cdde67f2f8fb3cd2a91)
(br 122
(k 6 9 0x52495a1c2c50c7d896f33f9333cd0e216f349ac446cf3b881c5fa619a8929f6ba4ab241e65d9693328c8ba4a96bcd5a1851a135799c53a91)
(k 7 11 0x1235526a1f4be3f47e9252b310fa216914ad244395648d434c838d0d3542de7250c2388712c871a48769c4614a9230f6f312aa34096350d333cc7e9db2390849642612543f4c2716489513ba1a7c8724c5249e8abcd6226e4aa8c9a8a3a487b4ad0c398c251ccc8e9495690b4cd153ebcde319))))
(br 68
(br 134
(k 5 7 0x2c451a36fb15a1fc63589191fc51e6280a6d332308756951464fd5885521d32f3)
(k 7 12 0x9348c43bcc5192685a46ff0ad2aac428cb13e88121cff56bc426a9d30a4e1fead0d29d5188ca62ad0d29d162fd24e51a6e462752324c9b27ea6936a38584ed5456cc5e7010ada68f3446e22b479a7502ae85d1f44dad415546ad9aba44ccce1164f9324a4994dc8e3618c73a18ab101319569d265461461f5574729f23080cce9f350be3990b43cfde6fb))
(br 61
(k 7 12 0x39922950769c52a9f2021e67174ad450d0b49c79a67352224c66b29216536864d66651d3579d4448cfee9143545e70d24e4cde64d494c9e4647e170148ab48ca0224e49e1a42d2780ab5223243a666ed4388d14113b8a9db312aa8c86a44fa99)
(br 138
(k 7 9 0x79a7c26e929d1233cd3a8113ac9102233333cc933e88c9f53ab10711945f9988cba50d3ede628c408e3234d90d0638ca1b3b1e325083919e65f3ea64569491e65f9293325f2305693a719abce022469b26691c9c1e67d5a8f356cd5d246c1449997c8c2fa7646bce1a91)
(br 145
(k 7 10 0x749e6811024e92a3cd229f0958c8c650e52254488fa40a7de6b10fe458fd465061d280a1ab54da644a874a7d6a465014e87d11941a743f5069558883106910a198d3e2350618d467d23212b514a4ed868ed748408f2a380a6d3251)
(k 6 9 0xa19e6999f4589024dad45891b3ce1a2acfa91286799332361cdf685d0c3e87f7ebcd6295058a527d3b66642c7e9293ea1afb3b6861297d9f5e6990f35891b0c30b49d3242c85bcd22ad))))))
(br 121
(br 138
(br 133
(k 5 7 0x2634702faac44a8e8e16244cc67efb04495b4911eaf2662cec19a9f68f19)
(k 7 10 0x97a475b236576b6e908926441a46370d10e39bec2a3252bb31113497d9254c549205d2324325263fa461a8d147989f60fe9186897a666b0e2ab07399bee0220417d1a9107148926b574cd40e27b91828d827d8d89907f52b04b17d84695ac90fac115a1f5829d14a21c73b3899aacbe2b4a59da266a2648da2417c8336ac61b19))
(br 120
(k 6 8 0x3dcab055c95177bba40f6a58b88b9ec448e2ab9ac049d95606b0d67b52d6e0319089968a324c89988ad2ac2554a932c44993351d5629546898c9331562cf1d49cfe030b)
(br 57
(k 5 6 0x1563261a2add2f711923313559470ff2323a5eccdf70114328e8cc4d5612a44d1c2eccdf6b1)
(br 156
(k 7 9 0x3ec44a1a245eb29146558ab8689d74bdc495f62961a27543749fa2acfb8cac4184b115651a26264c489a264a2c4c10c15194a898c830a945594652851cfd3a91305eb0b057c8cf6112fd0a5309fd5627f550ada26a336cc61621c85a327ea95f701)
(k 7 10 0x899d2f711b9b93ba18f57e9f6b10c189a47010a32c662244c13ed2a26252a44c11829d12549ac5ea80c2c16d331d286bdc36982b19d8242a592c2d262330b15e216af569214954b013d89ac4c9ac643d889cd5124d52152c95563a4fd1821fab17d87eac61b290a32ae2674bdc0f6ad2acfe7ec044c6263dc25522a51ee4a4d5310f7257a93f80c2eba61)))))
(br 125
(br 81
(br 68
(k 6 11 0x609349522a29286a6411a7d858738cb06726714a9f2b48993609eab85a444d8ad2749aa7f4d8c8294e7237e891186162752914aab1fa86a664f01)
(k 7 11 0xc9304609cc9dc548a8a5264609329f2b485a464a42c2951548cd6264a9842949393317b2785a44d7010911199d9f49b9c8c90de914064e24448937011363e8c94a9464610293c054a42c8c90b7a9193ece40de913e92a156319de03276089b1d226e02910e940922609f62a9d))
(br 85
(k 7 9 0x3dc48ac43043fa964f0109158a17430b1404e60e2ad4062a2450124e2c4e7474442752227602a5a488aa4444a2a46d3e2251556ac40e291224f639c066b3314a071529fc52a752224e910e686a6a6d2af155883eac4388fa9d0fb5d6087315b5711549d1f1228ad1c6645c6d1313)
(br 77
(k 5 8 0x8aa24455d2448f72748922715489130993fc8e02b51152759224f0d2729ad3523089a69ce02a5)
(k 7 10 0x10d48c55012247b9129f08f31880ad64621693d253589a7489835c049d040a7627154390b0c27b2249aa4a80c54309124ec8c2747f8a9131348ab41fd47464a7a7735048d264e23e8f0b8989acec6487d5698c4f88ac2d221cc3ec566a8f46e6618cbd2644a4993fa4f1b07d202691ce66aea1a42d011ee9fa4a3e46b1))))
(br 133
(br 128
(k 7 10 0x1310309ed22449ac2449d609122754b131e22f48927498876a64bd47c8e4e9b16a122875289389126d6a0de27c9c32cc55e993d91358c30ccca8a4b2747a4c2266e28b1f51c57cdc4895f3f30898d1c8986b579373709126ec71f122579373f9c889294c123a3c992bec7c5f489329933106d2753229452a75921b435a75235593822e729129a0db27ad9ecc126a2062e536cea512752876c9d374da25e2a3)
(k 7 13 0x304b1163310f151a245183e912ab08b3ea4c49912a3988226728abde4a9132458a2a44878984895289d0a578a2546ad049a74ed324c12c433a241856218546ad9c889946ad1464db262a112a30a57692a28d131d0955284094a8951ab5e3190a32758208151bc55a0a6223393c68689aac1eca5308a51059cb053aa309d9c8ab30626274a538a4d2224c4692a48891254f65289560a8d92f5))
(br 137
(br 77
(k 6 9 0x2243c54a4e93144c7c489e2f713a5ea1a244bd1326d9890d2754a49c0fea3c8d3193c351301262869e24c4a3c35226492317a4ed742f55b47cd449ca344c360315)
(k 7 11 0x3e8eec14548924c324c19a860cd5194e8f144cec4983eb053a3c51226a911e2609f62a8b1ee24d3580824501498f79a9b562405190fa4c50148cd62a3c48a93a1c5ee9126a8c89d4344cab4ff01529434d44ec6426b3949d3af50912729d7a9257b9f44d4da1c53b01608246868c94922b19222529474356bc412f36cc50d9ac0512ab))
(k 6 10 0x13e48a661ea7eac539233154188907148a9424e917ab0515498aed34fd08d3f4c23264e94a4c938a524e99b05ea225d29d09d324c18c8409229d74c55471b))))))
(br 94
(br 81
(br 103
(k 6 9 0xf321701093c0502f513624a81858859e68178ba43e8215159fbcc7bc0480bc5369906b20cf344dea4bd1313578c2e0291)
(br 138
(k 6 7 0xad1031907f4648ba6de70107d93602232f30b301578f324af73c4fa9911356846c4e1a22e9b13b272b60291)
(br 61
(k 7 9 0x3a44d92af12e4186161e6af4c879984419e6855c89978a9c91951408c20e68113e5692579985d23a5e221a436269298522f710b5793578848e2e48cfb9fa6c85a26434b39646b91abd320da32a32992468508cc8d32fd5c82b6fda091a789ad2301)
(k 7 11 0x29c9d24a3ed722052714e8512579985d2f70af16a42a6d320834aa749d9ad2220430a54915cc04135d2788fd5c90b15a79bc45452379a64799fab953891a44f110b579e2e94e84fdf6b917224661489e2f508148616799210c35191ba5ee2264d62ef326a7ebec5c917065a5a2d5e5a89b245e30b1d23a5362447496a81859194944ec9df73f026a6d3213b2ca742891a6b4895b0d72f1fd195cc8e026d))))
(br 87
(br 121
(k 7 10 0x13a632343f5622362b1b2668a9013a67f0b04052274a0d3a27e7ea0c8ba3d621233121a7486580cfcfeab0e94684086145430c055a9915145434c055a913f88106148cc648e2e99539ec7ba028a915103019f842a2a990da21b514050ab95384fe02913a53a204455029198c40a471704a9fc36a04965ccfd629b)
(k 7 11 0x27f43101a5a7e06547c05172317245d222048b917310b93dc3603130f53a53a2874735d6223d4327e831193a4a7c06661868735858454fe274f74062e9113580ae4a38953d50d4c5174890d4c6026bac626ab))
(k 7 11 0x44c809ea74aac8089b74bcc2552212b2380812b2380bec1b51522603134d8fb44d561370112350d254dba5e6f716222522264911226ba260227ca779874bdc3fc0444dee3e879bde02910459b465809233cdd209f35ce6fb08b1cd3f133ccfab1101398d70731fe4e7bc064608b3ee6a86c062629292c544062af779a2536b5)))
(br 134
(br 93
(br 121
(br 74
(k 6 9 0x11920240a6c236527b83093e332123222536a3246649624fcc92c68e214c9809fc1ec529de8e0f74d9a8731f48127d36910e63d89b1eca523646e628924894899a3c8d1b3dcbefd)
(br 64
(k 7 9 0xb525ea3135489212769aa44a6122a3122a72be5e8d1729094706f9fcbd462025108aa032f9f97d229b11250d624d62a26e8ba7f358086510e17d22ad0808bf3f45d6a89a89fc09da254655278a3294ee154ad2422465551ae6a229253d8e2b19)
(k 7 11 0x1513f9fb0152a24c908910b6510b518c885225fa46ae43f526b114e58865528ad2951a2c40caada4a94fe91090ae4992864d5232894a914692117258ad49aa463dd3f2f912914d89111b48d24997e848646992a2b90fd42ac6329f)))
(br 145
(br 32
(k 7 11 0x7b5c992a31364c8999083fa6517488ed1db1733c8c87d318fe1bc634da65462649317249e0276a8d6a8115e40457d45322655a0a285588a8ac47b22e58a6d222bc18d369990845c63408633dae476922c911a3f8c618d3699519290a28b8c6b1063b389b2bea218cbe997ea54286ed173195184ac664217c8d26d6a9f)
(br 188
(k 7 12 0x24412a5127667a05721f695589227f1015a9221848090258ad4c62a26116a648a53cc0480851c06762959e811264aac4838f654501a6a2e41e52913fcd433e4220546102b9429012c56a16246a2c9f48a6c4099215a428614a9fd631909f0a2955c99222c851364f9068923633a55620a3d8d4b459fc4f94a3da5522fd)
(k 7 12 0x589dab50995196a3b53e9b12a1dc6326c5292a40cfd471908924431ac4994abf428d02224815a89b2bc95648a710a44a8c1ee02288c2950c29f1519096a51a2e26d9e815c92105551c644293f5190127d6a9b1011852afd4c84a98c9b1364a9fc4dad42e50a26d1222cfa17c6119c634abf5620f656a2c811332f35c3d88327c7b7e85f4da552227)))
(br 125
(k 7 10 0x439576b41ca3c6c4a448cd60e1174b19e1fe6a939fb73978894542d455a466b3f4bc4da4f478da4ca6a2a534a513f159394d07780a965e0915299251172ab1132912f40a667ea32a2949924c9fa2056a2a2954740c69594cbd1b448f75289f27e27e5f4aca41269594d460f43)
(k 7 10 0x4fc4d491485369f2769aa2c5ca622964207d459474a9fd6226aa1d1c5887b294ee2e53e295354ad4522f514a9aa2e2c49124ca30b12245fa39414c6a3434f95109bd469a9108344a6267ac4ee26f5120e67d1d16fd))))
(br 87
(k 7 13 0x8ac6c8b9151ecc640436bb4a555840c04204409b603174d84889488d30a44b132662f71316b9621b592ed11a4ecaf8f74b988589932791c044d8fe2b5014c830a349b649631545c4c49917295ee2969f9b44dc8ca58088dbf49b5889b053a349294e899fe9607b648c949a3417ca78b9fe36122c94dc54468fe0d7469133f9ee9648d3f4dc043d9368bbdd02f3)
(br 90
(k 7 11 0xcf1222c499226023dc58bb53e172ed0b74ec8b4489b4cc05471316209f58a027349840b3c58927158d8588b616e26937b8811124bc2dced021365b4cc054610e81126089a6c4dee29c5ba4c899fe2a91093438930d71fd03634483f99f6321d33010fa4f92333c97a2602b145bec27d9e1fc244b14da7e2a33c4fc4fcff4b8088d1ae7f8aa054608ac4d027b26deef3)
(k 7 11 0x26e026781ae2e1ae4701a5bcc5c8915384cc8c2d89964c9e02fb19f1b0992469a678634d956184489ec80a24afcc44fb3c4fc567624464cc489030cec4696eab48c551653c5ad029b2764dc4de607b94d34aba8f3113264c545289f14b014c9720ff3113b3fc0461648ab2026b09f5592a890aa4051a6148c9df6f7))))
(br 139
(br 93
(br 69
(k 7 12 0x35c2b531839eb1b03eb3cc113260ab67b8c8b113e3f636c126ead9edea0d797a2423662c1053b3ab67b808a4bf48ca0433c60a36928089d2b5ae244891a579aacd43e92a11b012b68aed0d7a8c460f330ad8fd60c6c2b522609edea122579ee022c42033b9a841c051a7ea449da327e9f4b3aaa80ac6730b112a993fa6c2c499c694b80abe0f23)
(br 74
(br 157
(k 7 13 0x1daa6a8c4beb68fa633312720ca6a6d47230286ad489e335203233b4f648ca1b24968fa4ecd582216832665315198c6c78d0c11a61a6951184edaea5aa352bd432450cf6ed5189798298d9c3dd6e6626256d3429d463dbb647191312ab3525a20c7b76c666707)
(br 168
(k 7 11 0x23e58e62a3112528ad3b66343093a62a57a8831ce0f1b0a57a8891faa58c8ad3b6620c63da1c1731d3f54a738f8319fc13aad4c4c6872bc5546a989ce0e18c7326a88a25af330f67e8aabf60e47d3180811a831fe0e3dbb5af23)
(br 179
(k 7 12 0x8c87f1ec637ad0c5287b2058229f6398a8c1cca37ac6c7a85921646cc60283bcc0c24ea0480cd51211a8310e579ae4d51263081449cc7b838871ec8d11d8ca043d636465033508d39b2582106af106871fa7352ccca0a6207b30546f5a18489db070fe5289d608f6f5266518fe48c066a2634d4ce32106991ec948f59aa835d46dfb23)
(k 6 9 0xed3d45260e7aa021e6a1986628d28635e9214c6bd0e630b107a49237aa02fd286799639183b6caada1ca49ce6719))))
(br 64
(br 128
(br 121
(k 6 8 0x19489053488d43089ad6c3f94d22ad28a15f5b9a84498eaa4d8911364946964438569fc8a8739aa36962722466a8d26dee6b)
(k 7 12 0x13ab393f8f8ad3b662a314649d3a4695b0e61cc9f29dac20e164653547d5b9da8d4a11a454a74ecbc13b5535e3aa3448af1731f1612ab3952a345c95e1fc8d48ab42bd3215f675554aed3d87318c9aab4276329abb42bcf6515355547b398c68d83ccc518a33f8939369d6b87b192a32970709b1acd7518d783a7448a62ad9a826d27359aea31327b2629ac1ddb23))
(k 7 11 0x28d5b3111a4cced3e831ccd2322a4c4439aea2f356818d0f350ad98d443f89f99bb573070f615a529ec24cfe86173313043e89b82cfd46172a3486464b47d146ad19e35c7351a7411a55275122759e60c1451839a749f838ad0e69d6789f0e69d93d4a15e990f22aae4f6ed9988ed444f8a51467d1728d274e623a56ae50e2349d57ccde719))
(br 122
(k 6 9 0x2744cd82850ba4cd237e93a911227d0f7919438d8469cc52a1e67670c9296864d41c522a5798cf0d6a599d4451846a94c9059b38fa41cd7359984886b4693c2449935a76473b)
(k 7 12 0x4da6aa19f43f4f61e4c62443b6628d0ed469fa7d39ae42c499769e621c4391aa522446ae4299e65187383ab621c73b3a767d99c6413b27ad9354fd2726dda1ec8f9541cd1b3111243828e76a52251a939ae6608d0c12969691a66fdb396448ca529283cd51a999ee6b13f0e73346cc5e701)))))
(br 81
(br 137
(br 69
(k 6 9 0x2440fe8f80847c05ef2314e185ee1b464a3448ab60212a99325db310a6a333342c4d9aeed78856d544da17317ba244653a9483f8ba4e91b35808af1f5da2bc911f616c1)
(k 7 10 0x40499a62ed0faf7262cf2349999f191013b632468489ee169507abdc894044fa026bbb4f63dd014d878a94cf30430a024494376cc616811da29aa733e023248185901244ad3241ee325556185a049f998206ab0115a64bb6ae11a9127ced2b4c92aa4f9224c592574aace603351394088148840984f15693164c2def3b))
(br 121
(k 7 12 0xf715b8aa6f0b40ba452982204c1538a7a0440b0616f513a4ce171906ba78a59adae0a73da327ea17674a835cfe26a8c9ef4f35cd75b0d73f83fd6c399ae6b9ad2c4e88aa75e211b51275ee9b1394cd354754a988b59fc2d0301)
(br 133
(k 7 11 0x324c1052ccd062bca556bc40cf4ebc502274a714a678cf4ea04678c1538832553b634883dcc29110252bc55a20453a44539db3129476b0592f51324195a20d5b4d52209ca75e250dee830c219ea7272834ea4430a2a49c98985157b915295e2ad40ba460893bc4234cac1489363054f0da60d6d5e304ad0ed78cc52a2634f135a5a4f5b14aadad44499e2b499bb51d52bc50301)
(k 5 8 0x5688d11a9d15a1027f9bc5435e6ecf748f1294c10c14888d3c55a64a9deb1b))))
(br 121
(k 7 11 0x1eb1b12a2554a7b2ad825a9fc4e93160852823502a55a9ecab0aaa053a9b809432d5d2f713a4689ca2a8d2c4469849fa2a9d859010c23d6a27ba2a244991d247ab48d809fc8a9722b52d3091aa73d874a629fc0480bdc80c553642c7ba6a52aac4290778a6d2aaf)
(k 7 11 0x22c7abdcb50e93d6364c495a1abc0ed45c056a0cf58bd49111f0113e80ad5ee2c4b91317ba442628176b244689d41d02234ed9888147c055f1312720e8b898e98d9ee076cc48f9393123e6af746c8d8f54066626b3342c2748d9ac044fa02ed89a2d8244c99a2676832bb602c10f544ce948a02b120e589313b4a5858b124476c04d789a555eab))))
(br 144
(br 93
(br 79
(br 145
(k 6 7 0x7ebd4e90fd469db010a5468b1264fb191ea264ed74d0c269da3f5277a9d22673b266321db190999dbd41da5f38ba6869d)
(k 7 11 0xf5468b94c494bd5fa18283a34a0a62fd8c9376323a126714e91a20f512325f7ed0c7e860bf5ea235fe13a969c467a5b1906b14e76679828d20a88bf63e26a8ccb4498c68ca74399fe8d0733fd1a678731f572fd83ccc234fd3a49994113a74d466f198d8a8d0c8c8fa4e94d4d51b331433891a4dcfe0ef3))
(br 69
(br 145
(k 7 9 0x4c46087d29a955894d33d3a1fa76a55331919e60853dfb2933d624647bbf532f51fa5754d4e95d206aa2c48d29a9d1ee99358489834d19e4ca9aed132fd98c041014dbb5321272fa64464e2205064db3d3ae9)
(k 7 11 0x7ecc519046aae0e60a0c98a4a7aa3274a4c8ca02748c11da809d331b9c2c769fa1fe951f5625a9012027a9019884d3b5d2991d2b53d87ebd44ea4e3fd1b016084ec64f511b4eba59e4b45aa34359252ab019aa329d1fe0ca7fb051a67bf60f33))
(br 145
(k 7 11 0x1495549aaa27ecc49a95d535fa4cc3ce6b5d206aa3b4a6bf663011e6236a3d9ca88c258cc543a68a3a642e4b12668f4d7e858d3418d4d98a869976c64a7879932fd0851e5329bb38c11e6b12ce9998879933470fd274bf29132eda1bd4608f6405622c652474a1cb43dbb532d7)
(br 121
(k 6 8 0xa525a7ecc4a19653f49db3b0460a7e98bd49b8a69fa59b38fd98c041373faaa624643d90e39a344a67e9bb389d0e7474a68707)
(k 7 10 0x465312637320a3da4c9f93f8f8fd9893130476cfe32a309f8c93dbb6327bd0c30526305461fc8d1ea4fe0e9327ea3b283d676286c182a524f14a46582772327acfce71b11f52a0e3b47691f42dfaa50fd328e6c1135968871edfb07b39192351b1da80c2c1cd3a9691b079f87f9925c9ec3d92d276ca274fd39c1c808fd838d77fb04c733)))))
(br 69
(k 7 12 0x4c56246499bd58233d471b262306322bc9d2d5d224e910499eee691abc769fa4c4e93f67e9199eb514f1476715e19522234d33135e964284951a76895195fb3135e4ec180c2c24e9ac053a3d4a691a11b3176c044c5dad7122b10ed2628d80b255e4c4ed0595333176c056a2aa9d133465274ed1c5190bae84f4c493468a349d3b011ea0cb3180bb58313)
(br 79
(k 7 9 0x3b41ce4a74bcc769621653a3d467c644eaae36c10ed04ec9c8d60aae2611b3b26ce913b1379bdc2ae6b1d2f7798499013b6963b64ec10ab4964e12260aad1a0c33b5bbde261eb29246529829d33e36a3)
(br 81
(k 7 10 0x10b2ac6ba0276a64b90f342c406173f48d326d1da42e02a5236296161db192164dc06463cd0b217015c92329d22fd1e6858c90c9246167789bdc275013de764a636858f30fe7ec7d0b4a47aa747e8652361701a5880c2e4ec1)
(k 6 8 0x4dc8c404d7939ee2266b8b139c6c2bb0b89bdde6c12026b9134d89d1aeb12e6a1c2d135588d2ac60a4a932161cd3663296232938d883ca4f74dd9c50cfd58a162349b42cfd80cfde6af)))))
(br 93
(br 153
(br 125
(k 7 10 0x2accf3ccf513a528bb9c59e44c94c91ea8c85a9f43fce29d92ac424489295460ca4aa4aa51fa5f09d2f90e8979c04929490613e9123c8713f5225f2b62369351ba91b282f3236799c45328c225e667a46ceb9)
(k 7 9 0xf30c1a7a868d85887ea952228cfd60c6ecef524e48c91a05672c92708dbcd3d6735c041cc80a4a914685ac9413d234917248d6cfaaaa861cd3b21c8ca4acf1820e32508735c05228d0b23f4913eae6cf07))
(br 145
(k 6 10 0x254b907d2e547190fd3889a4ac043ccfae9051c053a28c609223f0c17ba0251a694f7984e982a31014693a912d59f490a3809193a4519727dc05e62e4913059f1d14b5a967091b3d2c9f07)
(k 7 10 0x1d2a30ceb5898bf457e62b511533e9298a4636545251571b51bec928ab0e73b28cb520e7abf47a8b53f60f298dd0c2025cc745a93b48c945c89b488815acfe0e262913044dd471924a5ca7efb1465c9225aba636f3)))
(br 81
(k 7 10 0x9283dc7ab06762a3576b9ae46f31ea3c632126f5949193a62a495193a59f1b13a8a92715559dfb33808256467309d296024e51548cec295d26489548c9deefb049dea9d33c1cd1a51e6693c04ed6092512230491263159d9168d18c4a89d295123eaddef13)
(k 7 11 0x232f301b4913eaae26244398c733113130c667a4c89aadf6f710799a86091458e7331124687123522f789867c64f50899646b80bdde6c10b17b84999e939cc589222c536f714e4999e274cf928adc8ccf808ada627d4056214d539632324dd28b7d8fb0cf2e4d7399e3253a426e0274bdde6b5)))))))))
(br 107
(br 93
(br 129
(br 116
(br 94
(k 6 10 0x991324ea0c41a029b1234c9ec93858902838c89b929274945ac868626b2729e4dc8e0297266184b14066a91c1c464a093fa8c8d274b4fe5045f5a8a1c9c8ccd52d999350fe5ac8e0289)
(br 86
(k 7 11 0x49d114d6a33f24e96a6a8ca1a46d274aa5c46d27ad89fd0c9fcdc8d95f93d6cbe0f32708799cb52a892670715186854bc4b1a68971bc5f1fd3323102266af4fe9220e9127e812f91108788aa43a90e82a066f15)
(br 78
(k 5 8 0x102484a341c64a79192dc4896a5f9f9dc204b54852e9b0de4650e4c9274660a8924707)
(k 7 11 0x5c8b71d5621321fceb07225520b1a68ea48d33074a883aa4b90b12a4b783a5454843c452a89998b12a62b2d0a32144d4a282a456228c9b5a8a0c04b124a99ae851922b1146b52569a7d0a326a5364696a456225ca3a029b5a9234dca4d1c9fd049fa1c9fa4e2a86f1d68f4d5493f27eff2321fea217c3f9475154c8d330d))))
(br 74
(br 127
(k 4 5 0x569ec5c87158a5cc11259f8bd266470d)
(br 87
(k 7 10 0x53cce26d6eeb172236634889b58a5c204cac115a2452e4dd3f2ddd70d09b2892e195830121a29b234b6929291d12651d3350d6f291413fa6723b38b12469912380af4a8a8729ac8a48a986d1c5ea5b331264a50131d0e4307)
(k 7 12 0x6128c564e343203351163048951adc569072b56e41d0d5497c5496221aa912eb13b858a5c86a4aeb4d89727e252912c52e4fdd604c8f6a36791c940c3519f9630d568a0922ad25a8ed249ba4e252b710b519fc3449e1a2de3b0144854ccc0f74790d0c145b3ca494a0321a1d7c43454a4cb79484b61aa9ac9352530d4952d58cfe0e7f)))
(br 130
(k 7 9 0x4dc8ea4eb927e27e9d2c4ee27eeb4d82367e775c8a8cfca1a7e973ac2067ecf56c94568ad4b8ad7587599e7d12e7599ead588bd60867a4ca38ad2350b9caca815c9474fc5cc9c234ad275025ecdd1319)
(br 144
(k 7 12 0xb12a458952651d68398222e9a1059e9d14d33d06bd14d4e9622754d609f45e8b12d4859fe67a74e2304971d62652e275830b3ec94938839d69b4c89b1f471588eb41c9b907a3a0d530d1322657a0f65ec64714e86f12e7f0f65ba0e2f686af3e8a1c1ca1a5d37011078e91949e1a14746d9e9728cee24d1d43552b9)
(br 88
(br 94
(k 6 10 0x2249b137370fe54936831824495106f33e6613acf2d865224ff6741c6425d5a2d5372509927491418318fe97448894953701)
(k 7 12 0x12d83d241f4378f2ad2769257e6b1909fadcfa2dc6f4ec0428697af8568e297a791148d359f84d55a912169aa759f25042a8c93a6a5ba444dad67e67c344548745ccf808a38c89b0915798c51a1ccf9285191733ce31922f014e848e8a9ac65255694115191a8ea09d4870b59aa32939411fd46cf86a04328834e8a6a0c759074d9c43f9fe67a261aa9))
(k 7 12 0x26c30481266898c9192349b80a744ccbd2351246e1aa90895b8464fa5c95a63234b740889102ad2642248ccfd0d16aad40ae48695a21aeb5c82e63a86a043290e46d4486add12a93f85cd45151832527e91a2b0d1065c912568832a28986aa5fe2349d2b50d24f010fa56c943aa1a21d0d56aa59ea3))))))
(br 94
(br 145
(br 116
(k 7 13 0x20e6121642831945073fac405fa9ccd214fd0f549214fca93fa6427e90c645150237aa5069d08c9ea514c8a94652d26a9695242944b544a9c418a710f4c902832a841cfcfe2648910b30ab4418aa42ac444ad4c6971013fccf4fd025893554d3fa28cf1dd3f3f89d2644083aaa2514194ea99084cc056a9b)
(br 88
(k 7 12 0x25483912568890bead4c88da0e3311b41ca23298d2a7f1492a8fe1eb5b09b4910a50d6b010d64d60ead14520e7a8f6d249c7ad0e8296a54c69710a2bd2a225073d52212a65224a1bd4ada87073f86526289404a9bd616214a2a649d8c91922443d32f554a0c484de18c4059e77075d2499319066f2be5e33cff15ef58d889113511ea75494ce1fc7718e0e9b)
(br 74
(k 7 13 0x5b90aa70b7a0a741594a5415452e63568634d8839fc35a6ca8936144c29398d5e1ec15e514d98c57a0d6e91106468f53f9361ea23602af31a641fc43e163d66a635386b4c446c0431c1c49d413a94131bd55e1ea41abd6ec1)
(k 6 9 0x3d448c942461a244c13e9311230d448544d69905f35a455a29c2a66f48a6c4d89d9396729b53999ae032f2322324da644daa61a20ca914e46543419369913641a45ea0b53ea44358b54da660321))))
(br 153
(br 65
(k 7 13 0x90a44c12c44696e2c492b04ca0c1a4cd48d08da4bf4b783a543051a484b1298b1304ca1760f011522a72121d8210237a6afb58c64378ba45eea1846791f46d199faa6b126ac1ac8cf504a0d654712254cd642f51520beb74a8b7183190c60ce37a751a5bc065e0919a98c679fca958a2427e9aa5c9aa245ba6b07308b725c319525ba26a62759ee9)
(br 49
(k 7 11 0x809ea9115e991077a9d23d47fa6ae9ad8b1132e99b8aca6ab1a48e9264ab29a9aac602891222a46124a9197830a5c96a25d21233558ab44498206180a2480a3244b065e3049990840a5ca094130a5a5aa25d2a70912e9434be9e758653d5823f53f525123f60e2b4f53ac7ab0480a363ed1b43e868918258913079a8c1112ad7f82fa44c11563ca256e95)
(k 7 10 0x2642dd2f609d2a70ca2347f7586523582951d22745fa487f2352a274ab2de024bd1b262b753a2411725405221d2589fd32233494942a6915ac052e2aca4a0297292809314dd0174a2d120b14c922449fc928b1246929711274a2d5a1524cc842052e16f3f16f5344ba54e53)))
(br 161
(br 117
(k 6 10 0x47c87853e172116e9ac3d2b311498fab49890b40a4216e2dcc74f0c69b16a7d0b714ea2ad48818e9e9560c9429616f0f82a4482b064a8f8a0c7e42f5)
(k 7 11 0x95090a5cc1928892ca44b06330509541522113056089aa444a9127f43d621ce42f520a41eb29a921a3ba42dd222dd3544858a4347204a78b187cd52e0ad25c5a96e89b79fc414e9486a68babc2b5025b8952c66b0f9890120af5202a71627d16282a245796e17c7f2bce61127acd4c69560c2c13c3187ec65252dc9f6f0c7279782260a811018ca53594d67efb))
(br 169
(br 117
(k 5 7 0xf50a72562f310958bc3485c9485a1e26a5bc965e63)
(br 125
(k 5 9 0x3396e92cdc7e8469365ba444dad64a8ccbc4891929298a2498a32c1979254c5fe25f494959f1b)
(k 7 11 0x4d89b319351fa813fd06671019084ccc48933cc182891304cf2028925d6225d3133dd25311225582b70c14a8c1928449eac113644b3e924344495b313d47491260a9c182af98a5467983250914a95a2d454922fd449822249b2b59f49319314950d3a4274fd409631911987882bd522505317ea2498a4a8c959485057ab05071b)))
(k 7 11 0xf54645387b4acc42de629ac044b44096f318f9354b5211d27a92b31a384a9ecb793d248ca624c52a47cff136cfa4c6c93a36fb08a9173726a5b931465ff3f8d94723675cde161fb1947ca3a3e7f1218cbfc58a4226af50c190c6490cc68f0b23620e919fbec8f85d27e5f50525f358ba266220b1726a8f85d83c85ea47c4d5631786baec683)))))
(br 84
(br 134
(br 145
(br 81
(k 6 10 0x9b474539362d4ef4921e278ee3b5519fa0c4d8b1205071714e23507290ea468538ff41a34a220d634d0fe3fc7f4192a234651365153a6409a9b9fd36cf)
(k 7 11 0x24c7596a9b1da5a9232f0ea17c514c96e20d22544b720e932627a8e2998786375a54a8838c3cb5a089524c91a694123683d453221e9326d9ee912949875a4c146361460e7f4a85352a4cc3ceb0774289932a45060ae2ec1d1b244eb2d536b11265385bbd5070c63b83ca64e649dcd2a2dc950777693fa8d344aca45457b4fcc21518c97ea69941876cbd1b2a294c1c3a4ea9bb3d3721))
(k 7 10 0x14747d2f1417eb3c525124849090efd67d4c54e6a3a6a2909354bd53879fa8327eada2a504ad0ea76a6d9ea325e4bc8705f97aac7e8a3938fd97ca51212646d06b10ab4a67e7fa8e2a2829a893566533f4be0e46cb116b2f67bec4848fa2eb1298a9c3d6e0409db3fb1a0c4a4b1c867e938381d5513f840a6d9f17096498c65aceb1f23a94aa647432ca535a5c3d46eb))
(br 144
(br 122
(k 6 10 0xca53b050716e9a98228f070a73a8ca4ab05fa76c6c45c554eb1f7e8a343ddaeb28e94830a0c77132e916ea74e89310f4190a17d2a9928aae9d5db23)
(k 7 12 0xeb23699a47070a6c8e5a17c511fe757ecc406f204ff279d5fa33dda13cff29d3a03a9cd658d9d6fd32c6498a3221c91a4e0e759070eb33d03672628392a1dd0746483995265f7eae423a992634d29a29a53c649b4cbb646678254b9968b9a6ccc28f2d4753251d512769a13a9b67c8e0ee9))
(br 139
(k 7 11 0x1232e451a4615b31a8dd6ad2468d84aa6c4cd234a98d5a133399072f2543b666875cc1c5684194e8d102ad5184cc8d2a083518a34aa3497856d1a7f21d46ad75cc42e60e6798226c2066683758ed588cf102eb07f5395b2315aed51c64759da9190e0f146ccd113b443d1b234a923444c115b20d1a4d5daeb5193348c20e6a91a743ad064abb562f5)
(br 159
(br 116
(k 7 11 0x23a88a2467a3a476231f13144bfc4a95a96896a1d730715a76895588ed474ea1155aab51d20eed438ad474ed4c89d20eed5593328d9f1b10656a3a1dc837687514441ac69a106ed0fe3d5065f4c99f23)
(br 122
(k 6 9 0x47c88c1c88bec2352a4cd113b50e3b56251c6c235118fbac38860d345bca460a652a444c15189d3b56323)
(k 7 12 0x871f69aaaaa34b44b5f64751b83839c1c75d752d98a5410e7318c93839463ec49c1e963ec1f6872ace6235064cceb318eb49c1e5eb90eb2aafb286526670752d0e3eceb0fb0bf33839d63ec8dd9d12632967dc8d2a2930728a7589aa2a635acc65e4754d11f75cc4438eafb51ab42e489999d646c23ab42b47328289998ed75cbd0e4cc3fd069d3b56210653a346791540ab45cbb54719)))
(br 116
(k 6 8 0x2b6222b48922d9f0729a8a99f0b1da5891541d0e3b5564cca367c6ca88891456e58841d123b8912055a9326d9f23)
(br 74
(k 6 9 0x93a374948c97bac93a368791b609d64a646f50a32470f12f87bad1a3ad5a23485a2446ca5fb3106317d0fa19672a287ace630f13051a88a2e66162ed5444cece87ca64707)
(k 7 12 0x33c6790755ae4558ad67cc411a892b632305ea13383ae4ad21ef5a588d1d622667192327d840cce0eb915375a66ad97a1c59d230feeb5c893a3687bf45ba1e8d10f7eae47f92f7599e3ae1ead988ad2dc99c3e3243deaa3099994ed1069d8c84d3b441a75eab1)))))))
(br 134
(br 145
(br 74
(k 7 12 0x15149cf60c7295ba444495a578af9390707530ab4fe46ae49485f25c8da0eaf3aca792fa9c3cc643caf93825c89328a8c3ca31b22e318eb073f92945c634d83a88528d3441ca56eb110a144569e42bcf29b0c28da885f0f70f1213c9d64e99)
(k 7 12 0xa320274a6c15c74c1c8bd2522ad1d2122e9568931d546b90a2106b744887a14b520f29232cf4b851a0e5bca5261734d5249f88387cd431a0e7f1f641add221fc6f33c912d536b11260b98c98c7f16ab7519362ea56972a320e51936b18b8b52e44490651936b1678ad1d21fc58e8298aa2555187d172539d48590c643c8551fd4674c9c429d23c89fa9c7f51a6d3281))
(br 117
(k 7 10 0x51ab49091f43d46b91462c48724299838a313551d2d538784d87f26c6351d063e2c426e96a988798a6a33c589727f9ba8e2e810be3f9290b12de537358e0e2a67f2be2e45c3d94646cfcb72a735878b192624547513f63e95)
(br 125
(k 7 10 0x83a368703ba45261724c902b512e91a9cbc2365ba242667f073f817d332f7e86320d2295095418c64991ba989b2dc2f9cc8112f2dea6499dc8d9079f97354e5e63488635aac4112952067e1dc4098c3196e4f0c697978634fdfea3)
(k 7 11 0x29cb9136b114151d2f40a642265e951da3f4ed5c89b244878ed4d4fe4d96e952428784dd44b72c735489dd628309123299768b90915793229ab126506ed4b84bd324abf51225e76a64b1132e967d4c4d4ed5c8b758899244971fa5ba252a1135b4c42e4fe25e5e2329787bb42653656b3d02a3))))
(br 139
(br 74
(br 145
(k 6 9 0x50c15aa329d1a2a2674dc7ca1a0250c56d463e7f1365689b306022c4589325128641b05ea544388fe469cc8326e0eaf1437a876a048d1ee030f)
(k 7 11 0xed12250e1e2227f43d1260bd44c5db07131a18830fd3f93187d0d122629aa0c4c50243e6b4326af560c2c469fa15a632345cbf50e23473172889da63578ad05d3b4a2b13f82bdfb070879abd58221c409fca1881808871fe0f351fb1144ccc40a0e415ea234ed988fe18ea6224ad2daf511a56cbc3f48d5785d2a2b12b4ff079984c4f54691f7e93c305ea2a276d8d53989fd46eb))
(br 64
(br 128
(k 6 10 0x13220d3b0702ecbd4e2345ac7487bf5461154d48d41cbc46a8d3a8919f0b0cf5191a26c51cd53a1324e937212c48786526cfe67a8ddb23)
(k 7 12 0xa32c5051331d6a38e841b3c51951a9a66eb7e821ccaa37687ea9c9991a1494494f337ea8d8215375946ed5888928d5313941a870b0cf4194e20ca728d133316290c8d3b19097a0b317584c60a7b2268622c8729e66136b19183fbc4235e28933c2d48d98a32eb51ab420e0e20a6314d5a0fd43cbc7ec842b617054c9211832f14385c154e232eb0558cbb46085aa331f75bf546b9))
(k 5 6 0x3d44059e2244e94ec1a9c2c488cf4c9824495b33)))
(br 74
(br 145
(k 6 11 0x15d474ed0609d4b13b66227e7b1626316e58946023a4b92c60f4d03cd34498c11c4f61eca23ca74ed808b725ab17aca480a0eae82885f328f3018e90b96849d0a651437a9e5da99)
(br 117
(k 6 9 0x57caf2874f29f2503bd0e16989eb0f0559c463a193619c4b4c743858a3172630a360972777ec7c24c9fa5e63b18559cc9498e862e49d16f2d3f66707)
(k 7 10 0x7f87f98e9e7aa5c329ea24a7e995fec10fe3196e2dd3a4d4b7968b97ec1c7687f9db317e860adced262fd3b8b118d361ec58a5c7eb05ea2c49b2dc2e4bafd0fe4d87b2adfa7305cbf66626a732525da198e0f1b173a7a8650ca1d3c634b92d15628e5f4cbf432a5aed9887e995830b)))
(k 6 9 0x4d93a9113ac1264928c17a8c12663353076c65323d44ec65828313a4c52226d324044ec65830b14e1d3074e90733d322bc9d10e5ba9d8333)))))))
(br 94
(br 117
(br 88
(br 77
(k 6 10 0x7325cad067a0d225a867cd5525692d4acc47d82ed047d8a74dd9e65549230e61ccdf473ed6b0d095274e618d2e0fe1fea67d99552f5)
(k 7 11 0x44ae44a9720f350cfe957aa7c256624c50da782a65386aa50b4484d616c10caa97aa9c4b87f42c9f0a9538a94fa266229e0c73583abc33df68391f41cfe2246547e16975c8af25c44a0e7f13e29d12a986818d0b30abc184fe9f0fe9713f328655781f9953ea97aa0cad83e913493d6663d55315e87cd6163d49a92913f4747e1a7aa2552ab))
(br 92
(k 6 8 0x54aac16e915592e415214c456c4d5f0b26a5490344c835792f24b050ca92a3e3f50b2a69f214bb3c4688913e8354885a5e0a12347ec23f4a9a7a5e42a7)
(br 96
(k 6 11 0xcf0fe9511347e62415ea890989ea8b4a99eaf12a25616b707984ccc4e6654a89a92a1433296a67cd62642cb782cc51254d331e6194e6950f37e96e54c8485c15eaa7)
(br 72
(k 7 12 0x41d5e5b9367d0b789ab4579361034c55e3fa6d2a15e5ba55ea2dc3c8c29544d5b0b21640d6e40d361ce9229639a55ea9d05f0972a4be5d558950fe54c4d3e13c5f10385a5427c7f8aa17135ba242be164d889a7d121e691a0a90a0c91a7dea22b1326d5acf)
(k 7 11 0x30ab55f0b0837aa7448d3e57936cf2167e91a3cd234d839bd53a1030b1eb214ba9c0b6cf4d8456828104d298bb35438b74d62633c3cd1332a9c5648122a8fa97414385b96b3114e2153e5bd06268986898902870209e5061954f217a8234798aa171308143a6d5aa9)))))
(br 87
(br 121
(br 88
(k 6 11 0x54bd4a3c64a7892a335340d175f5020f525d4c80a3303a3c2c54e1620d52ab2068a88ad1ca3c8ca21228328e7514e814b8858fb190819288327f25a3ba492a4f0136840ba44652536994369f59e9b)
(br 103
(k 6 7 0x11a7d13248ab4318814d51ab91522a5d23a4fa8b119244e945a16832629092548522828215535112540a749789993c05d29b)
(k 7 13 0x1523ec64f560a2c41dd23a49555a7441c9b304fa26c89a455b15262609252441b47f18475a9cc44ab049294d3063212a8b1727598c868e065988b98cc8460c4c116a998846cc4c2e99a8f51d319227152327ab044d95a4a94b5397d3acc5030b0a74595629b198591913a53a350b29693906262ac41d222346560a2c8192e9b4a89b2e48389d4da05d301)))
(k 7 11 0x2b42455a748e98cc2ccf040a3d07359d241d2b011d290a6a4864646d16237438b92119f052627aac44e96246d9ee9a98255228cc2ce912a49d21495d3012468aa162d61a4850b2746d8c925748408ea3692c42d2e91c9e02b181a6c7487aaa441a6d6225483ac4465079a96f0189841a268b0a92e447ac663530633d5633505cd4e628aade16ab))
(br 96
(br 121
(k 6 9 0x40e328340426691b3dea2c60246c7b11582a2d1211b014aa7c7a89f33e320eb1b3f931404f51f60c72f33e37194b813dfb2f1ea1123eb3e331b232405193d6420fb193d4d64accd16a7)
(k 7 12 0x99a262a8599f190652253e16a892556f010de5b9193d53e464fd27c67aa64fccc25aa6933a0ac5058c895415fb3f4b8928cf4ce329f2de064147a8ca415129f0fa4151344adc41485c4d1225f334fe324cdeaa71035ba5516fb))
(br 90
(br 77
(k 7 10 0x41662891f6918538a74bbec8dbcc9bc0e1a0fa4bbed230e63f92ef31153ec0e4ab103a913318588da4e92c2c93bcd0358ba448c49562978589910e890a19dd534fd2eb17d858a5c7f132449d258c9de612335a64891234d512e90ea1ac838ca7f0fe9792ac60701)
(k 7 11 0x2029f29c3e907093bcd0367a6602405d2152b7098c062674a9d128b04b8d67d809d22029709747ba449e2a839f562162fb162f344c44e6a04f45c4d6f312162dd3589ba493a1e25c8ba38235e685a5c89a2d0f9a9135bc0512ab))
(k 6 9 0x42c4cd4e8581e5128b67bec7a94e859194844863244a2d9ef30fb589722c61a74827e2689226ad3a5162328707f4194d0ff3742cca26e7f07f41a261ab124648cff85ba53703)))))
(br 96
(br 129
(br 128
(k 7 11 0xada7caf058bed3e2555e5ba0c46925588951f69f5b8464d66d2555e9312126a859ac9557935484955ba2c4a9123e91606d329935d2751d9389f33c8e93fa6bec26e9ad35124ea2e322246791e449b49a8af26acf3ea2c92a6a954684a9129f2bd6ea3)
(br 140
(k 7 10 0xfaa31265352d51bec5b94609f96bad63331054988d4f843a2e6628e2688b4e91a8927e51c8dbfc49cd5160af45d7cf3409f547151628292d24c408db051063eac55f0b25a82a422268d5785ca1c51d2713548205f627dd636a0d6211a8328e41a268928e4948dc5502459f546cf)
(k 7 10 0xb729a96a8e5bac50b08d4f95e11d236c29f7da0e858933ec2353e235271367ae4578a33e84fa35724fc9fc1d2a8a8a322a2560eb74e8b71465b9f441526715884a8952c4caaf858b126a93a8c4b882a355e589c44f88d49ae59f25)))
(br 139
(br 81
(k 6 9 0x8f88ca259e809ec13a46cd6028b1ea4048ad6cf64543f87f9a89564c0516f312a235123c47eaa5eb1b020dfaf50a7a9c659e0f554864bd5fa8c9d63eeb)
(k 7 11 0x1ec8b07ac6cfe2668111952cfec945a9c4648cc4e1620c8b80880a327aa2d4e5883ac2c8b4aabc8283ac662614f98994f54a885a556220d9e0f71f12a26b313d51941ac426b135c9ea2c5138cb3d3e47c13e409cc7b89ae485a6b310e64599e26a9d5481ce6721255fa204a5cd616f51339aa462c44396283549163cd1d266fd40c654eeb))
(br 144
(br 117
(k 7 11 0x10aaf28c0f399a16327aa9c3d56247d4612642a74b15b87326a859fa651e65b9faf553a5450c837a907948f513b191074a883cb4fd5cd2c8ca1666494f54659e3d45c9c5190a34a972fd8fa7c328b1275ea324654a8cf24d720cab911f7ebd48f95333d3a7ec654ea9)
(k 7 10 0x13524e8b16e255fa7a8653d6ba3f52e2e414e757ec64f554c6c41d2a33d72266a733dea28c44c35c9cee83a7e020a77ebd44f9624e99f198d87aa747a84fa7632a71524e87ea9deacf27e998a32564e16a7123b2704f5194efda5c0516f31314655e1ff1915e9549853c0480994539524ec65170b))
(br 84
(br 159
(k 7 10 0x3f48fa548fae429c53b3dfb191fa8fbd45183b912a3162f58d8953d516f303f6328b538934a81d65b331fc7aa9c4b8fe935882328d44c5444ac44665a465297ea9d46fb11a23ea37e84494e872c51f8c8a32c5ea28d7214f3305bd74fd98ca424c7551c7d2aeb)
(k 6 11 0x255193d40dab12331526329112cf8da8c4f8cf51889a24f515e9545bcc42c89b3d1a0ca44889a4ca7948b717563314a849a54a344d7221d0b11a44d3acf8c8fd0a743a75eaeb))
(k 6 10 0x19e8919f193d4a5a4f1314b359133d889c64f58d844d12cf1138cc5422697010d689a668dd9d46237154cd013d451a2516f31ea4a47aa4acf919292c60e23244ccc83ca427465235128cb3e26eb)))))
(br 92
(br 117
(br 84
(br 81
(k 6 8 0x86a4c5061a53840c34ea29a869d5271f0ee8b9418d9419192908187cd52f8993f0ee758f83ad043aa2e31a0632ed)
(k 7 9 0x4bd212428991376a7c11e46c4ddab721a32a32434449d4b727e26a70ea44dda07538bb53e1e69f1d48683ac5d1a3b48f4fc4d4e8310d4481ccbb2f12247c843b91f136784f8ee47c4ddaab10d94832cc5114a8cf1db191f64a60e3b6333f978b714176c3d030879dcada0c36261e64a60f0d1072f90b5bbf64293))
(br 129
(k 6 10 0x10d41c5bc4d229f16e3fa8c83abc414414eb4f13782c655f0b096c1d0d4f896c1d0d4652e1fc3f96f0d4654609396c1c85a5b194355eb1082bed1326ab54f923435254652e435130f649c655ecf)
(br 79
(br 75
(k 6 8 0x1daa312933e46466362533383ac40db3558894bb48cac4cf919232474b8fc344a63e26a4b687074656247d9f21)
(k 7 11 0x33e6a7698c44d9e2869ac4dda7b12191a3e2de261e74b83a4c679da2865b91f7ec86c2434fb47e9e3b4b1839cca7a26838612474b09e4d4c3137688cc848cc4d9e0ed545339cc6562af0ad89839a6b137690526b1367ad4869f64d626224ad465622330d0b74661b1b0c1ce633170b79ac4dda15b5112645d12fd10d9cc663ea3))
(k 7 10 0x4d4fd2167e9cc2268939ad4768a7a0e9141abc296897e91f0ff312731976a8c44dda12f21678930793f96e911e648d1f31a5d621418cc7c9aa32ed51889aac90a5c878812327ea4e3e4d42830f5b914988b748d35daa33bc3422485ac489a96ed558890c6b14b8a789698e0eb12262166143506ed10d3090a93578444937ec7c3f9fa252b786bb54695))))
(br 81
(k 7 13 0x9f03ec0489bb53e7b1621fd198094f465da6d11d8091b7684d6270103dc9e2625e36ed0f324e3fbee0224f1b76a061a24e6b1f67f127898ad8dbb53eb51197690d44893856e6a52d02898bc05e640449e030d7dbf41fb1b8f879887a227fa250e3a96f1b2462de5286a7efb53844c4c898ad8f94186a331b76aa4448f64fc977d9194b4464d66d5889a9ac9aa244b9129f9fc3683f995193dabe0303)
(br 87
(k 7 9 0x242a919e1e43ea4449d2167a04f61529785c0c153195383aaa51740e1620e9f2a50b4988db3d012164152167c0c80846dd289cd59e9f3dbcc1b49732889bb4b124e0e33c58a32ed3cc5889ac1dda1db1967c4d3e42c85a26cf0256831b748cf89bb552ab)
(k 6 9 0xfb0cf7d84ba0efb42c96a3a899f6cf81a4c8785f43d2e47d0b449077688dcbd2167aac206065384bc04485139ab3d3e1d2ed12776c4c33d2e9f1123ed1367844c6ce91131376aa556b5))))
(br 91
(br 84
(br 85
(k 6 8 0x24c75bb49d089bad270d3d48aa16e90578be93988af83851a26ed1ea4fcee9375a543a5134594628c3ba5487c4dd623f1321e43e26eb868a325299bae7e89)
(br 117
(k 7 11 0xed22a76d348992645a9c769295892949890d4d232bf134654f0d04d1c493588b128d4ef5126434f23b48da461c4a794c34935889d574ed2be55c4991b5f94c362613786c5489bb47e9134de1a7aca546890a4ccc939793324c498937698e26ad20612186a92ed42e261fc89bb5464bd214c47698c163478689f8ee8d0dac998ca52695)
(k 7 12 0x8909fa9dea4a4989624dc8329de34d22a435da8b44c6c56a364a5070a3141899470d44818e8294c4d5a74c5517031d2448f507fba6067549c2c255262551341d15459232528945546094a4d2a435630707f2529386822ce29bc35121271356c5606fb)))
(br 129
(br 117
(k 6 10 0x10b489f4b5216950829fd222550585ab4116ad28d6a89085c15361e4a3414fa8c91244d055690b1e2245922460b294aa744dc4492a48d37471364492b298689b07d399369d28e32b1)
(k 7 11 0x2c48904ac04f651880a668925299c1d164da74808fa4d8a30a38a8da2032341d2a9b4e88a9478388ac950d0a39c62b19216e936a6d6244cc93a50b06d4ea6c489929356abc1de2a8390b7487741e0240480a2ae941d3a113489d3152167522a29291829d29d568829d29d448b121a80a254649474c548690d21a36c962a5243b8db0da3ac41d52258858c95d30b14613f919d5d21f56244c0536b5))
(br 134
(k 6 9 0x2c63689abc1dc80a2440480a2d12ab89840517132c409f8a9f56218c30663abc0512a37dad428d138a856c4dda54c3ca6c7d839d1c8992b29a9a4441d3e4dad444c894fa8d62eb)
(k 7 10 0x464f544c22546fb091a0ef14e92248d4628646667070e651a524ccc71b0a23d653235884a91256d1c44a3256d7e26eb12a2744dac483a4658a555e217251570110b45ba56a217250e676bd44e89d0a348bb52ac90717a89b4aac5d721))))
(br 100
(br 87
(br 129
(k 7 11 0x2c44e8275d721859627d21628e2a13e499b46526c27c93369f5631920e4d89b8a88312e28c718aa6d630d0d6484f645885a741ed468d4188d16a4ec8440ac42349d3da8d370109b4ea162748c88192c55461418aa4e26ad)
(br 134
(k 6 9 0x14e29cdaed15b152025391a2355b131134591b0ff4b26c4daa4388a78d8a5ab6268b8a846d2c29a268b26e022a454a6d62f3)
(k 7 10 0x2449d234eb2023adea3ad5aa320e8a88c8857abb51575a6c758a7405e63b476bd4ad405461d7190eb858eb76ab62642d191e70190a2c56a262327aac48ca4b211ea8cc5c3b5158c818e2b3556c4dd69f11314f212c5e62c5d642c1d5e675ac5ea3cc459263b49375cbc1daeb45c4d5aa9)))
(br 90
(k 7 10 0x81a26ad24a2755aeb0455e6652668990d79ab516a70f33ed621954e3cc26b1586bec7d916a7808fb43486c9440a74988812a626ed2622bf158683aa5c8d9f66d54a9d5aa303a9da53aa485c0d5a4848aa1658c0e4a27c4588b3f8839f4469acb14fc0e020a38a929455622c48b116a380bec25d4e5891545bcc1f41fe0e4b9c56222a1fcf69f80c0e1a9b)
(k 7 12 0x4ec0c49885a2a4ac0d36a90f340d3a0fe8f9e48f9038aa1c9554889bb44a8a989a753eeb07f8a91b44c4ec0de213e81a2f151139a9312629544e2eed75a8c819034d8fb24c0713f84bca41c4fe37d1ceb0d81a6d521ea80c5d0306d869eaa95184ec64f513148a547aaa42a5ea26c7f40d5aa32268b907136912b662051d6e364a64735147177a92115290c8c8991b48d1376a673513a54547178ca7dd6b1)))
(br 90
(br 86
(k 5 7 0x1570d1134894703076a062610f1121ea89da818d88f2268886998a1dd6a9)
(br 68
(k 7 10 0x8b2ac24f1380a8c4595627e75bf546a90a38ec0c0f346d52b125dd63cd163ec1ce3675ac454c4d562028b0ab1d6263ae6214e40c971b12344c96eb58aa43ad52246eb08b54c6d4e8093940c8daa48d8f72789a05470d)
(k 7 11 0xeb3cd13488fb58cd53e24e7b22c28d3a489627d81c943cd1624e51c4cfb0919abcd3e22c3ea8e07010f345956518eb1e681a2648d3744c8175a8c1948151a9d5223ca711ea91523ad1e1d7351fcfaa311b3b8eb54aad630d)))
(br 84
(k 7 11 0xa71172af2347c341579191746ea689a9e1a891d63ad4e0a7a6a1b1b1370e6a72823cc4e1aeb44a8c8688ba36518e64e6270d44aac25a32bcc2ce9fa2f234ebae3242cf37481d65e4fd7b918a78dbcc4d53f51d378da3e4d56b8b93729cb383d05718d5e6da88ea7191bae1a9b)
(br 117
(k 7 11 0x13551c3453d3f55d064c899a0d2e44c8351c64579362327d5184193620d46f54e88ca8d5a0ad51838a0d3b1981848d06970fe20c792729b9b632a31235792e9b86a0456838844d468544c3444d46ad22e55ca391bd66a3d448e1aaf4d891a0c3eabc4191589a8c0bf353e89996d1e15791a6a7141a76329f)
(k 6 9 0x28e3679a7c24f0146547032064f82d90346e6a0d69f8c9f5461254ce6a7d44d5612f27f232729f8f31b79c3446c93a1b2379a7d36af))))))))))
(br 92
(br 129
(br 125
(br 103
(br 84
(k 7 13 0x86a327b25c1128c90e7525e5f10f079683ad061a29f053dc3ac4c3aa1d5a224488e23ccbc504e2f711ba0c1447a5e8da1e3a9323a44882c74e24bc7bced134787111daa91da7a33052faac414f72f88cc153e21a5f2c62fc14fe4bd0ebb)
(k 6 10 0x2349794f2ac47ab62658cd44965e0c74f588b112556cbea215ab18ca5c4a53e102ad2449f25e24e27019aad420a9f92a32c10f24c922499354652e24a534bd0717cfe4d519439193dc8cc153ebb))
(br 93
(br 79
(k 6 10 0x14a449832711248ceb3e8752987535d3c1d618e0e754965a28c44a0e9125291bae1ab112d474be24e6b12d4897d1248d36f720e48c3ac1e5ae91197588160893a4b2d2869985fa3c751305)
(br 63
(k 7 11 0x20e86a4ab3ac44489b17e7e918a8a6e0e48d2575cbc8395ae90612d512465d70513626c874b94a2c7670c625cdc4d51148a1d1227e91a6cbe232b144491a522b65f517581d5294dd0492a1a4947596ac448d354955a4a61a57d2f8ed460e95105758eb414874a6ce12a4a5364a50f072824660a86bacea20e8ea1b2f20ee9414be4fd2323a979d243c1c97baea2a9)
(k 6 7 0x81102632a27110254a1c9fa9e04744cfc74a5f074393c2644fd368cc15021c46326c83841d6b2d9faa50e5f)))
(k 7 10 0x20e4792d4750d414bea926a9681fe8f2986a32b112f44cda47583011518883faa454a4ea34488f4b8952a54a27c8eaa582f715f41d3e6084ba3b612b475c1d520fa9112e9b1924fa8d6223a95809230fe25c894fa8c419461571d44b05eeb7)))
(br 131
(br 93
(br 116
(k 7 11 0x97a46d32a28d85f1fe46ad23648501ae951091a8c6c79c8d5b351472d6825466a0eb4113f5191943546430d0f21dd6a51c548812a495574ff4113b12b513f83e8cb7108728d45221c4915acd6361514d5454d97c5bea27f27e46ed0589fc9f0eb1105f4c8549fc50cfe9b27ceb21a393512a3ac45db2d)
(br 134
(k 7 12 0x4fd4794d443f92948d2d48d041fcb5a09472534148cbca3a82a48948f485a885b53669d05350ba3acb5514892975ac434e9e948948921264fca4be0952a71a7f2baaf27ceb4304fd8e8296c668e48c1e48da3ca45799e10685a7d06a321)
(br 62
(k 7 11 0x50443abc4b90e1265d14a498932e90f3522260901244f243a34ee1828d34d2b2f11ba0a4a5d66a24448a54489dc9fa2ac434c2d49f9487f29e206be5f80d0e3a4053513580d0c5794f15f4380b4ebb21)
(k 7 11 0x25e90a528d1294051b251524d83ad1e424a52b2d1414d9525052d4abb4282649fe3a1db1d4a65a4d52d3b5622041d51b114d44388d194b53fbb421d024a8952a4eb2d0fe4896a1fd2b1d15a1dc871227f76821dda5f10e2a495969da75889665e05f23275a3a532d0955793e174b515e951ac764343))))
(br 103
(k 6 10 0x15e7b12f242203253fcd56a46d5e0f68f43552932269092f48447c4e6a175822c51924258c355e44c90c3552ab12d1f50d3d890c6d2614789a3d56d3)
(br 105
(k 6 10 0x23a86c852f05ed1d5e5594726a5e9479683acb5d23261a7f17a51cdaaf4dac42ad26226a19d2ab1d29b3f8499647d3a4ab23a9092174a6d5e06d579ec9aa3a92a6c74a4216f3589aad1f01)
(br 87
(br 118
(k 6 10 0x129054cde8218e6a94a3b1b07f5894328e8f89820e8f1b4b5d2ab12f56883a3992eb06d589234bc48ca5260bb13254790dab19b8911e440ac5929b)
(k 7 12 0xa1c756d0c14ac947594390c3424274a4cf603e9e48d2deba484e9a39fc8ea4d5606d204fe499e49092695242e94dc048692625a5e94786a0dd6404969195e85d121b29842e9b436d461b4728e51d7a8f5584ad1c0ea3c9768f0d0eabd12d3a4121a09d4ff0da39b536b1))
(k 7 13 0x21aa912a5f1525aa3c47a5a51e1a23d2eb1126569212432512735468176973544d2126ae927c909b4fe2431926a8d60c0444d2227c404fe47c4c404fe1fd3ee95a84d51f136088ec351328ee954bb452d1b1d2ab7691b1da80aad8243486847cb50d48ac496a523049189bb5d6b7)))))
(br 137
(br 103
(k 7 13 0x20c3b9065548695592d3ca9464f647a7c5687688f46a7d825250d4844f91f2715a2b64b355a87b2326b57896a1a7554a4c5a89dd55824884fa254f1828f938c110da7abc3286522416d129f6089f5a9ac225825aa3c8092540446d5582779a896b06323b50d1da8f54aaca7a8e1b4bd2b499359192254f2b440480cd490d1d1a771473a9358091112288a026d56a3d56d3)
(k 7 11 0xf74048f07f3b9523b5012dd462dc568ad47bdda6a515e34c4fa35ee27c5113e650d68d8088308daaa6a6b03ac9eaa53e5a9aa3c9a8834688354abc47897a8ceeb776b049284d8ef5528f0d5b89f23cb703cd1e1aaf5883a9fc8f12f2a53522941245472b66e26d92af07726648a3e52324ad97adddaeb))
(br 77
(br 128
(k 7 11 0x5455f2311a76d5448da61b55e8f27e5189f5d88f48da657c341b52e48c4951dad8e9486468f69874a5d2312f8692148dd25f24274a7d7643458a3ce9276434e91926b97da44761a4d5d33f06b2c52f4896a144ada8e859b54690c8d5f4f10d6496e2d4bb5284351d52a7c47b4cafad8979d2b50869dc8697e5e495d2bb25e74abe7f43)
(br 116
(k 6 9 0x121496a23abdc1b55eb13b42430d3b54a2a30d3b646bb15e25c69a94757b886a957620491294579b5622eddb43)
(k 7 12 0x34c90abc90bac0f35b48891d1cda698083368b73cabe6f2975ac450c91bcc4093248ceb2fa08eb0ba3acea91588f325d233ae4227d233ac4b9d7439491b09748d2248d2975ac47fa8c9194375c86a2bb102488afad92f07597abe462bd2375bb42432f5066e2ecf3a192f253434b84bbfca50af9dc9c2be771dad85189f4896abb2de7ef7)))
(br 71
(k 6 10 0x5a946893acb11d6ed156adbdccf0ad69a46e910d2b4d65195e12157c8da61b535156518ab34cda2ad1b5d3b5822bcd309769d6c3b8ab34cda11335468559a6b58e836a8dda8cb068701)
(k 7 11 0xeb1a6b115257bb455bdc2827bcfd2f2f8a37f94346ca314346d2ab14852f3f8589294abad5ebb1353b4b7609a6146874bc7ba429797c5294648e5e7f5d8ae897cd55a4bdda8690b5ec8cae9dac157c04698ff5197657923b08bb176a505f5dc8d5ae9))))))
(br 94
(br 105
(br 128
(br 77
(k 7 10 0x52d1307fa193b8fc84234aa2463d25d2242c3449d190fe4bc85fe0fea30d63fa554b19e3fc864624b4b12f21839275744ba8c0defd4a8a0c1cfe51d2c1fcda8399e2052f218fd4c7b8f7378b12466b57886a63132bf4341cfe4dc90cc489c359e20e8107f255225183fd2cf77ec8e3f17)
(k 7 10 0x1ee910cf12a489ae2652e0e18c752421b6266b47abc35835bdd2114335ac63e83a5c478772b54f0fe2648fa14ee47c8cda0ee2bcd63fc4c2826b4a8fe8cc7cf610b4191e2330b56cd71f4ba8c909eea193129b21121a6ade3e4d40da309de6b310879dc8f9a8775bd362612f2110a2147faec4c22677a388f9ad2e0eab))
(br 131
(k 6 8 0x75a5cab12a9b122214a94db3c1d6851d69141894a3e2436741bad2e1e6a3a5d5651c91077a38918fa5d36b1)
(br 137
(k 7 10 0xfe48a6cb7122568ea2dd1228c2b5467f2dc244d6af75c2c26c519174d9fc41936af75ac45b83b91ea30fe4851e9b9182450f3ba8c3f8de9b2ddd6f70569ea6b4894b2b5392a44c90a548f7489dc759221fc9156c5d36cf)
(k 6 9 0x3ad230b14db3c5587719e3acdea1c5d36f712e26dfe1eeb73fe9a136b19199e20cad2ac568ff204eea315a204b19ca6dd71f051c8d1e25d2312191a6dee67951272a5d045051267d4c67c863ef5))))
(br 87
(br 117
(k 7 11 0xcf11a56a9c2463d4b5627ba6c27254c3428323485ee25d63434d846c354ef5106798a39479a886d1dfa8326d6307075418b712a4d92275358990f68d2529b53810b21a188186a6c4d8ad27d6e6b7b815a614f89146a0c549314350a9b6789f135839437a9fc359070b26d6313)
(br 121
(k 7 11 0x1563dc4c8cc1c51a6c89c2c4dbdc5592389a0e1d481106409b536b111341913127899633112142c342429aa4b012c4da4850ae94db3c8ca0a74a428d8e92c4cf25e1642d235185491b170c228c2891ae944e6a9198cf60eaa928646e6246cb1405d26d24280a1536a7)
(k 7 11 0x13750c45d3f5894390c0454436c04b1a1ba4859620d69f7b8749b4852459e26a1962e85117a68f5aea6a6d80c4c3d54e50c489b4538832b4dae9233018585ba3301043e6a6580cc48589b7b8a6aba18e6a651449390b1980c8e26a3147838e94047aa3c74a029b85826e033113580c1e26ab)))
(br 117
(k 7 12 0x26ca91515063e4d9f6f713644d073fac489913858fb7b92153841d3efd12e9b083569367aa26839fd63472265390f3d44bc1d131134fbed63352263994644e1612f48d2148d0d0d21e4f95248c4c4893efb7badc4d6267d91f44c8fa2691a3697bed3644cfb09f898e6a71ee828f7868891fca09d6269b5484dc341ac90a0c97a6deb1f0e64d8ad318fd25f3541bed2ecf)
(k 6 9 0x12e12efb20af31f61fc910cb2189bdd36cf082cc5123cc5bc4c51cb744bedeeab0fb2de021eb1f3ed6221a85538fb1f6145372313f16e9f7da5deea3))))
(br 84
(br 125
(br 159
(br 103
(k 6 9 0x318e6ab0634f8fe43aec4b4654644be5b333aa4c4992e4388c9d60a2acbb24dee7494c8290e24c7375a9c29c7f1e487978569d60a4b5d248dee9b)
(br 93
(k 7 10 0x20a529054a51a7f10548d2939a7c3cd126f0c24b51294a1ca5a5e3adee24c9798cf30f383a1d5a10683ca451bce1b510a2489056093328b071053fbad5a504519d68325f078685a8a7519064be66892664cca720d46c112a979d24cd0f07969d4254871e8a3cbce9414fe1d4a4a0e5d489053a52f99897ccc74c1d6a0a096a9394cbc94bde1a5f)
(k 5 7 0x17c5b4bf050ea3f51274c7c74c2c20c9f4491f30aa22672d434eaf7)))
(br 134
(k 7 11 0x12728c898a353bac20ca3989d63ad312528ea3d2f282a3a7d56f70f70bf29988f32ac8390797ca497bde822d45187b94729759bc41e527f1d67b9273ad2351a7c83946ffa8aec5d81d682eb8992f44deecf)
(k 7 11 0x2dc55c2c75a9c112631129f519d204dada25074388711da0a95232524f90f073aece0fe3787f4bc31c1d0ead25e9189583c76a221c529513185d55883ccd0f2f23ae92faec569564b8569372f3a45f8d856cbd137587f15a8726c4d85d2f85f43cbc99a3a56ba576cf)))
(br 137
(br 134
(k 7 12 0x2b6af09b579a6a709143c9f5b90f0eeb749bac10f55d05d71f262698a3cc4a54d843cb7988a39275f2de828910f30a95564c4a38a75bca452851cea9b24d5e12675558895bd05d6f707b95e1de1e8daac318ea558aeca56eeba0bb42bc1de8f0f3d9a61ee699d50f5581d51b3113e1dd2647d05d63dc7f1e7210ed1e6144f275a0bad36cf)
(br 118
(k 6 9 0xaf07b3199eeb19e204ab57cec2349f6089f07746a829175adc106af29d2903ba4eaacf758831dc759828f55c3c0f2554ea5550248abd362448326a9f2aa757584499e910c14f877aa9d55717)
(br 86
(k 5 8 0x893ac1128f6995f0b1ea98ca4579264d9a675b3c3dd367589b2bc8593675a9da634c3aa6d9f17)
(k 7 10 0x15594a9c90bdc748559dc892763aa6eaacf15e3ad6e8f88fbad4e7b87b34c3a87787aac2261e3abad9e8d0af2de164d428dd6b7538ab2167588f1dd564dc85ee4d44f91eeb34c47aac9095548a6d9e2bcab2dca72523aa443b849b3ca647b045b86512677304ea1d76194c851b4d05b698f5948d38f8d32be162ac9b10548a1ed3678d342c5299e22662ab19e27d3b2469899e758ba6def2d))))
(br 131
(br 93
(br 116
(k 7 11 0x96a040cf3b8ca819084fe1ef34ce826128e91a6648cd38ea9a474f309529c8796a9b339f85b68e34e3f41869d448d3f5692107f2d6829ac6cad8b5144fe4a93f2386d444fe5a504998915acd63616b414d646ed)
(br 144
(k 7 12 0x3cc969d5331237eca47ea9a1e65593e6123aa69d68e234751ea5f94820d351da8d0c9aa5a7e94d3a8fd53666536a3312ba968ffa685f28ea1ca5fb1f29aa08755754d2bb41a3891a3a811d627e7726de741a894748e530d)
(br 151
(k 6 11 0xed75cfd1712646abca727e20c638ba1c3ce7e10ef38bcc4768ed1db119f9293b62e590c71f1299890f34c5abce830d)
(k 7 10 0x4cc1dc8c949d63f66653122ed117299414a526610e609f9d4be6130526af21e3ae7e8f894cc475d4541869dc4cced28a523cd33a0a1c578a1cd48fcecee22440a22751d75128686bb5363aca8896a834376abc919263aa6ca88eb43dda2830f868499863e774a8a893376d0d3121e5a935505db0d47d0f4b))))
(k 7 10 0xcf286ed25267c8426b510959fd05dae910f5592122ee926d4e136af67bcc7ea4223455d061a4349fa1e938f83aa4c94974f35391f1229512624d6f2f76bac5061a0e987d048794743ceb2121a3acf51d70d90ca52613621a5d21a8d75c84544758d936e95388691d436429b08d11aaf21a8ea4e3624cf62450f12675558ad25e45e5a754dba59ed3))
(br 116
(br 77
(k 6 10 0x3cc52aec1a679a9ccf3695a1c4391763cd9e5186d4447da625a56a3a9085186c8d762b4485e70d1a71f679d45362e8d816b4186aee46ed)
(k 7 12 0x156f73b415b3f3b50b3fcf6236ed5287fab47fa7eed91aec69a2e7b9da2ac7995ad367a3c42d563dc86a4ccf698a307549d3456cc4a533d2323a3d61a48c43cfd5a835dc7c28e1625c8da424ce2e7b1213db3de645c23616772b447e169723685c8c8594f298ee2047556b3da62b41e6814fc8c4350a4f9ed76a7))
(br 134
(br 83
(k 7 10 0x24646aecd30bb33de64c48dd6ccf69a1c919a62eccf7990f2867726d190a1c3ca633c49c7e324f75c844d90f5d897a1f311035b6988116e49a6ea1ca51f276a19e72175bdc15b79a04878ed8d9ec0a29b20d03235d891c7c4dbdda609330d042456e5111b1ef37486823b4a8a831f8ca05d6a3)
(br 143
(k 7 10 0x1da504ed51c6c28248a552f1362043a9bd06a391aeca088f7b847a4e421ec9093743037d0e42835d99e4ed295049b0de8324226e24e4277a0aad46eb0eb075a4cc29525249a8c43cb5a693b4a5d6f7a894b2973924cbb146eb1761dd5616b4d4d8ab75bde821774d126eb33e42d3)
(k 7 12 0xeb3b4255211fea3918ed8d8a31ff2175aec699565d9d6f70f733de633cf7698cf28694a2ef775a3c75857c6c4a946eb76857bcc50ceb262759be2ed37b88d83a8ba6f27de6890f7485a634de6a50f33b65e3f4914a876d04ff519514a64323090d0ca315ef3918f78bbad76087a0bcc759e6f71a62edd6282a89e4a8c65e61d723a7c859e9b)))
(br 143
(k 6 7 0x953dc41a8c28d4e998889830541aec3b5d6146a726c91a0a835dc5c29dfa294c15d81d65ac16985d94e8d1295dbf5d721)
(k 7 11 0x41446d235dc8491a42f71ee34d23949da1a68728c90bdeaa9b1e669917829233ae424fc76c3d46242eb7ba9c859da22305485762edee34c4155f0b1a6f715a2bca321cf77ea42bb15e5d9d6ed4dd0c7582b5133714649d3c69d9c57c5e163acd37b891a5e8bbadda1a651a2f0b242485179bbad4e8f)))))))
(br 79
(br 93
(br 125
(br 134
(k 7 13 0x2a2f546507309fc9aa46eb3f41ac53a88f541e6a7e92923694a47514da444d91b50c7e94c3f52a931faf34488ed460f4b2368384b8bef52243cd1291a6ca187d9aaa30748929133237589925291c1dfab10a61d7517a84ad463221ceb06391d3c35c9c93a32ff44a8c7a86750d362865f4764ef7)
(k 7 11 0x1e4910cfa7a0e5d1073f9d641c44a0e53489f4fd11d49c79c8e9e8ca8c205013c84ce3a96d04c246c8090794c8c8e9367ebcd224cc5d2667588394d227d20e8dbf562122f5053318eb35a24968fb1951d9c8e8a61fb4919e79c7429a635192779ccd123f4a53accf4d8f383d2c33e5a3e84dc063a474f348e0ee9))
(br 131
(br 144
(k 7 12 0x2327ed8c58d271b07d9aa322c2a7aa2a697dfb330a8cd69699bcca8a324a5fa2635126e98bf519b185451ab1cfc46aa34b7994d14f3ecd5192623ebf666531637593f79a469b21a7e87f3e8871e51a2547d1948d43c5a91a751e6a70fa3c92d436324347d389354a5fa5f2792925aa6cce3e444a0a6aa6ccc2ac7539d1ca0a9b510951f4be4bca5d743)
(br 116
(k 5 8 0x247512828ea3e91a5a1da9123e96a46715ad0c3f8ed4896a12301798a8d147f2d64735)
(br 88
(k 6 8 0x1025598bb499a472d23e3ebf41d72d3f41e48eeda18fd3ad231fa48ace244a7333ecd41fc3a8f32ea6d2212da198450d513897e1e1e6b1c6496d0c3ca6dd658c4b523432c647e96a8c8dfb0d)
(k 7 11 0x1ccf326c79a66531227590f918630732c8fa53998914a53379cd43c8eb18cb1a4643ceba19fca1bf4c24d5433f47993f398f329a6d230d1e650ca1a469b3c87d2667ed0c399371f4a8ed101799f47690f80d0c79a1c76a023b5013ea620927ea3a91a1f01a1a566a12b231e7350b53ad0f76d0cfd286798612452a1233fa87411227596a9b3cd461b4b))))
(br 77
(k 7 13 0x24521294e907533e6e3f4eda1a3f0d23eeb1227b845cba4cd0d1f58848d0e422973548602203431017e822696bad0d1b48a540f343758917eac49b8eba1c861a21a768a34310d769e41d61a1d49976ad5d323122908adbdca9a8721809d24dc551d6792d41ac6f44a3656c9591a461af3)
(k 7 11 0xc190bd4464fd5189dbdc9d8f5a0a5321a1bac0eba59d34386c8c7b87ed9d19999d63dc91bad337a9530fd2349975d0c195fa3f69a305eb339084ee86eb2867e8eb3f5123a4fd7aa3323869ac7b85d065a1a327d2364209923e3ad2332a45fa46c85ea3cc3cd237ea86132618cc8479a86f786891d0c3d63691cd5d2a7))))
(br 117
(br 134
(k 7 11 0x89a9c8fa6a26d13a3ac4f71361368fac68689bb446d234d8f77d858a6c17d627b9ce863dc278e72925298bb626b71da47d627b8fb5b8fb67a5c2829aa62ed898ad26deeb528e44dee1123f48f589763e2331f768ed1eefb5ba8ca18ed272f51daad27216343308613b55a2c69e8325a94a8633d29286b19ca6e263b4a5ac60eaf)
(br 144
(k 6 9 0x911ef43266a198251899b3d2f1f1195783691a91304e614e33cee4dd3494a3e67cb6963dc1b59f3526c94adc608cf48a36bb1308f8aba190697588a5aacaeb054f07)
(k 7 11 0xa729625d630714e28c46e8e25e66ab5888d92eb167bec1843e9cd56244af0831ce8eab5890f11ab72c4559825aa9e52167319ac1076731984489823084d9ea98a44e6b714e1fca787aadda131a5d7c7a95b47060a24ed3dd9c3e8713685d1063591e6d60879a0d5e6109b558fe768ed5a8ed609cd9f1323e23f4b2c60e1cca5a5299a6239a34679db1904f53967768672964cece0e671a79ec8f67cd62717)))
(br 87
(k 7 14 0x1da4d886ac44356274bb60f1b093c05267b99e296932c4a5936cf83bcc404f733d061ec0ff274d4b71db19368434ad3f96e8cc045bbb4f63dd013b5826b5182346b9ac0483ac49385d8c88d9ab3c419193587b33e1a9abb5560dab10da1b61b01093c845bc34daf70f626a869cd2736bb410d929b4e693b3d3713)
(k 7 12 0x7325d2724e8693549e267da0ef31da12eed7494b3a4399d2ed839f64d5e607593bdd013b449c93c3535769ec3b4e70726a2b48f93b3e26ab1272343691b35899f62430726af33ec2362211f277691929b272028d909010fe890aa9c47f87bb4809da8d9ac4d56c123e4d5e62b5191ec8924e8c8ba9a835a1f3576b062640493bdc3f64e58cd5f61eb1f1831316249e0225280c9cf786bed6ea3))))
(br 134
(br 59
(br 105
(br 103
(k 6 8 0x2367f74a4c9a9134791b49aac3a455a36b142a9c7e8fe2048d398795d8f742a6c24323a789dc863e97)
(br 123
(k 6 11 0xc92ec9b1464d9566d13b518a75d89355a248b8ff9d9173fe864ec9d9575b8fa5ca089b37818485519d4f323f3b0e317408a5a831f4989ba3e47e76a31393aa6dfeeb)
(br 128
(k 7 12 0x4da14282289934b8f9434ee1ea32ec50e1e8b87fd2e3e2dcab8990f47d2723e89aac4ecab8faeeb68909b7fa1e8b88f0ff5f43e27311762a652e3e610d624f5b3da154611f3fd2cbb53849d46898911e46d58d6c8f8de950a2214ea7f4dc8c94a769383f993438b94b4edfe56c919391cc37a6cffa6d2ca59623254690cee3e97)
(br 143
(k 7 12 0x129147413fc3252a28293325462529dbf562970932dd2212293325461229da8c489934b4849dac5fa1134b7fd3428caec4d4b3a6822543092ea33a6a209764976fd58c8c19317a589b46c5d9562c4754dd2e82253213a487ac6870708ba7618682815195648491a76a35389cd342469690ca456d46a5d0526eb)
(k 6 9 0x48d171d258c1c3ce461e72383d3c50e0f0f10744cfe44d07af890c1c51a2690a9c41e42bb12341dfab1a78eb56d0744e1f29)))))
(br 93
(br 121
(k 7 11 0xf71ee9a91a8c88925dfb2f0adc74e24a5517e8205ef5146c3c7587b8911e9be7e11a491d47ba7e5f2947b9213dc48a433fa1a5e5e67a6c0c9236da27a448cc865e123352428d252a8a6e7e235194a41e50a1ea3214f2146d461e26d9f07)
(br 117
(k 7 9 0x2873f23228dda4ad3ccf03f4df4f519ef1728651c3c3dd214187ba4283b189b0f69591929504f714a2955721a183c8a35126c294819dbf4a09174ed0290c65471f1264c48ba7681136914a94315649ca64307)
(br 145
(k 7 11 0xbe950fee912a1fd227eac42a90a7ea94a3162808a3a8a32122a3122b17ec7c25448aa2e956879254e9528a5aa2b19fca6a6aa8c3cfd58c1c3f6423587f7488c90f7ed3c3fced46a714a45d2949475838b13a493a332128625ca5519be9e05fa1c067e3b4528be234a301091769d65e29c97a0e910a23a54aa32d42c652fd8f8fd2c5210fe90ba59e9b)
(k 6 10 0x52cdc48a4258cfd0f2431f1629089bc5d3b43ea224258d363e67bf45447ea953551d0647d0fa193550527070294fe839b88ecfd0fa188d2767f43c33d0f9aa4c4fcfe87d0e0eed))))
(k 6 9 0x10f3a5da21eed1ee87c0626ab042d363e0b17ec7c7ebcc98a027bc4d56a310f49890a5ca094149a8e3e2d513226a37688f3cc28e3f513f5ee29c29e1ea31298990f2269151bb56e3dc7ba5d9eeb)))
(br 74
(br 93
(br 77
(k 6 9 0xa28bb4c31bfc7588d18e422427524c9fa2e813f9012055e791e63189743875c85014c8eb25d028508b9fcba2bc974085ae873f14375abcea91)
(br 125
(k 6 8 0x8d4667e4f0c641d1912f4f7e97cff26e8393748ca3a4707b390720e8c97e5e15a8ccbc48ecea341dfe14d56c0456a0f290a683ace94d467e7f)
(br 131
(k 7 12 0x24d5f671273f12350ce658d1b3ad434fd267f12639bf48da462c4a8a46b653d1f0f2af1233fa198c1d81f52263ad88725367a1b4c469a61e48d3f4f33ad2618c94b4d2e1d4a1bacd33f94c58cfe1627f2bcc61fcaf8b8632345887524cc2489fc4868ea8bf6362453126b5110a1ff6396ac450e53217584a6ce8bd0da683)
(k 6 10 0x9fbfd1b097d8d3f918893b5174fe367f851bfdd67f031a333f9194375abc28dd63d4ad26431a5e462b4a51625295697698fd0c94b94ad30a8ab4f5464fe5348cd45fb231433fbad071f))))
(br 105
(br 123
(k 5 8 0x13b22693a76a30d6970a547aac899065353b4a494bd4a9a76ad47bac7985f1fca6a62759be2e9b)
(k 7 10 0x2b4f3919929b0ff072464d9d61860e930c93c9022acc220425d5a87d045ba451220e852ac759562b4d64eceb41a5c6488b9bd222b4913252e9b58c7c558ab8f9260db13358ff14655c7c5bc4d123fc8794356e4e122309ae468f246a8a822ad4ba6c7c47864cc5352bb410c34d35c4d5a0ff230deff29a91c7c5793744cfe0db238fc5d3701))
(k 7 9 0xa39da7ba3e97089bb4f748adc12676bad1e4047dbdc76bad6ea309b0974d86124e0eed8d8ab1620c72380a6e2623212f474dac417c974dc0417c974dbdde608d2de2645d36f7122464c2ed1363d49b41e5a8cac5d6af)))
(br 93
(br 77
(br 139
(k 5 8 0x20e759e448875c7d4767122518839fc6f7e8a375d2c3cece9d8eb2f12f799d6f7)
(k 7 10 0x4bceb0afa3a5f1b25ef30a3cbcfe0fea34c9e667c8c8da4e48cf333e5e33e3e3ad3b0ff519d2990972be5ef307eb4e5e909d2cf13d4c75a46438870ea154dea30fe379d3234c897bed1b3ad9e9d8793dce905537a8ceb484578de324be9179cfc2bdd61d6753786f3f47bbac4ba8caa33c29a5d0a48ceb2463a60ea71d6af0ba42a5d2263))
(br 83
(k 6 10 0x50c6345c7bbcc8bb4c2d65e0a24195431ad5463f4d37ba24519221fcd330ab487869d05227e8d3438d327f519083ad0cd374c1c4387521475875b1992555188faa23a9864319)
(k 7 11 0x1a6a5099919a6ad1d6277233acfea310e678eb0d356a455e22469ab428d2175c663e8319e33cfe28c7f0fe53a587e9233fac47f8fea3b39ee07f5196a8910ea52ce972327eb3c5a9fa2d5122caa58c97e5efb0a53f84be774334ca8bcd2e0feaf0d343a947490e990b65aa4c26526799a6319433ce7e972f90f3f457a44a894b211a6e91a6309fa0ba6348ac50707)))
(br 105
(br 103
(k 6 8 0x839fcb556a4c8d9d6368735a8f542a9c3ad3b5388fbac3ad218fced069712e47d139c88dce4ad4048da5ef3a986d272750f2ad2d6abc062e9b)
(k 7 11 0x4f14641d233ac7494675ced4e510a326e4626e0e26c9d93b27a8dd6751073ad5a11eeb518834b92341d4e6312e4d89704d9fe72a375c5cad8a72995111e23e974114645e27315689713b3f90f47eb6a34492747d23263174dc0411256cc54e11ea32d8a515a3cd475b3584b89ca8cea4e4c679d0456d4e29e3f3b0ad2765353c5dd64ec2446f1fe625acf375c5d36f7))
(br 87
(k 7 12 0x4dbb43b6462dc7f3b4f63b445dee1d48376a026d13150636cf4dc4c809ee3dc7b33e26276cf839071471919f1b2b68c9ed4e25c9c92e9f9b41d4a78b95b4be7f0124674a421765e8990a46d213cb3c67a5e8bbdd36f31ea8381ebcd3629c8da4679a6c4dc4d9e2870f079a6e8313137177b851c6c51c5c51a972308d26e629ac4ddaeb)
(k 5 10 0x25c8d8f77da4c43d137b89312343cf3b3a427ba5d9eeb23e80831bedee1d487bddd6a3))))))
(br 139
(br 74
(br 93
(br 131
(k 7 10 0x13108d43d0c28697999e621da72f1362669190169d9cfa3b4d30eb3f081299a72fa18a2a9b33123a6abb013b6627f0fa4c42ed0cd33f8d33992f485311419a9da91d9d064c536af12e294fe4652d3f6663f44d9fa970e6419367f91890d0c830ce91a6da71f)
(k 6 10 0x12f12f9d9fcaf0fe57bd43f4ed2be861a6a19fcaf80a6c5693332448a6723a684495a8c9ad0b34e3a29494c8dfa48c7328c3252e28d4a75a466b1329b2226494a91a0deb1f))
(br 105
(k 7 10 0x3dc48c6f2bcf72be9b9fd37011ee5583fc041d4def74d8eb42c91c055f130ab9983a5367f80c1c48cc95894a0d72312e75b2430912a5519560ea41d226f20e7f07ec0646529cc324fe8504edfb019190164a5d371f)
(k 6 10 0x44c83a5c898eb8f8ed226f71daeb47a8c7587a9d30b3ad1e06d80a16a32ac4195a42de6eb898eb0fd5890176aae0e0eb899d30b1d225a98bae26f723a3689748bb451907898757986b91c0536af)))
(br 93
(br 131
(k 7 11 0xeb4347c50d1f4d9e426cba12e3f50e57a0c515490bb517ea9e6669943404a1d4426cba26d0f35475e72f02e922af4191f23a752628fd454e0f28e9fb514051f4dc841fa8348854686fd3b52e286ed3f536b1)
(k 7 11 0x6f4bc97b3caf1fa8e8ad2943f9237ea8cd62b469c7452bf5071f0f615a7f464569db0b3f54679823662f39782250f4b23b213dc528fd44cbc5153530ab686a71431ac519a691c7ea233c6b4c457d0c48dfa8ec7e769b))
(br 105
(k 7 11 0x10119e4049135c4c67c1c404f742e262166b15aeb8fa8c42d3b3ad4641875ac60e9719e3a489897a18a625d47019da36135abb3c3b8a656ba5138588590b47d47392b50775a9c839d24b47f33c2f8fe67ba5ee33c568569fe5aeb3a4908f2748fd58c1e3e1fc8f9eefd4c4a5c1c749234ee3e972764694b0db35569214dd1f7eb3e029b)
(br 87
(k 7 11 0x3a4b1404f71d289c2c56dd23a6163a6027b041cdd1e3b60e2727b9da8592246a0e26eb13542d192b67641876c4c569830b2167abad1e15a7f1da56c2c42d5ae915a3f9fa85c04919823acfe4b6167ebd4ad8c1859d71953a8c90a0a5883abae26748e90eb9c95b136784e4f3ae95a4e65b137b89bbad07216e92aa64c4dda0e6a5d0c36a8c5196229dd27bbcc9cc4e029b)
(k 4 7 0x4ba0c735382192e39a453626e26eb)))))
(br 93
(br 131
(k 7 13 0xa0894d0e5aaf246a88324e691d3480c7447d6294cb6867f16248cf318cc24ce5b1903dd0ca62875d60a345792e184b10fa3cabc9e15e532368331855c7ceed32a2948754a4f228691a5c919014a686af318e947cee1d31d3acf39fa6c23e9497ca1a3f513184a4be7d47cee21c4d5235898c235192be8e91a648da6691ca6cefd)
(k 6 9 0x404ff1d6f7057c05fb231d615f23a18ff25c1fb23a78698cafda197e0225c9697c8591d91d3dd29b1a6758d342ceb969190c9699d27726e9a17cc12954d15d75bd5fb1f))
(br 105
(k 7 11 0x30423ebb07055c1ceb3c9073acc260c7c1d6270b14a5592e50d1f4d84dd1caec3dea0fe3acc13a8eb2acc35d89bdc1ecc1519075793141d5620ea6c7c918931fe0f534d847d367f0ab8f9ad2f011fa26cda2474347d2e48ca516e57bae260af47cdb4b25c25e3f2d3f60eb1)
(k 7 10 0x858aea164dbde26a31627ba0e1369189bac8f852c4dee09189bdc931fa4bac5d6ab1d642ceb478a1bacf33a425e8627e6d25de618e47014d9191ee80a6c85937231015192d23526c1075859ee58a5a4a426cca46bdebaeb898eb1d679ac42ac9b79c060eaf)))))))))
(br 116
(br 99
(br 77
(br 137
(br 103
(k 6 9 0x9d0914eabc40844cd602bd24e1478ca05274e8205a6790f21e66b2780820d3a8111a4ea462aad17a2e889368449b52213b40a755a2369f05d489033923693d5440ab4526da86d1ceaa9)
(k 7 11 0x274399521535d78a242a4ea2f45eaa45e8f15689f549d454a76462a4b70a99cc7c7f0f15a97a54a3c54a7d12f70815683c5029aab4b52f4da2d49aab4204fe4eaf6464e45ed34369032d57b3544c0424d5e1234726a4d61b015a8871fc931d45d43552204a3ae29116b014e836a0480902751234c9027f10540a755b15))
(br 125
(br 128
(k 6 8 0xb9ac65ce7e2d541a9c7ca185ea3c5697a4ebfd4681c9c2dd3a5a94d19f355691d27e81c9444cd57b23)
(br 103
(k 5 8 0x1c454976928e22448115b358dd4c3daa68313a5e95a2745e93b6d1c55323)
(br 138
(k 6 9 0x13a9109d5d848ad4a913abb9195f53e065f1762253e2b4a93f9230ad2a576244814ed4e3e8311a206b714991a06b513aa9a387d2757671)
(k 7 10 0xea6d92ad44b8e6bd12396a3aa91463888328e7e15275282bd91a7449ceaa6a7e2266213e750be992f6460bd9fc6c3892a27513270895ecc44e84192a515ec8ea254c51883445133f149446c60be75226a73129228d322933113a815ec8e3ebb02a4b79dcc451cfe3e1029d1445491217d769909f5d8a3a7e061c51d549d440af646f7))))
(br 129
(k 7 10 0x92a24979274bc9dc95124bca391aec17d22909472d4ad2ee46ed0be388bb92c542f4b528e6a26b5b9385696b15978992b4bb2f6470112f8082a4bd4f846d6aed7fa26b62249292544bdc1c4919389f90bb492c069b43)
(br 141
(k 6 9 0x98a4e48d5248d76ed1154e53a5e84987169c556a224bd4349d2824e62a5046997d9eed5489715d98bb469907151a6cf568bd22292a1a8915a3fd7b3115a2053b1515a4eb3d771f)
(br 105
(k 7 11 0x50c6789ac0424e9cad662eda1c5c27c3a9274f768711025f67817d3e4c43ad1e9eed13e2669f015a8a7bb4a7c04244be80b3d5b231da3c448b3c789d5151113c848e725f48bb445c992727533e470156840932499174485f678ad97c7123a953ac8c6790d4487b22a811028909cd36827507b2f8e2cf76ced5248c29a98a449f3889f24ead12348a63392fbb491c056b1f)
(k 7 10 0x511d49908180af45ba7c2d4bd5b97c8084095d46cf15a1d43f4e8b71c5011469a678832242a93a815e82f9122899ccf28d331f0ee4492e144970fe3e202bd0a2993f8630bd2d602514f880d3d1f29a5e901204ad4ccfcbf43))))))
(br 71
(br 125
(br 81
(k 6 11 0x101454972324448146a24bd15a44c7d4889127414692275227989dcd55a5060255938ad15a5527632b108744962a9)
(k 7 10 0x24f019aab41274555b3580ad44cd3b67aa43dc9d5487d17aa90fa9d1524b89d67bd56248d1547ccf1ee588918a91916248cd59f3b0913693567c4c809ee2a63e2a62a4d48d67a1d5a83048a756e2027bd25355a8f72264d64f012021073b2032716f138aa455a4552322691adc4562633e462b667352462b667191233ce2a15b3599c9d628b))
(br 137
(k 7 10 0x24c9a95ea30cf56b4c7b854963190b1204b6ad8a84662aad678cf1622c62a67c64569ee0fa51225622f4b12a59f355182055b1515a8933da73b0650da7707f91ab42d5339aa2602224b708956b4dee20a9a87d8cac42055ad30b12b6de7bbce2a8b)
(k 7 14 0x931ee2a4ad51e2b3b1ec3d844ad49aa4ead808ad0873daa5ee10649d17230d645a25621f4a315d9d87b93ab491a3293ac44ecf6a967bcc48c4889a9da67a464e49d6a21d523b55f5b3d8488f32fab493a2ab54587f1234555af70449ed52454890c2939ed5aed1021ecc248952cf9d8489eca90be93ad4224cf07b39922ed54848bb56a4542fbb48909976902cf0ed225227b56cee3ed3)))
(br 86
(br 125
(br 72
(k 7 11 0x9da8cab22c6d0b74e9eccf07b3f85d956535ba5447c7f8a8ab4499f132468e91d9394d2ad6e1e66f3fc7f0fe7f9ac79a4689b3e6b0127e16e8aced133f8a907f8aa342c4899dade3e2ecb147c9ac05fe26691a7689cd59e83)
(k 7 10 0x7b11f519768912a41a5c4bb3c4054620c35906975dbfc22b35448cf4c467c4c833089d44c6792333d3a83408b74d4519171319e27c8b2dcda835881fd3e1fd173504fcd517271124bade027d1fe9a8cf19e3f91a891125d906a9888f70955d90689152276a941c5441b3d022044d5066d12a7f2227f84ba266a5558844cd416a891e66a6314340d35359fe0287))
(br 137
(k 7 12 0x19e465358aced1b1154191533d5e19e5b22a679158da0d3ed3276244d613e3a9ac1a6469f53e0d68157cee2a21e8f96c4f91f469ad1222b1934c44922276612451a6b67a8c0b12f912d37b8185e73512227cbed38087f26e9f102870fe9105f40abe2a8b1358089aa462a11b4722b190bad34447ba022835d3c63e8aadc2d6027b8618acd51213217d22d311a08a8322a5f48cd59eab)
(br 143
(k 7 10 0x1db31454469ac4685050eed54a0c455062868cbb4beab0be4aa922924acee4650ca312e1227b25e933335881444b73fc9d9fe20632455531b05ba46767fc8d06bb0cf418834b8ab0cf9da7c8da5cbe0ada5cd7010ab4b97c8d858a7e76833e8589da67a0d1b12e6b2369d9ec2faad22d3)
(k 7 11 0x8da069f3e9226792c8a8890bb40d23153f8f74553e3ccd367cec7b844aecd33cc4484ed6e918ac0ebe202f3236264bd91aee7e34cf36797c0aa22552bb8d915818f733de68703dbb48dc549db3da610248c5606af))))
(br 125
(k 7 10 0xf50d243922891565b92d475522aca34ec7c5596e20c9147552f7098a46772256f0116e7ba021fde64642faa55647c54a244b9524b51f5bbd4819033f96e16f2d54c6506b11061f6323b854d7454cb4bd09f2a4b7a78bd27633232f879bd4710698c9eab74b8aec745baf41d4ab21d532d0d243a7512bb)
(k 7 11 0x3b5531b2362a5eed311934d6254bcc4be462ac54a1d13030913f84663691cfcbebb043922a9558b1274a32dc4c552464895ba0c8c9120be43a0e7e98c6c0beb7448738c93b3bc8d760449ed22a905ba0e768dac42dced2faada71f11913ed3588b134c8fa02ab2f8a30b780a2e461631b16e6b0aebc5625ba2c4384368f0f2631f399224cd011526996f1f2faad1313)))))
(br 93
(br 83
(br 94
(br 68
(k 7 9 0x4bd434647fc2c8c9014dc8c174a25055124701428a0c6cb487396c8ca89079abccc27f286506462a3232a2f3868a0aa4b710319a9c3c2dd3a4286328296aa5f616e5055242bee6a1194e98c3990ea928296adea7332362dc7326e464ccafa665bd4d359890d07f91cd602b5)
(br 84
(k 6 8 0xfb1f687d0c5bccc4e8ea0d50d2b4f5309ec3b9ea0ea42946323d4be102a883527ea33a945372313a24648cf3a3a6c873a8af21cc307)
(k 7 11 0x4e9ec4653a27537230612760e830612bd2a0fb19051666b73ec1d1620226aa98f19fd161690c8d36510fe4849d8c8464aa7d29eaf859012462493f3f8850ea5551c2d211419190b3cd2390a7536970be398c22a62be36799f71926cde41c83a6ca993b1905fb285f9f92f0b40885a5d077f9511e30b15142953544aa4853b19151404aa5450142a6e4699)))
(br 134
(br 121
(k 6 10 0x810429dc9f389154048c95502a524626d0248d3e464aa2a31930a64a18819a869cbc44cd4a296a444bd23a7a0e13683a453eb511250c9126c4dd464648d2f8a8a8a4248a1e512d60ea9)
(br 145
(k 7 10 0x309cc9b2444da8cad2a2ad9dab50554485148921245522241dc9f839c427e0e915ad342248105120cee85528a520451488b7204a8c3c4dc8412ab728a4440a8d525243b93f075acec27e0e13f072b686484550e6618c8b4a42850514fa444aa8d3612a7326c56a455299)
(k 6 9 0x14a831532113ba88519aa44b513548a3f53276a3a6a1450f2d49fc849176d0c8fa2a2667ea312d4896a2d4a58f93b07120676a58784093ea58d83bd0c3a8913189155d2e0ed3)))
(br 144
(br 84
(k 6 9 0x11d106a1a74ed9f87525430a769a7b07b7694f1da913b8a7bb6323b5ea4b51d3b45f53d3723123474ea254c221c439d51d0eb4d269234cd1d3ccba48c91a0d3b07)
(k 7 10 0x2e9da911368c9233cd3383a745369e4b41d6674d83ad448841cfb4d3b476a456a07b294e22ae0f4320f194e8911f4769e691a14838f30be3ec8e329d4ca7c8e9da4b51d05191bb417e4634d1d83985322864669a919027b088cccf355c1c7f85f5580f5368c98cf340a5d3a95))
(br 84
(br 159
(k 7 12 0x144b554c8fa0c768518ea8ca68ad3b6323c4898ed0c3b686286632867315e43a0e1e2b4ed488913b56a089438eaad3b5471b28650cfe0c6ad488ad5a8ad51beca7a3246c56c44fb2f86325b118391d2b482a5a9d28cf623a4465a9123a18d054e9cc4b5f6474b0cb6224743acb5468744ccc2252250cbe4d88ec64f51ea5f15a9115a9b4ca76132a39cc9b0751e9da56a469b23)
(k 7 11 0x89123318a24ecba9103b8bf530ed8da6663afa7641c2e95b15225e6810e24ecf34290746c83cecf32ea7c3b45d3995e7b0f60b22aab41545b999751229e8c9124d1f64bde65d12240ab62a16b1b4ce0e87))
(k 5 7 0x7116c919e67f0718ea143ce3a911da23679c55073e91b0f1a69e72324679c1ce2b5)))))
(br 77
(br 129
(br 131
(k 7 11 0x276892c458c54244c61628321c719dc6c9aa22a18b14468e456772d0ad408b09dd0651d4d0b53b8b52f95f4f3889d204b489d2b4ee5a5034f808872923b52a7515a2754f8a85b286917698e232f0812f52e59c204bdb6aa3471225ad3cbe0eb4712b414d41d4bdb6899535da80876a56a32f3f8b6d1d4f4fc8c5a9325e886aa45493e952f4ea2bd3a4349795e9da894313a5ecbe0321)
(br 161
(k 7 12 0x12f26b4d26b3f0912bc7f58a548695b4853a8112a1bcea075a29473f0ea378bf6940af413e911fca92e9253e8871bd3a202b55ea245a8fe9292124e90d244ec9492c04f22750d3b4e223292a74ad2770d0be9dbb50229a7721aa69bc769fca6a1a7697d52434ed4f83b53e3b4be7929a56a1a769fd2aa5)
(br 125
(k 6 8 0x49c5697a52cbc4a8be2032597d348ca4a5ccb9d4492c04c646480c96a73f06324b539fc544b49da4891404568fe9a1f4ad4c9254057b23)
(k 7 11 0x928992f646276a548e426724a91896c552348891c052506b52a7c919019397d6af3090a9523a49214a878ad25a93aa55443c89d4896b159283c903150be2895e224de1dc814ba441e49d52c84378970f23b49d38a94ee5ead6032f0954952e2f44e90d2469d40a94204bd91c04dea3))))
(br 94
(br 145
(br 90
(k 6 10 0x1070fb4f0fb1f10744a427891f50d6226489b295156c3a96244d8e625f1632501fe6a513e9324d51301)
(k 7 13 0x6f27e86b11534fcbe7f84ea7f433792541d9e8103aaa4a278854d3f2d9d49fa829d408289bc9f0fb350bf3f29e1263e53e6a1e2499f9dc8fa875329e83b3d63450f19f8ee09517de280cfc9fa1941204f112a2f8a941ac501839fc2aa865887f23e5067e8310a950812a90b01288970df4f67a8c0be954e9320ca7f0fe2fa0483a0d5321))
(k 7 12 0x4e96b1f0b58fac48924acf0c6485070709733e425a892b3d460cfa2a425ad8c4fd0267a8c28a816788d96f4528cb598d4e3e25c578bf31102449455a5212fcfe870b1274968620d3549492cbea62a45494419f534fcea33d3a81a293147c0bf4358c949ac056a4fd46fb27e9385a54548686814b89d1fc80ad51228cfb6781036980c742568e80c860ef3))
(br 134
(br 131
(k 6 10 0x3ce5a9113eb51e64f95a48cf327d6a1da792452b69121548a940962163652f8ad2a4b115a58a4506455513b4799daa52c4919a6b5388f31631f27691d44ed4a9dc10238963234ecfe2a642cf)
(k 7 12 0x5299e5abcc2665e2556e798ed4943bc049551854bb50113295909015ac8c25ca554c809123a90140da4204bf3f1dde68d90107f4cd94a7a7e4fcfea90be4fcfe952a24ec7517dda2c42a90aa52d602771e64c8f326522b48ed133019096a9f91d0c16b4d4eccf698294b1288ea7729a1449f4ca4440906206024aa8c80ad6471f))
(br 144
(k 7 15 0xa1aa4950b74ac044959e2460ee4fc8cf347e0e679d5532d16a0f73ce5b49255525d07f1dc9f8da169da9a798af27d325a8ea13e42a94b5809f40be4ba56160511e4be4b93e959189f2d45493f230be12a389fc6f2465f5493ea5a1bb4439e646d433cd2e40429e9f97d2b439191f6784a83fa699f230819fbce0e9d)
(k 7 12 0x249011c4fe7d0e244a031d032bb49d99e5d0a27d48ac441e5a4554d1e7073e92341ddab50b196891d0cfb2767999f072e84893117503155692333c1dccf91c1dda0cab12463cca492b23489233ccfe7512b1d2462465f1c5223ccfe3cd6a50e3a5d1f641de650e469d0f38388fd4d4348cbe67ab67ea9)))))
(br 86
(br 125
(k 7 10 0x19e4a9dc8322a2547fa0d1267879b3c446b68920e7725483912839fa1c1e4835152e518a33e8831073328d0ebd11943927152879792708e97a1c2a66e80d3cde2448ca6aa548c4b94d52c9c4aa1cff03)
(br 131
(br 129
(k 7 12 0x23277087418a93bcbc3583ca944d2550120ec6115808914a9ac1dd4a0699ac6d2348a0e764d4769035f4bd11439fc918a3937a6c652378933247451fd0216e3fd04c21d4a7aac4bcfe87889694b45bcbd2328e918879ac6c4b6be43957114897c12da3c65e24cc2ed143cda5020ca969352ded3154894750535282a6c64c221e22af)
(k 7 11 0x30902af1124cd028726617cee1846541a44225061d441a1e6679cfc4d506162809fd35918af0774fe8e809fde62dca9232225073f06158a033599af427e5f3f86997caf878afa88af15e4392a1e4be7f15e2f90f0f4082f9fd62106919e73516e184f34a95247cc647ced3bd0cd3057a0cd39aa3e91d45230d))
(br 143
(k 7 8 0x14951a1c91a769104096f3b4891143a0c48946122d3123234a8911a681122a9419492545290e48a0c12b3b5b89169c04ef0d1234cca331899a5ca3a98a1a469728cee184a98c242d9e990992a8b730a5c308aa54a8d06bd)
(k 7 10 0x578894898c871da3b4912f8811ed5e46d0f3f09f97cff918b128c2bea2918dc344fccf19f1d858898d85f3fe46bd0fe14a7f9d86f4391915240c5452a461529116e818acbc2450b8da4646d2376cfcbe2163f96f230c23f947197f89129454902204a948c555f03))))
(br 131
(br 129
(br 87
(k 6 12 0xa0d142f68a3b5233512d058cb4bd9ba9a4ed168e162bd2746199c64a084b1865e4be022745e9868e2a2a38be6154c844e82de8eab969db11)
(k 7 11 0xb727c23651589fc4869a8687f76a942a65e34d2e4bd6e4bc58cb4909e65892d3b3f93b4fa448da3234ca94465e26b1b485194f858ada6b3fa1c13ab72a5514068a087a7c6511998a6a1a76a94fe14a5493a3b16ebd908a69daa92749f135a8c6d2113a76c45225f))
(br 144
(k 7 10 0x1192dcd3544918459fde68ec049115e2bed24282fa7c799a6af30a64888ee1ccaf266872665f3081868291c36a2a90614066a133579e4818c8578c3335baf4a088c9525bcb45496f4d998971dc9f13e4bd345baf64617d192a5e69d)
(k 7 11 0xed3ec4b6233323af3236536467991b34cf32233354499bb5533527e20417c87162af99cd4c63cc870a24fd194d4be43ac44d5199991d4d51979abcfe48c57ccd6ebd0a52a4a89c476a041dd52b115e535554b5515887317c8754984fe50cf34bc34cb70e62faa68323017cc2b1a3cb61e2a51f3b434d239a8799a75996ac415e69cd63691d45230d)))
(br 125
(k 7 9 0x992acbe43cb4232b1a6a5a21cf38e844443d05131d54cd4534fa4654f4b89d0a99693a874494d5289d24693d3c1c4814ec64bf0313e26687448ff2467f8b12050e634b87a9244095629f6958c2c40963192f8970ff4b9a42068a9997d6ebd)
(br 143
(k 7 10 0x23269d3412e632de661fe972dea60a35bd4e46bd0a56989f28c9991c345189dd34972964227652b4c2a4c251c8e1a2244494b192a44363269a5c5354a8697ab7a9888ac4a50b17ac2c2f9029194b1914a4450ea9089464f52fade7e830f14c57a8691d4842c68e515314096ebd8585bc35a61759dc3428cfa2048939af64677)
(k 7 10 0x464529130b2a67e87044ac5220779190d0eeed8d91981ced4a7f0898da0640d239792148c2060691c649189d434ed8dbd67e5f07f3285194b032a2b1a7f238c84396e911522f56f3328d12ff0f54654aaf)))))))
(br 94
(br 87
(br 77
(k 7 10 0x4cd445f44c3cea2a73dc85829d535179a26cf1e22730b13f85c749f9ee41c90c4c486a69fc959ef340a744fd0733de65362648525818a327f4320e3f9256793af320e297354859f1313b0340c040da3e86d32c2c1b5078d90781d1d0640c1b47d67c4d3e49d2524e92c0c0fb3567c4e0224a6d083368fb470da8387d679744fcda56d2e8385d1b47d0da6567a05e6b1)
(k 7 14 0x16313022cfef35889abce03072267b844cc283226a367879c1c4191651c4e02ad10181858cc62621e2671979ac50183a3c23519679192b4cf8d9193d4ad02b4c28d409ec4195a464ad9ab3e1642c46b3c25e362b69733e168310246d524d426af54850b308a7c2d078093a813188115154cd62e7b054ccdea4c5358593189854ccd0183a2de6a7))
(br 103
(k 7 11 0x9b0b127441d3af34dbc429de63ed2314ef312d504fe27c32bce43134daa43dc3ec9c21e6a1f5030b0b12a6762c43ea0617134791b2327a873526463d43ed3e6b0b5390142c54840962f3404c6162ad13b9ac062f131061230da32ac69f3580a3609ac064f4f79bc536a3)
(k 7 11 0x44d071015abec3dcd248c85bc4a953a8c42cea8080df23246973abdc91a7e2ac05464049f9474750191bdd3a21689a061cc971439aa4b0380ad5129b1014491f0b751bed2e25d070a72543aa6d2eb178825c9ac1d4e1d47d4dac41cd03a390b44e1e26c3f92d27f254dac5e621679a07251e699a0611af340e2e4ce273580a256a10e89135858a39d43fa2562113137ba6d52ab)))
(br 91
(br 129
(br 77
(k 7 11 0x10b092c2dfea320248d2f44c31878a82909b48098e9b437ba740ba3ea44a1a0e6d58836d341b62b13243074eabc7ba2a41c4fd0ce23dd153b4a39224fac69213ef742e4a0ea449628ad1c5693ef78991509f919454965efb27f4324690c1e02b5)
(br 86
(k 7 12 0x6995611669c2d19a690b4ee4617c69cec45abe2a4548587f8ab4c4ee2aaf41cdc3d8af459154ce764ec5a9225f55c1c1eed33d9011075351f333dc9794a5787727682a3d231545880ad447a45571301fe6e89c5552226914056afb)
(k 7 11 0x122529dc58c642455269a24405121ec769ee80a2cab52c4cfb12251d622bdda48603071126988955885c669a1ff0b2033b91844a44b0ad452b4caf8a93b112ab0ed404f73d87b2668b0ed48aad134d20a3b84495691b089f51e3315898588f72c3154887722602b57d84fc544589155a76ed0753d9f69d8a915eed55d1c4bd33458b52be76226b555c060e8f)))
(br 105
(br 134
(k 7 11 0x203231ef1314d14d97bb5012021634d56c56268b1ee534ed4562615a6b8f91583d2c8f90147e86112f73b50145626ab1137b8a91129f8f845a431340448626f7087d4d52224ee14e589135d2b53f1fa6901919010b580ab62b3b)
(k 7 11 0x185ee768831dd631341c85889bb5223b55ead057ab49185a0e06148bdced89a3c53e161cc5f9da9c1019da9e4651c45a9c5693b7abde269f14a3dca6bb55210748d2c489da4fa9485a4683aa54e3dca706b3c922ed0f57b89da454e76aa52b21))
(k 7 12 0x127455ee1ee93ac55e518769eeab548559369d2027693aaf076d2d4e2027b9da9f4dad4538f714aed1ee9555aa64211628f157b901116f755ad424eed4069a0b15aa6e2aaf10124e54bde9a9183796a57a6e2aa386c4c2d54e202b54d8af4a8ab1dc9f95a8302aaed48c4d568f089037d3cf5369da46a4546a754c2c15b012c64e0b19395ab57b8ad11e295122468d123419b5ea56bdd52fb)))
(br 90
(br 83
(k 7 12 0xbe3fa6cad0da2b66a892023ce2b07083a4697210a5a783fc5d234bd364495a8388794b80c8c80c55073bc3422e9e48ced4848dc3486c553624214693232952250c86d3c3e8da9a91b86a6d629f1e643d07458f3498ed4f89f11b4f9e71510d879e68941d0e08dbb4eea795b2311b86a2445c1d2245d232468b9bc1bde65690d3acbc49c7c1d646292758a93136a7d36a9)
(br 77
(br 79
(k 7 11 0x93a3eed0ad869ee2b6433dc90d1d1f76c8c48d4780a231507176886c8e022150321a98c0452a4698bb438c5626455234463e7f1da8aa02505214163e930ba1c4a4a6a657691347c76a6a81d0cda49517103a6d241462aa6cd4fa46e1ab1)
(k 7 10 0x22275454ed0af79ac48a86f91a0f010917ba2a588ad4e5da4d447c7f8bc8e020eb07246f715b1528689bb491a0f01819dc58879c1cfe768f37b88f2467f13544c98c5d2335d3c21e6b0780a2c4982fa4e3e1e72d434ad7b8378be8fcb48fc35624e4ad0de244ad2fd0ca6a8e56c4c45d223a85f56c7ddaa9))
(k 6 10 0x44a8c9327caf20657a447b8917693e1ee76a7c76aa6424543890e4894af70912b6765047124626ed22a2769f91c061a22280c549f15aaf14a27cad76a028ac4c80c1e068f)))
(br 84
(k 6 10 0x2ac86a8c122439b54626b4d4b426f1b79a1f0d69a9c1fcca122d30f748c4cf32e8890d35392d45e269111b8991f46da69f3ccda4e89f0e22366d5391b89bce1a9b)
(br 134
(k 6 9 0x568c693893c5d371308b7984fc4c2328197a36f34dabc20d464b8970978da766d13e3ba1479a4683a2d4e2b49f22628e76a0c049188b97bcd36d3)
(k 7 11 0x2ba6d11b3691b489f626af28c48d1b4d836a6c518c2ad89b4c9a86d27420c910da9f89abd3615d40c2c0fb3585a32a7102ad2024b4489f441a7489ab5029b5188ca9e839f448a7c96a048da768591b4f907459b427cca2044f916912e880a2c9f2baa6a44fa25a912369f28248d4b4ee6b0136a6c0d6915189ca76914d89b4fab5a717))))))))
(br 86
(br 125
(br 99
(br 88
(br 65
(k 7 10 0x3c8fa9f23cab91ecf13a368ff4b8439b51519e9d25e6a7109da4a9f3688da748f9a836a6aa1a5c8a9d68f348ff3ac436762550d75d44224c65599f35489fc678cf3088126aeb33d3a28c8aa06a1a7cda23c970cfab8977fa2a6112e6d348791c50f190fa0d33723e7f9b418d7681a24348da31a5d22b7)
(br 81
(k 7 10 0x4cc99a2b3b19287115a7c4c928da4b84ba44649b6620a479449410ca4e8f236cd60226a894c49ac94496ba21c639ac04ab2706d3e836b250e0da7d2948e0878a92e6d2f49da470327e8aa8e57c8f99cd4ab1920221c43a5e3e14c9ac05fe082afd751f0b)
(br 85
(k 6 9 0x14d2f1f06b22cfa1b4299550e9f0c62034d454eb818893ae2644d3f0db5d2270d799fc448fe2367f3e922cf)
(k 7 12 0xfe8cc5413f5f35c6c47c2c4d53e7f8b7a789c9198aadc8e27cff29915232eb17a404c73547ccc7fa3653cff5b96f3fc9f2986126b332651f230fe4cc3e94ab714a534f8a54541bd229947c4c3591e101aec9c52993153fbcc33d22435322952a22479a95160c71b50c67bcd0e14fa1a06798a798cf3999ac1e4d23cd4a0ba7f1ff2523e93a17014894d2ebb))))
(br 72
(br 137
(k 6 9 0x8093aa31ee809125162a8b2222653622289559fc185ee1067f8a8529fc295166b809153ad3a22d128f089549150db010eb55a7441a26bb1f041cd55646d152a536cf)
(br 123
(k 7 10 0x54a6cbb0cf92a0254ccc185154597623c7f33d37231762362a14c9554a8c5b87f16e6113e722a71f48d762467598443a255254c4cc8e2a2048a9773567a0c4554626d1e20c494f69b3f8ab1559aa0d9f03)
(br 130
(k 6 8 0x25c41c54418832552e4dd3f75aec24f3f3688ac2d2740cf64550375a74559362ac9b388bb4ccf340e4a26c369025ed4506cf)
(br 81
(k 6 9 0x831531f12b0b22a418839f923294a8a4b5911252d9e3e25444acf257faec7f90b37a749f9fe3cc872f42ae822aeb24798e4e2f5362ec359961701)
(k 7 9 0xcf2ec4499e1ad77250f38a8ab4499e5fcf35d9c425c89113435d892cd59e8305d8d7339a86b3f86325cbb8586314cf393c0429479a5c2aeaa8985844d74559e7271e641a5e022ac872dc80a94298d62dd06895d90305ba25071f09b919e70b11701087758b74b92321cf352aeece95)))))
(br 84
(k 7 11 0xcf09f41bdc7b89d4a90511ef7418835d8889fe752ed4669222454cf1d489388ad91189a254614731255760b6811fe444ff999413fd118fa2426315408891d622f7222224de225febb41a1c91a260713dca420e6291d45ee20c9dc4e2a21c10e7fa8bad7620a814e88fd04829ee4c6268103fc56264c60a263151edee713a9231c40a67f23efe98c4d9e9b)
(br 100
(k 6 9 0x711134d89b51c2c49c99c54fe26ca51b52a22c9b8988726ca551c0421c9b51849d35809371523e8abae269d0b79187f0da8aadd06226811d6529845290f15458a521d46f7)
(k 7 12 0x1e45baae262ac790f32742c5590319519f428e322a94d16e93c35353ca94818e23f8bb206a32ae4e24f0d0f7353c96a4cd0324aa6cfc99a27358ca1c48dee254ff3489d44c5d87920506f73e813f8ca4e8b808b39fd7695216f7528bb294459764188380bfc5da050e226b50a548dee3fc36913869fe2a1b59e25576710f72eccf3ca046792a12a81c8dee48ca5454cf89c053699)))))
(br 93
(br 129
(br 103
(k 4 5 0x9912597a444966a3ae32b10fe1c50ea9)
(br 63
(k 6 9 0x254a6aa28cac4829620ba5b90e914aa5c49e022c4aac1482963274890e890519dc81808875889129ab1091a6c052aa50614088ecbc8cc15522c448d452aeb)
(k 7 11 0x18d2e913ac4a9354448e87136254e20c691254759c4545232504dd354b013b90144454a550e046c047148a5c5460e8716e22448d464aeb27cbc48a9e2c4a789b143a786b97c057a914b88726a21ce24b505555525ba4512244b121c40a654a6f)))
(br 134
(br 72
(k 7 11 0x830a73740479a4693d6c54636919518391d48dd62c64e7f123a88839a85452b234a68624f5b37891895226534310f1b136f33f843a54799fe0f3f0e2809ee2033550d0e4a43b97a4a4c6974d88b12a929dc224c64591d3bc064f2f08a98d6e53480883cfd6341af66a18e4eff)
(k 6 10 0x3fcf2439fc939fe43a8c408c643ad4438409e487254fe21d6a5454348dd69919e56d511fe3fc545ac1ccf4387f4649bc752375aa45284d9dc838f352a2cf221c9b5183fc8dd6b1))
(br 94
(br 72
(k 7 11 0x20c5447b25404809124069e6f28e98a02ff03d92a024bd06cf112678891368f9fe97136cf928b73ac47cff31a5d2a25e5063e9725ecf09b2de8246c560210e5ba244d89b979fe5ba5c26e5ecf41d4c1f52e1a50e26c8908e4dc944d89b29c04de1123cd9f5f1e7073b88948c2ea1c8593548cff31a5c26e5ecf1bd073f)
(k 6 9 0xfa4d90e48dd61fe40a1c9b24a26e46eba9a6467841a1e6614e81518771028775aa44393621c43a5e660873ca5d4626dd6b1))
(k 7 11 0x10eff262aa9315556e465312b75543a24245fe0fe814d91546c7fccd0f070fe3fd2f43bac4d879cdc556a2999c50ecf0875a8f721d2220d46122ff126319e69b1318885b48891218f35aa1e0e3cd0520a56441c4499d06aa1fc912d60e874483aa0a771234c8a34bcea829fc26a979c63287758eb0e29b15549a6679a1d9f3f))))
(br 103
(k 6 10 0x4bc66062c44191525d36915ebac29dd6226eb4daa43ae1a204438979ef2544d0148cd606244eb40c4dd13759512227543a4d52b5)
(k 7 12 0x27e81a444dac453962eb058a3c9126e0644cf712244e2a44e022029309f9886d8ac4def0d1ee4d844d27292271507145bdd221029126e03035a889bdcb11eebd2267b89758c3447905123138a947465630375893093225158982f6468aa2dee44c2c27f89c543892645506f781a444794e11f138a8932268b7bbad52b7))))
(br 131
(br 93
(br 88
(br 134
(k 6 11 0x5f33c206699e65d4d9dc22d4a1e669ded3f2f984529233cd43544d32f90e24649951799a65f30c3c232969fcc2eb0ca318a89fcd3358a896e69dfcbe30830cb4792a269994ee91)
(br 94
(k 6 11 0x91d34a4cb4aca474506141901818439d697106267692f8ee67a44c7350f225cab190fe3e831a0cb190fa79dc22e469a97d22d312e67897758a4924918be80954fe0d62f9fc23a467711769b3d229b)
(k 7 10 0x6993c99a4679891a6da67f0d66988733d061dc919fccf4da04799061da88a1c913193618432a44fe2949b69a5421c1e68a771f4439ae5e11c4d889404a1d24ee7d08b9a843a2e92245020ba32a44614a9acfe20c489dd9f03)))
(br 74
(br 134
(k 6 11 0x1510fe1268caa27f2f849d0c319275157984246819265f30824cbeaf21e1e1853175aa45c479a3f41449351634fde681d0c558f6d32de520651e4c641d0dda06321cee75a0d2334c94c0ea291)
(br 129
(k 6 11 0x475112d2baa3b011e28c929476020995798430d050115e10f292fbc42bd6e43a448e252769fca09297897cb2184a2c04294fe3ad45578813b50ef10e243916096d330a44d767)
(k 7 12 0x488af17cc288d5448a2343123a8a53310ed445d62245f998eb03abc6ce17ceb3091c30a250643c2fccc5562230bad2679cfc30a022927a9e5e21849b030d0cc647c6141adc30a5280cd4b38c21ac5f4590f47ceed348af41ad221ad5e2bc4ca3e7f4d82391144ccc4d86b57c8cc648c529227f0c246abc44876cc5d72f4192f1ad292cf0179825e3e12cfe9110124652bc4fe9b123a886b80abda717)))
(br 151
(br 84
(k 6 11 0x13522e1e42fa1e234929aa084899e9b24677078bb4ef4310f11a496418c319a717a4c7c24c8b2f94e514eb2d53620cb511af343cc443c9b21e82505230d)
(br 94
(k 6 11 0x4390250cd33092380a6445536234f229b014cbc4799363589198c79a06454c73526c91a6681adc94b4cbe524a0c3422647314189a9749b26a4397c771369a8a5a6735469ae0291)
(br 134
(k 5 8 0x15e61a1a040bf157994f818a6abb035b824cb79487921dda77a19a691)
(k 7 11 0x8316a449ac26c6b52bcc4db4c8c8a708744a0e6621c2e9fc439227710e3acfe6b15e174fe9b798af0af1fde29b69a042fa0213548c04ee0be91202135a1c0512489dc4d90e813e8b734d4307948a86770912e8204be913ca6cb23c42ca6a912044496b45879235035103cd45022244490e4e9453b536817884093245d4523492922466a57d430c662cfe4d91b5140c04d703))))
(k 7 11 0x1367f2bc2be023b8d34053681088d24cf4daa422522244d6bd102388ee0fe814d89b0f3a89da7748c344083fa05e650c3f877206a2f3869335e83ba4c88ccc4092622a779abcd522675521f431e6266edaa888cce3e122ed4a48d446873f11f758a9203359992926b01a1af43cca8bad521073510618c7775d444566a2b677a8bcca887776a534348c36b287))))
(br 105
(br 88
(k 7 10 0x25c9b33c1024a9fd3622d6e67c0c55d2e1dd36116eb5b99f0d0d6488454be45cc50d758910be47dd697558369bc37a0678a448094d26286cde2a464a6a4a9ac060645491d35e27f0da20c7748a5d36bd)
(k 7 11 0x455292528ac348a83fc4e030303e90301a5a1a45448b3c5793589c06064bc67c4d52b50972029b2260fe9b4aa9e2e137290579ac9ba5c561a12f3fc5404b9266da59ad5e44c954dc0606c90991e5e20972ae5a3d6829144835a449b6782f95e6106b22461a09e2910994d88945835a655e1850329af148c4e02bd))
(br 117
(k 7 9 0x9f2a455627032264fa2e26c6b81c5489a060619ac4d3e26c9320ca0c4d52ed089cd4227153fa25222074707f48a6c184fe4bcd56211a44d222354f1557af444d522229544e062a54e1ac4957a81cbc2f4d6478bd98c4e2a4352f1522a50d31864c76069515281c4dda25c4bc3431c0d62b7)
(k 7 14 0x548a933e2e45448c057aaf17a44d6aab2025889f2a59e21a14e899ec9b54b24174a74662a184910c248a560226d9ebd57bcc58848c043d82a26d38a326b49840cbcb54db255e26c0ff3b14976a02af458913c5562bc80ad45a9472ea74934dcbc404ed4893654880a2c9b57a544d88b5489111e3ea2c47aac9b5a82d51e8b1269b57c4c4dac56e044d228d2a52624556b52bd9f03))))
(br 128
(br 137
(br 99
(br 77
(k 6 8 0x4344364e535e33121a102f1989b491a5e2ad2225e8148d320d7350eb0d64c54435154c8c91e4d6a50da47d0d3c8478f52745522cf)
(br 85
(k 6 11 0x1229acc486a3e264919897c40e9a8a88ac7eba49e1a5750d454ba0be87d0cadc35319a87d2456e890a34493220c698d328e6a6b48b3c6791222c4897cfe244d6a5)
(k 7 10 0x1194d40f289938651e4c931a8c488cf18d4647b4c578a6a2493b3d1e272a6a8b1f1128f11ecf51c2c19315358869e4c911e639391518e3211264c5447c64193154795d98c9de614a918892456f98a3e162c418d1e89112911224f891324814797da68b)))
(br 105
(k 7 11 0x8f0793195658861648b1679f42266a3c4a288ba69b5920b59a89dce54ba2a059f170c9a688f8a87d23d9f031365184595e7924e81a456e28ca722d030962daac358ee29d02915a88b0634ed1e4fabc3d851d362a9b64c345b867a6440bc5361194486d589f423cda9b4591508fa6cda67ac54619e8aa655e0d63b8f49ac9c611174d94647b3c67c0c3f85f35835a8d9e8d123a6bc522bd)
(k 7 10 0x2dc4889b2f59ea3024f1545c344dc0d6e45c93c344895651c0d9eb521a4345288b8ac0d6e26c93830a2d4a0c28b28cdb1726a4688aa351649c8aa35464dc345290d8ac0d922624593699030d3515788185165f26d1a206831ac9b67a457aaf)))
(br 143
(br 105
(k 7 10 0x32451a046792a911ee1dccf5892a51a6c1073b5183bad4c90dab13e8a596a12e7751b25361414a93b53458c8ceebb1eeb548c343f92e0fe8d09b40bc5ee2acbb25c9b5881b536b1518612c467a8c48c3bd35ee8d23af148af447927518691e2912467fbdc93a8cf61127b9627d1625f14da1a45561ecab24e8f25c4bac44e5fe5255393a8e1625d231226491533d02a30f191bdd36c7)
(br 93
(k 7 12 0x998914189151a942449ba6c8c528a367851a24a58e84dc8e2a811461fca717e865b9174d92f28c97946912ea5bac4ee2b2baaa218d6e914ac341ac5f26c952c64629b5348e1e10e58954a692a61998b1519272dc2556e1744b98c5f4dc8c5b6468ea2af106b59d5951923978771adee8d48af4a1840a6d4612ab73fc464b7a995993919519ae6616f4f0be7fa0c489024ca6e46c7)
(k 5 9 0x28d7a087a1ac4a989991a6c1b522184973c858ce63249c976491d2475d2634578a8d8f0b)))
(br 83
(k 7 12 0x15e518a35ec2c5788b12f45a870d6484cabd7af31123cc35c8d2a4bc2467d4c5e74f2162bde64d64767408a52649aa2410f354486123a9152a0686097d3e6679887d668607f35d9d4391a64895e9374d54316348969a1cbc264d62452a245472386aec325ee22c6d5885d992136c95196323868f328c325ee22c91588c951d3c5d89764d0e2ed3)
(br 77
(br 161
(k 7 12 0x1eeb70953dde6af025cd69112e97946c95785ebdd6f031033f9233c94643481a2e954b87ba7c6d5a89903bc8ca5c5d033592340ca6c5dee910fe2467f368912467f4bac57ad31e62642fa041e4be589de46254a58b8b70ee5bac44092aa58187f12f3de4691035c8c3dd6e0df0d1ac7d91da522975eaec3aa2e7b84899252cbe060af3fde22949764a8e164bc5dbdc2ed2264a8e46c7)
(br 155
(br 134
(k 6 8 0xa34bc5e97628d4b6489197c6d0f2cf58b4c7ba7e5299ef318e29a94bdc5a62b2f48897abcd331ca3648a51b56303)
(k 7 13 0x7958b4c146cf5d9310a358b3da71706b1464c8a3262f348b3d761b47ba64789760db233599e9108a9f5313683b832d746b4c4ff2345d9eb169af47b99e4c57615e67a8e16c719224ac7528978c951abe4615f2325f3525e40b262a03dcfed32bd7a246f74bd8e6d1ee519ec1fd8ea53e85b8a563cbc5e87b48d8ef72c51f03))
(br 134
(k 6 9 0x2ed1549c5899f1706b648cf58848a54b1162a34bd77230a3579a6147234bd76f306b4896a34d924bd8e28c4b94a8acbd7703)
(k 7 11 0x2ee2ef342c465174566a1931597c0c8b92f8182f48b5da44b59ac8c2ec7b99ed38b8699b45d9a6911e691a16a35e98e2bca5035af52264a5e0619f173cc5d8911b57b0b0f728e6a97c0c8198e1b497a457a2f4b519e092915ea8cc79ac8ef27d0af28c48b4d7a3ce2e6384c9462c522bd25e7bb1e068f0f78b8a303d5eac4518a38b98ebb9185ea2ed3122bb7985d8f15ea8e1731))))
(br 71
(k 7 12 0x28d7a4e4f119f2763c2c28d9e3c422c7b30cd478c652705f21de293c2d8ef3091578af5b87b1470b63c0c6499e1b431d925f0daaf0c235a452a085b1d127d24448b3c63abc5ebfd4640cc911248af4b5b1deed315e45c48af4564f73db1de618f0b518bd2d5560da690d6af1033d95635a449d956a3206435922457b4b05f17a91358913fc2461b273dbdda743)
(k 7 11 0x48af41b50d51b2606af02de2aab8183f99e4b232459565f2328779b1c206b728cfe0b13de2a28cf67d4f90d146bd7f885a8d5e67b4c978cf28d2f4087f2bd2a132a799f23638979466115434dfe859432c4a34be46915e82fcfcaf26a89294518a597861579ac205ee4565e7d8185e96eff18e3f96e5f2bc518de3f8f72f8f7578a54565f030ff48b4e1abb))))))
(br 99
(br 137
(k 7 10 0x5b95691156b12162dd56f11623095213b42d02a328eab78d6c1a647d56f144962a527223ef13a8617b841aa44e622156d3a091f23e16f1448a94e9332328313e1ae5e8f91f42d1ef158bac2acd313a9b9c8ab26e4e20c35906a3308a30d61fc9155c9d62cf)
(br 143
(br 105
(k 6 9 0x1ac9b1ee5f1e2a50b63583b8bef155a24cf0754a898b243ae5e9176841cbd9e3ac649e33b7b84bd232d1e475d0485a762ac9575bc5135d0972a4e23dc948eba0bb5230d)
(k 7 10 0x952a48308921a97589051124352e43506b15d876aa4939ac0f6ed54a0c9b51c6c097a1ac5564e5361e28926c2c4f1ad9124d16264c94528f11e26b44a55470b1114d8873dcf655911324f14bcb131a663c44e9da44a1c4b9e2225523c4c92a6bb2f1da889920f71154bdc25a22308612bb11a190d8cac506eb))
(k 7 11 0x34c41467cbe2eeb16267bcc58897badda1225897c9fa25771b1434edee1338ca4e49d16b124ecf7984494a67a8c2952a7bb4c224a551d0e16106ed4cc999e669c2cf7216495ef4375a3c236ed3ddd623ccf14a3c55e67a8e163dda61d6ed2ec3c6b251c2c1e52d549174a4d378bde869b)))
(br 94
(br 120
(k 6 10 0x48d1385abca3162ab1361fcaf899621033148d4e8fbac8fa2648deed313f948eb8b8978d89b1d63dcb14dd0e46079264919f9ec50d339fa5c2546b20d222c5360fea2d4cbf232868b8b191bae3ebb)
(br 88
(k 6 9 0x33c29d1f4b88fa5d9eeb1222f9d66786348ca310585a32838f879b3c3fd0d1f1d6919232f8de3cd9e8fa4536bb)
(k 7 12 0x2bc30b4c20c85a9cc2bb17628d055385d8bb8fa0d130eb51a0aa730823d13579a70b09b69bdc799461468d75a9d02a916e0eb418eba1c15135791f44da61538fb4d1216eeb28cab1134581ea6c8fa5ceed37b84192989a8c51a3e89936eb08f26e6e8f88f1de26d36788da2f051d667a8620c85a465f33e529b037d44f21a76716e91d2e824a49f99e98d448982c7d7691)))
(br 93
(br 84
(k 7 14 0x414f71ee8b887113051d6f79fd0c828a33adef311ef0d20a7b8f79181e4a33f95f2375a6c448829471b9f899c5dd6444f7918f31e6a788d4488d1ee469511a88a4637a8d0521e91bde621bc439ee711467b9861aa714d9181ee32469e33b11278a2287ac82250ef110eeba59114a53b51891222eb7b87b97c539068982875d4448e529186851a227b48c9893688bae2f1f)
(k 7 9 0x14ab126c48a9c295362645594a910a5489ad4e26e864444189151a944ee8626537238fa541852a12726d4634dee770b734d4e4d9418fa552217c913ac48c6c8d9e6758919f99e9b106504914ac7d630d))
(br 91
(k 6 8 0x89bac899eed30f72c5d64a4f712eed113949137688b7ba45a70d22629dee20ca7828ed29d13226f714e8f8ed898914c5ef0d6990b3dc8da46829eea744dd6a9)
(k 7 11 0xa31464ba1a25d3eeb0ed898a344c2268175bb43ae26f70c21466d40a9e2e1db1386853bcc20deeeb09b918f726aed75c4d523dc40bb43de62a71da538a78993744dee9f0a353851c8c973a84a9c425ce2a7949297b9310fe57913519ec1fce29776c35a6c9))))))))
(br 83
(br 122
(br 94
(br 93
(k 7 11 0x7ecc491a671f266873dc789070faf39088d9e67dc6494a828ba8efd37851c2c98a024c642fd14690c6646992367d8eb4cca38f848ccaa34166228c439471f788eb41c8cc8c3a933544c3311d61be671f90aa499a369193246d234a8a3a469913530a543990e82a266222448d2a7b9470b24251c6444adcfa2333b2a747147231124aade3e26691a7c5bc7c51cfdf6c1)
(br 121
(k 6 9 0xb112351962eb2a44e8fa0e7194d5120d63ea2c3aca5a2e42fd42c3992f1967b0436a024e90b30885985620c645a049526422e324cc8ccc535859f58244c98c144c4ea1373132ac552af)
(br 117
(k 6 9 0x42c89adc60c8c2468b58854c84aba36b1398c12a457a2e274712347d4682a262a5132267dc149f87d45ac68e831258596e2a61a42ca98f858a0d23041d3d5b85a8e630f099a46fd2dd8244d529f)
(k 7 10 0x2bc51c834055f1302de3e9d1f41cea68d90f47c7389a2582ab073067a2ea69fa0c39a7d82fb15221654c8cb760833d1f85932f10b785b050647c9198267c4c3069e20d5b9889da0460ade3f0b8782dde32333c9a96ec1132048e6f5767a05e225ca496e9abc445a6a6560c2e02a3))))
(br 93
(br 84
(br 134
(k 6 8 0x159adbcca3aa2325223f491baca5c3e62951a675bdc32846932eb30a8c1073b3cdd651e0e28d193b44da564721)
(k 7 12 0x8ca430f146998a3485e71710e9094626a4ce7e8727ea3adc6c195467bc8c3cd233a8b721cf728d2126848e430722421ea3414f78bd348390e117a8bac895192322291badef7d468870caa3246f7155918f3a39ef217ecc44ceb21cd330f688a9b234a8eb7b91b4ce0a1d68d5193348c7e8eb46a8e2e4cc9ba36a5a6651cb79dbf4418e64edd699a7428f3b75a36431f13346ebe27431c1c46a8e7efb))
(br 74
(k 7 12 0x3ec122f3918c10ed6489d28a463767246f714a48d32648a4c6d0718264bcc60a8cfa1930b13352a4664d348c8c985cb428d22ed9883983fbf4a326e46888a364d8e3f1711f838511ad1f7586b47c3ccd68fbf45b9a6ed5288d20e7594a91bf4ed4c847e3248d6e9d0d68fcb47b923809238393348e9e4ee3efd60c844690a131504bf230f3a3c64c26485bc8cf334c83b25230d)
(k 7 13 0xf70f728d22c91e67ba0a1ee91869071fa69a9483875998917e9da4cc6b4e82de772334cf34cc919e7013b4fac190a2c44a1a828d348dee1aca513a428f314c7e9ad22c1266698f346cde7689b91a66429f)))
(br 96
(br 84
(k 6 11 0x1b4fd43c82c7c8f2168fa8c498fd98a3e24ca32744d6aaed8792344d3e4c48f41bac9987eccd0b98bcc479123ad0b47eba0eb2147d0b9684f992879b52176b4cfb)
(br 139
(k 6 9 0x1013251946c7692a43d024c5930b07ec05164c616f3065519064a8ed42d1642cfd21e812261cd138c9fa9f67bac3ad333cd139a8f37e889cd48f4c6162667b88f89cd53eab)
(k 7 12 0x46c41dd68f1d66b09569d9c4eda675bdc698f375a36122ab19eeb35885156d312d2249d99bad1f1307d11e43cfb1323e10b3589a7d560fd488cf2dcfda3a1e8b11b23e2683a321cdfa44d6e9f7584a93b014642968b67bf5e63b50113232a7c1d63e80a5409e39917473a88b0d6cf799da33c9580d2c47e768d90745a5da721)))
(br 100
(k 6 8 0x9f8f77d886a7e6d51aa4899312626d5492a20e4a662a927644e968da461ad314644ca34d851c2c52c4ca5a26f3459133ccd32268b868b120e43562f3236d311e86c4d52af)
(br 91
(k 7 11 0x1ee5881cca29189bacd31462969569889a7c2268f96a0a957580fa9143d164fbad632108fa26f7255a624c3e9cc75a8d630d0f74167e8789fc7c878838fc2c91c4d463ddf648d070f746cc436a4683c84a5a3648c87cc6770d69931039ac513a3c34224e628e4f499473f1fa769134693123e424a51b28f2344e1a1fb312470d9fa4458a0e24df608d9aa1b2989a7c909358991e9892341d1386c3dd6a9)
(k 6 10 0xfd85a8c7ea1eeb0af15efd8589a9f4fd0fa9143dd63f6428b1fa9f045bcd5e12ef327c3cdfa4da2dd70d))))))
(br 128
(br 94
(br 93
(br 68
(k 6 7 0x1335b9f47ea6c1fd3646498994e6952867d90726b433ee668725e1fb1f3ec398b54dd0e463f5e6f7)
(k 7 11 0x50d3141c1367d5190f5ed2a7bc8c9fa471d13641e6648d331372f7988ca8cfb151159794628d2f7d9157993f2331541d0222aa341dfe23450d5e859fa6541ca98fd4aa421cc428aa7d51c647e8859087b90d9f945469b91a6421cca232874e9191950a42cb713248cff51c64fa48cb71441de6af12161cc779a9357e99426b3335c652ac1))
(br 125
(k 5 9 0x5ba24a30ca4d855a5eb113697156f744ad467a7e7f916519fa3dd6e293330a6cbd1651cfe32c1)
(br 121
(k 6 8 0x112b506b3fb0430696970ca8c90b464fa4da8c4d582f70990ca3eb04f6464c120f21458608c14a9634f26b1385943242990ca1466d3eac536af)
(k 7 11 0x10d9188cac69a2dc2bcfb198a99e4d445c64b760821ab710e39cd512b523211ef743e6a1167d5bb055622af715798935436468a848e2e8aa1a994699eaf4dc4c2249a936b15a89f843d0e1f352dd82264a1ac55e2eb23232cf474194da26c654659eb11022be467fa644a84a8faf106b3ead69e2644d6ea45d3cca2547d8cb05470b))))
(br 134
(br 93
(k 7 11 0x12f34cf312f35c8c0ef2f2564650c7753de6a5077459364b87d21d0248cf350cfd0e29b52857d3c29497979469b4692ac907da1e6512b23a1852a46fda7897bec48ca2a31e69f08591a55369910e2dc318e643a042aa65461fa990a1cbde6b57b87ea652a89)
(k 7 11 0xf77dadc44d36046d3d164dbcd92af0c9224ab1ee57a6e262268b26ccf798649dc9b146897dad411743d4645dee22e2731116814483b88544cec4ee2e2262644cf38a8a484b40cec458d74b26e46b51562048b1dc2d4a6899d8519e66d4db3d620773686d2be462d48d8a92f3b028e9e6d589314556b4b07391a2a4ba6d92d3))
(br 139
(br 93
(br 74
(k 7 12 0x4dc8c76cc43cd4a919ac519a63247ea95e628c4c95efd91d3c2327eccd4a28d923f6471f29a469557e94b6992f4cd4b79a470715d0af28bb4fd4093327c4bcbc2049e4bd3c4b94a60abece0899fc74fd295230854c922ed1da8e93ac9a8963246f79d848dda7ea061f43)
(br 64
(k 7 12 0xf307f7985d1f5a707089a188d2c6fd8386b0d6a1a7416b45838498a9f42d4d63ec74fd79cbc3d85d2862e9f52e4bcfd1da8e8657ed0c8e9faf35289aa7479c74a1a4699bf60f2113a7e89b3287ead4b3a868fa5e9d4489f8f348e9e4f43cfaa31354bc46cc5e68f84ed7491bf686f7)
(k 6 9 0x91306427f4bcaf089305e691857bcd4a4bd934f266295339783cd3348cfac190c1ca185be6aa579844937437b838a7452a344c92221c91608915299448d32649f6429f)))
(br 105
(k 7 12 0x4ed02fd0a340907116a39a9f43b64667a0e26afd3b5623b51233c5152307043a8d133b14b83a2c3f59f0b40ad49d8ed55821cb210f071466548913353b48985adcd0e58a46769f5163f44393f354ab043e8b54d83ccfab12351622651a34769417e86d3eac48aa0eb54081deba4ee9a6d0fa1167da693b8eb052ac9)
(k 6 7 0x7ea0616a3085a0489a2546b510b518a34d91311aa5898a369ef345b241f4958588e9fa28cfa8b7994f3cc7bc4d56c1)))
(br 144
(br 93
(br 74
(k 7 10 0x1363ce0e5123a769faa50ed28d0a14afd234c299099919e6265a6294a1aded21f49d474a223e518eefd3286b2749da46fd8cb048e9071dcfa0ee3ce3229a91c66863cc9ad0e0e63069998319f646b708191a6d3ac9)
(k 7 11 0x1e65bc8c3cccaa52664cde63cd4d91c1c1ed1a4e8a5329231ecb73ccfac9091d560e266fd52891c1c5b8ba359c53a5550a122fd3283ba32f304f5bd3c52de691c1cfac11431ad3a468ba1e648cf383a748398264974838f352a34b22670720ef3091304a51ee5f7e91a43ddb433285bc8c26647433ccb4a4679c1cfa9f))
(k 7 10 0xb7146294519e689a355ec914b458f33b56229f0b3cd92b52964594b2147b9cc8ca2d561ee9f057d2e0e8c9fa8b7988ca8c23a7e94c65a7a2e16c1091a0e41d9f4b5a8cf246839f5620cf328cf19f071fe969129e8794b839f5820ca48cfab1027c8ccfa5ad41ccca24465a5b053e0e64bb2491a2647e760e74f8592e21c7329e839f48fd3483c7421ccafda5b052ad3))
(k 6 10 0x1f641d0f3de26b510a41c4599e654886b164e63dde6c113626d3b33d623248750e1e7b8a1b0445ade26d31f6839333cc83907a691d13b492b3079d8fd2748d79c8c91bed2a137433edeebb)))))
(br 134
(br 93
(k 7 13 0xf3297073fc8da0f3f23613e7fa7e9b1fe9fc66461fde6286731ff23122f383a54918758954d840a6d1554633239fa8c51bdc3fcca3fe323ce0e0a2295e6c917aa927e991921528b52d3f8393f2f92e754d8f31e62ace695132a344887152262a9388548b74ad0d229b9480be63a1a6def2f)
(k 6 9 0x1ccf307354bac4194625c43a2c89bad52bd10705b4fa6d6211283245463dc58a2649946eb54adc51b247583890287678f76485bbdd224bcb728c28d6e489e68909f5ba6c488734f99279c1d62b5))
(br 94
(k 7 12 0x7e83baed6ec11d610544d16eb448a916a75d4d3f3a88b152eb4f84b90b45b04a37988517cc10be2dd829510e3f65e2dcf382a2577310859857609b79ad56251cbb116455467587d5dadd832508728cb14fd524fd1525ca326651947266f3a9897947479f9cd824c448e3e7fa5e8112a82a5f531024a89796e0a48d473f11243946a912a5187fa7ea339b057719)
(k 7 12 0x58bac899627b8f73243eac64ab51128c88398d233cd2a7b84da544ac1c4ac6592bb0bbae851aee5a2dc97aec609633f7e8913ac225074692d9f8609d6770799450e46a249b1e647c8ed44c707a4aed2a415133ac7e9d6b12dc4a8ff4bc8d5192f25a95414a39faee32a9)))))
(br 99
(br 84
(br 137
(k 5 7 0x3c447d02205e35b2167b9124ea944990d2f5124e88590d2f54d8f94ceaeb)
(k 7 11 0x10da89db1b117769eeeb12651c2c46c3252a90badda27e4fc6d767b84a6229528c4c62e94bde174305e9144494d0e3b49314d2a2aa890eaed51839a54448c9268c94aa8e161ee5192a891464a871a6bb5a625e770ea790ed32511a1a1c2e6a194e229575c7c12a5191182cfd760734a873829473f85841a1c950899fa8e3e06d20e7f2927628c839fc7deefb))
(k 7 13 0x3dd0b17a39c4c4f9138091712b1f5d88fb3c89c057af10fb057136796e57889b3e4e33d761767bbac51c2c7bb4c5da1634ceb7bd0c1ce0a235460bb51a345d92f058d9213dc957584ad1da71f14613ebb33e0a2edeefb0f17587349d9f135ea448994644d2223e97216f14a90b3b485a2691578a312e404f15291f75a5576c9))
(br 94
(br 93
(br 72
(k 7 10 0x91bdc4e917758f367c1451ab6a28a34164a2530528c67ac50633c45d2f431465bc7c90c1e027d26a1248f94ca19e6839065da08532ddee13f8dd247da3e8382a24579414f87f2bc46ca29f9a91f2368385d799fc3cceaaf1a69fa385120cf112f1f079a0e4b2e9fc16c6b17cea124c6af0ba28a7e4648c3aabc9f0ee41c7d6e95)
(k 6 11 0x27480851c8de2404aa9924221c8fa8de2a90833488ba8e6f14347e8a41c8cea2a499328a19e707049a187f79a5c8ba3eeb0af4e87f24c8d2a0ff071e651b3ceb3e8a0c1c758653faa512b1))
(br 103
(k 6 9 0x23ea311f23ed351c048915e2628fc05469920a8991f44da63ad2334cf344d5e44c78a5f0123e898e645d1f78965469108fa8e027d8af8992320c9f12e3ea45d63ade6b1)
(br 105
(k 6 10 0x9f15244d2347c8b4883aa44a9152894fbdc51854e46789fd323dca323e951233c4977b8f14a9fc83a2654e3e6b4891301)
(k 7 10 0x2027993ab1236899ee27dd691089589eea90a3276167ba0244847d3af1216eb09f75a3e25df63c626f748adc1d6899652220a899e68114682a269185943286eb14713b3748c8c54923137b8a4a0f130a3858a379a26910d6998091321620dd627e4641c54bae2747031a7f2385a270124e8584fccaa922727a3bcd62af))))
(br 93
(br 84
(br 143
(k 6 8 0x911632334c147238ba424d2463289548883a4642fd22e9d1d6a89a634e42246751d665588a3255230d)
(br 131
(k 5 10 0x919fc1d4932a2fb444fe57a5487111a1a627d8910fe6586ac469a463ba2321)
(k 7 10 0x1231223b6431b3cca3236328fd1fd123dc8728cb355216798657ecc42c646798f31471b9f8f346d3e57c344f9213c92a1fd6227c544ca7f5287ea7c5190e7e9fd121214fceb2375891d9cf71293dc57bb647212428d92193c344e92386cfcbf43098a5419646b124675a7e1a262589fca3162910eb3883f995622c4f7255230d2767efb)))
(br 79
(k 7 11 0xf2f103fc1cf13ad2ac91ee829413dc71868cf23ea1baca1c8ced12991a0276a164299033d013e9135d11275d247e9d63acfd44cd4aa225011da3e8eda19d74910791a861fdf650dd73523e3e9db210e2328af5264247d3f50c83a874775c34f2b11437b87d1bd23286ed9089f9452a21a5d08933e4a144f3809f43e92d2e9da3cd0715e4cc6e1a6505d759232885d44a556291)
(br 74
(k 7 15 0x262a1cb49d3ec2dd230d132101769e54a08bd05fa490a229864c349246c4d50b25b2948e7e2262f432470727e8ba42f32ea45627f0eb29532264b11625ba461a294eb14a2c4993f9412452f238bc7c488eb0be28c8c2f8834b9d7430f325a23075883f4ed9189fc8e1a5f41c8b94391bad32af)
(k 6 10 0x47c3e9fc79b3cf247c9f97c7d48ac4236b1919e60af33e4679ac60e244075a0b3dfa1f45f48ac61a07f1225babd6323132a504ec8d0d79b3c2bccf9189fa45e669c1e428b))))
(k 7 12 0x4e9e24ba0d0115e5193744c891f5d6913cc48891759f6798eb90a2c758a325d0625de70d1e23cc93c4d5e9f075ac489a0220451a26917689f24e51a056317089a45da44d630d1d644e16768fd4346558aa55ec915e44c7bbac2be26245d6b190812aeb48ac61ab7))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [106, 132] [102, 104] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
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
