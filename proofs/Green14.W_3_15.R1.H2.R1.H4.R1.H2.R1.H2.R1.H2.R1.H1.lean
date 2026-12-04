import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1`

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

def rootR114 : Nat := 0xc0020000000000000000000000000
def rootB114 : Nat := 0x200000000000000000000000003f080000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val ∈ ([101, 115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val = 217 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 128
(br 92
(br 118
(br 81
(br 133
(k 6 10 0x27e4a27e474f1454e62ea3821d8256937458fb1c1e3238491729f2548e7209f78c4e5b57113479134f8fda791777ccc9ea6a0ea50d3d3b8c821c775dd3e465850728afd5d63f3f)
(br 119
(k 6 9 0x1072ae22483a7487a5c5ca18ad3449b26289a5c7c225090ad3450f454c63e0a50ca89a6b5c84a623041ca968a878bccc3b89b4091247c98ccd0e19441d03319c84393235d2c21c996bcfd2f23)
(br 126
(k 7 10 0x4ec4ce9e25e7e13f4b2ec1fd2f3f84c8c9da321fc5eafc9f91c1c2869a948a15e9354a44ba664a68b25ba843cec4ee7e75a5c9d93b2789f21c43a04ca06543a057b39b38632f42269a2450e5ec8c3e8ca144791964b291024b8de1f4652445d43cee971f13e639252853b9f8912245297a4fa744f93b5163e87a58732848fcec4793ed714a5e93e9d15d5163e47a1e6717)
(k 8 13 0x4fd4b25e205764bde227cbf83c8c39844926bfa5c4caba9627487368bb52e0f1727e4b53f3994348d6317aeb4ee7278c7c4e5334ee0e20e6f50c6bcd4abaaa13a43d9c97cc6a2a1c26461579895796a6610e6f1e24bc265f5117a1ce67358989dd149dac73927691923bacfc4ee7278ccc9f9d7438f9fc29f0914307919294c52d51c25eae7f898bf2728f8b89908121c893192912f398bd2c9ca86c78fa6c83a3e27757899072c6abc8d1f0e620f3d4d5e258d772f8488bbec839673b12fab8891d4c754ec7232a606f528eb2f0da3ac7d66eb9c84e8873693b35ca1839f222e9dce54a23c9ccbd6647998284ea6f1427f1320bd289ccfe9d12f7d86391a1c50a761fcb3176872769d20883a3e734e4bb2d91c3ed763a93b564634ec5e7f19))))
(br 93
(k 8 12 0x8ba948ba7c1fe46990973bc379de9b528eb22e2867e6f10baf9fc52bbd2650d3348c4da4f0b24e26e4626e2f4b4f9e420cef5292945c810fead2745294d5083bbbd3a79498b31029320c419234b9ac83a12359fd332f1274647f979634b5332632777893cbc24e66ef5288ccbc4b897409333dbbc8ca4e7f4c917139a9a6627687274fc1491923086cad174da0d4a48d3e2843f83fc8d275aa0445d4a7920e1de469d49afc4c90b21695d8d0627f0b07f3ea628689962cad2641d2b27f0b5987e98b070c50dab383c642949f7e98b1720b0b998319374f0c74c94b3f27c264c54d8c63167e3f49b0b6c54fd2c628ff2f15a4f85f1b4514e8fd52afe4687)
(br 99
(br 95
(k 7 10 0x47c939581fd02bd91a6c8f953938792327ea4e619191999a7c41a6624e6391875a0c23c7f31907235e95d3bd2749a748f92b22e93a3f534790e3f4afc9cef4989cc66661de4f5fa611fa1b537390a6184f649c9e46a5)
(k 8 13 0x23e671712e39a4f0b266294e62764e2331f7585e8eb5ba5c48ceb938975e8a1c9d6e9d0e623ca5a4c9748e9e47d19758a8c8c9196c1fcc625d2641a764e992ecbc3bd4b4d891c9ceb23f4b4e92742c4b9d72f5b842ebe0af2ba6a46971de0fc7b8fa6c42c9b3bcea935282da9b2324f0b1267e849c7d362472724f1724e2b5371f31d2d3e790c52971f3bd265991f7d849ec69327eb38592729f6311e62927778fe2dcbc62a1a31496bf4628c54dcc63f4b9187f16a2b2654fb142952659bbe668723e25b1f0a6d8e3eef95859a9b1f859d653d3145c4e5d71942e6613656cc41853254c85a4d339ca944e89386bac4f8478eeb54c84e6169352b064f05))
(br 117
(k 8 13 0x314fd2b49b2be3f652a6a7c5988cadcb3b78b3a5a4f2f14d2b52625a8f1fd322864a6321e46517a499a93c2e83296d33274fc4c52889acd3247d051273151e284ff134993548c5fc7c184ff13094a6a45898791fe0b274fb0429447cc62571362a651e252fd08f89b14449053bc9d2611e3b9e50520aa511e3ba0a994dad422682a7c9318c20d7efd17e9b25e92adcc213597c645f92f2fe4b0707f9797f1f1268c936264ff133989f4bc4d86314131b0d1e2dc31b0cfe27c633f506bf17a4f95a27c289fd331326a868a190c9b8cc164e9d04f89330e3f4b3c9090b362c7c598c316eb39da52274b34cc665e27695c6461c9e0a0fe6294a5113624cff0511f4d9270ad97d44fe62af493a321672d62a662697)
(br 75
(k 8 11 0x4ac466570b21a4ae163f4d791cf4435199582dc65f691cbc3be7627f638593b13e55ec70b05b7ec8e7a3ed239787f0e6b50fe77a5eabd4cc38289b1fc4f6129f117a89432f89c9c16d3e9785b9292345c6f0ba3ca465362661c7d3615c6b10e29499a9c7cb3139b482ea1d6b237784cad46b09cc8e0e16a938b8b31432b126619949b8fa1c559e44fa3f136290704fc24f227c77c1d0f230a527c8709f21e9e779ae4627c62d3d271709b919294992b26d86276b3256c3252137312e94f9684dcc58b2343c7dfb4b)
(k 8 12 0x43aac4391355937310bf4985fa4c87112ab044afd269b9889322682a3c1ed361d526bf1fa8752ad42fe727e8872dc49afe7e9d12614a935f8b1a16992268f93d85a951e4cd1342c5094b1f43b048587330c8720ef1978d52b495aac30947535e29f898930eaa126485873256f189aac438a3a9a85a3ef189a7d822269909e9ca169304f3c56f89aac9c8da13250c4c41cf949c7c9e875a91f0f683c4c47e0e2fe473923e89a7e2fc874145fa0ab720a99839cc4bd058fa4689bc53a4f52f13abf0d52b62626c508ea932ac99a26875acc41354eaf65e54c7727e2621c289865ea757f2312644d324f89ac4c89c7d0e15a9327a89aac9f85b064e7f))))))
(br 94
(br 81
(br 63
(k 8 15 0x75a62850eaa11079da62121a9c1dd68111fa18eb25c8591890c7c9fc1e7623eeb23e87cec1023d1d66d9c9e21250a54c8e82152f948cfd0ef5f8a18395b31999bc91a2648d35838eb4ec98a0f339089748ca0c1e167d1d64ed4123f4d28297bac4ed4183897d4dd77d3793f27e899434ee1e971411461eeb2769987d27ea1a9c1e6a21e97bac57676a9c1c9da5c54d2e4fd537582866a47e8353839bd020b341194a10da8109f2748fa994416449a0a14429024fd42970b28c942534caa903ea7eae999355361ef191c248590f47e7642c89a1e8fced2e16b8789b8fcec4f6a299a43137c89dd644dd1c50a060e25296a5f1343c92a430747dd61eaeb26c44d219692e0da53166723d5e37991a6487899c7d0f7c90f47d2e43c31c7dd61dc87bbe46c3)
(k 8 15 0xa50c637899174e6910a57d8913784f955328311f699de27ea79dc97276a7a7e167d14a0bf9091348deb4b11f39368d375a044665e132978f94f7791e4eceb5f891d3c2cea2465f313242a69673b1f697bacde8526a27e464652347d4a465290b33b90f2f13f2316626cd3a5a632508535887508ef98c5ca652cae90b1942c91a6246612ef2a5f6194771a653dde54ccc833c443c1cfa24418c78a6d7e3bca28f21d861a72524b0f26b131431721e0ef98c3d0791883cd6264ed134c62e47d3123e89cb469c947b87099c1e464d53d4b529137314961e4d5294c499cb6264963f712268f88329a7abaca55491f77cbc5bd1f1f291a0f65b19394fd073e4a5438f91f3437a884a735759c64de750ea438a548d0647d2f3bcbf4288720c3ad7e857d834d195994a42cd33be467714a874c83aa468f21d869d))
(br 75
(br 123
(k 7 14 0x3b91f43d1924275cbe5647d0f2586f1fd1f43e7629a909ea6f1367ed662e139174fa47d0f4ccacfbb1837c643e87f4c8fd465f71f1197ec5ea67318a25e7ec650fac899214186567d5bacc3147f4c93b7d94d244a6c862f13121378fe4651797892d2ca69fb3b22e5993743878b1936812963ec3)
(br 53
(k 8 13 0x11742c3f4a5bbe2e49d3f8582a96f4f133198f95947c629fa5bbec9ec2d2741d4c2dca530893aaca53e8a52dd3216e52c9d0b0a593c5c8285296f4f49ceb90c7d0743084c663e4251f2133f85acc425de8f92126a37d2e2e21282c7c9e93590d3e16d324229f2121885d3c46643092d93d4bcb88b7948fb9a9355961321939194f4a7c85a64bd571a662da462c840a6878ba12fda592f47dd72318e4f90b13e50c9caa49c8f4bc639d74f62829f214ca3c9aa8ea794d56c7da647d270aba875d1a74d9192f9ac24ff13)
(br 67
(k 7 11 0x12314f9a9239fc2c14e464652349c8fd2d66ef14b8fa6c41d23ada16d31863f5237792344ca1246899871f4d90744d174d52369a7477a5e45eb627f2303ed3e43358593f2272729e7d987631fa4084d97e474b8fb148493f49ea626b09898979099f94e4644ca0a4b2b212194f64fca7236988fcad867f)
(br 130
(k 6 9 0x1f69e7dbac30d3669c8450e9e26d864850b8bc3c899a6232419ed217d9860eb93a42d32dd329d24e96a7234c50e1e20e4e5da084ae1e93975867f)
(k 8 14 0x2cc61aa426a73548735ba749398e758b32ad3b48d171d693c94c387b1443d63399061d6539193b25aeb49e4a20c9da86a99cc29c8e1249c2a2f195c3d867f16620cb38588cb0d3642d1f698d3099398f6b704ae9a1ee46c347a6d3a1f6619ec611f6851f4263173ecc348eaa30e32812aa996284c90743127398a75334c85aa647e764d686466470921e8fb0cfe50c8ba1f3b25e8793b3ac83a4eb330ede570c37e861cd58a4d5a71f10914b4f49c52d8d065989ad3c9d8811f69f3f69c2c698d3849867f27c8455ceb29b0f54848d0b84a3c2ccdf1f6986f4d885099479cc8b9327725e308fb349a6465367b4e87b0ca96a643d8de851024e6b21866d139369ec851f66a4f097a74f61bd0a4850f4095521f353e9758a54d3b29a194a19ac24c32764ec50ebaa6c8c50cca8ccd6124ad2761974ff13)))))
(br 99
(k 8 13 0x7f12377a947c94aa111348cc63ac18ebb2341a7420d421d67f4c87d9052672f309ed3ab707cc64319f291afd421ac850a21447d3a91273528c516e52a470929e18e262948997f2393beca694a4e4ae86d1767b2791a653a8f21649c830c6895f862c8d334387d224878982fe462fd4f999358994c1e293cccd719488c517e43c8d130eb8f94393a2649c619198c49e86999d657646834e816e46873ac3aea6a1882c7e6691c9c299238489894e67133fa7c7b97e48cfe42d232987b20c911414c64e9c9b469a147311350a622158a532624c4a61ee5fd5505284d220eb6618b83fc841fe46bf11253535369233fc4e1247c47a243ae423adee89b144392747d0b1f313227232e9fd329b)
(br 105
(k 7 10 0x246b71fca1274266168f0d624427a849b0eb5b936993f91711e23c7f5ba653b211564d89b37884a6cfe089549bc224f9549f40fe5da69214cdf221e9d1fe469947c4c4cd524d837accb7090bad6e7f4c82cd1e23c7f5ba653b050ef48892a128ba455624a9a9d4849fd4213277a7e7f4d84797477c8d3a87)
(br 78
(k 7 12 0x2fcb717e2de66909faa50fd5285b20cba4156eb32462fe664cc90a7a14667232dd321212fe3e89d3421cbf77c8c91c9d867f1862dce630cfe14d859cc7f133471363fb0e4227c8f136599cc48d32619fe2645c478fec307f1cd6e9982c3c0c68f26d1211e5b9367330d4a46418c8fa32b739a6418e4e899dd66f710f3b9094d82fa147b5b9092468fa0d7e2dc4493241a0b272a53e1ac1ad6e9930cfeeb)
(k 8 14 0xb726c54d4335a16ab05fccc5f9ad573126a1deab2e96eb30ab2e9e227cab284f1908ab438ab0ba309e29f898c344c41d1398a3ead0eaa15f92f564978999097f3f0c35fa5e908a189cc42e86b97a264390930d7f23939fc2acfe3145593e1334330c9e7f909194cc629367329a4f9434ed351574d279fe270f18a3f87f5b84f4b435a864224e26430cccfe9f8989f26c50536495427f5fbac21d5a2dd42132464de8bd0d1330d362fc4391e3fa245bbe556464c528447aacb759bdc5f8fd17e82cce6252839aac8f08f9998705136266894f853666894788f534e7138784fa4e98ccc5361e27e671312f3994d89986112c393847cbc4fc4e665d08948d8629b3147c8f29aa199afcfe07f4fc4c43cff050838f8fb44933123a092350c24c33fafdd6112ab1d644e2e1fd869b089a666f44a3deea9))))))
(br 106
(br 93
(k 8 15 0x415124917e43ad421d027f1a63f90e1fd26103231278288143a4d6a41469a1d66970fa0ad8fa2f3523efd27f0b2e8fd4653342cde4984d5418f93f85a1d0510e85c5c21cbf8b84866a7ead63e8587d91ced02a30f2448971b4894388fa1d1727692a2e530da6f40a6c1fa839aa164b83ca6c449469a3f49b28a8cc2d0e21c9742c4494f35d0653d274b933438409bcbf4dd462e3f4a326c3f61248ca38ba5c369367e8c23ea1c7e8859f52e43936b51172d536bf9da9493890a0b1f859216983e93c69a04a505b56d850e1366d15a5aa4c4353d5064e8c90b90a948cc8cbe23f77063568db4d0da69a3221ca385cfc51c8cde0c71f15a36d3434c934386d51cfc90c1d233fa642651f5188cc1d6652d21414a6a4317a19193f47ec5c59c9df64151923e839fc8ba32fd99927146909fc7ec66469f)
(br 75
(br 73
(k 7 12 0xca9111fa1a575f21e7ba0c1de451deb34864e4347d2cc84a821ae5dafd0e1e494a32125a8fb218593f43d4b83aac7d893bbcd3958d329e8fc9c7d96a84cfe168725e95a3e908ad4847f23eb59392b42c30d044494342d02b587c1449d0f21691c85de13da613cb32a90b424778d214c77308ab27868f71a62a9ac8725652d058fa4e8793d5a99)
(k 8 15 0x10f47e768bbf441adc22f0f518f71b4a315a9924e9f2a88ba8c45d469f2ac877e824e879f60a439cc49df6b31318f93585a8c2654723778439b5362648b88f85aac8ba168769a242649ecee1e1324853f23132b393859a47270ad4c856a7a611ec51c5c730f8590f252296771f24f0b1214e53d49d4a276a321f439ac5c3b94a4653f237e92728c9dacca5829677214d53187a4f431ae9d94f4ecd78789f1ee4e1b53323778b350d232122cda33b3dc4f87d59c9d6e45c45d27a7c2c3bd4f4cc8c2b5331f699ac7ba160ba43c2c7b90e1f4bb3b20ec627c2850e939ee73a98465352329ac861e13f474d63f3b0efab8fb4267f0b5184c9ac409744cbdc5ba0c409322644ca0616a3a1890c7c84c2da627c35d274fca451a433b0da1f46d51a66467f))
(br 105
(k 7 11 0xef438fe1b4851094497493add1eab20e2d51e21e939ad215b8b32050ea10fe4786d59a6423e7a868a6c4cda23d1244cfe9b10e2160a4cc82c7d2742cf642c559e485a1c9991f5a9294c61f054484c9ac79918a5c8423f5d99c144c67e8783a4c4c891a62853688f22e8f91f45e629f93d121bc89a1d66a3)
(br 81
(k 8 14 0x13b409323f87d3ace48ba7617e633bd564e53e4c91313e439324c53f40ced4d11950532732aa8c8813288753682853f90b2fc918b598a6c26cde91d34ea6d13245d2342d022650a1cc4c94f35e2e858784fbf50b9d87921c9949a941f53e4287d4c89ebbd193aacc8b9a22ce660ff333e94d3690f4643e96b1f14b177e8879de7723c4c9fd0a45d1f46443a9a7f098c7d1945e66ef29b0b2321f48ca76fb27694ad63e42d338bbf49e89)
(k 8 11 0x8924c505561f543311212ac9f7e88fa264f56890cfc7da2699cc427e524cc8e4e7f156498559fc56ade5e0f250c36421564353e7f89c3c568ab26cda1faab22e9b44bdc4d92626c908f644a4e6223c871564ca4d4a26443a956626444aac598a539a3c779fa20aef42cfd39a4e1e2624c68689aac13ec689a4c5588291f43a275d49ccc156631367324e7e12244aac9b2663da4e6226647273f84993731093939fa4da244d8937ea95eeb5)))))
(br 82
(br 160
(br 84
(k 8 13 0xbb04735c3be4e87acd2624d1e4cc84a6691a2ea308f99a4e91bac599270f42cf41d5468584da8d058f8498933ad8449a161f2d0a33dceb12bb1c3cae1ae1be76a31270f3ad0a1a25fc7c5157675cae730d25e9e9ee5f88325e761873343e2e4cd271870f4e416e4e879d68582a74a58b6106bf267055d9ee1a4499e4755181e47e3ac7c2fcea1fc8dd60e71730c30cf293126750f220b071dd264cc73479861f4d)
(br 91
(k 7 10 0x85a3c6b1847920a24693cf50d3aa1475a1e23e93d4d431332335a5c878eb31e5e0e68f11e266da8599a563dc7bc3cc70c3478f639cce3e10aeb25ec7035a665e9791814566999875f1d73b187050fa4788f399053ba664e9d)
(br 77
(k 8 13 0x30c7b88f39887a2e86a3e859cc8697e9ec8d8e45ca6c7d0b1de5f91e8508f436464363f4b23e86ce5467505d398869dcc23c886984851e58e9321e8b88f13f43e9a9cc365631c8f10a7593963afca5a1a51c3e4621c6916487d0c8b9ee438c382a3e4e1d693afc86d2cf721ea5a4f058fa7442d3b4c4a150e4e4c4536635350e2e20aa5d4c0ba6f7b86f51d0e3e0df1726286a3e8710e6393f37a8c8cafe46bb)
(k 8 12 0x132c72ec2ee6684a4e87a1420c9321d76ad1272e93b9c93225e991e48ba7739b68849d663c9c8798e84a645f91e4ee1e859ea74638ad5d891c3c91c9cbb9e88faec8fa4ec70e649d8e126614bc3e0a27c1dd0a45d2f0f21ea2a7684c7c4fa7e8f84c9ce1e47e764751c2c24c8f126b092d4cc9ce60b3938e635a3c49d66434e654d4b24f3335a1c1e60a18532936388f2147910a6b0a6cce2e53c7991a3e23c99214d74b5194d28c87a4f4316a5361e51c8c638a39f90528e1e2ac87414176a22b4c29993a4d2e11751a5c3e8c2534f29309dccd2782a144992e51a6576ef))))
(br 130
(br 149
(k 8 12 0x96b042668a9d2b22668f266bf9c91fb0ad45849ea64e66083ba6cb74e898da4c1535530f0b5938b54d96e4e53d53552f709c8eeb54d96e1f40de9361c3552eb045e1e8fc9c45e1f0b1398693d534baa90989423ed3e1eef4989c9f44c89987c5cb510f54b0d3a97042ce68f14d4e49ca64e69b1274e6162656eb33a8b34e92711e133458f893d161f0b0595fa1e285329b16a68a664cbbd26c718e3789e8fa5d17e97ce43bcde995a826c87499074549e2e2fc514e693bbe66bb)
(br 61
(k 7 10 0x9b3bc2fd6a3ec50c5d2f2723e939de42d6a24f438baec9392147c3052659c9e16c718e13b214c82a686ef61889cb49dc85a230c39c2c20d3a4850b1369d4b89342ce7438bc3c44ca1c9d6a0ef276192d4bc50d3f277dbac2fcef9e93a3047796e9d27a214faa6842cf53aa9878939dc3093a54a7dd609d54c5c4fc9d0b07d54c7c9d8a193bbd7613b193bcb712f4e67a56c9d8f33)
(br 171
(k 8 11 0x42c7dcbc6090a2a4ba18efb568991853b3305dbbdf6126ef99a0e276a327699aecc785c8427e7629e68a1449a5c85aa65b0f26609f5198f2d85863cb53643c47cbd334b55313075a3cbfa989721e937783eccc4bb453e21c23cea27cd71307d5088593cea9363c9c498872749b12641aa5ee20c419ac1f45f93a1e934b90b4cc23e161d5369363893a4d430bf41ccd762170f0de41d3e5f90b3ace44d9f2276772113e4797e77ccd4717)
(k 8 12 0x23e97d1445e630f0a91de5fa167aa6ccc418d13b88586c841f52e23ea942ea62dd0b44c1f5530f3b90b63849c3c8fa1e9777cb4428429365a1f685868811a47da155a1525f15a4ce0f1f21654c3c50d2e4cd0f28683c850aef3e826e3f4543c264fb2115a6091f4ccb41824d1f4e627c3ebbd7654ccc476d1de3bd464848fad448676a5c5d7644d8e465ee2332f44dd64f53520ea1cc49d85b2ce872d53434499486869dadc98849d7e5a25e76ef23e29b3b909431a33b96c2e1e126c72748798f172424f4ad879d6c32769ea8a43d21a1b447593d2b47db085b0fb21a1db64e16f210b79c8d11850a49c93cc5192265362f692ecf426875224ba485321de5b9350b2d0a95a67a4c834cd5312e32d2d33d42a727d2862edde5bab48c93d21499535de1f55224e8f5ba76664f))))
(br 124
(k 7 11 0x8cab4256c31533387843d8611eab99aa62653c7ba1ec303d9bd0a3085d54977338c8a314390a5c21c8523aec4b9769b1eaa98bcf4152a32ee4626c872663e3dc4cadc131999d5467baa61e21c609845492ec30872ce5efb0611746d9092b51dee28c972ecc797a66332d)
(br 154
(br 93
(k 7 10 0x17f1f07955df684d349091f3bc9f23e6f99890a327b8489097f393f56b3b23e91a161be664661242cabc65f63f56a870f23f56a1447ead6a228c51243191219194647cef999e47ead6764ad3d08336d345fbf54317)
(br 78
(k 6 10 0x55d2f1718631e2e55c7b0fd8b9864fb88358fa4dc5cd2790619e6b230d1734c6424c8725dde4d89b9c9fab527691a2e0bf93d5c226933593c8e49c9710f4ceda959cdde1f56e51)
(br 53
(k 7 10 0x24c9e42c3c3a8fd4793eeb1d65b4e610e7d7ead48c93385a762161e1de859d48ba3e85ceca58d142c3c9e1d53b10b9c90b17aba8c8fa264e47322685a68428e50e2144991ca690a56954a1bf62ec70da3c85a8da7d1e676214466a63ed092d646899b50e2272721268c3cb7558851747d0513be9a6d0f2ad1425abf62e97)
(k 8 12 0x13313342d1eb505aa3c9b89c3c47936eb079a69091e460ad67a2fd1396b1c8ba3243e5a2ce2a65ea5cb4549f6da25b2327b1909b2b88f1f66685c5eaea304f1cdfa0fa7355c7e85585828ccdde4f519170d13ed463bd664d95c53451ab4aa1e45124e39a1ddf336391921e1f6752ad472d0f2519f45d146fd54a249985d5a8a17e88b9565a9cc549fa399e4618c13f56a4bd135493e1e04f898f2757581a5fa2e8fa7317e8522e3e87d999e58e41d2f45c3ec3c3e90b48c43c7d17b387d3a87d87db421f4d42cea42d0e30c878bd5d461f4792262147d51887c64b5144ba3f4f31710a3bd0f3e8f2ab10a3ca1d2e93))))
(br 166
(br 149
(k 7 10 0x113599424790e6110d21d422dcef3d4ad96a64348a231c9796b441e552106a975824e1e8f9e52ec31fa0a15fbf5335d889a866d2a420cd224c833c88323c9ca5ca2fd7b8f7077499364c52e798791328afd0bf5086d3ca6d8f17)
(br 61
(k 7 11 0x12e6b1d687c4c7e97e45d2e1acbf5da848fa5e918599df0f618c77d877c8c4c6e31f17721998a91cc9d8a93bc9ba5891bbc9b87a5c36aec4db1e2e7922643c97618c77d83cb1ca910ebb998899de4d9b5332d)
(br 171
(k 7 10 0x26428cf71330f9d83590637a6435a1e172107554896a8cc785c4c5186f5d85dcc6a61770d9f8a32ed661bc4bb444bc253e224792627ea16872167563c8ca7a7a106a92670b266efaa8a210b3bcd6971fa4db1cbb50899bf46397651a670b12651bbc98a6cf317)
(k 8 12 0x8798f2f13398c7c10e61999a24ce63230b70774b90eefaa88750c84438831d46d7d9a242cb718e5192eef4ccb421eb712e43bbe423be3e47d131338fbbc27642b79792d2126885da8533218593c07961c3e76284fb34533858a92dc56bbc1e55a5fbec9ca42990ea419122249325c9b3cb0e3e4c5390d24cc849c94425cbb3597ea11527d986799193903591e6bcf425e162ec977788fced372134da44ced228cfd9c9443589b63976a11ee42cef26ca95198e4ecef1fa934b89994d7621eef10661bf431cbb90c2c9fa9624cc725cbb90d0c549de275fb33279e62f6d))))
(br 139
(k 8 13 0x4e421e9dc6539aaa8a9d0a1c668aad09727e863591e5085198e4e9761ec47d5d0a478c9434c487a3c43a85362ec25ca31ce870f06f399773377827cef5dccc39a6689c9e173d21642d421e55a55d45246a1d45322ec2ed0e4ea6c4b97644d8e51c2e730d2864ec274f3431465dc8c5acce7a09f9d8f725cc72f9e46bad67253c25c9b2fd0ca1ad64248c93d0c1ad2e519773b13a5188f398d723d0a5dcce32fd)
(k 8 11 0x10d27a31e1a9904cc9e1aef06b4b8994eadcaa95a176991331ed32c715609e3dd4532859ec645d93625dde1e4b5465fa48456c6449d39638bb9987b4ae1f3d24e90c3533231279e9274e51921e95a6693cf486c85324fc87cac51ccc3ecb54bc9d561579cc8d2b1fa436562ee473f0fd2ae72344b59e8b5a2c9c3bd463bd8e2b5773343c2c2dcfd4b90e4d90b3bcfd07343ad47ea161fb1942a8c49e164856e50d237788cbecb57ea5cd63f48593613dfaa34484ce46958511e4b593cf41de993f56b211237e8c34cd6e43537391326889b61c653a14548632990851be3333136779fa3bc6f85ad5773b)))))))
(br 76
(br 130
(br 78
(k 7 11 0x1a63fccc25e7a75967270fe49e7b6b0d325d073acc290c64778fe6990f23ed31fc778fe17e4e87d6d2e21f0b3bc63c65664cc99c64ef21e8fb4e0e1fc87b4dd6930d639873256d30e733838479d48524e43da67720e516567d5990f21b2746495a3261485d6b7)
(br 86
(k 6 8 0x26dd6610c2bb1070b6eb24847cf74d1766994d99c1c63bacc27f10f498939c85d5a877126ef226499fc8fb4c41adcc297)
(k 8 13 0xca931666f07317c6f49887a3ea33fd1c328feb716e3ad823acc116e42cb739acd8e3acfe0df1343d1f519d43f9023bd433b9661dc9b758879ee2727363946b313650e5293847ad47f95bacea11f858fe7796e970ef3790f498c75bacc43d3695bad0b0d0eb304b3639070b6a6bac95a9a35e7ac13f8490ef9694b9eb044b51f60bc54614f99a5626cb79dc8426ed61ad6f2d20e6091744d2716e40c3cd649dae4b5331df272824ed3369a564ae4f0f59cf44b5272830f484879772b59887a6d2b75c350a1dc8728e7f1de93a56838d43586b60a0e44d0f0ee47c9d673d5a9743acde2ecf93ad8e0debb1d69320e758d6b7428b323f0716683bbc909078fb4d460d747204879d69306b23e87a4eb64b52183c2cac8d628d7624ec743d0749bbc969179c92b53ceb3e642d328a9ea72908d6b74b890be5073acfe7d)))
(br 166
(br 46
(k 8 13 0x1ae246521363ad6e77a164208fc845b92f2fa8a74c112e91be99426e4a25f254a61e1852522729999251265bca499a96c0c8e1207a328e4c590d546989785a5e2dc977b89334e964cc43d2c48d8a7790f5bcbc629362cd1f5bbdcc24951f3dd2f0f7958f78f93d91cec2dd2547dee97baea20d38b8b7859d72910726d471f049a5dde25d6f2f0d326c7f519432de5f2384d0450e1e8f8d33be463d53b858d31df2328b1fa591f48cef21e638614bade5e2569b2dc50d36256b35bc3dee0ef2dd0a579092b50c9b07f9db4c4d9a63fdac6992b18ed33fc8e272d15126e5628cd34860e27721186779372b8789da67218587f34c90a5a99c2d2f898a32ec4b98eb724248576639464861f0b090c3d2e63835d046551bbca19de25f0944ea243d3f4d9fca79ae779134851e425133fb4e46f1)
(br 91
(k 6 9 0x35d3b3ae1a852741852e4292325291c3c2ce1e425d72f0eb32c853a6b13b3ae5653c4e92f2b13cc72ce1e256972ce3ef7)
(br 145
(k 7 11 0x3ac4d91ed31a662a5c2b65a7f13a7583ba9ec53bd2e53d761b4788a29ea7444e5a78ab4fe3ac4f4dad711e1b52e3fc4da66b0da42cef3152e42cc55d836a6d0b314ef6383be9663a744b8d6779b5a6870de3bca09fe1a1666f0efa59e30d3a89f3bc438eed30b2289fd3a27e4ba1c3b90e37a6c37b4c448ee43bbc7889bab83bb0c8726e822850925c899def1699fcdaa3)
(k 8 11 0x4d92e3fbdc698699b4fe0ee6d5987f4f889c2cd31a6ad4b9ac4b487a172547c78c84daa307d8638f966a33a8519d451851c2d66858689712e77aec4f87f4bc4cf71de870ef26cee5d90726cfea3368c71fc5450b8986b69a5c18cb6638553f88736aed5a6f0a3a38ea0b389922519d4689363ae824bd2b78a161a0c2770b23092e1a46123e6b69d0485a26f10e63588993cfe51063a1e4f6291f43da643c3990e6bc85de654e875a7469a4469a5c439fd5a93))))
(br 124
(k 8 15 0xab96e4bc10f0769d2cf79293f4bc65097a7a56a1909f43f9a62ce3222634e1f5522e5461f410d66b90f59c650a242b708ba5e42d33e843b1c43a8c97246bb1338793389a4622628e47514b9767f1769b2421be2e89a1e4fd0f91b4cdb3d20e50e1e1ee90d0e3e20e7a9d67f978a31467b9764711f979ee2d8a99ccc33ac2ecee427f11f7ba6c4861ed3b584ee0e87a3ea31368cbdc7b98e5192e3d495c84fe41d1f4d9a65da39074bc9085d7ad0c50d1f51a6ca7a1ed39187ba42970eb7b9211d6f72a32f2ea156f2d1133f86b12344ea27f1ee35add2e26c979fd76ad)
(br 148
(br 46
(k 8 13 0x9ec652d0c734cc284d6c5745b9845bc2682286b7968979ee9e986322867f314a1c2d6a2d45bcb452cbe3f89f35a441ad261fcb7419a66110b3bd2669c26b6970fe4b58e4fd4613d4bb5c9fade7f9095d4cc6bc3ca5c264a2caad2ab0d0d71fe2690cb451a261fd139391328e335dabc8c2ae69cb6424f45117669cb443d2e44d8e1a733226c743d3b19308511eb2d0ea20c734ec65220c33d1cc35a1c279a6908c2775aacc8994b514a58c284a43551197b957316275d4e8d31ee2de5e5752389a44465665b8b37b95d48e26614865a15b4dd5c4dd0e1aeb113ab8938ef87d54abc64858feb59e919227273bcabd1ca1c8e5ac1)
(k 8 16 0x90a8e464856e852467b98248c85b05467510f1d47f89913628a37796e2168497663a1e42d475b4fc5d98e3f9472321637a46c19e8ef1bc8125e28e3f470c53bd0b4852e3f8971fd0e51c8c909eeb7969f40aa344d69728cbb1fc5192f278fe35a44fa55475ab255e46277213dceb5bd950a1d713166f7226c728cea0ff2b08a7724675a6c358b37b946755ac342d45a90f35d6c84df52e18a6b0c5a08c743ca21d56a0777ba26618c93d661a66b28dd623c7f0c292a1aae90f1fc878fed39e9ac4b8ef639a63f8698ff7dab8c734c7f92a1c699de3fa8e460b36992e485d66b0637591959bdd6e9d176698b734d2e1fc97438bb216972dc93b4cac827a5d268707f465265bbde7e10b464d343d2e3fc4c2ecb63fa1e46ad))
(br 123
(k 7 12 0x631467f26c87a328f91fb291947cba13b1ce570d1f49d1758a0c32b12647e773f5ba5c43412f2b869758a08f1dc8e9d1279e97632122752144650f47ce69d21e8f9f56eb30b74e8c526cb79687f13ac526e3e08f91e3bd74c29d8c84dc949f94387cac4dc7e1aeb)
(br 81
(k 7 12 0x16d23f2d1a24dc344654387a3e47dde698969753f85a5c496162333b879198facc297254b61e2cc9d8fbaca393e57452da685cb459cf4de0c6815d85d1b47d3f90b4653a1743ba7487a3e7791f859f527070da1ac770ba474e9631764ea1e161dc6f2ed3625c15cef0f0d64f5193a9bda625c215ae6b0da7577886a14869d44d9ea8690f9e9747d1d628a747a8ef6190e21f3d4d9b4ff23)
(k 8 13 0x21e8329643ec6931764993b20c43656934bcfc58d2e5d8bb23e7f99c1c186f149cfe6389d1273f87f419276316d2e24e7f5dc8c11e61628bb25cfe5b909be85d92e7f56a5aeb24e27f27398b74645bcb5d649d8e0c2b710d30b152e3bd76b321e93877c9c4b9a6496b70f599274cc3bcb74b86ba15a63fc3e4624c99cfc30cfe3bca7a4e5b4b87f5dc8c3986296f3b1ae93c8d2e48d76b30d159a5a2dd5a314919fc8ca12b74ebae5e6b18658d4b499a65ac34e969309d1b63286d667e16a63b148faec42863a5cfa932324f6168f975662969728a5aa661f4fe2d46d0fe62ccd023150b2eaec8c89f9746f92b4e0e4f44fccc3169616d2752d6a25a86b149f93e7faba5c274359b51e7786d3fb4c1fe0e3165e4352dab8650fe629a66b24e4358a5f5aaec969194f64e84b1e4687)))))))
(br 124
(br 86
(k 7 13 0x93225461ac75a1e9348c64b7113488d210f47ea2a32d450e2691409fc4dd2c3f96e26a8293c7b9d6450eb1fdf68149a143ed264d87d9a4fe0d67ba0a7d5ba5c20b334f829b3b82ccc19667131f6999d6b711f7ba6687b0cfe0b5196273318c535317b8f551c5ca592f53d1f99a1f0549aa4839318b9337d8b553ceb20a43cce3ebb)
(br 62
(k 7 11 0xc728c5586193e5d90890a5c42ccd0e7f08b974931ee9f8b3a5a1c9fa1e7baad2e25d3ec5043c95218389ecfe2e8792144c92c5d0f55b4c6392242887cbc8fbdd2141ca1a57054badc09f2ec3c2eccc99cf6262dc9f2160a0de4f9d47f51894a3e96b0c8faddeea9)
(k 8 14 0xc1266266937b97ea921e2845b902ab998811363dd52938ba14414871f6ab428c12145faa410b1934d461ee1bd4693548f4eb2d13e22e37d748bd2c13e2691a2e87b0d4627c932cd524a42a4b399c1423d3654c5c43e5282add0a11f44e668b8c29322430cca2a56ba0a441371f43d17aa86f153173ecca1524dc7c54c5d0fa092143c45d5333828639ef1f43d333ec99c156e85a68c320e61a8c30a7c11fa69666f27e667d91f13659c3d86a912e549364cd0749ad42cc94a0aa9379197d86f3ed6e85969741fd4629a974d8758fe22699d358e610fe1fe4a9705d4492540aed3e0c34d25ca6a144ce0e4ce2630e1f3522e96933232f792a05566d)))
(br 130
(br 91
(k 7 11 0x15a931423ac9f3e8a68ff3326d5ac7049ab499c1c56bad021d69f21a41cb33acba933aaa47da6634c56943333da0e18ea124e63a4d661f449bed3375a143ecba1a63ecba7956869926ad14f85ce449a0443d279e921a78931fe5624cd35690f4860e5d3ea5c8388f21521759071d643e0e4e4ad99944fa25c93a66eb2cdf624e87887cacba9724e87a660e70f95acc99a1e23cb39385d95bad869d)
(br 73
(br 58
(k 7 12 0x34cc71870f0b56994628e9a8905f7b8fe5345d8785d4e56a3c54626d8f3116a152678791349d8eb30bf8991752c8b8ef98ccd4635c2d65a99c7da616b2b0b59ac4c53dde69cce1f071331530f1ae31d672724e1a3274ce164d9e87f26651a1ea91275ac2e5ac109f4e64e0ba42a76322743fbec4d4de49c9b47ad48c8fe2755333898d326c1874d959ce1eeb)
(br 46
(k 8 14 0x1330c34b9666093383d145192e83d3c63c4c5a8564f2b5599832715237854ccd3eeb0bb5998223ed30d31fcfb33838958a999c645993b270fb217593128b2b13b210eb4e8871fd5b330f70fed38fcb4434ad989661fc9f7598327c992423f455d85ad1533638a2aec8fbdc47ec67bccd521aebb31dde1215ad8c30626c723ef718244e0f333f899a9f0b45d1f09d9086f1fe3f0769854c4d2175d9c23eb523efb5d8a6c850b41c6896b1f45da625719081a28c1a791798d0dee0c1ab925211f67f102b593898aa47323e93aec41d4d5493ad311fa2a4e989fe664cd2f41c4e8fa5ac9dd65f13a15285378a925ca7a4e49e1a852762e12e599d69d619311437788bd6e16971a6eb12b699df070ef4baccfa1673d15a2ce7a9d0a956a0442eb6599d63be0e569f56b0f)
(k 8 14 0x12d43e0ea324844e0e871deb305ac9eb683c2e727d0c24b94634d0b5a8d3878bb21ea31de69a1e973eab42ee66a589ed8432ac2eb93831dde3fa5c8cacc89c1e721d6831ec759f55a9d0c728e2e7d9a226cf64b8d1599d634c839fc5d8d34b94641cff391463bd66853e8b341c838d3998fe639ec7d9867587d839244b96643dd61f60e854e88baec8bb4c85a2683a8c4c62e5163e95bdc3fa621fd83270fe448d398a0e2a47f60ccceb12e4f93330c93bbcd32783b93ca354c3d5a6902f92e75c346998e25d6a13e77c1d467d9c90f1d62fa1f2d1d70d42834c7f2fcc5073ac308308bf3141ceb54c3d5a81)))
(br 97
(k 7 11 0x5d136ad02432b2e9fd2e7d0a32a4fa56878a8c9708791f43ed72db4a62a92ea243f83faa5363ac2a66a89519d426cd20eb12f0fa69a66a3ac47acc95859cf64e4cc75967278cd64879121fd5b4b854c3c975990f75cd4ba9d)
(k 8 12 0x970d1464ba72428a325c4bb4c967d14624e7f2870f4bab4449364cd1e28c3f9467d9a9d43f87f26687a25521127d2d5a643c3fb4c83ad5361f63e9a28951887a141fe4efb15223da67789abbca9878fe839f44acfeb54b9741fcbe585392b5124b93334c779a70f1a6999fe0e811331bc49da249df620e665d3f8a320e759fd0243ca304554ccc75a4e2a666fb44844a8c858a377a5c998a385aa48ba4e5d449e7b399993383aec288eb24248667072e9fcfa29b0f24e8985d99bac3acbac111375982c71337d875a04de42d393c4a93ea8cea45c7dd1c4e6323f9533304ce3e8bd6ceb41cfa2cc1ee674d3adf7351d649d3326641cd62e266939d7357d9753a9f))))
(br 64
(br 148
(br 86
(k 6 8 0x1fcb726c3fa7c3597e931a61e4b53f9761225113e619e449ad4bf311a663913266bf10e5f3f9762ed472316a16ad35189327d5289)
(k 8 13 0x1564fc9cb704bce626c51eea9152a31d626c7b13651bac97428858d78798463947170f64492e44dd70918e42946d111e48ceb4992eb52e84e5258585d7796e972a475906a33ecf453c5193eeb42d139c84d94723156973ad0a1f444a32fb344b50fa6896b57085559525bcbc2a5122268fad4fb4b89f758973ad6f612ecb43dd223dd273f8d38796a26ca928c8517651c96461368507f4db14b53d92507f55a1492ad445cfb2eb152e3454316e850fa24d6a6283fa6c9f28ceb3916e62c95d70d05f2996e2128b9f697558ab25c55aa44b9124889748ceb32a8cfa26c25e2eab09f2f89fa9f0b48c958499e62e8fd2d2e87136919d63ec55c5d2f216287ba4c30dee1fd1f30d0e970d6298ca47d3f43eb66b90f69a8c99a4e42d1749d1e0ca7f49424cd34ce2e5f9f814669d6e7a3167e316964f87aad6afd))
(br 86
(k 7 11 0x16aa32a4558794f84493b7593c85519ac7d94627c54986a39d91314669ce485263275584fccc4e4daa3439fc10e4f5188708a4399c329fd6a44ca343ceb21f4b2462d66275c9d22194bf45cab21d0a2d51754a4c5187f5f833ad50ebb)
(k 8 14 0x3ed8b3915685152a8a42284a614e124cd3b45cde689873d18e5d9464b827c976b94d1730d5214cd14ec51c5c83aad0a1d683a2e55a4c23cfe975a84fcecab34475b0c21d2e25d0755ad65a5d0ab7d96a28c974e58645c4baacb512ec31276394b518619fd2e5dc94859e9b427e83a44939769f1d609e932ee0ea31619d8b543a2e21e93315569720e27e262ae5ea92e855ad44fb1c21d3ebb10e970da83a16a39289f44c2ed3e6b176314d34ba1c8f8832766d9f9174ee4675821d763aa7c0628727a4e0ea39c9f42ed3e34d5616a7f1566b10f49d2cf226c9387f4b86d5da7c9fa4683936631362ed3e24d2f17049d6a7f1269734e7e1263fb4d3383aae4248d071873b13f85a0e41e1eab0c391a0e56d07858931b5eb1751883a8c972144f8d31ac7f559b42f9128387f4bad50efd)))
(br 78
(k 7 13 0xa3226599d65d17e184a92ec8c5987f2a5d61fca391b0c18f1742c6396b271070f9e8999fe5e1950f8988317f339188c89ef722613e4e77b1d662275d4353d2149ecbc227094d879549a74d09795d7b986324f5a72575a4c75a4e878d63e92743e1243d8621f25287093ecc34cc30e1e63acc84bae5e1f661bad7e18cc309e47acdeeb7)
(k 8 14 0xeb9797e7badc96a1a1d6b71bc7f3c94d4f41bdd6878ff13166304fe266849a232d35d72f2e8759bc7f26259cf459cb50d7ba4c3f8b56990f44c93c345362e8788f1fc87d36264cd7f3521e5f9eeb748931304609fc95a7aa587f89c3c548912d56646582f734d26ab262214b5478b530e5a48c1a31387913698bf639ec5498e8911e928f718b13a696eeb2e90f48d4b21cbf16ef717e1fcd331cf217f255a9ec425253c96eeb86a6c29b138788cafca1a9b137593d1a3131fc9ebad820518997e9112d999e58e2671329a89c3c5f94d89bad529f0ee34e6a60845d0b2466a4f0a6a266641aa53e232778c154d1c60cd424553236193d26a69a32eb232c12725754b4c51242ca960ccd26a3))))))))))
(br 82
(br 99
(br 137
(br 77
(k 6 11 0x22e0739cc5d090f99ca22b53a83390eb549a8445d095e82faad6a8910fa182c8d2bf8693925a82c563ed12aa1eebd2b54253449c8e1e0c2bd8f8732d51e99)
(k 8 17 0x1e49315a890b53450e5ed242e9aa5e95b091662b51223c8949a646a93245c9960a5a2244593e6b264244d687568a15e8559ac68932934b41dda29d0d6bd23c647c8613ec56c2497a5ad1a6837a8c8fa5c9f24e2e11148d474bcee39acca325c934c87c912734e49f28d7a264224994793ebd1a22ab398b8b34cc44bc8c12f673052222660a93938914e44e9e44e8b52b4d7090fb1f60af916621d17568fb5e897a1c9d2f56a8907d60a4e6a2fc3ecd1828938bb052d1329d1f62256627c9721cd6ad0b0c855110e47ce62e24e8f27c7cd8427b152151f577d89d4caf6327116a4e44cc657a1a47da2f19265821428caf48b9f668b053e272968fac122448b44849439cab63f0b))
(br 147
(br 89
(k 7 11 0x11268c847927a282d1979d44bc9e2f82ba25deab04b4fd2a9deb544844ad44bcaa51688a09128cc7cef2b5428716a8c8ef888ad3be82246ef176424b4958ef0d0ab3d3bcad3c85661697954ef43a6456961282a2a732b0e33d2b532265a305)
(br 73
(k 7 13 0x1327787876a8268d0ddeab090a0a59689090a67950876a424f1568b9ac1aa888d48f2a911778d6874492141413dda89043a6d2b14e1aa14cad42847d3ca220fa14c6b21d433d10f3ebf6b221c6b0fa389e5da284349328f4b42651e38bb60ac11822ad1216a1a5dac11568ba0ad125a89a8876b04d1224ea48c8ba46fd22e84c3542bf)
(k 8 13 0xf213b051824e922bd478b7122bf3d9560ef051e46b1ed164148710e79116609322ad122ad433d0794587921d121428717eab0d23cc14d6ad0f64f890c141edde79458bf2d479244ab43bb4a73311e3048c942bd266420f64585f4da64f226c8f1ed7e0895a97660a1c0ee44cbc90a7aed5a98217d769917e0e2bf22e668585f5daf4662fc45a64609223bcae8710e890f23050e266875f9d4a723105b59565d9355049cc15f61e447a1c9cc161617ebb0f29097e82c7c5f91eeb24282c2ea645c3c976990ba35af4448224f3312b8911de8935aae864147911e212875f8893da16225573d1824bd1217c44a3ca21128f21d42558a108f97a24ab5faf40a28f2acd61a28f156388fa47a660a224aa944ab438712247d3c8aa96455b448f2aa895fbb66673)))
(br 117
(k 7 10 0x16f2117e5bc544397e829ef1914388a2a4556e0b356a6459b46332f22a86899416332b05ea5c8f11e7ba181e4f7350f7199987113544bf56609aa25fab5088d2dfa8cb05271f16e8c8c12643e91250af6422b47516e4da64f218256c649fa3efd03c94e3e9b4385346423c8750912fd0535a8897694d2727568a6d7f23)
(br 122
(k 7 11 0xab2f633331418c83cc451977cac7b8d159888ad5263e43ed0490a5f090f2449f2b524296b46860eaa688f28d7a7117a2269aef99c3c4c48f4987107cb04e29317c7e909464f9389cc518f29ba18849f28c9c66717266267179e91945d470b)
(br 132
(k 8 11 0x29a5ec84464e72f1631ce5f1f1361ac2ece32f09387c84e615a972ec449cc9b51c5cfb1de4f632878bf8f85f8ef43c550f9a85b9df4d4550f978bd2b42f93d2ecbf3990e718bccca193d9993328c2ee869ccf6328f858c9ba6d0ca6977330b3438891ec912f4e61423ea652e1327b2f5773f90c2c5b8bd8c887a5f631265dd3c5d92e5d908991323acbcf2177631a24b1769b5185e95b1923f0b29e8fa6cfd438ad1da21d5a5ec641c62a5d8ed2f6729b3f57f23)
(k 7 12 0x4dc344790ebd3f48697a911fa4acbf77b047697a5f95a608fd1179ccf43be0a7bcac40ab41cd1e49afc2fe5691a2e9b509a428677c34ed8889b9c9fa3f48f93387a46b726d5a0938fa1e91bf44b933358fa2571148ddaef609e4142bda1899c3c5e95b1f48d6e17b234dbe43eced45c76ad6861f676c7c5656b0f48dfa27a7d0a255bf46a9fa88ad487a46bd222ed77891ad452e3eed139918f7a1c5d3689))))))
(br 106
(br 76
(k 8 12 0x4da2c8fa869190b466121ee43a1e9393a5c24e399c4ef8795f13d4548f2f256898479dc3c2f91e1561f2708f93bbd1627e8791c87c2cef51acc25ce211e4b9c6aa21693ce45190b4b8a147e4f217684b9c48ba468989b93bb67a25d0b2469dbbc7ba6c4f539308774f4d604f3b965272786ad48493b908979c53d22e919236b84f642719dbb44f6765150ead8c817e771f48d3623295a3e872468fa8c438de35ced2f86ba76714bc86161414ecb38fa1c3c9ee4397e4ebb)
(br 68
(k 8 12 0x55afcfd2444ad560d7174788bbb57e2748d3f48fa12ed43ad429cd126b09598fd12f2ace7354f56b0f24e1444191399ced175f95609f3144d275abdc939de4ed1722f275a88f49d0f21efd276ef59a2c45d3b5f91744d562328f9394cd0f898ed45cb598db491398ed1170a33b8c93b48d175abf44eca245d3b5ac2c5a887a3e8bad662ef2784edf68ba349b3be2aa30d79191923e8ccd47ec450b11f48dae84d34a2217090a2fd14e234794f92311b1f49c30c657f3303ddfa3f8fad676235271338a84694b7ecce3ed7146274ad236667ec650e4c4859fb0909b91a8699a4e5a53328cb59888709ea36bd4499a2c21c7bbf50621c9f0e6bf99cee2ebb)
(k 8 12 0x5f9e45a97f0911e3dc9da2e73539560559cd3a1567353c84f75b84ecaba4a742ad3bacbdc45dfa77a76a35f9641dd1a26a85ced273c9272dc939e612ad1595f84990e795a879878ad2d5ee2d44891787ab52e29a439e47e8f2b525e465de9387987acd16a117e2276d4356a7b91327643c9d1617f3b518534b31464bc86768d12e51aac4ed464b88b93d24d2276bf2770f226028a9e1eb39d88d43a2c50c55c9cd643a5c0bf2ca742055a55d7e6b9da8e3216b0d038d1438cd53b0f16e16f3b8788793a2c21f4349c97adcd643a5c21539858ad8ca8e12d1)))
(br 134
(br 84
(k 8 13 0x3dd2327689cbc7b8bf8b9a28d097d2495ce5794c9e487875a1eb30d74caee960c32ea5c3993a35cae30c7949c3c4c9236ba76bb9792f0e33d1de25e3e9b22e15e4615e5e770e29313226cd78b91748d2f47e76bb518eb1024ed1741aed7e4ac3acbd171faab23e47cbf3483bc3cbf5589d146710b5619467716e5da0e5f3b0698fbadef41256939d61a3272ee5e4bc3ac7d17518a30755ac9c1d56aeb898344eaeb22ebb5f9273ac55c4def1111324d6a4bd1f17f570e2935191716b3b2568fd157645d2b11f51cedee4e5112643da5627cea5d8bbab96c1275f9c9518883bd4532b59393149c53461946712ccea47d3b3b187132d2a0849b0e9b2b1575a545504ead18788f2fc5f94187cadd705)
(br 104
(k 7 11 0x89a5c24d6a4bcbf76a232706d2748b61bdc5fa2647d2f61a8c7b9165196a504a35fbac87887a2c7ba5e5651442ade5e14626cb74592f4d16e82a16422b482a2c91939a449c45adca224f395ac240eb1dc4c97a1e4e63ec34b8a34da162cd2d12f0593890c9c97121879214164e852456e99)
(k 8 13 0x3de827122e91a567b97e0ef3b45eb2fd4443c927506121ac539e493c2556ad14184897d14a2a9327888eb425497e91725f0508f828f225d273aebf2b05f2831f3ca6c498935d88775afe7225c1da3695d2e1ac9395d1649ceb5d9e424c4395d2e1ac874594d45d770956a842dc82a270b9585052e4849e48d46ef0e6b73b83dc9c4391e2ec978596f2b508ef49c93a8228cbb0bb23cf72776cf475a4e1d6ed3089712f131cc87a4eb328d3a25cf728cea771ee21c76a3dd623c8739897a74a2a72ed4b839a1d772b3881d517271ee1ddd66111f93a1e3c9467323e77aed363dceb21e1ad6e7783c9846b43e4e8b24689836a4e4e7585b2130f0558fbac859de6d2b8ef55a5c167272d847d0f273691f75aed5a99)))
(br 85
(br 135
(k 8 14 0x1fa1ad1aa71eeb709b4488d68a743089e3e4ce05d53a44d12222b2797ea245ba64e6b52568c91a2147723cb63f48d33b043e9a21ae3ec2d2626435b441f54f6088bb05090d69956a4e8626c7d0d153d0c1f45953cad864ac35b4468a6e26970ad1f4897e89711f17468344d73bd0ddea31862ccc32d8b31f4e6126592243992e7d03992e33d04fa44cf42829d2c8fa1dd134b3c861a74933444ea167d11e898288f2cc9aa0aa68a69cd7a7709d24cee479614493e264c53b13b4c4ee19d1f3326aa6c4dee20c7d0b247a4c47a2546a9)
(br 123
(k 7 10 0x12b23254ccc88a2a24f3330cfb8c8309dd520b32d4eea9266b727cbc58e4e2d4a920cb3959192a45a98254c9e662349b2a2185f2a989a3c5192b4cc8d2dc8b9334ae32fd48856ccc8d24efd608fd28cc30a38ba26fb0e67d8596188f30ccd52bf)
(k 8 14 0x85cfcee2164993aa92de9e4f0992256a44d0554882a4d825b97cb1a860995a983433584ca83431332b4986b24d0eef0d61fac1498d10a17ea4444aa42862e95b0666bf08abbe0e25e930a79791ec38b896a2e95a34a91528f8983ee8e164909f616244991e54e344ef359cc688d13e95a35ec222f2f4868a939f80b5549fa933b93c20b0ba9a8623482aa5264552f8997c8f0d644505a1899122ad49bbe4e9711a08b93e667754854c4d0b0a999c5d1e1da689531345c48902429074451944d1545d1a45dfa22e8954ccd7e45408f3b5fc6408f199dc1c2a6aa98a866b93b5fc5c204ee448d70b9f89aa431742ddea3)))
(br 78
(br 84
(k 8 15 0x939d649e8e8f0ee8ba3430ce23ba5c4ed3e093879dd660fa4da5d861324ed76770eeb707d20d86979784fa1f3b45c848eb43d666bd3450cfb35cb327e4e27dd61f4b335e1f419e9e4999d687897097a6c3d8621e9713599a1f195ec4c47861c5c9ac7ca0c65fa1667747c8f7581ddd72f1668998735266a092b2cd6e4bd1961d861ef717645d2748c0fce661c7d36266734793b057758cf230b288b447ba3ec3176187337bc5d06bf24e2ab2717e45d1f107275d87796e47965176f998b310659c9c599171327a44b0e1e2333312e5f83eacc8b47899c545ec4cef2f2829a8859ec9c5f91f53758c32fc418eeaba825917793a1e75cf426e4e8fa562644ce265de4f399e9f68b05)
(br 104
(k 8 11 0xafa7649d454cc644ca824ec278b6998c8eb4eca6c24a0c9ca2712b22894d0ef3b2c8735353b44a3497935899464e44ec879ccd5114493d5144bce33584ad4145de0a28b938389448d87919235d6145175188d26c8c9cd153ac4d93946a32f75384d8e3130da8c932f74bb0c89a764693623495a2e9b7b88bdb64e2ab270c228e72938e68d146ef11e4ed178fa6d120a3350a38ba6cef849414448b941444eaf71354f4593a8831ce76eb2721c428a1476a83399da8e32bf)
(k 8 13 0x11639cec9a9e4978fda585fcd64f0916a8a8d24d54d3f612584713f4565fa1c438d86ab270b238c5632bd0518e61ce4eed7e8fd4167a1ae5391e5113445cbb49daefd9a90524f5508793cd6221557686728c5fd6c51b5e6b3b21c2365e147356b8a376c5c2268bd5d465d92b1ee4f059c85f9cc5aaec9a93993a1e419211db39187692893d5247bce60a2eca730ced8c9394d56a710eb5fa1ea1875afe3e1de87c14876b88b1cd1e9b5ea24599465da1e10e5d9ee51a1e598c843d467717643ce62da9c8c8a282905465ee87a3c49c39c3c48d0b27a8cee25e8f96c7303535d1f279ed2e48d0f3dca2bad0b09e48cb32d83f20a9e9449e974e72747ad4e24150f2ec9710ea3035cb36d414ed9092149c82d2d099ead5de0ee11733484eb35c8c49ceeb323e232f7414b2730e616c4f1d47347845c8c87a4e733bad56e99)))
(br 71
(br 162
(k 7 11 0xed1055982c8d230c15868b28621f0561a5c5f8348b30545d86a30ed9ca12244a17c8774ac9b035dde0b3d1d61ad1324e4eed4cad42173946449dda7ed64b21d42fd4225d2b46c5c4f4da4689cccceb23f2776c14d227a3ba570f45c9e9331ccdb1922e8d7c91927a7695532c120a45d46a9)
(br 176
(k 8 13 0xed4be1224e30c29999ae3291071155224cd274b48ba1e93ab73d1d6ed5aa643ac44e1e44c9ac7c97c3dd6730fd90a5a9ed2c44c27aae3f6671751897c7dd7391d630c932ccce2d882accc34593d2f57108d75cbce7275aa24438c38b9da21e8ba8ceb1164b53d5ac9d124f43d3b461a5c914c85196b1725f4d84b4421e99d3487a5e89cd4ed17a768a385ce4415333dca35ec648c8ed428fd3ed64b217a2f60a8c9c48d7c85e9da591f532c122ea691722644deebd4482ea6526a9)
(br 123
(k 6 9 0xf92244ce0a8baa417b2b17a54cce323f5192a62ef511995896c45150d1599831997bac4491a2a45aa665a45dfa1f444a64b35ec9c1c4d2265521c48d2a582304a1a6a9caf63313)
(k 8 12 0x264d644af4688d19c8918493910e5ed25123b532b50b582aa4498d61f4992d5ea415a216b2d3b48bbf57ec10e66b9051ad861a2c32a91914d84b456e1ac897e9521ac35c8459c141d46b5e86b5ac4e4e8b1ae424e626d861533d1529b899194142d626829d4609320b6489fa90af6324b4ed689ae4e971362a4895a98627b177a9ae47e122349b2a62617b1918650cae49c5c84c2c25b19488bf465824489354c4eae1ea3f6329129e5f8859de597a87e96632c123e8b9ea84b4444485ce4fd5aa248b91744aa666a322a21cbf4163206b48c665e0eaa311733060d34996196e6b1462a49e939182365f3929614f354648d9cb04a989850a4c5fa26751824456a871139692144dda99139449324658254c164eeb))))
(br 64
(br 169
(k 8 15 0x1118fa66bf2322fd362a53e17e7353bac358e6438bf1227eaa506f717a30d5a0f2ad469fa4bd215b9522246b2269f16f2f7592f15a9f47e4e23eb711347cdec37ba2c2856a4e44f5e87b9f4c2054c4c733ead425f39899eebd23e1f4717bb0cea20a532164daf417b197bb0d4e9713245e722b65e52e3e26d7e17a0ad7ca34fd3be96132b5276ad2f6726f27c9c9177c8bd23f3b9a8f910a9ccee3277afcd623e7d0a93ead454afc1c47d54af4ea2fc56843bbd6a45c90ced7f4b09e4f9194d49b5fce45f8d727684c7ccea944a8c21c9b4c896a1d7a42c6b07ec863e8b27ca64845fa6c0b71c49f213dd7aa70bd3f5122d4e2873993d41456a1cbf25e1db2725f092f8ad8f97e5b1f26d0e24cc847b90efd418989af2347c35a8698a3e45d1f6bd448f89b35e2ef92164bca79bc9f2fe2e09ead119b0af4fd8fced46bb)
(k 7 13 0x1271ee972442733b51afc9c9193a87ba5ca38b8974cb0c28cbf4f49a414a33eaa4132389b67a3e51a116216754b90e51ce44590751aa4fa2844851f51a1211fa1a8e727176ad44ca861179ca228b21c21ce29999847e76715189da8c7e9c447e7616c93c2e0a7d54aeca5a4e13ba58eb2328fcee722de4e43ccc2771f4dc4c8b932c34593951829d33330b742cf28328d76ad))
(k 8 15 0x1111599ccf488bb4469da910bb38a7a2dc550b7278b7359643d91f439c5da99132828bba68930973aa8cbf7e84f52e933f4e211ab344c2362e3aa8c46afc9a2d45ac4c8fa16a316e41cb659a17050ef8b9324445d1860abb3eaa4534ed8fa32548a9b89170bf49c14d21f7191f6539db1312e469db177c88290e4c94eaa8db2d1198b8794655943bf489885ad4ef3584bc5c753bcf23be0a5650b49c95bbd0e20b271de875fbb4b224c9ea9cbf1168d23e8ba228cbf44b90e2b2459e44f10b3f4ef2ca1e560b28783885a4e4f9e88d21d7eed5088b0691657654a0c8c9197791654a5c4688d3be0a7710620b2749afc9a09e9594e792a5593e47512b29cf25488d7cc5c54a64fac111130941444e28492d1f4ed2c8ed20a45d1ac144482a2e95a134d348bf415524f436cb4829f45bbb532d1))))))))
(br 97
(br 84
(br 123
(k 8 14 0x2463e9726a88cc488bac15b3189a2e262ad4b63ef917a1d7354444cc14fa0fe5fbacb325e8fa5c25f0f4bdbcd20eb97c4475cd5ea9d1333ba1e4cc8a8f588cbd0f44cfe122469ecf9262895faac9da5e22b2f16e75c7e8225d2716f3117eeb82847d67274c48fbae230d0b78aa66305152dc5e96a972867f2fe4e878bd89bc459a5e47d464d5474ee1e0eb7e93a469344ea1a651827c966ad17a8689d2f4e244cc13e47da1a8fbacca3e4b356e04d24ec88c4c89acc87a6a37a22c113b87a3e4d626f912f88845ced4b87a3eeb3e92d1122ae274d15aa6be4a691f7e87f86bac88a1a878738facd2205ba2c9b34871444fd409f4414d21e43fad4f140ab41e2719ea9a1c54d8691f7e9d45394d3b9122257e2a63bd8d4d2cd5a8d98859ccc4d54d99c442667fa6967130bf99c5deb29)
(br 81
(k 8 14 0x10d0ef91bc447d0f3891f3ebe4388459c63e48c38c7d7e4bceeeb1351bcfa1e28b3bb04292789de5e8783e9949b8fa5c3792f3bcee3bc2360a6f56a4c8a889a2e752048d5f837917a5a5c4cb065e29a398ae15d0297305333ae3e07592f414bd353a8bd37a536727699c5e1ea704bd31a6bc529899290ad26af5b3bc6464bca28ca318329027145c7dd622677bc41028b89a3ef911697a4677a3ec199856d34536669da5e4d54d91bd4409e2948f93ad234c9de3ad1671879fc4455643cf1212968fb293a819e672912987bc51a23f3b21eab45c8ba3e55be455c4443e62848a5aaeef7aca50289)
(br 95
(k 7 10 0x44c556524ec8c2f51244d1b3113b1f09d9188911b1513b23aa8811129d8f844a043abc6628b1160b2bd444fe0e28b115234ca0f198a2ce24ad367f3d840c7cfb252559e33144c9c47c631d4bd40847c917e9d40cb1f45af48891fa69ea8d948912361a0c6959fc11a4a4d323aa92786863102478fa2c3a91a40a0d3aeb)
(br 130
(k 8 15 0x11345c435f72f28a50d6b1f0f12de5e379de2763e1551647d9793518298a4ebf1313b1f3fccc4985aa4dde5b8932225ac7d2e47c890f1348f1274fb151293c4d22b68ac10bd94956868933bde3313fc9c25c993e91a1fcc109a9f5f2608bd16ead9895d2f13199c4652131448fa7f558972353112e7d0de89256aaa863e84d9754d16ead989fc899359587523662a727a4682ecc55a937887f29cb70e2930e25f07137a960e331a1a5c5392f49acc978752366229c234f64b9fc4c89734a4e574d868972cc889f43295a5352e2b567454ec3c2741c61a4e9fe4e4ac979274ae8a9d16e4994e97a232905b9274d95c361eeb)
(br 137
(k 8 12 0x999dc4d53a7894d53d5f9497c7892f949bc4463e2525166a88d3c244b59497a266231fa5a5c274ea5585d1e3231564ecd57a1d4919828b94929264ab8882225e9ec89a6a742669af114745a5e4d493afca4234ee44aae667f0fe4984b8ff0d3c646534ab2629787f9188b09b2e9fe9af15e8b088d1a69a9d0893faae6a1e49898259d1c2b92622cff230f21be8f2f07d6093551d67610992748d3c879a387f9186513a7907b4b8fe1bd16bd0828d9ad36522645e95a1f6c226a499969b2907d9aaadf30f)
(k 8 13 0x558b64ec5439acc7891f9685b1fc95c3e1a515094ea5c212971fd3aeb03fccc1d516398ff0f3ac91877246879952e75c25334d11f43e9a2762e559230eaeb40cd45392e05f5361e7f21e977893a03f9f61e9755af45392e1dca71fc49e1a4ea5c4ebad3225c879fd57112468b89a909949fe4e48d273e529758fd534d72ccb095a81166919239493348e9a992c2134ad1f65255be61e2dc970fb4c6128aa227f111204f129b294584cc8d1f3fccc2dc6f998971bd260ad3d9123c4ab60d9c7893a559025f3f89913246ca446bc488a748153c3c8887d236522b5020fc5f2dc7f4ebae5e03491b293c4ee1d52937a2c29a994a5118f82047594c7dfa97097978de13a40a52a71022ce524ea5e3eeb08b26cde222329024ec7c3e93a574b89d3c43f6621c49b2246f294988ad053513b11049d3532469032953c3e9679))))))
(br 96
(br 85
(k 7 10 0x8b9fa97117478ff3306b234877783f52146a3d2e4149ac4c8717a44e6b213fc9c2f63226a774689ac4c9d9217dcbcfef70c61aca34694e11e3dcfa1d5668d4b88985e96535a198c4d6876726a415219dbbca69311f45e966b28891508d2f47db1a5cf19acacff0f)
(k 8 14 0x8d23e99132b525e8b8991da718fa8c889f21fd32a707315d12225322347d0fd3dd278f85ec7cae97598469c43a91a8922e1324f8f9f422e469783b13c7ea2e3e3f4978788d3f83a9134b43cacccdde65518fd226ed1da3a9124c9f43f932bd53887087939fc3fa8c52d22a708b1fd261da8b10e71225465756ca44448d75817b271c61e7e9d47ea1e8d4b8bd20a752428d0fe4988d88a656a25c3a9325ec3c8fa1eeb538691f225a77a324d0b54b66a779f4fd948329131f44dda750fe46522bd10f21f49318d1194da53d195ea35468f16a56946056ca4bd9984caf65f197b82f5de8ca8e4629c4b9472f0bd46431a35468f1324bcf70c757518ed538bd24eed1293ea628d569fe2641482ad449ab4415664155a1df29112388ca4a4fb3551a345687d0fa7f5194ebd27a948b3a68a75ea661ef1))
(br 90
(br 76
(k 8 13 0x28e667ba4f172531f1ee1fe4f111117ba56445099392f4242ca1247c9e2e20b27112f78fa5c3dd2e1458fd050521f592e84ba1ec53bd2623e77c9ca1a3ef72570f88acc13d8a5b9de56cef2a678a1b2f9385921a9b4248fcccfe5c4218d62a98b2f0d6b709e15a4f94a1a4f43895a4f1ade27f8792f424898f12ec3c2e90d11e559389d468651dc4ebd58b4b4b88d1123b9fc3fa6c869e2ef51c8c2dc57e268f9fe665147f0b794c7dee25a88aac48ca54587be415a17d3b114265e1128d0b34ae8a869c4c5116388d6b7878a30e244bdc28b414a4a5c464e4a58a878f823e86b168218a9394a4628b2788d2c9689d9485b86393a752d88cbc4ae1e86c151eeb)
(br 68
(k 8 13 0x127439117ba5c5f90947cfe77a8c459054b8769948bd5d46113415179c8e6a32225e8889060a3b50545d4697b0a3c55c55d1e3fd0d464b489a3eed10e7f2be8d4b94b3dd0f21e7bd7c7691f43cf75e95d3615cf71668708b478ed262bd2ba6cad93ca48881d727319de87768359fc3f92777a1c9a8eb7698d7a2db394449a917aca232525288bd51a25c4ba348490e6310eef2b27a93524abd849fd029d1174ba4e445ee22246a5e1e49d0f778613dc8892598c9c7cc3cfeab04ec25022b4848fa7521e8d948899f41de9328cc60a4bca587f9993193c4ddaf1)
(k 7 13 0x93c8e2648c93a5c9285bcc55b0f948ad226971ea3b88756c8e120fe8707f87aac8fa1e3d49cab4fea30909257b9f4ed62a5df281078c3c78bdd36569290fe9d3c4458444febf252ad28c9c5e87f94c3e461de47c9c47c3c8f8eef759844cf73faf4388fd9090e204ab195ef2917a0e31347ddb094b84453a7917a47ddb0909d9792f76ca5d61fcab21e7ba6c1fe5255ab5f291)))
(br 86
(br 81
(k 7 12 0x1d62adf2911197586323e879fdf281040a7448a130d1fa77ca64624497a1e8fa05d623e87a05f20ce3bbbd134b17e8f89d4a440bada20feab0fe77a0513390ef1fd1207f8f9a5054ea1b150798a898c14ed449193bc8d0de3fbb43891a3faf646f1)
(br 69
(k 8 15 0x8907f2ccc20ff23166b73ca644c89121e99918a5a45f26512f2fd4f12284c7d2791a6247c8fbddf223335425d60c547d32eba2877a9e5fa1e93c8c3f6962264f3121ea5a72f994a0494a120ff0f0872fe4659c9d094884f47cef1fcf722a535153fc3c7ba0aeb4cc340a2ed489193ad021fd12314ef0c547e32829fc414e22468ac3d1f35add329d0a6d3c46932ef2b27aa132f9191916698a3476b16260993b90f234c417a4ccbe467f20aef2fe4e25f154cd137b82dcf28d0359fe4659c91c3486966b7a6a64534febd262378b34c5335bc161ef1)
(k 8 12 0xf91851524653626f11567885ebc4ab8a8ab44c9c538a709e7890d8a9fe5e26a949f2a717a132f1a69f27f89c3c5f94d2ccc21354a503312ccf92785f8feab8a88caf459ca5e2f717e49cfe0fe991494ed418fa1c88afe1aeb1234084251f4cc8c9e44c77c8de2414690ef47c9e998a82049977c8c829054cc564e2643dadc6709e109a6a6505788a0a9a47e0a998a9fe1e13c692648920a13d33152cdee24e97869a6831c7d2743c442fc87a58872fe4eed0ff0518a4396e455053fa65d69d)))
(br 94
(k 8 13 0x59d1e979df3991a8c89a4e7b891d0d2f21375878a33de729702ec848f083292cc3dc9b368f711e9b9092512b2ea6e1e43cf73faad2e5a43992f1924e4d90f7792546d644792e0fe5d559a40e68a9fe667589a9761e4bd0f1fdeef5127319361ac872fcff094ea247891e11ec528e48502a74b96b1de20d8a3fd64811164bc8d3a27440a9c78902918e2246f13e9fd469908cc7cf74b862a5d1e43de20894664289a3d3a3ac759194ba045f9194b8a2144bf35a3c43d134651e3e91323277c8cd6f111e454eb5fa75462fc974cc225315f88f4b8592244926b6122aef3fc9c4b8a344c89478594649b25e8913cff0f12e878893f8a6964895fbdd5691)
(br 98
(k 8 13 0xf72530f3ca5c2ccd27a8b343e5243c94c8d029d266909ee7c92d2528d435d623d2d23e8d0ef0d5983cca48f43481027d361e165d64b50d0ba46d36422050d7badc3ac4ae8b1f05da2c3ce61cc43ce72b1de1a52d133ac2ec851eb3242a587f7b8b3444811f61eab4b8ac93388c544a502eb0889fe2a3dd0f1f52eab10f91a2a2570f29b1575a4225c97a82eb7badc97a3e7587d1cc7987897d6487a3f458c8eb222f72830f7aacd3a9911aa69da454eb4e894a34ed10f8a92e4354d75a66422769b09e8a9d6997b8f104453a86c3c88bdd331504f948ed24a7ea04f24c894a049987881265ee970819a9414c8909fe524a6322431f76bad4e25c7889794a343dc8746c448f9194bbb45ba223e91e1d4958ee8d8684f11f194ea656691)
(k 8 11 0x11e751e28d22a23e879d566b70fe11aeb5396e2ac2dce71f14f0f23d669110f3f8919d447a3e878ea8d5983f9b488a354e4843ac150f11a43d1f3ebdd6e9712e43cfe50c8d53a8c2969cc8ceb408eb46899d3488c544d8fe2229b87a5d5607f94a0446c44ed23e5188f9fe6617425d1b35267117bd348ca231523287a3e4643da34409fe56eb539271231944475bb4978eb25e3e87888a3e4e8ca642225f2084bbdc515ee4bc7d0f5387947a35669d)))))))
(br 117
(br 94
(br 99
(k 8 13 0x7f4396a25e3f9a6871a53a0ed8fad53649ca3a6b1f0a23fc4c288ca1a4871f4ff231210fd91afe3eed4fa24898ad20d0a44d12c1034e3e1466691c84bf0891fca296c4d3e23e48c43c7e134103fc7df32d5692725c898ed8fa6d6a9124650c5b8b72b58b159785b9f4c53ee427b92b4bc1fcfb278289726c6f1fc62cbc305123e8fe9f8992f50413e632ed1c94887a0a0490a5eed08b1fc9b899513150f238fa640bfa3cc44fcce268f91547e820ff131321065d9a499933899fe73278289712e424fe1fcc63151343a0417e7f316266f0feb79788925c97a0c7f1673f85326cc53f63e871fa24b714d88aa7284d4527212fd3fafe46a1)
(br 148
(br 64
(k 7 10 0x8926c224c24596a9d28635c7f9988d1fe26a70d63f6ea41a8c628fa849ea2dc34e135d3285ba465a34cb75a87f43c7d82a640e23e8caa32fe3e28d2f878b2aba8d267051aeb5898a32fc1fd465fa26650ba5188b328bf44ad612a9)
(k 8 13 0x23ed3234b50fd1269243cae9b0e63f49b2991f43d136b8a1c7d13768733fa9c4ccafc24fe1f5097688b25dae9f1ae4cc8fc94fb22682bb4d27a8a1a6cfd84a748f90f47d6617eb54d86b3b54613f270a3878bf84d042dcc27da345b90e5fad53a9106b9f689ac8651f4915187d1fa3fa254ec109b34cc5328a78ff438296a414f713e8f96a6b28c3b89b538d3242c54b8fe09d939953e5da38a3c7c1fd3713226c529e314d787a3ed33792742490831a6d471f25a1a4551f60a49c27523555a8a3286a70d747da65554393a7ccb1376889a8669a7ca31a69389f28e869d91832c84f72b22ce1e3ec156e990bf0c62b8caa38f8d30a5d366aa387899d547dcf4a787b99d342d4fa48d74424ca8291a5acd62625c32a7c7f1093fa8c3fafe46a9))
(br 78
(k 8 13 0x76889a4ed74beb23b439cd5228912f47e4a07f93d042cd6f2f8a93b1da5bcbd0590a647aaa44951599a265063e2a4b797c24488772fc28d247683f97f25aca84d223f3b1db2f1db2328e768b53b66b491a64564e4cced908b53b65e3f64643c7f4be4b5944893a5e566464bd6f151464bc822ddef250a22dd1a24639adced32a0b214c89abd489a3e2de2a9a9132fe4669548b743c76c7d4121e89cd43f9521ad6f2f12e5b93e3f91f4389b0eeb73f47f2a57f2384dbc4c95944a4615982a2482a664211205f1fd028b29d53350ed4493321898a7132b70919c532549129f152bf152539234c9fc224a945862a5c7f2dd332f8a890c1c5b8ff2f07f97c4c998d63fc8e1353)
(k 7 9 0x3f97f2709750932519532f25e5f8c63f5461a48920a9990c1c18ca3838b797907908a31473f0a35dcbc2865e7f91c2490a5a9c94e4b539378a921c9797939262a95f93915241672a73b43d67296a6450c24ff13))))
(br 76
(br 86
(br 99
(k 8 11 0x4444fc8c1853e4b85f4dc7c166a5c464e2ce3e1763fcfc5d98b1f91a1c50c8c96e3fcce22f723e4e52d3f9f2112a127c44c7c4b61a50869a863e7f88c4c1fe669581f53a9f226a99fe4f050834b90e284b349c5992e465dac50eeb70ee18d063dd0c9e1234b916599c46312e1da53439153bb147e2ec218a631a845652329a5c31a0c28323298c511929c7c7d3c8430fa4394c63509076f079a19198fbb4ff2f)
(k 8 13 0x1fd3910e314bf190ff25296829394b6269b4244155216eb52228ca128faec88a0aa92f91f3dc47e2313415364e5272831f2d4888fe97a3ebb43d141fc899ef19aea2a0fef71a74b9287ba2627e97274bc5aa331fa2889c6449c7f2de5ea5c9452e4e8fa261fcb797d15da23e898972de5e439946996ea5a2a246a5d0cb347e222de1279a68c514e23f234b8a949cd34f88fb150f4b12e18d6e25c7f08645612b7358771524b9fc7aa122cd1fa297cba22ac543cbe821272ccbf450fe27d0fa59a449e8a7d82a74049bdcee2ec9343c464e1768791882c9c9fc8c93a5696c4cfe1daac8358fe4ec46263b60b270434e94b56509358ff234f889c8c95a4741159958b5d164f058789724659a7c88a4659a1c296932cd4388bdc7685f4af3988c4e3f0d))
(br 90
(br 134
(k 7 11 0xf235b14445059387bacca344e3e712468f88735e5223e47c9e2249d1f7699450d2393893222f756451c8e7e21248ca420c161e7711e439ee82a461da8f899231ee51ca493c161e213292bea08f748c4493a969cbb63e9b282948509bc7723eb24452913f49a8b5943a26314b7495434a5ee082a2a3c5668b0f8293922682d15db2b)
(k 8 13 0x3598a3891348d254141a75992a8a515eb1147859a24c514589bd462d76528d20a88889a228fa98978b74bbe4167359267387c144dc468a1c489871889dc7ba0a9b154329618f90f47e5e7b8d789a44afa5ef594913444550ab05166244e2244654989b5d9758f2d2124945b8ee47884cbcf718b132f90f452275d94897a4449e1e478a4c9cb797bd4698d32dcca38d162282a744bca19a7231262fa5e4cd2f4151f2788849d2e3796f25d2797d143152e314de50d270de4392ec597ca418a2a9233342652266919694f4b4b7cbc27ccd2b49e8a8f89863cb421d8f391552275d48a13291273150e50cd35184dca43893632c46260838ca95a1e72c597d163eed))
(br 96
(k 7 11 0x284fe6d03caa6227d0575185f47c4160e95a3e6f59a3447d4647d13226c55385f1bd1f23ec559bb496927768892cd1a29c46aa4ca0ed8f90e3bacc968b306527c4ddaa762843c76c8449c4d8aa72cc44ebaa93eca41f4ed3f98a1f45522276a3476b15662227d54a3c88a0a8c8949f52d3b58ac7)
(br 98
(br 91
(k 7 10 0xa2a9b0f45423d1a768734e9848cd9425e325362a5d0614b88f468fa7691929a54d33b0c553a6b21a235f24a439d149118ea297491c345648248a769a1272776c84879159786125f150fa2cd3b0f04790469246570da08a2a348a9f5f2f7)
(k 8 14 0x2468fc344b91f43841e828110e932327ac8cbe9d1154350f47e8243e5247dda119496b30713b4a5031f4390d2743ebe48fa1f2904eda68113e3eed90813ce66f10d39a67591254e891869f2817b92d4a476cac7c87f2732b94a0429b4f57d5729f539493e26a712f44e52515414a4fa1452ecbcf707934d341765e2474d89ca53a4a494c4c8f8488d32ba0bde1aa92526391f4ac77868a0a52928538f92597a5c979dc21e3e9794147dac8691e2829d22b4d97d64ba4bd5911a3ed1d6b11a3eca497a3e87a3c4be26c723e8995995c34de47c8f0a0cad198fb1c3c8d24892ba0c343b8d623cf29d498a292d4ad19908c724495a76a59074ae8a9743c7c47a0e8cc4ddab3))
(k 8 14 0x23d2931c1be8eac9262731f88c3447eaa96bb4889da9d04ed552d2e92d1e52624c5d0ba9da08c718c3c8c69d88c9c31dda4ec644e848c7e1a29d392465207348c7c94c4dda1cc9721a4791f39ce6228d23e31c9da0887a268d27652234639b47d0fa9d8889f23c318669dc7ddad3057196524794120a4168353282227274be220fe5dc9e0b452264460b293e8b320abb20a888f75ba3c3794e3dd6e23e4796567294694114f88ca49490f95a3e91d341968a206521095b96745a09232de9a0e232d544ac6594a234521e8aa134d2ecbc24e5288c4c1e5ea3ea525b6821a69af70be2ccd2177112dcfb054e91f49c88a832b23e91a4ebb13b2ce3e91a8c1f46947e82273278887f94bdc88c4c27c7726e4e1265156f0f95c161aa9)))))
(br 70
(br 148
(k 8 15 0x7318527514f52442c8e61668a7a87748acc3d429e2691344ba10f4d99c4d97c2fa9c44a3cf244c59c7d0e1cc4e94f135f849e22154599f63e28e1e891ee5f88fa5e5ed12b89797e9113935e26a799ad42bb13538979364bad44bacc89a9d22c50732ec4593e831a2ab86322cca5751b045388f29c7da7a667d94d088d3e8aa69765e47d0f29b2f518446bb27059c46bb0f21f0d82820a3d4d0ae449a21bc820ded14cc9ab30be47a66b589826cc4911f423e66539a34d27425c7729e1e4cc9f9dd19344be55d1eb31338ca26f57b87ed143290691113999a25388fd149126d344591f44e8a9d1a299a3289bd57ea9)
(br 134
(k 6 9 0xe7110e624eed5691324f3b62d641fd5a41672a109c9e55a2969f92baf92b2bf27ac9e48f96b3988b445f89597f1f29cd1a68d144c8fbdc4eafebe2fc5697f2717e57d4e5acae0aa9)
(k 8 12 0x71368bf31966c11760dea31168712b349f2bf60a843b9119791f51875536263d489a3f4d5f8c12cc32d360aa922215b199a83f94f137c8ad2d47aaa4c625e2857e51c6452d52769f3459d96d1f4328fb4505f1bd0f3ead45f91349d3e2665f3f81fcbe27cb6a9a2ab60a8107944457e724e51376895d4e224e50f0fb1182a2434d2b88933b0902f95a81fcc61b533399134cc769ce8aa11f2196720cb2f47ce6a3609711f64e56af915f5a9a3111a253d341951597a562d64e4466617f1349d2ba2c15528f13524a895a8890859a9334fd4588c645148988ad48891244632b368868cbd1308b34bdc514f5398d2bf0d13c94d7b8f51a57f111f6a2c15529d)))
(br 91
(k 8 11 0x829f482a5cad0849cd274e894c44f97b8a72757e274c72324cc81889f2f72fd5a2427bc6490ca490bb58a9113a639020fd24f0d3a9e56a12f63ab5f223c35a425fa742fc9097e18cf35993c35da204c70c72730d959334e64eb582a848ca121d65248d0f7c894be422d5a4a53a8113a7521e426327c859c3d09949765e274f927a4e89d9489d31a04276229492748e1a755f91922a8cbe4274869d64e2765e99c449787d196661fc459f669868388ca932ce1e0eafd27633297b94524ead1f629b0f444e69d10f958fb2d64f0d24e2b493c468a43e5221f2b0af27869f60aa9)
(br 79
(k 8 12 0x119222465dab309d4087d5183ec9e0a41444d2340945869d44086322cd29d5faa4344d21a55215327828792731f48c414f3277688715269112ed069c5434aa6663b43eaa64f054e81e4d2d12323f91f44d2344be42469398cf248d0e2468744bb420d1193a6705638f94641fd529689d3c93d8c9f33b13a52dda8989d4187f28aa5c7d468720e8792d0fe69ccc99ce47d94599aa6261fc931a68910d4c5167d8433eaa64f0540ab41da7ea8d221a55223e7d974ed42810b1343d27829b4378f924f053691f445fa7527244d1f3a91342a4eed4786d3f4448d21fdf249c43c7dda49d1382ab58ec1)
(br 130
(k 7 10 0x1a67d1399591118e86ce64ea10ed1367d9492726cd347a241fd023e48987ab459a9a1f7454e87f0fe5389a936811a61f4556894c3c5361f2b08f5ac9e1aa90a7428b524e8ca84a93988511936a84a924eb54798ec1)
(br 148
(k 8 12 0x5149c48c642263f50247d1376a9d22c50fd3e842c641e4fafd0ed42b154ec11821f4f23052f488629f5f2136699fa8910d4d9a6d11fa62b04ea0afc7e960ba9b89a5e47d1362a449391f7e91f6991347d36897687d3b49d13b270be3b51e1134b8fbf451b4c43a5e3b52f4e626c540ad47c8c51fab54090d166868de23efd4349ef708f9cdfa2ce1a4e9e443692a33a8792ec8c8553cacc8fa1e21f4d9794d89b147ead4baa9)
(k 8 12 0x31454ca22333f2327acbd1f43ab48490f44ebe25f132270947d0eb51137d9165a8eaa90891e56a4355a274ada681f542c12a4899524e91340ab469879af8bab5318c127e8f9122449d1a30d34ab41f43f5427918e8940ad50e11e63b043f423e4e13c8fafc34f21fa8f1fac74490d54ad4eb1123221aa7176a16290d05d28cfe632122068a2473f12334c9c84c7e1a87569131e4448f26304f1bc8f3c93142489a4e8f31d12750a13c8c744a1d6a28489a565194550a3cc760bb46095223e875a8b5042cbd5a5aa1c60952273135aa3ea631444d0e44d0f22687a3cea21d02b50eaa9a284be2610e3eb143a90e9b8fad58ef9))))))))
(br 107
(br 94
(br 106
(k 8 14 0xb31fc53a130f09fa62ab26e4e2cc9f8318e27398a9cab87ad48789f9989aa9c9f89a2c59887c168649df649e1691a5c42d1f48d6a10e8d4e93647d330c72f22b0553aec938478fe8907f34a74999194d6268b11234a5c9e22c9743a8425cd6031aed0f3f177074088b43c9714d8fa2e2ce66bb3786b077d2cd69709726c7f90aee469916e43d564592e4fd334386b1441fe124cad43fa864227c8b0ab27d132743e2691)
(br 148
(br 84
(k 6 8 0x21e6321e734cc9a8c14c4fe1c5233064e10944a7c7c90944a3da614f5714e45d361e2135723e93ad4a6c3d2f13)
(k 8 16 0x266a70929f45832902a75d90b55c7f0fe4d90969c844269b0f0fb90bf52e176459a7171fafb3b48994e1a6779fa61999da2345d93ed38bd643f62ef507f3be9a1fccb094e9311024c54342cfd538d35592e4f10b34dea5592e6b089d7d0b3f52e4cc99d7d7626da6875aa242de1e2427b2cda62665bbe4b3458d33f9232124650b43ccc4b67e7c96627647212467f5d8698c523ed342c6640c8459c3d2e2ba6524659d649289f9967b09266858971fe46f55aa645a88b1fc99a253e1359887f3ea254e24222cbb99a1e3f96b594cb045b8735990f558b34b88ba16d321640956974392729648e4e4b93c4b9572d156266466083d8ba9d2ad662244d4bad6420774eacc232b096c8d93a7c8789f23da6ab0d33151fa58ab2ce1e27cb393a5e2691))
(br 85
(k 7 10 0x4f0b54495226635cbd225f0d682bbc2e9025387cd0d335b8ce2663996a892a490a2691bec3c42d0f3990742c87a168959885c9d0f89a5c45d0b11f33448a5a164553d14244a7e67174388b9da4b88f5aa24a592e93a464224e27e2e50e1e89828b508544922ed11248a669f0449027799c3e26d3)
(br 78
(k 8 13 0x12e90a0b4313541616205350feed10f639d8769032141686830875d8b72a4a18a88383822cba332424b27c8744ccc16e5d979330b787cec8793f0b9092149d0f82acc8b93342c4d489a586d2267699c5d0e49c49eb28982b4c4c9a62347f43cd3449214252e42434d125d8a84bc7c2e8979ac3c3b5a69f5990f1fe0f13062cccd3839334848241d0b45d217a90b12e3f964769961254899cf4999334f61697c25120c51c51641912598b78accc44a2a174b759c9c90a4ed348d84204875d88b8992141483a2c84a5c769594250221c84cbc425024cc8646bb418971217d89ac863e21e2f3f3984b921419162dce69924425c73469de4fa256610491a2e891598b85a9ae468724f051221c443a84d20c3332d44fc5c3493eed4490720f4b1231f4cc85a753)
(k 7 11 0x1ac8fa9e667f054cce6283a2c4db4c565324f4a926e6249c82c7d1742c2e9424d9359fc85121fca12a49b91aec24f0524e9cc4ec649d1385844ad50e0ff253f4990fe44ad49fa9e429711745860c650b45ce61425491344cc523096c19390b48c8ca97134b83f8c635c8c3592e485051cc6b44c2da644c44854c4e2a1524b60c9c1028b539134f8205127cc4d53330a9858449229f1f2a989b4ec28f)))))
(br 96
(k 8 13 0xa920ea122e97a7ef94145994223e3fc4d5244d1726a1665788c7d468d25ea192f47e962268ba232f47c8f9fe6645d1f9f91193a641f54628d3e226a90fa5aa8d1a1113fccd2716a54c3d328f0c51f489539461e4449d55228c549953e077a8cb53283fa9d8a5d0e63189729cbb549663bd467d4c825ce6b32ae1965e19626a909a1f4a68c89f55d1218c2647dad8aea922ccaa346ca429d52227334f887a9cb58289996a8710f4596a47d0f3ea8c4bd135496a233571166551ca48996b0546891c4c44ca311b59147233284b8fe51c4d0f3eca48793d112b393c1532f1)
(br 90
(br 76
(k 8 14 0xbb4cc49d1f8290ed311187a3ea305587a3e971764a4ed3983faec76a2273a1843aee6626c7f2dc8769888a1c9491f76a228913b8fa5d473f21e4a5114152d434779a6ed8fa7a4bd0b43cee4450b2230f7a86a9bd11094c263eed44acc3150b23ed32dd3a2ae5a11f8592f8991f69d160a235aa12f4cd568d1572d8892d22e47d16518ff3376c1c449ea9e90d4f56e087214f53610e6b27e430de354823c4ba4396611e5521cf76321a244f549c8fd0e521de6b6ad2d2e29e9e9214f4c68f26c27a5547966439372969835a5c9b27a7f1a6564f526d8a875d84d9dc869aa4a49eb54aa4d9fc6989d77a1d4723)
(br 106
(k 7 11 0x28dda4ec243da462ac9b8381d64643c252e9107b204879c89f9ecb341cf2a112743d3355826ebb294e53d3c91752d0f13659a6327828b329c87aae264cc8fa2e88aed0e1fc9ca629ebbc8bbf477aacac8b33e88bce6da23e87db6628d13f4ce2e26b338f93389a1d4689)
(k 8 15 0x4e9cc8b979d420e9d84952888a907791a7652811074883da0e7950bb441d430521e89a0e41c5989740ca44ce5e34e27111134b8b369bb5221364d497a27114b9d5524f485a2e28e1efd1fa1273eb4c28c2fb4cfb392160bed38ba4e28e1e83bf66a8124e879614e5a705087cd4fd4092710544cfb2d3f4eb1127e44d2e3bd4609997e7f1744c2f888cc51f2769bb512ab22651a0a1f4773d6523c4ab073889e42f89b3d91f43d6621c3bc4cb34bca52244c59a8c28d2e43d234bd1328d67290ba41e2651c45521e3310bb52d594391f11f1751883d844790755ce6273525a4c4e245c3d88f69c9e73050599f6c210e599467d3d67245d0f21c87a8dfb2914620ad3478f52bb491a65195c539473394885a269728c82a26d355c45128d)))
(br 98
(k 8 13 0x89a1e8d3b487a2612f137ca047c87921e9e27f591f3458ca8425e5234c794c49740898b4c97769314543ca269746a4428b136990b2431f0e649c3c27c4d2e99013c9d999337ca65162752907b48bb4f91337ca6642b70998788d3b4a5a4e8794b43e26812260bb4d226ed908484e74344e1e994b889a0e7ca043f50e3b4f2a104f8b90f898ed274a68899f5da9790a65a6ab097a054e24683a053a1da7950883ccc48d0799d2c534f941e8a41e672f2467c89da684b9953f3e52376c8532bb10f7c95620e91ccc94a470f4c8f914d99891a5e1e9914e48d1e5152e274975590f25c9d13187d35265d978889329716d3ebe51913e559455352d4cc1e26a9)
(k 8 14 0x43c27cf283ccd2320e2673f455232670790a441cd3a82827a74f2a104f56e41998712de123e8ed13e7114e76a35120b727c3c21e7d828f243a5c77a1e8b053c651aa350883a4e77a1e8b14b8f9273690b48ced9084f6169348e1e9723e1de8cc7dda46435bbe46a34cacc4867e1c65e16d464f33f4be4624cb7212818f8872351241c3693a45d473f0872f8fe930da4650b599bc8c853cfe2e8584ce332f83bb4998fe1c4b326e4251c8d32bb0f94cce641c99be51612613a974c9574109d458ab234e7335989924c44894ccd668d5d92341cb32474d07f43d321fa87acceb292468b891ade1ef903e5072cd6e8b998ab24c1cc9d59ade1e2345b5dcbc55899ca51a23f332470f4c87ca34995dd2cf22528b43cab1261163b97c949be6643d4e8d1166992e87a66260a744a342eca74cacd46a9)))))
(br 122
(br 94
(br 120
(br 76
(k 7 13 0x4f9ac959139492b485191367f9d8ef978478feb5a392723c8589f3be7697a1ed65d1ee4860e1fca6ca52f898a0cad214be1e6f0b23e87f29ca1a5e7e4ad2183a047b94397a42b72822cc8f3485d2f90e11ea1c4c23d6a50d214d974870faa33f84da8c875d83f8be77d9c51d0c439434f64e1de69d9c4bd0e9e5b0b23e8d33bd194392152cbf792ae999a6a5a3cd723)
(k 8 12 0x44cefaca6a7d14da08519bc3fa623598a8b34897a2e3214d4bd3ca6cce52283270a3b2cbc978d63f9bc4c54397adc0ff41568519a66b2267fa6c8c48d4b4be9b3584a4494a5693909978a39c92916a9d26c39a9c42e72979f8ab2130f9888b03fad6729726cad07f5688f4bcef9c87f4ba8e4628c4592e1fc8b699131df2351ce434d3591c260e8125ea690253529a39295347f9188aa2640cbd294d41f5825d826e9b0f55caba5ea6cccff2351860cd51312e60c65157b90720f3320e8ac4d7ea9))
(br 99
(k 7 11 0x56b0499897949152172917e24f4397c24f9a082ae5e5fa27093e4a212f090f644d2f293e56a1ee899fc3dd1799a16266f9899ac4bd5ac58ca4420cd39581ce6a2e9ef0f09f3893717a189d2ac9f998558d66510eb585825c7f3eaac9494d9a8299c4d31fc6199a7c60ad62689)
(br 148
(k 8 14 0x4cc4d9473f398d3246a3166f71eeaba587e95b136849fcb5bac8c9988b4d5238ba12274ab5a9ec8ca828492f2ad6ab3938b51eeb71465aa041fd6a8f06ba58899fc6b93aad2e910d3898739f9020a3a1c5c5bc2d134b869a67137c885d0489a35192d5660c54f91e35c9c4896a21d3ad313aa3242358694ea5c2f95b32a32bb10e90909899467f91a6484a669f9023e62e4ccbb2127f919170ff235f850d2f177b93329684a5cf908f699572d52e519093fc8e26a901fc5ab4d0f0991957495092d61604fc8e4e8b06b91a5c1cd0ebb8b8a913e458fe59c9c9ca12d315234d660c27fa6cce264953344c99a2625c9ba1c5dee89)
(br 85
(k 7 12 0x10914e9d28e50d1334e6a34cba1fb3b45d35176fa9721e1ce2e3de8eb508f0594d4fe973e87325c5aa6a7f44b0498a5e0d7199da9a466821f4894668e49d212fcf75b8999ac891f42cc978c92fa0c266a910b54cdee5f96e4cd091467b9f66aa90fa34c971fd122d51725e51c3e624e469a5c89aa60e81)
(k 8 13 0x459073fa64459a69b116a71315faa41fd521334b21689a0e91ce4daa32327e98a8b8fe27c2246b458b73fa664e26a8918246566997b9270ea244b5448d63fc8d0b6981f26f1ae3291122c15187f2fc7ca8c8abdd5222a60c9c519ee454f930667171470b25e999668a854cd5822652f0d31fd3254ccdf313b0a3c4596a455234d63214449ec248d277ed061251d2f24b232769788726c8f91d6423cb34594f352461ee4b0fe5d45c6997645c8c3fcbeb213e8b29e6b534492f2132320e25dee41d7f3554892a424be333f242859152ce5eb727a8994690a96848bb2f94b4250f2310792a428c8c527f198b88abbc8ac6490b1477a3262a044fd1539ade5e0ee3fdbc5d97c165a662a1e475911959a0e314d38a92784851c1c974092f166f75b92f13e3fa8c3fa32859a652d8a8791d05329d)))))
(br 76
(br 86
(k 8 12 0x12e5f1bc459764bbbc505e22ce8a29c9755c3c95a461669fc2c59a7f2b48d764e5153c45998a77a2c4e91978aee6622e91b149196648e5217e232712eefa5a1c29cb74e9634eca194191c9c498f113d57333f841d024eb14b3458314b32ea74a18c5a5aac43e86f14bcbc49d66628a68ab7ccccfe29f234444e9574b4b855d361e12226cfeab24f110fe9189f59ca5a7131137894309b25e871744cb3948b304dd0e7e810b399a2624cb3a5a7489aae22f7)
(br 90
(k 7 12 0x11159421c35c1d232cc1ce7e3591e91967299e8972cd0b0d659c1c11e7f919672921ef996974598d6628a2c4d0f4795652d274cc938b399d16221e3132dc89cb6528d27e5992b4952f8385b8fe9797c62a1e462cc17cff2394859ccd1310e24e9c976c52f8b44fce62fa264308f48838c9c8d246c53bcbe23447b4cef0a2c543d2e229d)
(k 8 13 0x793dc59a8c59913166f788a7444d6644ca3918a31767988889a9c7f7c9f485a461f61e49d0f97a422227d0fb157b8911cc4f45b9a74d78a142ac43a3c37bc5a66d0b734d2e24cf296869d05e27d21689897c4e5212e399e4a988a3442cd3a085497c9fa1e7388a7566d114e598b378843e1677d355612d0a391bc61621ef177d34da24e4cd273dd1e4cd2755c44fac1097166794792f4cd560bb999e652267130b32acf27bd043dd223ca532d3e8a70771bce64788fb5accb5a422cdeeb705d3c92eab468439ee5d1ee11e87d2cf7166309232f8adf48ba2729087a36da2462d74559c9c41e5e91c3d3310f91a6715bec453ac5)))
(br 124
(k 8 14 0x4b9a6a71a6ab10f12f2fa2643a1e8b10e8b91394a8d0217ea307f51ccc4889a9f5470f55933267171168b8792ae671363ab46989b22687b4d5645d2912e87aad1a11363ab43998e43d6e5d10f55a352212f1721c1ce1eb7089ce54e2da73518a34ba343fa96699338b92118e69ce626444ad87aad02b514e5a91e0faa30fab563889b1d3e14f0f10f4288556c648787d2b6667f15a31d0f3eb1556c12462ec39cce2e2348ba3c5a8faab87891c1c4687d55c3c28a91cec731f48f46c5d465f92915b3326656a4c3eaac56939534ad209174cd465fa3626a9)
(br 70
(k 8 13 0x22cb30f25187d0f21e6972545d2e24ab348aac2474b11699a2f27948a344a0453d332cdee28e162cc35a874f89bc45393329e521573321e1671394a9cf23c51914f111e24b96e1cd6625d4f2948b144e8b35584dd4c4d87354d7da5aad120f13d8bf1e27f9192f5992e9106f4386f9d8be99899d54fd8b86b2968722ea33de4a8994ad483889073ac9e489ca439c456617489d853921725099df5122d32520e59d14f3115ab4459a522ce9a15659c3d1345c7ea268bca5ee2ac599a453a042b4fd7ba1625c5f8b82b6665aace272905f204732ae621ccab3e91e2d447a1ed1252479573359c44f20de47acc8ba261fe463990b44d174b837c2d1359ca44b8479cd1223d67115191122b1348c2668f399ec68a2e2ad29998b2223339897d7ea9)
(br 136
(k 8 12 0x2cc0bf3ace4b21365d448b33caac4654e5bb145391e0eaa36388931d3e1d436a9c14efd3a8631fcba890f743c7f449f556c1055bf52222f5d3f449eba7eaacf20fb392461574b7eca455a2502b524ea58894e889a24b76380fa7f29cf28ca44938b3638ef34e968906b4884bb04fa695585156b272474b247190c78c83796b43a885590eb59ca2502ad0fa16e7d2528b22649c5d3a1463c9f556262b51f483d3c17c9f99ca43dca35684eafd3f170faab408ab1562acb351855ccdee5fbf43dc7959a74eaa9)
(k 7 11 0xb316e7eb145f8b349877accbf5596ea913e272891a687c1d562aca76289d10787a467d13a43c4e8fb07899eec51072693abf548ab52c8549c42c6428c87a998e262c728c7f55a243c913318798baa55a22eab16ea91524e9fac52b69fa464fd2325cba1765a17e314ff234e89fc2cad9571712e4fd47237ead452d0e45d4631cd30b7a1a2ef7146899f917989332265fa668b34ca391ab65281))))))
(br 132
(br 94
(br 72
(br 53
(k 8 13 0xab23cf10bf23e6a77c547e89ac54fe8b085acd564bd0b39859bbe96972c26aa1627e8bbf4ef12f0ba0942282ac897a9cfc4553a4551f578c8ef52c7791985d5de2a30ed4f889a5d5625c9f2ccee15647a845992e25c7f55ad51248c55cccb3247211672f167138c83faad5a2624d62b331ab235fc9c9389717c559cd27a19271fc45546ef9989ad362625d1313f4ba8e16c711e286662aca1a5847d237890b4bd3d4629e8fa5c47a3f27909314a4a7cd44c5e250d3626d3)
(k 8 12 0x504a114d29b3189bc4508a197828a3c6391ea10779996648d29496167d5189b2cc5aa328f2529a9f4a1899d44788f8990e5f94b1cc4d9df1521677a6af15188744c5bcbc8c8e6464ef8a9e2a3040c7d46898b7998a331e46bf268b710e5197efd0735190e1cd7f2550a74478ab6392e31cab13555cc442d5697908b09aab513b4bd33b08c756c662628442d566aa5c8f9337793f4ce16c708f5996a50b4d0e0e64d626356472715277ccc4db1d7e8904d478fa449193c55a20e7d2248cc9c23d128385a943634b9239393e4216a8916a7d20ea6a8455ab416a4d4d9122924c6baf12d4fa29af15697626226ad0d355923639e2a1438534592860e50431cf74d8fccc9d9079a8a131e9b130b5948ad6a8a6a4aa1142ad63c8d7e7f))
(br 80
(k 8 17 0x4944344cf10fe4ba26c71562cd0b789414844bc2d8e6b2468392e4d5e2558ef42d8ea30fd40889a988963881559152cc06f29d1247917353c61e63d362618e692ac3f91e1fc8fac92c34d1e29a9978956ed112811214be32b735855a273d04b3b52e650fe6393f47d2f8a93f4b967195189fa8d131e255ccc89a66c75f9cc4fcfe45d1f478ed24a814b89dc7c1fd17237890b11f2363863c4c4087f2058f235fa6c938890fe9727493a3ef19da1612e811469d15af10fe1fd2e44b1e465342d47f939475310740ab21fe464c5da28d33a6bc49aa2a26a7f9183fc8e9ac78993334cc728d5687)
(br 84
(k 7 11 0x3fbc4b52664cd239396c5d6824a67ab29239ad8c989338a8f11969a7312321f358c81f53e478ff6b0ff23789291072ecd56b1324626a5a8ff2713a205133339afc55897a467d78848d353ebc60e0f14d9d432a044d5238594e3f9f52ea3)
(br 76
(k 8 11 0x8f12ea716e5a9acb31671307f8a92e59a8c2ce324fced5aa2447dda28e9a6506d3588148d4614e35a5c90aec2edde25d2385a8cca0ff231de69c549790b94a4f3d789f483a4623e3fb4c8aa46c72d62650d1f51a6c7793b6991e3bd197d889b58d33ec34daa639048f378bb34c859f628e3e97089505197dcfd074090b34d1f11e8f966b511e59c642ce268fbc5da1a7290a331a744fdf68fb1c4fe16699197d96c69a3e4687)
(k 8 15 0x1469711e3bd134b826a35d3e468fb4cef42d467d0c79897e43d1f23e87cc4a7a3e87c8c9195352e3f0751a6c89a7e91889cc44ec8cbe47c91a267d4b89ac8c8cc7e0e8714e31d3e1fd5644d210c735a270b29cab3285d8fea71de3fa5d6a0d6b507f17e639a9da40a744fd0229a631fe265fa9c21e6398cd31fe2612f52d2e4bd8eef1fcd65faace625c4bc2c52d2eef266919fc1f6a5a5cc72ecd34f8bb53893a66c7559940d336a7d8e29d762053a4bd231de48dfafb1aab34bc640c6814e9310febb5390b166ef2267f4bad50e47d3123c418c7262bb919a68723e8c96b13091ad64e2632363afd3689)))))
(br 106
(br 76
(k 8 12 0x973b43293624251995da20e8711943a46891c53a18e3f88199a1d2f10b4ba4683c8485a8cfabb20e49a460933bcfd230bb91a6e1a2a32341c970f251a0e7310b9fa0e871132872128e4683a6ddab5069a331f4bdda21a9311f85bb50e09749c9c37a4676c2c9191f48ddad33eacc9389f47da64d84b9233fd0d1912e9192659c9e5e4cd0b20e81166ed0fe7d87f85a4d0e09f99a1e7f10e4da2c8aa46c71153e87959b4e26ad)
(br 86
(k 8 12 0x27c18e3e9b0ed8f966870c622651ced3627689cc43fa330743a04498b72ad2e24c8b8989727cf21fd0b5191328d3631c93a5e8b25c5192e692b21a5593f9e483a050ed127655a5228c8989320547355a86334c7f27cf22d44d5f71905b89a665d92f271470b26613f3329ac78990b16b1f519fd0e8922648d133f96e0932ae1f35a58c24fc8ba532317e24c895acc64e4bd350439567f9a87f5b9e42ae6a2ac939392f5bd062a2ac498935bcbc42d56a324e3fa16874b85bcbc48cf6287234bd3131d3416ebf3d925515033b24a2de5e93aac8717e2869389a4657485a874d448ab1469321d2e52cbf287133dca5e291)
(br 90
(k 8 12 0x44c9728c9d226519f485a2683a1ca286b246939a8a3246932469b102978689b07b9aa463f10e6b25ca289da1687928871f66a814eb448ba5e565258595f2171714689872ab24e8ba26879a851cd47b1139aa1c10e7f9285fa5e6310e7f9aa053a2768b8e649956a32fc4d64e8b86f24e52877e88997f2725d311298f8a32fd4b8b8bf93899a4e69cc6267310b2063e8b93b45e621a717167139a935133af9a693d56528776a242ae1e26cbf17e8921a43dfa1371376cc44d53a1574b7e9db073987b09b988fd262ed44aac1ce7e526469d93841d239aa7443a26ed7889192650c91927273590f0d07f9192643bf491bb52e91)
(k 7 10 0x1224d4fa4db4489a2418d121ecab24c63946631cda2b30879991f51897a049f12f31a1d12bb1a2448895d93e20f331134cd135503fa266afb558911079aa5291b45261259da2e3ee6a892665dc1c4dc8d02bf0773c9365f90749c8a88183cbc1cd159988b91afd22b7))))
(br 118
(br 90
(k 8 11 0x1c47e96ea110b289a63f53f3193f226939fc93bbd568925e1c62e486168f844c7d2f5991f83a6431c89aad121219d8a39cc8d329b11f499560b34c9cc5bbc491a5c264ad49c9e5e0ba7312655c9c2adfa24d232ea5c4b96691a664215b2725c478feab20e5992e9989a4485a2691a0e1ed072cc97488ad3f54231c18e4e4da16f124e4d9a67eca43f66234d1e59aad1242d1747c77a173f216b323f0729223e7294c8d3287)
(k 8 12 0x2248b956a12645b87f246974ccbc8ba462264e5b91749d5647d1741d234c9e48b891ca5174f91755a8c27d164b8ab3c5463c4992ada71322e4c64e45d2748d1fa5855932d325c265a67f899469b12e5587f25c639664ba6447de225d8e93ade5e25cab5192725c839664ba643faae2691166518778c78f9ec51898c9d8e8911fa295678c1cb39991749d1f8587eca493c3451bc444932c79181fde21e33193a2c3c51259a8c0f198d5e4e27d1fa5a5e2687))
(br 76
(k 8 11 0xea32c340a1a5e8243e9b2f5ba74379275ba4625cb32ee5e518b72cc8994723949f49393f41cba16f1f5553d24aaa8879eca53a1371f137290ee4387f1d5372386ad41bc5d8fa4e2865d91915167279e84518e5d92e5d0972cd238685d8aa465e1768322b3320e4ba4c63acc5747f4e9e24bd8e86c8d0e21c85a866988749a5c24d0e14b49a5cbb3f0b73c8938990eb3043d664a29e85a1d13aec8e5216e558ca638b750de32f0ca287294bde3132868fa462851f89a6c4592352d2e4cc869e27f5d91f1de859bd2363a1e9aad)
(br 64
(k 8 14 0x12745c9ea9697cfd2341c3ee7e918a383afc979463f50f0fb2f5b844e0e91a757ea915f45e42899465b90e41c5190e93a273910e51c95562847117444aac558ba872428b96e54cf14384ba0e5d495567d9e92745c5f90e1c4fa9e90f3ee4b3f0b73ec8c1572599a4689c1d3a1f490d4c8393b9eadc44a0e8708744887d2e0eab7ead4a996e116519a63f17eb79d8358a59b4519a64b17c9b44d27450d644b1e2e12f6388951cfc8ba4e89cc444e1e4ed13519a70755891a27311b44593f55c4994f4b519770724e5197663a250ead2aa5f80fb3f97adcbf5489712e871265190b2dd2e7d274918a321d2f0d05592e519f4a61567d3b8ca2ac55a1d12fd5a89a9e4b515d89bc416a938990e2a57f2325e8987f2dc8997e93489134d9ec1463fbc4b543a255b29)
(k 5 9 0x2cc1e56ea901ada254a4cb7869251523c512930f2b79e8ab13651aa455a25fab5))))))
(br 137
(br 72
(br 94
(br 118
(k 6 9 0x12d0f14fa3e4bd2c47c7f3992e0b325e531f9684fa3f290994a69b2123f2d78b4c4a494bc4e20f183c64535e2c5458ab2149882fca69af169878a7cab3fccc8c95550e5216b291e2ad989292ad8327)
(br 154
(k 7 12 0x1ec63c544fc1c639ee1574d41e6631d333dcdf170a14cc1fcc735543594483faad524b48d949f42891a182c70fe83b554226631cd550d65124b48d9487316163c563223c8154a2c22a8b9992f2ae4e2ac288892fd42694658e0d255d3453cd255a33157bbec558ab3f92341d3a948ab1c42acfad5305121fc83aad52b5)
(k 8 15 0x26647274cc1aa7f21e99933789a46993b3fa26b27ccc49988113343cfeb50fef10b399c66af29059cbc63c8e4e2cc78c1cf99980ff472adf333908d5133348d344d6463be6623ec35b053106b60a63331437c9bc81136274b38c91223c972ac9f13eb335919275465fd1ca797e8c82d51e4f92e358ff27a1c8e53550d59993378837ccc5761e1be668d21ea7827cde5f9ecb399bc6521fc4cde24d061999f74913a639173ed568929e1be663151a4cde32913363956f918a9990d3455a661fe460ff4d2ac29a37a2d8a8cbc4d59d88f11e63d4463a4f4f2c2464c5accce5f1525e2b47fa69024641fe7697a64a495211e639fd334db581fd32f131c2af5d3fca6472d)))
(br 106
(k 7 11 0x9a93a89149939494689b49c49e462860e1462b354eafc9aa92274ed94876ca41fe1b214c826cbf468ab2bb29869da591270feaaccdda89988d343e0eb50fe14e3fa530f12987d2e6a5346991b3116a22d1b29308d3286287331a6ed98869bb50f91ca5e21263fca4286b22ac6b1da5a91a7f11a22d6a93948870c73faad1331939270d25593b1f6abaccd62aad)
(br 76
(k 8 12 0xa39269192fc28d347d2fa68a325c8fb4ddab321a7895647aa486a2a2760e4b5290cb0d54876a3d071114e9db1959b14538f72cca33984ad667d3b51e1f43b8fa3a98ab36391924f0b2343e9fd56c12527895648c83c453a48c6398a32c465a03fc9e232386883b147c9fc3f83a8aa8f60c9c7c966d318a1de4e9776ad4499278f8ee378ab22e1e454f90c54e929789574d7b8771bda61bc8716c6b29a13c8a21a4ca5aad2e20e7ca049d10da6bc44daacfe1169d22a598534bb1425b4d4ba2a7c9fd8ead)
(br 85
(k 7 13 0x1664bad4c12b42cd6a1fc6b6083f98cb356d646095b1917ea9053c3d27568a983a04534b354975167615a83f98cb305fa1a055a42d2d1f48786327c2face4e3457e8d60ca41f45fa358207f5a86353c3d334555af911a8b8fa23436a9c939f58229cf722f270b39397f33568d331cf70d35998e2787f54ccc5691231d8223d67275ac441fe66166b52b5a6224ad0893fb064eed)
(br 70
(k 7 12 0x5a98ab32a434ab2c115241d5a811075a9669d078ab4c1ac878ab632ed16a48d5a6096643459a74c216a814b859b0459ad4e620493893bdebe8bc3553111465496a2d4ad40be45987b3e4b3548972cd8a1552e892ed25b2f0ed59d8454a46598814bc456a17e3fa87232cc17e3fc9d0f91887d75f26512755eba919f28105f76aba21f5d9192e4ccd118a8ba6966f1568519cd8329)
(k 8 14 0x2d48cab456aa45483e9756a0feb518a5148d5a14e59b1425cb32ead40faa363b04eb2929e5f85693c7f18b4b18a5a9cc2d4b32eaa6664647f13c972d4c12a5ee2cca90a20ca8b948a125cbf8bab44366260a2e304275167f94ad64e3044ccc594912b563c441f5825a87d2d58e2672956be418a97a58949e2c528c3c55a7f9988912e60ca48c8970ca28a2e52ad93bb4091ca51196a1a7554896a1aa694e59ca44cd5311166ed628539747ca3c889f2c712747bb5829f))))))
(br 62
(br 84
(k 8 15 0x8f0813c60f05247291339cbe4538fe47c444b91e3fa230b1174b8f12053521b113e47cca54ead14648d353e51147b04538a72f8d343cde1a72b47acc514d35390d20af13f8814e84bca46992e3fa67113e58a9f2ba27cea4088110a34e7347829f210b4b97c7c88d3e48144a3c9f1827c9fe6a25c699ee7ca3c9f2667f88aac21f471453aa1e6f598c112da7a1e518ff23948814f4aeca46286f538ff457c87ca5cd31fc416da2cc7fae8b396ccca388a647c882c55233e47b92e51a06a617c51887a24b68f27c999fd562664692f1fc715acc44b96a878c1519572d4ff239492d2161fe473d1154c65e4b5154c4ff052ba6095d91ca5e2bd)
(br 96
(k 8 12 0x10b44ad42d4a31fe5247c4429cad458fe4b8f151bb416b3531652478b563be4789f212978a5d5a43c4ae5278a5c95a3d6643c7f29e8f51a34598895a92d194b55390b2347f518a30d297788448feb526a3e48244a9ca78f9b0a8d1e1fcad2164590ea10eaa363af421ec51fd4e444f711f0f0e6788ed47a1e9731d6651a646385aa969718ac72f9114d4c51ee62a5c85a8d1e4a447927351619486725e6a8d09724df2c587842a6a774ac446bef71f2949159ac3c16b6331873a99353b51195c9c97b1cfeab)
(br 94
(k 8 13 0x8b28e624bca429d1641d462d4a74bce41165192eed789aa48d8e1fcad356b228c69a46c720e7f12e4ccfe26b1548d8e699c84d9fc568d30fe9b9cb1df2a114e4d8879cd5610ed53f890a9c76a7c7f11e2853e9b4588d21e2d51e9b16a769fd2e08525d1e4fa1e2665d3faac4d93e2d5564ccfed56984f98c2ae665a9fc5087f4f82ea7d56d30875096a9b63a244f842a7d8e42cd327234de3571da3c53f2118b0f31d2e29d4624678a8cc720a48e5a45507788c750a6cfe99)
(br 90
(k 8 14 0x89938ff3141c689752705222949112ad127526a8592718e83cd483c167218b2f94811ed344cc40be8969c1d568109c96439956796889aa52b311e948518e63fccc69c1d5678ce452c2d92f355590578ab44093349d1e11f4b4cd2755c45128d09b28c4e926b341da221d232cd4248c55927073c89328c9b21c46a4f2f0be34d1e34e1eab1315593349d0e7f44b5427288a3d1a12e999ee87a349b272999fc4ce22d3559420ad8798e4bb144ba428d10f468c76290f2668f69aad02f9)
(br 86
(k 8 13 0xd383a04468d341d03050d38aa4628cd3599a248d02d5049598a331d0f9188798e51c8d032918e2cd074554631c82a2263d2430ca52e0c799c14518fed53b4248971fd3a25cc730d644b8fe13f053558e4bd1f1fd4739509a43f85f1ab0f22a34e0e4b9fd561fc510fe5d24e99c4441cfed520e49d2eed4f8b325c829da9c9151db312ceb21daaea5cb394bc51a790c76a90f28c4d502c7318a331e1613a639aa9f0a39a98eab3f911414ed0f1518f63b53ed518e3542154f05879274cd3e15c5b3faada61fc3b496c152978a8c9746a244e49ca8d020fea3558358fe7126a40aad8ef91153f8a727c4544f4fa74918d58a9fda61e49d22a7c9fd8e24c9ca5b111a7591fc13c7f9493a4a4ed78d5d451f2aca530f13991b1d2e99)
(k 7 12 0x4e66aa12662a1a63fcc512d502669f559dad34493909f699468792f63a2469c1d4209393a16c709ca569ed1d23379dad34c869bb44fb542af0b5183aa1f274b887c9d0b6385d1bca2c44a29e2ed69a65a2b303092ef94096655899a561952b4bbe44ec1c31df225e0eab12f43d2e638a2a1e9783acd32c5))))))
(br 77
(br 90
(k 7 13 0xa92248d0ed1fd3244478a34ed2f450912d510e23e5f6391e1bc8f768d531c9ebc4fe992a8c517a27b6f43d327facc8c1bd0f1fd3213345508a90fe9962c1c9aa522ad2987876a664217ad331e720613151a76a668af9088bb4f93547caf542174ab2f552222ab234ed2525593963af4788c734e723b47f93b551331)
(br 94
(k 8 14 0x7ca3e89102518f187aa45494648d8e99059146638ff431f296a731f23c63b15324a46992e87bc48f5489c9f28cc5c63946990a34c9fd42550f743c9731d121648f1a63f91563b15321da5718e51d1cf709195532769fd4359089478949e2a9629071c54d22a83b5431e2a839f241c3fc8ebb3950851a4297123204284ae899cb1d271297cbde2e21e48d8ec511663a2416c472e8d515d2cbc4de7f4c87f11e535432112e41d46f1769a4408c744881224fe242d349c47d42c78b854a8c55e5278c3d4e2428924ea125234bc5db31)
(k 8 13 0x36a6414f1f448f71128b26251bb542bf17ed12a431cd3509da1fcc74c8ed0f743df2811f2995385366245cf64bca5113e421f4d86a6552c5132264da4b88131df22b2ed25212f454e491d64f2247594a4d2d107f43d2640aa43f91622a7f63a661a3b4768c77ca041a687a7c7f40aa434d5243d45458792acd33f87c9fd8e996288d3545191f6389f938d51aa5f7bc5c5151621d8e14c5f3fa644ae8a9893193bb542ad)))
(br 90
(k 8 13 0x13526a6a9053b5827906a94692204d59ca248390291893d25da9914b9a8ab31e72f91f2304a13c88d35469a4eed4488fd74939cc9ebc459b54499667b8ed69a3c97a5a1fc47a4e7ac74c8d520a769aa790f1768b324ea5cd5396aa24829aa11e59cf52176a644d6429cbe6da551122244cd12ed26693cbd662fc5f9fc31e4f2f919270ad316529c8b4948891ad1a23d8b4b062aac8f3c8bd11e8d44cd44c8a15eb1d8225f3515a5e869aad1b397cd646089ac1cc1249052b42acad3151a1432776b049a94669c1cf21acc51aa63ab424e65768ed62b046283165f333f9a7074c8316969983fa65a6ed08f4ca35f3450d534d423b4ad285f218ac11daa13c87ba34a8a6a2f58e7f1290fed59a9394a456c463e44456b5455af58f27076a3ede2acd5afb4d1331)
(br 86
(k 8 15 0x34499454c11123d8174ed78a7d83331e21323cb54f12a878a3428676498f67f1e2c5ac89913526b195089962c1c78acc78b068a102c52526a9e35f98894b04408934552350982490fe791598aa664e8b1a24c91648c933b6ae344ed284769e4692668a315570f23489cb15274cd16969709945c8b628c53783c5173312e6089959d163e22c4c9313e5171f3fbdc538f1448769a269102f9224fe27c948a72251a3fccc2363e3fbde6a1ee44d3ca7a8444ace321bc76a7c59cce16a310b50825d426b26a5092798a244b98214b50ce5f2c58b81feb28ca727ca8414c631ee999fe6a55d4f8ca1693a25f61f2a1304316627ca05161a49727447d824b9fda22169727428a714b93a2ccf91454bd34f2c50c63e422297d44aa97299fd32c7)
(br 94
(k 8 12 0x27ca3146a713322d3e559468d0a70fe53a8e0e4ba0453876a667f558f71fd3a275a61f676c85574b88c9f699a7d8e891394587334c7690740a2c448d260a5e4229ced3f88f2744ed2f535e26aa2c1ecd24e54d20ed5306b23c4d5989fe661834f10b349f33d0de22ced4ccff0713d4e6ae9991ea7a5f195191926697be43066a53539919a4448896a87f60d649587c9fd7e1fd133163a84304b323eb0a5e4e1bc817b89f1fda6166f71669713e284fed3ab8ed078a7cb376db411ec13989f458a13f89f2cda7599991f27497a3ea70e2509fd462b21fe469f2464093d22b2f2aa858e99)
(k 8 13 0x17e8914f2f91222a3b49d0f68d99a2c8a912c75f90d1168d1a6ed59a8428d1a3692606b99b4dda9911934c7f0ff0d26669bb50a28b1f4bcda15735a2caba5c44a8c3594f451fd1a4eb44539da4087cb4c0ff11262ed6998eab508f720e7cb4c76a660f2d323283a5e8a63acd32c50a72acba2ac68b1c53947053687c8c58baac948fe7ba9d0a50862974535e2a28b3639b53228c42d462acff33157277683dd32285165152eb31663de2e2cda24cd2776aac3b4e25093116d78c7d1247a8d1ac1)))))))
(br 77
(br 152
(br 84
(k 6 9 0x3e487ca56b4b1113e56af7034cbb0f568ad1756b05176a5843da6ad8297e9f22e3dd05444829053de225d5aaac8fa2e8788114d3f61f2921e1fe46f15192728c3fc8d7ebd)
(br 90
(k 7 11 0x1eed52861fa595fca47bbe43b43ab545197ebd2c85ea3c5eb1df2a1086a8622828a17688f31df223c1ecf9879cc3ab1d6e1da734690f49d56790f110ec73a8d317ec77689398e4161e7b9d55628cd308769a1e7baac928577eca4f1468ab08fa1e46c71275fca57a17e82cad070a5bf62249c43d2ddb1f1a6559db170bb5fc8daa89)
(k 8 11 0x45c7badc63946459da3b512bf1ee4850f21e1dc8b5b90f53bc4f2234813b4f713b7badd223e42ae42ed11769a1c5b956f750b1415678bdd2241448b54828f7416528124845dee43946a134887946812acc77c8ed22e76b1c174b7828a5c7ddaf11eea990fa18a73b5a6ab18e5d94629c8fbb6c622ced1b4a1a466997cb643a04f2ad03fc8e0e8fa1e1f2a32fd2221c92a2ea32fc5d98e25c91b1c7f438c75f89d94b76c7c5dc5c4798e6a8ed78c8d466929643d5645c47e732363be5421a6ab07f6997648d8e8722e285163b450c8d8ebf23e8b88bce64e94869a4f176ac1512bd)))
(br 145
(k 7 12 0x132b712223d12314bb1fd32bd2521fd32b51aa5d849bb43db54995a82649fadab44686391f5b4c88f49ad44faee9615a5abb434cc71fcbba1a644c96e5687b5ab567a790ed18ed1116a11763f8bb3158e9956817d763fa64890fea15e8792242a87faca656a871226897a5a9521da45af444ad45eaa51e122b52a61a1aa5e9db490c75e9b542bf)
(k 8 13 0x1ee82854c157a831565e90e2a60ad311742daa5d95250c2ed0e9307d4383ea3e0ad35a9593dc4790fa194318539348fb055e88f1525ac7c49a857e8918a4c96a244990fa895e90b1a22656a2dcbb2d5ab212522ec938b85aca63e156c727c274ad6396ad388d2cf2112bb1768316a17d7644a4c24d6a5db4d0e17c3f90d344b52fd8c2de5222e4c96a5f1fe23437b854b442b26da9926b55fcfc82a6a8885ed6676445051a2bf498458d568cd443a0b114eec62ec49ab28748488845a85aa2a4aca257abf0ac8fa892657a5695754c16a64146a9325ea0ac71aa4c976224995ec85a715)))
(br 95
(k 8 12 0xa9252b70fb22b3b50b545aa3298a2abd1414a4d54d5f6ab0d50965baf542548bd304891ef173455753088a35524453b5691722d7a8326a6a8a4ad6224d4d513a56a1b297da4c24e326a845a2e5aaf66a4d4939489d8885496a2d4a946844b54c72ad5b11988ab15656ca44f95a55c458213a55c44acafa2ad594e89356b549a9192a497ade821cd3b0fe7b2aeb2bd8accc6a97a4a4d57d90d5a88693b1108d5493a2348156ca413efd2b6525d48cbf53abd09d2b6522b4bda4b551616a56c44d50a12b51641af58f23)
(br 123
(k 8 15 0x2344b8789aa4ca5c889aa4c93c88a524c9fc869e26acc4c149ad41024553b1135445cbe10f4b4cc2d5fa86d8c9e45ca526ad276a19172d6a62851ebd0ad53c9e17ac13f93347aac4a68623e356564445a92d68ca6873f4b92b04f22e52ad988992f5538aadc9a8752dd4394877888772dc5b9571110e5b8933ba64438ee5baf65e2f5352332913b110a9a64bd3985bca45ba64bd4ecbcbe274bd12e4397b354443456e7dca63e4445ba22991478caf51eb3)
(br 144
(k 8 11 0x274891665a8c1345568d16e2742661a8d598fd234992cd8a0ee8d48c4cc344b956fd5a865156fd60ca45b8994a494a2582305290c155a2491863b146560a656aed13a3e8ed22a9d5b893126974c4a4a523b50d4cc8d6ad51423b855d944696aaa9de522d52b22a554c718a35d3e46774c876cfd151e23c50a50d8f238c8144d34f96a1da6350a3c8a85134d3e27d669d0635085098cd34fb1c85885b1cc6699333faad12bd)
(br 151
(k 8 13 0x17a9731c14c934b92347ad4639333f8b61a26331cefb193aab1195e9152f4d14c85f17a7117a8f5488f4eadc4588363863a0c21a96b1a4d2e4c4fb2b2a4c348690d7dd847dcd4a192386b1cfead02faad2e4442b5de99638d12f51eb308d58d823b48aa74d125258491b1d32c55b88f246b70feab04493d8e3f8ee935a84593ab710648c869711a4c93b1418aa6498ca56e16d567f5686296a56a1b2915a24d6b110b76283bc9ec74e83bc9ec725c639dd2699599e48c829e86c8d328f25c935a893569331153fa75561324697a9d1cc55a5c55b1d666b0c78c9335595325286a4d330c743533235a8788459fd8f234cc3f8c145a4d5a11a22d7b191f70d18e99c456687)
(k 8 13 0xa1112d111a4cddac131444a2e11e44907331ae32464999a6895591722e890c74ce4b1950af423ca1248a13c8609dc609953211163bb4bd44ad442d33639de4cc63c8cfe1f6b1a66ef0be779fc8b49ab4568ad2e862c3463ab5323bc4f9de6b468891ac448ef35c657ab311e4b93e2531f13a4b886a64ef0f27d2625d5a4ec49c445693e305272924625cc7498c5126772b6524ac7d18ec12b622995982cd2f0f0d32cda29f23ca38d6ef558ad25288acc919ac44a5235448e9e77af62a53e233316a4a55a282990c55a834872c556a1b2909922d5a224995ac44be931da2ce8226489126ad2ce2294c7d0f4b))))))))))))))
(br 104
(br 118
(br 130
(br 92
(k 8 12 0x7304fcc64e41c9913189a3e83a7e667f14a23e3624e85a62a57b9130eb2711f1b089a3ecd9991f23e989d64e9f0f199a4e49ab4fec11de24c9b2de3644e4e47d2b44c89c9caf8b79789944cc38fc6cb647d2b04ad36564c6272711324d5a2dd2b1b3fa5c8f89f1334fab66249cad6091b1335324d2e25c8f84cdde85c7ca9a663068327a69cd4a1d4a525d66c711f42e5a47d199989691f23f0799a367326a77d2ca1a168d87f42e26f12491913596919979bc4652e3790f1f09b1c54a3c512bf20e6090747de241d1b47d2e7f9d847c77ca53160a041df2960a0e9926a4b53347e922371f9493398a259aa3)
(br 102
(k 8 13 0x4644dd273fbec4ecfe3bd1f3988f9cc8f9fcaa5454924cea29355369291a699d24fa1f64ec938fa57630909f53b8fb4d2e46c3c4ff3383adc8ca2624c8c9127f939ee4851111b491571999a8406199a431b8c845ccc8323ed323e95a4247e66734c813799c64e6f725e9da2646666a35f88d927479a48da249995622e6e2831f2428f8dc65864ad490ea49a644bd1b5181c51e4690abf998692647149c658ea5049c9c4588d3986924cff33ac91b1de8f1de995284a656f72171b53897132939fd5646c32ca47da3e788813c66247cef94a244a62653df64a5de485298fa6546c1)
(br 97
(k 7 10 0x23d1b53956972664c51525e52559198da8c4c4c24ccf12c828cc4b3248f21de8d9a546ad093c365e2de3e778ef46c44c9d1e11e6911b90c652e11f86847c66366911e77a2546a5146568ef52849d1bacab4f21ee5588b51a344291aad9483f9deab1313fa9c7da3e77a8d12c1)
(br 82
(k 8 12 0x21b310b78dc644cd512c8c221ad324899c6439a7689b4d6646c9d88f939640ec6b1a65711f35c8676995ba2c93899466365584ca36d35ba5c2fce60e649c9d1e2432712193bbd32c12664851552d335150d348bf2ad12525191828b267518991947c15cd224966609bc9091221a858cafe76a3085306424cc77cac4d9a71798845cccd324e4e3ed0b1a6536771fa488a94f4ad0d1a71f1a6ef9095c47c9390c9d324cc99a2a0f64590f33ab91f8dcec459333988b21c8f0e2571ada649c9e32c7)
(k 7 10 0x5251999a844b899a6546515a6b322a788934564e28b270d27f4b8f10d31551ab4518949e28d23e98a8c50a627f998ad0feab93b0441d15225461fc3ca7c1fd3ed322aa311a9396928da634d273fa5d5a25c3c51a50d0b4ca8c25af14cb4d667d079778ef4c8c749c2264e89946a15f898932c712a975b847de231e4f310fe5193163c548fa4e47cab89a5d5a9b)))))
(br 131
(br 117
(k 7 11 0x264bf1132cab498a1ab91820f2ad2fe1a14f31263454b62228c51ab447d0d43acc51afe72354c90b328cbf86ce6a28d13a11aa36089d59846e62795253913e6ac555a27cb313e28d927f5ccd49f8612166613a1fc976aa4e5e4dd318988d23ea527c875193f13aa313f130974e89d214976acbd6627c9d2269713e378994ecfe4bd3b8fa8c47d3ecd5c8a34dc52c34b927628c8327c879f93b99a757f19)
(br 81
(k 8 12 0x99304ab13f52e1a559828713944860a3e4349cc6cdf3b8588b913317793f2ac8d957310de4e486a157f3b8ca942ae5a4d43faae2a8891b0ab4f8ab1cd7e8d10e7f98896c2de208798ab4bf1e2b38cc4c524f13488ba7c874489f1fcef25a47c3f9f6730b4c89d294a29194ea34ab5fb3486849c749d878a2492a4e9627e36632368987d326767f9a9254b4cd23a92925ac99b3911f96bc61646dde2ac994ec3fddc335f659cd49d866c2c4ccee7e4ee366f29e2fe7666c7e32b9)
(k 8 13 0x21c95528499de3fa1c955c83fae43bd223f859144ab5c86b47d2b5b9cd9a2e411f43ace3a8999a8d17266adcefa5a5c1ab3b8c89f232bf898bf132b766845a1c1949949ab43b97eab13147e4a47e32b91721e2995b88cafc45450c64e689cd4bba764355b34ff3305b9cd2e2dd26232a50933f8e623f3b4bae52a13e2b4b93fcd426a915697319898ab08fc653eb90c64189ca9455898d654e910a71aeaa3ea3e9939add9b1b)))
(br 133
(br 102
(k 7 12 0x11527c3e9217da333f0f10e71b5389c89596532939fd562ac2663f1b23ef151b040f711454f24ecab8c95907b9dc644667eab48863a4c8cb4c9ba7aaa93d556327307d3989363c553223ed32ac11b4c957199fa3e4648ca65de730ef27e6647ce6c752adc2663e27e7f0939fa46c7091d0dde4e5f64e53f8fa8e3a13ec109fa18c728e3f39928559cc4f9567f126c728c2648763c8e32b9)
(br 92
(k 7 13 0x46d3314ac12442767e27c59e66871e313609fc9ca322ce4a23292acd2260bdc39936598398b63beb28713f4abc63a49486a4a87092a1a9f3ccf64ec70f796a369989dc667e1c51f274249f423f7756d3f27a826d1943be7e09ea52ce32304b392d3c4fcde4fcc13f9418fcee724b459c650d2768dc7de2a3)
(k 8 13 0x121182f724243b4c0a1c85deab398876988ca1c438d647ce72159b1c464de2369cc64438c137c863ea30ad638893045bbdc43460c95572148869c353d182f7039b1cd35b835b1d832152c9c08aa6642b72cd224843fa1d8212a52adc4fc86c8522b36988fa1c3e93e21c951330d4667e24d4377aac4c877aac9952adc1329190844a329ca9439a650eb36389908777a244f8f131d321129ccec995289fa648a8999c95444d750eb30c77d896a72c73c63ec151c74232a50d328c1a5423e9fe921fc9f8cc555a4f52d1e26f4cc266994ebdc788f14283ea7d3a24296bc522d359849d3f371461fe4eab2923e8a38e87d96bc58313)))
(br 125
(br 140
(br 92
(k 7 11 0x4c51b49c26b134fbac59bdc2947f93a3623ea52cdee5052f1fc9f13ebf75a7459824a773f46ce64c45994b4f1021fd32eb0de3f90f3b9ca8c3ad3a4e43fcfd560ff3f11eeb4cb345667e9393f19b7b28c6a92d38932eb9791735497837d3e269949c9799b3fab8b72ac998d88713259baca31538bbdc2aa6d4cb36729711b4e53e45c9ca76811ec48d3b9ca1d4a28c9cbdc0f6714eb3532c7)
(k 8 13 0x18eb31152cdab130639568a92f275b87b12689a5d5a44d669113a0e643a154247d5713339252214976a93b2f598851329da5c4fb1c4693e25d32551264ca446389f4fd2f13951c7daa8756bac454ab4a91d27eab2cd3a1ee911fc4393aeb0439462a46dd6a356b0c1d68d4e94246c4ee2ac75b823d225d4e49912a175394e87f4cb1d56cd12e22e66bdc91a5e8bbad1e28cf712ec30937b93f75946bf4e89728d5610e1666f9d93b9fa8c21cc397bdc5fbac90a5e438c37b9395fc9e1a10e93a2c97166eb08599a7e8a89dafc999ca8daa0cd49d06b70ee23d3f1dceac311e28ddeab8d8b328ca0893aae9fce646872464ea6424f430d640ce57f171de35446ce57eab086519662fe861ac37a8ccd0e61c546bf9cced8ea5))
(br 138
(k 7 11 0x133130cd5843fb55422849d598c719a899fd5613eeb30d5b3507f6a848d8f495284fca55a1cc90a5cc72262659a7f55c9c142bf8e8a4c9c5fcc54a044b1d4abf6688fa8d86ef2424ce4e4e44ee429952894bdc976189129499a4e9da659ab7)
(k 8 14 0x11b18e23546334c711aa3609d73904bab5222749724e7b9273bd2e9113ec70a8d3ce277a8d7213a51ae5d72908d669d628c46a4d4a07363a949d99aa35f8ef49c4b99a93a4d57211462fdd611b60a34559727f9885193ec108d5094a4eafc1cc9d46acc4ba6a939353faae421ee91048bad3e569660ca64a45464b9c43da624b9821514992e47d3eb9759fc4b8eb2baa2b04ca3dceb3d84bab4b348a345684ba45572794c4c294eb568638eb51ce57244cc3262b911b569295cbacfe2ccad1e4c9133211ee244a39f9d72914a28d862b5d73946861bdc8e85f989871b5b8a53ac989d65b95a2dd4a8b0b6758fe5b9864e4989e5729715a528795cb1c508f25c9922dcab9085597c2b65e9794a464f0d)))
(br 123
(br 137
(k 8 14 0xc113650ab42465264878a449d8c8f112e48ca51ab31e252851c5478a5d5a50d195c9bc488ad53864a53451674918228b11599942ce529112e459315244b9163cd14bea7468a51229b28c525295698259a9e8615a88a5e4e0ca91274c12925a652ad292648c92349794ace6b1f14d10331af943102789335f23ea360843d2499097b49e3290f1438994b82932788a3299759114a5835f56892a5298a5c9b1693acc125e531f5c9fc32475a74c10899889d6191acd53813b11759828d1824451798a4c3ad16c9508c106346bac2246929e624a4c975a144ec8998982f11271551845546892e48bc654abf)
(br 134
(k 8 12 0x2f92e93232648935695350c934cadc9896e5fa6c21d17468695b88bcad1b8c893106b72fe4e2fc990bf41947399da944d8a0cad6ea18a52b446d467f12e48adc45e3695a6e6229449a56970da24d2e919389b274a510626cb74884ca0cfe9708f9fd2e52a8e76b90a55f93f3f8539b4a511927a3eb34891f518a34545ca5c505193a83bcbc5f13ebea58d80a25f51b2128d4b3909128d5b291223c5464bc7f47d2eb91434888d519274eb2676c309391b392bf19529274641475f9c93945e331f13b6190e24d327f5688c91b3f14a4c9394a51a506331f598a32528f2a27f1418fa6c3cc9c1d672276528bc65721428d13946a4e24f118ca957eeb)
(k 8 12 0x5ba6c24d5a11e9147d6f27047c65311331f5bb348ca6224f4129b352628cd4e3ec323245d294d8b72964e14abf14a9489358d32b766cac4d9275291f099244738fd4d6e2dca48ad274c99ac7d873b24e2fcb3959495045995b358f8a12748da944e95b3515a21c63a65672f04e9332f59ca632eb24e27449d3b33618a7132b76682ce5f4309956c9dd62dc9b12913b45a1b0c14ec1296861b497294a1a656ecd0a12656e5694b270a2a7265166a7468c3938668e651cfc6331cb3a1bae3e0ad8dcc49994624d1721d8e4ce4ea515a528a54eb0c2656e16e5fcccc752b344e94a24e99a744e98ea55f84cc6c9d116c756847a74c718f2f2531f59bae3311)))
(k 7 11 0x2ad232717e59c74c313b50d8e51ae425d5a1a72f0993692f1d5b82b6627928d36274ad192a36192f1b49d28c97946975cc6c2459221d3230d5a25e9709343b1c4da8d732311f1326493626d7357518ab2b4b98d827d2e56532ad1254bae64e13ead27648b25a713))))))
(br 123
(br 82
(br 140
(br 78
(k 7 11 0xb8bac2a5d741444ea1d74121b114c90f21eeb49de6b308f2385f43c23cda990be1861e85ac826e726d10e850be20c8f25e1e71166514eb4993675a0ae445d364bd1f0be8fa1f1726a28b357dcfc9f93ce21025f22e79932999ac8b9ec389227353b0c39926418934fc89cd49ac44ea126cd1272724e810a3359064cce6c38b9133ac2fd65e6bf)
(br 58
(k 7 11 0x1862a6798f375a3d662dd2e26a43ceba0aa71b2e5521dd1728b5311b3ba2e3aea7414d5833d1164d88b6190624c5fa0c9216c872a685c6c8f98626d7f37398712dc20ce29bafd1ecd1861175724442c3e629388da73411164bc144592f11a2861cdc619164b95339445d70d)
(br 48
(k 7 12 0x5ca1c42d1e5ca1af325a9ea1b170a7428b34bd0e12643586850a72848f9e99ac10eb2e526ad8b823cb931d0a1b5833d0c33ad0b0d08b4097222d8ead79d644991e4590e304971d699a8a8b53866b1c639d70d0da438978bd14f71119a334c34c6ae436421e731638c715a8b15a970da4688723d9ac1a295d12645ab45391e5498e214ad45cf447cbf398bf6395547b366705)
(br 83
(k 6 10 0xe24c8b336c344891627a86b0d2e810cd6089159a3c21c85bcd17444999688d9052690536b067a4ac9bd4d433ac48d7c998688721a2226d1c68b172861c68a546670528282a2a267419ea659a73)
(k 8 13 0x304c331c639e6b724e8b9e6bf0e65c939639271e6978685f88587a8c9718e870978697222d8ef326d9444d0b43532272428ad4bae451b1d0d8b8b925a31d5a86d65e649d2f18f3382d448990b24e66d053223c43b1c42a8c44d435ca5e2e4cca1a673113342b0ca2a67278285ca5ca9a1a8b06d4790e45b1de73d0b3a9875d05322fcc746e0b15105608f35f8bf8d866afe1a2fd8e31c4bc345f8855c8bf6392f28b1f2fe1a4db285fc5c5cc2c8ba16266830d0cd47a1a63c16a222ca911639a641066f17e6b1365497c921528d97c8f28a14519164b99a31ccd26d0a26552690c74d9b4a0a0a1d663d059a719e90d31c4f50da0a64639278dc162a93)))))
(br 136
(k 7 13 0x2869d13b452be4d96e54cc4a689d9a84eb248929d1a4e53646c5fa74d554baca68933a93a8ac9c2de8246d45126c79c952cd2ba0b53ae4e99a3c5f85b9b51f1b0d244b1e9a144871644d91a892829926aa94ebd421693944594e8d214e8d42d276493923e97a4e85a753247c8f1a52f54c34908a79aa5a484449532d3784d84eb2489469527b0972251a4e686324899aa9e3e1466693a712349b2a57f13)
(br 144
(k 8 13 0x10d2da44e9a21693c14f386d4486a9a6127689965b6913a6a1a42e2a42c44d1b451872f4e89aa5e5113a86d049339276798b5274c78b842c6cc734a5e13946cbeb24550b18f13a688aa8c93ad60a8916a2d48596a69a684b90d93ad6b226cb743c50df64dc5c1ae7643c2e8249c97214612260ab929aa08978290593887acc51a54a6a7ac1858c730d363cc7da3e86a2ca75ba641869d1ab0f0e64e851afdab1324e2767629a9ca75e70d4686f25616c9)
(br 134
(k 8 13 0x14d8bd4423d5d468c72d536610a6ad457cc3054d8975bae4244e693b243a8b320e1e478d516b4d34824ca33bd7c5195c192493aa0e5ea911f6189da1447dd69da5d7212f3b6488fa642f8ce2d9063992eb94d84f23c69858b91453991f09287922839d8a1c3d1f12e45cbd86995b90f47c21f3d55cea690b33a99a1d49d6188b28cab93a839dcbd53412828f80da9b63946bf08b7598f1fb891749c2fd3b4d08b93b245fabe5bd068a186b749e5f39)
(k 8 10 0x14663c2c2661e56cadcf617411126488f54844b1c5499215264cf66b1b87cc49e8cd182b91728daa4ea17254c5c9396e1d5531b7d9273349b16663adc5ba4eb908d9733d3aaa63e49cc716a89136b9172a91522e4b62a5670f11a4dd3649cb75c937133a6a5ab954c7e6305136415522a59249c1f56f1f24e9bbd42ce4e85b248d91e46cea4e89d95c9e8973ea663ea9a08d531cb8c5c8fd041f5464bdd6a913b0a2eb8f8c7166eb958c789cd495a366a8b363adc4fc8fad8c760c2e7315)))))
(br 100
(br 92
(k 6 11 0x4b4358733ac35669916e1c626254599b6322dc264f34ed295b9f44a4e2b586a5c8791394939505298690d3f82cdeb2d436162726d04cc3e7a858ca8c1fd0b9088f9fc4ca5e1a0ba1250a4cbae329d)
(br 97
(k 8 11 0x117434eb2265b6228926a8cc540fa3ac352e8aadca192a224f1468a19b4951e286a352e08d78c4d1929b1508d4b93150c98adcdb0d489134344ba2b194ea9c2350d8c96e3c449cda3ac3478a1a8d4b846c64f114b50e1e29c978f8939265f0d48acc8883f9762a1ea8512b2d21e2cc88bacca8d2227d9490f21e9713d8ca22eb10a3ed0629c48a627f2ec5636454536528aa5b13789592227d4e94d1f4789d4a307b539660ea3ea64714bc3c46832cfcf62767d0753ea752e2629ccec9d8a9fe1aa9)
(br 117
(k 7 10 0x11a18d3b110752349d8c8479749d8a87d1434c6528d27622a92262528d88a2aa32264c61e24d1328c46a5c3e91ea988ad44451a465159b854974549f48ca2215311464be87a36522343ac3c4c9531511a54c451eb3)
(k 8 12 0x126a121ab506d2763aa52978687dd348fc362ab707dd362a04f97a3e93262536527586acc0f148a9e621e27113b114b8a9036a9e1a29ca9a6886ca454cec54d362a915f8488fb2901f68b2946bc478a1a434f13e90d1395351146d150f1f26a2347d94c3d671311548915518889fc912267b0eb155481b61a0db0d5362a911112870d4b8488ff5307f2445f36a4e2a9907d0a720e62758690d8a8989ce1ea95b94d051d0e1f3114d89ca451a624ad271533d4a69a28244e52714bc34ae88717c8fa68a92269786c456a4a451653130915ba1654c54236521f497a4e8d47c448590b2f92b0eb27478b70eaa911a07593add225a9534b97c342228d3190d3a92f08f1ce832d4cc3d66f5))))
(br 106
(k 8 16 0x13254a530d12956856aa56f150935656a3cd2e222b5448252915fa4e2a44424e2a4687f1d46986a844450543542b711737a3e4ed053ccfead08da4cd244512b50fe3d90d5aaa6629b078a6d6a3c55a26d7e112a30893ea1aa1049e52914693612746ca41ee52f13fab424e4e28ca746878a44123273c526519a478a24fe49c94bc536b507f4992926cf626d6aa998826d320ff35439291fd26ad142bf8ac4c1fc49aa48f8813fce40f3354393249c5429d1a1849d3d9392a62e4546913a7943c455a0d359282a94a48f93613c979a8754a44d98e8624e4e43553115abac368a37592e0a998a2449d324c50224e98c7d264ad6e978289ca8c2d53654947310266827f5185aa6c94aa4a09fd26eb13213ba09fd0254d6e2dc93a3e7f49a5e1ab9)
(br 76
(br 136
(k 8 14 0x7f9493a975688d1f58231c7d0fb1f59c4c398a9868518fe53a34ad0fe7d948a744a2a28a7321e46a5c3e9fd272a459c653ac323e2763223e8d464a76090d05f23d3b2746492a1a0e6c1274ca18f2f43c8fb689753a3566434c718f1528a3fa755a27494c4c3ec7c94c3552eb075a76324a43987f758f69da18734a50b465824344b9d729454232731ed4e3ea7429e3e47b0552434c712f2918f150f6548a20d6973c8a1a269724aa2bae329d5687514586a52434ea9718e92c556ecd07d4343fd0d520da3ea8ca9608a1a5d155b86d1f44bceb0d11e859274a52f54a744b9521ccc34ea3566f5)
(br 130
(k 7 11 0x23e8c8fe78a1a1feb20fefb25f0d47d2625c8790d9784bd163eb35bb0c8f9661673d608b7434938fe43c95da459c856e7d0fead4bae42522567f78ab4b923e86a32434754a656b74b8b94492911e5c94f19608a91292b98ead23e7da5663ade2acd)
(br 148
(k 8 13 0x37a34859f44e8973ae1a49885837d0d1f23e32cd60a9c435153f89d334274cd3f92747dd70d4987d08f8cb3582a92161363fc4cacc2e9a24c378fea31139699a122751fe1a9b7587d6084e9c47f4652eb907f8687f8787f898a9274a19fd4d668b907f869438cb34a19528c8fe1fe8e13c7f49c4d2e1fcc319a2265f2324f4892744cfe938aab43ac97878a946463a344888d435d6972f85c9ea771ea8f226152eb878693061644c4eae443cd6eb8cd64ba1f72708fbad5223eeb25a9193c343c4a92fc4c2b49d619d62157227493a26ad127a1c343ae1a4e95a5f48c645c9ea13d230b49acc2567f1ea61c84938759da461a27ec38791909e50ceb0d2321d61ab9099c661e25e87d661ac3048c9e5e85bd566232911f6c314f4bc911fcba0ff2d3ebd41cc7f2e90d3a8a7bd52b3eb362ab7)
(br 166
(k 8 13 0x113166f50b92dc3051eb385c94275722cc10a892e86f2dcda4eae61629c378fe4eae4b389c84334c35391b27489b1c89bc55a3ac78a4c49a267ac2d661eab323c5686f24d9b1f54878a44c31e246cf136bd412747e83534798ecd5bc545c96607f6196675a44f5282145e2b927a166f14ed64ba2b41366d3acfe3aae4de12f54b0c30cf597a16b309178ab45050a3a90b504f14eae52614378a444287f368eab914195a4e3c62af513b8f8789d51597b0d6f0d)
(k 8 14 0xf5136186972cd6e27a4eace17250972cc5cbae5a2dcb33067a12e75ae4b34ec84166b99e8eb30c4b9d624d66b94e81cc8f53b048f9f6b911f9fadd9b1903aa6d722a58624cc31d56e1fca90934eae40b654cf32fddd9a7a836d94759d836d947a9d586b74b83aadcf509350e325491f5bb0d660ba7f04096c6f3a9194eae450e32b323e07249cad1f59aa5d70d0f512623d52cd60849a9c3ae1a1fdf68faa58649c24e16f508f2764eeb598a9a448f9f6868fac30da3e92f86bd44ee1a47e3663b356f15)))))
(br 70
(br 136
(br 83
(k 7 11 0x9d08198a6c12e59c4d3a43c98ccd52c3022e2622c7f86d7c9993b19308a9a9f19167430ad8f85f869675f4b9332665511f3154bac42cc230d2e16686b0c898f29997d52f50b29490f4cc94bad5247875b0d3acd)
(k 8 13 0xa331c56982548872be5f59c4c30546598c15690d5493ac30895a82fa7566224b354bd45694625d6625c732731f166f5093569665fc36be12ead12e43672b38c894d547aa628fd3498a730d54bac5b88b1dd0f09fc7ce67f3ad52cd15a609524484c52775aa61a28cb7146c121eb31ea9ba1aa93985698259c4cf515aeb3358e13375afc2facd3b6d1d61129cbac1127375986c15196e1463f8c2c33ad5a1849d10f1f13ac3113436b29c89d948750e64ba74618cbac44bd56602facd1f99a1ec307f60b344b966f5133a6a6a9c90d334aabd652eb549945a8ad275860e6b31123092eb57a8449433092eb50c730ab5d622c94a5c4bad4b32fe262dd9a4cc0b3aca632927666c321e59c61cde66f50cd3fc4c266a5cc5439493f86bad527b))
(br 130
(k 6 9 0x2b444ad45b94d5a85f47c79c3d5b311312cc85535521e3312cd5a4a5194c4ad0ca78a8c8fa1eb360b0c5094e253315344de6223e652668f94b0552cd)
(br 148
(k 8 13 0x24d6a54bd4609662a4ad2cc59946c1618b32a5d71909fadcc1668a6ad450e7eb72cdeb0b16a3cd5a0b3798c18dc644e967256189592eb73059a2cd2b18259c65d70f1ea0fea92d4ad152bf3d847e9aa911f928f1a6ad42447d78ab52e2d4a6aa487887116959ecaf97de2ad9884e842a2d464d4f554afc4957eb5758f112e49ab487926a917e48a8d82232ad27424a394bb04428baa90f149c7cab89192c3d671314b1fd0f2d4c724e9156889a974d5487aa26b509189848a144d98662ad1ea0827f43d86a93d892ad49390f10e7f89ab52e17d1311f48a1ec30a997bd5662fc8cacca3a8650e4ab50fe9c837b0c3a89abf428a1d654711eb32eaa5d70d)
(k 6 9 0x4eb0c59bad0b3ec608c72d45192ec14485aa5ceb2cd3b13066c961ef10bf21687acd3a2373954bd45691330c63a724b952eb2684ddd6a92cc54b04ea12ec32cc5f9713cc915988554bad3b19))))
(br 130
(k 8 12 0x15221a63a521a5e32b5acc4908ad0ff4d4b85aaa56648449e3e166758ccf447e5217e32ad6088916a5497c47d524dd9c549667598ae444942225720eb310fe3ab05522a48c9294669e5f2162a65e6f47c998fb938a6a2b271154a65763978f18f9fd5acd22a4ac2b5e68b2d41d49395b1e621029b24c9707f4987b07fb1c551e43d2ea96681e65663a6c87902972cd72b71192254e5188c9192e8d2a32dd2a0de4996e9718217512a35c8789e424d82b90a32628b336325b944304669fd264d83fc55466956859ae51b0d29ba365cab48da66cd1165187d116cd4c4fe9487d336361bcb7266935cc7c498b94dd1b3f88924d46fb2621d52e518b387c3552c3)
(br 136
(k 8 13 0x2b4a92d446d6b3110b1fd6a1c47f1a55a2d45acc5362d425e3eb317e3fb04fb131194e87d608a5a4e9b5a87f0a2a1d024ec644b89e3f9a55a29a868eb31075869a552eb0a329d822cd3a49c93c2c3c85fd2d2734a6d6a54bd4142c1539191293f9a55a1e67f21a4ebac9491ec154b345a88b31c3aad66207d25cd2b50faa97a8639029b12e4983ccc502ad22a465313d51b434eaa966adc5194e29cb74a8791466911919b17b28c222ca30fec194a055a3cc44c6c3ec348a8a6a547d949a5521fc3ae32871d63ad5a4d51953a053ac3)
(k 8 12 0x8ca1aa721aa90f143c1be7b192627dc544592f0d5484661e9759d1c244592cd3a45d0f194f119b1954cd466885b358221619632cd435222168ca756610d75a6c8c83fc65d69d5c866ccc5992e9119a4fe1aeb1ea669224544ec650d7597c488cd2330d759bc435ea44d3147d0d66875c35727f5481f4fe60c4c899d693c356a930917a87aaa4b99e8fa1722ce622464e19495da5eaa98688a92e911224ba1642deaa966adc4e861c3de2075a9d869d2261ecc16189d24dd6ad8c85cc648f8b52e4fe1f4cd19ac15fc4c2e4cd60c2c4c55a25d7242d275a9d70d03ae1ab91d69d305462332d4349f9d69d5387f1e20be8b8ccc4898a31fe32c156b0c7a90d66866c3c4896b0d9886197266c3d0d4bade5281))))))))
(br 133
(br 81
(br 122
(k 8 14 0x1e4951569d1568911222444c4556304a92d4afbc44cd3f5a98311499a49f849ae60e19ab908f3bd3f9c9234fe5288ad51207d27eb59cc7444c458281139274da4951131d1259a344e89ed649d369292464e99b393c5121749fa5a9c91d789b41fca720c379ae82cd1113f9f58221c1753a9f1bc39c3d669906f4c91b8b92d22a8f5585ac5c1cc778791eab44843a2f5b13577aad3aa520e5293923af14488ba944b51d369fc2731d4b4fe4f91e895c88d0f18793e47a2566c9)
(br 102
(k 7 14 0x8889f21c94a4c8cc1e0a434ab52ab43ed3221c939184fc148ea040e6b2992760e1de933c43ee3a8123a0d68fc75e2990ee4990e41d1f4fc1512b90f1378814f91f266b1bbc2269dc1535358658fa7d122328aa651d094a6b7f8ca2683a6e8fc1482881196522e6c6ef23289a1e27cef99bc4fe41478a654ec1)
(br 132
(k 7 9 0x444d532447de23c53b2315613e49c143fb555b1507d1263c50ed55a893204d55c88aa7efb13f1cd0288bbd56891124f992b32268f869c7d121529155c2ccc74793e9fc55f610b354ccabcf5150a25aa2455a75dea5)
(k 8 14 0x9f1bc4fc149e93a14d4493a529aaef90921325e227b0f8293f2750d19252c842a5822144faa513051121214360b474c90d64bc676b91394551e3f85c94a21d3b3913f15638c729e871fc276a59c9528aa7e66112a511999a1e7312626d1221e8952aa51582829512730a19fa1c41c6aa3693a489fa22a8a427344835512879c852a2552b50da1b6a24c8896a852a4c4f94a8954ae5de3044eacc59c3427289638c12bab387c7c4ea2a2d448d32b944bbde31d119999232cc60a1a7d0caabae44fa9672264c921aa52466089f529ae421fc4e98e9f8a95123e894a42a4854fccc3f855e527d2953f15828b34548e936348fa5c9a60fa77999fc23a8963c7c4e9122cd221fc89275721671d22b053ea7de313))))
(br 99
(br 102
(k 7 11 0x1e682a9a8a93a9f0ef91877a752608194bd42447986bcd4d1297a9e28948d3eb90534f85307d779cd3627c47d194ace68aa64fe3bc8aa7c454a29949adc06979ab4fe434398ea49cac2f9110be9986bcc1fd329abee7e1d51141444cfe499f6998a8f343d4aab)
(br 137
(k 6 12 0x1aa4c8ba28622ab0934d557150f52449a9f556c10912953642460966f149c7c3d51a8e932889e2474993c5720ea78ae64620aad8a94a11a891428fab449cf13f8d65693d474eab91393aa95829f)
(br 130
(k 7 10 0x16e5a982265671d0779b5565091f5a899c555a24d6709075788e642847cea9f03ac9e3e93608939d566b9133398739d88f938735c88a9cc8ac769249c999338abbc9ec7e12266731df1523f0918290a1a2e5098fc9d26a5)
(br 144
(k 7 12 0x8918224c9d4c9aa9124e0993faacb3788f12ce1a27c609675f7d8892dc3c473535128aaaddf1d1de23a95276222cdab0912a5351d1e277a4c609fc3fa329d4cae49d88f93a324ee1a4f51d276939adf627e99ac6a19cc1134d39c24132ab39ceddea5)
(br 158
(k 7 11 0x22aa51f658d232e5e32724e9c9274e455942253274e56a877d8b908c9cd4aab0879cad5de0813bd561a4499aa77a256a8712a3a87f4cae5e31d14222477a4d6a2847896b293a8509e2ab2d41ad562ad124e4f11ccf73f4084f91e4a8b51cd0efb11939a2aef52c2424d6a2d4f14a8b32dc4aaacea2d427d725acfc55b050224eb924e8aa5b491274d47a49d6b090b543ce54af5)
(k 8 12 0x1270892ce4a86dbc1f4b32863a0e69cc761b3f050c74fe2e4ad8c82667f1d86bc4afa4e9f849e931d44bec5a9824e8308e68952bd4449824767e13944c75095a95a475724cc8ea32611cd4aef0894a499bec52982f34542ad12075a1d4572f18e941149449731d089aea2b111153d84faad13297a8932dc5b95b1116a5bc74d523aa58481ccf64494a60c74a694a1ec89296ba39c24214f62ad126094af524a425f7272521331d368b99191d60bc6b295))))))
(br 105
(br 130
(k 7 9 0x558b559c4c47d6a56c2449899c1d3222a949fc9f22a9356b348f88fa4c89aad1211f3fa64ab24e0e26566b903aae48fc248daae29e8f99c650a2dc9327c44a3d52224872562e45c9134d8fa4c2e5279592786a3d6aa5)
(k 8 12 0x20e9093f43c750916e5653d27f214988947ae443e324450d4650e4652a1ad3949e42a521a2953e5c84451d1b61b3f295075591143423a993fc1ca55bb342ce4221b2121e3a848ab11a1229f1bd3224592b38983aaac930fe9d25a4869a48d3f47cb38ea6410d91a3d3ac95c83faac4a532ad091869238f89983add9af10a52757207f30ccd090612527388cfc4694b395a894d3c8e9f42764652a3c3262a504c992941276c99685bcfc3da3e53674a84c899324a54aadc868ab35887c8ca547ae44fe52648ab2128752ad41126b52889648879ac4e9e2559e532b39e83faac5293a2949937acc27455a45669f898991fcab1221d48d549072226d10f398ff154cadd9af5))
(br 135
(k 8 13 0x47cb364c242cd322d4b364bd41cd6a6486491d4cbc5720a1aac8f39bbd4a27c475e29929447ad42cd322d4b32ad4a9d7a9ac848b930491c7e3a2e44e96a0fa47cf5531d11252c25de47c475728930488a32a57989f2dc5396e295566b16e559f4528a5608e68f7aa54529666091d19223a9d4cae5e22d50913aa50ab13a99294e6b977c84528a5608a19cd662949e9123fae6562e439952a5305df0507f5c9293c4609e2253234553aad14327a9a9d58225275918f52248fb04feb94f8c153943143609fc8c89ac6582f13cc0fe9960bd556075a19cc3cc9ea663a889b478a53230ef94c547791955a956ecd)
(br 141
(k 8 12 0x1930913264ae43f94a8e824d12b53245596aa584bbc648a514e4f94ac108f52ad4d6f517284a3a1fc488f15a87326d531d1928a8b54494b097786d2943f93ec10b92dcfe2aca7399ac304fe7d24e30460a94e68f7aa542dcb58e8b72d42ace6a58489315627532264ab529cd7213a5ac346489da7532b978c842d883ae4fe41c47a956a23c23e9f24cfeb960c144f86d245260f59fa3e77a4d6e0df3f182932ac3d67e8fa9c3d67e2a43aa64a577adce6cd)
(br 147
(k 8 12 0x874f47da7ab51f7210bdc4d055992153d6e5f16a2d4a160888a84a55996f1f16a8a94a5985aa4c82a95828f15647cf5a98cd499372acad11f90a7ab57989b27a66a0a9f82ea6466c169a9f2d48294d226d5445255aaad120f14c9136a89f13e55b360aad0fb90a0a254a92659ab78a8549293c55a3c48fc1572931f68f8cd9b8cd408f5335e247d729f0cd44de226b13335ea226959f4a179921415133347a99af37daad827f)
(k 8 13 0x11530460a548a8f160a1c3be4241e0a126ef1351654d50de33f1e2c18eae47d9de50c54becef9f9058ac241b47d608b52e52a17254c7420582993267af518220b072b41f60eb91e25cb052622a2e47d839dd5f55844a0eb91ea78972c14fc4c2654e113a6a2a3c60e205829f2524c92944e0a9356899414a19f74d3047a9134dcefa690920b3544889a4b670ba3acd58283a7d7245489c1c83921465097d91179cfc444b24fe6a41c3e9432b79b055622a83dbc8c91183cfd6ecd)))))))
(br 138
(br 130
(br 73
(k 8 12 0xa93bcd331c0bf52cad8e9b05ba658e152ab06d8cc6c7793d8cb1d4b271461df3199854bc64e1b47f8db0c146ef26d121de7da565234d0716e3fbec4ccd3788b734d8f1f16eef4c861975531d056a7a49cd3a6c7c535425285d5495aef999354bca69539ec7e3646c3fc9c5b95a53d4654ccdf709056ca4c77783fccc50932c78f8d32ad291422dd32c79589993393aadf62fc84beca4a4e4be131f0abd064e11f39ccc6d28ec7198db342a5164f49b0a54b97f27368294ad4587366c6497a3e4faa6663046314a618991c59b190ab528a4c6d2966aa5461aaa12ac66b0466aa44a4ba4c8d52a2a4ca4d2ad3f88ca844caac4a942c113584884afd361c632a50fa52acd8f13)
(br 63
(k 8 12 0x4cca334c6082ecc451a6a695684caac558694f8d34cab44a5494c956a93ec4c2a4d55f81f532535531a651d1d6b34c4d5a9b0ab50952284699f67d5b87d146872368883ecd511559a443a225bb555b092665698e1644d9e46907d9aa843a8baa955823e66a95b8779cc8f2b444e4e277073ed13a3a22ab2661be2649ca3aa31355b1c399a63ed1f31e66b74cb3428cb74a8668faab44447d9a2571f3eadd321169899a791467d1a42ad9a9956846e3e7dc25311364ac749893234ab41966e3ed56cd1578d8ef99927a99294c44cd251122888a6c9922c899b9f552c3)
(k 8 13 0x4d49951b344591b26a8899b335489ab3546bf1272a4d33e92734d0eb3097939de5493669aac26d2e26566266ef5186f44437b343c5165197552c317e47c1cd52222a926d46bf8d854acc266ef45b0c4d9dea3256d347887c445d1a677a8d56a518689854b34d519ab711e5ba966608c9cd4a14a5bcec5b9cd9b3313626d1952c4c8f91f4bb0e361368c952c323a66a65463342a656c31363c4d554c4e1e0cd5baa4ad0b766a640da99c250a43d1e55a95a6a7)))
(br 125
(br 63
(k 7 12 0x54c4c2453a2dcc354afc245562fd09508cd18655afd5216e60a845199aa934c74908eb4b6a224ec33acf52668f9471569393b36823acf5119a3c4e522ac2eaa63a18ecd2528db0d6e991d626ea3a76eb518a391f9aab62612284aac28f35899494e63aa15fb54518c35b8849d68ea848ea1aa910e61a757ec9)
(br 73
(k 7 14 0x30ca924452b347784cc6445d7f271538dbbd4a24ebf0918dbbd564cd527315a424cd17ed54a63254848b556e355de09154c4e362a51f19aef0d599a429f2fe4e8b0cd77846d9a995b8a92dc54c4c55b3522294ef132b790a5c56866afcad3184fe6b0933494c4cc38c89f866cfe36999cc55a531330d52132cd4251d30ddea30a5274868996aa532726a94c656610e4fb555a0d537c7c9f23d52eb)
(k 8 13 0x17ea50cd2fd425598c6a99227cd503ec86462ea6453522949aac9598971132fe8e9ab1d562931d334669c54b2709f2ae3a1bc5fc6c8f2ad4a6aaa428e4b94663aae3a4c82463abf6a87322c558ab61a8c55b1d4aef0b30b375a7daa2fd4a2ac5f956d5324c62cc59a64a51562ccbf2adaa0f2b32ad234c992639382b59a94a6427c43afe12d5146c913e30d1e21cab14639ced7e2fce2a58c91b17f5717e4f9573323e4793e0c69f5fbad5223aab264d5146c31324dd2755a924d6128ca95de9d)))
(br 122
(k 8 13 0x2a41fceb5fc345b90d19552cd0ef61869c4cef55a4612746d7e77aacb349a741a729167394e9122265fbc5522dcc11e2a934c7452d5628dde13677aacb74a87d1313ab35522fcb31667788969aac165562a566754ec4424d11548a37787f19a3eaa444546444feef608505d69d1543ad264eaa44a4ba3e86d2525d53843d2f49e227d4eb4d6619ad3027d2d2e25e4e23da6444918da4c43485958958d9fd6e992aa96869cb497c36723bc49e2e91d54778bfaa9461205121cab266924dd1b31e732d8e95d5343be929ca7428cda3e8bf4bc69aad3b55888c71deab20f391de2cda699a0a944d8a3244a55f89918c930da52b4d660758dafc91a1e1765e990d630d1e955b8988f1599344bc790febf3ac3552c9)
(k 8 13 0x2cd1d0d38fc444be325488c8f29f11f88a1c43a4d5ad5246145529a8c744d0d69856cd632a51525989bc7c47d5250afcfe13b8ca2621c638fafd3ac90a094169d1c931a7114c91914ed35291312f4c91943a4daa4bc52c348c9130a549cbd52d514a4bd194c93e9d5991113a2763254a942a67f519522a44398d3ac95fc1c09312651a957f1b8e88e96e990a13993aa566850c742fc5fa4cb712a5693aab8dc44146bf27aab0bf1aca355a74638ea8b8bf4bd3d55a4e364743993b172aa289434d99a9612ef09193854a46262a41d64e911229d648d53251d13264a6c8e87d1531d4c8b32ad192a5aa64c4c27444e3aa93a8ef0fb2907f89c753229c99274a964b0e1e354c98389d23f1d028d26bf4e84996f2f29b232272956b545994e4bc53afd6e2dd2a10a4aa4c9ea1a7521a1871b4ccba7f5483fafca94eb2612f1))))
(br 83
(br 143
(br 130
(k 8 12 0x33446a946aa6ca2a42c308d6693661a8c8c8a92de1223478a4cb766884adc5bd0239c654a2128711ac312646b3546475090ca47b0c4c9112dcca2dcc3479e2cd3fccc4b8c118345618971215249ec64e73b08b25e93135293348446a8c529831318213273528754bd159a334c3126970b74591926d2ea584c6c1e7314d84cb0483add9a16699224a1c254a2a49912ea525247cc43f952c112943552b361c3c5b8f125cb54d849932ad668459cc4250a40ab44350a2648939acc2061244ad54ad3)
(k 8 13 0xd523a242b3afa3466a4335282132a324e3a254a32fccd88aa4568a35f92159c644854a4c926d31860caa92d526274b54084aa4c6196a818e8a916a810b594a4daa13b69d344da32255a71d528ad126b513e49aa44f8b5529874314a56b4e23090c32962221a90a95a62744e9ab21252a284de265fc748e9438988d5fa967212299296430d13a9c84eafca1abf13a2846d1486a96431175854c745151d4c58621a4e8e66ac654a30c813544ee32a575cf41ab3b528971cd8612959a34a292948a649aa76a575c843266a8e8eb4d4a994c4e1ef31e634d3f1370f8e88d1294761e83a659a19b2913187c76262b43356e750a1cfd031d13a43a524fc932dc43cce3ad510e27652244878eb2612f1))
(br 148
(br 122
(k 6 11 0x34c75c5c5a93a334ea4f5931b16a0b5699848da5c5faa51a25d3f11eeb2cd3a11b1b66c44978eb8bc347589708d5fbae1a12f4b94575a34a2a5ea91324688d1d68a5592d97b4d6713)
(k 8 14 0xc32a45988161a74899136aad45b8ea4089564840992970ea40993312ce260e7091469b256c31864c91a5bb34359821828e95a8135426cc356a348e91ac998848a4a8d59c4e1ef121a84a26426660c997c25a629e24ab52348ca762f110b58b97f0d0b3a782a61a8d5fc4dd656d312cceb182599366189da55d71923a598489ae62485d70d11a35a1a6086f2456621aa935454a34c9988b511ab375c4e1ef312f61909262c3999a6304a79474b08b468735482c902ad3f82a59a8b26222499669fd8259ccc9888759b4e263346685923d869723a44d1966b063611254982cd18666c34568cd60842952c359c4c112b52b4a94d854a35860ba3a91aa966cc61f05))
(br 158
(br 130
(k 7 9 0x256d3233331462950969c5c26f1912f09529192328f435871b056cc536528f1434449533161c3c788ab8482a61ac34b8a94658234c39c3d6630d4b0e6548ff3325e4fb4c4d8a961c3e622328b43c84a32971162256a1cc8559b4d4b13)
(k 8 12 0x30ccd1924cc742663a34d931326a324998e88ea659a2b4c10a98e9d49913f4e8eac961c3c23264a95a61e5197591d4c4274c18e9322549d64b0c868869aa8b1168ba5c35662738ca944650226b1952856c65aaeb87bcc325a628ceb8b82d59252adc2d4a564b4e3634c4c94a2a4d364c3432552112a525e991e2c969ace262a44c512811a6a50d3a08f18ea646992a5a94a478a5868f1598a512a3ad844d96e12a736997662c987bd445d1b9f8ad9892e30c30cf2ad2d5d629b1b1125992ef318649bac4b91b9f89d284b575a063a0bf8da6cb72268db4c4b91d4d61e0e642c3c5ac5da6f30b59a8bf2d53645d136988515b1747413a6b40cd632eb529130b734e9a296769ac6c5483aaa49b4bc5c3a84ed36360eaa934e26f1052a2e1e13538c3d2e0e6b569bcd9309))
(br 130
(k 7 12 0x1265bd34234a29ab191e2a3142838853c582216627f34e2687044afd0f398aeadf1945844ad48da15a6a50a9878894c489a6212d0f95b04fe3053151b0c30cbf8d94f4c61e0c21847560c6e320e6559e27f1e2890e6a507f889518cb04559e33189830c64116a5234858c8f22dd326b0891e66a548731fe32a107f558b778cc60ecd)
(k 8 13 0x89c74234759a91944d318eb0c3a91d4cb340e697a96320e6a50fec308f07f4eafe56eb88bcc648cd4666a1563ac3c59c663a3545fa04a51d51703aaa6229ac4dd61aa649fcd311d52c65e709024331285171934d4a14ab714ad31741cdaa5291113578b54c93f9529d10e8883fa1daa52ab6124d59a121335a73f0b39a95219a6b284b38ca7c4459a334c1b79fc4651146935155359431952afdd70714a275862058264884a0487b242750264cd4fe1acb31352acf159c4c6484cbc63a9ac3c4e87f3099b1146889c7444e5a2ce3ac911e234399d56711548227394254a43d136494d0d6f30f244aac2788f30a1e22b525e27cf10d6ab898ab87acda6f5)))))
(br 78
(br 143
(br 132
(k 8 14 0xb92ccb53c5230f63ad7e1fd6a810a93ad862a4c3918534c3999fc5aa5cc7152eb498eb0fe4fddeb540c744d8c35488da4cc377c442fd364f89b17d261cc5aa1c9e2fc3ad26b54883f936b5087a58eb89ab4b33db543d92e938bf1ed363ad524f5393563218e288715ad346196b1177a944d84b9fc9b14a4bbbd6a0857598c4b9d69b0f64ba0e759fc8794d3f92eef5c87f48c3fc1ca513631bad7e294020a54f73f12aeb3fb0d52c9)
(br 125
(k 7 12 0x244cd1233503bd2eb949a64469dea5172619dec91465498e4a4993245faa5d699a4f1d1d68d88db0ccd0b341d234c992b91418d8b363a945f8a5324995c98629566eb1d8528fe930d661a1c2ccc9296829ac853d099a0b367e30c9c90a1955547532b90e6a511d4c863a2e7152b354719)
(k 8 12 0x136c92ce3a2659a0f63ab24a087b8ea65722325497225d23146b34cc74898bf8e9270fe4bb4d72c986bc4a29296687f2a63a2e41ed2ec919a90a95a65041fe533f14b217591d4ccd31665283eacca589c9c19254d16262ce4214a7327ea95fbac52827d52eb5f89713e1fd520be3fd0532eb56b362232461c7434d323ac9764ae4a51865ca548e94528a9f1fe53130c31327d24566192995c864d151952c844b94a25c94a229f5684f92e995cb361ef3099276c95c90f8e888a64b92fd9a1522a4d3a4c74648a5265661a6991a6c95cc842fc973366a334bf549a71119a325724849f598f3276a35fc65d707)))
(br 148
(br 125
(k 8 13 0x2cca2a4e0fe48c9e1a123278c9458db0c919662cca186593c8cfa48c4facd231323686893c8c44cfe93c3489c65323bd191fd92b908d2a4812b63fb251251c8da96934b91328c9359c749f8899fc8d2a52e13e97c4d662265fc9c9ea8b1b91bd49e93f16a972cd26918512b43fa7e4baac4fc973fad502554b54d448c8daa2a44fcfe7b64c24498a6c4d3e24289c9c7f25f194c9192329f1fd9221c425aa6491a8f5a846c4d2f465660fe950ff13548a930c51a04474ca48a342a612174858cb257eeb)
(br 122
(k 7 11 0x75a46b92acb31561fd275aa046993f1a62a67f2f127174b96615317132408b549c9dd617e7517e8d266470d06b4687f4989f2fe46132b925eb50a31fd0d46afdd6264939a6ab1a69f05f46cbd671311a1fc758eb46afd5211b4bd6d561c4939a6811128d5a88d2a4d322635c9d6711)
(k 8 11 0x24b1d247131234cb341f4a94ba46c318646626b311d3364a12f1ad72eb17297ace32246759ac7d135464d63c448c668eb389893c4c59952eb30c3ae4a2fe323aca7ace27451d677a267d29e759273ae2634d432ae4acd88bcc54859c748cae4cd63825e5f1d335a62e51d334c70b52a63a2b4a91ed9a7f23a2ad9ad39f8264c99dae51d123a8c4ccd878668bf3fcfc34cd68999b0f75c3475a3687851a3cbf17f1b1570f4d8546670f28687bcc5fbacfe48c3f96a8132440bae1a1fc878a96495c204c94b89591966f1099a7c93389363f952eb8987b172559d430d5a14378a249755a041e61ee86975cb25df09)))
(br 132
(k 8 14 0x1072cceb16675c749399a2fe7242a9427c4fbad7241ca53ad7ec915a4ecab5997ed516a598b50f6839d65a8f355d7f35408bf1669f30e2214b75a7c47ad44f8eab32fdaa17193a5e5114624efb47ad41ad3e479864ed662148f24c49cfca35fc654a710788e666aae0e75866a26ab3d8813cd193acfb8e8ab4e483b35278881f68744a0e44cf6b51273c50ead20e4d5f625f0744de2ab6a8242730e6b97d9eceb14d5c8931e239a1d7f07649fc7d9073d6221cdaa44ccd1d639afd4a106a530d92a90a96193f4984ec872d479a76bf83cd5025345c9ec5c887276735fc1d9225e4ee325d16125e3da167ac907349ccd388a31ed0b3527a336324f6c31d17e4f490d54a21cc8b648279cd275ad354aef)
(br 136
(k 7 11 0x7f0fa9f13eb32fc5a97e4ad192fd4a23c4653ead2a4958e23fa3246552bf7587f2fc2fcff254658617c8f1d67f2fc1fd7f070fe699332566bcc28246a957e34c69a9428aeb4781ea3d128d5a80be8969d6c69c1d5657cab26463ce5270793a93949d3227d56d3598990991d4f2b30fa5594323d1a52afd52f5)
(k 8 12 0x5fa2e3fc847589f59cd44bc7f9c9e27589f4bd671d13d4be323253519a61967191252ae7e91892c65671d7884c8b92ccab172559669978c75eb0f1523f91d32464cd64233423456a659a264c95cc8c26572b312f5984793ec95c82e4ba42b257eeb090a3c89a7c42a8d7225e5d276a3598b32ad8e1cc43bac79956c7126439569dcfc5586b1de76a35fa9632fb1aa64866bc66a35427d66558f53ac1c66acd5fa343acf5334d53266a7f1325590e172f1334fed30a5668c95cbbe420a96a9665fbac5984f93f41bad7ea517e4c87f64966b90a59ab363307)))))
(br 143
(br 68
(br 130
(k 8 14 0x5cc844c5096a926b50811f9de42421c8166b04c315277ae4ca29452aa4ef27a8c2d5de30c1ed1ea55486709f549de4f212669495c9954647454c24195464f97ecd152c3132335354fae4ff331355c94a27a1769ab904f44552a58984d5474908d60ca42e4c1b1c859a2e4b52949b19a9ea9aa984c6c9489f518d511ea55a846bc4d5424a5598b3236a908b47a958614aa925c61a8c95a6c2652e292a554acc9a8a94d4ca4d479aa4f69f5cc3c49890ae44f98649aa4459214baccca2e4a6c44a6c84528cda99e2355525352d335733195c9c4d893a128f5290924ea55992149ca6c24968fa2ecc451b34a5a764993652521262849744b662909f51ea527a25c7f0fe4bcb4cda4a5225ccd90a6572d3)
(k 8 13 0x3ebac988d31cd4b4d1339bc749a9722e4cd94a2225c2e52e35553131522a57295172cd8e89b24464ae45cb343556a548915985187fb0a657226c4cae4b3136a364c75e30f26a2cca6ae5320c73dcd54a23d1b1de3fae5922722a6526abac46a6ac70d554ccc5492e2358e18252d533975c5e3afb0c914f9ac8572132b9153117599a0cd54c3c4b952d58ec1c2d4f149866ae4b54085c974a1c8cc30b5949e25c89b172ef63877ad4d2931425c8ef5aa063a2ccb5186a98884d92e2049b51ae426c4da8e3ab52a5aa4442e4c72d5df4d0a9758b577c754b09))
(br 130
(br 81
(k 7 10 0x730e6a507d39ae463ac6304e6cd12ec30fe0cdb1c6e324cdde0734a9745692a69215524f12966a0e6526653d315c854d2c8c97254cce3a294c12671d0549ce67312974f6693346d87410c75294f4a59a33572d3)
(k 8 14 0x10717266b045aa6259854d0454cad832704699abf2a68a296362525f93ec12ce4e8b1523059a2a4cd5ca362d46d0a166972c1939fc2d5520becd5b8655052b19a5cb042e6573114a514b554a12484b55cd364e42438a94cd19ab98da5c265316694a26c54a956a16b4d4c4b71fc3fa42975cb4c2657213384ad4b192eb9a685ba84438d53e8d358d4b4dad4b99891926673214a68d384ad4214613aae54a11b8ca94b960966c715a5c96a4a51a2d55241cc12c62fa5c22c9752952c306d58d82cd14b1315252c2636236cd4249894a1cca984ad45499a3a8a9248fe4c5070be3ad356a264a533642b9699bc2b59a28a2fd8d275c84d15a2e6c6cd44c56c26d21b4b72d4a91a62e8c734c9742ae493836d8da6ad9882b68ad3838cd046e7a755491d4f4ad3349e9d64eb9609330fa2d57245c9c5cb1d66f1))
(br 132
(k 7 12 0x16a9b2a4ef16a2e4c78b8b528b4c3ae7a1b69a464ef4387f25cd33acea5350d918a6bae2ec91d63ad19438a93a87591b54548ad69836d34ad77c445c98e4fc5c98ea59986321c31e464b9d5e249c294b33a8459dea52cd0ea6ccdf62cc56c8169ad44aaa5d71d07d334ad4b86695a978d89395d1d7d82553628da6b91a6b514625e9e9d4b52e92aa9758b72a48ead43eacc698f625ca36aab5e329)
(k 8 12 0x12744d1d3accd113939a62ccb52b5d6132b72b4568e2478caa966d148983ead5d62a43fab59b290da16e9958d9a07154b363a25ca54742e63a52b35a63345cc8466952335a73f7583aa2693b246684cd2e462e4a92642e59a5fbcc5aa1e7e44c8ca1d671d78c3469825e42d31a664bc5728e94b296b515a8146c5a95a28d530d15a5a87925552d512f8c899294d590ae5d70708f46cb952875a4f414c91b2e53d235920b346c4e5246c9495ab91318db0c8d91b9ab3411b52cf4cda0a53270b346929968a91aaa59e89ac6cb910ed55685ca653566bae322dc1c552a32b72726217ef3146b93563333152304b52cc47aa68a23448accb51464aaa652152b36abae3afb))))
(br 125
(k 8 12 0x54c251744c4762e89b04234a98b88d2a4b797a5c424d6438f543519425473f0bf28c87146b98c8518fe549671d2b6121467112233a34a9262215827f89ccc3052a4b898a3ab91725a953093d4be4c4af9df1d152f515309398469528925c278afa351948b06262b4488953faa4548922fc7f2a48db3a8d871b0b34c982214955487f56817d668b1fc17cbf458e63fad421cfe5aa5cca2a48b15a9723b330994bc844b8b90855cc15827fa08609fc9716656a1c5855f8e89786c842beb52ccbe2cd3e25cc13fc4c30556bf48c9c46a3207527a449708ca2f2d436a2a35c9191224bc4d665a823c7faf8d52926509e8f97c7451c3552eb)
(br 130
(k 7 10 0xd325ca94244bae4cd19a4d91d3369e2633377cac2f8b96096618e970a966cc5df271465a8cd152c319b194b91d334c30ad5c8752159b1960c6c5696a468cd548cd19ab92867d3f94b31c2e5525f8ad3fccc5682e67f5697eaf279881fceab93342f8b94f9ac0fead0fecd938ad3349f2fe67316085aa5c27b1d6713)
(k 8 12 0x2ac4d8feb52a47b035a356a3354354a5c51a4f231525abac4683aa5d52b304f8ff2731e26234952a489ad5d6264b712e4fcfead262a96683087325c4b9842fc9530d356a1fceb28d528d0f64c80fe6146cc48f54b35eb1127e166c73ae2631c5a9533f152eb8b859c4c5ac8c5c96aeb938a92dd2f16a5c8cd4cb1c15a974c65ed310e2a59a16a7f234b7638873d42e4a941b345496b1d69cfc464d35c96a33552eb79c348e99a1ec972cd5a13669a2466a5ceb8d8952fcad1e2cd91869c5c2b4a969cbc54a46eb86864a54b50b5938b52a62e2a45493c97b4e373d152938eb8ba470d07b5b87f246815c952cd7a87b1529748c54acc2bbcc4f8fe4d9665a8b343552eb1565993d5a9311463fb555a1673d2b552f189850da717097a1c9c474cd5495b33152668b92a5121aca32b4cd4bc6ddf09))))))))))
(br 92
(br 118
(br 120
(br 131
(br 93
(k 7 11 0x276952742fd3675059a5d8a48d368704e95b332d50e315199791b25f232ce9fcccbb90e6b9372b3f92b5fa4c21e169789b464be4ed1b2333348c869ae4dcacfe991199987f07d43a8d338d8990f23ed8c9b0ce969353ea1c3150e3ed3e469f)
(k 8 12 0x1cd0e9d2845088fb35321af2547d3ab7071274ea44c954c892a333f2169acad0e82a4c9f97eab10e6ba269f0fe28e911fe328f859892a1d26c59588747d2d1594392a66c66169702459a43aac41a5c43a4e7e26c41a5c4394184a4e3e2269d19a89a444192689a5d3e1269726691ab28727a436b227c41ade8249a548f9af0524a51e324b4a6cc6bf133fc6c27e462626ba7e362af2313e8fc6cc62fd1f4d92326223ccc127538f9351af474fc6e3223696a7c9ea771f85892cec96a631326244cd74fc8c4d64a4c6321325e9935327e3f330d71353acc6de0bda0a6249d4e3e07da9ced132a731afc6cfea3))
(br 137
(br 123
(k 7 10 0xc54b423cbf55831a8c9b17e3faad133107f9da4a51d3b9892b49427cb69a9718a2668e11f0b8eb0407d276c31d4b616586328facc257614d8afa6ca6b142458649d0e6226c4bb164a25c5fa8c9128e4cebe9b9fe32f9)
(k 8 13 0x3dc15094c4414ad1dd2642d564c8b0c2d3ec118621d4d49843a9b5f5588ea62b0a4b472634d4fbe42d51e5f849ad662264ab6082c9370d0c64fc24890ab868cd82cc426e1a84c8c4c60ac13fc9c4f9363f8672127f44826e62b511f4d89f8ca445364a15b4398925556321564995b315a9fdf21f27f60c6c10e7f9d83fced478c89da8f2527b0d6283592709099414a6c2e568f0d7a994d20b5f9585594d49d7cee7f2a71f126414868fa129f93a5c47889245921dd264c8f95e838d5cbd1f2262919bc98be41d47198a4709abd44fe3e42f6ae7f0871fd324c57b1f4d898cbc97a8e0ff5f4be66f98c83f93e47cb41bc9f59cce16a3))
(br 133
(k 8 12 0x2ac937b8ad25d0f3f46c27b573dd6621d2b0995d98e4bcf67f1d13d21e7ea2c8c2d49131e7e4fc9fa0c244be3ba4d2e91c9c5198e4ad4f4b8a7a8c4fb36462ecc72be4ce9ea305fa7bdd660f64bd846f31c4b9668710e4b89963cf418eb38ebdc23863a7d8a2654224c5b97663a643faae86cd9fc64264bd9e89366a4e28c4cb342cc4cb068a58e5a3367f610ea25cd24c93b1d546112a325c4ba659b39638891064153d498cd4ed46972c2a0a5a9eb06371f)
(br 134
(k 8 11 0x50d190774b93148c9c2b4b5245262acda264ab24d2e264ab21c8f59caca9926a19631cca34ad2e4ac9dc65671f1264f96a24c49bdd22264b727c48aacc306b136f74891951cc4da2768313e2dcab264e753136a30b59c95328cb59ea9a15ab7a0a4c4d8fa5352548b0d2f1b13e11997a7b1b3f8874f48ca4f2f4b89521c4c91943cfc8c9369f0998ccbd762549b12a23f4b43a7c49d195450e49c9b2a27f4aa658e07f61d0c9b4654723)
(k 8 12 0x8727c5d98d271fc2890e3a93e19b275596f1b27a13e9fb366a4fc28927319785e9394f93957532cd10e5e823d8f5d4ccbe47191274b84aadc39a658e46566465461328ea5f190f93f8992b58eb79984bd8f1991856cc5192773d0ad5b84bd4c934dd06361f31b27e7f12a17e9b5e926254cd4cb1c4ca461274118f3d7c966a3a1c7c26aa30b0d16769389eda636970a3a196eb313b3f89f93b043dc5196f4bb0cc63f05)))))
(br 96
(br 124
(k 7 10 0x1290fa32881568937b8519f4a12b50f2511d2773d17e4f8ad498ad43c95fa024e971f4bca47b93e4b9432562c5c07f43a7c4ccfeab9a8ab45d1d4ec49afc2b91b25d2646d333f976877e8cd093a5976496664d44fd05598da1d8b0711e4f892c6c3099b332c227c99aa8b58ed44fe0fe9911b3fa4c4ce7a95a3c9292b8da5c8da7d8a13e2accd3fccc4793e13cfe12f6138c6e6b13)
(br 148
(k 7 11 0x49caf8932648613e3e7f09f3c8ab7b89f5f8ef5189f04f89f61a89fc558278ce3f9d53f2711f4b88da96974fb1626fb1462b456c9526081b4c94ef558872b53e28c8fab492a3a4f64eab18a9f8bbf415a930fda58cd8da4e9f24e998f89f13e4c933669fc99a373512e1fd321fc758ff574fc9e2705)
(k 8 12 0x27d8b250a327ec222ef7334a0a8e9e9e8cd28e3e1ee990f7478f75bcfeab059d650e53d9a9f11e8f832c5e9ea392c2c2eccd23e4fcde1d53ea38591f13efb1467d3f84bad4cd628b312e4f86f27d470b1324f88fa1c8fc2d467f1564c891a66874fb164b070fe8ba1631e4e838998a79d53351c5ddf05050d7cfe5f8c58e87f0ad4fc9c2b4bf939df177d89f2d4a113b9f89f24e373505d5a846cea4f5087f559234cc2864699b348da67134fb14ef83836a7ca50a14993d4f98c52cec52cf24fcef5188f7baac3b8a32d5123be7a1e49dc7d5a95a1c5197e52cbb4f8a39d89da8cbf5588dc74999773b14b4b92d5dc8d0f077e93549c51a66ef1ee102439124ad26fda592b22439a96fd9995320c639537ea4cc312b31d264fcce4f1f09aa7dd61fe662d44fbac256755093e7f17e478fe1fd3f3393c4e0b31)))
(br 152
(br 72
(br 123
(k 6 10 0x23c4a6571f13f2ccba1d4e225d5a2a71b0da7327e9715694c9dfb191612b42b526718c98a24d3693c5c2ac9726cfe0e31931455c9d1e2b63f131462ad2f356568c95f4d849a5d5b0d)
(br 102
(k 6 10 0x28ce31911213346c9eab15623699a7eab2ed8424d46718cbec1cca39f93f2191b8f8ef2de6611f8d9d69b28ce307)
(br 137
(k 7 12 0x15a5593c5749e9f13e8f90941cf93f8932ac8ca0e9f0a22acf9436ba7f278932ac3fa3e9b39c6c38a3224d3347ce6a30839bd464d8fe478629bc15a4fa69fd2641c8c9853eeb18a3147b30cafa7c8da8aa5a32a8abe62a4c3fabe8fa1ce29722e495194f8a126c9f2b61327)
(k 8 15 0x41cfd20e8d88f27c7f7598e6111f45dd63f4ef10e8330e369720e7e90941c9b236fd1078dbbd2ea30ad8c9190671fede439845aa32b79cc4993fada5dfa224ad11b77c5c4cd1b2e8a325dfa09f3356c65f6232ad12f1b868418c9399fc3f8e733056a4e363f4c53bc7f99a1c1f526a38381fd5b1902fab50e8cbf4a38d63f90f0d93d642b6363ed0714256c25d641c83bbc8395b19518ad31c7da0e2335d84bacc210751cfc49a2e24e0e2335d84bac5b926464ef51c6ce60934ee0e45c61c65f73f0b77da1b1b1de9187f2dd19758ef2de37094b90d14256c264f2f14628cefad8ef27cd60f29f4987330c9328e3e46d270da93bbc4d95b1f848b72369b315271aaef86839c7c4388739a4c27c939289b8fbaca385ea6c7316e43ace3e1e41158a8749a5ca3a668f8fd49a8e0f4b))))
(br 81
(br 56
(k 8 14 0x10541c5290e7313e3bc624648c9b61241d17a8a5c439924653ebb33427efb41e320ff534fcc78d943236a1a668f8b9534fd1714ac72ce3e20b1f266a1c5d3e45ca13243ac6505334736d1de2667dc648ec1c4793e7789ba1c5e7214a15d868f0f98ca7c3693e7f236ef4b821e32fb0fe4f89b77c347787d4fc1d763e43ae2e89c159b5708dbf65a3f56a1d423e6689c5d3b11f9da3689a1e3250ca19d47ea873b828fd20e8bcb4949f23ac6445e864e4eb054f8871f62248783ad44e6324266a756488fce4a587736a1c8f87d3fa5d864f27e25aa5a671f8292306d8ca86af9df1b8682ed0e2ec7349924439264f9e60e4ec4bd7666c8c4ba9641d5f5d99b1b19a3be971f84d0489a3647d1323e8ba2657b7887a583ac1e724143fc1d9abd)
(br 80
(k 6 11 0x3e50542484afd071ab192263567a2470d44c8fc257e8c951151a68751b5935315192cfe0e7f083c951b4257a9b036c249189321e3707a690d6abbc24cab4a86f2cc873e8da20e7912ea59b57afd)
(br 64
(k 8 13 0x11b3e5054242fcba46e4a56c1c3024f7c8f90c67325ec20c6f92ed5a4ec9fd444b977096a86d17a3698c550fb41d0d97a0b3b27a1be1a23cc6759cc649fa362af1341ea2107a9cecf920a84cd486a2627e0f51b189aa250e4e48fc248cc34a8a7292c1d927f0afc36360bfabade5710d37aeca1bde2e23c66afc7f2f62622ef90636a9d663a2f094163e1572bafc54d927f83a6c5f8758c91b0878bcce1225cd54e61a8282d8bdb190eb0974a995345e6691ce60eef0ce378d61131f41ce63bc7f4b89f3bd075d883d1c52ca21e96b1d10f2315f8da0e1fc6f18e9fa1e3f3b23f05b689dabe57cefb3c6c3194b4d50e82a770724a2534b7c889112879dc7c9e23e3f91f6320e2ba1d7afd)
(k 8 12 0x499f44249e8911e418d53688f3a843ab4f206fb1ab4d54a8cd13c4e56664d7c4e49e6698d131912a44861a5489a684649e95225920c689439fc1bc7f4a8fa4486d4383fc1d230fe47c6c619261a46f1ac338d63788939ced4b1fb689d93349c1c619261133b52c7c30e3e1125b21e7e0fe951267d14a4990e89afc6c9e23c795ebf4478da3a88f3c88712e43d3c439dcbf0734990f073e8bb1d4ab1fa2eccda6a4cc34a83a9cc9755c83a2e43907b390526707424ea4f29a43b3512ef))))
(br 75
(br 137
(k 7 9 0xeb0da388ad093af9c5d7191021c63627e0e4954d7bb14156f74788121cc51ec75af63e9b14757d3e414afcb5095e827d7dee4ad2f17b534d51929a8689f38d7e367f29a25ea5388711fd5a53471669174ac9f2574d50a4b27)
(br 145
(k 7 11 0x2a29b314ef236fd12726e1210e3cb143b96d8fa6e0e27c438f221c95986794dc7dfa0af07435df4b14b1df1b838871df1b27652d0f077ecf449e1a49c7f84859d14b531c9598e7f31486bbd0e0ff095ecbc204bd1de3fa7e0e26c7f31e12cd)
(br 97
(k 6 8 0x4648cbdd2b12b86a13270fd3ae125147f24eb512ba5bf60b1f03bbde1a1125d0da791673fa56122569ea043884f408c2f70fe30a544ee323b9360ff67959e5fb1b)
(br 89
(k 6 9 0x1b632fb25e465d62ee77071421fa759f48290e7183843a56323f4324bd9dbbd131f1190e29cade0a10e4ab14b783919126254a112a615bc7dfb2b)
(br 73
(k 7 12 0xf70ff3f49c7ed2c4348cc164e4a63e2b44495a4fc9c4155a711f2c58bbac1e60e5698e2d4793350257cc527a66bbc1027f43c1eae31c7f10efd15a2127f31cfdb9c9c97a0e2b4cdaf98aeb21a83d8c9e1df0d0ee8f9df0910f07a0c6c868790ef5a856d8d1b3fa1e0e11da5a1cf77e9273f4ef1fc31d4a5099a712978324e3acc738856c7cfe5b8b577d8e0b2b)
(k 8 13 0xcd3dc86a12839eec9142b70617e8c73f44258e4adfa573c8d6464fd7b82c2ef26e3f4b3dd2782a94778feab1f67e93d4bccd0bb1f8491f1432782af40bd77a33098f93f1b49f9deb583863c65077d85b94a5a97b1f12a7b9fc21cfeef8d91f1ef0d1ee16f2d8fc1657631ee0fe7ebde564ad277587f20e4be124fdfb831fa2f4ff3b8d84158f2707b27cbd8fbac9f98f3b18a6393f1b0b716e7f8394531ceb82caec61fc8fbf4c73dc9a87f31e3247dfa5bbec514fd7bcac0da4a97a611756e3f49b409453f46b529175047ecf4cd4fc6ea683))))))
(br 93
(k 8 12 0x3d9fc3d8fd4650eb30b0c64fd41830933166c738c64465662fe46fd43a94424fe1c437bf43fb2506a106f12383afd020f24ac242fe4707648871bc50e2e20e5641cfd91afca9bbd4a9b119309de1d69517e48d2b07995c1d053fa053626663c64a6bbcfd03ac656626cfd439843790e45c8ba32615f83be1ac73c9c54a254811c437a9a2fce26112a465075f90e829fd5a4145f0ea8b9178299a3acf26f0c921a46e0e84d352a4259a28a99cad27829fc1e471528790a27f4a9251c4fd3e9252674d1c4eabf50a4c828b34390710ebf3e89b9f4759dc91a1c93a465b1e52a123839e441cf33d1fa849f624c7d83afce21fa7d1d449cfd3e93324aeb3a984494fd4a9b4929e48ca0e41e7a66a0a7f5090d4248cbec49c6c84a1b232661fc5b9186743c1c7d837c8cda7590799c5c838fd99c15029f)
(br 99
(k 8 13 0x18430adcad044ad475255265e8932f4e212a3c97e66c248fa2e499d70540a6c3f49b9ca4e23c8724c9e1c4fd0b34393739368939de7e8e2933c83f646872468f079139849fabf91a6c43acc3a89b4648dbbe1a7c8ef49e0a7ea4cc21131909b8f9531265bcce4e4cd530bf99c7e124ac3d9272786d34276bf3dd054d96f3922e1335fc5c21e771f8489321e1a25699a3c93829c420aa3cad3b8c95310e4dcee3efd39a9452df6466121e491a1dfa4ce0a49c8722e8cafc93a96791274e667053887cc5c3dc2484d044392a3f57e66c648c94d1c45b923b3ab61246d237e9e4939272731999c14c29f)
(k 8 14 0x36c250711955bdc415074d8a6c4d074fbac4a8a2bdc7ca0e2f48182bad363dc8c98a77ccc49bad427310941c93a4b1340926095a0626f720e82bad3648c91c241b47b226122260a83ccc83bac1b429cce1282a0e814f8fb4142ac9f99c1ca6a6709509fc28a2e829093a92620b1f4250e17c44926ef5583d8eaa521c5fa4d420a149c15134d830a262867a8f0868fa6c4f5131e91312b7e95977a1cc29311e4d8fb4354b1f684a0e7523e97be441d0ea1499ce3623c9391b41d057e8839faa162a4c1e424f0547985269b75847889a3d56c5059a1c584c227a4e3efd10e4491b47d130fd49cacc29b10e18d1e256448be6721a7e93d261272b4dc9dee08740a4c8da4e1852789843a0526ab09521cc24adee1d64e9b17e4d90e1aa872374d0bf4ae9b2749a84feb5))))))
(br 160
(br 132
(br 143
(k 8 12 0x8398c66a0c4e9224e4ef49d6a9327e2d54a24c9d1f29b1365aa9636732869f8f98d84153a7313f3949c4fb36667f19a54e4e3be962f48127aa519a9ea0c4fd533f9222056a93126c38da5c4f97e3f8b34f44fafe3252cbf4dbac318e617e9b2dc335f2574bf75a7c47936a5a181ed5ab70bf4790ea50bf75a4e9f9992f11930afc4f936cd9189510ea55983bd0b3aec2650925b99b19246a1afc5292240a6c3e67a46d338299a3e4938e6a55f9c526c70fe3c8fa3a8753bcad30ce24fceb40883c6ceb0da3a90b3bcfa41d3f3ad0230ca527e75d84e3391df4b278f91f283c6c599df334fc9d84098e86eb0812953677d2ce631c9fc64ef42d2e2bb1927e6d142408e2973e59aa3)
(k 8 14 0x55d669fc2c4bd3f4b93f0bb31ca34fd0ca125e4b98e51a3d4a1af2f0ea9da8c57d464b87f23c9f4ec15d71b29e2eca31fc872f65e28c2f51e49e8650c8f30b1c1acc2a1942bb5f89f2f4952859b230ad2fcfe2976f0c2bf4d8bb1772f8c9434f44b94a6a92624d6f2f8dc344cd669f8bb286a312ecd8e863977434fc284a4a7aa59985f95a5a98e93a1d364e28c9e9464f4cd49a5c2ece60e32f49946a58dbbc3bd7651851aec5f8b397bac779763bd664bdaf338c84da5c4ba8c4f97e2850d4da3259cfebb918b0a84d71deb0d2c2ed3e77cf63707))
(br 140
(br 156
(k 8 12 0x25c3686d5198e083368f2975ba942fcda2ce6623c875195710e47a8cc64cd6e1f73f1af073f8bd20a931053dadd8e9d12e0de8726c9710e24e0ac75285fa0a7bd5c5f9ee82ccc7b8a582b1d3a6113e5d893127054b849c1ceb5185fa1c415d69713f7d8874ee1a82a8c21df6868439275582b1d4a1235e926cd2765199a1273f5fbec24d465fc1c318ea5ebdcad96683c153a711054f87f1b4eb4d882bad2e3dd0563883d3c85a0f3b10d3abac2f52e4150b528938383ac1c3abdc3ac15d63d2b6a190ba79079d89abed0d759b54681)
(k 8 15 0x16675c947b88f88f9ccfe51a5cbb1634997e1cd5d51bae0e2ecb1a769193b8fa8d593dc2f646cd2b275a772f7d88fcec0beab4ec874b93b21d7628d6139d64f7097186c2cd85cfc3ad073c8fb157074885fa0e82bac2967682b1cc23aca1ac228dae0b730a749175bec5189175c1eba1d53b21c49a522fcea43bec9dc1c56c15765841567f3dbec6aa17230a127e0aeb3e59b331f2184914b88742c3c90b48a5c7dc8cf9668bb28c4189162a5c4b946a513a1fd2e4884ba7d47076b90b414f907f47d2e5dc1e762443dd223dc47c153a6113641423cc63bbdd3a1269d07f83b25467313b839ee15a791860a97031a3d3a13a6314305498a14fb35d71b1ee27dd624d2e25c24d424eb3449afc868f84f88f21d4abf638c713a07720cc29d2e89f13a4308f49a6c24d3a52b1ce2266419844d93e7956bae0b27))
(k 8 13 0xa325c4bcec2f52e2f4b351c9455d7651862a5cbb2367f216a39d84d9e4bf136a37588da8c0ba914b87f5d97e205473b048b16964fd461032d55c62d2d3f5d83fd7c4fd26c53be36878ec1c4bcbf20e9b5d907518254245669728e77072fe7e47c5352e59cadee1b43bd0e9da5c126c53bd0e2ec9e9fc9ea5ca39dc1e370d1664b824676ef9f9d62cc3f9365bbadee29693c7d1b0e2b31617da1aeb82ca44d6360b73167e8da5ca313662aee4af9)))
(br 80
(br 132
(br 176
(k 7 11 0x4cd1b23699c7420451bbe664f63628c3bcfebb46e3b0710b1fe661f24b9d67f97c4c3f89d1fdd6276eb296b35183e8cb3b4b8a34ce3a099204e6b50b35e93f1fb5d52c9e66a8c4d96e27f537e87e96a51d2ceb4fce2979ec7c19aa327e978f8eb09d9eceb3faee6e1175faec83b36661fc1cd66a31073faec51a268da5c1852a32bae5f19)
(k 8 13 0x4d4899d625e0e25df33d12e5da4e7cd249393d83864d154914645d534bcf63efd06da285190b4b9b67a47c41ddf2f0fe25e17230fe4bc9e9299091cfc3ac7f8daae7e8a31fd333b1fa49c75cbd33498c81c5465d8ff191464b9d63acff130b53f52e25ca5a7e4f5187ec5d3b535d71f0e68987b5d92f279e90714649cff132468d9197783fc9d1b8994b55d1b839c483bf66b8124e91851a671719a4cd7f27778bf1465d9d699c5d238385199a4ed2f4b8a31d592409c44ce2e176bf91bf43fa5e4b84b9b59a45d3348c328db2f51a66325344b83da5d921472341c97bad02711d64bd4648d073acfe49d2f25e7f4ba662751))
(br 124
(k 8 11 0x13348c28e0f1b1613f9618dc4c2ec974c8972eca347dfa3f45dcf43f9fa3f52e3f57761309231d2267bab22271b136f73983f50e39c6e961fc8dbf49b0877e9374b519133dc629fb5718a25449a1c49c5dfb4b18a0fea383cfc439263f96e1b58a21d371b4b85197f070bf4d8611b58b175dc94759592de38c4e36605ee12251d2f1263f91f538d9810e2919f9cd4624624d234392a7b8324fe6d51cfc9a88f93e771b4b88313e5fa047f3026d07ba7a99368c43ac7f9fa3626495999857719)
(br 168
(k 7 13 0x3890ecd918eb1be5efb07f0fea32ee7606f51a05d70727a5d9235187f28d9b0b1461fc2649ea38387f3ac1326aac33f3fc2c439564fc1d9a5843a86f4cbec1fe5e8b8e7075dccc08f25c7f6697e437dc9c41e76918eb2ed7e12f1712f239ebf4419273f8bb28cde20c93528912ed661bc97a664cd1f177593f0939fcac59cbd2ef7)
(br 176
(k 7 10 0x276bb26ef70829fa77ced2e227358393b75c6c10e9d1fc3a966a3ae827c1ceb122b3398279de4fc1d9a2fc59bed0b1263d93e4c8bf408bf3ac1d77330bb25ccd9a86bcbc30b3475afe4a4bc45dd628e739dc94a78a32fccd9dcd60e7ea1653c8bbadef3f)
(k 8 14 0x13b23e919357d8accd41bd1f39a6b3b3ae0e4f4cd8590b7bcfc5667e9b9599d875c7c27dbc85cfc519d6cd13e9faec13d1e979e866c8c970a39da27079ac6c758fe3ac83966a3226aca44e627479264fdae90b3dc3fc8c2fc9f3fc1c4993eeb6689327c265f67ea0a6f5dccc918a1a2648eeb490929e487597d93f3adee25c38bae0a414244979fbdc3d92f3d7ec9c3de569184959a97bec495359dc1c66c2c37a6a41d0b3faecf71357d93526b3b8386acd616a31f64960eeb9f92f4fc4163e47c7fafcec9da7f2511e48d3e9fa5e0daa33ae3f3d2464f60f358d892bec7da467f1ee92a44a98bb5293d91bf49d9fa45dee1fd3d82bae4f81)))))
(br 72
(br 140
(br 102
(k 7 13 0x8f4cbac27e362b72d46d2e9186291b0ea389326ba1dc4266875113e31cf63152f619fc2c1fd2618d6e25c935184b9352f8ff3f55827e9d98c4f7592e5d1d492aaa6d4cbec4b53527e8dd544fdd4ba544e20d6c08b8c6c999acdb554cbe46b89927dd64ed4747e3627c7f1ae8fa0c5b956731ae8fa8e7e0fe9928cab0a31fdae62a7e6707)
(br 147
(k 5 7 0xfd10efb12325e132f09327dd654613131364b87ddc450c87519f89930c932dca1a6dd6f7)
(br 75
(k 7 10 0x2271b10b969138d895d452d7bd1c3ed09638a31f684cbdd647c3bdae62a3e86e04979ae12b758f98b618dcecb7a3e858ab264d64990d4ad1b10d2ce77071462d986fb12ba8ac221d3256c2eb241cfb1f684d447dd865e42def3f)
(k 8 12 0x41cc746c8bbac8da8620e8fdd67e3f46bc1cacbe666a30f9638b307599c1cf9518fb13307099a8c25d72f1073e6662869bbe63607599a7c4ddf284a65d7132366389f7591b236c74384a8b327856bed070b34cc26baeb212c79787cc6c599364993eeb89885accf912659cfc7cc4c94a5e5466e24e7eeb7b9845589fc6cc74390710975a748489963ace5e09b7cc6c2676f478b7a3c7f4c926eb8993b23f3313347a5e8fbe499acc8fbac37ac21c6a20db0dac8fb1ac932aa557024eec31f10e638df0bbacfd464b55104cd0f02f915f5be529b85d2647596a665bd334dd174bea2eb06f2ddd613a51932ebc0cfdee73))))
(br 124
(k 6 8 0x13547425317099a5c263e4cc1c6a3294d627551591ee9b8b969838a1bdc32c6e261d6953dd131177b89b899cc8d96e25b1f4da5ee325)
(k 8 16 0x7f49c4da4e9711e24cfe24c994dbacb32963983cd2d8e27ea5a25467b8a7b152e7595550e4e15f27bac998f6919662c3517592e710ab27e36998f69192e0c24ba7dd67f2362cdd646d2ec522e3ad3f2789bec4ad1f25c8fbaec252caca5e4a1464fca5c7dee296fb11da5c7d2e47cf73068fa8dd7610a5a25467b8f752dd6146a5b252f258bbf42b5dea88b716e4dbac137134aea2977b875d0c7ba6c9192ead93c34449660898dd2c94c9e8612ea315b4b1468d9d62cceb16675cbcc21d72f39851ced2f4b859a8c28dfa4dbac476763bcb794a5e97618f84cc939ad2d511464ce5e46d4b8ed860e28c47e7693a534b22e91a4f518694342c56cd52712e2653575d44a1a4e3ad27a8c34839664b87b2cc2ba7fa8bac9794d862709)))
(br 64
(br 168
(br 140
(k 8 13 0x5fc8cf91f6eb043479233dcbf4d91748d0b2fd3e6d14a7313b42c62c8d0e29491a7cd61f67f2965e3e4a1a944dbadee2949985591a7c3561a9b5faec9d8d78588791a5e18aeb8984d9b4899fc95bf48ba5eeb7ba5c212eb9792f9f889be5079987ba16a52267dbe44bdf66bc1c64bace63ed0b286999ee4fe16a52167da13232764bdf61fdaf072461bcc98bbae7248c848fd3e4c98b9ee53e174327691c344390748e9e4bdd6fb0eb48e12d75d9232127bc4c9ea730b43491b5c97bed2ea3)
(k 7 11 0x1233ad46fb12551c2c136c55d92e5f9234752551c1c146c9928eb032d85d6a325e7ba4a977d8eb09b495d6f7898eb12a9712e75a8c7b97eb586ca47d92307ed2d2635d7651c760e14628c5593ecd3fcccb089b0bfaa9fe52f789be45192e266a325e2e4f44994b4393897276a33ac3f96b2716a518bb5fc8e1a1af3347486c8e0e13e939fcaba8c9aa5e93a5c649354b8935abae2709))
(br 176
(br 124
(k 7 11 0x16b290874b9760ca3151c942d4fd3084adfb4f18a9ebae52136bb13697136a392c5c1faa3928bb46d3313f9da661f636a39ac1c8d9d61fc3f9465aca68619a4b96b1b4ce6b1313f23e97a669f9cd460c59dc6c7bcfd2e1d628dae28e668dcbcbf3dd771902d4ff4389824c736387e93c27d2ccd518a9bf52f3d0654d8a5a5ca37eca63f09)
(br 132
(k 7 13 0x970a55192f1716a2d4a3528d74bc6c3e899aec9728e2e1df1b8ec1c5192e75c4c1fceb5a85f99b3f29426ce65abad8e0a522676fd13b7e9df4b20e5145dc9e5ecf54a16b3b759cc9f8b5528fd14b7ecee0e5f53b75ce483b3546147394f445d3677d2c97a0a5f27a28e9642e7ecd13d30c328652aa8dfa31cfd2d5df3b4bc7c4fcc72ec4fd46979d852afc6baec82a5c7594317a32c7e7620e6f3aa8e7319)
(k 8 12 0xeb12e4fc4ee3eeb51bf451c2c26d764ed2e5f93b2f47523a92bed4707077a3efd3ed4645e7e0c93bd1f9dc6c8fc1453e2e4ee0afb44d2e24aa31ee49547170f728e2efb4143dd9b1375ca44edd6136a53987520e529d67307a3290b2769fbecea1d47da164150b2aced4a075a7a76fb35e0e47d2515a32cedd739518a7a7625f4f7d9aea518a0caa36bc1c28dae6293317d257dbad760a3859d7391394fceb7b97c979474fdee89c947da0a8990535c63a7efb51ced2f19)))
(br 132
(k 7 11 0x8da4e9f9d691d0c91a3a9ac1c5192e18ebf2ce52ceaa39cc7c31c9709b9da8cbf12f298f89aa5e27550eb50e5228677cee8a2ec973ac75afc75a0ea39cc34758a1ce57e5549dd0ca1c1576277134b85d92f3b0eb3529e50e763ace54719)
(k 8 12 0x4f52e53cbf4f5471f10e5f9470712e41d0b51c9423ea383c34495d628d134e51b495f625c9cbae1a25c4e61aeb8291746c4ed2e4edd631c973dc7c5d8eb518fb54d231369ec6d2f257eca483a1646d3b7e9d63ae0a46ceb8985f27f257b82fd053ad3f350eb3f54a2fc7d9fb4f3ad3e6f09cd5e1a3dd8a4e4c550dd69b5d93b11f250a52f9d650e76fd1254fafc294be75c141cd4a24dd6f76393f4cc999079fc9412f1f8da665567f3b2661f73f20e75aec97928eb41c83aec9fa5e76311d64ed761fb3b4952e79107a79d61b4eb35c8ba0e85d3e4a55d5b50c26eae6d08fcfe164fdf683d3c82a0e918fb8b8fb48d178fbacea1bc9b2daadc1ca1a0f759dce54719))))
(br 168
(br 56
(br 140
(k 8 12 0xeb20e759367f25e7b83fd0c8f3ed9ac719a21cdabb0b31d70925ec736a5c2cceb0de3faecea42c75a7efb41c4fdf28391d1766814497849367f36a8c2cd0e3dc47afce627cc32f435a0e1ae164f10e479cd460773789e5fa0c35a1d761f33b42d2344c919ef0d1463ae264adee8f226d74ba94265d626c932463fa1d763ac5112643aed4642d2313f13246519ef0d1ee97bec51b5d2ead13385a0e919072da41d23b2c265e3ac75c9c978992318e31e7e4bc2c1fe7e7592363bed07668499448b9d6184bb91bf5070eb478c73fbed7e9d)
(k 7 10 0x51bec51c1c3ac4b9d7617d8a30bf4ebaca7ac256a5c2b52ef7898eb15a510f643859a65eeb586ca47d896aec4b6468ea8c2965a9783866a8c7ba5e26f913d28e2e9193d1464bc5cab83f98f434ccf72777828d76b31d699c5c3352f2fd760fed7435463352f4bc8e0e07b939fc24c7f4ebaca30fe3ae6a3ad5794957938eb97a5e2709))
(br 78
(k 7 9 0x10724a3f4c73adf689831e4eef86ca45564e48e0e17f1717f23868eb89c2410f573f52e0f643d5c7d93b8392f2fe13333f57611f133347d95d84cbc41afdd626495a4c42cfb669ec5f93e4ca0c859f6434fb91a1d8f19)
(k 8 12 0x226848f72fc8711e3f50ec72267b90e978ca9485832aed2583825ceb3f87f7bc4c0fef75ac365203fb353d96c1c11ef75a92e2d4ff137c877a1d2f3344ccfe1fd2f13848eb216918f77c89f8389b759fc59a267b843cfcf73f8899fc59a1eae1ac4f2cc3fc4c58cb397bddd6970fb167099783da7d9a7b8599946d43aec3ec599b486a16a543891c24a1c2c41bed9a3e4a52cc2b5063fbadeec78ca647592e1d67f1d6f7898c73ac95a5cb58685d92e584978ec1c1fd1d7bc4df248c91a261feaf2920e44eaa658483e5074c9fc6a89b4cbac52966758a513eeb2ce123e50748c5f93eeb4daec48d0b3b9062dc9f3f87f27f57246fd43a5c2664627d2e27c7da65d621677161859fa875285b932832164bdde8759b1e3295)))
(br 132
(k 8 14 0x13f3ac5f847a9547331664cd3f5199b0b20a4fe7697c6c3366628e3a26652d12a325e2e4f455d1e28c9f6ba245aa32a58dbbc3be6628e3a35e321f4d78dc1c2dc8f13e4999a6713d3a5a82fd3a4f99b333f8bf04f47ad5d64146525e5fce4415322fcb1c154a731327cb358e27f3b0ea2ccca41c4ee66b315528a2ea54fc52932eb27ce43984fa242b51277a1c9f4b0a193d32cd5193b19b3f059a1c7b7ed2c4194613d8649c6c9792f4a53b51bad2f1f13a5a9333f88ba5e94a329d75873132cd5190b4652f13)
(k 8 14 0x10b4ec4bc5c859f62ec97276a383c74639765192e758d74ec970f728e3eeb8d8973ac6392e518f728dd7177d853d3b4bd2c3edd71b828f7146b313aeb1d67d9ee9789ca4758529673b6389fa5aa504952a8c4edd69992f2fcf79fa74e631ca312699a7e9d1d65182770575d54c2996687da944f90e28daf0720e7b899a5e837dbac3ee5e21deeb35d89a88fbad079dc6c6694b2d0fb979ee66cfd2e16666c2c63a370518e4ad1f59bdc2cdee4ed8e3ed7647c66a76fb23e9da9421cea9dacd463f4b30c766a76fb4bd6c335f63361622f4f7bcfc9991b5189d3341324f27e9e9da8df625c3a8971be76a3598cd09932a8daf0712612e51a4ca2415321ee51c5c5fcec13d464bc154a66bae73190bb28c978b88dc760e33497898a327e9708dcbd3352aec519554cb3632f9))))))))))
(br 123
(br 140
(br 76
(br 117
(k 7 11 0x4b447937171432ce5a2762ec9037cfc3351e62d162ef910a2052a50d6132885ab8a1aa659c9d224e86f24cb76687dd0ca1d461b2904997c31a3c7f0ee59c3d3a18c9b1368b9bc7d86347adc7da4d9a46c878939fcac3f96b478df37081ada86b5c7e1b41061908b2a14479868225c7f568478fe631267745c2debaa29859a0c34109724cbe5bc853b05)
(br 124
(k 7 11 0x11f14419b4f99a562434f8fa4ca78bd3368b43031de6a1cf4a1cb69e2674716729a28196c29312f4cd26f38ec3c5466610a39976f350e9e1e699a3c4bb1490d0e8b171264b8b33b84b9374f284c53789350cfe06d63cf455d8e4b9231d0fe489214baf449b351f13)
(br 96
(k 7 13 0x1fcc52cc8f98a12f0f59d04a09b41664bb14ba08f2ec8e3fdac378fe47d1cda11d4a0899fcb325d8a5d039599766dac83f9d42f8752148e214c63d10f59a3e5d498751b453cdefb47c18cda8f12ec58bc740eec52e8479b4de10e3fa8526cd)
(br 89
(k 7 13 0x94a832b12efb16e4392f0b18e10e4b8e6fb1224bbcc9989790893cb473435228531c9f2f0a524c51b250e5051d24cc94b8358e6975bc7c1cd6e0e7412271d0e6c94b88e9934f1cd133bc3c6389d21453d92913b84897448adc428dac94b8a5176c94382ea4443d2e5da75265f16e528a3c7541224da2dcc509e399d5221126d141484bac54b84964e5b0c6732424154138a9447ce6b724d3a8f)
(k 8 12 0x42cfb0e7530771fd5733137431393f8bb1d4de3ed0ea30639471da89e228cbb408a364837b251f314fb9fa2429f2f49d1fa98c9204f395861c34c53b941147510d6911468121ec98b8f32526291d8f94544de72b11f27943314ee47d4f95d949e92ba2aa617a369bd1fa79052f68717b484a55186a4c648c98ba534305f3349da097afb094d153d4769e193432fc2e7e970753790d3b82f54190cf4368ee44c9e49d441dc799b68a909414ae1e614b83697c7d9414ae3e87047369174fd4f279bd7626c479ccaca3a8910d3ed0ebb0e6378ee38942936391d0d64790624c6b23c773091f31ce3410ee388471c4b79fc853aa5)))))
(br 97
(br 75
(k 7 12 0x1f73f0bf1713c409dc6491215350dfb2941526b30fb8ea0a286a9c7ca3a868facdf264a54899174744294340bf5f264b140e2932425d2de0a27f2164a7413d063b8e2474869fa8e93c8fa1a8ed04c21063893d3aa51122f890a748ba263e7d9662248521c78a825d1226f2b69fa058abd)
(k 8 13 0x3a90af941459a541dd26a516614a770617e9bc3e56e7f4a8fd43c7f4d84b5f223e59cce3a7545c09ead40871114b37c92d1f71d434eb290751849e266759c68225e8f9bd830549aa454902528bf2a4b0875379dd26438fd294eb0dec12620ea6f60aa52a17a6f1dc4fcfe8791d8fbe4378409416498cfe434eeeb428175f28ea0a649fc45d05a1864c5e624fd177dafc3f90f1f44a8c939fa7590d3a8773045bace3a214b36485d0b379c741acb32a31f42bf435893549e2ad7c89b22699837a6e861be3ef92cd7a9117a6485bc143f87f31b25d626c9307127a0cb752929415669d))
(br 125
(k 8 15 0x4345496e55bf460ab4759662cceb86823d66b74e9d410ab724d6624cb79884996f31093a5f7b2e698c5d26c111e498915baccea25c45d56c140c744b8816096605f50e2ea9cc41bd1fa28714864e4845f1bd412424fa7b044cd1e3f69e06799bf63eb32728da4e2cc37d4e5e1bcb399bad2631c1c53a274eab35bc144e85163b1f14649afc5d92e5f1c898c5c214bb2a65a8911e21d8e4e62f1d04ea0ca38b98f05ab88e8519d685869d44190e5f88324cbe45cb331d1e9da0a943f51d2623f5d649aed42166875281b66275c5c948eb3f07547acd4629443cfca089194831d062eeb4eb24215462ad1223c54cc7479cc4e8eaa352832522448a50b6b751d3a8f5985186fa1c5c3f4e75329e8fa5eb313a102acbf5122825d2046f62cfd2ebd)
(br 139
(br 100
(k 7 10 0x23c8724c49830bcca9a0c3094298a4d4abb11d4a8da5e8871bd8a1c5510ee3cc73369854a9708724e7e126615283989ea8afd30a3dd6484a118a614ba745f88fa5c42afc3ae724e53353c8ec4c9ea72eb42a3c8a3e4b0a733142c9893d3f6ef4313d7cc4c7e87536bacdea3)
(br 82
(k 8 12 0x12f1f17c4090abf1337c885509341c51e17e8551921504a11f2a09c52e284a09c5261e6a1be449a85773d131ac842c85f24e5318ea2428a740da8e90cbf898970be9b12e25d1eab0565da6687798969fa972874106d4b91f4388747cace62fc5f0ee829d64f15350e7a86d0444e627c88f7595c2ee4f4e89d6388f54ccc1dc9e4ccbe18e7ed3c54d5d1f1d499843cd434b8f350d7613d5728741498a325c4290ebb0850719eaa666214718ea4c9a10c43936f312e4387ea546d479cc89a9e17ec725a7eaa66611f5713195d3e3a9330838a4c4750650454c7526c109226cda75aec7a9412f4e250616a33a89323a4daec759339887347aa5126f)
(k 8 12 0x2670501851e852249122be42253125cc18e8973060a5d0c14392e8793328d7e0853a98af92241b51ec118a972288910af922699b0479a5cc2810ba7e95a15b311d70d298c111e2fbac9886760ab48a4c47a8a93888f4ebac87aae66b04ea25689cc485a5689a5c47d31284eac18e8aba8617e673112a1bc5f569454cd9a51493ccceac10a1a7aa699bae0a2fc668cd3aa826f0a12cab0aa4ea61047d16568988fa14cd99a1c2149a53dfa4cc9b2ec8453d458e933083a7bf49fc750a1c49127aaea159a50d3f1524890b3356915f293089214a1a5e42488a31564da2451be43e53f14e4248a5cba22497408a313644d46f90a1a6d1262a5cdebd)))
(br 146
(k 6 9 0xb759a7450dfa56a0460849a5c49b054208160aad8a1744e8eab70913aa4d671d1262cc49bac59d3e524ce3a23a56a4e26f925244897628f925d4224497598a1a2679a5c5092948be4debd)
(br 153
(k 8 13 0xb70c108a917ca4c7c8eb8287533526648f95ea845b8989d43aca48e8912e8e2228451c4ea29efd79be44c63e3069f0549aa43a97a0ee7560827ea9948ea932f5f2a30e65198220a36a3c93126c710e3aa8e723ccbd24c8926224d827542847a24504e24f5829354a944e80de63c1487398a979a3c4790eb3528ad254a10b34a91d50a0c274831ce56274a56383f52a4eca5668f5b81fd82ad13a599d42a66223e75256a16088509e479d5671d3243b89d0df1d3a8fd43827a575914298c75e6a51423cd4a0ba753cd522a5fa66be45499a335f247c7708f2869e15b658fcac50b1d820d6479434f75c152643c7f20abf14a609662cc868f0b38e94a3f4cd7cd8423c47bf5522fd82f327e44881608812dca791353d1e937c88f5290f1fa8f59a155661)
(k 6 10 0x4c4f90daeb0cd7c9d6a926c79a5c6090d7590b0c13acae3a19ac125eeb82847e3643c71a1b35f2931f24b9d63e4eb51b24bd2168297a3ac2166d5d9528321a8ea4c1530d3ba8ceaa5)))))))
(br 134
(br 152
(br 82
(k 7 11 0xb530d410a98b8712a4c3143389fab52789d8d55a94387aa682771525b92709387aa62e5acac8b986ad23695a8646d3b44c50e82935a93f6189da56a8a866f23e2e9b0c313654c5c5b953419e8a92ec721865aa6cb72a4ea3f447aa450e824e5432a2a1abf4d8ba6cc2bf)
(k 8 13 0x1224db0c548a90f25aa6dd64ac7759a4c126a928922b71173ecc3186b7288fd2dc93a87173ecf217e4dd7e8221e95bf4755aa04428ba2a4851d4929f65da385ad44c54089126c54862a5cee5f88dd0536816192b0752d4ee2d656a923695a6d2606f95d04fb30d6f1d09712e4da158645c1bcea5acac8ba569b22f430eb8b9f72749837cacfb1264bb0d6f050911852e184912850e26c4d9fc939363fa5e8e1528f1527ea8c3ccee95a5c37a2e9b40854d04fb11b3f9769393654ad41fe8249d4d5abaca089156848ad5413ba5697498970bf26e866f0a1b9a87253ed6ed505352ec550e8216a62a5ca33b8a124e62c5c3152eb59587f28d7ec9))
(br 120
(k 7 12 0x174b70914db0c2acee30cfe438de26ca19fd6e991864cb245496e3d4929dc3f96b2b498932dcb50a1a4e4f9e8853bb0e0a29b6b1ea3bd044984f4acab27095d067f0b10b50e7e13a536a2599595150c6f2369327889a8661974933b9fc5067e18649a753d27add3230c38ad416e6d1f67a4ac774ea6592971254996e2d4c38292711f0b27a3d53ab74c8c310eb51432d4c242cb79ea6592b3)
(br 144
(br 117
(k 6 9 0x30c61c140de9b2de82d518620c8fa5c8f26c25c734eade82a513a3fa4e2e741628a1d05ea0973f89d5b8bb2b2b1a144b9758b419590507f4291f5d98a3cd632b34330d053699)
(k 8 12 0x2d4c31763093a990995d8c2d50874e9322fd3d51b2427aa63cd134bc619134cd0cee4943f502649aab518ab1a269995847e774126c2d556498c96186f4c9dc12643b256a50c87a3e934ccae9a1865a85abce3a8112b5a89ba0b542dcc5958f35a986c910b3ccacd0cee50dea24e930fe3098a504c94e9cc24cc53baae56999fa5c4e8c709930cd297a767220a1dd33434bc16e9d4ccad2e2552f5d9590e6a13242adaa21c934cad464b0cfb16e85d067e3248596e4d8a30f2711366137d041dd264d9761c438cac43a6c4d9dd2e24e4eb528217e9d419413bb0c5ba4efba6a9425cc312b82a4cb73491f186f3648939fab530d4a21e89d5d4122630d1349e86773d45b8ac992736291f93cad32b3))
(k 8 13 0x22e5f91795a84315765b9395189d9dc47c2d4a30c4f4be378ef3b1ea9d9fc9d9e64ed329cc2c7993d1b49d4cadc3790e277434c8811c4f51dd86c54b91d47c5b848a658b2b59d047e8fe8b87f4c8712043f8e2995a8409fc79a162d4a89fe571d09b1fd026496f3b1465a849cad2f50cfef5a087aa4c7f156498fd494ff3f0fd5ab245590e5b88ecac939dd26d513f858e213d6e15350ed2b1d0456d44fe994885a9d495a64549eb410ba0fa774996e132b52559209e933252b1f6f53aa4566126751572d53695a6426c7f4c8959fd264ad6f410ee3f87f498fb30d6e2ddaa1377125a289fd32910ee4d9ea282a3618619fc9b5b84da543b8ab8f4a1d05377108fd06867f4ca05d729))))
(br 137
(br 124
(k 8 13 0x14d19a56cc430c99a6ca410a6f51926324a526494af51e4bcf42864a25d8615b252433d4c9254841c55b2949856a4cab08e9949eaf5465555d4c55ac30a224de299131a695d10331568bf0cb618ead6a27f0b53b91721e3e2d466a04915f8bd16a92a62773f92b061ca6aa45e3e65262f12425366247c48cc63ab5a881fe521fe4a650ad94a622b64a9117e478de3fa52484a192af6869b27a0de3fb0e8e15ac32d43f91f33498a6a4cab08f99c5c5681fcba93a6ad4a18499fe9a9e87f56b0e624ed3708fa4cde2ac933f8ab24d1f330751f5865083a8fe499756b3108f8b8b3618fa1f43eb0de250cf63aa91424ac5492e64cf6a22ad822aabd5342658e132bd51cc94bcf6422044db0c5352ec99889712137a643faac4d89750af64ac5)
(br 144
(k 8 15 0xc13ac3fa7a2ccafbae5a9911742e5aa508f8583ae2e8f10e8b9329762b24529d6d507f077878b525d1e1e21dd2f4312f2d3acfe5d11e25cfe9309b7583fad52e26cda629bd3211e992749706f265174bb159224c4f25c95c9c5aa2e9b1325a84b96b4f37c2d4b4d1322652e11e50a5c45cb5afcc5363049728e8f0a129a6f4bd3e16304b31321bd929762c74478fe1bc929867f4d9565554a23d6623d0b06f23e2e9b28eac932648dec507761861929fd2e17e37a6c4d98a971fdd6bd)
(k 8 12 0xc90fe23ea22444c97a8f125af9fd2e204c919a9909b5f8febd7589159ca4628509fc144a147c2cc560847aa4479f68fd4453e16585520ff474ac92da6a297152b3053d028f858c30ea9ea4d522569742d6ac1948b547c59c3cbf1862956a9b18eb3a567f0b53b8a35f90f2fd36175471868112e933fd7c47a1e6189764b16631d0af9fe5a1bcb35e9316489296a4ba4cc32f44ad2e24d82991329892e9b0ea5e9861827549aa45a8934c93751cb54785d3246fa7c2e3af1)))
(br 125
(br 130
(k 7 13 0x45d2733485c743f6c22dc5856e71599491265bd85d649cfd18649ab583290fe2748faccc11261fd6eeb3284b8932953b2706f6084997d2f0b13a1bd2e5e9021d6654994afd04f2cd2e166974eade9e28cc10c224d3aa55f84c9fcbd27623c7f428df0b29a5ec9c2f8bf5597a52bf513211663f5125f8142fda9a4ca9a94b78f849bf44badc30afc166a57ea26422e72750e2f31)
(k 8 13 0x4c447d2e24d252ddd624a81608812de6329062b045293a1127599546fd9c8a1c9c608973adeaa927ea182ad22bd1ea814b8bd2044990361495d620582fd948afa2461afe6223a53cbf6184997c4c9925e94a8f2fe8727143475022aca30c328e7ea1a5d7a22447bad921069ca774f50d4afd0c343956286992f52ec590c5c96a4a1824788f45c42ace9f398e8931bc55aa2244bd7acfc2f51d16f4d3f69e1025ebd67e970f59f89d2f4b0c74fda7acc24ec207db4d869e24a817eb065217b3f0bd3267e651925297aa68bd294c99da3a890a6a64bd4b8b7099498b35b94a972f8b4d8442a251e24c8123aa6a64c9112a537d3e430b))
(br 122
(k 8 11 0x1871d12e494b5102c375ca42774f50d4a29f3b4cd435e86b23c0be932f4c9a1a5c47bae53170c51264cace3a1671d0de4cce5921669927e25e9e358b51834f479470bf3f11e2f96f4f59c75e20a39f9ac8f143af91e50448da69e093a6d046b17a649325ad0e7e970b529f413085f0e6b732522b394c2c5290b1d7435181b4de1b533433152e2dcc5598972ccc58e830c9ba1d0415649ccece49460ccd1e1533359c75e24f4c51d69d12b27a4ed0e82a5040a5d8a8dc740de4cd0d2e22f439f96626c629369775af6430f)
(br 146
(k 8 14 0xeb4742d44ad0e52f1f694097b290ab2dcc3afa3e4a57ef90de4985dbcebe2b4bd07524d234d0ba5ec868650c27ea5a1d6af30a0a052ec36282568740ca4a19d63ae52bd0a1c852e518c5619565650e13f79a1c9dc850252d2b50ca1a9e8347526f97ec5c2adfa628933cd3626ca15b8b76a879a6c52d66b71821865b408b35ebf65218295d3c4ebac24e565acb726c4db0e861849d315d74d1d65bb544482de9e4d987430a1d1536f34b966166971467f1e6b714379a6dd6bd90853d6e4dd043cc934d8c327ef325cb35bc75e30f0935096628628769a7a5c1413092293122b7a7acc11eab4091d097598697ed3d26c1948c12cc2d69e9398228c93169a7d0d2e061275274f59d3425e9e53c55966166614bd1c53d66b7a6af44f461a6b56430b)
(br 130
(k 8 13 0x993043f93654a4f410fa49d2d07fa1a4f3d4cbc44389721d8650d274cc844b8fe18697be83abe478a62890cd30cbd7cd0d36282f9262c35487caf4485f260a62c37e9bc4852e6089ed0df249cfd98a04a0a427892b1fa93a269a1c47ec8454bc56624f412823f657291fb21608909364cd524a52d4f454ccdfb4f2663f6971d7c8548b37eccc4d87d2d64e4cca9ad5fb2b98a4c0c29b3f4a91fac19e89b27aa7aa68225d273f47c8c72569a9b9095f0b5959e69b2a62d65727186153b6a26662d656fd98a949087d28649a644cc8656529331e6498f3a08a9296672b98863099aa497309633fcac24e66c77c94148531242509943c53a991214bb0d66b7)
(br 126
(k 7 10 0x2429897a6a89ec85933b2422dca54ec2a4c35bd3662f90b0b0e765866626e631d0652456e6483fb247c94f87a4d6a244811f2930813288148adc48b25872913a3cc9dae3434b8c34cd3b5193b0a3b0ccc4cea23aee32d7c8296e2c9097649264f54af93acbe897112a50c34392ec9b68c99ecee42204408833ad1d7ca4c75b265317)
(k 8 13 0x9ec852d4753106f5198625ca325a83528eb4b499cc453666a5c7526a92c24c53f485e61c49e97b21a1a6c3784cd0f61409923266226e42c5013d4c97b43a787f132c526dd74104b9d7419e8d53244da949598e99a6cee422f53d13d4ccb479cc43cd3628d9290cec5069e126b50b7a7a76c30de5b9269990825d8ac90de61ade634d7c8499e661a6c61926a916653cf330df2b7948a330c11331a6809e7549966a931459adec3330894b839a251e225266293d2cd6e0df3f4dbce3b0f)))))))))
(br 98
(br 124
(br 137
(br 153
(k 7 10 0x132b310e3faac0cd75aa4de47c8e85da6c3cce09927a858e4ac4f142c714d2eaa455b34fe9316a6088ead53224c814d55618f3d1832b18263c65421745aca5171029aaac2e90f37af5528f02e99d520e2a68821ec94a9a9326a532eaa424278d34de3e88148532cd3f8299b43094d7897553499669fd8e9f)
(k 8 13 0x25c4baf43351e233514b866a6cfe990ba3e8c166a4c6984fc958ef10bd1325ed1d1e4f82e8c99e8c95edbc932793d06da697b258f8cd1264c88529e8fc94995ea5dd625c929325aa3c26d327f699172d4bd12e3352617a6f24c398c34747832cf63e464b7cf4fe9907f2f512474cd4082e9fd323ea7d8f210fe4f87f9a87f4bd261365e986499fc24d6a6191d3353230d7a8f0c17da4a9fa383297a9b8fc6c4b926558714f9212428f87f50c93a8c74a6abb29049b1ce61264f4b8a1aecf53203aa4cbb4d07f4c9562ccc703da894f9493d271d5a84d926a909e7f1662634d4a4408e33527a5d870f))
(br 135
(k 8 13 0x13e5092e2ad0a1825d4cc644f95625e3af511d8c8997a84c6825a8d78ba4c3e96a8ba5c8e9632ce32992ecbc5998640942205564f8810feb74c91d1f526132f53591d1874d186448fabd1864291740a6c25e2e3ea7c1fe3251d1faaa3a41d1fa694b29aa3963a0a5691a76979ea64bb211191827509da7d8245cc35489dd049db0d174b9767a0b50a949b06522d6625d7e8a923ec104ad412d4bac32663f2116a16a61a5c13c670ba7f49aa4a227d472dcc331a688fa5d2120e186971ce3f4b0989bd862d4c122ea149aa63a9513118238d048cc5d525b8215271716e498612051f33559191e71f0815494d3d4ff3345c8fa427d4f8a0c7c8fc744ad1faa8f51271fa0c84378735b9825153d90c6532cd)
(br 131
(k 8 13 0x6f2d5a6264fe9308b96a939fa5c1f57a16a5f1bc7f4d88b902bb25d3e1fc3fb4c4f8933faec8e92b2df239ea5d3216e9913d5348dc753293081265335da7c4c89e8a8cfd4f8ea6526265a69727c844989f24cb58d83fa6c264fe13d6a936983f984b505b2e9029f12654525247212ea657648495a469f94b4fd271d1265abf492a2e9d8a5a7f2545e5613f4b91cf43994b5992b49c7d2e8709792a4225ca10ba610a916e4f98667310bb21a68b348c299218b932bb1259f84c9fe42d307721c36a7d762648113f313fcce7a2661464a8b96a5d16a90d35fa28e8facd2346c648c28b9f61267f4c9233cc3991f338fe935aaec2d5262d497978de494b53fb4e3a9507f4cd562ecf3081308533fccd3e4848d9459992169c6532cd)
(k 8 15 0xc34acc45a89b61c842d50250982184c1ac8b52845a9752a17b4709f64cee432509f28495608a14284a90e9f5d95212ac14f5219288fa372111f43a048fa5428aa58629e2150e97c749789790af44cd564cd214742e8eb454cb35f71911e5499a2a46090a53447d31a6a7a5d2329886f27b35529315266a6dd610e2fa049b035e5e5d0decd54a4da604f49a84285214299a9b10252cda66a7d8e0c237a6c484cd3389e28498aa4de9306113d0e4bc63cf48ec84cd37a644094d3252a0fd91881799850e3d519669332466113314d026d90a7d760bda194317b4f7dc853119a978fd90c6415cbb4094b484cd9188e94d75cbd21075a05eacd49ca491931494da24d236387175822c65fa205231024fb2491dbc4faec2f98613e9e4fa4e433d095a594b254cd9f875a4cc390c7d2f17))))
(br 100
(br 75
(k 8 12 0x2541f69e14c73506768b8a7a76534cc848b93213b172d41868217642999ec342e9329c9179889fa3687282958e94f127172169e90ba7a664226517069967255e85d0bb414c88fb4c938bc85d7070b52f642534bd097a265da6c961e276a79f4a6ad4a791b9d93b51d2f89c960e1223cd342d4f64f89537cec5a8b54963e8786bc42d61687a2e06fa0c5cf246c78c8c52e3a8ba364e647074391d06b5ac348c8bd266830f979194e48ba329124e759864e56b513c626f52522862e07f929868b8c345ee3293c91f475232569ea3f170b523ec38d8918bca411727cb39da4661246b3194382168fdc677251234388720676b5246466362333b8fb0c758a6cf5de42c1a6533aee33d8393b3ae3e115598cc5e42fd)
(br 93
(k 7 10 0x9b0fb908fd508794d9bc4860e16a48533074d82652b070eb90becfd509fc0db3f4c5e62d5e205f90a74b37d840a2490a75fa13b78a62b51e65aa6c8ea32a0a4229f2578a7486a3a13c7f4be728ca429983a1c8b9237e891a67072463ebf48da4659bed0e42c4cc3492bc48ca82fb4a81b5df0b07d59a46fd23653e4699c1c5351291a0e2247d59bee429f)
(k 8 13 0x24ddf0d11f1327f0b077c1d2641d6e478ef3d4112914fbec44a42fd0b54989312689a453f0733c6c0e69959913255363c48b93278c85134f84ca3c93112254e69b5a877242788993c6468f06783a4c3092a89a4244c7d78a7d3b0f07dcfc90c8c9e84fa252390c6dfa2d4fb0dac304db0cf74d4c44e9f64c89b5ac8c263273c6462d4db1b86894bf4f51364fbc61e24c26de32313a4c86314d3e48d361e49510a7887a3c4a28749c6c21d3e21d2733839fc0c2774e812f3fadd3b197d849a742665aa689b5e839a66b724d3b2183889a6dea13b3d1362768bc647d9867f4ec85faeb1e615191a1d217e9e2759233ad4242d32284858fd3c646758909dc8ea1e0e9d4990d0def116a87a26f511b45d0e45e42fd1218790e2549113149521a392152e3e7937875c94b5264ff074d9070def110f44dea2668783a6566d3)))
(br 94
(k 8 13 0x4898e4bbec6392e8588124626f5122204910b725d2279a5bf42ac61a5c83a1dfb31091a5d0248d174889183899a45f631c4ec3e7a264f341c1ac48c9d1b4bbee5e2442ce1e63bcc2852efb41e2719030e5f1987848d2e7d0fe4f8d343cce0e16698ccc4bb0e26f10fa504a3b0e1e25ceb040a5d862e2a0a5c7f14b4b9d7474cc3dea2ac9f1bd2513a081a3c6d1f4bb0c18e9b23e9740919aca9a758b2c6647177e833c3c999fc999664dbac5587f4db4c75a1e3acb6a7a7da08d344e4a42d1f8b9410ba8fbad32978389f1cceb119225234fb1c4651322e89ca4d64bd232471744c8ba2729b789f05f9185d9a85f40cfe1646451519a99cc75c4c2e96e1d6419aacc44a32c38fa5df721)
(br 76
(br 144
(br 125
(k 7 11 0x859950724625c7f5ba74a7cb425ceb83c343d6ca22b348387aa5c5d92e3fc1c3fbae1a16eeb10297669742dec2166bb25e970feeb86ca47586520e21ccb232dd3a176639d64bd3c8941d9a0fec122e83d044190e3990a25d826516631d1f13d2e839073fad4bb4d29e97844cca42e9e9712689a682ea5c4b8fe9327d8242c639274bd2f5918eb7598972eca7b1e46246bb46e0f1d)
(k 8 12 0x48d2d11b4bcf4919821cc2dc8d2ecd2762af3da7ca4194b5398732ec608a66ba76972e8bb1265b9cc398711ee4649a5d9b4d0c744843b1e4627239b1c37aed662b2a19cc9f87395a869310fa7a86b3237234bc74246a1a4d2e1eca19634989dac74191a5c91a4e2ec739dace7b0d236097d2e82970febb919d614f4bcec919d6cd1a61952f1d8985d48c91a8675d1c9191b4996125b69a3c761ef50eb868fa4e81269775c3443c6f7acf4ba1769187399d3c5b84f49941284fe3345d4bbae9a0389752e930a0d645d92e3fa4cbb471a62ee1627a938d849c3c6692ed391bbe3b07))
(k 8 12 0x44c7a84b98e3fc4c3fb35f612e5b1fcb583c744ced24886397769244c11830f7988917663accaca5e89a5c9787f25e26c17d848d2e7716a2833f639512461ef33ec282cd79bae1a05d3ad2e1756a66a0448d392eceb8684bb36174121a2762644c4bc2d9a917aca48690d0eb3ab3522608c110f9e95d3cc488fe75bec3aebb0797a748da7a43c914e65f0d1d612f3f18333858eb3061e246609fc971265b89eeb0eb20d6e4bb1df6cda093312e87cbc43d8313040a1d76638b33061ef307f0ff2f3364e4cc59cbccd5d859c9c48e4e99a1c25e9f1312ecd63bee3b19))
(br 142
(br 64
(k 8 13 0xa925c4fd234bc844f92e8b9865ac34494b55d8a096b3f1194fb06164644295226cab13e512859b311564653ec187bcc27e7e9184e6325aa1687273131865a9752e12e25e1eab24289a7c17556b560bd444ccd4f8911fc6689379c3e628c84ba2669c5e4212e176620ba872ae42935ac1c4f84faecc79189093ebb838ab0c78994b49cbb90a7d8224e89a5f1929ea591b4a827ad65e89ca477a5e246b4c2e9e83c852efb1259493f0c14fcce3248d1b4ce621824ad2547d2f2920f31a585aa5cc10bb31ece284b5a5cc425ea2489821574756d3330c652a12e5da7cab12341d3e559944398649d56b522e41df65aa8642fd)
(k 8 13 0xa096b3d19b0b12a66c1c144c1284b50a186a0e9f5d89342d07698a121a89a7d8e4bc5ba544fb1c4f956c112aa909f26cab30682cd12254983190a91c4914996e60ca61ef312f44d2260bd44f8bb8c859aa44f966911134f91b2ec7f49b0652fb1f65a883966ab1122ecf69f8c879cfd0b3ec799f7230b531e167d877a561eb31a687c1e8217663becfd12669a1f075093d0a987bcc878936989f5d8935ac1c5096a284b54abf66245cfb5047da0ea107d9fd26ab10750a7d8269))
(k 8 14 0x4f9174b9561825593d335271730c61c4dea2849b0972ee2e9f27a9699aab8386516b0713e55cb412f3f41d56cd7dc841bcc33ee5a0c187bce7b19087b067a669f61c47d8758c74fc5d9a917a895126a90a98798e2ec87aa5e731093549c416a6998e932dcf643cd331e463ecc359866a4cb775a461a1746088ba9f3d12ecd77c2c4b8975a86f30e5a12e42c5d9af516113e4bbd460c665afb066c3de622e619f65acfcf61fcd32ee4645c6196af513f27ea5cbd397abed2e1f65a986a9125298de9b75c344ba1e9982544ba1ca622c644b9e64a2a42969334d2eab18e2fa9299d235d89350d234ba7e2e1823f93f4baac46d273f98e5d92d21c954ba7df62422572345d1b47d0e97618a794f47d0e2368fa1d86970d32791e3f92e2c622cf61eab5abf50329))))))
(br 93
(br 76
(br 130
(br 119
(k 7 11 0x7f25e5256e7b0927a9485f212a541d022769718e8ca950730d04a10ba13337c659ac1065224972cd2b8e852c9dcced33d267414b63ef10a197c24e56a1b5c95a333b4b87d4a49d13e50d2e895983d9843da74999615b63e9583189f3b0bacd17e8689a68894b4cd6083fa570b4ce0f21)
(k 8 13 0x90885b3430ab63224289252ad1274cd9a56c65f64652146c3346b9747d90cae0e485274346695b191474ce4307b79fc18c7f4364e33449a8e19ac12cceb3798c8699a1855a7f8c86bc646bc1da72f02fc2c3cd03277d88126e0e19475206329f1f22d66ba7721958c13c49dadb21448f1568c10a0a4e8a2c76b96bc44496652c244b53b449639596383c8616204529f26f27cb694ac72424860e24df27f4d94130424cb329683090934e961266b5cacbb2193840a42a52cc174611ae9d93e42971e2909fda64cd27424839f2612821fd5a8128466b043099a4ec86331f))
(br 132
(br 158
(k 8 12 0x1df1d34c93a3e34cef83d04698f31ed299f88bbd4698d7448f6efa681f5df1f13f8ec2d666f27e4652e474b09ec51a5dde26690bcc25de71d83a04789513c521778ef1e68d9df219489723e8dbc42e8d72cec257e4242d1b78bbe3a3bc3bd1fafa5cb309e2f9de3fc1e82931217788c93c34c4f3792eef8e8102a313cde4bbbe82a510ea694a47cef598d327c7f83859c7cf507f69c1c1fd2a274d6efb08d31bc9f218870d33fc1c2d4ef1fe8269a5cbac922e0fed383831e5e4d8569022edac933fd0e3ef9)
(br 102
(k 7 12 0x3fc848ebc44bd049da5e949291de7b0a278a269a3c43bd124f29b6d147411ee7e3eca189ba0c7df26f155449292252e484a8c760e1215063f557ca043d67e49dde09e8717c6f4487f4848cb1d2e26697bec569371f7ca4c484be28cde53d1f4658e1d47d0eb194f828d44f115a4d87f7ad043fb4cba5448f9eb4334df323)
(br 144
(k 7 11 0x4d9d71f41c25e162d4fefb112ef08941eca7d03fa26be28751978b327c4f18c2792f0ba792f83895194a8db41fcba3ed25df1d09b41cc227691a1430a9477a6c174f39fa6e91c1ea226e530d01ad92618ca1627c2949e973884ba9493325de9d)
(k 8 13 0x4cca2a6cd31de42c3e5027890d30c7d0e2053e2671d47c92a5250529869438ea048ea52931d6c92868585d2b6a269c8cfe9523e94aa23bc3fc7c85a0923495e242c1bec2ef0fba8a8224b1f78933525de5d8e90745d2320e8cc7d298687dc2c2263a94bbcfa0f143c7c38a7cef4ea8c8387f34e4a2c31d8c83aa4c7f29b1d778652242f9f2ad15a7f23b19282224ada6bbc4b8ad3fb4e3e2830d0c9a19a620456a4cc977d865247d250f91deb3b087f838b38c83ed0738ad459994698fe951e8fb194d32ec7425ce225dde9d0c74185d4b90e1a68124d2324a69a825d3fab6a32f))))
(br 134
(br 120
(k 7 11 0xef4bc95a430b13f95856c7e8641d3647d1b778cd107acc6c4fd9b1f02ec1cc266a772185d044dd4746dde3be5e464a5ace3e1ea959365d087368fa3a9bc2f90e3f8611752e939fc741fd2f47e8646c3d8fe90cedde1749520e3aa8e16c905f23e2567e4fd1fa2a1e1612a43cfe3208fcb4da871d53619a504a0d0d1930d948c9d44d8accfe168ccf410f450cd63ceede1ae9521c28a82cd9fd44ff23)
(k 8 12 0x2ae759849391975ca49ea5339077c9c9ece632a11f627eef8e89f1f73f24eefac919334ef3ee53510f30fef5a189fbcd074d8972cd3f48c51b261612f3367e6127f512761d4eb66ce6320fe96cf497a369cc647aa772977d048c8fe2d68fa7e4fc9f83c2c48d073ae831906f9f93e9b799274643da7c50d07a09fdea49c48cff07286938a6861acc1e7f0b4a5f60c67f1414d9bc4ee9a7b141b1a4e9da327aa5c378a33cd434ba949394d9da327aacc0ff3f8589f79c1ddf21))
(br 131
(k 8 13 0x14112bb196f91891c7d36544b307f91b5da6f90fa6b89f1ae4d9fe462da9ed04c98fbc428450b4df24cd2312647e469b10e10e6bcf52f334fed378c947793d3f87f3242793e3f9dea30fecd9c89fa4c48e5a50a6c2a2d7978fed37cc742833d8f93d4f91d4f447c9b324fe6d275461ae7d967510da4e95b3306d2b5f75910264a5a4cdf2194a52146d599af3d4387dc748b93f2366c644993f48d0b1a68590b8fc6c1e73f2f86bb4c9e0be7126c632164f8fa050e2752d0f38f9673d03e93e3e4fcbe29ea29af1f1267997ce30b23e0fa59a1cd71e72f47c9ed329e2fbbd2e1023e97c79ab291a1c6693b190beef26d3e2144a90b1d2460f4a1408a142b34759ae8f91f408eb6489b919b40e6ca9ea3a7d1d642875d44b248d363e54d504d38f974ff21)
(br 133
(k 8 13 0x4bc7ca792a5854f5199afb0a8d64c994bbc12e5992d4f5924f4cd91ca68225aa333582f51e64b53f7da7a0fb284ef36c74ad11f2cddf3d4a8fb0b32863aef518398be3eca149850bbcfb37cfc4986d1d4dec1017e835331d3f7dc8d9b1929aa09de8fa3253c4b92b3f19aa127ea7acc59d461bc5f59bd4639662cd4666bbc9e96660a463367f1f8ebc453c9ed063e19a4f460b350233449c5f9fcf52f1f7986f24e9f063919fc9699a2474f8ea0493a3e464cd49cb0a325f9f9195b491c74194be50d34535431cb369e977d89d0979fb349d8c12ce824ee533d0b364ab22ccd752cb44ecd74b82fa9e9eccca7a761bdaf575994f4ad491673d9fc743d8fe12e890b5ac9fcba2146d0fe449744d9129eb34de1bc7b5282e99a6f25c7f0fed749d35df21)
(k 7 14 0x12106d4ee431f35c4953e21d2d4863e9b24ad30e247c99b5d0e0da519c43ce3e6ba1e7a10e1d4e26f6684f91f4b889379b437b3643192422429f9384f92f217787f1513695a87077ccd1f8e9234ea8c4b8eb3f85b438874e84ba04932946f27e7c94a870deb3968c112e438ff2707f77cce3b2f11fb594a24d2313ec94ec8418cfe25c8718e7f9185f12a7f2664763e4f4986d2248e9847537b3632fb))))))
(br 100
(br 132
(br 78
(k 6 10 0x10e9797e4648cccc2fe32eba098425d0e47d4329aef3d8278ef5fa4c9f1368c9fa8713e31849d35de7b30c845fa840eb1f4da164cddef1)
(k 8 13 0x909468508f9868249c9b34cef98a42a50fe778820ea7f1ecd328a5410e4db09422d50228459a1cbf1f65b5df212ca10efba8a52a3428508a23ed03514a52b1d136788519d4939a677a56530d087a894216b210fb47ea25aa8d020d643c843fa8c518610f75152942bf42bf44f897a849f13efbb089090e94a7cca27d0d12e52bbcee4ce0e3bc7e861998ef3f4eb94a7c9aaca30a857e7d0288e26f21cfa09e510ba815a8eb0f25f90e8510a814d87ea04751663e4eb2ce828551859a62ef216f12670720eeb4f82cc92f107b2e91f495e24112e7c89b75a043a8a32e9452a1a65110e3d84726e8225c876998443897166999e6873d84bd0e4f6991b45c1df338ba375b46425dd72fa09c54a2549a9d62fde67d0c625e2e7992a1bd4645cf31d6635fa143f9d5433d))
(br 125
(k 8 12 0x11990a84930ea49894c650aa32661f4c23f54a10b193f477c853a23a7121a1d6634ec648ba5244bf546bf13f31851226c63f5d6434fd1fa1465f98e3b5f0da4ad34869d5427f11d071204898ecd436c6422502fd519271661c4db19242fd5292120e30c6446e42fd4ea1c3e93a4493126b191263fc744c48ec8512484fa63af87f23a98a4289a687d0c21b6a2812724749ca3a9a9b6a29886724e6390a262e53c9097c8bbac408b317ceb90994599d7419492729690a52a898c46512a32cd0e9f)
(br 134
(k 7 10 0xd342c8597ef327627e72ef1ea25c6d29475778a126de66f1424e82fd0790a744867e9b79869a75e3251461279ece54227c97294a3097779b68234c9b0daef98c5c83821c9738bd44992e4abbe820eb3d98883936f313b9ebbe421de9d1d5e2b5)
(br 131
(k 7 11 0x24c2ce32872749d90e9f17ea1146599421339d936954f8a32cca13a88fa6c9f284509213ae3e9d30c940c32da0a4220440d0434e9f2109b438eb4852e4f9863e4ec799a73d13f339889527c39926bf50c5c968f1928939087ea047b2767f13609d93d46817ea1e3e25c255a67ea1d66135519fc2f8fe9b12ad32422563aef98ad45f91b989fa2463fa669f495e24954f12e4fc5c9a8817ea1c77bce427d)
(k 8 11 0x23a10a61285319e93d4752d4863e9b34c4288fa165a514a32c3338e88727c8536c649288fc9502495f20897cc96424848128c2fc8fa1cc2a510e5fa745fa84518a15f8bf4ec963225c99a7c529234cd3e4cc3e5274b8fa1c9488ca053e544a10dea58f93ae7a818fa8c7c8a513a4f4f552986a224d42bf1d629497778d314a7c8d34bcec79a66eb8f823ea59dbe44ce3eeb8cc862efd1e22828cbbcf511f8ebc52a45d253c48d9174b9e2f55192753ca7acc8ba9f1f276f104f67e978fbcc4b8f31274f4ccb59f84bcec4a4df4f59bbe430b)))))
(br 82
(br 132
(br 160
(k 8 12 0x3d43a87a9d52642bbcad1de8cc74839ea184718ca74a690786891926bf23a86a6c82ab4c24348c9a7071464aa1a9b3a843984a926c83a3220c935f9c53b1f0ad8f9192b5f6254ad1469083b9852b4d779eb0b23228717287277a92145c41a0f1f48e1b510792490a242999d625d464d06f4dab5021d43bec2491a61dc97255de5d2894d2326988fa4d52075b1a4e9377ccc4991b47d3657c7577b1c5491f4dbacc249d1b20e77c5c50c77cce2e8dd6c45dd71908da4e63a4c977791775cbce33d)
(k 8 15 0x15511d8cd848c9df210efa69fb3111990c2c102b59090d8e8fd25f1d8cd444ec8cbce0e52c77d4d438b882bf4ef8d8509177ec1c309312cc8321ce2409431914d484a149bbe6648616086d45318b8a38daa4416364f62efd21a7e8fd11750cf60a4ce3b1920a2433f50d3b46c28527338ebbc28e3a909ea1431d8cc2f064f1fa778f917ea90972fe0a393087916b2f11db0c644397e23abf8c8f3713e4e22fc428e33d1faf9508fd1fa4666a2d0ad3f667171fa869359e9198ebcc4ce3e3f53377c15027b082bf45d4185acbd0529f214982060b1f4d818481a8a3e9ec848f9053091b08177c5c82c7e7afd4b8485ea2ce334f26259a3286cbd0ed3))
(br 124
(k 8 12 0x21e3221da613ef321dfa47e0a242f323287044aa63f0537ccc1a71d838bf098a4289b6c7dfab508fc1482c755227c5f9e643d948e95a898cbec35e0e4b5ea1fa90d0c37b5e324b496ab6620a18ccbc6f27e66262ad286466671d24699a5f2d2668ca4296bf63e35d2f1e699a7c79afc2154210e50d2f1f2fe424508fc64e24d8715088ccfd215f8bf285fa13da6610f535d524ad364ccf355c4cce290d0e3250cd70f71f4adfa1fad7699be7b17)
(br 144
(k 8 13 0x12396c1c77a168389d23e6f2168f9860b410be9d9421bc873ce321e6ef8587d07d3c89f50bce0e1fb1f1124e931429faef0d3449bc47dfa698b8cc52727dde8c9860b331ae29aef3ce1a3ccef8584bd1f2fece22471206a248d3334cbe871364b81c47e40d150ef3839071264e912ef14d77c2c2629377ccc09a89a68d77ec7e0ab50d6a193750d332766bcf5de13337b5e3253cb69699ea333b09f1be66eb8f844d0d5529b3113b19286999332c2d39dc7e0a4cc464f54c4439af6d999419e9246b8bf3091f4c4d75ad4448ea299a7aa1839072764093b82c7c79957a193b35e66ef85c5c4653e16afd1fb1943810f535f93efd112ef8289d3f4bf4643f60e4d57e8c8e477a33418f89f0c2449bc4bbcc4f8de2f9ae93c1447e0a2325f40a1e16fb)
(br 140
(k 8 12 0x3bc5190f0b414254a3778a1798f321e0e25479afc27eb25fa1c12644afde6256599850e6f7e860a6250cf43be62892164e860c749d0f6fd4f91f4c50e6182ccc5f9de23b39798ad304f3266ef1df3d8585fd5c79d14a311f5193d4bde6eb039afc87989426bcce0e0c351284a8cf49d86129e5fd0c37b5ea3597e87eced4347d0b1392b682474ad98875609433382c5c4e94551d3f3a8c110e450759685f0ea9f21e67831c89325c79a0a5f1bcbf081b0a1687ab893c5c86a1c20a5fcce3a17e85869d421c92428bf38a7682fb)
(k 7 11 0x1d5465fbec85bd442df69ec1445cfb28c46ddeb58395124efb1464da0e22f515f81d4e31b2d4a683ad052d38c5e7aef869230919850e41e76475433323e50bec5453b518895f88fb5d0eb57e87dc9c3bd6a3bdf699c74a19a69384ee9aef99c5c34d127d8fb34e5a2d64e0baa9256ef11230bf4d399c7e0b31)))))
(br 106
(br 79
(k 8 11 0x55c8ba32eb2a28cc844a642998254794da330d75c248b89526c8492a89262bf2421c52120612658f9292424ac2475a47178cbf416698ccc40c5e3223281267318fc1491a6690840c8533298fd1fb3107f193082061af32cd2316691c7c7ecce1226290bf4fb0726a17d251d6320758ca06c223289232952461963a0dabf8ca06a22335911283a329507ea3a5144a32a30fa40912204eb050713e8a30e26d40919232fd44afe6217e712c2839fc17d02a91d624e99a0499a4e958ec6682fb)
(br 73
(k 8 12 0x1f70d10e59c644a875d565309043967197d8b3838b33ae1241c8cbae0b411fa3ed073cc69a3293c155a5490d464fd59cc4839fa2a497acdf64fc43c7c21d5b2f33456afe12710fb3ce1a7e899c75271f69996b1f828ad4945195afb8c85f3f4eb0fe750897d8b54ce0e870be3acb59797ef313349d2f8ca62504a9cc63f0584a044a61210a4a90294c24b57e8758bf83a6c3892ab379847e129996a811860b21)
(k 8 11 0x47c849fcbf1e65060a20a611c61214327c84715aa5c518fd41d3648461ac8a8897a0c243cd2e415661e69b83c843f5661fab334d2e0c7353f5462d537312e8fd2cc98a6c799a634c9fc2d669737a1c848fb20a29c24fe047ce33d90bcd2e4348cc7c47c8bc652e54ca1c5e6275c14869178c88923290a633b0ca1956b518fbf44ba4647dd618d2342e7e45c2fc873acfe3254431cfc43c5e62fb5185fbcc4397f1721a485fa829bc92845e1a6fa88871d66f8fc253681)))
(br 79
(br 124
(k 8 12 0x11f01fa619ec163e1d44a8cd47e0a618c821d056099b1920a43bf60f3312121e36266750b38c8877e9860f251259193b46d234ccb32860e20448d36548cd093a1a673d3f9d449a464d8817ea563f0908fa62f31533312a5f513432e84c5e699a24de083bf4c29512a449b6460a23da54465d6285367549879a1d210fd26cda6f1339d9365340c5c50c49a8f1b20b338e838a4a60a0424d82a99688e9198f9fd2a1023f90f351124088143c64dafb)
(br 130
(k 8 11 0x2043063e75127779612fe3e2971f4860e7d24e50d371262e903277788129a205317ea86938fc24ac84d6773123ec11d69da054623298d644dcd68649ceb49c5c60a2e534b33043a90253444b34bb31939212624c5833d1523d89360afe3e1d49d23a6693b391d698bf4204c26686f15737c74cd3ab063228531119988938f98490a627d83ccc498d220e7f2e8fd40875afd0724e3297f292c21fe4298a24fa4d4498fa43d053a142b341c8cbac8fa0e4666645dd6584a6d064f3125a2a5191fca08ff278eb04eafb)
(br 142
(k 8 13 0x11912af514da0850d3642ef0faf11693d64260a6226295509318cbf498942242f38b88fa7a51504a10cb213ec1c263293e8c124a2fcc479c85191951248c484ca42e825d43bec46dde505e678830d447a9df41284c10faf185919236308fb31838779c4838b377d04a123e46646f18483fd04c1032a24e24cd095844ad048dcc4a253d82a31319aa4e54d2c24f238c8a11c48798899c652760afdf6751178691f1f451a5e1228e0e41c8722e929071079dcc5253ea8c45c98ca4a648cc2957e931304a7a4f23242931191947ea167d43a8df60b6953342d93141e42388957e99ca90c13bcfd464725490d0d536611fa1fb31464724f4e21bc534d9b5e681)
(k 7 10 0x494ef0db19242298fb070da4b642fb03cd519292545e7a6d9093d41e62fd092ccd071de83cf4fa154ef41d9b091ea2752d13b197d94b1f47aa7424e833d1de1adeacd84893cc47d8fba4c8c3ee9220bae1a182ef1d63bcfa3bd9b0911996bec426ea5d5d70d1574a9254c51999bf50329))))
(br 124
(br 143
(k 7 12 0x713aa8c51aa45196a12b513f84acce323045a8caa3255531d10e5f90a2fc7d94d849fd2a5a934a18b59a8952d53605ac269a829fc475554c65e45e7a4c60a6f549744492a50d193283fc25174db3453ceb7d9338b88b8c6711331fe0a8184821d053fa056aad082cc53d1744f4e240916121465f9c438a14de11795a54c24c52112b21cfe1fcc2950bf4152134a8421e96297318294f90a056afd)
(k 8 14 0x213231f67ac6c1d4879196799c1c33632958ad254cd15a9099a484cd2fc264621e0e3362f4f15a1d59a1eb1b2424cd5a4cd9afb8481d5460c34d4a9fc51a424f16a878391916ad30ad439194c4fb669be2f3f1f68b844bed252b53d41427c1e6a23a56bec4c4fba8c1cfe285a6254599d4cd2b6320ff0705d8e95a3fbec84899c5cded754cbc2d6620ba7e9852a1fd022132316a3ac1d17286fb5196323646d23849f67f568fd1fa3acf542bf))
(br 130
(k 8 13 0x2168d8eb93890d1cb3cce0e10b84c648d84f6632b5ac1c49d8275a0efbaf9fc90a7a3ec55938569bc84a665f0a12ccde758c8909af071aead2d5a643460963989d66f548eb41c90becff2f0fb4491726693bee6245c93bed8222f1b1372b2333383afc16b2102f9ae8990d0e1616a9096384bccfb97a2e2629b16b6335e5616721465074c4509128382d56f8bd3450c866273166838a141e6363998a112e2671950d6c3094290d340faa12b8b317ea199cc64eef23693941286663ec59d065225c4b966510b0d34a2a1141ada061220424e8934d34a5ac66bc1e42475612cd07112ad96335d662665ad160e5d089ada0ead7896f256a9c9c248fd5085d2f8ea84d8c4da4e12a3ea85fa69d2c42a9a7e95a2b42faa4b32ecce622a4ad0a998a322a4ad37ccc9093398c5c8c9198e9193f66293bed831f)
(br 142
(k 8 13 0x11f4bbcc8c8b58fbc4789462859a1434d2249729eb390bbc8c942608b5988f54c4ef90bf46094235c8dcc4a18b9213e91b2a285a2e79c856b070225df0b12e77d464246e6210a4ad449d8c877c6d19242652424a9465fd0652fb033a8c195465098c4bca6122168392ea38b92131de628c29a547d7e8971fc6b87d43a8ca97d90743431952585073f97efb2c22e9079090d98bbca191fa5892c7e5241e4221e62fd5aa045a8b5438fb6692f266859a68731c9e1f72f3343ed82a33791f4248fc2cf520e3d582fb3f8f1117988a160bec98a33075f90b18e54943090718490978a2486cc44aacc519093f8b55fc1dde75)
(k 8 13 0x77a32f315a2d4398a32849e7d90c1c668ad8cbec2d66228498a0eb590bf45188ba8c872fd5a07f5ac85fa26698bbc5f95afb66850ddf170fa50bce7b090cd778f323eeb868bf0bf5ac3447e7a86bac3ea1a2fd5a28d9aef848a79d68ccb45fc3413d0e13d7e3fab5f60ef29d444397c5194f47d0f25043cc4fe13c874945f8fad5fa0714ec646692d2753d335eb0b1de7da4a7a9412d6623e8fb494f53bd3a23eeb3be7a262ef3d59b0916a1fc7aa4ebf918b5598ef9886f256939fd1f75c34eb29)))))))))
(br 133
(br 63
(br 120
(br 76
(k 8 11 0x2dc5a96e64a5c1767a8cb049ea4e89c8c46d27a990fa189b1ac87136cd918b748e120baab2de665f27a25a86cfd0709b6688dc350f23a091319a89cb489c369a22469a26972670782ab425c9f44c4d8e62df4d89dac34d134bd64ba21d133791947d6e26c95136cd23286a3e8723aa6c4e46c710e66889caca2214899d49d09ecd254f64acf54648d8cd21e7e93c3482a325684f9ec7c3ba3f134b8954f52123f053d5138391911f9e99b0513d8991f9584ad9c8f7a8758cc758293)
(k 7 12 0x3067a7d1525088527ca1308fb330c117526b519a226a11df092d4f63345199b4d2dc89a7c2887d4fa1e4644cab27d412d5827520e0858fa5cc123669c1cde13e893bcc10fb079989344c9e9131f8487512e4cd138384acf582935ac144b93d91a0e27c83a847d9991f4649e9ea8ccd44fe3eb70f56694589c8e12bd13e37a6611f4bcf6122556a42491bd50d41d46c9))
(br 132
(k 8 14 0x4db357a64bbc8cbec93bd426689a7ed61d490af4d59a9431f73323ed35b9134f4cd3d4ef3549924e8fc15263ec7aa3e9311d6687390d0c3be42232fb3d59b339f9ec6a97a0a34d47490c15323549937848b54bd9a91b20a66d0cd31521959aa327a668a9335473f40a24af94344ede699673bc51d0eae3bc20aa6bbe424d54d92d0e1e1751d4d4bd3251927a206cef5051af66a49849cf592ef8d84ca9a7324c4f89377c3c5b992464ad4f5271b15a9e88182b4e3e13e832c6931058fd4c49c4e4e4853d17a7327a931925ea8c066a66d329a1bd428d7a4c93d24d92ef0a6c84a6b353223e8cb35aafb9fa5c5685ea8e4a14d475328909fa659b191259494119b4d4c95128daaad7d84b952a344caab3489a444b9465540eb3f4cbed4366d05eb23)
(br 125
(k 8 11 0x3346394666c748ea4f05039a773951b24b18998996f48cb090556b0666244c11830529a60c4e4e14761099488f70d07b25d2a51bd67f2908141466a5a996388e9328299ac141e66354c91326a85d12a99252853561a4ec8756d642e8ea185aacd9fc649988132646608991933f0999fa5c4087d4cb06c21332320ac1132275933f8c8559a48e93555a04918a36683ed863a50d3f49c2ed64aac8e9a9913e51b251214d07d4b99b594c9933f10566cce0f21)
(br 90
(k 7 10 0x971462652ef509dbd54623af50eb0560ce40a34ba064a0a392a058208fa4e829723ec182849646992469fa04518a34bb25eb2910225c4bc7daa2249da5d9243c608934b8974d9131f12f0d828d52469919247cc74ca24c113f4385d5593d35d32192739da5dde24c4cede731052049950ce41dcef8d8519271d9fa5e0f21)
(br 146
(k 6 9 0x264bd1328f113ab88925ede20453186bf290974a89751b2413e519b49513e519d63a232a09b4cd4cb0490a3a0de27c6ba5ca651a06524857a17a50a8c83c8592fd)
(k 8 14 0x1264e547190cdb184bd8d2647547210c18c89d22423e87d8e56973050723f2790c1428c933249e9462ab3f43d9a998c89ca1c951524ba8c879264fd32cd8e87d2044ed2ec918283873a1a46499461372324cb1a8d9a99908305471d0cd9fca44b89751b24ac9239684a6cf2d69895182a323286b367e4661e13735b364e997a847c87b5d274996e04293a99a6cae4213b398ca5c90826e1a50a3e55dae9f1af538d96747c4996ed769c1c8ca0e46507b184aa0dae47cd7499194f4cd4cb060b4120e04fc74ad13ecd8cb0450c1e0a4f460c149191e0d530932cd5084cb05af191264f94635d3b4c8305074090782a7cd5163519269966c85de11d9d8ea9f0cd4fca441d46c90ad498c12526f182c74f9844667e838954f4a327e59e46cda091960a65eb33))))))
(br 78
(br 120
(k 8 12 0x11e4fcb3398b323da71d1de5b93e83c1428c75498a321e59a0e99a4e0a1a68f27ca7a5d927d2321ce7a5193d44c24e1e51c7e0a23c9f96673246a32363d513466ae47cf54f51987a5d7a4f51364c244b90725e0a25d92b50b3399a60fa9f20e919dd464349ea9aa8a8225c8fac97469877c850f4ba4c4b99a1dd0790adcd246d2734d0f1a649d0f4bb346991f4ae1f0523a8fa463ba8eb62473d1332ea465bd945b9266688f6984399b3f43d2e2cd2351c763299)
(br 144
(br 75
(k 8 12 0x10753cb511341d271729efb0e2286fb5b877464b496b2b23695c1d270505b92330d0e122dc9fd0df60e6390831cdf7358baf4a0877ad50512b779078bd6441df741a2879ad4fb1f68fa0eaaa7b1734905504b53edae42438bec8298632a5083c5cd245dde424b541c8b87b5aa133f79b241c4878f68b9a519b493d4aca2ac29ec7e7e4fe0e47c4f923334b7a7c9c278932fcfdf647ca28d324daf2b11f95c350719a5b9859dc660a48cb324c4996e649cc4ede6598b73984f499a4aca0b1912691b5dde99)
(k 8 12 0x12319a93bcc4c8ef9f893132b78388f13243bbd4a23c932dc4360aa508f23eb782acc799f73f938b72f4994fc23ddea5132b3879cc264a577882a32a547847d4b0513f48d3252bbd0e3ed1353d251f73b3353ea30b312735e1e414be933b93f4387b1e682932935b8a7905abce44360b2747b4c779f62dc8fa1a93126b38290945cfb1098f9f67b2327dcfd235e8fb1ec3b93e3dcfc335df232768990593acd324ed131f6778f43b8fb938fb47e73451f645cfb4290530c654ac7))
(br 132
(k 7 12 0x1234744bb2442a8c52825d6aa529a990ef8e99261a88adbd6822f4c950cf413f57518992f4a56389f31c529c4a14bc4c63a4625c91984a15e8a0a5c1c52e932dc27deb234cb349386391f87a5d260f6972cd6e49c4bd151952827ccb1d2ab2718e59c6449cb724e8da4d2e21e63add661851952c7e82097464a29311959add4305)
(k 8 12 0x11322651a8451a1b4112a2cc9748e261ea77cccc76685e932a311e4f8994bc4c4b9327dc14e225c9fc34b732463946fb19a5992e49d3f5b8a391bd48fa1e5989921f5b18e87acd6f05a088790f59a7e7349c7a8f55e9234cb3523291074994a48851c1c24e1e97508b348c9f8953361e4fc77ace671d2b2b096112f598ba82a5226c926705308778ef19252ce51e4fa8c8293f5e882d054ac77d863a370544c49b34899a644d8e87877a8c47c4c8eb34e3510cda8863c14cd9c8a33346394666ce4e24f49998f05246cd30d046394689863c8d0766a453319))))
(br 68
(br 120
(k 8 11 0x559cc44d3ec723e7796a47cef3ea8c518ab28e665a9a41f66a4cd092e89728d3e44c93a3ab52268fc25270512644e4633423cc1b5c4e5a0de6d174cd908a327a9721e6f10f49e7a96d1c93a1228e269382843a8c77b1ca1a7e9712e3bd8e6f12e51873166c725cde2269718e1f53ea31cd1c51c4dbbd8e1c43346db28e52e43d1f2c64393663bbd47231de23eb528ec73987d4b8ef47d46938ea644b8b52667a28c51cce5a0734cad45a9329711f4ca8e3ac9)
(br 144
(br 75
(k 8 14 0x20e1273d50ddf173ecb516a96917669fa21c51c5cf31f6ab1a67d334b59a8d71f4b53ee3a8107d408a1c5d093ecba24f1f3bc5f14377a570f335262048b91f849f65d1c53f051de96965668919b4cd0da66bee9a27e47a1eb529efb22e32a5a5253d5abbe3a214654b45d27641e2e7d04f8f9de4fb360a992766996a9291f41e2e45c9ea3a997793b24a8bcf492bf5e6c90fb9f87dcfd0f5982dbecf34f847aada623ca1c244fe3e47c5d36bd)
(k 7 12 0x3cd3ecd0a58f8992951e2acc923aa699a99295de14b1f17c6494a8f93829499a6ad4cd879cc1ccd723d4a0e6a55986bc3c93a3d56d305abbe3a4f89f5e837acc28e779bd66852d5320fb3bce63d1e48f9deb525a5ec654ac71091f5de47c52bbd0e638a54788723c9da7cef29e14a64d3c3f502529931f9d93e722640fa41686ef4c9dc529928f42843bbd0510782a7c7d89f82a659aa3))
(br 96
(k 6 9 0x152102fb2665a2acc725c8fa8d6b1d12e1f64cd85470515a12e51a063a46d338283ed8e4bc7533190975aa32265de25c8993ec71338ea8df627a49546817e84bad4fb4ce0b29)
(br 168
(k 8 11 0x1a71323a7ea8c45d33778c77da4a0814ba54193497da4aa37e8cd2a44f966610a364c944b89763947171023f592b512e2f58e4fd46fb7aca44b94643e9e43cd328c79b1e2e1eb0f928d3166c716677a8c51aa4cd9989fa8c8e866c75325eb1df7190fd948978e88fa643998e4bc741cca925d03359e8529334d12e4658ebd89877c747db54a52643991d5491d16afd4ba05461a616eae9713e2052ec71323bc4b90efb40a8d9b09)
(k 8 12 0x51a2e1dea3998a37dca4475f618f2d4ce2634d1b82851bec415269966c643a9aa3545199a99b5866a64d510f4b93951c15264f51d4151952c2421ea924a87a5c6991d4152eb512e5ab1c829f616a7dce5eaa39490f0da87a5c3992ec71aa569059ca4a4c8ad2b32d7da8e3244c4e52f050a94e63aa324a496aacd84869887c259aa91093eeae23b096384f613058788ba4a415f72911f9e93b4f4fb82c25fa9701f64afd3ee5215a454949913f9695afb8c9251fb291195487d4b99b1d09e4b93966c1612a3b0a041f72d326c2324bd2665eb35ea1f664a8dfa47494a6a7db34c90fb66af6321aaa31350f34d5ec4e1291)))))
(br 58
(br 81
(k 8 12 0x4789fcb5253786f1028f9cbd40aa5490a710c97aa4567290a51de4fc1e2e2cc66a7d323bca11df230efa8a82a514153dde4ce0ab3141599510e7418690550c1cde2728f038a3d662a53e48ddf3319b3f7dc642867a6686aa14a92327ab36462143894264ce4a9599194f41df61153198e9390efa0aa67a711ea8e8a9215399ea054b0918e2832d25aa0c75ea33477a273d828c71327d8999ec165223c9f9bc11f574fe3b3913d37aa4379172663e7db3632c121a8c8ef27d0f9e8c913e4da64da10eef27ca091f829926f8384993cc727c5ac144f91d1df3d3d51937a6582f1)
(k 8 13 0xa09e260a55533d14a60c1455936232c14fb349e9413c59a50466bc60e08f82d054a1ea9313252a3d82142c12cc60a94b720a5f16626cb32956a13d5aa4ca560a3e4e0b33d4f154cf4529670508489b265e2b79fb361e7321221e2f91eab16a878daa11178ca967a668cd19ab72ac48acc529328f7a852d84528b52570f59d060a2842f91eab16e47a65e2d323a26a8ea7e2613e77cf60a27c66a0a932dd230c241532b31324fb065223e94a474d17b1316624f61a6c143d88fce440942adc9d4a28261285673d036bd4ef47d360daf54fb361224c8fa465aa6c998f584a7c1ed231234790544d26c19e8499ec4a99b2386a65e2c7))
(br 81
(k 8 13 0x9ca6b090ef8e9aa82c84f12821de42a511347e0ac10a59081bc9f52c84f124943070773d4cd84891bbc96c1d1f78842ccd2d25a99ab6323ecef1dd19294c10a5389424a89712e733ec1e423048721241e4278d9c89a1a8c86f83a84273053552e60b349b650fd4b982839192d4951e283a146088745d2e5aa063a11737c1c1fa8ea162e9764877204876a8c1077a3e878488994c899be2e71528669bc3350d9fa5c41e3ef119a96a1a2948ca5d078ebbd335110f788a923e1bd43392668f9924cbc60e4154122e2c671a0c343c50a1dd326b282909e27d21e1f4829963ea14b877a3f091335111f848a938d0453c8777c854a3d44cbc48fa728cc1447de34160cf453d135499a53cef23ed304f6128ebbcfa264e21de871cd0264d0466a2e7d8cd7a91f53dfa914b9053ed8329)
(br 105
(k 7 11 0xad434f50a99e95b1f0fd3c67a2b61a8c866a65eb3f0cd8e992a690e214912a6521224299af54cc8c3d4fda78ad45d193d67e1aa1f533211e2cd15b058fa5c3c52a3c67a82878a4437ad44fd4f1bc4f3ea5e43070a8899a1cc319ac8358e351232a15067a0e230d060a27a7910595a3229e6f839cc9f827c1e9e414998fa5e42a5)
(br 99
(k 8 13 0x28473090cac306828bcf4fa9716660a143353e919093cd174a4465428f9df1d4b9828110a2848790250ad52e25c7893d50ad499a156616a50cac5acf51960c1416a4bca67a4fe1a21e978e89511947d2f211196090f47d2f3d16660a3f137884bcf43d9335989ea1d2f1d778b30711f53d464658f92b77a5c47c8f95a3223e7ac182850894cac77cf4fa3ba5d9a9920a7a91f3d5130e25091fa0cf6120e642d446144d0514260a833d8c82d61a95a32f3414a690a27e95a1d2e3cc9916350e8284a674d39bbe42a5)
(br 75
(k 8 15 0x242fb1fa66bd4414fd486c22ce7a568b5334a6c8490c16571f1297ea26668fb29a6094af34a64221b213f60a9f08bc84cd14183c153e2649093d84bf4a28fd8496b058f89945c476425059a9124243ad5df1b1225a9fa3c48ba12fd2a250ad67a294a12dc2d5de3cd4a6487d4c9aca79de244812654f49ea25b88124484bf517252992f974938998d8ab21a83bcca08be5b94299b193c298de184be16a810de2f89e9909ea51c91f53d074adfa1cc4f142408f4294d52589e6177a1e423c43d652910fb409096a89ea568c93c774cc859b3f1178ca82788a584929465093c4d627a9924e8c93d8fbcc4f4ab09e99b18a1cf49ea524cd369e265aeef908d5474284858e9aa3c4d5475333d081265df2966896a7b4329e569639ec7c309417896394cae0b0f)
(k 7 10 0x265053bc414955a9055493d4a59b0f07d909521e2951dc875a881354992dd9b3f1222426f5ac1ca094243c27a864254443e7a82d0552a5095c7d0e3789e9eab514afd47866c648f8df070b547bd636c1)))))))))
(br 78
(br 148
(br 144
(k 8 15 0x3296a22eef3d4fd3ed2e3bd66931f6b71f66191f2d4fb2e8fb24c4bb0c4996e5a975664341956efb75c149a96e47ceb82861c7dfa1fac3425ea2cc5f93eeb25c939fb230f62cd2eb77daf479a0a415de1fc699df0f1ea77c3434cef599d705a3827cfc2fa1e3ecf53f9a62128289f4346d2b77a5c939deb3065939a6eb4983ed8e3ed0d4b87abec7ac24ff430971fdf623c9f13e972127f7ac9cd321aef919273ac7aa56971e70f16675877cf4f54bc2429e711f6561dc65598fb435d7055ba648f91316e69c35e6434b0933a6893132f34bc25de25d1f43425d1f12f0d849fdfa24e7f1ec778fe890fe5b87f7ebadf6c9)
(br 72
(k 8 12 0x10d3ec435e6425ea7dcfc8997e4348ca1abf1f67ac4e4e66c8c799ea3d61231d277dacc7a8f52ba93c65f61cc5bd2e12eb061c65fa3d45b9e6123ac8916697bd4bf0e693c65f6bd04f4990f28c1eb27a3927135991309f43c7f89c9c7ab364646447c3c5bc24a321e23323479194f8513fc4c7ab35d6990d311e4d96f0f7991928d1b0e62fcff277d87317f2752dfa17e3989f5764efb12f3ed1339c2413ebf8cbf5d6c9)
(br 160
(k 8 11 0x5bc944bd1f1add630c97a6567190d32dd8e1333b16f1d8789975c348ba46f52c25fa7a4bcc716f0f0b79e932eb8691749cb70eba187f93c8deb092362dd2e17f19998b7638b708f8ccbc324b747afdd628c84a4e7f232eb0eb3f8b38cd1c518a95fc8c4cd273f98e4bcbf75adca212e22ef5465d72f1194991991a8c75afce2fb1f6184fb4f8f334c87a4eb33ad320fe879443f98e879c487833c3cc738acc8689f8ca1e4ad1923299288fb0a9184bf194350f38bad2611f23687caed2991849391b49cfe63a1e511f68f9a693a6642527212939458e0ef3b27679c7c619332b87acc8c9f68683fbec6192baaa7a869c421f2b3e8fe99288fb0ba4289f1dd331930bad6f05)
(k 8 13 0x5ed1c93079c5d8e5ac34227574b98f09166464b54b85ec8cb763bec48cbf5e992fd01dd371379c3c7aa1a2332f07b4f91f132fdf62fc932dc5fb261217abf7ebac264c38c9ea465f6848f53f44cc249197afb5188c9195ebed095f87a84f91e3fa6475af5f747132266120474f91e3fa64bd7dc8c49d333adf6848971fd3293899093ed13212b321e13e4787b4b8ff137d90f4246b10f4b9d71328d2643c3ae5f095ba647e91b31ca33adf6bd1323ed3e0ba9f1f661adc95a127d9869323693a1e43d2630d1956c7f5ba652e4e45b9274b0996396b271862de130f59889a1e992d4c34245b92627cca3d97afb75c16c271))))
(br 143
(br 120
(k 8 12 0x49492ad42dde648cb727ceb0f11991c245ba4234d2183850cfe9196f3b8683fa4d2313d3599ab7848999fc4f67e9728c95a330d1432e87f3be460ff3d27b194996f0f8ea644648cc1d32504a0cf41ec971fe7e83966b72332384af49fa6a8e9272dc9b92895936b512e5fc9495a661a1333f9472516e69d3e0e4f4bf17e7f1699e936972661fca39da5f0716e17a974dc8e12c910928299126b5093a0c3c4c8994d4932de361267d2829ea661f694b9092d48794724e4e779a65ba65661267d2d45ba660f05)
(br 144
(br 100
(k 7 11 0xfd3bcd313b7e9e69716a61832d0d338490f7989722e5a986691fdfa46df74d04da5d0f79861a76a30c39d9fc4262e34c418f6c39da5dfa232a317e4d6327f7dcfd070319fa8f27cc21a46323c5e8c3319fd0a3f64e1e645da7071e66193b8bbf52eeb)
(k 8 12 0x232fb212958972d6938cbac5ac938c9a65bc1c77a8e3bcfb1a707498fb41d6f4d16e778fbaa96d0d64d9a4f23cc9b09325cd2fd10e44839ced3695bbc4991ed35a8fd3ec26e2e691f7190977d9fa83ad66a4649b1330720e264878cbee82a509930de6425170d23ca32c37e9191fa8ca948d8eb49d864bcd44baddf64d44cd1c45da658c69bade69783af4aa90f17a27a8cc7428699fb4f0fb3b398779fa69a252b0933bc33ade1e63a144c96e73598c32d5090499f5a74f0b74d5863ecec958b734e9e34cb79da652e24cb71434d58624e4d9ed26691de939a64242fc9ec329e93986aa24ec386a9434d2744886a4e565ac38a4cb732a669a0d324d6a8b9f64cd1499d3e0f05))
(br 132
(k 8 15 0x12728cc70f62cd265bbbc27897a08b312e639eca118e4b96741093d869a5fa3243d699e945261c4a121e999440f73d2889f31e829710f31d3328acd6f0509f41c9ea5ceb544e2488eba0856a0e329c4910ca3ee3283c744b9670524e8c8971fdf6839d74149856a0e7f19b199184bcbca0b3431e822334159c156e990a6946a221e99aa44f4feeba081fd7e8c933515c41d6a926eda8cd06460739797e9120e5f8bf414a2a112e2ce0b415baf447463c144f8c320d2e4f23243c4fa5cc7829ece21d6732a41cd1eb70bf4788f2fd52415072fd6e31ceb4d9841457e4bca32333d085a6afdd615263a6c524838d8a999a4ebf4660a71a0a9425c5f8bf7e85f98d36eb3089346c24e5e18d7e7f0da126319fc8783a8c49a26970f64987f2fcc6eb5082fdd66121e7589f4b17e89c9d22c9)
(k 7 14 0x34e830d0872fca350bf43f63a3f5074bcbf64a0a4fca527ec90c975c1cfd267058b887bcc64a3afd1419389587127a9637056184ed4187bcd07061a0c153224ca51d68ea64938438eb28cc747d054a28c7f0c6eb648c728c9f9cd7abf1de3fa3675cbc49863c8c31bad1d4c8c712363a5ca35eb3420f41999351264b94b458d94514b4193c15f719))))
(br 120
(k 8 14 0x1331d16e48e321edde1fc93166b71193fc8d322dc7f13d44cfe7b2cc0519c9fdeb235e8ef64c24a68b792a323bc59c657a07b5bc9592264c30f69327c1dcf6b70ea5e87f4cbd43fc4c0f6b724cc32667f1919a0933587b479af4d15b3dd867aef24a5e92324cb70e31328d32b38ec3c69a4234c77ace9a4d4a12428cacd7a494779a67d64c1c4ac4993e47cf64e27c9593e7f8989927c524ba9abbd122731d0939e93f2711e4f9a7135989ac6d2144e0f05)
(br 144
(k 8 14 0xa52f43fa644643fb24bd16e8996f8ca65d60519d7418c893c8cfe997a9715345a8b30fe39926b51969a9907ba6b25df091194c97a2647f17eb70ff1327621cf3b68f36493f3ac75b25322dd7b19359191658c96e9913e5baf6360bfa6a32a5093a6a641ee9a1fc738cb25defb1ea35c349aeb50c3195292b0fef53ec8b88591c657a3ecef0858d9a43bcfb9fa463edd67f139184859191775c6592fd1a635e2e79a8e10ea31cdde13e77c5cf36493516651bf4b734c7f5e8498e6b70cd97ade7f29aef4cc1c599d62de9e13e711fd120b749eaaa55f88492b93a927b0438a342afeaaa509327e4eb37784c8737dacc264b73983fdbd0a16e4f974a50fe4793e999389966bae321cd630933f97e4fbac4f96e49d3e0f05)
(br 132
(k 8 12 0x12f0937796e991f6295df1d1f67788cb0c44cef47ad54a4f51d4c818f2f336331d2f41ac8f879d6c930d4459a9649d4b44d1d4c94b232bf26aef12344e4e7f0739797eb75e85f9cc8396e77d2c91c9d92911f68c9197796e2de0a1ed230fe1ad053dadd7a10e21d7efd17e3acd6b72322fdf65345fce60e7f20eef64a845b9053f8c9b083fa655a48c4996e54a4ea55f91b83897a942f6467f7a8eb1323ecb32f6da4e4a99a8eb9ecbc839d622e43984515283f944a15eafc264bd91b34aa9662a48575c163341)
(k 8 13 0x2860efd0ac9854a11eaca82a5166c3047a94b3a0a6423cc2758c32f49959c4dea0c2a52f493847a1cbf30942c97e8bd264d70c25ea860e50c2fcc26b132618c730a3c5f9434f8991c44f4ea668799dcc75b9851eeb41c83acc18e5bbacc2a1828bd264289325e8eb64d444f9662cd321cccd5e839bbc93a7c3fa7e8393d92911663ae0a4d463c8cb75e87f0e63acd6bf3bd92a106ba4e7e4fd9a4fc75ace5e2cd0713eeb8283f90e6b1cc4f94aa30e6935fd05f719))))))
(br 143
(br 73
(br 130
(br 105
(k 7 9 0x994a44b94b0916a184998c844d6e12810adb4871528711869a4ce0f4107d3352e1845a99a89a694b1aea7a5e0f2127a4495a2b484a26b6264568fa4f5334583bc45051715293ad65628c9e95aa79f5092ce2fad6963f48bc1c1761f4d2de6731)
(br 99
(k 7 12 0x14d304a5cc4534c14c8288d3315ad8c2d44bc26c71b26b13061938f93f9de184cd8cccc32931939192d49ec26364a40e74f49d3253d275ac848b96352d273f56b31958f91f2a6c845fcc44667ac1999543e4fa779fa4249e99b338ca8c5f8f93067a1829944ec2f1)
(br 81
(k 7 11 0xad1e27ccf478a428944c5053e109a6cf4ad182989e28941d524f47cca5317ed2c464a541c26632c1a28f98994d13e97294f984c6c388779d662909310eb19186b1cf5f20a2d4dfb3113f4f8391727d8227c391e2650fd0a2ef9887cbf4ef1decd908ef7893d1333)
(br 75
(k 8 12 0x2632b464ad0f1ad8ad98856c269a7f19a1332b2269b212626195b7d94384bf43c656568485319597d12b524e4f477ad6c62633511256aa62630c534f9b09841868278ab4574ad09f637ccf484935788ef90a268653cc32422d66278a53630991822ead6c63b1ae534c1d0529a29ce570f141878c31948990884c3c2665644c84948b59892b909564e2130f112b554929505312570f20e264c395c856e53d2d16195c749ec245850260ca444a0e4a493ad47c9ae60b0e57211292d4af9f25bb0e57317ed2c668890fe650fe7e96b531d945484a915a7f3f49e27b0924f414f85a941484c161d1478c9e571b)
(k 8 13 0x2a4d726c78a9e3e4c23e456bc583332862b5131e2a0d0d530909b959de59ad47c9333ed09548f9484f15ac6c484a952a0e2dab5335f219b192a4fd609211fa54c7ecad6b311425fa66908a57e8bf4ad6ac19389b1fa3e5315352b4d8959134d77ad44f69a224255fb2b9894f4f52b7c92b83aa61e7324e99a4216b2b0c32c2a695fb1ad6570f19a3f5523f4b78bf4d9e8fd174cd8c97e5345f56cce6258d1b1e2153a6aa66333839130a9336c72b26a84c6c4f51d15b1329b31548ad66ccdf20b5b19872b16a569523c6271b13226278cacad5ac9c46498cf4ada98a12b4939e29512a2e8c261aa6560c33d4fccd827f)))))
(br 124
(br 102
(k 7 10 0x75a64266428d875266671327a4645b9f6521f4a09bc99a7b4d3a826341549bc7d7993d26c9eadd194cc3c5189b63899758a946667170ca5f95a264652fcad15b433f83fab56e1fd3629a512525469a650651869a38d055309)
(br 126
(k 8 14 0x32d448915a32ca44b51d8b86bc5d121aead1965245c28983291421ccc260d352a14a730ad226da2b52254529329313049ea331c8e8c135e5a1347d2b6624753195a5d0f4b1177581466675d355263875c5d092561834f4c509a5a1d2e4c4839f5170a28bb0c288cb0951cf4424e64751b1cc45ce6245874b519170e67d0e6b5212989858ebf18e2848ba9463a6618e36b5398c712232a8d0a2d48da124269a874a41953375c5e9614f95a1d173cd2f21)
(br 86
(k 6 10 0x4a553131525aa530f22644d0f94889bc5324d4a898278ccd0e7f0fe1fd52eb094a04fe8ca9621c489bd0a7887153484ca437c5d52a3051a7ce2264873f96e28d5297)
(k 8 13 0x41d432dc3ecc34284f21d3d2ca52c8533190fe30d46a90a94fd460caa946495a7a8c9fe6627a2a4cb130656196a4ca8c5b8fe1d55295878428cb1963c748c8753f8650755361e2674d75a555243ceb2952e267174258e45c464ea43a2f333c487843cccfb3f852a1d2e5ac1e5a14d4a90f3315235861aa52b0f22e84b1e3a4d0998787dc6499839198b9214243f96b3110fa7921898892fc63a6e134309b4296b35212b721e83935899332d6624c612a9a689717e8388b8a9a5d84ca8ca8c328b0995463c479a9aa94ac3c5b8f14da32c78e830e32eb1fc8ba124cb1c30e6a212bf22e8498665a1917264c38ca8c5b94a971418498632844ca3330c3135b7ccca30f133a0c269a0caa0c26520caa314d99bae2ea99e9741e2c71e2a35f884afcfe133839fd2910f4852ef39a8266429731d6e7d))))
(br 126
(k 8 13 0xb516b3d065284fa41d6b2110f3ce624f6121a73d5b4f390898afc5acf469c866aa5112848878c8b09514942d5136140c243190f31a58c11fc98a2e28a8c50982c75fc747d96a48e12484a5c750e485e6d512e2254621d1d45e1210aa35f8b51d684a8a3c94b13c8143a5c2d50250a8e7a21cf31a653d2e75c5e42c916a9898250cc30ca3c909146c30beb5b18ad194e218249512a316a9743d2c43925228a33e8a325d860bf6321d6b3d27e2d58226c6575c850227a8c9213ea5c25eb69ea42b5112464893ad0aa36486494b43ccb09122fb0892fcc2484bf48ad5ab29)
(br 132
(k 8 13 0x3bc63a2e7b22e4f4a2d31510e230c8483a44ba0c2972d413ea291568512859a9907f3aa9a34e2e09797bc61a3ac3a8cad31a72345cfac90fe5192e534ad758eb29a7526646d50fa4bcbf868d33acbf5699a1369917e7d1d64d97e83c34cdb28a68a325d0ead132cd1aa3ad330da8898c1c34e0e7d0eb83c34cd3a8990a949d4b330994b94b1b10e28cea237074cbc454a5e153338c8b525ca31664d9468564bae7b4119a4fe7a2d5121022953f388cb3d19aada7f192a256d4db0a266625d270a93bd463fccdf62460e2549451275146464894f444d0dde2329e913434ba65e31d146669274fe7a4495a224ad0ca6695aaa8979ea66361f51d12ead7d82be759eaa4868c91d67ad30958689544d214353d2ea6dd729)
(k 8 14 0x15295136cd09b58d9a89ca499933191412d67a224fa354a0a659b2127a66a4212e7d648892322245ab06c22dc9b929d450e264a89b66bcc3bd12112954da324fcef12ec705d4bacc7793e7a998ebc44d95a2831b8c8ad0399eca54d95a8cc3c8c84bb268a66a42d327a335361294ca829b90a32eb7984dd14928bf5a8bf2564da33233a8a325c638fe4bcad1926d331d0fa3a89b928a34c92b26d6ac978c34464954861e1e4952c7216982674145e7a4cc59cb65f1907d648d36a825daa529bc7d798c912ea58b86f05da08951769a7f0ba34c9e974cc85d612a90b4c4b946485a74525a5a8fac978c1c839072dd2e4c6669384096f070912245bc1d334d08525e6a3bd4a2dd332d132cd9082cdd72f4842fce228d0ead077a8e671d18275a3a1d49912e87132eb6ab3632fb)))))
(br 130
(br 105
(k 6 9 0x9798a044852e45d36bd2d28c881848a3da52d7887f0fa66a769790a6426c4be7a8f848b51366f266102fd5352f5aa3e6223ca349e42a5)
(k 8 12 0x991316698224298b35022a4cd3c66a9f1829a90212b5acc54a1864fcd45e93e30532619744ccc24c96a813fc9c5290e2951e424b54d852ad4ce26454b0c60a7cff1b14a3bcc114aa93785992139a945e8599e73152aa51e264b530d362667f132c129a79852c2506a94fc3c4849f242c39a8f14c498bf44c987212e931262fd484b54084093efb102992d4c38d85aa649f30c2d4fdb0a045a9fac116a2cdfb31077a656661c8696098a7a8184af45988184a7c3c521388f129b219387377a649589b2a4de2625d2f66ac387a5c3bd861def10877793d323ec78a4299a393345cfb30e6a13d4b0fd3bc4f8cea9998a93be97310850b5265664fd2eda2647ead47d27c854a1f64cca41149999c643349ed2ec3090f94edfa07db6a659b212765b4fd3be96276a9bf4ef99cc502a3))
(br 124
(br 84
(k 6 11 0x9b10f79a3c7e91975afc3a8718ba8c8ea9a3ad0f0b63fcce7a5687da128cbad7e4243ccb7336685d15afb1f5469f0fe25d2a5f8319fd46c3027e67558988f0fe75a7c97668c325298bad7ebd)
(br 77
(k 6 11 0x5aa945faf44653e648c95e86d3f56a464b5639844789963a140f32ed0d2d29717618466425d0c2875ea5c639924cbc4378bd848b6aa32d3c4918bd37c6532cd)
(k 8 12 0x27c325f65a986a30cd7d8976188f05e985229f2121024f27d3261a8c4f92109ea3334a89e296ab53261a5e867115a0ba614f99a2944f4cd30a7c174bd9090e66a658e27cc319a90a649e8995699a714b82965a8e95a66bec33642242973c4cd3886531a64429174bb0d47190255d6614f843966a55a82cc875aa949f638b516a2d50e544758ebb6a77218ba941ae7d27a7d4628c9d9d7212969d90943d4b5989528d21a1951919e69f242bd4bbf46189730d5a12da8a5c89bc48984ac7513a8ad5321fab502db65a8a049e9908531b0d4628c8998e419849e84cd0e424f6461335109990d0e263eca1c254697276918872433b99a26f112d486d691840a43438494326b61151b5a6b4d99b353e7f)))
(br 126
(k 8 14 0xa31f495194989315192713b519e69790cd428c97989822542a5613ea8d031d04ad863a8c83ecb5afa76a331c5acd434ca23ee5a0d33d5ad36621a434ad42d5af3590a943ae2e5a88e945292728184851d463225440a8c5487d519447dcb4849f7190812950e5f8a907f21c639da0546b598b54246971e65225c7998894a329118f51136548a50c32363cc57e212c734c63a7ca51094d9669790af44b82d6a2979e89f5f83190e9d90227681a8922fb2a24f48ba773940ad5464cc8ba8c45d2ed349c3f89b698fb2d5462d4519a7174bcec17a7f9aa76948a5a76a30d3a5a76978bbae42c9)
(br 132
(k 7 11 0x28cc30a2d50a928af4a6951146f18ea649487f28677a5ca6b4d32464eb6a887bbceb0d39092948df57a6f0cd9487f3acd3286f14c84a5d69f265aa3ac914c57b232ca19a7f2d48ca8c4eec298a4aeb6a8698ca75cf4549465aab4cd07f4d92e54af65223250ddf5112e639195195b77d863a810d30511e58f655e83c96a1a651cf4a2efa685a98e51bbe3aa5)
(k 8 12 0x44c9533430d533113261c64495929484bb0cb59a8c92944bb0cb5a6c843e891cf47d2b69f87f26e47434c92524251cd44f936586765187f28d331d64bc487869af421e75bcd3669b2413f3375cd6422cc9f192610a53544b946c975c5c4b5d6908979e99a8ea66322764d89b0fa9728e6a69b25e3072625ed2e3bd8e99a4e4d49924e77a943f87f51b245364e31af6420ea9a8eb4c94a6acb44ca6a102a36aab414abf9ca4e152a32fe671d08db1d7e26ac725e42bd17a4cb3632fb))))))
(br 125
(k 8 13 0x13e77a447782249f275f848c9cfd6096a3047ec6d52731522f88c97e13d5a9123aa97c8bf2b5822049f1f28993c3989e89ad442b041827c95b13389137aaa6662d4a916a415525f152435199f8ad4f9ec8c91348505b0b064e7f1de2f72f11d3f69f21414be5b884a1a8ccbc849fa86c867e17c4164e5693e710b58eaa410d27a452197adc23b4f8bbf69615230d6f2f29a569fb3f29249e3a9f2ce475227ea42ef8da5c152f93049713e2e1529f152ef13e66224970eb313e4c109ec38d856aa497109a8a322b552f915a8cb06823bc37a141f2654f8dea913e77a5c549fa59cbf3be3610eef3e666232869d4f99f93d22a314f8487116e3fa44ca1c4978fe917a8b732489accfa53c5b92782d844c87589bd4a7a7e2ce5f19969274e5198689522ea348410b19999498dc15faeb)
(br 126
(k 8 12 0x2fc3060b4f13382bbc0bf8cccc6484bbbe0b092d4be232eb5bc9ca78a7d2cbf928bf28c4b946479672512e51b0e3230cb5494758bfab8ef9395c3ae7e93a0e1b23186152c342440ad5ea2a50977931424c35b85fb0df2304f908f7a88f43a04b08a348b242d66260afe4b1b12e9098228719286f52970d1de8c9ea28c973ae1b51086a5d0e9097c27d8e21a874b89f23d47254089096a9724aa364821c9560a7a5fc945fc65f31705acc61a4c4c1262409826b9e8b30f9989448109ec14a8bc99325464a79de4652269cc491c344c4f930666d7518305af2b14f998c1d3d5f95cc60b0f)
(br 130
(k 8 15 0x2b43da567d0b3879d63bd46c30f93acad89c240fa99424b54b889c3c3fc25f20992d47d336c3134650d75a048da566b887c3435e1f2bb48d30214c2cd8dc65f223277a4ec70ef3c952214a938c3d6646487c35d74119a2cdde4ac95acceb86c84146ad18ecd8491d07f568612a47f66c4e66424b72b50d0a998666226a19fe12cd9388516a5d2b453d3319b0923ab52e90a6a83fad4511855b632662b4854d8ad548ad6992b4cdde4512e54acc216126183aaa4858e94b4acc3868899de95a5ca33e884a5ca313330e56a9569c61f310a92642a61e518fe56b0c2bf3d2b64e15a8ecc4feb589861c9c4295a66ccc4c8c356830ccc9966c6e32c1)
(br 124
(k 8 12 0x668cd7a8ad92c8c5f93550e7e978ad335eb1b061bd5463acc74d9334aceb19af55482eaa498b342d4c248a3b256992f0a35497f1d11d5198e75cf451ab469899639d650d2f99b36331712a0bad36695a254cd95835e3b2f085305e73d15b999ae4cc991222eb3330cc4d7b1b36330f16a335d66390f264c34245687ad559b333f82feae32a8c4fa5c63a6c909096391d8d8f52b4145ea32b36667fa19330913e99a5107f1f4ad489943f8fa56ad66a1c443cae99d548484f8de3fb3435ccead999448d85d335d64761e5345699b55999949788f1de660ff3356a3ab55490f0fe1fd524cd4f1675d87c744c83faa66635e1ead21e47a9e8b854984c10ee4f8a937a44989ea7f99b363313)
(br 132
(k 8 12 0x668e70f21e93a5cc729e878ad97b4c9798e0e6a926e1e4bda70d09987854c3d2e2658f130a93a8759e8489334d16e7d928989d47d26a1d6bf3d8995b1523b9374b0759ec5c4dc8c4dc4e1aeb0c21ac974884bd043189e914c8811d4a09323ad025d9e814743919d6811d693a6463966919d675868971233f94634c7f5aa055a2644367e12f2128c7f91a059af50d397a4e4f4cd8782b5a7171323a99a64c9e862434d286892cd3199866a7a9727a2aa8166cc636ef)
(k 8 12 0x87c5c34e4f2323a2544ce62cd485de262d39282ecc4b330422e5d256621ac9529e5d59c7460a62ad8c85496e77cfc8b8de9096ad316a3a96344d32c712a66a9639869c8d362a51916ad3b1a270f1171332b9f8992a4d32269b4661eeb86bcc8d946638a9335273d9271c4a924a7f09948da52e9192731d664f45a932264eb2d08f40932cd75891264eb27e75cac909a6519d72322691a4eb514675b0c2a49f8a9a5a452e518976394d75c5e1af5)))))))))))))
(br 96
(br 98
(br 85
(br 102
(k 8 11 0x4cca77c9f626676a1c42932a79fc6c88849c65f64ac9f8987ca349910c26622f383889bcc47632fb939fc4fc839fce622ef942c908fefb49890c6c445ea27df34b89a5c5390e4b89728a992791d1e715444a98c7133f825c64834cc889da4ad4f3d5199ac4d1ef72328991908d8cc44469023e94f2978854c45ea4747ac452979849c5c44d1e4b913499f43e92624d0aa77c849c6449c4c89bdc12719a08817c87f88bd4839117abcd330f)
(k 8 13 0x22456512fd222f72368bbe453d2f7990b3cc47ccdef192961fe370705ab1de62228f7b8b51024cc1ac93a7b1d431d1ee99a6a06563cce228d1ee12f3fad5176386713ec71fe66ad7c84f8ff070a7cd48947bdc99842a6a8f7b89f8dbe5da31c2cd2e266f96397c7c840be440831d3df33544442bb5ee8f11b2227cbdea63e47bbce563ecf93dcc6639fc4863a3c65224c4792f357cc3cfb1315a12e5f21ca617c73539131530f3e89ca32891eea9272a096a690c7504b59c8873dc979eefb29e32818e82052e892a4a727244ad41fd263dd1e164a94b9f6221f653a1440ad421e99a06263c91b4cd0ead27a43c7f4990f26713479f5f225c279fc6904f3f9cc93a1e7b85f0fe39c764225c978fe73536225d0971fcf7256a1a970fa083fa4df2889f532f5))
(br 79
(k 8 15 0x27a0b6bb83bcc2ede67ec648f31c6389994f1178899a37073c5da10278856bc4ff330a74cc9abb55b1b26645b1df3131194aa423ee4e43cc7232fb20eed89a448e93222491be4990f348c63ccd1b7c8c7448a740933594388ebe40cb3d2ea66422233321e8f0889947f99a1e811f69995a4751126443be54f1b3c4889174cdf2c789bd4246f9445291528120e14ef989bc666222fd23a94bee361212ea6a889071b1113c48143ccc2371d0ada5ca5f63c4a6a7a652b5f3134587dc4c812468da26f14bb5c2ee527688113976c6e0e139839792533188a05e62a4992820caa988a05ea48c87c7c459db131e6898a945cdc44ef243ec281099bd51387a3c568657a9338382a4ca8b898a71528b266331b7c91108b40be47691f46c42c4df2a71ea4663e11676c8cf38392911b1985aede2cd)
(br 76
(br 89
(k 7 12 0x121464799ef1110b2969fc1cfb1224668af739842ddaf74788cbdc466168763c74878730e6f74391f0fa7d91f76ca52e11f76bdd1e4747b91124df2870f743e423ee5212f3d24df27d63c4c8884b911879ee7d47bd44be3a21c43926c723c43895be51eed89849a3e1e4b451cdf1d3b60eeb)
(br 83
(k 8 14 0x14d7b92122687be5ae1f6a2c85d60e61ce832107f88d35ea5d083d753d7c8f788887be5ae127073e5d627b213e5117a9f4879d6205ee10f19226971ee8f0fb41cf73ad421ef3f1d65d8c9ce8a3ccbb05146502f71e689bacb18799fe669f88fc4dd60f43d6225128495a7e75c65ee739b875a271926675bec5d9d687bce5210b18ca250d64898e631d1d11083cfca1399134ba4e371d0f74884fe0f1b3dce607d7cc6c3e93788840a1642f7898fb41c3e4b2256f91f72927c4dd6ed1137c835c4c6303c95dd6938d90705d1668b3f0ed8590b3d5197d851cc74583aec2a6fb41cff3308fbe62683bac8a8a99bd598c8f54648fcce224443a8bb19a2bdc49893278fb3d65e24d1115327bb63f1b399130c32b0f246d0f3aceb191da88bdc88bd51ecd)
(k 8 11 0x7f09546e3ad711142cde41cfe8db344783dd063b8f50def747c75d62225d08f4ac75ae444889fc43df2889ea3e5290f5a28ff1189a5c7b8d727b137c9ea8f3e839a5487a367705915506445293ea5c3ae3e1e6261d6558c911465ee465117aa3d9aa91d63ecf98983e50743c743f887c74f963c4c0e7078e8ed475f2eb0732ebd52624e63bb41231189bdc22276bdcc7898ed11395c75d6f90e640bd51e222ed1f67b90743c748f98e0b2ed48c4c399217db5c47890a231b2ebd52eb5)))
(br 73
(br 84
(k 7 12 0x791fa7c87c9fa8122e878718987f7d90f52dfb2921e27a44e9b0f45bc4ba1fb1123af94ab5c3f65211994943132563a23a4a67b0f2568f91d9e9eb1727a4765f1907317d4e23a94becfe45d1f137cbac43d1394917103117a91b7d88ba048f21ebcca4899f63ae3f1b04545cf23ac65f2cd)
(k 8 12 0x35c8d9e2cd08dbb62623c1cd0f1b1fa7cb1e3a46c8f31ced11d4798ef9758fb083a243e942f943c74949da788439f5f3131f2f54bad4899d61197cbad1e25cf5788112fd3e50f1d1f3133ac7c9133abd58eb31074388cbe507898f96691127ef97a87a8cd8fc6c205221f2813c5ea6bc3d16226810ed3e6263e5ea3e59b1b1ae8999af12266b90f2459b294b87346c9c93d47632811fa4d5535653983bb4465021dc9fc65f6236a59e5fb2903ca3c819c91b1ea8123d0a4648fc4ce6236510e647a159af975a9c3fa1e43dae11387be59a10e21df2f51da21df2eb1110ff297692921df313097a529a944497cb36361ae2227c93deb2f05f4590f338eb278ff1307cbacbb288f53f5114e489ca4f95aa1c0ce517cb350221e971fc889da52df2871022250ef511307f99a1e2226687c4c3fa1df2d71137cb35e2ad))
(k 7 10 0x399237cc74949e2d720e3c4c74488f1f5f3130f96b8789bc4ec633ce0e7f66a844ad1e4a47bc7444d16f9438949f26f23dd64a47cb1c63a529112b7c8794ac8994929488c73c52f1f231cf144c7d0f134bacc31cf2439ee464f9758976b8fb25288bccf918eb31f27da3621e7d0be8fa1e8b788fb2b24d529454faf963a5e26ad)))))
(br 122
(br 123
(br 100
(k 8 13 0x264951114652a5e898c5c4a8fe5fc64eaa30fd1f62212a758ca9c4a8872fd4a1fcbf11d455194a9bd46217150d6988fb114654e22aa310b8aa32a732cdc53a3a9c90f9887e97aa30bd35a627da9e328107f1c4474fe952d443cdea5498fd21e7eaa4b54b90f21e6f12e4f4752f5528a9fd4613345d26a522ea35f83f4d63f5353ec44359f71906d10f619f66a8ccc54f1b115a6829553318b849c7f88d34da14a5395317444fa1256721e89a1614b53cf4618bd8454a1631a2f1b8e842e73151528b8a32a4de4c9570e66d22a8753c657a45d1d22e294b59394f2a66621e6f110a74386f29d7a2a72b4ce2f197ea3c2d444a9ca9a6853947351863eaa4a8c4c539464989e912a73e84c8fabd478bd21e2fa65670b8e8939b44a87f18d131d10b539527d88885a9c85a8c8e88f5eaa62af1)
(br 136
(k 8 13 0x2a4ad18eb508ca9cb58d8ad2d5e2639744655a539522d489a9cc62b4b51128ca9d0e04756c6466aa62e810de5f9661e48906f4a9131953853c6cf1549d424d5a4a8439fc5398d1210ead10e8ba8c22ead8c9faa74081f62e8154b0c1fcb53c94946522244a930c498feb522a7d34830e32ad1528c919bc9342c8a7186ad8cd450229cb51353fb0c43e6a7d0c6478fd8787d3f9a430e1e3f975122fc8c8b323d12a71f4eaab0f210e61153379d63223c4798f3926e639e455a2e31ea223c873086f11ea73ac648e1158da4c830618df1b98a5430a3c7d54a94b39664dcb328693d34ba2328f112b3059964898588f93d34da49c8ec2ca4aa4fa46423c7f2caac4651e3eaa59a99)
(br 94
(k 7 11 0x1351fc8f12547c2c85c54244a534893a3c97454f222b274c8ab07325dfa6f31c2731353cd51321139408538fa8f548b31f53225c3e91ea92b23ea662af106f528a192f7d966792867d94e814b83992ea32acb3488a72cc35967154c84bd645596653cd512564a515321d0252a9c992a61cd4a18c7354917519bd1f19)
(k 8 13 0x668faa911949ab43e919569fa2247d2b5133f586a708f448892fca6224fd232ad5384bc3d8611e879e2893eaac2a50229c28aa4b58d98e112a72d453aa5e21531b1461f552f111953939465461f5528161939123192244b926a910a2a4fa3c51221491224ba2a4852d47d1e289499a444a725488f031d0b51268ea44bee328155c7424f157890f4550b08f66c668216685d04b50b32255647c642329347843cda930be87975662b24e5024ad3f498a928cdf0b3ebc63a9922a0f30f7e915147170a324c37b0e3655c3d520c79acf445cf2fd9091d4549f91e23d8f0b9c821c8e9aab45442668f439841be6e5591e75a0bf41175fbed561d4ab265174784391e6163c7632a5))))
(br 93
(br 120
(k 7 9 0x66a66321f5532313e3254e4c8991fca999c6c8a97a3bc779533b48d921fd23153338883eb24bd9ac1c4f8c93794e4fd5f2f427a754ab24fa0ef51d0c4f4da21d2ab323a256a7d662a504a0ab3150fe37c767a7d0b23eb35330b)
(k 8 13 0xf922e29e16c90256227d6497aa9127888a3b36324b51117a66c6616990de519520fabf0fe3da543cd2aa707f4aa8d9242c4cc66cfe166f0a333519326161bcf3336227f0858faa337bbd3242c859526f08783899cc62ebf14645bbd4a4f54d021d3f0790a32bd09524aa38585d8a837a8e32c932cdc548afa7e5fccc54c5e2222e9aa32ad12aa97c81f4eabf07d3fa5417e734a90ea70a74aa8d9207f1bd12a72a4a35e84654628d533f07d4a94e42d5f07364a333f519fc88bbd321199086f51885a32499bc45632466168724cfc22e539cc834a83accc7ea4f17499190e630bf50ebf1fa519218b89dcc52128c9da2e66ef52822642bd17a8cb241d6668abe53f1b))
(br 133
(br 81
(k 8 14 0x11e9711f1506f5867e730a93a8ad1f4cd16b1d4084490e4b4e66d23a7d282cd4c9414753511e668eb235e8378c77d8fa479d54a194810fe2ccde730ea8f64ce42b4479f71d4091d4c8afa2e9f9cd9221c8f1d54a1fd7a66c642ae8621c1f66e7323a8ca067e102479d4ab2cc35902479569f9984cecf490379cccd4c96b434de360eb2563c444993b648cd3a83ab24bd538409131d5a8a1a66ef1111271d449a424cb2870889d4b244b35321271d0c6558eb1109348e2a8890f8ea648aaf4faf1)
(k 8 14 0x538ad2253e4cccc225022d6222d53252c6c4988116b114494ac70fe3992e0539ce5ac91520de4fced921cd331d78891bc53343c0a6498e66fa4c6c266a5a4912c78891b31c9f14e811525a8738c9e21f4d716a4fd4e738da1e99053ccc4996a1bd4f1b39b24466364658ea5aca549b90f49d1e07d4c99210f335e9fc9704faf64a4744794ebd294c93ac6c5e94ac79c83489f2ad1254c743e9665a87d2367353b245494ebd2822f47d8a843cfb610fa898ea65e33d16a5697a538b52b5264ad56204ab3c53e1325494a5aa3c3268a788f14f91e9726a5e87d889fe4e2f452a3c5ea4a8b9197da7d8f13054a7c1527f3eaac35e322269f2369fa1e933c952a78883ec441f4feab1e2a0837ccd0f26f1b88a9d322ac44a7c1ce8e9aa9d7acd))
(br 138
(br 63
(k 8 11 0x1867578aa4539562ac8915679156639a55a0ea4f9573330d53111e621ec3899377d8a32accd2b63211e931468db0c3eaad52f90ea49d2a3bca724288a3277aacba222a323cab66812741445572715688bbcfa992a279861a55461f661a541d54e475f61f6956193552c912ba8a321e551133a0bbc3c51b23cf244c66b224e8cc4c4f94e225565d156cd23244c98b0de224e779f556479e68e07d54a3c4c87d54bc6460e679a9ca928d92bd)
(k 7 11 0x242990ab90af41f55711166c903eaac78ab62231d4a12eab4c9929304d29c53ab54a46d922a73343c978a5569475659b1b21e55839cfe3663a4df22652f3248da1e63d6456499cbe365649951a1ea75ec645c5e288887a37195e84fbe511222990711f51e43ca337af425cea23d7ac953819d1e950e6cd0cd5584ac74ad78c3c3793e2626b9d5e25588ba951ea349aa41467d1e2ad8897aef))
(br 158
(k 7 12 0x2f443d02f90c387b243248d9e7312428d9e6999f4b383889266f9898224feab081448a51f4c364c6c4487d64bc61f3523a0f2bd3249f9d61cc8123e66f98b81f4b38ebc499be6260f2bd11b3eb244cd1ef91925e93344e3af187aa446d4a43d92fd)
(k 8 15 0x908fb072365bd1f1319a78c3cafa5e4d4c94457e2f67e11f131925ebec8b92f7991d161023a97a8f2fc8b9f66f5196f0b79bd2a731f6854844f91d47c4c0ea9da95f6bf08f13e477c91b0ea4ca3e22cd7588da142663a5ebc45e88f4c87551b361f19192222294bf8cbacc20de5fcfc8da2e46d17479113257f6f39bf4519d69aa624e5314d6368989c9e3138e8fd44c7c932408c9205161f66f51d5e322542fceafd102ad1313ab347d8889f2644cbc48f0bd2fa2c4788f1f4dea387aa49c8ab21ef18c9520fb8ec653246d070f18ec4c7899b0f5e91d22687d44479ae2adf7197c90f11e55c4c4795678c745e60e4e4a91d62644a066a0737dc644d64b0743d9213f4d0de2266a8707d649d433632991e2668899aaac98bce227f))))))
(br 140
(br 123
(br 97
(br 86
(k 7 9 0x88a529acfc7592251cbc46e0a2049f8813c65e77519bc37891329567884893d02a729e19a78cce7e16c98a8c88902eb9791b222a2922818fa1c4a53519b053e4469032f3b9053e48d2f48f85f9892281a99112b27daac3ed1a3ed03292f67e7f)
(k 8 13 0x114c9192951fa44d1f3ecf18e905669c43a91a5ea3a3ed9a286f146e1e4a498c6dfa972362047ea7b1b1021d636954ba942657a234870bd9c952789bc5e9fce212f1d0fe8fa351208d474398ae758fa5c8f9fc8e9538283abf48d1f71d949bd2aa30fe8788523491aa87f7d87daf50f11a5e9fd12ab0bd17a9ea94e62f5e229442a3e7dc74fd2f5024145d10a8f9f71d0fbaca3abd26a1f6bd399e2cd44846ca7cceaa444c998894bf488b36864fc8ecbdf63e4fd2d71d14acd8f9cca0a527c9297e8fb8ea052a099a29744a52a48bf494ada2668a5544c913433eeb2bd20a948f9416d62450513344af6b210e94a4622cd32a9c5e91a1e25d12143d2e8d25255af5123f44caf43ad0e244fd222aca6b0f4ba34ca1d6730e6a708d94a5d2ab3))
(br 102
(k 8 14 0x24447c8f94a0a8904f23c733aa542260a3ecea1d4959491ea92841232945df21f699c6e0aad17e438fb82a2e1f69724c8ba3d528d0fe1bd1e073a1a666f50838a140e68f21cdea111b23e6a0c68f9483dccc7323663aca254ebd0379ccf11268f1632d7431f3533981bce7430e71f0c68f888f11cc8f49a554e0f19faa63c48f31821a3e2e6f04aa9cc31111d4a90b36a4d42991410eefb265064cca715382bec99498bf10e3ac915086f4aa9c2bea7758bf99c6c2449a30830a1c99287174a882a9cfb45ce34539853a1c998a7958279527c9c6a7051f61c54ebd0a99cd2a9922650c51533308eb533987149c5d1ea511a0d68daa9057d899d651147891414f922e1dc49ccd13539f6a55686110e12745244e6a71135288749a3c44c93122735286146afc3ed1a5e8934c9fd42ab)
(br 117
(k 8 13 0xb0c750aa71298eaa4408732048f3aa243a9fa2ce2228cb311ea7828557c837a8c47a9c6387547ace3a950c78e828c14da46d531f28ea3ceaa120a2448740ab423c8ea555210e2fcde7323d4221c910ea94bec439533787e9d51f1751b2456850a4c54cc294a3d5223d6621c51ca64a24cad28c63a846495751a3e2e45c2868b1d11e2046fa29598d98f05147297da3410ebb06537a8c3291f4398e2bac947acd1a29c4688f64acc9fa6e24d1e63a844798e4a4c7a4a7e9b9272ecafad673a2a563a9914e29e3e1548d27e95a54de12b82a557e1bc9911d4a90550a9e6e28c3ba4c54ce6a78d8830dea31f6bf0bb27a8e9cd2a1e66b56a9d020de93638a9264a714e4762e4d10526717468957e9131cc63ac2938e9841c5378e84cd3737d4d417e9d499aa64cc539423e4e3538bcf51ea5)
(br 82
(k 8 14 0x28482bec31d435d22e0de99d4cc7829e61b45592643b1d424d440c1463d04e33d13382a221331bea73da0bf42acc215379a0443de699aad4e415f629c6131c41946818bab429dfa2650628a8f2acb1b1d2621cc70a79f8de639cc24e5653e2e8f8593728a732ac50b1de628ca71cc309618ba3c0e68f309529522e214615591f2fd3f2c31739893132309cd8ea19993328b17266c77dc745f8bf55882cad1e4cc5fd0cf3204ab0399b4fd4ccc28f8b89323c4b8bd27a6d47a853220c8ba369317eab0938ba3df72710263850a642ae6aa78788ebec4ccc7499845589acf51d39a9d7e4f51d23afb23a5ea9c4749a1ccea5751d308b7a9c4298e619ec5c3691d4aa651f13)
(k 8 11 0xad14e4cacca114e98935445427f14e4c8612651a2b28ba9d7a8f14e47c8f11ea711eab0ab538c724d322f463a364ab344893126999e71f222648c714e4ca3d26b34a8b32673f12a468933ad145e839ccdfa45d468f1662791a49aac1668d8887549bc41bc614690ac750c741c5662fc734554226a8d2a2f9156974555a3ec9945d7a1d49794795d453f08f126c75994e225568509fa3f45398bd47956978e8ad2ccab093568bf23d571708f5e8bd56849ca56615b2911ebd47556fb2664e91)))))
(br 93
(br 102
(k 8 14 0x21ceb37c1423546222829848288d7daf5423ec88c7c839f62346d85a85322231f22e8fa0e7d86f3be16a120e45df27d9c54a264a51114c94b071462c6999bc8d50854d331ecfe4cceb454dea14c8eb4cd4b059b9cc14653994ad8288d23e952b5f32926a29446941529326f858ad12641a84aea2c30912990c639946a708da288f3382871132a191d5d11653933790de08e654fccc99933b1c7df241482a341f2713a92182a945387335d6337a645394a13397b5d6337af5f71b1323e49aa34bd22291a660e284a7057545889271f4a91106f584c31d50a6616f1)
(br 107
(k 7 10 0xa928c3c4eaa120aad08f8de7c954da4dcf11e2a18ea642b46b21e5e4d44cc7d461326522e45ccaa32b48f86f9b88b8da860a8d1fa264f910a37bee7a3e4388b699bee5e0817da9c398fb8da8642264ad1324494340a36a7041379351bcb1899a1d14e61f61e6826f8da860abd10e5188728d5a1de20ca397bec5067afd10651c1636a5)
(br 117
(k 7 11 0x1fac90df051336494a142c910e4aa95fa142a58283ed2ac91264f50e2fd1f4aa9436a6450882a84de143333ed7e4463e8da29cc8284fcce0e0a74a946fd09993c168613e611bca7988b1856d05e64f677073e45162efd8f88ed7c9924f050a551a47171054bcbe29caa52d4df68107da247da144ce0a47df6958e8f92670509f28ccafb4685193e890a332a3445ca7798a78fa55fb29)
(k 8 14 0x851468d09f29e3e598fd3ce5208d59c2de2891e65384cbcc79a9e3e23e733c5669507797f337993317f2724299a860a17ea123e957e8bf17e930c29ea1c234ef29e0a1be7a1f6935fa844ee0e859434cdfa1f629e66bf798610c27dafcb19115fa9e3e95a28a314f0722ef927afd13e5f946fb10742ec211d23667053e63e485270614f91d53ccde609f79d15f61e66129cfb47dfa951054f5fa4e53f55c83a0b450f98ba8c47e0a4150ba9ccca193d8fbf6763f4fb93ab50213da0bf41cd7afb23e4c9f641482bedfb272662561626651c55f223f3382877a3f337ecee36a5))))
(br 83
(br 117
(k 8 15 0x13b13e47c5c991fa4f8fef308523aae985f2838a51cdfa874849a9f611f1d2b5f3131022047d9fa7352afc17f378e87f14b6f2de731453aaa5fa27c4f90e812955b0526a8883aa948ea65f61d49921d3727e4fc6c8b8ea8f7c83797e264fe731944c871528ea8f82b347e9454de3a043bf4f339a957e3f6421458ebec9b93b4d636f966c7c23c47a7c4796f8da4e0a24d371353aa3df2038d4e63070a9a2be41cc5538a6e43c151d4090517e798de8f84393ce254c8b1f33f1f24f509cc1ac8e1f68f9cd2a0d6851cce2811f28284dcc2f9508fd414f938a3d4b3d1131f7594a87dd650a095499749a89f9cd26750ba1f679d649a819e837a248289ea049ea7e9338a1444ca97c933829f6958e84f926a9126891110e6933a89ec7d02957e849a5432c159b29)
(br 135
(k 7 12 0xab156972527cc4c2773d7e8972ade6454f389a944aa422563a5e9295691350e7a1569779894a5452cf446d299eaa5fa0a33ac74ad094a2b5911f3d3c946bd78b0c9e93d23c4d4913295b297c893252811f244e3a75265e2d70ad5589aa771f8d82d9aca789389a3cd718649a371f9489f2ac4292b291294492a75133ac90abd11d44a65e2cd)
(br 141
(k 8 11 0xaca528a9599ec148abe4949f2911fa038cf60a7e9ce7622c82cf416e0a7cc5626a509924297af44c93f5eca5f62f4a57e8529b41cd7a9982b5c9e84c9933d9793d2b42d88151af6522535f4fd1f7c92f47c57eb252af4ad8293d2535f2529ecfd1f7eb0c85a222f4388a1116715e8a14cd05f654c3aa6a9dc7cbc9269aca44a8ea4c9573187344c43d648e4ece3157c84fc4c4f98c932264995f47d869723e2b2899085b17e37998a2d7c2949326d55592b289369cc389423a893448894ca8e0acd)
(k 8 12 0x913362a11f1582c4c4899b0718630d1efb23a4899b0b04f5f67e9cd4a6b8fd13d7c92f4857a4f49594bed861ccab0264bd85a3f4539bec85bc59a23b1f11d4ee3efd41d0b192335325e8d74091f35e52fb51cfc7c86d2b4bd828851e2950bd78a863a4552247c27d2f5ebecfd6b823a04829fa8f528bd0be4fa3e2951ef926e948a547c145ebc59a17a8f27278c747ea2a9123ec323e7e9f6d71f24a48f8291f11305618a15e84a9bcf14cb35463e4204a14593f050958f8f39c85f97aa147de31d0e63e6269111f7c9e23e4f14c97ad720a4bde6152fd4163ec317a142992f61623a997d8f12aa7dd4c479e31f7c850a644f9943a9328f15a4c942ab82b34ff33))))
(br 133
(k 7 11 0xa31e24b89ea0aa1638a7cccf151a1c4889f0914f9fe662844ca3c48a7d8f1321e46d0f4ba0a0de8123cfb23a955189f23e2621e8f2acc711e63c4d26a50814f8a9252ac9029f7788f2ce1e2422b6b29f294aca65058db5c8d9e24150f46c4cbc53e088a65427d9fd5614aef49517264fb4b82851a498ea6f45c2c90e47d3e8b8f14a8ef24c8950a649f87f55bed46cd)
(br 138
(k 8 13 0x7d99209f89bed7a910fb46a0a41448d3347bed7ad71567891b28df6133a793377d660ac31f646c2649f45ccc61932a382b3409faccce0a14256c95337c932192fb0ad7d8bd2b5f31348856be456c144d4f98994682a3423df282af5ae224ac90532662950c93e5054a91a5ea8c4151a234bd44aac46d22828f13ed0546878cc47895759156915eab5861274c927618a0cdc8f142ab99c149193211f0f6184aa8c9f23cab99be482932266939274ce8f053e556fb669fc254992e95a3ec3ec63a851a3e55b13488f111a56ca5056b87ca0aa912aa31f282ab5862664cd47052acaca267c889ccc89a8e0b1b1f21c48d82b1d4a1334114628cad948a31c4ad8d956f90559fe4e2ad2999845ccc4c8fb4cce2a38dc159a93)
(br 73
(k 8 13 0xcd1e2f30996b88150499a831b75c1c619332548907352afe22514c708b3998ebf8ebf44bdd63ac46e7a56a943aa2e4cb368219aeb4cc19b5b758b399d163afb1ae10e4cc6c2654ac77593331cf18e8a91e28da54ad66be41cd4a6188f66838a944ca84810a9a94e68f938a1266a56393d5041c54a56b0c938a12b44da2b3637051134151a18648a354620b1d3f4d706f5190ac3548244ea4d1ae4897479842cce0a10b337dc7428dd628dae267058ebf4549462cc7da8dae20aa361a3411f3328e0acd448324e647c735188fbf431c8f8e91a7e95566eb08ec7cfe414fb37847bad6647c399bd46c308dc7c47ec6a37cb352a3e47e8bf7d8f93ee269111f408a37d9e27c91b49e0ac31467c9337d899c3de282b5c214917c88582b355b29)
(k 6 10 0x4ccc728c8e97a11d7da3d92912221551d409111471723afb46847acc3f62e4a4917da8d9247532eb0f183929444bd7e91b82b5c25c4fe528ea8df62a5271531b82b0c7d8c326f3346e0acd)))))))
(br 86
(br 148
(br 107
(k 7 12 0x1fcbb093998ef519335ebec51837a3e9517649d2c45ccaa3468a72b2875e861a66a721e9309343aec4994e2793154976a340bf47da2e29c938790f09f99a1e9322a99a1e7f89be42ec388f2a732866a4d021763f516a71f661a8c5da4e87a4caf0507f8988d23e93878cd4f4a1cc60af1)
(br 97
(k 8 11 0x3ec45947050f923f0523efd458fd43d1f23e7d9bd469311f3bd163f48da2afb44c9f89f1f3bd46ed1fa1264f7d893898244a927c7c3ba8cde22a893f51314627c7d0ef72264d4fd08149aa5ee1226f24c47dfa870f99a95213d1f7ea0546a71fa455ee102f187899c143ec3dde4b454def110f74697a7c93d28cf7335030f0ed328ed24caf058f88d146ed152938698dc149fa4e77c55f6222f73ec2466a40926f922249c141f75f8d9059984f7b8ab24c8b93bb493a8610ebd234fa0b63cbb487a048d98bc6267f)
(k 8 14 0x16af71eeed11276bbc585ee2f4938a8ab04f7ba4ddafb1454598e9784bbb53e1da6920a24ac778d9cfe2d4a73b48b96a769a47ba0a29d25789db458f844926b50973dd1aed5983f94b4cc458ff2776c1445ced468fef79893122349046d256a99a2e2364af70fefb07f29c93a4be449c99a4e7f7d893c7caf9fdeeed4886342c799f2769fc49c7b9fdda29c938feed78af47d90f78843c7c92c3cbf7b85f12f1f2fdda1f679d547b9e7491f67c9db611f631dee76cc4fe8d05abc52e278f13e61e11651a3445946715f8469a4b53fa4cfb1320a50533494fe3e54e3dc53e1e2054989be4225618f88198c1489a4e85bc5260fa9329c7f49556cd)))
(br 124
(k 8 13 0x1fa8719b0510e82c6c4159af12269a9fa35c7d236cd548d744ccd3f9333ac51a1e75a047599a294cd26c6c66bc63e27e35ccd998fd75c5c758559fe67131e30f9ea9c3ae223348db0e6a31ceb334c39e8b0cd46194f3d898fd1faeb44e4af70fb758fb668389254f50f176b8cd7887ec7c9ab3636bb1ae3ec539f7131e2d71ee559e2c33f88d11349b340fa34cdcf13f8f149b0c30cfe1768d24de2d7548cd236c335c1573330cfe46cab53c4e6b150495fa3fc6d8611a92b1c093a5c95fb1724b1b759492961574ba1c94978ff151334083fccd5618c7f56447c5a91a26e2d509fd0e1fcfb618dcd626ed)
(br 120
(k 7 11 0x795385a87f99cc5130511f42d131105111f3cc46921420ff27989e6b2ed1598a846a262224e85d25da7d21e1df1114653af4ac9df058a8989fdda07946837a34889fddb257bb0c4e440a260acd0932043f9465da3e8d11a878885d94e7911f21e93a066266a260ad7)
(br 136
(k 7 12 0x11335c6690b4cdae9f1257bb0c30dee7683ae92828fd1fa8b43c7c21dee76c4c52bbcaf1b0d730c7d44882b5d76768c30ff137b90b3dced1d689928fd20aa9272548f3415131f133829e6bb089798a98b90ef722675905a1a4e21dfaed98a0410ef7898f73b5d6127524f277bb54ac71259381fe66f76688d1fc3f9daef6190b151224fef724e12e7f2cbb626ab)
(k 8 14 0x31cfb186f70c73de6a93a9449df6bd07f559270feab31e2a49c55c4c31e4f157d83ae6b1b11a3faae0eed02a67a10f0735d12819a8acc6d4a46c9ac7cbb5e8eb2ac2964b9e6d2276244c3439a44ed4a1bc7f6193330d07439e6b31b76bf46b99a22753214bb336d22ecf7ac84991fa997c499eecd54843d4e7b87f769e44ccfe22a7f61a255606152bdc8fa6675bb58f0509f2fd1a1fc8dcd60e6186b9863b5463bd0b3ee671b20e295f617a769fdeeab07d5e851bdd0b52b1e2a18630d5663c5411abb176a3176cd3ac3bd76d740885a8cf7558a563c5c6683fbb5d63340d2ed4f926eb0fec37d8bb42daf1b1523f861aa67a1f653986a32367f26b3331e2a31c5198f6185c4e0b39)))))
(br 146
(br 80
(br 118
(k 8 11 0x55c851122e2adee22617591f685b243248f46cab51846957593e5ee214a2a3451a3c2c9f2ab3c478ab26487f296fd7cc6d0f1d2362448f46dee2fc2451e5fbde4e2ac7b9468f8591f23c9f127459467bafd1a11af11f2ab2362152755c850b17a559077ca449384fccd27558999ef5149de28da1cff130fe05fd662f21468bf7781e5264521c899fc888f131a35ee3c4559e27f0bb9b9569889978a34ef838999ccab07f55877d66372185b342fe268d8fb0cb07a88bf44498bec264c939c1c5fbe51a17efb9387326e8f1f264c6dfaeb)
(k 8 13 0x3c54920e44dee85ce423d269b885a4e3617ef75590f789a45da16335137b8cd448f73c485a0f3917621dee41d0b23663bde7243de2898ea34668eb10b49b35f67888a9ee3bcf785b368219b0b216f741c87bc63a991762ed1a779353be0e85889113217e8eb4e48e99a0691f5132189cd450c5dbf5d66f7baf4468d77785db35e20eb4c85fc4d567d08718d1217e449d55610b3ea25331d0bf5590b4cb342ce9e5f83acca8ad3d321e263c4ceb44a35ef110bf7d9fa3f63a23d1b898bb41c1cd76fd75b2444dee27a8720ed73ac5f83ea7b33156f79ac4cfe0a36baec439d611f4f4acbf89bdd154689b98f1f2ecf70937ba7a47ca3926f78dbac83b5dfaf9))
(br 68
(br 126
(k 7 10 0x15955bb4c915628c736482aca34696b1b14628c37acd1a28c8da3e935aca423e36c943c745a93e4688d8e88da96a310e8ba7dda56447d8e9f5e8a36484f94b8f94b47a8c1cc935385fa3e7351c6e52eb)
(br 133
(k 6 9 0x5aaf455bb4c9051ce451a350e1668d252b57bc741fe662ac1cd56ed9385ec7c9f638559fcb088d948a31325ead463a36de8f7bc4c5d876a5a99252bd5384e636ed4a546cd)
(k 8 13 0x4a45994ec915651898a3a3e9fd4ec312946a6a53b345d89ca3678a8ceb76878b344c97a28d92eb3f91b07f28cb376c4c1e2ed51b3476976eb46c1c8e842aadda64851d7c5591f4b91547d46c323a76b3445d1d4a6a2eb46820642bd4744fb2444cbf55bb64efb1322656613c444ed89a3cbf558b517eab18666a2211e5fa9c4797eab89cd4c626478b0c409323357aa711d409da4ca8c9391143c7d619351f63b6623b4fb5f2fe26ab3f888bacc30f161a5c22289a1c78a5e3e879133ad1eb311721e264452922687a2f357593510e8bc7d86a305f98e1fcbf9a9f62643c7f61aad1af703b62aa31470f61846ddb071323ed1a2630776a8d9aef)))
(br 74
(k 8 14 0x7ba2a8d1076b922753cc4429dee7d9de476161d61cdae930491e54e59b0dfa1137b9f71d334ef23a66c2c1dd61538d73ad3efd408eb2d4859763f50b584a61eec33accd328eb3357ea31d632875bde56b346ca46b99a29b3d4548eca5f635ceb3351d1115da34ef839414746691b2907f1668d1f62629c7f61863a35d666c45ee07d7bc4c49ce65db5c4a54e4a546cd85a647598614f3d8988a8b37bc4c23eb35db5c59976eb46851b0cd73ac30d4659bdc35ceb30ceaa70b3469d647daebb7ebe441c83aedd630c733c51510775aed1a176fb939de24616c9)
(br 83
(k 6 9 0xed1d47c9daab2f4889da99324768ea3b5565e9921db073dcf931cd44087b964899e5da4e5295e894a22f714f7ba36ed4c9930b049ad43cbb48194846dd69330c817c890b0d92fd)
(br 81
(k 7 13 0x5fa34bd94cd50b252fd09aa5288d3c4466ebf468f97e93944e1675099399134b913789133361630cd742e2a7f075454298d73acca5fca51a1fd0b3bd32bb07b9137cafd074693d4a66a3e45fca5fa53d0785a4c77a164a47ebe52222a7ea174f2163f97622749349137c994204de22cff07115948eb7c91390afd1a29e6f1fc8f8ff0b3bd32ed)
(k 8 11 0x1073f47eb24f91f27d9fb291ae89c2c10e85ca4f9898789a4f910f2961bdc648c9858f9252c97e9de18e85976871e244e52f71767ba2a1ee53949e51a1daf71f6445ef2717664c2c76976ef4cacc779f28884d626f93ecfd4552644ccd8591129e6193589c3c6688124d119390b0eb3589a3c4cc3bb0cafc4c96889131dd267f1224984d5f290a3626bf7b88733483a174f11322644e174f7ba3c3ecf76190b41d9a18c939dc7ca361ddee2664f5f899fc61bbc1fc8ba222433589bdcc746afddaab))))))
(br 152
(br 68
(br 119
(k 6 10 0xbd156ed1294551a23ca127d7a28d0776847af493a1e99aa42066676a7ca382b347ea22829114545dc151a3f45093f055eb5c41552222829fc3fc3d561e299c1546c3)
(br 126
(k 7 10 0x4dd2931c46ddb070bd478b52f4e63dced55a444f65224e9bc860a147350b321d8e1e4b51daa795faea3653118f827ca376c6c2d66a28dda82a060eeb11e44453c15024d511266bd8d8752f43a97a79236879f68d14e7dc1420aa75ead652d7)
(br 130
(k 8 12 0x10f5a5291e2408eb769ee44e534314e7b8eb7687b9766d3b487af4518bb3dd0f53b366a631f67591730e1e7b97643cf72ee6a43c519d6ed26630e1f1f166335f6f70772fc9f7daeebe1da7bc85170cd3c4eb76c4cd7a1a3475a665d9465a8a10cd4793339a9d7a11e78a9c3495346a8d8635ccd266f14f93321ec3559fc2e8fb469374a57a2f42d7338fa04759ee99903374a59a11a5eca4174feab0baf161aa48f9ae3c58616a8708d2f56a97598ed2f4334eb468ed5ea3cf150866a2ceb1f6813c53e2520fe45cccfb40b34949e2c3549331fc3fb0d5727)
(br 131
(k 6 10 0x23ac91d68e878c7c52e261e28da8d9a0fea32369f75bb6be8d0ab8ea22a9081326428f9768a9e252d3f10e1fd461fe2666c6c8dbaddb35)
(k 8 15 0x54c74c9133235ae4747d2358666ca45598e30ccd788bf23f1388bcc9a8f1648c98a87f0b31edd661a3445d1a61aa6221e2932ba66a04aea2a8d10246cd4539425a8b53f8c3205522b3510c38dcd46196a8b9665fd7d1b1d16a2fcc630d521f4c33f85f9ed1b1122e618f123d6a0e60fb354798d4ec911a5bc46d0c55c9d1e11e8d040cd4c6a70c646a8c9391aab5f8b50973c51551a340ec7daf9115faacfeed89bdc2ee869399203ae7a5191a8f14655afc75a7c4693e559fe274313e5095727768813252931c5d9ef170ab2f43dd3346c963ea04a1548b0ccc3fc6c8fbdc47def1731d1b5f07f8d899d7cee3ad3e63876c6e2f438e83fc74bd23a94a34c91593b4c98b863af4ed94c9e2afb)))))
(br 80
(k 8 14 0x1351e31d4441d66a8e83aafe22fd4143e8529f4cd939524e466aa51a23a3a9f4cd10549cef9985f8c7a8c75f68d1e67793583af4ff15078aa63a2a4fd889474d5591fa9a9e4414fd399e235d1ea95e87311f43c99c6e92fd52a9c45454c1483a6f11468fd06d4591b055e8bf41c82d145fbf54a29448d7a1df2152bec52bf636415e2bb02fe3678c752611b4e4a98ea4c5fc44ea444668c78ebecac9179acac51e0a18f05aca6a45e22bf468a0a22fd049b1d1b5911a4464e2358f3952bdc46e0e11775aec3fcf44f6371d7d93d07d5fc448dc75ee1f68d8ab245e8ef0f789afc52c1e6e3ec21e6a77c1e360873f91b137885fc4cfb41cef07375bf43de2627c78afe4e17f1341cfe4550541ddf593c855bec4acbf7e9df1108f24eab11af75fc4c9b9e255c1e9211e23d7f1322a8988f24f1b75bec14643d7cef8dc1d92ed)
(br 74
(k 8 13 0x3f682889d4236a71415faedfaa5066a7e223f4939fa6bc150241488bdc79a0abb18688c551a50c79a0a7bc9c88a0aef20a46d4e23f05445eefd529e40e7051fa494987ea9d2317e3c83cbf54e59a4c7e8fd3ca0a78a7cea3343ed05a19dea32d441482c7686a70930f2c35196a43c759871f53bf5023ecb517647cef584a63accd5fa8c4450f55c939df15a78bb95acd1b2907323e0a20e789d5ae668f74543f91f539270523643d1548e5223f6b829d5863347db5c82b0c8292b888f34162a35cc394a4c336524a68e44cc388bdc41cfb6baed1a46c8f0bf8d830c151747bdc79879a0b3345c82a23455f84ed46bf8daed4aa914e1df2914f0f7988dc74a893d93c55f63c49ed7c9b9e351236ef8388ad4475986a90bf88c9c8abec9e8b530c8ea9e1e5351d478a75fc4deec9)
(br 131
(k 6 8 0x8d9e3353f43c4c9548558e6a57ea9c235465388d548a923e21d7efd0f390bbd4abb14a234f19a8a577c54324fd53846c6c813c54611b3cbf43f52e5d946ef528fd2fc44cf27f3bd56ed)
(k 8 15 0x89aa411b5989aac61a8c94a4c226a94d57a2531364a9c5295649929226f15385da945daa4a72ae22f30b5234794a4599e688b266a938b0c751517f11548a728c3b527478feab14394a3a88ad4a510f95a340eb3d5a88f5293553b243c52e23d565292b4688f64aa44891d445352aeed4694e22a8d518c90c28d5288d54afe26f727a0c953977431925d9eea98e8772fc3b8ab28d7f4349c1468da18a5938bf2ac5da8ddf17768a52521fcbf5587f5485597c8ba3cbf31d4b2711a5e861a8cab7693d2fd4aef8abec23e759a89dcf43de82751ef0f528692a63a256152755fc7cf78886914e10f1b52877c6d5679768c30a73dd5287d04769e453849204751a526b510e1dd2b7b897518a95fa3652fd)))))
(br 80
(br 158
(br 124
(k 6 10 0x23efd11e41d0f1d14a3f822a93639f42ae9699bb66a14ec954c4c89852a9ced4798e0c924d1f1d549faeb04ca66f14991d4d41d5265eaa4fd5391723e83bc576d7)
(k 8 16 0x41e17151f63dd079b85fbee371d19a5493331c5eb34d785831c85c5e26f713247d5f2fcf61fca53266e294c916a3fa64519d717478a98d834b34a5558a563bec42ce655c1e3a14e23cc74987331d7aeb09924cda0de7f42d7ad724e27cb513e3dd1e6d09f89b1e16a582ce441c8bbec7dc6cc74983f9f4fb558cd1262ad9afb13e558ab7b866aae171376889bdc3b64efb41c899ae66c2d7a08dbf50b7689dc6cc72ae82791173cc63aad261fb1b5d88dbf50b769a54a20ecd35ca6a3a76c4c11e932943fbb5f6295ef27063c762648dae2ad9a25cf72ecc75291312e5da9455a36cd76c2d321277ea9485c4c3f88d9f45da95faeb64c841f5595e8216b2ed0d249d32d782879c2c4cce4d7024e666928649a64ed3f8999da6908f47d26998587d54c4e3af1))
(br 164
(br 138
(k 7 12 0x8d20f0b14d7d8fa3ecf75e85fbeddb2718e8392712a5fa95f71d08b1929913e3f94a2957efb46883d557a24e85af4f947447d0f2fc7f7ccd4fa2ad3708d34bc493a9478a3e5f8f13f9f5db130bd7d9f214a5ebecf99ba3612a4387d51a35e2d71ee83876d4455c9df63b5decd)
(k 8 14 0xd714e29ef74ccfb1324e6bbf43f5923ec83a167eaf475a26c944c846b90b89853cbf89bdcef064bde2677a2447cea3dcef8d87535de255d74fa3dcef1e64cc4cb1e160fa891234f2fdef132165db5d1a1d418e935fa94ef0758d98eeb08d44a56d77e85dbcc235770713218626f766c4441cfba2a6e639071fb1b5d89544e163ed134adee13739c1c7da6e3ec5fbf51e3f58f1f2270b1f61567d17f1117e95a4e26f73a88dc1c63c7c90a270b18e192a72d46388d499927d89bdc8da3e44dee85824def1b2acc73ebed131d039cce262ec8fc9c49e9a7b82ae9b2785c4e422267d2273709ba56f789a3c3de26ab8e93702cafe4ea53347ebac5584ce568d669d7072662fdee19a78cccf73f933858ab14a3ec2e4f132965fbbe22ed))
(k 8 13 0xfd41482aec78c546b99a24e2fe2e099909ccf195c15115d84cc45daef1f23f47e9ee79c45059387c9fb211fa768fd6385121c998dc45d63f41f5e2f911a444f1449f3056b828e529269990c159b1f04d59b39829f2414f91f2789274f052c6c937cafc82a263e117468c91921f66a895ec842248b8c6bf3e85fc5d1b117b9053c43ebe62a095c6c2ace7339abe42fdf27b8bf4acfe2648993c45db131521e2cd9a9fa1f288a34bd242fd3363e07f1ccfd90bac8d9e2d708d294bd2a277a6642cd5d8cd0ab66d449cbbe2a19b35445db07)))
(br 74
(br 164
(br 131
(k 5 9 0xeb0c99088fa1745888bb47d0b17685cde3a8a9cc6488ebf5f31b2222228aa35ae4459af1)
(k 8 14 0x49ca4186a787be42bab6a34cd88bc42448db0d927c91d16393bcc94a36f93c61e3dc2e8fa3ce3a669fc29ecd7c8c3335ee30ccd79a34335ee252eb47449b35e6a98891d3c61618630d1d49ca435cc3949298ebe427c872e89f3a91a4a58631c8d98f2b14ebf52c45fb1f2162d461aa50b9492742c49e9a49eba66ca6223345aa346690b46c440eaa73eb25e20639f4cd46932234469f454b352729049ad5324548fca51b1d0fa49c8d908c38a8a91cc53a3e3ac90750a94c91a3ad3d1e11a8ea263e19a932357f117b894a2a2ccb57ba344558647449ca56a1d45d4454e7f7cc4c30c8d9491b19a52a3a49d93210fe6491a7c89f264933248d192a98eca6261226b94b211279498f1d8589123a9330cf90fe0ba7f6199a9929e5f9296b98666a3446e3a2a4a31527f61b24938c785a962afb))
(br 124
(k 7 10 0x6199b1743c2959a2de66a9d871f1ee25ccd3c54f1319a20e6f1153c63a102c30de9966c7d463acd70828eb0ccd23e35cc3878c327c618e68189d0d4e7f10f2edae073539bd9a3ad921cc8e88f1d66f2ab5c94b35262ed1f1268f528898cd8f9fc1fe3e730de7b91f1cd272961aa48f9d6414a561894c3d1747daefd)
(k 8 12 0xfb3bc47df7271f6c30c317f1b7dc74839f611b7ea9d0b216bb528f71137b8cd7d91d839fc8e9ae5287346d9b0b0bb6694aef4c8fb20e7d9fc23d1b52c2cef64c8408144b5e0a0fe6bc14859522d45198f0b2a62643daf1d4c87d10f5390f1d64bc416b0b1463c4ea29c7f4c8b32a454a16a7649f626192f714f0507d3abf4a19fa2a4fd49854c7592fb7584ca3afb1f70b14e1de93a165d4c85dc2d270514e4150f49bf5ae29c89bdc1fca949e3afb2b22a527051021f4eafd61877c3c499023bcf14cc2d9b29)))
(br 120
(k 6 11 0xa8c2c1b60a7688fc2e3a21675133859531d216ed16a53b24fb130a3082c3d672725282a3a769fc82aa626c32524ca0e2646916a3fc760ad7076876c7d330b5193542c83a16ed07d1db1f85a654ecd)
(k 8 13 0x619ae13eef66af4ed1f683851cdd1b2acc7858769fd0723663c2d6a22e3f8851f4c6fb41d0b64c742369f2f5d644cef618539b44f94ebd6b855d0cb310a37a3d0716a4f986fb26e42e36d78ec144c877b0d920c989bdd0742d7a44d0b768ab14e3faf418c7f42e26ed16644d4ec93e86bc2c859ee57cbf7d90b83ad485a0e18c7f7db263a20429df68ea645388da8e16ed21623c859953ebd66c8449c5516a24eb52abde2687a1614e5ab5dfa45d0543c82b0c5e87f16b2776c4cd7ac877a16fb029ca3318fef789bb46bbf4fa3dc0faf35ac2c7ba1e93c143ae968d905548f7858c9296b19565ead64efb8e8a943c4f94653c2d9b29))))))))))
(br 100
(br 122
(br 120
(br 123
(k 8 13 0x7f21630e1a4450fa1a5c4a90d53ce31521aa18c324e7e4488594388a4c4ee1e8db0c8ea53134bad462a1a315358795316a9330e364c41fcda3e91a62c466629e6324c8a8629bd619f9ce1625d0b31626a721e10f9da26859dd2e50d1342c61c3d1230d1317b0b8aa8c61a3aa688b9d8c38791d0b5b1a8661c3430e861f6671123a958c398c3c5f91f133d91b29b2b0ea30cff3b16a4f5294cc2ca6c4c97a4e50e7f11029d366246d134ee3a88c3d2e18b4f21a47a64a783fa5f532f8c521a7525ebd3992953626a710a4698ac38aaa48884b9f4a72d4998592b14e4cc2c23499132a98988d244428b29985d3cbe267110a7a352e234a93168f130979497a4cc2d1e04a9264cd86671d4c49acae1eb3)
(br 93
(k 7 12 0x29621c9b1329f1325acfe1a132bd1f49584c8c5a9465f8a728677a649ea7e77ad61a1f451aa4bd13d4ba549f9deb584c6c10ed328e360ef1fce6445369512a5a8fe8795935446662125a84abbc9f99c6c2669f1fd331511a28e5a2cd333e97f259d87f27a99a7e47071615483f9f5324245a94e599cc9b097948ea25cfe2cdde4ed294f9f52a11ab31124b9fc475159da7d470b)
(br 98
(k 7 11 0x9f29c94ad4515331fc9887d9ec3d521a70b26a9ec3d4e7921e88a1a1870f54933122d310d454e661c6c17b6339a6661c3d4f2f11141d664450d5a897b4c2462a83c6d4e87129488d328a9759888a5c2f4ae8b0bd4793f3312ec35489b2524e4a3d361a975a88b1291d54d5492d4a522d329e9743c4589709ed337cbd4f13)
(k 8 12 0x51a348d8fb0915248c975a9671317a1270f12e4593222c9749c9c43932d3598992fc45a541ac954c9fd6e1e4a3254879322f6122fe6628cbf619fd531513e0d343d3f39a6484932955b87324e4f61e9734d661c4990e64a44dcf4fe4753d44a55135a83faf447a1e41cfe21f1d44ad5470b12527e3fa5f156992f2fc3e9fc43b4e6630c97c543a9325e83eaa587338790d41c84c5494d7c2d448afce661adc2f67a41c89998a32a5873534e3606b59a8c9712e87a6c59886d3459c767a11e9729ab39482992b294be2aa923a24a9594b4e260fab512e6997a7904cacce64b839acda69509f234a2a65a71310f59a8e16a7))))
(br 64
(br 83
(k 8 14 0x9cbec8787117c28e5ec386897c6c8dbdd0f62a5c499864a4a9244c3218c33f88ca4444ad4e64348dc2519237392254643d0b698c334c4a5870d085ca4f230deec54bcfc3f8733ed0d51862c35a64b87f21a9721a21d134bc7f62b4c7da1aa39c8fd09792a2e2a5178dcf6130723a4695247539699860faa99e91346446c43ccec31d62be445cf34b9071179ebed4612b8ec1da64250714639c5e6634c5eca4a590d97b144bce641d174bd8a4a484ceda61fca39acf63611d54c5c9d91d1b632585390eb1b0e6619473baf87330d8b0d7b82f5471934c58546a921a4ee3613475b0bdc698b713b39b4d6a5e8a30633e8279c4eb6154cf49e8f334c2e9ccc3978c37bb161f31)
(k 8 12 0x7ea2651aa486a127e89575adc46a1211aeb898d312f271333f8682c9123ed6c5f23c7f7ead41fd4612e955b88f24c44a26970733f93944a8d6b0b13f2330f1230d4b87dc65d61d72921a50d0d98861d0d0b44cfd94a5d6a544bf08f4b889ce4899f72975af5464348683fc2c3fc365217b43434fb8ccfc3ec47c5cb8c4e521f647bf632eb16a468c3268fa1350d12e7d3acc552f7087a0e4a51975cbc9ca32465d6f75b8a0c749497445e62949074350e30dee54626975a84b9d7293e53125213ed325d0f41c2f652ebb884d2f6a31303f6328f7582697a7ec652e23c5a9870d98bdd52c5))
(br 71
(br 123
(k 8 13 0x16e5aa5ca50b594bac548a945897538875a8b511aa9232a530d445394617aa3528eb25d6a12e75adc4bacc59a947590f42d66b530d0414659cb61e3162e8e897acc95a5e1a4dd2f8a8bd29ca91524b9d6b51d654e2ab712a4365eb394899af4266a6525418686f2657b150fd5496eeb28697899a3a6a1fac518451ede4b9d6c242ace32910915289753854d4375a656e234a51f4a6b155225ea523694a661129393d3418c9393a6650e5eeb5a894c4c4c9160c3455ac9c6291a54ccd0f1521f499a1a2a11a97575d72f59c444cc8ac5d465b8444915b98a8b21a8cbed6612a44c64454b30ea7348adc4ccb318d22c55384588d53d343ed0a468fb291333ad8b1754894d0c94c9ca18c70f14354a4f17093938598c67b21a91a1c456b31)
(br 98
(k 7 11 0x505311a48ba1a17b3187d147c887ad68217aa921eb5988b729c4cad4d73d08db4d4e14f4b06713e23455aa1c91a2a75888a2c911d6132c387a5d661670d11d91c440a33187a2235a5d6a34c88a6248c6c34cf324cbe2448aa64e661c3d4e3e487cc5532f16a548a912eb53890d2f45ed141bd52539672f17b19488971454bacca906f97893acd0d0712e8db4da2ad62313)
(k 8 14 0x10d3c87e952eb34c7f2887f246d322697bacc2b50c375a8c244d35e8a31468d222d35984aaa4a34992f1049517aa310a469095eaa4ff1522e0f6a98984bc4d4669861a5c2d6be8e8735ecc63622487d044b88da2645d8697b491744c89a2f092570f12f1ba690f7c9c495a2e1872f4d42f90e84b4e361c45aadc3cce6d30e2a987cc67a226a30915ba331b0f398c3c8da2687b4e2a21e7b2944455244c27a1da6f92a2549a73107c9cd152a2a9388a91fd1998af451e2612c4c8eb6187acc4551ac399a9c2d6822f4a52d4d634c972d44b9a639acd2a25c51e2251d225e96ad38991b25c4a56b1114e5ea45470b)))
(br 134
(br 72
(k 8 13 0x1a74b1665fc9c4fd66a71470b15215f8e8eab2aa662106bf5291349c430b7a092f94d2d66f716e5f97549e62a0c542ce2249cd39492f14ef798b14518b72cdee3dc91967454649192f59d247bd058a2a4a30f79fa4e4bcefa58a784ace520fba6ca494d247b9665b97f418a9944bd6a5b92f12f4b4fd4e2dc49e9abf8a9138588716e10c6b59843cfc6f53cbd136287da82b318aa714eb70fa268ea2957e29d8a29d6f6114e264a75b885d04fb29d66430fd53898c5d5229d6e262a7629bdee73)
(br 136
(k 7 10 0xa324e4bc959fad49fa9c56c953be9622c539d5295faec4a54689c2c6194e21d6a12fa28fe972ec8992725e5eb54c952c50b1a5d4b5389728cb34a8a32dc28e5eb34c88b17ebb24efd13f3797ea3529274a43aa8c7f5488da4e7f1274a6173f4bd6af7)
(br 152
(k 7 11 0x2a45194a5a9295353b54bdc54b1428d2a5a91934c5abbd4a2348b8b51fe76949f552bb09734d4e0d353925763dcbb2aeef176d352843c7f7b97e75255522a43e92abb07d69a9c3e92b293156a5108b25d6e2dc7514f3f16e9f3bd761764b946a746851bdc8c93e77946bb528c514e3bd769514aa30a37d93f28c3d94f0f61bdd5225c43a7e295debb0a3af8a521da6a714349def2914e234874bb156a71)
(k 8 11 0xa925c8ece446c84c9d179eaed0b0a92d52e4e54af708710e978eb145d8c3549274fd6a2270913f53c5d2f2907b8da975b94628c7922a9e9b57612eb722a3bcf626c874baed2a1434bbdc4aa324f93d77aed4a0574bbdc4ba9c4b5debb0bb3dcf62ed0b3dd2f293156a314629de28a87b152eb31ee13f451fd8a1cc8736aec1fa87cedee3dd16698ef247572467b97e43bf576a50bb4c8879e5262644c9cd2e18ad32ed0e10e21d66990e2977bad4c341))))
(br 141
(br 136
(k 7 13 0x28d862556a8d1465fbf4262955b88d5fc5425d6a51c2c2548d1f47f548eb22e518575d67545aa448946a55f83eb0ca1a656e24437912655abdc244da45d1a21694ad446afcd606dafd348d133afc766225c43933afc74699ee85d745f9eefd3ea9c57df214634c5f5acfcefa59ee1177ca349508799a957ebb04bbdd521ee7f25c4da1d6a0fef722a264878ecbd4ec5)
(br 152
(k 8 12 0xbf498428e2a93fc545ab141195f9df335283fafd5222a7f22abf51aec5f8bf528ae97e3fc543e8c538c3d52f715234d120eaa92944f4c55a9f48928854a4c5aa1c5d9a65aa9487af4e22dc7b98c7b9f4629b48c9293dd6e5d48a9c628f716abb5285da348a87f5da545aa25462ecc55489a9a6891a6795387b9f4951de69a943a90a4aaa42d65e5f93d87a9ca205fccd76a508a9d45da2b175f97aa318a12aef5dad47b8619fc939e8c3127178e8f73e97aa90a95f8a334e5e26a8bcf53387a9ce257152152bf12a4dade2a2fc2fc46b0cfe1c526a90e25a9175fa8dee628a51440e28d51915528a30fabf548bf3bd2b1d05fa14951d47d5486f3bc3be768bafd4b3d5d8c51f45d88769916a50ea3eaa497929afa3247487cf5a69525a4e5152ece28d08aced17968c50de9faa51522b4b8ea454e49)
(k 7 13 0x39a9454be414abf7d8bf13e4a8874ed7ea599aec295470b0bd8cbdc59cfb8e8a520f3b22ea714b0b84cf42ee12618619f54e5a84592e3ecfea91f6a316e9375ca47588bca52e2a5f2c507da34bd8a85ec545a96e5fbae5242d191524998b29b092912a455eeb71498a91594afc898a78cb14ca16e8484ecbd5fd54fb8cc550b3dc2f4b74b8a92dc7daf62a2dcbf75ca42dca78cb14e691)))
(br 148
(br 57
(k 8 13 0x9114f1344449cf7888a7899ec42c7e8fb115490b3ed4e28c42d197da9d133f22229cf78b8c524e62ad62645d0b16b130b7378fef7b48a1c5d0912f3de8695c445e96a3dd6f0b9fa5c5392e5f8a99984aa9c88aa4fe2f47dafc9718aa72dd2230c9751c54112a75e8a9a9e2e8a8548715acf4bd8485496b274ce23310f74c9111271325462cbd6a0e248bec1bea65cdf71717f13519313ec95226c51464aaec1f52e278c35c5194fc8b9f72f2f87d37bdc518fb7b9fc7d889a23333edee3ed76bf54bac85a4e29e26234990c6917b91342cde232fb2223f632f7122888a38c92b0b9f8d3226c51f6a717a8aa22f7979deb3)
(br 43
(k 7 11 0x42d2e3faf53242d6a2345996a89a89845d8a726d6a4543ea8e61bad5211761bad4621689d9c6196aa0cac539524bd6b17152ef4b9c445d464bcbd8a8a329cb51d693cf4bd84cc44b8973bd6652d338a897097978bb25e9e6b75859a6459a543fad43acb52f8bb778a35f9333fa369a14e3bd668d0de3fad41f4c37b9465faa5fb11)
(k 8 12 0x875daf53242d6a3f426d12bd0b3439155fa36a26111a45d7a34cf728cbb176eba190b1d713628bb2d4a30995d8fd548995a97c10ebb4c94617aa928ea227c5d8fe49aa4a3b0bac126a9758eb51b0df6710b30c2eb459463ad5228cb50fe519528da68599128b28c4cdee4d946b514630deea97ec4410d7e3dd6e2fdd644d155987dadc89a2ab30bf1eeb78a88aadca97591525f1359a369a2263dd2785acc89bac298bfad8fe314b3aba5f158e8891467b97eeb10b5185f7bacdfa91)))
(br 155
(k 8 12 0x41ceb3e543186fb31484a3245e2a4668622ec37d91562843a9c5da7c5a9765fa6cc35105eb153e5389510e995d946132c55ad0418b3334d4e26c21da61f5eea75a8999fcc51868abdd5242cf72251551c445fa162fe2a7b8b720e3de2aa762a4417ea928cfe0fe2f67ea38580c28b5faa45e97ea37b875adc5aa6c4daa58a2545ba64a08f7888f7989bc9e92aef12a42cfb519fc2227d0f68acc55242488ccc50ea28a88799c5d4abf5d88896ad33dc4c9124252a48cfc998bbb7848a8e7e18b1123331245ee6f2de42e7e3cd0b69879a547d9e687999110df157b9fc4889522c913e951454f72333398afd4e73)
(k 7 12 0x7c9c48bcc41b67e1227f2a5f22a66244c4a9224cc3d67330618c9310e237bac308e2f98b91788aec16f3187a262549926a98966918c94328ca71321f5221d46146ace22f70ea4245ec65119f875184538b0a2284cfcea9159c2c4acf907d12f539b4bd48953318781fab348bde321c491898539274cbdc93a67130b346cbe22c5))))))))
(br 98
(br 117
(br 131
(k 7 10 0xb592bf51904ca5d6f2116e2644bd32871526f599361e6bb24248532b70e64daa4ff370975a84aa2649a5d5225c4a89990a4d6f1b0fe3c87f439171de5e25c2649f9850ebb06b2665e4aade3225c1fce6265260fa7f99adc49aee429d)
(k 8 13 0x13115289ca4599531924230cb38a8b511ea911d47ace26045bcd3a2451d4cadc4b88e9cd3225c4b9229947acc1a53a2663aa98cbdc8788f21e0f73ac4d1f47a5d6611e8fc9423a8fb0c3c13940a5c9b98c4d6a21c7f25cb709740aed421f51709b8acdd1b26225e7bd863b1926e408a2a051b4b9312633d22f1d13d989f51f1354be4274b7a3d6a2ed422d4a148636274a10a9b09e44a56a5995250cf49cbdd218f92112ef723e9d0c250a420c7534ccf31334ade69d7badcb314145d0222c116f3a08818ba3cd245e3a11f4113347c5d22a98cbf44890e584778e848c656e253151da4bc738ec6437a5566236b71264bc8fd15153faed421268ccfc61a332f23a8a929206326f0958c9fd522ec12f43c65765b97c21442c65155b9fd3afb))
(br 97
(br 84
(k 7 13 0x7f1e279a2c878ee3ea5c22e87cf5f243d1b7e9e493a1e21f0d7991b7d9f2951e2948f9116f18794e46c27a710eb4d87bc52f1321a43478a1a5f9887f21a778a86544c8e9fb197c83f9ec7c90d3da548684e9fe2a9910d37a454e12273048cbe1a775989d46c45d0245cee0ba3acc67a45c209e243e633d0308aa37a44b5979de770d1e2488f187c4c98a1e7e922898758dc652ef7)
(br 90
(k 7 11 0x7b8df0d23c7da1e7324e43d6621f0d7987f7d91107759c35ee9912b939ee0f6b721a435ee879f84e527458fefd07f87bc64648489bc444de647def1144a741edfa3b48d985f24350f44de29b12f2e89ea1e1a28b0f8988dc7c3a8ed409e3137c90d1031f07186840d2d1b8fa1dfa3f488a744f68248c6c4453a4c5e313276262719e825cbd1725f3b3bc35ee97)
(k 8 13 0x7ca2c4aa5c3de2a4650d4ba6487835d3cef12f8da4e069879ae770d7883c67aacc55e60d73d12b3fa33217e9f61ac653ec3e8cb1f0f64bc65ee9d21e52c733c5ee21ef33ec8c8e68d9e25361af78a87e9f60f71f27b0d23b197bcfc799f63c61e23f4f1214391f3d8513fcf5197bc553a07995c3c4a61f13145878818dbe448bf44e895276911dc56532204714acf61a3c44ecf626204a2922246630d275130eb1b8cbdd2ea71f61e2a71e233a3e1e1f67323e878a5cbc9e075b0cbd0f39c34f17b8f93dc465ef0d21ea584b51f0f798acc35ee994584ad4547c3cfd3dc23487a429921e917bc344f4f78783ea8b0f89bc52eb3)))
(br 137
(br 83
(k 8 13 0x4862a1f2206624f222f15abdc788813c48fc6df22748123698902a7c7dee8b12f838813c4792724c6deb57cb4c7b93d4ade23dd111a67b892ca61ef1598f798939222495e34f1ee99a8a4be364bde287cac3c6722a622657c84bde2d31e30f839f423e8b7c92e0f13793ef96988b23640be43c94d94bc61e9b1197b90f26de22330f25623e32f708b1ad1a43a56f15991b21a948f34a497d35e30f0f34690e4c878cac78d3e9af78a84c88f88a5626632f71024a4de3a9361bd0f95bc52e46c4bda687bc60e91)
(k 8 12 0x116870f33dd228f092c6df24e5ee9711b7d93346c4ce724787d8da2c977c8698531ad2e7d0fa48ccc9490798922ed78a7c43c9e97b337c8f141c8793d2f666f94f8f9222f14b81f5e29f1e24c5197ba3c8c9e29748822297788d31e30f7cd3d174daa446d0e0f93c61e6f4d891a1ef329a5488b4dbc448a62f70ed4dbe51e08f2068a3b51f8dbe413b4d90a62889113e888a3a76a3d0d48bdc21f3bb69291d67a1da3b69a4f4ad221cc6f1ec8f9da754d837bdc1c51627c7d0ef14bad43e67a4a4515f28f95a0e23c9f09947a5297908973de2227a8f11ea927c41d3d4a92ba29da5ea5de2132f7082788f74ca2c78b4c8687d494a7d14ed23eb578a5d0e27c4b9cd0d08cc3de62632b132516234f13276c65ee8f13e4356a41e4a11a970631acfa9fa788727c9776bc522b3))
(br 77
(k 7 11 0x21e2a443ad61af11159ebcc5a94b5b8bb2d50e4345acfd2390bf48392347c5d9a68dbe48d88daee462748169c1d0e4848dc1c486362ed02f94ac744896a2ec7f2d6763b4b59185367a5b92918d4e7911f9d93d94a561e4350f7991b17669a37170f33c92b0f7c8d31a7370a72a61e76c342462d4bda99fddb1b0a73c85aa1cfe1bc4badcbb29c9dad52a1223f96b1b246bb76bc60f31)
(br 142
(k 8 13 0x3ec21a972cdde7d91b4360e0934b8975b966ef41c29e362dcb393bec9f21242167610734bc2dde1667334c5396e4fc6e0e1672746df6950994b96e2dc25d525b8959bc63539cec6226662329b9cc8ca3cb0a9a52ca949c734cc3566f71451df1b4b8466668fbf5071338dbed3e0fb3f66e41e361852186c8cd324214491a0e810be97c85f648c8ca7d1f7ea75763ec24cd35dc1c7e9237d88da4cd383a74838891f52643646975a8fb2768dc1c45a4c7e9f6184bb2d5f33311b7c89fc6e0ed35385a8991fa9f5d9163bc83b4cf7488fb116f73bce73708b0a290aedf7291a64c4b57ba3c4b92a4c899908348e29512e5d9ee995a93f23f271f74b296f748c356687)
(k 8 13 0x4643f8efb0c345861a92c2c8c9197e849ace1a8711e4b90d598789da47a3f0d1e30f5b83f62247e1ab511f86acd0e1e30f22afb0b3a38538fc352b4b0f187859bbe1a1670d167197dcbc3f4fb4f9231313b91293077869fa975a85861af1246fd2468abed6e29a92c3d0d09986bbc39becfd59c848c9150fa7b22e43532975496a22d15223613ed0d4ac9f8ea23d7a4c9e7195b9154443984bbf51f1910e444b0a428cdad327dc3566f7))))))
(br 134
(br 97
(br 123
(br 95
(k 5 8 0x13f4544696e16e918aa748aa8c262953f4913d9312462aa91264194654922a5)
(k 8 13 0x255527b11fa98b52a4fa2dd2a970973e92ab313a5a95228c5a8951fd53619f8f18a8b521e4bec2a911f43c5bcbd27b0a4566650a724e7ea9452a44a316193ad4ad92aa99f8a514a5a8912d4a3a19c45294e5aa34309169d898a924f3a943184755a9294547551aa65e12eb52628aaa40eb2f1033b4bd8445552f33f9dc2554e21f41529312954625d6a1f5310774bad4fe2943f8f138ad64e0714bad4a08e2a57e81f52e9912a38932b50411f64278a756e0b38e94a7122e8e91d25d150e2a59dd044bd27a6ab28e89d9fcfaf10459d56a2549312aa7878b5087ced2e7d254ff3154cf4242974e931123151323891750d2a9753848bec97a3e9fa5d1507f4a94646d4387cc55212e8d2a447cca9112e29d229559890a5c7713aa710f5487548a543f50f4b946489c54b19))
(k 8 14 0x484bf0e2a3116ef1665a826228c9cfe87a555221d2e1224bbf547290ef1fcbf938fd879461df2712b0f3d92f0ff3f43c43bf52e14a4a43eced2f212fc27a8c909134861ef30b0a5452c861eef8fa741fcfd3c4a99e89e8fef33c61e1fb3d5192b28a90cf44da330f3c48da3e1c49151bf52ea724254829d7f1b488a72a4fe465462dc4853b3f0954d8accec4cd1e330f798b7264539468d14e122bf5ba745197e28d3228c53c3c2e91b43d27a69fccaa978c5416e954b88c8da4ba9cb34884da331b0f19383ec84958dadd3a46c4dc9c4a92747c9544ce2975a91f2fca19368cc6c4884bc652a38cfd46ed))
(br 82
(br 93
(k 8 14 0x1ef3b1de979ee5fc444c897a2c872664e2168f9ef454bc4ebbe77211197b83abdd159788726c8d5f88b77cc4438fd9d93b1e64cd1477cbe421de7bc9e2225e5fbccf73be627d08c952939a72f27c7d8a949ca2bf13d24bbe621e6a7424a6bec4d90b26d4e77a664217e779d622950ef4a89524e7ea7c84c7c4abbe96212a0c7c7ea7c8e93ba08379246d2d662ef9e85f21d2711798bcc9e8ee4bbbe5e4441ce774109dcbe8693cc449ceb197b9c439a763f67a1cc7e9df3b1de4f9083cd4f2f47c9f3bd2a42cfd27685a4e7ecac7d86f25ec639a4f197b839a541ce2a8d0c23ed1736a4d7ea1)
(k 7 11 0x26d1923622c979dbf479b4c49d1609e3bd2e7d5a97e13b7ea2c5a8c2d325d4e5041a727889f451afd3b1f049c9c8ca8d7e79c54519a6147414449dc856b0b1197d9195394611e99548a925679c6454c751325e2f91f27459414c44b91ea09c449e4298cac1664249c96a4f138893b4f424e4e549d662775a8fd234398a74aa444edf64ee2ea309551aa57ef7))
(br 77
(k 8 14 0x24ca724eed484951da48d15849093b64e29ca1a4683c261e9d22c2468b2528fc24f34e84ad4dda970e2475e29890912e89bce5244cf10fe699ec78a3b071e61c54644d3a978f82752a51a5e161df311a67b12a51c1c0ae714aa5ddab51da123158d8a12a4fe29d154584eddb0751afc2fcef069bbe6e9f8ef34e9679941918ef9dc24454ed0eb195f83e96b3d3b5df31838990fe4c840c253a5a9e416b3f4ea1c1d4814e8769d542bf2f83aa545a92a20f0979cfc2841d52af184c7c274f21d4813ccd34abbd2ebb)
(br 132
(br 93
(k 7 13 0x25e5f87149aa43b60e2d4e232a6451a848c96e979de5fa743be9629e7e9d83fbcc9dc1cf659a54938b3978b38f89d03fd85daa132897a74953b4ee152508f7310fe5ba4e264b5779a67ea5c1fb3b8fa4eb39e9414fc3bcfdb19a679cf45b9a67e9df4b1de13eef3f9fb3b8389d1faa927679a857e7d1218c89909ea5ce2fd34d6a1463b6431920efd4e87dc84a2a43190b52ce5e4fb4d2a87)
(k 8 13 0x1e67f22c7ea5c4b9660969583b4c2768ba8d1b7e9a6870b5388952ce322268dbc5525b8a6c6c79a77217e8b5699cc3e92a25ca92456624e5324e7e9dc599956a5f82d4a9879ec69a1eb309dc3dfa972fd4e49c3fbf44ba46b70fe51afd3b2917e25d6a12eb32d50e1951928307146bf488d34a44390748cec41cbf4890ef1538fd3bd0707fa9a0e49a46b72461faa383afd3b1f0a15b89d1464ecf33fa857e25ca334c4eafd0e465272320f67f24e4ebf03fc1d2a5fadd23150a15182649177a5c29d2347e32a324697a3e21d424bc1d6c31f48b4d6634c83a5d2714241d3a7324e2563612b1b83a456e3bcd32629ec9c9892f1b1a7131df070e224cb377852d46711669569a1c41e3669a4e44c954ba456aed))
(br 137
(k 7 12 0xf124ced0939529147bdca71da43ca378c8c1daf10ef432a4d353cc442de209a91077889f43a90e489c5ee262789c5da97048a9e1e22a3ec3c4553d47da687a9de2127277d83aa4449ce22d616469527d27b1f1522527d5ac3dee11a85a8c1332185a3ef72be2548fa45e2d376acc29c76a4ef75088abdca7488f749d3a4554629c4c51548bdd52bf)
(k 8 12 0x29c49e469d1ee1de69bb4f74b91f11a50a9d46b31da8f9ee126ed166f747e4e14158636ed779a6b50b5b1966919f623ef78c82549d76bc5a6bb0b097ef18f91b1e22d52f2128e1612b1b34c972364b89769adc485a63c483a16739f91f50cb71618fb4e96b37692b1941ed52bf05f4989927eed39876a4d2eb7073978a2c64b79593f85acdee1614cbc485a2afb232ed0fa479f64aca1c65daf72461da7bcac49a16768937b9dcf63b4f74bad447d291e2329e48aa3e874987512b584c223ceab5252a6a5e464195263ad84be1d51efb7bacc7da3e274930fe49bee2a24d177bafe4e91))))))
(br 140
(br 80
(br 117
(k 8 13 0x2448576a1c769ee7305190afb41ddad50d61b48d2762a0fe6d2140c6299fd229527e7da0e2665e6b7688f06139c6c39a5c798c624c505da638da44b08b0bb4e63b4c679a75eeb71f64084793b8da362a204730428db4179a3c7da8c11b5331a2dee1ac214c68f0733690a810f7a995340a8dda0fb3b4e64d946750d64da12f31e61612c8c33339a1c4ec40d051d7da122c2fb26e9dc1c35bf491a77097698c9d93b1ee8131925267090e6fd43a2d3abf0fe1bc838954f5e67f20e849e6bf1f6999179e86f7bd14e620e7da351d0a99361245c8bd4df6485f33d27a7b84f62e8fa8c8bbdcdefd1093f84bcfefb3f48bc26a6ed4085f0929d4814dafd3abb)
(br 82
(k 6 7 0x29c53bdc3f516d50e612a279cdeebf0737b8fd29c44bdd1629c39bdd2ebd1214ccfd5f837bdc8bafe8a4f47baf49ebf636bb)
(k 8 15 0x11b1f73f262839660d624d7f074eccc2f662598fd1fa518b799a760ebb42c3693a2fca35ec544ce5e2cd2a16e585773f2ce4289883ac33f27f1b5189393ab09473b44c9bac3335fbb4212ed458f7518ed3dce63ecfd22a76c4daa22a731fc8a93322ad57693a8b5f846d4e425da44dee8b1ee1ee750e6a759a8c8a909769ee971ee839f6454f741e2641d1525e129d5ea1c3dced438ed4f9275b84396e44d7a5fccd2716e85b4c5994ef70da858bf2cd1d3f4bd7bd14e625418ddaf707dc54f7469fabf22a0eaed42cf739af6363b434dda9523af71eebf216213258a8fd49c49d3392c4dda49deebd4792748c89c54a30699ed2a49deeb70611ce667b93f48e4e1e7258aafd3a9121676876a5c699fc7ea750e22a25e36ed0bd3f8f937aed4646ca34547e946ed107408ea3f507236f9468fd425074eaed7e9b)))
(br 74
(br 93
(k 7 10 0xf93dc4cdaaa2bec85876cc60e5151b7ca6c798f3514e229c993ee3642c8ebedaaa510725d022ccfb8e8811453a2675550c8d873b08a36acc443a4227d2f6aacddb091e68b84b51d6ac1c8f96ef74c8f904fb56630776840c7428a7497a763564627e2eed84929212d513b2125221c7f27dab3113e4ca05f6eb)
(br 89
(k 7 12 0x44c75922398eb246526aa24758d545a4c123154594630d524b9332c30f25e9fbece6a70b0c3d4e1226196139a9e6e25c7dbac2a5612163ac3039a9e3a91948751228b2648ea9d1ef70d325e2634c9708228d33389ce12424f725d860e63553727cbc4a49eb0c7c8f07547a8c3548f98a428511e41daa97759150d685084a1e5e779cc47dd689a1223af753a3d22ed)
(k 8 13 0x1231512ef70a51daf9398769449d0ed176ea3ee4a918a88f90f478ed8dbe4f327e8b91346e622751b8f89da1bdd2ea71f27d91b4a5260e2474a23a9bc97129989293ee3a7f7b90f22a98bdcfb26e8dbe54e4eaa47b87322a7b91b3dc2ebece69107bcc4e609d46df7134262a8b5390718675bec262ed839f21da6f425f6222752c3177b9cc76898bb60e3acc3245f63adee850a5288eb29509388a711e752752315519090475d729618a5244eaf709b30e3639a9c9d54afc7b9da1f676c85114e87f3b454a2aa70849e6eb8a90923ef31e6fb93a75222748b0ed4ebac4e9da974d84fdee7b1e646df646def150ed4890a54be47b8fb24cf75487b22c84a22454d67d9fc8886348a3d3aeb0f34e9da0d29d7ba5d86b7)))
(br 68
(br 89
(k 7 12 0x28ceb30c4fa447b899122a7278de779cc4b8fd518610ca550a3469cdd66187e9d4bd14e4f995232903ed468d759861a68b28d4a3cc85c747d9b4bd22623e97bac38ccdf612f1385bb451a42fd0972ea3a10b2954dfa5e87521dda31bdd228f176518438aa9908a9db0797a7a971f6a3758a32349ebf54ad5)
(k 8 13 0x46bdc98a3e7c9f6a324447dee7da743dce622ca3478fb3dd3aa50c34753a4887ea3c4ee363edd67ba754a3f44a49d7689d7dbac275ee7db0c619217da9426e2a3f4e64ea4546bf0fb3dd1d4e8bf21f134c498c85362432711669c4c3ee4e9d48890a2c44d151cd171ee39bec8b34d1e911fa7d8fb22d229d52af43e4f78fa62275f617e47d471d147314d8871f6bf28ca1a627dc847dbf47e8fb4ee4288a74999f617f1721d274edfad55289f1f6529cc3ed46811073f4fb528fb51b544f899c1cf723e4f97efd30890c1cf74c840a1c319469f7da75d6bb))
(br 50
(br 89
(k 8 13 0x146bb0eb5d81c5da5dbad468d0bd5d92128dda3b4f71615d8bb83911185ef1d14628dda3b5770943811e618ebdc20e874692f424a8c1cf78eaec1465541d0923af7a890990bb5d63dd86990bb08e8ab293b91ef775823652f761aa43f5262531d252fd5393712f8aca426e9910a873084996155cd68594c741ac53b0e5230ceafd7b8848855be26d32c28390997a4227c7524c6b89bac4bcfd94a8c4292f8a8a79b94747bddda91)
(k 8 11 0x9103dc879eef328a462a9d14e29e2622a7f29d463ec48c54f90833f8eeeb7baa46190f49cc31323ed3aeb9791526c265da3b4fb0d26b4ebae4223679c551d0918a9f2c311e152475228f4c89918c79a2d3aeb7badc5383b60e7ca8c51a9d0e44c4ec848f9f2a34daf4838f98f8f97d883a8c3b532184514ea1e1223f073e4a34d838902a311a06f8f9f68151aa413eed84876a1df628c872ddee9904bceeb0a1cf73083f13e6b90a75d6bb))
(br 123
(k 7 12 0x44d46bd09746847c7532b31297688f2ecbf5184b945234e625d1eb32da8eadd321d45d3f49e95794c7552eb0a3469312633d3f423694cc67a7ea3a8554b0c5497a29ca1a62b72f421cd653acce60eaa31d676a3ab710a538fd3b4eab314689889a8df259af51e910bf308a325cbba8a7a30ca72fe6e0e6a730ca0bf421c99a9cf443af63628cf345c7d93253acc8b92254af51ea5)
(k 8 14 0xb32ecda61a645392e25c9f5da945d9073ed7a03b966613ec30bf5aa39aed4a871860ed399b6123b5221d6ed30c75a123ad094b90910eeb5da641f684a3dda91599521f6bb244399523b5230912ec35384ba9c3ee3621d09212f33edaabb52cbc3ad095d87daed298e8a711a52aedfa24447accc37688e9d6f923694bec1f6bb7598622e8f26612ed97836c24252bb1d5d661aa43e536bd1261cd76a59ea8c5186aacd2628c9706d4894a28c9746acc3e546bd538758978484bbad1a12f2f14e3aa3d22b3116215462167ca3d22bd76c4c538930e6a748891294a70eb46bb45292315518bd1225ea9d522629b3ac7587ea6c7ebad0aa90eb799fa4f68a7d899cb53d3f63642446beca8a7afd6aa9576bf))))))
(br 146
(br 80
(br 93
(k 7 14 0xb094c909944ec1c3f52e598fd1fe0f3d276275e6bf22a7c83d9f35f4fcef2a32fb090ba78b31f6f99e8d32dc9d9fe0e4ecf324e9d98d7e730849d47caf4fe3e4de3f48ac241d636f926e27e362061298c1d7e9b0fd424de1e7070f7093f81fb1737d3c84a0f3f0fe5bcbc41cc6bf39829ea33793efd079d44ff072a23ce7a3a88fa8d2f5ec25020c642483a12634dafd3aeb)
(br 95
(k 7 10 0x2124da743f507213154e9cc0e69d4561247448d3a8ac26363f48ac264e7f1097ea2a226ed4564e11b133f45393a8ac26668b1fa20e9d4561220eed4da8c4793b8d879a0e8d07f39af62a11a8abecfd41dda4ccfb23afd1fa5b8fd31c1c5e83b4389b1fc73409162f51531c253aeb)
(k 8 12 0x12710943b4c4250ea310eeb11a25e163f54e3adda730ed28e261a697454ed75b5476899a0e9d849d60e67d0820a799a2a7383a7446907768799943ce133d27e31c1d3aeb3589d14e49dda1ed3a9111a41dda41d094ebad2ab70d6438eb26d15226236871f612a7047c4c9b7c9faed45842ce6759ac3ada647d0b4dc4c8a87e9f289c6dda874b8858fd3ed0b44dda730454484d9a7133aa3d220e70916eeb1f6849d7212129189b8a91553884a6d2f1323a759f61a6eb839234550725c4dbae12874e89d20e3b49d41d23131fa3f93d398599ce168a9074ec248a81d4698da5d1576a6c1fb1f1fd3a34c37a3efd20e7f76bad46bd)))
(br 68
(br 97
(k 6 8 0x3b44ea528da2afb10f789de3ec28e1ef19487f49c46df2978fad412ef388a1e7790f78acc26c7f7c87f22aa37d8970fe9d1313c86351bc61ea7)
(k 8 12 0xed2ee2ef90ed5197a5a8813549da46f15dc1c5ec3c3ccfd5d91142d6a34c7da744863e85ad4479e2b348c9c4e5467c8bb46e0e1e33388894d45fa1f2789fabb0f14aad47eafc40a2278a8d363bc87254bd10b39887479e2b30f11cd4e51afd231d1161f229ced78a6d4643c8b136971f213669c844ea45da9f5e851a34d34a4d50a34688f9da7d69bc4799da28ced34d1e1dad378a456646c4ec9c93a1ef311b8fbe44a425d0f1f4684ac7d36f15ac4c839fa244ed455297d841cfb90a757a11d23dfb29027a8c88a6d0e3e48ebf51e14679c1cf9146fd4bc7d6a1231511a7d9fb291da23e9728d1a7e9a68f222d559827e6a939318abec1471f27d0290bf49889aab29d90c1c27d2f6a89b16d8f97ef34ec4576eb))
(br 74
(br 93
(k 7 11 0x3e48dc1c858a88f18a9db318391b11d539da8123af17ca6c9084b9f425c7b77a743d8f99ec841d5293ecc4821294f5e6970ef399ec9ebe5021d5291f33d0974d90777a744b9668d95191c75e3091aaa1a4e22efb16e6a93b0713b099085449d90c1c2a32347d3627a4f5bc25024a48fa0ed513e5fa7622eb)
(k 8 13 0x1153e411f8da6df21370f79a5c3ed861da9b83878bb5f227483bb5d62367f22c0f198a6e0e1158da6df2a353afc519363cd2e1374b1e675c9c83c2c289d72909b4a63af14987341cf914b79a5c44d1a0a3298ebc54e09b34c47e9b27799e27b0ef84a3b071860d31f4da1621dde9721226e22eb4ead422cd353923267074e89d4b91b4cc5393af308b34d4e117094ed3c1fc8aa9c45a76133b22a76879c553b274883cd3b0f22c768f34ea5d3621e7b043cfe9d799f71522af910f4e9da9761840c2410b338493341c49e66f388a74244fe3cd114247987d9fd86914ec542fdf683bb5d6b7122087bad6e778ef78a2d2622cd325c871ccc30e69123a2528eb4e26f153851089a3c7385a0e910d389bc5dab3))
(br 78
(k 7 12 0x7ea5c6994144489bc64643c90bf50b1e24d89ebcc8309137134b93d4cc43c75138384bc25411a631c45d6b516144479a230784887a0f41425117590925d0704fa534b88bacf21fa84cfc999e707276799daeb90adc1fa1367e9a7414460e878e8209de7b22278a42970ef78a2290c1e1242483c851120e84a2290a7dd6bb1098d9762271b0ef1e290ac26384aee0e267090634cde7110818486388aedd6bf)
(k 8 12 0x91264245d64bca445875b54849fb294bacc438f3212789e73d1d7074b8849faeb2127ea5e52b516e24289a5d6a24289a5d670b10b41d1348890a450b14b48c1d6e0f189a5c41cf142c7c9e2d389a4566ed1e21fa83bac354824f5e22c33d40c256a2cc83bac858eb83a12bd4f83cbbc779234f97f072229097eeb4d9091db21444f14caec44cf20613c56713458f11e678b0d2e4757609b84aec89a5d7a10784aec699863c50b34e26974c84ccd343c744bcea204f1948813c67b09236879a64b89b78c4d6a23634e0e599847996643e2669bc43f49e59a5c899138387e9a68f1ccf159ccd0b097a270f598f33f52f2929659897618d389bb522a7)))))
(br 80
(br 152
(k 8 12 0x2fc8f17f1b1f6d50bd478f928cbd408bf6aa24888a9cf61207354c4c478bd8dc7c47869c4ce73d7c8a92127f2a24491b9ea2c9e88d2463a06d39cf4bd84a8df6a71f69b8fb8d8f323a5b51afb6ac542a2eb2424dc6e0e0735fc6c8b91539badf629b1b0ea5151b9e9f49088151af612bb1f6479156a85157f1317ed53e86ac55112227dae86ac541f4a35f953139e89aabf372bf1b0fe5bb563af71aa2c251afe26047b4d7a28d7f137c85e88d49cd55f8b351c4c5e97e5b9175dbac3991e6aa45f62dcbb204af9de5d8955bc6c4bb560e12ab70a383aec2ecfa9bafc478bf2370717f1339d342ecbf3e8734888da268b9cc699767d24d8441d6e1d651c1d76177375fa1612ed)
(br 158
(br 132
(k 8 14 0xb3236970a52ce762cdda23c9d46e9afd10247be4698bf0fd9d8a91fe66a197abb4091e1a6bd8d8b0af431afd3aeb23e14ea30fed305f8fe73358bf27d1d0ff2140aee6e267170456a66b5b97eeb1362fcfe0ff215bbcd3a1dab74d424c9e24d7e5dbf4878bb2f4fed38dc1c399d624c7e9528da9d162368591b8a9cd4623c75d84a91d6b70c63f87328e0e21e2a2048718dd6bf4e83f47f909358dc1c7ea944e921474bd40bac90a5e378635f9153e4476beeb3f9cd76fb0f93ac39a8c9776843a8c972a54e25f4d41ceb4e8d31da25d4e73598a312651bb446d1651a9c75a757f13)
(k 7 11 0x938f741cfb909f22fc8daedfaa51617ca0e17e4f8e6bb11b49d16518fe877dc747b8a923df2127177e813efd5d953170bf1fe4e1a51d548695bc55f60d5ac8d352c5457e8269c740e6bb3e8bb528d52ee3b2183bac69a16152fb22ef78e875becf711e9d1d6a313669a5c859a6b31d67b936bf909351da9b0bd7694ed31ee4cd0f53aa5f313))
(br 164
(k 8 13 0x21721454d512108929622bf7e8a797e59c45157b911779210d5488d55fc55f72705ec3c3f57616f334ec1e423f48f3544ccf75fa744cd3b078891b274d51da3b4ca6a93b0717e23d6e4ddda5e9aa3553afb8abac21e8f7c84e94e76a8c75afdfa1ab3b21c4e9aaeb7b8bf42dde3b41d6bf3190e7d1d68aa162eddb37115a094f1b13a8a9dad58385d8ed14d4890f1532cdc8aa3c5f90e75a747b9d6d505fbadee27cbf8ac6df71d2662fdee0e68d534d514e7bafc7baf43dd7e9d908f31e6a742c1f57ef71ee9d8890f3ed0b065598eb5fbde3a49cd307bafe6e8d851db5aa8d0ca1eea75fa366ac744dd1e8daf45384aafdf69d8a9151ee85c85db13)
(k 8 12 0x7e9117bc9c485fa3e62a3549d88bac408bb328a34d86d11e0db4d8dbf48a9d69d1d649d3345946ed5fc247ea2226c2672776afe12ef08da831513b110999fd761771717e7d4ec85d62368bbf41a74d3f6371f04d4fb1b7eaec69c5422e91aee6e8dbb4519de13c7987f3acc6955b91f48d1b1264ed173987f3bd0f335fa7613070fa539ee3dce66a9151a6b0a0f097690b117455ef2114e7b876b4e2af95e907424426368abe44e5357ca2af708b102a384bb57f13))))
(br 152
(br 68
(k 8 15 0x30c2fd463bd16a51164b9a6a71de6990e6193628ca79ca4e15f8fbe4f74bad41d697598fb51893bed6b290fe41c79c457644c9b29dda0fefb8a81daa75fc4dee20eed1f63be668a9eea51f27b9f676a8c7ba0e26a717da9e363dc1fc5e9c54efb949cc8790f5990f5388d34c6985e96b6f8da66ed053a8c75a5d1a30cfe25d371f7c88ba94768ed3189746acc9388e9c4ed89ad5ee474ed1277698c51a345294e3dca75a87bd0c6323547170a5938ff157da3c89a0e7d844c7c9e70f4bb0d4e136975e8fb1d64d89b53c1d761db13226f92ae44d4efb07f3bcd3438a375c1d6a810455f67ba9d2251869c1c45546fb599070fe8abed761771d12e4dbb41fcef8ebec18c7f8e91388bdd6ad504693669a9c4a8a350c4fb4ddab311f4d88e9c48d7bad62614349cef48986b311d38a9a44daab5878d30ed519765aa6e0ef1)
(br 74
(br 118
(k 7 11 0x11b08f5a88f598a35fc4c12e8d14e2ba6cd346c34d665fbc626f922a2ed139e8a6ca4d53b875ca4d55fbec518f15aa4e0974dc6d6e5345a96675d853d26da624e0e6a769936b51a6b30a714e9b51afe262dcb52cddf09097899d6354bb3ac439d67fa889dbc48d9e2b513e3c57ebb4d88dad4bb77848b54489371b11d6abad6f07)
(br 93
(k 7 10 0x3c4f91aa77c441ab3d529d646e2afb0eaa88fb8a96511d77cf5158d9334748b94f216a8a72d5e3072523bcfb398354ea0f6ef94d74fa46cf12c27d1170f98fd4d023bcfb3ae5249ca09a6ef8d8999a71f789767b09)
(k 8 13 0x41cfb2127d8fb61aa43cdd661adc519a63e6565f8b5408a0c25113e6361f684aa5aa26de23c48dbec3ec265216e2ddf71b4a484bc62a9315149d6a223275988db0d5253c889d4b09159eb0d6e0576191175aa454a957e2a42fe37157d82baa4b30813c443a3d26b511722a8d518f10ae78a8d52bf89bdc30c9b8786ac742997f11455ee26c30c9b8daa5f227b0923679a6de246c1cc8fc75533312e54cf487bcc5f8974685f9cc8f35552f70a934c9b3567a2a29e9375f8ebc62627a730f151a1e9b21e8d84dbc67b5f0feb70e626de3511e2a886abc67a8ab4e0e2d4b70e6619aaa92528a9aa77089a2e73a2a5250cb7454a91ce362bb096aafc399aa8dc1df6a7)))
(k 8 16 0x122b31a6a52366a9e2354f13a939354f19ead4488915996b291071266189b89d7d358d879c8478c4e1e6988b0e74311639adc17e7589aa4839fc3c62683b4e662270f3cc244a95fbee521a6a51163f84dc4de2b508b8488f226a290499a1e817c90f41c45929a290f34e5f1378aa67aa711d7d91d4853327a8ec6c8e84d9a65bcf642d53c60e1d43aa5e5f8eb94d743c63e5852f94af423f53408bd04f92e3fceda60bab5a089f26d7aef8d8388fe75aa47dad6522d45ea531f78cf612bb02dd5fb0c3d1112778c4d6a12f130973c626b5113af8d53c6da3c43ba565fcd4b78ea454e11e4b9769597e71528a723c47be430ec279c3c7891d3c54f1305757f1b3aa531154bdc12eb3898bb838a727c42a6d7a29c26e3e83adc4ae2683acd22ed)))
(br 74
(br 158
(br 120
(k 7 12 0x1614b90e16b0b77c745490b21f2341d6a126538d64b86b699f56713049cfc972cca1be4e21773f2cd3213643a5cb33e6c204a4d6d376ace262ec5da5cb37792f05dbbe771b1a64d90e12e9b176719dc7e0f09)
(br 144
(k 7 12 0x294455ee7cb0c0fec387bac759f28d8b31029711e40be459976ebb0c2412f1f4d87ca6d7e13a3991e7b1e723216975a84bc2c3e54e44b4d6713052aee161767b1e65b976972945d8c3106c2b384bbc8984ba9c9d1e68daee122ecb775c1c4796627d762ee160e65dc24eb1155196ac33f92322444acca52edde41c4253aeb0eb4eb0d6efb)
(k 8 13 0x49df6a511b779ee46e0e49c52b545f9df1b7dc7444d0b3ee3b29020e87d863a7314b1f7518e95189a3ce240be411f4b9d647df35111f4b85dc7df216a26d771f758730a7399ac5b9a67d0bb4dc7e0f614085dc743e63f530c314e8f093bbd76539ce9b3706192e8f8f88a9fca31de8fb4d2723e52966bb9b8fb1de970bb77ace52294971df078dd0421e973e54e3acb3768409f46b2cd1b8390b14a59aec4b966ed778972cca512e5dbe4549295dbac2cd0a2d52eed8fd84e309)))
(k 8 14 0x8f46cf11222a5d63cc9d1231b61bdc90813b3b8ea2ac37b91b7c9e30f12790c2c2249b295e6275ee112f31152a4ca2a4b74ebdd868e8f317649d6a23d664749493abf54bddd7111278e8529d67114a7589d61c843ad27a691b8e8b74ea462afb06aaec9d0fa2d53b1175885a2a769217dcdc5a9f71b1dad58ec1c8a8126a97bc74519eeed948459f66189b42d4e4ec552212ea71f67b8892764e42d0f918f33dd2e83ad449885bdcf341d4e4a4734490b76acc939aabf908f9044c7e4ef309d12e8f5a865075a7a3d6607548d3459c75521d6a95fbde2222c7d2743eacc96a9c4ead425cd3599295abb5e313))
(k 8 12 0xf929442dee49df67c84590abd20eb59cc74758fb41e3a1f47dc76527ca0452986295d67e8fb1f7071f6d58e8186851a66147a95f351044d1eb54d9d62758617a5aa6c45c7ebed3aeb0f70fe77bed3ac33483be1ec313aeb0a7274b53184ba9cb54d8ed69c4cfa41c1a4ed318bf3fbec26d6a59bbe3a3bc4d9a6778ef3ece71b061a2ca38f9277797169a3c85936698c3778efb8a754b210ef8e83eacc38a164dad6260e20faa74dc4d86f1)))))))))
(br 120
(br 98
(br 124
(br 137
(br 84
(k 6 9 0xae96a5d2b43f94ebd1265389f13f3d126ad99b5c1d4a2875999333f9753e4a45761e22e67315e9f44ccde25288a634d262f71114f55f45cccfe12e45af442cf445926ad25222c9398d361ec3)
(k 8 14 0x1073ea3495069a34bd378bd28a8d76926a726618f254cd261fc8576aac1fd0f31d363b4768aecc4fabd4b90f133ac90f3ea2c4d931494fac746ab434c69a6c7d468cd3b49991176898ce6ba31e4a8d55820f25ae91fb69f4ed5a89f2d416cb54393b4f8c321cfe21dee1f53b1862d5268799861cc47d87a2c3347d4f936c756a044b98e3b5863e88b116266cd1f58e9f0fa4f926494ed31d0e975688f92f638fa9714d7ba6c3b5363b52ec30fa21d5a10ead445daa6a4d6a1b4638fead1ee99c4423d6a9318e999ee31d26889f43f89dc6d2e4cc3e9fda6ed55a24234bd4587f515217696a21e8b1a6a72adae0a6bb57b214cc5e83c8cf214cddad325c2b64a5654e56493998a6c6d33111216b233b4dda7f033c953356899d657ac706976ad50ea1))
(k 8 11 0x91d1448d0eb510e55a7aa697b2114129cf228253cf52a3ccab2ddef0f1123de224cc90c6cf78c8a9152bd1eead87b0c1f4a94b9a61db115d854ccc4ec878aaee3e25c10ead2a5173312691843a4e66bb1524cd56d38388d11b2b2b4a1aac5b8c324d5a8b08b2e9562c2a6cf586a987b5c47d3330c4cd02ab12624cfa61ab418d1a5b98649a9e1e3cc892dc3cd1699ab40fe819993376aac8d846aac8799a9e0ecd))
(br 118
(k 8 13 0x48adcab14e5b956cd0ab4488924632c32762ad3b9887915a55a269a2329159c4c2dc2456e1e49112697538a155c659a166f713e2329159b4c2269a5365a226228ca5e270b2621564bcf756cc6321a48c8d29b508ad034d575944d2e9183fd7e629b03a8c71b44d4e4fd56156d348c9756b5cf216e59846ab4f3590b79f9662ca8511b21e5e7bab6631948c341e63625c3caee4613e27d17332324fc6e2608799a2c972dcab2d48c8f250aedae27c89a9c0e71b4cd22b707f3caad9b07)
(br 94
(k 8 14 0x10b2430f034c1d0e1e7157ba6c4888b29ea6598792a420632f7859192a425d5a1bd4e12f3154897ab632798793913590891a5c9d22a8da9eb2791314d516a983bd42a65e8d9221532f7a93d09aa74f254bd4539665691525e5e165429e6424d5ef1987b0c4d8c75593e23c9f54896a43590f3394a52e2b2a114243c5d063cbeb26f569e441d5a8109b2e89b0fe7d2455a1a4914b5294c69aa9123489023e89131ca6bdeb221f1541ca6a1e9754d3d161594c54d54a3cab1598a87a9a4a9a6a0e9f0de1a69f48ace6607d4592e379e4a68a6ca52fac879262949f68ea909722e0e8153854a2c9713108f29cada6c54f21473cace3248cb30f2979487f22ca6a5d530f22a0de7925aa9a6bdd8713)
(br 136
(br 102
(k 7 11 0x24a83a7c3d5259490779892ca53620e8b1eac34eadc164fa56d864967e83aac30d2524b2394ab4079a669fa49a412f0f92ca448e4a1447599987195b8399a7190949651a972662672d3ac1d4e91079ccc8cc948c91992aac8c8f683a9d1a4cd2529a92aacd2a1)
(br 97
(k 7 10 0xb524a869ea8ca469d10e0fe87964899ee87c65569710e21f253bd13948a7246ad2ce322dcb334a443bd133d53a2748da687ba5d6644cf7568f72747a9fc87a267ba5d56891274cc1fe9a5d8992d25f0d0ff1325e99bd5eea9)
(k 8 13 0x102ad2d454a542ad1240c84b1a8622c44ad5e6f70f37b90e548948977b92543a356621a9510d496923ce32f75b8524d29d2b48d29254c356a911ee548ab928f741ca95383aaa4890fe695a86396b2305999c1c1ec69c1c972ca845996a690ad928695aa250e1a7071565aa5c4b8fe5a89f5984da5c7f55a243fa664b556a93e856a1aa6ad4a729b3316653a7c94a325256a25d4e25c8747c9f59a35231309d5589d5387d29c999fcc710e8b569295a85996a69087468694e92f44d5b291133dd4f19488ad27cab037a4c9f21d5a55ccc558874687ba369ab5448b529b333dd52f514e1168d56956266a91522d52eab2ea4234c5a9a65dc8d1b15a448ab23244ab60f3343846db52d1530d4a8a909f99c1e26d7)))
(br 148
(k 8 13 0x2a422d3330d5a538639174d5a8a693e9111e53cde7959a345aa044cca7204a794e5acf5ea03c9bd673329c4b98eb58989f12eab18ead09126c975b95a6f11a48a9d9b0b11aa695a29a9e93d4acc5362a454a7c448faab0a929cab3e9234e87d26d2356a045a94e16a59d74ad3e89b24c972d48a92ea70d22b68a8cacd228d898a92acb70fa4953a48d5a8108b25e5e4a8ad12eb512ea789a35ae12389a7a7d1253e92b4651329689c953a4c46b8ff2356a044644596713358ad11677adc4969625c6f89accf28d6181372392986970c34b9311134bc9502ab07f4989f1fe4644ab4468b724c8d3ca9d9b0f)
(k 7 11 0x13f53bd45b956cd1ae669524f49d8cc3c4867a29ca97a8559527d1562d50e9d1338c9533d6b9333ccb72ad9b07098bcd366187a9ac7abdccd0f59794d30cf57b8ab12ea766d2430e5e0b3a1b0dee2acc30794ba9d9b1987829deef51199991953b36161e491a662b27953bd45a8d3558b543b5c508f314f29ccd3e117233cd335b9331333c9f5564ccd353b360e8d))))))
(br 84
(br 122
(br 94
(k 7 14 0x3e986791861be66bf2769981647d849871b4ccde91a8c3e899c4c26e46a33fc2c2fd16618794ca748aa62839154ccc328e1e8588ea528f41c1c51e4cd473e88f37c5626a712309f91c1d46bb13350e7e87929898a30998ec3c94c4d2e16437a3c3784bac9f42b27f3eb0e2af7)
(br 76
(k 8 10 0x2b62a7f10f3295a931663e95aa71152ce3a2ce529d091aee1a43c8d0fead8a945888a714e5d96ca58b389ccc5689ec8d153e9fe527907b14e5dace7a0a759c762a35c5d9ec5dace529527a11a3eca52e07d37aed660d2b31668d0bb919334de227d8aa8c86a2223c3ac369a2d25a87d8ecf489a8644cb528e9f294b86f1fc97c343f8de889f48f8a895a4f1510f4996f1d0b785a272909d998b2a9b4f94c4566f7)
(k 8 12 0x10743c83a1e9d42c87bdc8590b5190f7ba348d88d2de9e46d86103570b3568fb3308d3e94d59a9c29aa346ad61630c48c91d35867510a14e7d2cd5a07f619648f0deb3a6a36262749191298ab424cb7a69d613290b5498b73a8b521ea746830e2b0f0895a93b4cd0f59c2d465f85384f49d352345443d2614ed325ca32670f46ace262d45aaac1d54e5a966b727e9890a2cc41a6a3421662237314fc1666259a141fc6f2dc834d4687d0459461f3110f3d92f0d3ab0def1d0e223a934a8bb3e8b72acb307f43c59ccd567d13394a2c4fcfe8789f9fdee2fe66c34e851c2ca189d9f8ab44bdc999232255b294087f0be1233e9672945ccc3dd870f14e17659ca4ab998895aa5459aa2949338a94b44a8d1a24cf708b50d0d35d2ab70fa99afceb11)))
(br 97
(br 123
(k 8 13 0x11d07f94a222527d8a9297c966ad0fa1fd5a57c206be7d8e83a90b1d17452d5d5f85d3f9f422d7e1170f379293ccfead7ccc4276224cdf2122ad1c438a757a22287a5c9a8ad2249d88cfc9e97a2455af9a18f9044d3338cf5f23cca3c4e3a7523416f5d469293cdf2ad9884eccd3f22614f1199935a1c3d671921e9783b96eaccbe820ff278283fc9c5693b2f8894d0ea7127e13b2f79a267b24e3ce5e9f90f4fe76972ce3b0d)
(k 8 12 0x4f44748d87c642cd31829313e546ad226415133f856c4c89c661e089a66128883e9ecb382ab4212b735e5e8997f1999a741f31917e51c36361124a6627ca8c07597cf52e7cc6c4c41ec81afbe4ff338984155a1471d41513310b33e62651c64146ad98859c4e33292621f34346e3286894a0a5ecc4869134d256f9085379264cace273d87a9c49e0a7794e05d1f626f923a1751a2341fed6779760b314488d264bd0892e97af98c87ca0a4e9264149320a9d99a2c4e84cc4d054991353c3c2f4de4691243cef49a8c44d222265d8484ddf3133e8f9235ae05b87af505989fd5a1263f90f0ad2e9fe264dd2f12f499947d51a661b15))
(br 107
(br 93
(k 7 11 0x11926488c7c988569e47ca556e0fe9528d264f456be53212ab7264b528e3615b314664709091d35262cd1a47c979463fc8d330d0919fe12274b522c4f5f2955b8931e4956a87f4688fa5f0d464868658ccf53307)
(k 8 13 0x3e4d52344cd2ab712341d463e6262cc4a55a7d469561465996a8d10951a7e3e8921e56843e52ad998a58f24acac3c92b0f056ca61f1312a1e495598a6c44f908ccbc51d361f2956ccd162cc28ccb194349e92a12b0f2671394ab532434a30e25d27a1fe0e4a48b59a548a93221f3112a51c7caaa7b1394ab6129326a4c899cec7d8aa1a2dc8e92a931f4869291671d8ca661e129899fc59a3a91a530f1325092a354995989956cce129d2524cdf28888ec34f94452a24d0d3e546354b72642369a4cc363613d7c966b724c4693249a5424d5a59a8e1e13d98a2ad511a21e9959c742055a2049387ca51113246849933331270f56be626a7))
(br 132
(k 8 16 0x2748e843d1f1265bccc6e2fe226920e814e81be274d5ea84275564c93d3e48941d269513a22b2f6a8bf2ce3a5ec648f897aec1760e2ce3b1f12a51c55330d11f4663a24c892ecba4e91f1235da661a1f2829053fa4c4c6524c60a8111589898a2b1328c98c163ed517625494a7a8a974fe99568a305da16a321713a6a842054e28cfead5ea6c42e3a1d57a1aa2265d2fd7a2328997533152244ca9c4c62a8f9295184c9316ac543fa1e8f86f98ca626935691d126899471586a440fe5d8887f7c90b47ca7274454ba7f828a310333274a75f8829de98a0f331fc4a51144a8d761fc9d42d5620b1514e5d8f93fa2729025c9b2e9fd5a41d773d22a2cca38f9768ec35321134dd5a4d66248e167f1024f5154d60e12f8ad6626a7262919317789ac54aca6b3d83aed7a7d)
(br 77
(k 8 12 0x24cbb56cc42fd055d915226f75585f9473142c89bdcbb5e9f423e89123a2aed3e2ba87a8cbf274bb0f989bdd7a8b04f42e8b24f4fb152521749b9f62b5d899fd5a43576990f9a187b97f1f8ca1a3cc9315a8120a4160ed517e41d46bd98882cc4f905b3f9a69922a98a3ed52fc5662a5665250e320dea31030f98af626a70f788a0a29c930f747d5b1127a2649356ca6263bc91c4e3a3dcab1ee2b60a932f66224c499d4859767ba661ab5)
(k 8 14 0x1ee53cc5612528a9125d44494912b3098c7d0b828538ff058a87f29c3f94f3194ab4416665191f42d3322269a9c9d1f20bb053e6667f56a7c8590b12e59bdd158e87bcc6527c8f74ce22ab13a09743cb643cf6a709edad2e7f56a6441cf915b154c4fe0acc3d339ebe42b44bacc5494a5e10fac92c429bcff3153af42ddee2c2f787897c3d0b27e444989f2449674799898942752269ef78c90b0a7269413abde1a22b19434448ea952fc4c8a1224ad8888aa663256447d34b586bde4e12e5fbdca3a1e252ad4c8a6a1a8ea5298bdd6a1aa55cc507156f90de3e9425f95b15999fc559aa8911523e2bf3147e1e59ca41fc6f94ccc2ca6625e3fd362a1673394a655a0f747e224cc878b399d1416692989fe52ad1ef0d5aa4c86853662f95693e2528fa6240ab5aa2cc3cd4d8a9194c652ad4683e65224e2aad4ca9e2691))))))
(br 86
(br 76
(br 102
(br 68
(k 7 11 0x919fe172d107a3a47251269d89341e8e1bc9385a471920e31c919fe1643e4a24d2342e134d10944cfe16c5d8cbe47789334e3e34c69bd64625cd308148cb63792e7f898931764b8fe63c8e1629c7786b2aa5c7f87ca43f9139c90b23ed3133899fe5305)
(br 78
(k 7 10 0xd795a12889c41ab19858bb34c7f8887f87cfc4889f2da1e1ae869c48791f466665f3fc8c2268da67059c94d9285d916b72667f226d38891f22669a46d58cc1c48d274647baaf2f38871077a897479927219a6593f85d27a711643c8fe24ce25f1f61e97)
(br 93
(k 7 11 0x10514f50e47112465665a47d23a0c3448d8e21a7121c7b4b8553f80bf4191c34888d583c946ac64db51086a227f0be7b9f911425252a30d2a26ac6646106b729c546466993f7992544519999fe0e61212465076aa9a2131f247197ccf48f891c94f5848971ec1fe86f58882ca5c7ac8e1648c47e470b3e63329)
(k 8 12 0x6f44479a66698f34ccd33dcfc4f89f16d37231111ab1999c1c8685d18e551b6a229a551b67a94894a3f1369a5c8fa163bd1f4584463e23234e3e6d85cfc2864e4a61e47e6669c8c4ce3ef93f85d21a8ca569e9b410f514f4db1f179464bb294ba4c839f248894c4c858ab889f2838c344cf7333f83e8a3a23133f8791fe3f076988ca16932a29ea53132521ac938fb4d2ea7087cacc7a190d464639e487a3288a1a7f093bd4a2c64a8c96226d9f92d119494da4650d2771f44cff514f4176f22c91f50e33294b8aeaa29ec65f2f7))))
(br 122
(k 8 13 0x41c92a1e56497a2493a76128986bb4c8c8a1cbd133f9a69d296bb88ccc1194ea1eb24cc970fad389c2c9794b88848cfe871164b9a621a9b3fc4c7796e69cbe9a2467f116435369513a459761f5a74b16e779a72fa0c548d92a2ecd33be964fd15978a1c6c53da6a1c8e1225c3fa56162cd2734c8ca4e69a5ca1955939a6456667f89ca40ff0b0c30d16e43c7f2ce1715a68972cc2f96e4ad3353d439f9670b24a2cd2742cb7a7c56524fc99d3c4fe6689d9c49e4a8a9f493a5f0d1120fec326c9113a5d8c33f9ee7e17d2f4310b26685cfcbe87ace22f7)
(br 132
(br 67
(k 7 13 0x30d4d45489a465b1294f51589a462d46d4991561c6c4f9861b5273324630e3699891a667f769194e8ef23277ccc8a9672749a2c3b63246dde0fe49c5489bb449a271f938ef47e169713348e3e4f54d48c91a2315246ed3f9193bd132270b0b71f44b1c79a4621b2347d3648e1635441cb399a5e91d6632bb)
(k 8 15 0x21a92a7a8285b899fc44e522753d1fe3e226ed2271f4f64e8590577a5c44885cec76c9d133fb1c4f47f8fa1612e5d77aec223258a897555137681fe3f4116124e3f0516689bb67ad308ac7c8aa3f25435199790b14d3fc54164fe25c59b4e8a8cbb4698d31f24b9fc25dda499c6ab2989a4449e2691a3627cb714c93998a6c9d1b13d465da17c6f1ac9549ccd1647d1b11976c8c8ca863b64f134b824c7f92ca44151217495415271f0972444dd33a6a467f89897122b38fbb5a60ff3312f0ff05a1849cbe671f12e3fc6c3d92e3fc8d76d71a648d1f6392634d4e47c7c85b8ac4c45626454c714d83b4e7a790f99ea523e5da8a93741d2369a54fe41c7f31c3e63f050fe955da6c5381ad6e9d1de9345889a7a1ae4b291deac89fa768649ccc8995986c54fec3))
(br 107
(k 7 13 0xed41444e3e44e530f226919871b13d87893838f989ccc09524b1394c3c2cd4d3e61e4f60f334990723294a453a46c2b248c660f3376a2c4149191349c3e5221a48e1f3d1f31311b43cfb058f92346c82a272776a5c127118f827b137686d1fe3e7d82b4c2cc0ff59a8a3323868514fb1f8288c9a64f0d34b86328a4f43c7c4bd598c97c4f505699fe0ebb)
(br 97
(k 7 10 0x29c16f0d979de24e1e8b1132263c8d63ec3e522329ec3d0544e6621a89a4444eaa1561b5910d939de7d8a9fc878fe49cb71fd130b794c3c4e90f4bd1650cff119283e68643d66918c84beb2b522c4be9a910f68a9fe1af7)
(k 8 14 0x47d8e45bb4859da8a90d42cacc5486c8e7a829fc3fbdc3b61a43c76c36964365e0a6a867f88c94599478ac645e67e59849de69a5355976c35ee9118e4685d0f64b964fe12735bb47f23e3fa66931ee3fad44492f4991b3f893cf5da9705b3688aa850d47cfec72a87b87f49dda8b31c4994f2231f7b94f47d2776a5e8a3dcd31da8b31c83a2a41e8a3b48fa1f1524a3de227c8f994ad47ca2ac734caa7f4d85662a7f0acc54fec7034ed7053e67a3e5598a8388f793a174f496521fd3b24f3d24e69d15da9712e4a61e27da62d676dfcfe9d3e8a6c3442eb32d24a9d24eb09272d34586850cd32cda56192bb442d0dac81fe8e49ab32742ec3150971fe167c89b1fc48cf9534ff4334e4b2910f8a8ed838a73b4937c9230f776be6861270f59c652313))))))
(br 68
(br 118
(k 8 14 0x126f7093a67493f94624e972a92724e972968ca8e6225c4c53e85a8c50e3699a4e7f025c7f28d1a4fc1692d33e8a6a86930939649398cfeab48c4c24c524ab3fc4e4e28d138584f9571369831a4c276a19fe26ab4885254d3f87f4bc4c2864e4f63f0b0c72469da8d031943c247ba220bf7b94613131c6d333fd0c5f88b3fc9e26244a30a340c2412fa9abe8b988a19fd22f78cb0c8987f0fe18e3ea3a193325c7f0fe459550925e912a67c9224be12a38c844d3e49ca429b134598cab16a27cff05938632ac4f4fa8487f2ac9f1271f98c15a6d7)
(br 106
(k 8 14 0x10b092bde93110aa28cb5988c721e4fa8c2ad6a27c634598f271470b252889fc42d115593d2234982b4cfa49cd32472d4547ba4e69cc4a4c445590b49ca5231311527694a0b1f9383fc4e16157111114c63f05698bf10744e22ab23e8591f44e52934891f0e224aaaa63332a69dc7cfe85a042971f93a171143c245d913538a727682c7c42647294f86f438d342d1903bd274bca61e85845cce0a47d0b23f29848e52611f0ff3382cc4779073fc9434e3e85c2502cd22a8884599b338c89dc65111558895d4cd27298790f28c8d93d4c61ea71294f4fa43d2798ad60a24682a044163e8ac4450e46aaca612d7)
(br 124
(k 7 10 0xcd4249994d41612d7146c319a334ab899ae3dca317481619fc21e99a4d2243d3315499956916b8a3049c3e2646d7e1145d7ba45861865d66c643794e0c663c7d6a297250f747e635d2da47cf7aed0cfa2ec3ea8dae8d)
(br 130
(k 7 11 0x49d6b312163f887a5c4c6daa3469492ac88a7da67d222558d33bd264c50242c7f2163fc7c99bbd0f09034e2687a9c43d2740ad6621fc28e5a4b6da8d27aef29ed33e89f28669a4c50cd398a0612d707d426261fc46a4e620fb1577b0c6998630c8fccd31499472624a6129330cba4e469cc502cd)
(k 8 13 0x48e92989f4d710f51b0ca38a33de160ee378fe34cd63ed9c61d0cb389bd430cfe50d557a829cb5438faf507f99b361630c519f43fb361e4f416cc72eca38598c619ae710d79ebbc669ae439867f19a2adaed384a0434cfa42d1f4a4778ff25848630b528c5f146c3b2ca4699463f8a334c7f83aac5a98e52d461873f3fa1dea24aab0ab4887f34cfb130ab488fad711699a96244de4f86f1f50e1de69d2c7d55bd44a4f33e9ae34cef1464898cf34991f3bd0b5450e50d3324e97c550b55c243f8f517e3fc9cef8a8899ea7f7bb0cba14663db41fca3b694b929f443cef51b0cd71ee1fcc71eeb52f8a3524519ef4d878a8cbd13286f717621d474b92bd51b11)))))
(br 60
(br 118
(k 8 15 0x2ac12f1f6989785a7c4b8d313131a8c11731a2a5d1a25cbf12e7f55899d247ccf499a96939a73120e42d2f454fc4c85851ced0b48e3229a0f7274ce927f099cf499a4f49535453fa2c256533fa5c4ce164c632a389a1c4563285850cff5986852d6f1f4645bc36120f9a1c6428aaeca48718d4e1fd7a18d573189a4434cbba28f748923638bb226d328cde1ec89aacfe14663105989f2c78f891a267f28a22b1348cfed32164c50991b1d3e9b20a7ca0ea18972ee4613e7f24e8b1452aca2a7e4e978987f22cbb9995f1763fceca5a36b712331a7c93a7eab06327b294f91355c241fd2e8a8ab2ae9f47e63056987f0c71f23269a7d46d70f91ec9d3f8455313e6367f4591948c466361fcbf89be5463e51528698c6450df22662f9fcbf98c4deec3)
(br 83
(k 7 13 0x1ae28d87192666190f6badc6998630c8da1ed75bc141223ea2c9f899136b98617d0f0be87d6434cbe3d90b44d0f4bca48990f6bbe4de1a6d730d6e0c6a31362fb4c22d2e839f31330c4ba263e63e22c6387b5e228d2627a98630c61c64de5baf47a9ae3dd0f619a6504a18f734e260bf5f4661f2913643c166224488a168722282a6e0e43d09137131ee46546c32668993d87b5df281)
(br 93
(k 6 9 0xf94148fa3431c9b3793b26d164150b0fe3e917076ab3442e521163bcfb155ebd44d91622c7ca53254cd1a267076ab5c31d3626d0226c97204839ae7b2168ca1daa0ef379f48ca1d7b09)
(br 78
(k 7 12 0x55c24a1966c30d79989b8788ca4b11089925849fd0f94c8d868111f35c81848b73bd870510f13e3dccd9a12734cb3898d38392c89c4444e2a44e228724688a7cfa12593a325bc5421e321ec7d3f96f332330b0b78a87f26c9196643c7f31ade4a06e7f21eb7aec7e12d5)
(k 8 13 0x4147aa04bd02fa528d2f5ea204d566ccc8293d48d0248c975e94944c43c65ab090fa6b87d5589b35c4d9af091364f9f60a7c899916488f9564fb1322210c2fc4666f512ed74687d08b4d922525593ec4c89946d70a3438d322c6b90c974f93334c8b3d96f096a811733488a3ab3333ec4c4c54d4a4519175999a82f513b48cfa489332332343844c863d96e912dc257a35d051aef91313d946bd082cc4862fa35871511a20516234de15622c6f94a3445af5ea1bc8b668bd12e59a2a8d3e8f522a7c8f7130f643d05988458fb137cccc57e264087b253433cd1388843c4df244dab253f897234f510218f133cd1a9b334c21025ec643e632a3226878b78aa3443d3661048c467e2050598845a362a1364c517137c9fd86f7)))))
(br 64
(br 124
(k 8 12 0x42435e82cd4c4f32a28ca1c1ae61c3e62494b54ccc38993123eb70c33fd0e1329113226c38d84c519aca269199887b5c46666465314f61f13458c314387b5c20b31a8a7a11a318ff43466531351a9c8784cd3f43d23196199a24c8d1569b091948a8a875d98a7a929fc30e62495231989bdc84826d6f1f6681fc82ade131f117076baec6185d92547d1951c1dae11b4dc1c4dc7e123dc4da32545ee99a2c46887246324da8c21dee245254649d95da1cc6362a2870a1d7eab092aa91999fe26ed)
(br 132
(k 8 12 0x4eccc21e229dc7c9ec2c4e84ec96522458e2534342cf319a334be495193bd87333f8ef334d75d9eca08999a7130d397c7e0a22cbb0f39fa4c5d88b1564cd1b239fcd34997e524ed1309dabe874be3627649e5e8b236998b67f25ed38997ddb31099a74bb928bb176f36a8bb5e95d3d41ecfea183db356f2594850d513f91317da75d17a43c645450f0d76c8c0876aa227f2dcd305bc9443c65aa9d998870633f9a6d52f63e48cf34cc9d8f321e66276633cc87a8b54918879eaf576246870fe5d9469b0879785d916554fe51a1c919dc65db07)
(k 8 12 0x76a0b3148c2ee0a24c8d76c1c3dced86a164bd134166242e460d33f8872ad4699c44bd21699c14ed839643ddea0fa0ff33a1bd616494c335e1e3bc8999b0b2262761f252ca50d254992734e2634ca316a999fe16f5918f328634dda2349b0be7f7bc4c1fc22c7f2fa9c6ba262fa4ebe494d730ea293c3e63290f7769ae1273342ca189321e66f729dea43c4a53348bdd863b442ced89a6cd730c89a1a859da9111394a16f5918a7354ae8d726c45946c387ca41165b1ae6193b48d0e7f28c9d9ee9186bb6623b413a8b999364893328c22e669176c4c5d8bb6a8bb10e4da8c4cd469176b5e0f19)))
(br 80
(k 8 12 0x4cd0d0d70fe6ba2daa5ec54939ae21c98a2a7f89bb43dd15458f70fe871ee21cff13176d74687f21cd776c4453c1fe27332364ce4e898e60a21c43cce233910e51a2610eb37b87ba2d7a4549d1469b10e51b5c1853a85b35aa1ef31131439469b0ac9fd0e51b5c9785599d4324e261668ac4d317b8559843dcbe839664907f8990e0ff137b966b29176c648da4e0fe878c889d350521e2212748ef243d643eaec41c4b9164894d3fc4eb2ed5ec246ba123cc87415154982326f5e91b137b8d75d8a316e122bd8fc244291a0651c6367f4d88da667f3e919234930bd24cab8d8ab999fd23130fe1fe2647c7f51b5ddaf9)
(br 124
(k 8 11 0x1ae898f398d943f91a3356e1ae24cab89d96322868cd9431adc8d8fa9c889334c62621ec32264b487a9f3361d9632f71192667f8991911b4707787add4e35d0923684a67131864ce271949ca435d6e2cc4cc8b4993344d4ed723651a264fdee28f1b1ad7ec38cc54266b74263e4a412671236999fe53438984ce0ed707fa1c4e4a16f1f2bf0707faf85be36999fe87139887bb0c97946d71474c5438d8499567f99c4e32ed)
(br 118
(k 7 10 0x2cd866bc95150b3388d30bf272c8b49664a5749b34ca9d0c2fc9e631308742c21e6707ac8acced079784ee3622e67078993f27e8ac9c8a9671310e55a53317bc641756e5591f4650b43825d2643c7d462dcd311b5ba4e24c7b69cc443c3519979274cd2f23e97a674512e59ca51912f1c8a6d0c4bc9c5e956d394cc62709)
(br 148
(k 8 15 0x2743d92e4cc50d13aac24b27f24a49d19278f75986ba3e8aa46599df494651644cf52267accc6b94b89c94b20ab2f92e3d966129309329dea495191273114ea387a160b259bd531097538973fd4c43e4b1f8983e887a4e62359dc2be8cc3e62494c32334f8aa2c49493898b747cf62274f2d3254b84669f538a9648c8f54550b28b134669e879112d5258facdee8d125888a31256badc24d9aef49e1e858a724e50c27d7e66932171512549c8c6990f13caaa628b998afbdd0f34e4a7b8989714e47c93a871349cc4498f64d9a62fd6f2584b5421f334262685885bd4358df132328996733166454b38cb0deebd)
(k 8 12 0x1df15186ab3f8ab4e90b2ac778ab93c54939869d498a712e59bdc42cd62ac9fa5cb37b984ac94e519ef1546859c942cd0e79ccc3086199aac2cdeec32165393f11f17cc2b37ba36321df150979fe2a44e16ab24a3be2a44e1621e3e9384c448482fc43d651661c645f91944eb3098a84551645587197baf47ba1610e41d57114e9273bc1fe270b8a82de4a9d0b718c874ec7c89c2c17e536267f2268fa4e4e1fe1623ebf5bc5612d5)))))))))
(br 90
(br 68
(br 122
(k 7 12 0xa1a7502287655364624699125bea9a8d8989923617291ee3dd1a4c8256f710f4bece93a8a349b09394d0e262728d13d44e729306fa196743d269985c742cd438e853686f761842e731d1ef4d5584fea21470b9cc747794341d569d408859ef4d1de8589f9ccc317e869d4c81ee63166338f73ea1c7b94b31e66aba491350ea37d11350d2ba8c7452d467bd351b11)
(br 152
(k 8 12 0x4244d54d8489a9f61f290c33f94d23e7ba9a754dbe46192630c939e96d3ec144d9ee4d48130c4da4e1e2049382c748289b898f7369354a4136691de81b6c14fa0fb0f0fe4d9df058eb5457ebaa695f9996d57e3e49457e4af9354afc754d7b829d464aca451c7c61936f7878d5043c7d36f9839431f4935345d9ee1f361126d58fdb60a8d0d59aa5e35646355278f8b0c7e0a1aa691aa534d54dd7c8d8712127f26d461374d7bd0c26e9a6ac9e262268d1fc354938da6e0eed)
(br 146
(k 7 11 0x1aa9d48c4407f2fcf7277b9293de1ec313352cf38f94b49c30cfe46ccdee3dc7bde44dca61f1d29a0d2275334d1477b97e3e6871d24ed53f87bd351d1567523a991eed54d8f92be5349d2ce1f2911b52cc77cc7c4451d598afd25f21fc69a6bdd1b132224441565fa76521a44ea067b353184e9ec40b0c50e3a50d4d4ea6444cf6d53f84caec46d7e4aca44750e4c8a344d236ac7d362653312688c7ddf09)
(k 8 12 0x1332114d3b627111db09212222d54e83ac450503dc4e22d53e888c4c88b5d1a35c234aa444d31312789a3f0976d241ef1341c4dc2d3209989c2dda42c768aa3ec4e522168f9da264694dc4cc30a73b636938d58fb5c9c8b4c4c77a4ed76a9f60a47c99bbc4d91f77c3c3544fd2751438a881ea4e9a8777c2c265433f9233b53629af731e17138e93523e1a428bbe3a82a4c475de388ef4a5059ca0447cd79489fd0e3a143859b4de3bc8f9b5269910e42caa4d885cfd3246e0e1fc8fa6d0b07fbd9172789bb6133d))))
(br 80
(br 132
(k 7 12 0x7b0f7114e9a41e7074ea049ea0a75105474828bf41e229d11f82cf4d220e9d4f5023e48ea9a869949b099c9499d36230720e34cf4ea9305dc34ea475132ec4750b36a4e7a992168f8b747c91aee62216810e634adc9ac1c85c4e7abd08fa0f113f893c4d1f3193646c7c92f1f237075b8a4ac31f10b2169b06998a7a5f9fe9b135e83290e839370d13f2ce3e838972cd0789cf532ed)
(k 8 15 0xbd35453a16354bd4d9050b385b54bd898d56bce489889a7421e26ed88848cb36ac4e7a07f26ddb139889fa4f11222f716e43bb61a44486c744761a8390799a744f60a6baec2ce7a4f53618f1f27a839fe270b9c91f3dc83bb45e83d9663dd369d889db27085c1cbf4e933a693141e0a2173d20e59a75aa2744ec157a0febd24c22d365bd4f47e164c49793a1ddb1320a5d9dad7a49a47b90d858acbdc938e86541c1662ce7f5986c75da18e51c2c51aecf724683bb53641489a3e83bb5ae991ee76826e3e7bc963a1ee76afc2f5ee4853176a6e26f9))
(br 76
(k 8 13 0x2ec3e4b343936938e9071dab32129190b44d0959876c260e870938e91f91a0e9b1098385bc1d76d79ea545b9414752618f13859764742dd864dd65ee23c43c2cb723e9b768f721635dda7bcac30dee2427ba2691246d7769dc47dda499ee51a6cb22c2b341cd724683a6c82923126b38ecf416761438bb16683dbd596b936ed4a8d742c48e1248daebb23a48d365148da276f6b91348e12ed1ee424d75d9094e8d72c2a8c25da5108facdda489862ecf73b5374338c348989b8e838a470924f130a338883964fe77ccd3a146711648991321e4644ca314659229fc4b9464f5294a9132ca4e1612f1b10d5b87fa1c8c5b9212473d3f88b1fc3fa4ddf070fe4a87143c2d7624c86a224ae1f432164468650c9e92bbca4e1b3f22685913358718691e2525925271a1a5c4464e2525985acdeef5)
(k 8 13 0x143899095d84a64f1341cef498a1c4d4e1ae0f69389ca5093e4439aeed4acc4274274f64bc7612235f23e50f42484c9c44e528d212ef3ec947b898c4c5194e4e8a376b5cc39c84b8e33d286938a338bb6130d1317ba168890729c8990e48d470b9c824739446669d1235ec2e122742752e2ca9d91c2493c4c49a461f48f1652f0b94bd447c1aa9389ca447626f723a2ddda9598929046c6c46ccdf22fc9594a9c43e5247c5f91d4acce129d08ec3c25cb3afc4e520ab24d3657d1b137cbde4a47511111a4c2c564d2f712a4d85b90e7184bb61a0952cd3b112f44e97a274bd85c2424659a754d8885e91a57cfe539269748c5e91ab38985992f1314324d2e44566f785ca5ea91))))
(br 94
(br 122
(k 8 13 0x14659bdc42d3ebb0714f88a9f4b351ccc28cb37bb0c8998659a6a4d4dea71660fe47c8c5d8494e44c599747161a74559460a39ca5dee20e8b30d3a12f3f4c41f5319c93384c1d4e8113e5b894a2c456c3094e8334a3949f448c91d3627098583ea5ca09465bc54458fab37ba444264634e0e47519598ad8ff099490f2dc94c654e48c48e43075d8b307d2ccb78e8b38cc3dee059bdccd8cd1c51a043e87d518a33357605f23c872942494965194ec8c46529669432cdeeb7858a3a4634cef3788b1fd6e6b13a538fe8f0bb3dd661bd230ff595196413d91a8cfe5384f9233fc2c9e946ef5d9f62a99)
(br 80
(br 132
(k 7 11 0xed4545da168abbc8aa164cd2776c4c76a727cc7c4d4b753828d054dc7c668fb075d857e3608bb796f3fa6cbf89d35db3126a29b358d8a19fc9c9074ca044d97eb72c20cb614cbb63e1fc454fe6f2044592e42d463e436d35a63e4aba3627cbf9997b93d34feed89cf43b515ac82fd3618e4597c9743a0426acd5d93a699c853855195773d12f48eb31522697859a166d9ebb53319)
(k 8 12 0x2ec2ec7ca32a383bb482848933157ba16465db270874c93d7c8bb7787bc2e331d091a642667f2185876cc60a1438e943a3a6aa709753961265db0b8c91f14e2b2a7a753d34885cf53321099a9e7a13334a2d3b19033ab31b17f338cbb60ecd0699f5320fad32b3199987d20e4091991a6616115a49339c86920f338ca2d3a13237c541331937be5ee22c59a8c859f498a3241d310d583c668ecd53809ba69a64229a8393669216699f62b4922a90a642631b3dd365647d09f3ec849587db087f4dcc5a6f913666891a19313357e246c21464b8d63f9a4cd4cc65db13))
(k 8 12 0x1646927ca3424939de698e24f94679051966d326e1213f2708f8fef948a6c58612245f2d38989f25ca312e3f9469b83bb48388dbbe12bb226379daa1a6a43d0940a9c4f8769ed4e3349ac2443d66c34e848d074d986a30a34d87ba1e9761a9d022cced2463b49d29e2647c5d9dab384a1c3e54e5da6c7b90f53b0d3212266a8c28dee5d85fa44cd4ea2c3de3a09b519fc9d898b71f2f70f95baec8ea759a99081898a19f31d21f314d84cc2d073e59aa71314d8a727ca31a64e9469b13baa8b3a1a46261469127448e161fca77c93d17651d560e9966bb45194e2cdee1669d0b33e686a787b0ce319)))
(br 102
(br 93
(br 80
(k 8 12 0x1030944485bb44263a88bcc8f92ba69093b66305092bce0e496121128ca7a859a63a0d2f38890920f338290776a7c47de60daed48e1623f31828999db0514e3f93f111db3113576c6418c8fcecf3338633ce2276c960e8d23224aa2c66224f61a2173d0499cc5f85c640bf3f8590577cacf64f495a7a7d1552e53424e3b0b4151249417c9b85c649ea324dc36461a64f3bc133aabb63286a7b592224f525769f60e99)
(br 76
(k 8 15 0x48c5ba22acc1c50e7e58e0ea71115660e91a6c91850e7e91c740db559fbb61648c96a8b3f8884fe8b111339fbb60e5145b95576c1df213fb1a8b6b25e9da56a192f9187f1b67f1d0a69592b26e7e4ac2fa6e4741869c43b60e4f49b111859df07869f43b63224aa2c6622869193d90d23e86c664616e71145a1a3f197c91f11f35e473d354436a31112f9293b4be32ed83a5413f88a5e364a42cd34446663f91936cfe1626c9fb5c99c242c837d3c9ba1c2c4fe830d9192548c6992b8589fb4e671183bd4286f98f8949238ec7e161371f355238384d9a72328e919236ac1e4a48c50e470912394c2dea41c859f26f24c23b5d8f9096bc8e3289)
(k 7 10 0xef216889073e56ea71f2425aa1367512e3dca62241dda9f024ca78fc2e3a48c47d27097c92342c27e47096aa2442d073e444471289ab09518d520f3143448e1283c953e8103dc250792a1a48c4f89f21c8cd5e0e3dcccf24750511f53a348588ccce0e4951984b55129d)))
(br 91
(k 8 14 0x18684c3441d1661bd41ee93a7e7f20f330c34ba0f0f8c8a7869e425d2313b4fd3376c1c9491b76be413b3342e3a26675889f25b555769c63212329cc34e8a73ac461a24a8dc450b09fc8e4a53a17297aa443a9ee42d07539231dd074e83fa8a25c7fa6a530b12ef77a84bcfc83a5a5152d9fc44424554db0b9f83f9173383bb446d33539517ba7a2ab3346ddaf913d3f94e4f52613ba0cf52e22d4b42c9d91a0f0d0a7c449387f91d061650497c45eef538a64465098e892a16849ec92a5e521d4a72667b1361ea758588c9453b2307f22cd799c1c4ea5e2224a8c94f0f2330b2668586d25e3f091a61fe1653c1daa12f190978fc245547b25e330b23699c1dda3dc4653d28a9c46d338f93383bb5f21ae7f34c8c8d331c7f85c8c8783726e32f90d35387f76c1d3295)
(k 8 14 0x21f35469da890949db313e6260eb0f2224284f3abe63286a448693f8783bc349b4652627f0d3d44e8b31988a6430dee5393a0ee95a7ef74c887a0e4a47c9db1341e6286a4476a0e42e1a993e84a4fa910977ba65ea0994da32f742ced4a892932f750aac1023e62683bb5121f2f70f989a0eed558ed112888e27521283b554e47c3e6264461a444f98cbdc94a2286a0e6a9071ef131ef197ca9d221aa769030941426676a8d3e4cced55c1d3a156f708ea0a898f882cc4897ba041490ff3199a260a44dee29c558a7459254449dcd4ef157193fcce0ed520a42449e0b31898ab445057b821cab3fccca383bb542bf)))
(k 8 12 0xb3899e45b83c96f151365bc1d7f09292524d222683bb43ecf489c94f216e4d97f1f41c41cbb4d89b23e91a456f2584a5423aa74d9ae4945b89753a0435d6e8984d60e815f9c613191058e89f0faab8991f0813f8ab205372510e8d90319848d31198790f5593f0911a77b5d6646429e3e9b11983b5c28c9b92899afca38cc2576891da4251212676c94fa42d2514643c6434d233e8ed2763309091c66124660ed75d925464933b41764bc65262ae9fc65db0b2324488fb1d2634dda494fb131236988728c9d23e9f90eed8cc2443dde2470f41e4a1235dc1c49c3e32d759a644450b4491949499087449f62a031bddda9b10f41d3ad75b92726c92c4447d37051db0708ebde624ce0e49d198a826e62f776c4d7e1470b146698936386f08d44c44931a6ed43c4c4152e5188d12e93232a72b24ee329d87b5d66a1)))))))
(br 124
(br 98
(br 80
(br 107
(k 7 12 0x89a2c44d7a1fc8753b4c5396e1a621e670715f4bd7b1313299c3e8a73043a2f3343d4e2150f272a2c4da62652e44d5241d172547e8eda2c8576810eb8b831a8ad32329eabeeb2a4999a6bd8988d2dc4aa2690d161e8f0fd4842150f3341c5388f27e67130933cc3da6ab)
(br 117
(k 8 13 0x16a549bc7f2b276a9cb714e4b88cc8c29e428cbb50e5b9190ff130ab1f49c6c7b87523476a6453cde4daf6262f4992dc938782d533131fca72de6e17a4b0975ebb453853a3f2b26e9a4ca4cb78d9cc4bd3d21d2110e7ba42fd8c843ad453a14a92ec769268fa5e2e5161e2b44c5da9e8a98ea9e268112609f17549314748bc9428a998e93176c4d6a5ba3c53c2acbe2a2b48d0debd2b68724e2e10f230fd5aa4e3e20c870bd2de4243c55f6264931325650ead1e6909ee97ade324744588b25c7f4cab43f8871ce3e23e2f8ff231bd1647c7f4daf626c7)
(k 8 12 0x1331271b1113090ad31a625e46bd0ed3faac8b89eb4e4a14f99d64817d9235eb1c3b62e51483c6cc749ad40f7339b8bda28ed2f498ab2ad15a938d824247e62ed8daf52e1fcacc6d45242a2bb4444b7ab2a73f84cede429fddaab133ac845cccb79fddabd6991b2b44468a485114c636ed5a92f0fe42a353d13e2fd3cb522e1fe460f325acaf4ac9332b3354f49e91fb6ce53120a221592fd3deead63c4c4798e46d0f31d6e3b55616b1b0ed5e96ad322e2f63ec70fe9187f31d5631d6b1d439631569bbcc8da5623655caec62de8679cc5ee5142d51e4f876aacbd3fb4c51d1f9296a2d49f16b1f1265597a7f76c6c22cb58d88e97a99a2c3c9b96a54937514972a57a55bdc8a9ee5a91b2630f23e3fce44cc555a083470da458ff235eb1e269b)))
(br 64
(br 90
(k 8 15 0x1e71715952e663cdef111e6fb049b1e224cc999274bb0c7c5d95625f4546c79cfc8fd2d270714e4b84f31c97485263cd561564b9f45591724d324bc744853254498d2d4588bb4a593146cc79cab50f1316102971d43a4cf3b0c7d3124629de647d27258b895879790a79595b3189bac25cf78887593cf71ee978b843bac90a5df63dca90897b8fd3b6423f494c752a9710e7bab63e23c7f0feab2a44c4fe43ab422e3a76a5e26c30fa0e6ab25d1a15241d1b43e9731227290c789ce55a1f4558ab073b0a665e6b12931e720d68da8c4c5392e25cfa8715d5390f4fc7f2a32f4b9763af5)
(br 84
(k 8 11 0x4a51749ccca29270f047c663a2631746526eb0c39884f61ec35688cbac8bb5c47d1b43e62c37e9e4a28eb4ccc39884466687c663a27cab444653e9371fd1b2530f3ad5b1323a899d622ca71fa970fd98a3a7f2668793d474ff1323a569637e86f1fe6f1961bdc23f332d929145d6a09451264f91f3314149bae6213f5713f451fc1947f4fcce0e26ef73ac2acfe4f91f332367ba8a3f89f23c7f2ae663ccc626554c31c44fab54102da7c939991f475320ff1f4ad87618788ea8a6550622cd)
(br 86
(k 7 11 0x30c1e4ff132323c93c759ea2ae2627c9ec71d66b98643879226d730c87a6c879889791943ccd0f7a8eb226f50a689a6d8e851ee3dc870d298c5dd622221e2f536baec15741878512ae263d43f93363c4c1e649987618fa270f9494110f619e66221e63d0427c93368fe45cd622cd)
(br 85
(k 8 12 0x43c7f10f1d04fcccfd42a0e234fd2161ed707f838732161ef508f214d62154e264ed3fc4c3dd361f5ea495392644da347d89b1c83a2e87a3a41d0f6b91746d0f7a9171db1b43d8644429d1a9e9db758984f4edbac4dee970f246c89a3b334848b9870f42a2212b98a0e89ccc89bb48da3a909133fbec4c52142899cc673170731fe6625e2e2274576c451a484b0a229487390944792563d62e0eaf588d0532cd)
(k 8 12 0x3289928bcc8bb4c2d8653ccd343876c5d1d90a6c31e2e4cc8bbce0ecd1293cd9a6b830e1f2917675a1e4adeef34d8d721ef512e7d0eb30d2e4bcd74286b9d72f3de331d1ea2ab299581fc7328c860e88b3532b706bbf51d428795d83c9d48fa1f3b0f3290f3174b861a5cf509ed850a194a2c65761752f1d22622ebb34dae34d1944dd6ed1f5322275d2421fd333ae2626def391362a7131eef32fa1444c7f1e67235c98c4d0ad30d73ad2641da628aa9cec878311e5d72928a90829ce5d71789a5c7b863909176baed1aa7)))))
(br 84
(br 136
(k 7 9 0x2ae3a264ab6b91f21eab23f1b61a54698c38d9371264fc6c8f2ae671322629b331fd1b2667ea26ab61bdc89a3243cd34793345e3634d332663ec6c8f4f81fd173723e87c6d863d447e8361029ccc47c8e8b194c88390f95828a6667614c4879ee254a29d53599c6556cd)
(br 152
(k 7 11 0x3f422c3c99b351fb236191d35cc33342b4fd6b9867149c3c4d523618cd4f8eb30c8bb340aa577599a1fd865149c6c8d84a99aa29bc46d2e459761e0973cc3c4654f135e8879e40e25d3361e30ca78d945267319a43c8da1ea71d7172360bad78784ac7443e9a5d758d77e945261172470f6b9e48786f99c4d7a8f03fc4e663f5137b8b53f6362d66a33526ab)
(k 8 15 0x3345a8b0a651e55c7408f37a663a11eeb30cba137379564cc91bad1e9966c648f8938c91712b1b47c8da7a7bc65862f4fd08ca3cf24a945ae22a8dbec4f43fb0c9f2084cbac4a5864f9270fb0c7c61ac25688f26e479bc47c8c2e945331966d04569265e91d24cbd7584a55a23d7b136b843e5313618931328f668328f752cdea3c74bd23a9317a47526fb17a49bd43792624d2a474bd099a1e5d8ea4e5ed721e3de36c30de6191f23e7dc6c8ea6b0f49b36c25b48aa36fb16d8fb0c4992a24c47af65ed709723e3e6191f23f1b49b368271)))
(br 76
(br 136
(k 8 12 0xb52ed213dc22c9731d665391f5aa1c8e95a2b426e733de3f1d5a87d1ef1d4bb0c4ccad458ab4b976d7047ccd6a2ac5b95a8b11587a8a9728a56a3ab59793747642f50e65588dab51646c13d1ed310e47bdc399fd6a2ac7ba974514e5ac6d2e10e8d16a2d5371d1394cd0e3fab58f1311647d2e2667f25c4ba9d1e14428a827d1e68d2568f9412881d667458ca9ce6464a7a32b72b58e1458ca0f3f1ee484f59998f2f20e28b338ca570f0b241d134acfa4bcea971338ca0e58e5631d33899fd56cd)
(br 144
(br 102
(k 7 13 0x8cb1c44d2e2144ba4ced8d89747889a0f6528b6b07d1192c941464c29528263a39bc3891b28a4c8cbb4e6a7039cccc78f9f628a8dbd495a371f87846ea6999ce0e030d3d6363a37554f448d1a2ed1632b70a225c7f143879cd6e12e3fc4c42c65daab)
(k 8 13 0x44cd716b4518e21eb7a58c34b9762cc5161eb72edeb3d04dc8eda0df6b28aa72dab7759232ddea8d22a3f93d3992e1ea7593d4a437d1626970934f626c7599560e70f46cb6b0ceb31d6e7d1457588f7a88f6184b976f526e63bacde3acaac4c25cc712e7d8991375d1423e964d88b25cbb37bd68e11ef530c4b8fe1f58e6b8972ec8f7aa7e460e6970e6bb35c7aa1eeb5baf42c8fb41ec252d470de44d8e7d256eb2091325c5b9cce231c46d4e31d6655a5c83aeca243c8dc1c5994e55c4cca2ec39913639bc2cca789d1c3590e5d94531d67230e64d9d6b7469070971cd27133d56b1d18e5d9197585dc5dae11eb309fa5b4c5b4e6b50fa2ae769e8b5a2a5e26ed))
(br 160
(k 7 11 0x4551b16ef72330f117928b32b63e1f48796ebd1254658ead9788bc95197bbac34cbb3ae2e8384bca61ed70ad5d92e2f63208f2ae673d21e2b5d72f8abd49185bc7e1e1d699a36a72dc1f48b1fd8ead1561163fab58efb0b7398b747956f58a8851e426eb1add8e5d08f1bd4e558c71144790f3988f20c91a6d8e5d5b98632cd)
(k 8 12 0xeb43cf50fa7d8499f6a729e31df6b76685d99b330fe5696f2f7ac5433466a5d4e3ac87a5d665a47346d7625c839cc8d1956f1d21e053a3459bb52f45898c708db6bae2a2ec3adf6970fe4bc4c3ad16167134ba3c759da24d4e41d6e738e8b72265ba3c47c458ff132e96ec76685584da358f1311aeb1d65b956cd09711375accb714989ad51e44cb7558b52dcfb1665ac4d8f1d02ddeeeb0eb10ec75995713468d73adda23c5baac899d62cd0ec78e84ccde3ad1ea726e4798eb704fc5e664cd6eab66c64c351))))
(br 85
(k 8 12 0x11947489a2e7e889b4e668d913226b57b83de26879f4c310f12e27bde26b59a8c725cd34984dc6c46cf74d9af170ff070429fe3699c4ddb3108ab4e6611f137b834cb5209b47d0fa1a67325c828d0853e9466a25c4f1ae3e96b0f23d2623a61c6c4d9af170b7c943fa152f1376c84769331ee9b3d4234c313638873dc39c74c30e623a56d2c9ef504f3dd1e4bd8e2676f18e99ce4ff135a94321f2b46cf72de9ca367bc4d2f11)
(k 8 12 0x2267ba1e8d11b2112a43c4446aec23cc746984918738e931759117a84798f3118f2112b8d98f1189843c447a8c743c85261ee89cc4a6a3a76c8443c45869710e0de879cd864bd1f1d6254ed90c4c759870f07d8991f12dd65e8446330f61a3c899ea44cfa2267d499132272f1da898a5c463b1f43b1d2eb321e222870972d44998a22938d83ec4cbd0a8c4e228763ab41da971eabd2ee421ea668b389b4e6e3341db1321c9b90af426dea22f2166aee3607d2f626d30d790a268b47898a231311728b344d887272184bb217a8612aa8ccc4439361fcfb2189af444523309362669ea43177a8909218fa331766aed8e9f))))))
(br 84
(br 122
(br 93
(k 6 8 0x98c5d1109528df69189f131519bc46afe2f2922e998a37d9438883fa544f94a1bca74697aa32fe631b)
(k 8 12 0x28d2366c2446c47bad2a23440ab54617c40ab59b1719a2b4e216b1d234cd2b5022b4cd48c4c2f54a2f68e10c8795c879863adf747a88ad2664a9468d888cd23d0f19a569c497a6623e571119a91498bf4249ba7efb236998b717e66d1df7612126185bcddf7511864ce6f113fc5428c61bae2e1f475bec8f17b511a675a06261c5315861e0c3759bcb74444690f5b97a8f28e5b92611a4cd1c932dd221873788c6e2a2333711a5ea3c878c335e2e89a044a91e0fa6bb0cbd3888e8c335e2ea315a26a4f3ec4d03610478de8d0e6934a85e9bc932054645c49c6d9b311464a95a3e87d2546ba8d1a66c4666232fb0bf17f197d866cd4b798c6c9982f9af3346c66baca34984fd5aa32fd031707dbac3fcce8e30c75af44cd873524ce22348da4d22272a8c74ad40c4e52a7))
(br 140
(br 93
(k 6 8 0x11f284a29fa46d3e5ecc4308bf388fd23a7e9c50217a7e9c636a52624f533509f623482ccc7ecf68a194950ca8d053a56620d46540bf652eb08d2b65213340ab67a22ea29fa811fa568ad46ca546d7)
(br 123
(k 8 13 0x1174cc308e244bf456a6c2dcab9891e5096626e479364dd234f79844a3c598b323d569ba46671d15a2857a23cbf2f54a26f1d2664cab49ba66bd48c4c3091b2b5223891316f3321e99c6cab9886f17a5b9949b8e273a195358d434cc24e671b8f83fa1e9998511156889329116e50d134cd7a7147b3446937236932655a4c4a112a474e3290712868218e871b09995a6613299b34e28f5b80aa48995262542fa356f290c229d265291a4ca3d66eb2264a5414d63643e660ad9aa5b1b0fdc08bd2b4fd488568ca9158d9b2927e5fcde862c288a94cd2148d9747e9373993d3f5020eacd0eafd8d9c451e3a669337e91155a6e3f636950a20a3298d828ca4a9bcd1740ab66226248ab4fd0fd3ad63a1ca4a1a2337116a9c6e3e44d1f28e569fa55c3d66c3)
(br 83
(k 8 12 0x137254a32fc9991a46c8dbed5b13087a3731568a321e8dcc57a9b12643d6e254932dcbf8e88daddfa14313226bf2451a0a997d03310998d9029156bac5e8815688b9225863b330b72b6530f978ad518992349493340ab487af626d7051c7e7e4f66610238a633da291323ea323eeb9b9332265f8fb9f9314763ea309fa54bf8e8817ebac2ce270f9485fca42fd2355081568a344e67312be9fbec2fd2298c7e36c31323a97a1c67a16e4acc439b5c30dd699c7e6e1744996e47d329516e47ec26521e2dd22ad948730e7290e35512a5687322275276a99be67311268abec5e92624c56cd51129c7e36245112548da66699c446c5b8df3338af51ecd)
(k 8 12 0x15aeb15a5eb5cc312a2b4eb5f8ad89a446193256899388611c6c2cd15a6694a294cd35d7a3ac9fc6df6245862b4cd28466d866622ea32fcd73346b88dbad7e66a7c3ad1b5fa946b91b528bf4896166af466946758409fe668783fafc22cde4bb3636c38fa2428dae6191e20acd8d8eb334489d647d864cc7da447d91e8fd059b1b19aab8a84abacd722643dae2671d12a8d3f5d6b30e2474ca4752a21f13268a320a650d2474a2957eb0c28d8621ec321e4bd0f1bc7f99a462644c24531998aea36bab45849961851a1f6306191699d8cca9156b365293))))
(br 152
(br 123
(k 8 10 0x105444fd2962de660fd30912a5a9a3c4cd4a61861cce233715a9a87f2a305618a7a96fd21e7ea24a5ab52643d6f2915a5b86317e750ebaea66898889326ca57e8cd4b4fd06f4d8fd5f9f4288fd94ab4a6a228961c6c4796a2531b2055a2d54a254599f4889668922e509174a9114e4fabf252ad468512fc56ad4388a21fc56c3cf25716a2d4fa57c792d45a9e67f56a0586184934446196a892844797e3f9f55713)
(br 93
(k 6 11 0x41c508a52f4e3170d78b8b54cca11c44cdaead0a526e0afd8f92345e8a81082bf536425171265ba55d611a4a95b176bca47e97a3f54a1262fdfa51c7d371b)
(br 83
(k 8 13 0x2262fd86eb06f1fd7a5bccc89a2e12a5d1d4bd99d1489a3e088b0cd78fa8d0599889913999f68a17e89bac8286b8fead89cce6e811333ae3e22644c6150cce5623e35e1eb72f67a20a89a342268fbad1ab51133fa1ebd44a3c1875f898750815695f1874d448fd2fceb110898993e498408f2ad2247561cd41cd9a25586b78fc6c3ad0f499865a8d74683fc4c99a270f5e8534fd87b0c308a29319a618998711be570f6badd2a2d4fd133899613f61f472368794589cd42fe3687adcfa07f89cd4b72363349b30c3cb5e1e5722644e66226d787889c6c89c3d333f89126c31b0c89a1ed751a055b29)
(k 8 12 0x11a5ebad330fd5e8fd468fd3ac5e8f3535870f2bca435ceb4f83f8c6a35a831a7ea33ad7e334bf28c669469716a7f61a04295462045d1669b9fa8d758b52f61e16aa52f47f99a3c669d6276bf4f8b50bf28d6b3b5286717e735e8a54445acd5871b20a0c679c3ceb4788d2b41452a569134d1124a9d63630c7ead43ae3e3ad6615c8f29a8eb5cc329acd10f6bbf4a247461bf4e2951fa23e87b0cd70a221ec3829c4ae22c6bc3c829fc619aea340ab65293))))
(br 158
(k 8 12 0x45d0f4dc4c94a8f2ac35e0e2962614a75a3e3f610ab5e88f2ad4a891864550f6b90f66887a671f8484996e55b5c48d1f3f90994956c3288eb35c49b355b4117a758b7669133dc4586f519d63ad334fcff1f6188bbacc31265bc24519d6fb44e5230ca524c5e9262fd4a893982f66687b3499c2449bac4ce1224dd6fb14a4cd7a294bda8c4d1e711864148f8f54a1871f668f73acbb07f89a1e35c7f8fb0ec245d13414226d73ad4e7bcdc948619af3343ceb538d75dd04176d78b8eb1d67d334999764cd532290f4cca33acbb098f849b34fb1f4498eb43d4ed789d855a8117e5d87325482ab5260e71f22aeb087c7ebe43d1fa6b5d6e2ec539ee5841bc999fe273939cdc84a261fdae8f5e8fb2663f927133dd56a1)
(k 8 15 0xa32fc5f9fb1f11a5e88aaf66e2348aaf4938dbac8f91f4552ad71562fd333dd1546815d33bdc557b1327e99976273137b8eb4cc3ea24133157588ab5ccd103091031399a9c75881445864548189bde6e186bf3dccd0eb3363e44627651224091f88a24445d64461230ca0badf6126a189c563606b9fc93329129108fb35128121e7d88fc3dae24c918991b43c49a8c5d92628d02fb12713849c6523ac88cccf72663fc5495a2630c31939449f499a1e24e22cd4263e811357b9357d8cd061927351f626205d666d942f6723ac40b34c39aa263e17b090c66194d1c526eb08919a931fdd661bec3ed262f543138ac6c8f88f82e85751c7d134996f09388bf3dc5f8c3519f7090619fe1ecd19a3ec4c8ba1e0ff3343e26d740ca6c2ad)))))
(br 86
(br 64
(br 93
(k 8 12 0x29e3efd1fcc70e24d9172671f8293322c9b31de6464768defd0de9b4388d98e4c53d7ec7c47e6647dfa0df333b6363b45f8df1763c6676a514647dfa5b841d1fa89fc83882a4e3efd439071469e94382c7d3709097c2517928a721c5397c3b4d27f14e43afe321da84a2f2512f2fd4a4cc6421c7f4cc7d8eeb037a6a7110e37a6c5b5514c9fc2f86f4dade3e41c3f96f1f45c21e6a5bc6df6cd2320fe999184f1be2e0ff09296fd22e3f613338f87ea671945c7d8a39192599c2652d7)
(br 118
(k 8 13 0xce8731c8990e3f54a6b9868b186759176b88d1c626a30fe619d61e4445d6849fd8e1f6eb10e5fa3f0914a758fd439864dcc41fe66d7458eb22e83b5c4fcc78fc2447e2254e0e3acd71af4326e2e8dcc5473911b899333ac9ca8ce224475a271b10e618a36b8a3245d6478c8f72d4c71d647dee30cd7a5a2c4663635e2e35e0e4a5314f463ce49ca52284b598d2e3ea37e88dc7d1935c888918cbac50e3e46e0f090d2232508f31b4ce622629ebae1246c98ccd23131ae75828e871f84ce4fe4f24a28d4b3dca5d76624fd1b1af332ba47d86f707f31a7646d3f4cd0eeb8c851c64d73ac7b89b6395f7585751cc62e09b51cc451b5e0e0ff512c2287651363fd76631b11a244ff33898fd44c23ea37e8eb46d139acc4286a38f850a8ceb89cf61285)
(br 123
(k 8 12 0x1614e4a8cf428d1a29dfa5b88b1162a6f353a163211b0a62fc3d4e8ba15373122e22c9122e585fb3b21e4a5fa8bcc63e5648d957a9cc499922156799ad43ac91b54d2945e62858cb0c9a95f276fd4d6629e91792821e622dd4a8b20a8b8499873126a7a858cbac1f5162fd4611961cc4a54288b1162fca751ce4246a28546817d4e854d8870d298ce45395f928a8a4586853fc4c4d96e20a9ea64c33f89b26a9e894b0eaa989fe26cd)
(k 8 13 0x14a618e28b14314afd9c838c4ceb35c38a1cc3b6a8c6b90e619fc0fe9f63899b5ca5458d71f438a95464f061a8ce22675113261d0cbf4b499c14fecd10935ccd99866cccfe29666a1d46464a5bf444cd499416362269116ecd19b0f0919a8918c9097e92f27e6635e1e8b22646c61c3d339885ace485849137a90f669fc27efb1fb1f439177a83fc7d9a55c9189933335ae2331f43cbf1fd86a394a4c2fe3223ea8a52913f91744d1f1ae89c3c8991394c6c9e8873f93d7e96f3345847d0f514f43f51961ca5463ac899137591317c3f62e82a943f9fa8722e1fe26d799a2c4690e4d91747dae2525fc4d170c68b89f1f61a8e7210e55ccc87bcd1325e89ca4898a51fa872268bb5e661371335e1e8b232269138fa7aeb10f45d862333110598a13518f88bb0e7a44d093d446d179fa3e878fec394a8d0aa7))))
(br 99
(br 68
(k 8 12 0x11b1f2a25091548c643f419d464ccf68d8f87ba1428e66bb8ccc426b157d85e93e52d0c5e8a152bf63f09096d4532529157d8990a338a9632cd09988a6a3b5fa26b157d93348d434d48d17a469317694afd29621d4a4c87f25c7946c463e22a669da9f1ee66a641f6769e4e2508872fd22a58cbac295518c9118da2e123198abd4066d552e994d4e228c444d62da5d1a24446d4446cd44cc44fe14b1923246d448ca44b0a32a18a89914a4c9c4559468d1fdef13)
(k 8 13 0x97bac4edf68fb340ba5b1bea31319b110f51ea8cbae5e3cd7e47c8cbed9a1948d89a449a8b7133197589bc653589a84294ab232871168d8988d2dc8775844e2a8d0de4962a66c652209192932eb088c7d32cd156455224cc4cfef711924a05597a5c8b1e63f117587184825f518c84e54397c7e22eb3f92547c9988775c644644be331575a127f48bb48c850e7a7d9c61225f193ec246871fe2b1f759430fefb115a8891a8671a091588c7d9a4c45e91a2de131f20a3c9360f31947d16a512e418b7234993fbad42bb))
(br 85
(k 7 13 0x444f72d43dc89bb622971ee668ed899fc3f83fbdc44d1927bb5461fc49ca4f73b52e0d727a2aa3113769ee9788a2422a7f8983fbb50e6ba84334fe43c99a1f130feb72128b89797f09336363361e43c87a667f89a4e5212f1927e9797e4ad1387a4c4ba9c3365643dea13c637da267f8a84b91951cfc09e31d7d33899fdda0fec322e7689fa9e4f1fd156191b09e5b8ff3366c645f92b17e4f3fc4dee91)
(br 141
(br 72
(k 8 13 0x11922444c7c5b9fa8c91989ca41fcb7988c344e32ed1da7b8fd49d2c4a5261468d1bd4e5045b8a346cc4518278fe8775a2719769252271916e4991a9d8932dca257d0e8bcc5ee8509aa332949831add2d23f3523f1906f8c96f29539197bb3424c7f3ed1f5b92f19a61cfc379da2fef26b27efb47e324d41fd0e6685f9fca79d92f2fdd719a0c5413543a4e3e2dc9330c877b81bd865ba9c4662693948931fc669d6b70c38fcd42dcc35382eb0cfe3351330c6691d27198a91f1418fbac4563ec322a9ac4c8a9d61fe27252b21fd3b2b2a0a1c997584990e7f89c65da65)
(k 8 15 0x42499897758ff1507f7aa132921266824ceb66c662b410b78487f2ddd67a88cbac4bc4ddb1111f759864d539454bb5287ec7cfb848aac649989321df661cd59a0875192e7114afd11f4ba3424e3e7698c4b97a619fc236869483b4e23f89ea333446aed0e21c85334bb318bb19a3368693028e6b1f7599a9f0cd8cb0ca2499892b0875193d1511746875c4d323b489a131f43a5e228907f24c9ac243f91949bae2a10e7f12e4f9261e4feeb12621e0e4d6270976845c7c76c6445d761ee43bf5da3b5373102f5fa898f9352de2a1471f76c241fd1224c45d75257b89728c4d9267f8a84ed0e215367f76c4caea1))
(k 8 11 0x13316eeb0c32ddd69107585bb36675108d5188d2ddd71548a9c23ed730c8cc4d162844be2a279153fa45d6ed0998a8998c83ae2a916199a1da3fa848aa4626f707ea1e97469333f461c3c5d99a3347aaed6e99288bb1ae4398613313424f54b8f54257657388a325c6184ba3626f72266191935d6e7f226226973dd324d4ed6190f5ba9c879ee21e99ac7196691925c4ce32cd6b8fb4961204c9c6a3555251989a4d2329)))))
(br 102
(br 68
(br 93
(k 6 10 0x47d090a598c5c989173d64247d03291338c9022322949f69ccc84a8e6247c4c93ef513258df60ee2f8dea527e671990c6c4552d4c87152909988a57d9ea2429922e9088d26cc245cfb38a9632c7)
(k 8 12 0x1190758da6c289fc8c9269907323e6221f1b0c68f8ca444091e23d360df1b23e32a50917b88cb0d137589309348a6c8d8d89f24c8d11b21186499c47d83fc7d868113630e3291518898b09ce32eb0c38f88cd85daa30e20ce51d7cf7988731228abec908e2c38cc6c1370945e3e235f621c43bb438a3e7bc5e32c752afc2fe3663833885638e643cf710b332dc651e11e8b232730718cb1d36098a4248c4dda8f6983fcccd30c3290ed8cc6c2423b523198da1e4849169a3c11b318f9ea2471f3b632c74f9191197b823d16399c48fa267f998734a5d7510879953623cfe26dea22c730fe87a3d1b8cc848795f466364cd0f1fd1e226879fc82a6c46ce31939cc54ebd))
(br 122
(k 6 10 0x2ac4dcfb5ba644a52223694a448d91b23e2a995b88da1e9922e8aa4556931298c849a2319618eb0e71b5b889bac1be3227c932ad369ac6c8dadd22a728e8ca2e8892345e522224a6433f27e36bb)
(br 140
(k 8 12 0x214a29598da537511f43c442148f7b9263de2250463c45daab1ee3f84dca4ab49834cf7a98ed45636630738daac2e94142ca54eb71115385290a21e22a76188d91eed25231a9d6e2151116e88bdced55a54498933983ad1b61bb51e3b49363831d7aed518f724cbd5b89312646d0e7311e5e5152c6ed8dadc3dd373988bccd1e266afde4752beed8db0d4e710bb3088fa7aa714e76af4528618daec43e8a8d87f21e50d2b7bd1443d1faac6cc2b7398ed30c39986a710f8f9457b8f79e89325e24e461bea6eb8a9332669ba5eeb46ddab7478ed0a2a7a617b86118c5553d30d4dda0ba8f2c71f49adc544ed4f6862a73329f237d852cf5158faed8e2ac5288f98622a71ee6988f758f71ef1f23d1611ec33fadc23e7f3985390e4f0a543c7c9f8daed2a99)
(k 8 12 0x1293b5464a4f73b56e3b556252b71365bafc618515b9cc8f13388aad4e9111e7b9261943a9da9ea3d4e4ac993f853c3c46d4f1f4d88fa8c1c5612c288cc546ed156f70888ab98a6d4e3fa457e4452923e4fa231b0a1c263e1fdf635cfb838bf0bf8ba34147174691f4d90745da6a527e62815d828c6cab3dc7f08f2ae62a71ee23f093ed768122a22a8dbec8aa3687c7d07308ed41c619158dc7e222ec3f9771f4548fc3d079ea656e95))))
(br 90
(br 122
(k 7 10 0x13f4bc7d1222a2812451b130812451b17122206a225c9b8bc7421d7a489021133946913444495114491140d75396985e91b5134c4696e9112e969398ea0652a71218da5245caf9a634c7f9094334e231b09b8bb1d12bb)
(br 80
(k 8 15 0x1134d475adc49513ae87f47672d30934ee362430983bf417f1b8385fc1d4a758fd2dc7ea945bbae66bb05fa4cbd8485ea2463afe2618e7d474a59a91d176a507d8d87d4758e9323663905246874b9050de52afce628d76bd4d85daf4a6c249b98f1d5b89314691af49b88763c743fa465b831887408bf48487414d28908fa5a0a7549c244161210ec79d89b0fa7511e8d98e6198a9463879afd4a0a2194531e49893d8f4b49badfb1f111989d65863a18f1d063c75534989352cc5fa10e185371d16e1271b7ebae4a52c439614ad2e7f08f5e8bd30a6e26f723a3ae220e64bc7e12212732224d66625e128f89846e27112461fe364d6261cc978fc26aa049a6cd389917267134789b34c41cfe69936932de374d14552d1b4d88f6988f1cd6f1117e4cd1e408818392b1532ba6c9307320440a4e97078dbf662ed)
(br 68
(br 152
(k 8 16 0x10e39db63ea52ac28dd62aced4bd0f146638e6bf89899c445994639bb43dcc7998f70878fb1d665192b10f1f398c75da941468114e3dc463eeb15619d4623c67308529471f398f74452f13afa34758eb7e875a3c43dfb2931cbd2ac9e3f47ea6b1f2264266a28dfaed398c7424eb5d98c3998e2526390e97898730ed43a5d7a081444e73311189bdc21299d7c99dbe26ed55876aac959da2ac817ba5d867f14d3f6520937ec7c478feed8d84997b1f11347bb5d63b51b22649a3c3faadee17aaf9fb1f3dced6384d5871f4a47691a5ea3c89b1c7baad2e23687a4c2375337a2217e69255263f4615290558d132957b1f0a9c6e425b45ebf69617f4b838af8bd8fc6e26ed3985f888c7d1a5297b1b14a5eb1d769b22644eba1f488902872967244cfd2f65214e732deab133b7aba8f76852c6d76d3)
(k 7 14 0x1fa55c74910ed8987ec6e3f110eb4691f4248fbadfa41c3dd567d3f44d855a5deebd48815626d1e977b84a8c64991e4098e8d136bd8fc4c7e8bd5d8bd3f63f099088d34cbb0fe4d8a5cdcc78e93318f133ad1b1f1864cc46d2e2675bde2325))
(k 8 12 0x1fb2922675a9c25d862c2fd7588d89bdc46c90a27332125fa27295387589b8998489a4259a5dee9126a7e8a1c748f97e82bf65220ed33f47ec7c2fd1a1cd6e7eca424e3644e6644cae9fabf94a454e2222fe275d0c28d0c2b70c2fd0fd30889c95113f52e917bcc43092d14930c765223a4762626e4a617b8899d684c45da24a8fa1c4da127f5d9133ac8e847e13617eca452cfd9489721c4a5fa73538b730c52ebea8c7475986fd7b87ebac875d8619fcd31d66190e83bf5db31408d32dc26ca6a3ab73f4c21868eadc30e3efd4bbdc4d96e55bb52295))))
(br 80
(br 118
(k 8 12 0x15d2ba7f04fb4cfda58fd466ba8b12b1d669937251a7318b87f0de22d7e3fa6c978fed3899193f426731a685bbacf7928f77ea44d39b9cc28c899fe660a325e4319245ee42425e428aa66036d366309b7c4da68f03fc4d4621c9f13e4794d3fc4da6ab04f91ed30af9fe76a1a6c5192e4fc7e9371f39bae4a4bd2115556516518fe1468f1fce64b88f1c523138c81fc9f23da64dd344649b39a965d9c46988728d37251361e48fa1e9611fafdb54d90bf6631b)
(k 8 15 0x9b3f4e6eb23c4da8e52c6c244eb43d212fc614d875afc6bd2dfa8b1360a3c4e4a84a6e36971134da327e89ca1343464fd9187326d4ac71d62fe364b98e236559390d4996391e31c8b2647d424ff131564798e849d626c6b89b899f5093fc95a624a4c84c9a4913fc4c3fb5e33151fa528733f52e2b28727a0ea5fc7dfa8c9cd46a70c74d9fa3f4c714a5bd85250a2cad33398f34bc663a46cc718ea50e61fa6f8d89b6396f257585f25c45afc514c72fe4a7f1225152e12263c9686454929327325c4564a918c9bc09939b1c8b4d831c9790a6632a589bdc7d89ea666f8b86f2dc22c8939a948f9ee24a7f51a6e362dc8c9123f516a52468ba4a3dca38fa6c8b8b77d9238fbad8ebb))
(br 68
(br 72
(k 6 10 0x1ee8f2367317ec78c8478e7197e9a6a5136699138c90f0c64dc6cd34787f26cd30bf44e2a4b90b1963a7c465ee34cfd2272511790a267bc65daab)
(k 8 13 0xa391b5dc743c8e65d91963a9427cd24a63a2ec21632c752863a7ca722ebb7a86994aab31c44e5244ca563bd4c3510899f51d12f093f8d744c87a0f2d18e2ad2e42576654d844dda7d4243c976a5698c718e8d0ab76b4c23d2e3b5a663a6cc303eb1d3e53936eb11b5d8fd26e3f099289711e9b12e23d0a6912ec311e55b5c0f2c73990a31d76a58c89b25c4d9254ccfb8cb1c3989f2951e63956d32324d82e9fc9b4ba9c8b852937433ee36287173eca563aedeb210545193f646c74f87e936c75288f08f698fd26cd363a9499842c4da647c69c5d094658e9f0fe4658e4848ca1d17085998ff1369aadda26c4dc6c2f9ae52a3c43cc6731ae2ac6ba3d1a2acfe44d054da5d4e2667ea943789b919193f49b52b1d7731))
(k 7 10 0x1153f94e26c528fe2bb4ddb211c4539767684dbb45d9dad7908a7242899aeed14b150c7529aebb38c642427d5b94e4a51b12345e534122e45e52555434a637215dbd417eb77a892932f58c8ab2dc4798e14a6b39a2b197b844da64dc9435d138ac65da91))))))))
(br 84
(br 136
(br 122
(br 123
(br 153
(k 7 12 0xcd0f64490228966c313f3d9d659a344c54e5f93147c5c314de478fe9911243c8f598c522662ab16a5993110228ca5861865f9647d29a618c31ed7f312cd1a4a43fcdc3ea86eb252b34c9312cd563905aa0662598759127d0f6539531ed7f310beb346856acd3213c98afd5653)
(k 8 13 0x1d64de268d08f9b89723e4e3ae5e9915b978a515398ace938da2623697adc1d6628153875c6c3291e3fc9c50dd72f4cd74949294c9370c523e6f1d11e7ec9c5699a2b5462cdfb298592949c59a8e264c4a69328f29297a6a9d0fa2cc8f4c87d0facd97a272975d3c44e3a07f4987b468c51fc8f4c957499389f96749292eb97831a04a6862a048d31d0c498c71b2ae621f54d3f652b510d5767e4356a5184ca744554b4e99b29758eb4d4ab879374d5298988a95651e52bf11522d465a95575cbc2ae6a50e630f8db0ca186191a4c83da569a11a8312e999fd0e523ac1bc9728e7f439788db0c93a971327e8d8469873f94d0e6a46c469463156a87d0e6317))
(br 102
(k 7 13 0x4248c8a240ab498a1ac308da7ec34252e5147f9181956e7d45c2f8fe5fb0dd630cab0fe6189f75d0c5f93e7d23e669d2268d917758991868d99a9c1f4d73a8993c93116e55b5ca222c7f14e7d23cd724f3146c544f90f2667f46532133191229389787d3d095bc2c619172ac9f1163fb0c5592743d1b0f7334f9d4813288787313a7f99da4a20699ec7f9192e9913f3d92e13f45919d632c5)
(br 95
(k 7 11 0x1674c6668d0c33f9274588b42441916c37587f3ae2a11e611567d143418fec311a1a48145d868b99a74187158d91b44dd62344f8eb0fe5f46cc666a708ac6d0d2754a24f6b2474f03b9063d924739fa4f170f61ce620f6733eccd1abb)
(br 81
(k 6 11 0xea892cc568ad235122d5d627eeb1871b1d659c4d4f29055d45291d52e528559f5122247559c2c3e95a2464fe174f1673345c224a71fdaec346c544c8a511537a34922948ba36a229e6f3bceabb)
(k 8 14 0x618972cd5a868b5a69d72904ea647d2d64f0b166628fa2055a186b34eccc2cd07468c31a675a1eb34e88dab49f9669d4342cd3aeb94859a349d2b62a2cc8f04cc25335985f6187ea1a6f16a75a3d27290b323d1a43d5623d261d687acd3b151321f49997d1a3ad0f61a9c0fa733acde4cc3ea64bebba58b316cb51fceb07d538eb0ea2facd3b3324e2ce670b899e446c8f4693a0fa84adc4bb0c3986f3bd162667b3f847a3447d34378fe47bf50d75a4c99a3646c61c5d1375a9e5215a7913a5108f99895a66ab8786f23dd6262c33fa362a43484a747349c5a85ad0d3784c6c1cd1e264933fccc0ab39ace669584796655ccd2bb3c3e162945aadc1ce661f5327f0a51ee6e4fe56296363ccb7a5bbd7695)))))
(br 98
(k 8 13 0xab24e87bcd3626477a0eab6b839a2e558d2fd0fe4cd1687bcd869513e30cff13132558ab22698a7ca222ed344cf60feab2669f83b344644b9670d4889b12e59c644b9664dc363a25c4bc342452f19668ad0911fe5a9711eb38988cb344ccff135593108b37851224ff370b0cfc893fa751b0978f8de54cff13012a4eaae673f3d8ab4491b21e9d4b89d2ad671909b25c8b5a84bd329725e8facd2225ca69e73f3fc3586f7)
(br 134
(br 123
(k 8 11 0x8dd04b545c3aa2e9b1fa1ed6a2d54a0b3a4ad4a1c5d232712e2d54a4dc8c9373f8589fc7de71d14e4c9e614ea0cfe162165fd051748b34518993f8a55f91f59848ca52725cb314b948bf3acc4a55ac4c17ce24bd1f5984ccfc8facca3252fd5392f47c52afc5985f4b92747cbfa8ad49397e8fbf4c24fca694d264f39f9ec38a3e264f39fa5cfe49c4b88ebce7e7f4eb0c9894b9493f8b85f9d45fce6362cc4654a711665f9d4a5ca63e2cc2b53a23d661fc8fb5a641d626498e223d66b545c8f91f3f89d5fb0e4eeb)
(k 8 15 0x3ec4ccd0fd93b0c9f893afd868bbac6ba26264b593849d3f4aad49facdd628d053bd863bc2564efd272a5a7eeb8ba4c7991345dd6a70993cd050eb509d5295a9056186b8a3255d6ad24e8991328c9575ad44a9de49e0ac3a686b9d74122675c5c77a0ac338882c9ceb598fd17e6685199a5f9d67217e9133652eb538bf1332744c2964e0993fcfde6cd23622c79a5e8a49d3f3f9fac32264a8c3668a71e6c35fbad3b1f23693946898d366c2c0eb318392316b073cc79c748b96a7e8b582c9d4a6b90701ce7e993fa3e9513f838754a63ea324f0511a1f4b552afdd6bb))
(br 140
(br 123
(k 8 14 0x4c4ab26444a7e898ab8e85b9567523499ab6622652923c4caad669106f45c9a8e9fa4e88b8751866693a272d3f4478759bc752a2cc9891e6f1768b11e5593b1744a945768616e559d66211e55a448da870f4b88f2ad331d49d52b344d4fd948cd4b94a244a5448cd26a44a953a4a48d122894fc8da949f94a9daa9292528da5c8da94236da529223ce3a8912e528a5335339fa763e46cab12a2055a879842352a4cc3d95d5b290be5192217e66294ad4591b87a266229c44aac1229315d5a1949129d1b29052ab28eade664cd1d87a7566c3040ab6628f8815091e224a116e225871b0c34cdfa0cac366ca48fb1846d5a6194152bf4cd474e226430a948d0ac9949146ca5664d4a0cbc61a6b4314e61a831b13261899a1a8327052a2e3e478692951d59943330b71deba8b9325385f0e6a726a3351d8faaa7f61cfd3aeb)
(k 8 14 0xb31ae758eb8bbf46a91a569862853166c1411f050e6bf75bcc07575986bf7e83542fa868a2cc5fa84d2eb0a175b34a58288297eeb30de69d0ad1669d6199a23cb323693a669d335d624e9b1231321ec312a5f90f4cc8992b452fd3aeb79829e629b0914a96629d7eeb35c4c4b34a94e2cd3ac37eca413ecd2fd3a14a2758611a61ca4751869d75afdfa30c27d4e30d3aeb79824e8dbf5124ea944493a2764e8db0c3fa36262499847527666cd82c7c5fa0a3cc4493b0514607327666895f92afd5287ea8dae47c6a8bf4eccc11a4eccd7ef31462757efd22e45d334695a4cc99933274ec15d6bb21e16699519ae8999b0b))
(br 152
(br 123
(k 7 12 0x3eca44ab546a92a7599a3e88da55876111b61a6c46894b0c3a8c2a54a8754a44a586529c452a67373eafc2451d5a9292cd1a1224dad5aa3cd335292929b1b20586890c3948eb2a6f3051b2ccd024cdaaad0fa6188f1667d3b8559aab54d88f07f4087f479aa55ad417c7f8fb0d121d68d30c1e67fafa04576528bb555a14f5d1293dccd1722ea525217c8b44b0c44aad7f13)
(k 8 15 0x234fd29a3cd9a30cd77ea544ce0aad0811fad53a99a30c94ad416aeb94d34711d6b34a838ca428c7194a04d5568ef41c898eb5fbcc528a53552a2b44994ab55188da957efd0a33f696212fd938d58785298737356670544c7c1372aeda7d234ad829e6146bf14687b0dde2546aab4668d5569c43561e355d6b3498878a9a0ecd999d7052521f556f33fc543e8813555a2970912a30d1a6689f3e81fcbe813555b330ad69a1e1f4c315acd99c7e0a21f291366183acc346ca4754a92913675518c35f861cce0b1f7e90f3ad0518675afc75c4de607d3aadc99a04335d6414cd9982b5d7058ab560ea70d58f87d779332044ab560e3bc5bc7c778811124d9d63ea311247c4cd4b1b3a88d94afdfa3ac39a544d9d6bf7983a91aa10999fa895288946cdc4cc4dcdd1216c41e67373e95a814a47e92a56b560abb))
(br 86
(br 164
(k 7 11 0x3dde6829fca71ee6120a7787ba9c669867f9bc547b9de668f71463fbbd860fef31333d966f789ca47b8619fe2a25c47deeeb224186f713384c163e77c56361323ec4c8fb34d71e6829de7bb0e525708b7599a23f058488fbac47e0acd4f899bad6e20e4163ecd1ee4ad2f838f73363eeb4c85f8f27e8517ba0b1f17e82bbd869d063838d7779137b895bac8387f8fb360ad5)
(k 8 14 0x1ecb38490f6192643ca326e7f1869d8a8d728e1625ed75dbbc829ee4885fbcc1fcae4e91305106f7619ae354a32fc4b9668a91305848991331b1eed575c7c59859c263e07d30cff27799d62cceb0fe355d6577bc4c899ae4bc5fc7c8fb55d7070bf1aa4ccbc3ae2e9aa52fd0eb5f89709927d3aeb66bcc35481083454ca3fa652226481618d520499758994544cbad9af78f891089409330913a449661fcb38a88b1fca38fb0c598d54994697b5dde132a6ccc25c7f9392775bcc2671f1fd26409aa25296a5ceb0beb34cbde2761))
(k 8 13 0x1e607d538eb4ec166685933224973acb37bc4ca6a3a30d3a0a599c4c3e8894ec260a13ac33ac9147430d2ecd7b8a5186529f429c8961a34a2a6f1d12ecd79884cdc75b54489ae75987291d621282975869d093849221bc84afd4a897ec7c6aa162ccd799866cccd58fa2a16eeb4ec1c1470b213157789135c2fd1a6abac5f89d82c263e47cd70b72fd3aeb839053cd0b1d6f78981d71b3abf4cd27466a7c4a86b9d6757e91512a3ad7e753e899bad3ab719a4550b8483fa74146ef8aa167b9d4faab13a14e5ac7dfa66b5449d7e4ccf7898a36b82760f333ccf766a3692a1)))))))
(br 132
(br 93
(br 80
(k 6 11 0x11b16e952321ee7a9ba36691467e8a38ea047e8eb40849df677a3efd102ad275264548cbad6f050be5a8fe205d613a3fc5440cc4eb828831d67f11f75a0546bd)
(br 64
(k 7 16 0x11d4142d63a3ae525ed849180bf1ba0cf60e2831f75ab4829465f81d6754ee3a4edfa5697aa3276bf113058f82765e9ec1ca51460c69d2b57e27c4ecbe0aeb7d87e95aa36bc644c9e60a36b93741918a317e51c74d58382764da0a8d4a2c32922e4fe46286b0cfe5248d3b4a452ce3418fa8c94afdd70d0ad5a89b3c8a55f87d4d4d54a4758fabd51854e3efd099aa71f7e9f493a2e8fab60b31)
(k 8 13 0x932dc195265bca4137153acde15a7f49915252eb5ba64868b74a8d73ae5ed523e7a9274be1a1465fc663a255aaa521a13b191470d8e849a463ad6e9521aa34c93d4745fa750d52875a55aa2fc52a544a96c264d52952a5f8a582ccc3552a5fa0a7f04193c6a9fd2a5f897bee0aeb30d444c8d74986ab5d6e3f417efd8dcf54a1366b92313b1f75a649eaf43adaed5568eb35c7e97a6b94b1b0a3388712563a295fa5e9cc296667592a25eeb8297e9d12a3f5463ae0ad58c85983fa54a338a4cb714647d2a97b544bc953f96a1ae59bbd4628dd6990ee10a835f8fd4a88ba5e5f9f49530877a8c77a5428ddf2f38a961b41073498792556e828b528c5067afd0a0a8cb55167a414506373d47dfa7316a28cfd1074bd179e9c6830d528a34a4414fa0a294c1512735e8b5112a3126528fd232eb5ba542f51256c15ab31)))
(br 133
(k 8 12 0x2830544c7ea3afb07ea563a2dc3e93a7ed260a414a6a47135ea8425c892cd4982825d9a992f48aa3e1848194c15de48c49e0a6ac54971aaa37d8a124c810914b9153fa64d55241fdab6189ab4166932dd321454a1f73f4091f4748ebec598bd2ad1247d5b05a88971f7152cc3bcf64b8d71cd66236ef47d4a95a080ff3349e27052669f87e9cc40956829fe4efb50cf41af1ba084cc74a53552a898bd51899294bd0d599946fb668cd08f47cb63fc6c5993347a3ed31122862a52966a382c645297a264a53885ea8c2ac8f5ec4d222471312948d195e91252a8c1c44487f3dab66a5eb3502f5)
(br 83
(br 64
(k 8 11 0x9ec6cf546494a3a82c7c868a5c5c2d65f1b43e7a4163e97232868895191947c86ca5f64cc8dca5eb3f2827a9131eb1b9a90f0e313828fd3547ec163e1f45ac34449eabd105879a651ab47a82ead54682bf6523f456b542fd16519297aaf47e8b73ec16673126a488e6505353e84ee3689cd451c767a3551d8fc1c15b198284ec657e263054d6263f4899f443d468997f0d0652d5465fa26f59490d1198e861c365220e56c3456c6676a310d94c4c8ea52bf8f88ccec61c5c465860eeb0ced7f1d061bd4f2a096b292c23c86ba256a2b68250af446df64e4ad89c167aeb)
(k 8 13 0x868eb8cb0c3ee3647e1a931414a942b710d1eb35618388eb59c3499bd52612b3121e4f5d70d3d56f291d6568951f68fab446ceb2e8a3194c586255194c4a121e8f9c4b30e2ad4988dbac9993d26eabc563719133989338a8d343d671f5bc144f44bca55a15a37c6459a0e2b50716719998fb43497c662b4121a56a46b246475c3494bd42528fc35d6b30e248a52ad4987d9a616c7f246371523639c1c4166e20b1999a52eb5ba64569ea47c83c66820a31b26e28ceb8dc5443e0b2907d1cd1647ade6223651a669ecd46f2dd42bd23e2528ac4c246528abec3f8eb3dc7d5a12fa0c54254ad15a911c5262b56f298680f733ac9265b9844152f49a6a22a75c156e718c8eb066a0a9738ab42ead4448cd38cd41c59a35ceb4aade62d5))
(br 138
(br 63
(k 8 13 0x49a465bc346696ef527a50c7413afb6196e27438b363246d373bc9bbec4ea371f568fb1f7273aea21f43e8e2cd2b6622dd4305146669ea4a84153a25d05669c47d18675a556e4642b93a30cf33ac9d2ed044eaa30556a644cd9a8285199b412265193b2659b190cda09e47da3e98c155ad5047afd224ed0509a2ecd66220e778f22de0b313e85fd049bc14d556848c64797a841e66ab0b75648b1b23a91a83370ef99a754d0bf3796f612b542bd)
(k 8 13 0x4a44798617557050bf289318d9194145147956a508d95e6211e8fc4c5591b8cafd2217e73161509054a6628f17e69aae664c497a3e5f9cdd6bd06ba7c915690598b543cc61c6c4793f23ad85fa948ea52b718622d6e1aa4ca2d5a1665b97e479cc35ce223f052da2e334116ea19985fa949ba6697adc4f96e2dca55f937246bf27a7a905356332f0bf5292f91c7cc35107b5690d0b397c64f24660a464bd0e2a55fd04a175a74568d54759a27438b347da0e8f9de950fb47e0a23ecd6aab6822b42b652282716ab36625091f3bc3bc34712854612ab709a868ba3d53a16e8f4a92f35505569842765e8f9052327acbd6e4144cd2f82b555a7113a82a85d62b4868d556c4c4fe1a56a8d2293))
(br 143
(br 73
(k 8 13 0x254389230d097d861a1d6712455a991461470d334e223d2a1c497a74cd0b238c348699a9512a66ab53341131a69323ae5e2550d14666ab682d5075c64e2448a08eb25d3f8c9c4892854621a71224a166826586712d4838712cddf412852b1d0b3b08b228ce22ccb09445b9c5314a8fd1033d4489112e4a9c4d519a5185f5aa055b29166294b34a86ad451235529504612055a15b4d2cd42534cd112fd0896aab66305)
(k 8 13 0x30d2918705039ccceb46c8f4a4de91af420b315e8ad09b82cc4de2442f4a33191b548ea0a3ac93c157e5c52f08b28e623f4e74d416361a61cd7a51478516aa945867a465316a8bf4f63a2d555948335aa555537ecc60a8107b99856c161e254bf75825c998ea0ac30ad2fdd7230d5414f6b712e1e5053da94e24fd1b2464fd867f15b3312e23256acd6e52c14132ad3c84ece2a55fbae8250475a0a30ca53ad7f191f4414999d6bf8ca24759239483c97eeba0a0aad4088b48c1ecb3828735eadd429d))
(br 148
(k 8 17 0x91c340eb4cc34f5918ad3d56e6127a7a90d3d6461ecfb4f43f9d70d3d56e710c31f73f48d5a25d233ae1a247551d6797aa0438881449554f481414519ae28d22fb0ca2056a82c4d5a3f4cd27a355057e99a950b57d9412d5020e240c4e0aad9883f489ad49d244834b91375848c4d662cceb4a8992448156d84328ee3acc21d71315aa3489642cd2a16a8156cc443c914b96e34cb31865127eeb4a8b7504993c851246652b5467186838922650e6559e475922990f22d4ad518999fca366a05ea93)
(k 8 11 0x1130ad8289cbed555fc645b932232b76a86697e8ec654a17b3d4743ae2623afb5fc6503611023ee0a16644dd7054a866b54599d705568bd7a869264d5166528979ec4f91f5775c14335aa2563a29423cbfabbae0a6122615aeb8288291c39bed7e818cd442cc5fa46eb5683c9aa40ab60e07f6697f2312f6bc1c5fa9487a5e82acc23cb315a5d978b7194ad82869204a55fbae334120a102bf5585fc74599d7055b87f0f691a3c40afc39add7aa1)))))))
(br 160
(br 123
(br 117
(k 8 12 0x669c49d05f3a92f82acc428934e83f97e9d2e85fa74d226f1d2444e923351222466e434e26f0e28d88dd4e1a1fd3a933a8fd13a42cf50d129429944593ac540b0c79885274274ca389760a23c4fe3a712848e9349d408489941fa9132acc8e99a2ccfb4ea1a71284eab713a4dc8f05f4985f1856e9d3284de2a8526e5996d389d45d92b5ba761a23c970fe479444ae1a4366e6f1372461a1949b9463a8162a6430e6e54d171749bc7447b3446ceafd12e478c35fa7487a3e478bb37c34e2a5)
(k 8 13 0x204bd0ab10a2aceab79892e31443d567559c748a8978ea629b15622a4a8e2750e3055b850a5d155e858e2ab72548ab1532cd21a21a4edad637d91b19a489467ecfd2e414750d223a514dcea950fd40b14348ba3f5021fa8119a7ec6c9fc34ea719890d2748fbec1054e97b594c4fe4c546334bd48c6e2a4cc27f2f47e1a9108ecce7efd2870f59b0c265768e9860e6611568e9744750d3a8cd474c36113323b0f30a6430c6f4dcb33a847956734dcb330bf52a1f620ca337c341bceafd0e6aba1e17e7399b3455d0f4cd3a4ce6e28d0f86c749983abec617ec9c9989d3f6a69ba1a23f530ea778db0ce2a5))
(br 130
(k 8 14 0xa15d9a7071768acc41fe2b2723649c49cce6213b33598bd2741fe4e8dab62ac32360e23acce6213393a3c56e671f0bd24cb74ed54a106f47e663ed1f6199422e663548fc6d2623f334e847dab333fab62acd10d3892a254611c5260fb30e36515a611e5f9ccd3999c53a25576a51373555a4bd37668ad24e8db342dcb3328c323ab738ca5260a230ce22ca4c328e2b70a19394a0ca8f284fb66c5430cfb284fe23a6694ab74783494366ab53e106a52845b902ad5fccd3a13d5b86acf50d3a92945499cf50a4e847ccd9a7110a4ea84499e64ace6668b724d664f54f6199445440cce620fe49ccd9aad5384ea84354fe979171fa4ec9d3e6510234ab576eb)
(br 126
(k 6 10 0x29409b4a9d662758eb35daa52cf425d864fdd611b3a87575b0cbd538eb0eaa55da8c106c37594a1865bbacbd538eb07dcf4e24aa9576bf)
(br 125
(k 8 11 0x2fc4a97f270fe4552341e6624483cce5e13249aed46d709322a4fd3a7f9385f12a5fc542765e4aa5e3627f2927ea72371551b0c518a3499332672f2fd3a4342f46bc34e2a3146bf23e955da9446d0213e9d528bb1045da95aa294d518a6aab43494a9d9789e9c48fa9cb3102195aa52aecad51894a9cbb23a29cbb869d440a94ad1026194a9d5fbac12a568710f64cab5ab153f8a11aaad2668d9d67103a9c5aa24e714cc550b4984a95a9911e4caf49f89f9ee6675b554e1327f0b63fa3f2705b8aa3f1b0738a83a9325ea2e4652ccc2764cc9e2a1dcbf2b66624c9fb0e3eeb4e84585593b3f3f8914b8730be9d75a658acd)
(k 7 11 0x12f9f84cb363693038a764cc6d4abb0a514aa38e9ae21a48dae751329366c2c22ac34c9aa2f414f1587b0ceb978eb5fbcc28cbf4d8932362f66628b3b86aed4a6b84fa1e852b420b54a5049974ad6a8990d25d2953b2f09929576a313a2750252afdd707)))))
(br 80
(k 8 13 0x3dc7b9153dd1b1308d51b5ccd0cd628fb45d0d4996e18a7bce47bbf55613a86a4c7597e7badc24e2e7daacea43c5da540deeb5da8c2eca7275d6bf33486a6e5999a4ddd6f74685f9ee51c5c51b5c5190710a3a93afb5f90d4ddeeeb40c742ecf78b81be728d13145526ad6693314e7b9766f17629cbb37a7c2fdee27d76810fd275761fd5a930a74cc86b775c144557e3150b8993749d137b905226f717e8286f205ef174d87dcbc7dd644592f136b8a71bc236a726a37cce0a1bdef3906f7b899c5489275f76166af442e2e10b24c7f7dcf499a2b1328dae15b05276fb0b37dc7c3ee7a4aa262b45ba760b332260e6b782a9dd642d3310544a7c4ce0a93099a9c8d8a7226666f8284ba743d8dea77daf59ad5)
(br 72
(br 123
(k 8 14 0x156669177ea2445532628c542c3d5f68acbee20c397839aae2e8912ec5acaf444cc35299a3155a19498a2aad468750973988b1bd1e55a2489986c55ecd40de893157a3153223c2fe2efb0329d44a9856e1851eb355895d1c8b9862cd333f8691318a9929c89b0cacac2156fd98cce6f1d10d3f4ea66841cc55a1022fceafb558b3102a726223dd60cb1d3f4ad59ccc31915458fd7584365e7559bed6e3ec75916a70a7429fa29cfd2cafc998fd7d94eb322a599024ccfb938b389ab51a4549704792efb5588f37a257a23a2628fd859a868eb7e9d47e842c54eb3289bc555a8d0ab1bd12bd1d64cc99cfd5a810654345bbf4ea2b51ab3618869ea4368e4367e9714f2c3474fdf71511d4356eeb04996e658e822ccab746897becc386acc09e44cbe93598c329eb327efb8aab53329)
(k 8 15 0x669fa85a24898a55f846d1240becba11b53c4c53a8cbf4688dc5453a1662a055a23647956fb66cd42fdfa7d8c324c894bc7da0ecd08f44afe3e09947c4c7db36160eb5153313132cd62c740f58999a5fc54fe3cd071568dbec6687346d7f1f2270b44843de68f62af428c35e664cb3616099d84ad16e91a659b0b28e24c75a9c2046f6294e49a669e999233ae2f137a81761f2f1d61262648d53accc52b61f131d6bf7986ba631b4fc93acceb0ea950934bd1613ec51fc56a4e4e2b425d12bd8d9d71311227ec3538ad49a8c4689988b8daf5122348153afdf604fdd6c3538652b526a305b91aeb53afdfb29))
(br 152
(br 64
(k 8 14 0x28c294bd7dafc938fd99c141ea28dfb29619051ae28d872956a4c3ed8605f3f8e73343cfd5e8d72fc879f67eb0c35e6687946bd3883f6525ea8c4cdf6bf7a84f66a4ce0aeb1463f4bed726675946c3226518eb82a6d5aa7053bf41c5d61ab511d5aefb51852c1c5694afb5f88d2f452bf42f936ad82aec4d88d618c320a8eccca343cfd528b723a4d51d42b0c8b93328cfd7d986a5388216530d07d9d64d42c7430e52fd7a83f5339497c2f85f82bac9b1e61fa8793f43e667b10f8da2624c8b9997e52c356bdc7e8f50bd7ac3c56a0eeb97a2630c61cd5eec5)
(br 40
(br 106
(k 6 9 0x19a710e2fb1ae6694a8b8cd4166644ca333466c7df68914a1ae52bed4682aec89a0a9a96e26675c4ca36b87588999c144cd7a5bbed9aa7)
(k 8 15 0x11b43cbb1f71515af71f63dcd716eeb1d68797e518b77bb0e1a186f73d59a0955bbacd707349b0dfa10a6199af71d6fb3d445cfb75875afca33dd870d0b77b9ae3dd337aab47b8d7458eb7d850cf6f761bf51b2918a4783ce1e12b337d8f77eca49f9ee3ce1e22f3f75c35261767bcdc25a8e49ca43ad4e5d9ef0d46843cfd49ca429e1e4fd477bc35860c387a667eb14999f66694761bdd571d1073ec5fbf63e498f51e68b9fa8911551a1f3517e3b91e9b92b86c75ee3f47d93b7ec6c7d8a38bc3576a50f53f4fb8d87da24c55587a9fa4cdf6892667aa9cc547af4668ad15a9315ab7618931fa3348d1761bca599af66e89398519fa17a7ed4e66891265b91aeb47875a9c49dd6bb0fb529d61472f61bde1b05))
(br 56
(k 7 10 0x3ee3622ef747a94898932de0a22cfb16ea766b546a97a12a89b5430e662b62b0549861c151d7b91d2f4d55d9a44996e2ec5186f4a95a93348bf075bee1a9321a759aeb70b78e92324dfa29ca396ef786b0cea1f72f12f2ddd70523a56c4daa414fd13328d4e5dbed7b29)
(k 8 14 0x224d522a44a341562adfaf7085869fabb529051fc3f512f7236a70de429fabb4687e9eaa71fabb20e7eb157a0eb2f5f6890957daec4cd0f5e92aa76ad645391214e951fa66a25aa214829f60bb0599a1e7ea257a3ec1dd0ac31668b8eb7d9868916e1bdd66baec618cd4a83796efd7aa9d1b2908d7a88aa35862943d4fd94a34bd1f6d55d87eaf58a691265d9ee3de1e2ecf7999fa1fa7bcdc1127f0fe47ccc8ba670f3f5eeab0759a5ef0d8e85152afd08d7b8d2ad828669614a9d42dd4e5989a4a91b3dc7bd5c414de79ccd1230ceb44c7aafccdb0a34335125d07abdcbf4684996eeb26c5392e14e8d59b0d2afd02fbdc2fafc5f9472ddeec3226d746ab6523ac56c148791a0de46a9c9356c4c1d61be670544b343499a52a55aa61))))
(br 64
(br 168
(k 7 10 0x18b1308993c148ebdc1fc89a5ca37d89bd644367f2910dada7f1d7bb0c14e5dbed0751b5c5f91d7b8bf10d8e8fb5ebde7ef520a113058f90528e1628d055d9331bc8b30c30d7a8e9c48e8c35ebd461c35eea518a83862c75f61766aa52fb51813a998eb1626435071768f96194bed7e21b291394fe1b1d7b8651ee8f0e20debb32bec5d8f738c344d8fb34ab60aeb)
(br 176
(k 8 14 0x3ccf513f3f91b4fc5b4b93f6b93f7a94afb41c629ea3160e4ccc523b297dbac3ed1f61a0e2ed4a0879954e3ed7729758a51faeb11d4a5fad71ae52becc344a8c759079993385c4c23a8923e5da95f60fb5d88999a960e23a9dbec3ee3b1f21a1f69d7aca5d6bf1fa89a3a10d3ee7f5912f1d61861a74999f7292f4a3a6a2f6861fabd9fa5dea1dc8f17cab97a4d09912e5f93527b0d3a710fb30e6a8e89d2f6aa8952886886a75eb290fb7a98a56cd48691e62c75d6f7)
(k 8 13 0x1051177ebdc8398b130f712e44a8cbf8f91e62c7423ea37e83f6532746c8d93f94912a37d8c53ec8ea2451a1e7ea5deec3091c4c56a8df67e85697b3d44ca383b5c6290b2d8fe8787f5f9234fd0b51861d0c97a729abec17a9930e863f4a37dcfdeef51335f8c3518fd43c5fccd3a35d053f45f94638bed761867d9d44c8bf13d869d11e156bf23e6651a1e890837d946879faf57ba947b8f73aa527e8f72fd3a41452bdc52bf4528bf4ebee7a4144f54a20f3d8edd441e3a2fd053dd1b39355123f430e864a5394d5f6f77a87dc148f8697d86917def355693d3f44e63b133dd8aeb)))
(br 56
(br 168
(k 8 13 0x2471311ef72267ba647a913336164ccbf334a37d852a3def711863352643d4a4c8879d67ba651e3ec7da668a26452986295234ca8c4c986cd1474fd8630d4a4fd2b4cbde1b1d0898599d71d7ba4c759aeb71133ec7dbde3a3d4fb4e875bde1ac33a85b9133dcdef55e91d0eb7dcbc3adf7130eb8ebdd33291264c97a274bd1274ceb68aa4c939ee27666b7668435ee9709d9991d7bacd8634ca2c9c51bdc1851e1ec1851ed34eccd4a11e991866f13a435eea507dca5334e933539eeb712927353939534a66623b2997a4dd70513b45cfb758759af0711d75bee5e12f4cd2611e49916431bd6eeb8290b24f0513b3fa4efb05b8de8b1fdf682ccc4cd6e24c99addf6266b782bad9ad5)
(k 8 17 0xbf1664ea4c6b99ab721e99887acdeec31f63dd3a6690d23c5d97e2fc9325d869d8e866c6c7ba3c33428bdcbf7d93326af761a76e2a523a7a8f73ed9a3ed4a19b1f35c528cd6b9861ae66cd5f71b19a6b88fb3483b5d16555654748d87a9af2f3dd1333667357d8a561a744bdea3dd4a8f28af47d829666fb6b9073edd63ec2b666eb8993310b99bbc75845adc9399899adca2fb66b544bd133dca35287db362a3ac4ea9449a8e52c4c85b35aa44c75b3428cbb868cd6a9d46693389a74525478691e52459d1d3af78ea6428c5ebdd8625c44ca3bdd86b30f75bbae3a2fc931f6b713f4bb0c4553328ceb498f75ba6417df63daf5eb29))
(k 8 14 0x41d0b3ccf7264435ea668619d7132fcf72267b9153ad7ef51746b9eaad4692f1f71315a16eb3618b3435d6f7086badeecd4cca43aca54a8eb295ee18652a66435d6f79c8999f67b8eb166f7b0a54c52e88999a2cdeec514a3ed0d23dd63ad66954cc745683fab5322253326ef74558622a83ab59a21a3dcd347d5c4792b335290d13a1bc8f4aa1a9901ee669d668d2ad75c144a9ae23e7da5424c6f5d96f057587dc9cd320a48df622c1bdf66b9058f9fe0f3320a4143fbed1f56bad9ad5)))))))))
(br 132
(br 80
(br 94
(br 118
(br 140
(k 6 10 0x890e65da04ae9949ea4225ed31163fccd1e1fc8b0e6369153fb4c908febb9b8328db3d8da643f83faeca3408a3558488873f9475f8dab445c9fa6e99a82506cb2390898a832746e0afd)
(br 152
(k 7 12 0x12e458fe1a91729652cbf9bc7c4d97e1fc9b2fe6f1307f35e5e26e3e1469b77c6ce61a7234cc335369ec6c34d121fd7e47c349fd3713478732267f0f236b4ca355d345d9164b94657cfe0f2d328c51a267f558a320e939767f40ab42fe4e1d628d033b8f8a5c7c8f9188b25c731a6871de21e0ea348636fd)
(k 8 14 0x2671746c458fe4b87f75a2b13065a287d1968228d031f0d350d33938ef13b238394123c5b5214ea6f4d075a6e6e47a64ad07f2c8c2146758fe651f4920fe4591e49288249f4458d34b946654cd84194d2fd8f81ada7610ca2a6971ad3422cd31fe6e0cad347a6426ceb458fe55ab627491358d92734c669163f9462cda6992b434c974c92150490d3636430e6458599cd461fd9a27f0b2dd2e184730ca30a5c4bb35a7618f847b4c7f08f8d9272369b459462369f09b3699a39a3da61cc99b35273f91b4bd350723e1164bcbcfe12f2f69bae273d)))
(br 93
(br 176
(k 8 13 0xf29f1fc7b166758fd1d69b1058f9fce63bd8e1d69b464ef1de8cd06fa22b191128abbeb26f25e3f6324649b4f68a1fa6f1129f11241bbe360f29726c8ca2d8ea50fe3a9370c32112f7da3f053e8a50ef419cc9d11f4b94ac724a8abacf2b710526275cbea23348fc16f211f4d96e41cfe4d19493a3e559e91d0ea44c7c529d75109e378eb3fcf66e4bc4d92f47d6f3d0ef8e8b797c953a4946996e3ad073fccd1f23b3d90813c5f19e3e77a9490cfe1681)
(k 8 14 0x4147ec842db217e95b3119a25c3fa24eb90a17250f39f9d73d266496163ac8c936a520ab78f8eb3ee7a22f3d20a20b1f48e6220b1f9ed8d0b13292c8503450b34f8fe2cc3fbacde3f48b26466a6c378fe8911923e4563305378fe23e97a32a52dddf7b398319a6154635396e4f0ceef262a0a6620a51c649ac96a2136eb9e9bc1accd44a0e4953d759fd033722a44a62928b1cbc466433b24a8cc2d1516a909473d21c6c4bc5f12eef9a84da5e463f4a74f44dc950227a3ac9b92a056e9d1325689b759057e8891fb4f08fc155b31135318835bcf5f649d1f294348fe3ec5418c8d9bd9a8912f44937317792f484a31127326c0fef33beb205f4ba04899a87f26e46cd24297bae4a204894548a9469b0699a8892b3153792591b340d73d409121e73d3ca9632c7))
(br 133
(k 7 10 0x77a4618e2252efb9088aadca58283ec9c6998ea518f2389d2448d358999a1fc9728c8ab1e0b1904da756e44ccd91887a4ea7c84a7c4c4e8d31fcc71ed12cd9ac9449d6625eb628c47b1e2a0e6d325cc707f93a1f250fe23d8f13798b525c25d02a313f4094a5bb1df73d)
(br 138
(k 8 12 0x4d4e69124693a6a8b3ac918568bfadbee6ac711b4588f4b9d648d8e9b0ac9598da44e64b8f31063193339cbc79a673563bbcaca661cdd64d51321d8ed314622c972b2a38c96ea7266779d616e738d91341cef14d9e8fa1a699c1d5b352dd564953d27b4d2473719a829358988cbcd2313b2fe4b13acde47563824b27ac92d232dd1e7f24a4964e8c9192267dcf66a0ff254664618e3fce43cd845f87f1de792fd2facc956e9d)
(k 8 12 0x2fc479063d902ef0875343bd029ac1d239c8899df4d48e4e23289a0e779ed9a7f1273f87597f25464e6b719a43c97a7f1b3993f43c52a1e8b25ca38c8496b2eb3f879a367313aeb5b84399aa307952883ce5028b26a528399d62b40bf4262891029d3991326b079c99a7f08c9cd3ab799a9c20a734d8733f8ef1fc69be84c51e7331c458bf334e69b08f97a9ad3528eb34c8f1a68c9fac7918979363f9a73d10e31c7fb0c743f66305409193f4758978c899a2c9728dfa811164b8817ea94b7539395847ea9c3aec33d133b0961b5c9452cbf7ec8ca091935a0a1fc735fadd3b1f)))))
(br 102
(k 8 13 0x10b1113fc546395647d15498c71078aaac9d24e221fd1f24634d0544c2d024452318e91a231520a892664b9153fa4d3231c435169352ab42331b099c7d1944e2ac749849c7cd208982c7d0209b8fa2a24d193be6673073077ccce71549b1d4a2668b2c2559fc898408ff0755a8ddabf0ef8da2247498bec98c5c1fcef63bcd022371929a50d338ba36ef7687f4ccc723f4d1f68c88ccce3f1508163cc60a31c8d98f0503dc95070c792a1b1d0f683c45e64c60a811338d902ed4f89722420e7f76915378769bc3d9127f40cdc839124f4893b6420e2972326f3bd471b2429ea2b0d2461df4d4481fcaa3e9bc77a4d118ab1d323bcd327c464bf17eef39cdc699de2c69d9192fce6efb0c6c26c8b19c4d9a626561779ce6e3b44cc648c8ed7794e69d86363cc9986c840e61c526efa08733bc9b2324d9de8b8ab1d4abb)
(br 86
(br 118
(br 85
(k 5 8 0x227074563629a8abbd13939fc1fcef3c89f2628a9fe26d30c683a2aa3)
(k 8 16 0x34c5d89b21d16990d657d468b875c651f8285a97ceb2249125c4b88c93c49489a50e4148aa0e7598d6e44d0521c4b9a53e22c77c5c4b85745c1424d1648a1d4a116871163fc4c22c978f88a9fc9789d848290f194f5331b0bf8b87d3ae0a1f459438bf1ec4560a7f2367592e8734859ced0523625f077598d6e9d07f348a32febe12e698b89734c899fc8fa468bbad3e0c71f4bc5f8eb34c970eb319a67f34ced6e1a64b9761bd173b12e4597627da7175288dbbd59116489d6a5093758ef4b94646ca344d233f9a50e16a9707d97aec8fbac3ae26438bb3e9fd330d07f3f51618c7f7588da26875187f28da63acd311321d3e5f85f21cd744c9e8b28e96428d30a5438934cc9ebf53e263335fa2c44e4621d05989fe4e45d050792f8fe990ef999fa5fa957681))
(k 8 13 0x113498894550f1b10ec70fe1fd7e25ceb438633cd6e9d113858c752d2f28e2aab09aa23156385198e444ff15558973ad152ac1df0b47d2e25d0f599d61fe2a9d49c142de4a1271713a44a1e3e858f35d8d707f83a1c51a270b17e5baee6a1fcbb02fa3eb75dcc45dbae0a810c29ea0a08763c443fc151234c44b1c2258e9785856493869567f31c3fbac2dd1163c162a3ac8aa7a791d61ae759fdf631c63c55de116499948131e3f055da645591624e77c450b1df156391327da621cab22a86a5ca0a2a5051586a2d264ec69c5cf31d72f08b20666759e41deb740c14bf09e9e52e4f51545b1d76a5))
(br 118
(br 76
(k 7 11 0xbb25c4b92f49e264be0e7783f9ad0510e3fbbe6e7325e9991f7592e93a3c9391b48e0e25c730e69528e3e1cc7f25d2789d546993f46c8db4ce69392e2dd1b83899a3623da63f9cca6c9c85a5e273d1218d84592f51bbcb7a58b727e20eb39dbbd2e46d1716e2dce72f48d760f61fe273d26e4f0d)
(k 8 15 0x98a7afd069a24e64dd4ca6a23450d34493653421bf67b1b0870ca7327a751d625d0e817e8eb21da64dd84262759cc98a4727318bf3f87346c91a63274dc4c9191b1266a46d3647d2327b1707f9fc6dfb0710742c98a0f33399539390710e83937318dbbc2ee867793d699362fe4e18d171a693a1c930d04391e5f9cc973885396127cf5fa49c971cd361024f23da642c39a6c5391ed389845d1b9ebf60e21c3526693a3c34d368397f311025fd55de204d30d326cf25fd344b91e49cd3439c61aa50638da1a46dde13d69c9c8297e2fcda414bf319cc978f89317e2fcda279ce0eb7))
(br 93
(k 7 11 0xfd1e6759073992518e8dcf4d246d0d31ceb1d0929d63a121408eb1f7e883afd3b1107f9797e4bd31779272627326e3f051074e87b1e73d8e84ecf383a74838f38ecf5022748ecf44b8a683a7b2f3a89b0eb7da3f3d82adc448519d64a9e89b1373d86a641058f9f63a23f052fdfa266799a68146c39916fb102538c7a09a71f9e85fd448ea3e34e5e5fcf61aa5)
(br 133
(k 6 10 0x29482a2675099a6843b1e3a295fa8913626d6e09b4990eef88a0a9d242275de89d5425d3a10e9d8e843a250244cea4cc94878fb9f87dc750523ea59c8894fcb32964e23ec746c264a563c4d2f3d)
(k 8 14 0x8e8735b9d43992e759a67e87323aeb5ba048d89789897a196e1171b7e90f45c278e70744da6a50d31fc4793c73027c950739adcea089ce60b3d24b1d3f50222c83b4c5b9fa735285fa0e2b1e68991d7da0a4460e7f20eef0eb398eb9e8939fc733ad7e4460eb74eccc45d433ae3a8687324663445050e6a75b89b20aa6827c4505a4a7afd29ad3029c45fa22ea69ac7369a9d4a26cef0a2d327afd1129e93d86a644353d4cd04204999e8bf4f58e0e6a08c743946750ea9910e75a06c227a4dbae1b1d1de136ef4ea3a4e48105fa74d252ceb490eb317ec443992e24e4b8269a45139d367a1ccc74f47d2a6fd98c15271f)))))))
(br 72
(br 90
(br 75
(k 7 10 0x7eaac17dea3d443a26ad3f8ad5b931434fb53d217ea4c1947ec1c4a6427d1aaad49893354778fd91af5131f0ef25513569134849592893c4deb0b0c73563e264ab89856cbd212544a95b1325e8992b079883fc8c93c4c2b64e779ac49cef568ef38a1c5ba561aed)
(br 147
(k 7 12 0x44966ad11259c944dca52ce82294b388bd459a2648e1a17b331551132cd964659a65ea44c1aafb56cc41cdf70d2624c4ba0f6ad40859a750d09e3fab532f549ca45994a252ad498a523a294937ec45131f16e8895a11eb39284469a7f7ac2c8980fe49c4ebe2268f0feab99a240beab89ab6621fc7717c7b0e2a513656cc61aed)
(k 8 14 0x24683adc2769e5f8a724c6195a9d8fbf4435daef1fa2dc445ea92bf492bbd3a0b32764a86bf65224cef8fc3c479262942531f49bf4b7538d505bab5ab31435daeb16e3e8a51d452a25fa1aa2045ea266a88c94a0a22f54e843dfab313aeb1fa891fb310b729c9375966f5093758934cc365217a2fdfb3113b6aa9a3f65288c946a9072fd4b0d8f83cd122f56725226f5858779fb3346c69cbc4d9a7132548b8a58d8eb14a98b4e2683c35da2646b10f5596ea70fd7aa1a98a4c2dc41c9e41d3187bf54e10743dfa77c942f4a54450f7e9def54eccc444b7928a5868812dca55387d4991124ca544c7c47cc622d36699de4a8b723ed314a59bbc989d69b1df0786bb69673)))
(br 94
(k 8 12 0x791de9a96f3142c42bb43be2a768ef1df1547c55c2e4a0ed55974fd04ba2a7f4f83fccc565df1542d57253ca244bc8fa62bf8a863c7d3176855c5425d8e6a89794a162627f1572742cef8aa245598eed3cab449cf224e399e4479235fd04ef24e7f9987796e9d0bf5b9fe2a29523123a0a5d1507f3cc4e16f528248d419387325e164cd3b0ff2f2823fafe2a0bf565562b2bf63c544c54397a26204ab31cd6ed5687347d0b26aed0e625e3e135559462a76cbc26a518a891a2ac725e16144aed0ddb130a5398c71ce3e2953b48c56cd62abf1de166fd398fd4d5da495618ad651319)
(br 86
(br 118
(k 8 15 0x29c7f41c25e52ef2cf1f12e378fe25c499567f27c4c44d07379294cdde52d1525e3ea31aa2cc59d0dde1471b48c4bdab31838d50f63792f4b0fe8d9d6698832dd8e31d2f2f18e354a53792ea314a4e9aa63a1e3e47ca71fc24e5e918638fa8e1b4109752c499324391525e5e24c8726697618f84ba1ca327e8f9df4b8384b9bcb8c7c4d5d699933839fc34d66759338ad86261d6c32ac93a1ca327e10dde1df418fd2c3aebf131664b8efa0cbe1a65097a2a5250c77c54afa5e8230ca5adc8112ec7226ab989e4a1a1a5983d9fe4e2ccab9993726f1b49c8a9156b967334383790e55a1431d0e55c54975189d26aab1026f1073ad31af9fe2624c5bbacac8c38acec63a1a2752717052c6c3fbaeba3ad0a30e2a4ba1c8aa665f19)
(br 138
(k 7 10 0x9316e3bd1f61a74c70fe9789377aac779263acef1de83a4cca63897bd5071263fbbd565d23210e93a08a5a5f1121a47d0da59191df0d97d04ba1fcc716eeba6a6497a822333508b53d06364fd2f2fc49bbd564658ea504fde6873f92649d0b1465ba742669fd66c25ba227f3c92747d490fe49a4f3143682d5)
(k 8 12 0x29699156a52a226f177e854ea335429194449b9ea8cd04c2811a616e4fa5b544665e8997e087a05fa48d255b9de4fa587dc8cb30c7265f74d93a741943f96e77d749a9fa2cdde4cd6f4b2790d44caaa262dcf27b22444d32b39383ca04d522434d32975387f12ea32621aabf3d9664bd04598a5c9513354994b995272912617e933d84e9265d0f25388749a062209e4ba4c8ca266106525d272909e49e263ae969d4c834d02a718e89528972dc49c9c24cc224c894bbadab1f1aa528d3898fb0ff139391328d2910e51a950a2647794689aac52932c711f2ab3f7db552f0b)))
(k 6 8 0x4950d22a85beced0a59e64a1e61a47ca712547e4683a752ab70fd4491586891bed0710e5bc7c559365bc953abf))))
(br 86
(br 136
(k 8 13 0x3b52309d4556e69ccc27c759fd3a12e25cff5594a160f2d324e8b075b4cc2939fc698d35265e9776c4c4566e20aa4bb4a5a0b15938d72cd431764b9433fd565235d29292ed4565eef0ed3c96a2260a11549a2c97328ef0efbec143fbad3a4154307f34e5e89bad8e46d4313a8796b4b4bc4b98e31cca25d6aed2968a8fe698a8a823c9fc4bb4e5eeb04eaec97a19a61fca51a689126978d98f05b088b3acc70ef439d74b1163f92e75c4c127274587f5d9294b83fcdd274e98f05aac7c1433fccc66c2d3a0fe2ce169d17650cfe22c972ecd3a2ca4276ce59c54f21130b0bb25ce3295abd442cd39487f4e90b5a893a1c639a767115939a74b44c50cf2cd7993f42c5dd0d2f22a8f9774b778c7275d725)
(br 64
(k 8 13 0x20ed30fe465051ea24e5f08e878cd053b3305a92f3fd44334fe75a329d6a821d163fa4c75a768282c7c4e9a62258e19b0510e66cfd233fc2c6389b30c86a86cd3f88b34c7f116334ff0510eb5448fb18e3fc94335273fc343fbd6472911947d8e17c9b20e91a1c41672eb3f90726c83a1c47d8ea528a41672eb45bb43be523b529868899285f21d2f8c85b10e7f3ac650be41ceb1aa8943ad477a3f0514a0fe9b4a8638b6a53ae0a2747f16d0f19a89072944d96e1ecfe7791f75c3483cf448d0723eeb2f93d52c668235c5a8878c81e8b67f82a248ca3e1bc45c64799998e2da948b83fcbd418fbaec2bb)
(br 56
(br 160
(k 8 14 0x31c63a7eb748c639aa1d6c72e8cd9183e9d6571d6c75bc54698a54ba9c24659ca51545830c7d152373d20a43ca52e9314a66923232d531c3354b8f8cd91c36a22cc932dd23948354b675d2c86cbc1fe1a3edaa3ccfb63b362a0f64bd1f46c8b4b9666f24c4badca512e3ecb3378975b94ac79eaec669ae7598605f30cbb2f1f61ae978fc1443d2ecd4986b8be618d717cc32ecbc22cfe4b8fb63b36464f4a68eb30cbb2f0be2165d47d2ecd0fe8c8b38fc156e9d)
(k 8 14 0x2269d13b1f42c2de8649a2e31c9d2ed0b1771721e3fa4ddf3d0eb8ba5f151458ca163ae3e26e99d352f8ab548da4e46d278589718f3d1aa891265ba763e31c7f0fe63c7d3918e2dcff3714a498eb5bcbe2b0522a598d721d2e11627ed74bc3c829fd265a54d414b320b155bca42d5058d85ac5c3296b1b779334be32116654644b91534cfe0fa974558f051667592eb58f897bacb51fc3d9667592f8aa2c94a5e26ed226668c39e98e8689327475aecca08b1fc7b4ec7d0b16e91aed6a3bcfb44c4b8fe932dd1503fc8e275505dad6960ff230fe9389c365252c8aa332f232cd6a9231d624e94a46875ad2c9390d31e2f3d0b577a332f049995165a92728a3f96b294b89725eeb4ec4dda12e6512e4bc3fbec4bc7d26d526649cfe35e1e49d1f05949b5d2e22b2f4cdd69d05bb353a44c75bed1f3fb1e0b51))
(k 8 12 0x34cc70d389a5cbb13a5d9da8b0ed898d5669fc3794d35526116d73ac4b89b45c4dda6512e5d88acbc49a46cd6a87f2663f98f3d1af2f12e275163fc4ddb1913d93a528a8c71a6971ae8b156639fe26454eb06f24cfe697d84be867dd6d150d797bae322ec4ea2c971aa7f14ac78fc1425e164650b9196e3acd31a6975382de8a35cb7879d6971863bcbe8b4993331ceb2661dea525c9b639d679266639d6831a631dde7b5d91523e91d9c30e2a83cf423315758ab61cbc47c7db0e2a75c144cd2947e7e434fb47e2a91b34ff41))))
(br 90
(br 122
(k 7 10 0x889cc7f246889233fc9c38a42ef24e90a2240a7a49e1a25c891464b9c4224fe0732ea5ce32704fcba973ace2b74eca45e85eca53d27a9da087349d2921e89276230b2828884fe96b39c652282949c67a5e8908e329868b716e3897c88bbd3abb)
(br 134
(k 8 13 0x2465b9c43ad2a13f909dceb26cb2930b24f5294a87799432a3a75a0e714ec7c3bc9b3287f3bd3d4a52a27426f2183a2e938eb8fa47510a52de3a3be833d09b37a465bca4e2bb0839d695a88b22549d8974e65eefb089fa47272ec276b377936650734a91348cee4d9664228c52c4bc6d1322727a6a7e26e47211431dea38b81fcef3f9187f89d441cca39d877a8e2e18e7328c51d0ceb8f87328e363ac9789d84e2ed)
(k 8 14 0x2949309e4cd1b2371f41c4fd4b8f94b50cd78dbbce642d2e93bb493a2e859768f8de49d444fe3e8387f27f2742df610ebd2b683c74adc15de13c9749c8fa1c28c978f9cc779a685a2ea1b5dda1f689a3ebd0ef35e2e938978fc142eeadc5dde7da0f1da8a041f73f9493f41e3a2ec8ebbcde42cbb2ad4a3ec4b8e6ef1b52650c57d16d72cc34c6b46ce69392f1f04f1cc978b81a64139ace76ef76c841cd278e863c75120938ec9c8ea26161f631e3f1d5d840a248f87b224b39390739a4c41d0e1cd265b8babb9e8638ff27242389ccbb03da7e599d67139c7d0713f35e4e1ae891ec38acc544e3073988dc1d773d76a5424e39a171d4a53d4983ad031d5d83f9de21e171d07f5190e42daa9d1861df4b43af442d7b21075c7d0b8e8858fe7b4ec451325)))
(br 94
(k 7 11 0x17d54419a4bb4d1376c84909026514a1df5b0d352ab75140c140d337a172107f53a0513251024f52e48c9f9033d5d84bc1c90c8d3a14681768c71058fa2c9712ea703fd460abb039dbc3f9a7334eeca928f341c8da7eed9ec85131917623e2a294858ff232dd3a0b7949cc48d76652165ba74c22dc41e82bb09f698ff33113299083fccc8ca9c246a3a0c2d02f5)
(br 102
(br 93
(k 8 12 0xfb2366ac1c3d94a46e0e08fb1d4aef41ec2252814841df1d408fb3bd4a5144cf4225028887d226aa3cc9445452a5471779211df410f652a5428852bbe82719e852bbd360ff512dc8ebbe0f0d1aa35452b1c82c85120fed531c21c63bbca341061529aa76c852a2945b94aef21b1d0a5a0b54274d531e769183dcfd23a19236bbb4e31923693a324fc939a6a1c8e42127359df1504194a5c50e1a1f42f9c53b23a084f8fe5113b4314f50c7994b5e22f5)
(k 8 14 0x22a769f4499da9508ca74e24a9120ff155583fbecf50974989743d4b1953b0c48e5248ca514a9d4f44989d1fcc77dc551d09dd262b052669f933479334e9218d823ea71563bb45063e3cc4b8e63f98e938ac34e247c4b8fe3cd8f15246205214bca5253e8d320e49a2c0838ac65da1de6d49b1c919614662a839fd2a0934bca4398d31027f9191909d93a53414bc2c3f836b4c970fb939fe820fa5188c55eab7))
(k 7 12 0x21aa524286bb428e161cdda4864a1da718684b94682c7d0b0718ac3448c3ae2b2f44d0538a749792f4a8a8cbce24ec4acbc91c349790bb632b323a768909f64a15143a0a519948912f7da3e95063408eb09f554bce29d25e07f3acd751388a53ad5513e97acd2a2cc9da5642ed8c8951d7430cb272424bca31db21328ed2952f388a527e97bb52b1904fd02eb4a9464a4ed90a6e1abb)))))))
(br 80
(br 140
(br 102
(br 118
(br 85
(k 6 10 0x13322b2746c0ff258a82f9cc4f8bed328c7f9fc2c0e73f8d9462633349c50c3683dd84b3335fcfcfefb0bf9fa3613b54d7e7f99c1c9986d4788593799cfcfe12639cac4c4ff130f23f8a539ccd7ef7)
(k 8 13 0x4fc3ad32f713e3ad0e4cc6c414de0df174151a2164fe0e7f2166f4c9074153e584ef24d3a0df33484414de8d2be82a4c4194e4f53b4b8ef10b39a773f37a6458cda4ca0e4853382a7e36bb1d621e663ad338288d7b875a67610a99267f938a5999274cdd70510545d1a4cd1752bdd1e0fe430eb41c7e8b1258a915829ee44d3b0b0ced473f8393f4ec9dc15d66324d3a09321cff27087458873fccc46a8c21c3bd0e7f99c1daabf2667d87118c95a2699d85ee14e7b41c85a0e42cf741edf251124389997669924f7614e9271333327e99c2d0711539a26f79b823ce6890de4386d122a5479c44f9de42d0723c949095536a6636bd))
(br 130
(br 138
(k 7 11 0x18f0b17649c6c498d514aad308529271ba0a2c0e6379fd7a1fc6d5691b31d762ec37ab526992365d81bcda99399d64990b46d4646ceb89a9c28f1b9c8ab1d6d598a7655c5f94618eaf1b9a9395041c6629cd1d3b272abcd58efb0ab354fe498935f9375d9572af5924d8e2f4ab28337045d1e92aca82d53d8bb2acc706f4588d399393fb56621fc63893388638fe41ce7596aafc354fe49ab4c333)
(k 8 14 0x1ab311aa52d443fa24294e220ed5a891121483b54c20ded544afc2f4458e6bf8389375a7415a939389320e9d242898d829ce663a944e94e354ff0722249cc6671f0bd2ae0e9986f27e3663c2c256bf3985fa3cab99830ccd8e1434cd7a8911647906a5ad84cce612b54cc2999cd4a2253349afc9994a49b1c7d8bf99aae62294930999cd4abf75bdc5286109fb1a26360ca899b8932958e24d3a3dc46d153314b0d08d7da66c798845d1a4ca8c1cd327dd8c4593f1b099398fe0e68d5f93f338384cc9c4fc5c4689b9cd4a37926f74cdd6bb))
(br 123
(k 8 12 0x31d765fcfc5dbac5fc7418a3098e3f97f3388aac4dcc7378ab4986344c37aec31a2ebf2628aaae6a29c62cc45d97e0e73344d567b0c727576eb88a34115379b439bac8a9d6c75d84ddd63ad766f176938e8730feab31c9707325ec75dbae229913211622e2e938689b63849a2f0d13245e8a759cc08e9949b1d760e29309b89838b1d2628aa99c4e7175f81ae66898fb45d3339afc21d2622261264e6c755a941fc974c889a5ca18929cdf614e7b99cfc58627159a9430e663cfd1537845899ce4715388ea251521654cc7a3cf5327327aa89128ac4d4abd)
(br 125
(k 8 12 0x2ecab09d5f89d5d9564c4eb177236391531cafa2ebb15657d175d98ec59aa3424d5a29cab31d8a0da75c348a885759cc1b5153acde1045f91b1d7621a1bd2363aee3a99126558559cc53bad7e1cc8f22d8e45c4cc6c379de8bc349192ec75da943f81bd8e9728c43a7421d464cd16930938f89d90f3f8592323e21cab9fcd5471662a7f568a307b1bcfe5187b24c87459234eccc3f98e519271f0638f341438794d55628c9aa2c438fec79dc557ed51aa8d9234d4b0c7c4cc2d8e25c8b1ec8fa664cd1735133928a322c31d05ab234e8a3c553f25c3187b99a2c234879a93f37a8d4e4fc1cd4e4b8d728e91d8cdf1b14e4ba741e52e2465f1bd164d52341b1d76bd)
(k 6 11 0x314bb07353976a5354275771122a2368aa6576354bd17e5ec544d666bb83863a6463946d50611bd1a1bd17528934548a8831ccc752d6463c7532bb1234caf616ef)))))
(br 106
(k 8 14 0x3f4b34b9462c659bed8f1f1464fd8f0b1fa93bb43d9123f50b3b567331a64c459bec4ec1e668583094e7dd645198e6f15a938a9152cc22abf45a370776c4c2762e4ca163cc4c8bf45c162a28cb7045bf64ebf76a6c216f313d8abecfd63879932c725c10ead79a2d2621e8b25d4e49d3308777acc8589dcf5fad313b90a5ddaa5156414bd398b73b4a73fa1e43d6607dccd0e82c5453899bee2abd26687acd1621d050fb48e2a53a16bd242878ed7eacd2e3ec970ef4fdf7150ed7eacd46d709393824df73d0d243a8e3e21c9f1f7232944c90e79a0a938a8a325c22e2a4bc1dda20e7d9fb1f12f458ad47d2e9305f49a747e93a295418a8a0c863e41c3a90f414ec4bbce7a1be0aa724247d2f7d89783bb56625efb41490a0a9ea9c1d65e7d89d82c54909f612f2f83bb56eeb)
(br 94
(br 107
(k 7 11 0x133266fb2361771b8387325c9f90c5d9bc877dcf42668b25c36a66bb7dcbc4ba465862a1cc53a2c53a16972c24bd1748cde58491a632f4fc9ebb7d8a714e83d045dc5c9d92725e7e98bb5fb211156992e13f1b83898a2a8b25df71308b8a88fa2c972627f7688386d1fe2a8b13a539213f5da978d9394847d9dafd2727e9cc8dc1c4ea37151faa28ed4eacd7705)
(br 82
(k 8 12 0x76c6c3f5da730ab23e4e4746f39bdc858fd76b4c7ea0a8a85be271b09b82c9caea764864efd7686f2667989c9399ac56268f7b88abdc4ce0a7bce48da427bbf54e8b09923af31392662b137b8fd1fa8f2427ec6dda1e643d2139a26993f54e970e67988f89839bec90bf489c2c1cd36f744b1c4ce0a7b931414f77e9053de8a41ca2bed2f2ae93a8a999fb053dc22c6f29e72134edb093b4c9fb2140876c847ba0a7ec9c90a0e3b5fa82cee3620a7dcf44c8a64da04891333ce0a7ba2d8ebb)
(k 8 12 0x3dcd30f729d66a327e34e0e91a7442cc53de8a972461cd1248cc542d2ec709d99a160fe639be2a18a8b28c44b1c971462258e31d7f157d869c552722a838a341d6198ccc4b85192f5983c6dda14facc55ef131fa3ed0b3992e4fc47a5dee236ed1cc970f726afb11e45bb4a21f67b8f731de7252b6b23dd7f1589891bf423cc7aca3e1fb232dd3a1cc89a42c762bec2cd6ef712f5663647dfa1573f455eeed93a443b5fa1dafd11b76c1d463b5075f90f11b83bb6261331512e8911545a748d91b25c7ea764eed20e3b41a46d4cc564e3b662bb829433cc25de71d0bfa39da5aced9a89d3b535acc4dee9b)))
(br 98
(k 8 12 0xd7242075214debb2ddee56bac50cf37b8455228d13a22ac746aac31d0e21c9146ab62625cbb07f43a35af35056c9e2645c798b748c9d137bc4441dd61d6a74383f98e870c743bec5d96eeb9e841d0ef32662ddd6fb978ab898b7136489ec63839b1d568925c4093723479a0576256f35bbadef1d113538fd6992e236fd49c8744d210b72ae62f74d88dbec46c8798a42fd0ab21d138dc1dae1267f21c970e6428994ba9cb71079b84c8e73f86aedd624c4ba1c699ee44e364b9d6a71d61f6eb9792725c7ebae4210b399d446dd6637badd22ed)
(br 82
(k 8 11 0xd32368b043bee2a44e16c710e8d95610e82c352e21d0543516931567585593e796989bc9c21e4f0d13b3ca2627e0a24d0f1b4582bc6d2eed10622e7693d563b50d4b86f21c59c348145835a1c9b0eb17d6654e261bc8ba269997de68b63bdc41cfd9d8fb4bcf74c836cac4f22e0a05fabcbcbf25e55d458297f3b0f27ba0a5fc9ceb8689b06f368f28313b4cd233ccde8b40882a7a7926c3c8f327693ace0a7ba2d8ebb)
(k 8 13 0x10b3dcbb1ee9b0bb7db5c1f6a36b915898599128ac4dee8d1ae75a64939ae2fd1f17ebb7590b8988d09e59aac98a6c5993345e631310e92899a762e22d0231cbb2728b11620d8e6124e91468810612ecbe278fec74cbadef112162662a1ee5dcc536236236fb51c548da2a2a6fb98aedae454498fb4091a4caec4bd0e4cd17264bef71ee1fc995d9266975c1425c7f938694c6664ddee455312bf078d91522a7ec9c15727829ee3ddfa51cc5364cc7f1a65d91321e3655cc42ee6e2ec978d93a692365591b34a8dae1ac274f63f984438fe651324f90e7913e28d0e24c8d26c49a1e1a1274590a5d97c9b24e5190a8740cc42ee6e28c978d8a325e1a1fcb74e9a5d62dc5195f4996e12f759279fa4d0f1b0a33ddd63de4f0d02cc9d0e3dd6e9d1468987f7baad22ed))))))
(br 76
(br 102
(k 7 11 0xf70ff150639fe2a22a7f22ac7858810fec70ff131d631cc30d1164b8fe63c95eead03dcf33998f498f8d307b3ccfe4fcdca89a761839071ee83cdc41d0b76a048a8eb455eec79289b42d2728693bac4a8929fcab511ee1fea28587b93891a567f23f4349dd66186aec45456a5dee11563a2c4958ebb2468a9fde61333ccfebb0d3227333faae0ec5)
(k 8 14 0x2ed0b3dd5d1e63cd7618e8dbbe1644dee3cc759e6bb18f0b0c7499362dc9b75bde4b1d0ef4393689a4e75846d3f49a1c9b44d278589b3ad76545132941948f93bac75a4e9b7bc3489a0e1d7073bc9397635d1349ce7371d67b87bc7c9b93a3e9227ea5a1c9b2564dc4c959372715993bae1aed2969791512e5d98ea58290d495ee1fd2f1da46d77056b886c1c3b61b0510220c871fd8e23e3fc9e1a204c792bddd61511bd1621c9b6392e3fbdc5a89b34d274586124675c9cfe1d63fc9d1b4bbb626ad08b7b83bc9fa4e9cbcc42d2e83a4d6a878e86998f231ee9741e262ec970bb99c1daec5))
(br 68
(k 8 14 0xf73f4ed0eb76821da6eb8388d828a52b676bacd77eacc7b9fa3b476c55360738fbf499bde3a122f70eda4bf64e0ed98bde26bf077c6cfa06941692eb0818fcc5fa26292b1d1b8e83f637317691f11343bdd0b20a7ba2621d2575a748592544def1d0afd25d610f1f8e91f415ae17e1234b43a0b1f2bea9891a4bde62fd0f73f662ed6a8d30f33dd3642c27aeddf1d12777843bac5fc9c82b5e3e20b1f3de62fd24e4d91f1d698bf5a6ed52ad46988b31c126f76a83fbdd56919390b0fe69a362464eed0aa468873fbde26545392744391a3fa0a34e0ed5115798877bb1dd62a25d8bb9ca044ba0e82b5451aadaead1ee2464e3dc638c75aa1e3a236ed09731d0ead0f763aae2644c5aa1daec5)
(br 156
(k 8 16 0x41c79c7d0b19a2ce26f72ec8f8ad15b137b8a51e6cd5da2c7b9fa4e8529ef1335c63bad5a3dcf31764ec1d9b331ee759ae89913226f714a55c1d9aa70d28e9d66b8bf10b26cbf77a0f1d3ac1f60a79a1713498fd42daa474fd52ad42fc79bde3e3f4ad1eed541dd64542d6430b11b82aedae18f0b11756bde27551fa799071e63546aafdfb1f5390510263bf445cc782ab450d278293731de6cd5d8ef8a8afb349b1333cd9abf2b45fc4def311271465fbad138f9ee1370b41c5ac9c7b8a55ac4c28d135a8bf539177b976eb2163adee5d94ecda8882ad479c74859ef1312e83b353b0d14e5aa9e2d60e31cf741e262d4871138bbdd363f5ae29c89c5cab20e55bcd9ac5)
(br 60
(br 164
(k 8 13 0x15b0b19abb19af72365583f9a6ab66c543e8ab6687badc8744c18d6eeb5aa743ad3a7e87bc9ceb8690d167270f786c4c47d27869faeb499d4539050eb8698ef35d90d3aa2aa50d73360a858eb7b9270b57bbac47dd6fd3a8eb0eb3fab4829eecd8a8b717e8720e59aac7587b9ecb33ae4eb54eb54435d621b3111f16f07a292786bad2628a86bad0e24e438ef49d170d5287593c6b89d7598c32a7c75a955a41cbf668d712741d2b5bbac899ae66826e4e95a0eb72b5d6631d6294eb939273ac93c4d5a44d7e876a84dc9ca334c7bb3556ed)
(k 8 12 0xf712f7b876bde262831f3dced75c347b856bb5ae13a6ab4c56bcc5bbdc8391718c8756bb5d613a8abcc5f9562fdaaf717eed66c9453833503073cd7610e4dab4a18ad9ab3469295ee8a90d1eefd3a883adcfd26c46d6e630f74dc5c1cd4b5a97e871466999aab76cc40cd79c953a1e72720ad724a41d5a86bac4cde683b3486a957621f25059c9ccd92bce161aa2cc5b9aaeb4ec94354a5b28cd49c92a4eeb4ec35ee0872adab2514b318a90727e93a673746c7b9466999a34d4aab17e5589d2ad5a41ca5a4e7597e872adab2527e26e361a6a525e2615a912629b1365fa964e41d174c53f4ac5a8835697f2775c35db59))
(br 164
(br 52
(br 118
(k 7 12 0x1d70d49ad425eeb5b97e5ab547b8d32ec85c9d4a2eca36b99a49c4b966f78985fc7c8fbdc4be8b0724f0d75d7c898eb44cc24364266d34899d6518d342d2e3357e09318dd689a755a20e39d14a5a4f0d25649e164acd73ad27bd8d349e26d55aa1c3ad3a22c75a26935a841e6675afd9b05)
(k 8 13 0x414fd1d50b0755b97ef708b468eb22ca31fcfb150eb5b9665f9169d0a341492bde2a3ad3a1d6bf44c5d87f99c1493a262ddd6f730ab479818ef33fab62a0ad99c153a04393d2655ab475afdee3dc2365683c1463bcd76cd20a4750e1d693c351b1fac73087d18efd1d693c34ea1e6b721c9089743a4e89a4c899d61649d13126eb21a6396e4398424e9e24d7e2fd36757b8fd16e52c6c52b1d761fb1f09743c2cf707b8f9de2cdef270b37bc4c3dc7ec7d0e41c92bdd6eeb4ead4439fa0b593a1c5ac4c4ad561fcc756b35e616e55d3c43ab443a6deec5))
(k 7 13 0x176244d78a8bf1ef1326cd730a344587b20a8b5da941fceb8695621d3aed10e48855a1c9b8e8ad2ae263b4fd6bb14538ea24e6ba3421c7f3dd22ad8a88a97e871d6a74e8528b32fd0e8b1362dc8775a75dad51335f933113999fca35398a31d76314bb798ab2ecbf7b905156f76a831d16f320aa752826705468735290ebf2addacd))
(k 8 12 0x34cb74146996ef31e67787f1333fb549d83c549295a1cc9b12e875a9ae27f0d49d1303fc955acd79c2c8287599b25799372760ebb1172cd5a53cbf8e8a1cc5154d85ba74ad355d60fead2fd9a0bf759672516a5697f318989d2cc93bac1fd6a9b0c24eab49b8c24eafe1af72261d707979159591393843b566241cbf07b1fc75a1d3aad16609e912ccbf43b564a2dcb321c1fc4b8feeb3089720e4f49d22ad0934592f2fcf63f8859bc9b52ca59372743ad61aed27e35c85a1dde4cc66aee0e1158e8b52b64e8726231e9b131561fd5a8684fcce0ecd79849d370d44deec5)))))))
(br 98
(br 123
(k 8 14 0x24f434cd253d429d871f16a5588b56c4c26e3a2acad1563cd5b0d28699c659a14e1fd56cd2329d24a52d2786ad58613aa72edeb3f13a638c75589b30c31cc227c4ca6bd56a10e63c74f55da2451d3f49de66188db0e3e4dd1b7ac5486a325a95a233638e81dce70d47c8dc64464772dce743668772168317639d0dea15b97c3496c645ac7c9f89e49496c654e47c7b21a775ad0d8623339029d169f2d09db48fe48ab4ab055d3e5ab589a5c47a3e4b4b5d0e1a4b447aa623cf74311ef38c8c72d48b25c2674f4beb23ea3e1461a0f679c9c978ca463a25ca19cc9d09d9f84ea465e87c6452c730e69797c34274fa1ec29d227321aa2a5e871f6194531c3e8c744c7ca7a328f8981f5432f85ad0d1f2707b5a84f4892e1238539cbc23d165a87d50c3ea9c8f4eccdeab3)
(br 122
(br 102
(k 7 12 0x22c7f2dca72ecab13a42e6e55c545d9ec95a16436469726687a4248d2b4dc6983fc8d772107f4e92b39cfd0f2521fc9f4e87f55cced2510bb43c970978da1ec35b8d31a699aec7f25d4e34c731fc2893e2ca5d568d17622c7f2dc1868abb918910ea2ed152f19)
(k 8 12 0x53966911662462a839cc83a2a5b9074555a49d4b4cd668b0e69390f619fc2b72743e868d945244aca72b591a5c2cd16282a2a930f4b8a73f84cce6b329294a5d6a5d12e4597627a661cd2730c939773313c13d86398be2968d8adb53a50d3317634e2a99cdc296b52ee464bc6e3a20e59a2c8d8b52de46971ae4d85d2faee1b2112e0614ed15335d8972ec97c9d1b0f683ccd6a1fc2756ad316642d4b46d6a97b38a7266b527e858b58d8b52ce969705b2d53abb2f89713abb12193897cce0e3d891d2c97c6d2eb529693a66b345a1c4cc4788f93ad493acd16116a6c9c83cccfe1fc939ec24e8f5ac8c3fc1c27e4eb369921514559665ac9d1b0ada785596a8fa3d2d2f13))
(k 8 13 0xd30e6c72ec0bf3f43a5c2b4b5438b72d6432717624e8fa5692c852ed70911cda628b274bc4c5d91347d2b4652ecd0ab668ab898cd9c8d7156cd9f87f116d70466a67f39956cd9992f0b543d2c97b5c91a66cd5dc1c9090e05949d655a0ca875991525c8a92eb72cc46d2e599ac31e46698c746d2613f85b1d66878e815a8b59c9d862ec2d65e216ab90a5daeef048a96ad11e63acd0e063acc93ad431e9e9faeeb224659d3d3f4342ee7f07a5a1e3a27e7f1668b0fe2cd1695618478feb511eb310e5689159b1e2618e3fc94638fead24abb136256515b847cb6bb34d0f21a7f07bb4a5a21ca2c756c8c114510a28d5b89d31d5a1dc879cc7f55a3f151163f84091628aac9fce73343d6e0e70f27e8787717e667f5588fa7e8728a206669f13751e8a9ca661467e7f5dc1d9af3)))
(br 86
(br 123
(br 143
(k 7 11 0x8ca9420ea6275e62d49fc6526126b727566910c28a89e5a9192dd3a4593f11327454fec30b713af313a63d0ed2136409be0a4fe32cd13a0fe9d4498e5288d1fc489949d4b863a35671308cd142bd25163b46129c9ca86972869c95e1a26ca2c647f409455348c9fd3a0f719116418f68d03d984be4e4ae9b1fd8eeb)
(k 8 13 0x13327ef313a4dd0cb31261ee6651d2728f1524f3f798c7a1b349396e3f8b75984ecfd0f1fde6a1b0ca19664fd2f43c7f4e8b363bac4fd2227f336693f6193f7582dc939fa441367b63b34295224eb0c17ca9a450214e3fcfc774e89b1ed8eeba18911224eb0c5b8ee2f92f63bad67191662b90228a714e843acd8e25c65204c7378eb50c7d3fc4c0feeb1c91927a2a11327a5cb345652216a19e42de86b516551523194088ac3c4f25c44a2a7f558499fc9fc2cb72669fc645b85b8fe5a93d2f4321622d6eb34ebd424eeb3f8cd3d48cbac94863cb59b0b0772dd221dc875a9d642c1db4348a4c499667b2f8eb2867b3fc9e7e286cd09112293a196727122948c21fcb34eb0e5f0d))
(br 122
(k 8 13 0x1fc2ae266b99ad316a0a25ac9cef4582799a7b3f8911fc93ad52e1a69753ca4185133f9a624f134b83cb4c970614a4f24fe327f66c2c1df1b4591b4b88d1e4fe34ca5a5e93a5c7f55c544fd9a334c21fcb594817e672946c77d2c378fecd2baec25cbb859de3bc25e4e69894a5dde79a592712f3f0a713e32698ff332823cc565e247271a63fccc93c2e262722dc4fa1ed3b49449390f858a725c9f6987b204fe7926625ceb2ec659a9d)
(br 130
(k 8 11 0xbb23f150ab31e2a21a8b1a6c776863bbd76a516614ad31fe6618f3349e3e1fc22d4ad328a9714b2776c4c24c9d4593324e89454fec30514a576c9d164a45a8feed6992911393a36ed4b894cad2d5142f8ff271a71b5db5c14997897b4e669d83869a4e3fa7425e5e99a4eed898938c79cbb452cce321399595350c9f93bb61aeb11f4984a5a64b95c4b8d34cd133faad4e1ae1e67f8695c83a3e3fa048fb1d761d7490d399c1c75c650d47d3acd)
(k 8 12 0x1fcc743d64d70fe4b8919fc9793c4c4bd769987f898ed17676d146692f3356e4cc66c7da64bc5d99b3347e329d0acd467e4adda3363f0d75c1c1225aa4d0e2746392269bb4bba5a5e1fd860bb85d652f6bbbc8a94a275154941fe2aef47d0e294efa588b22a7f61915083923869fd760fec78ad641a69d92a1b4b7585993e3fa168fc9e2612b0c32d4a61b3f25b071275598e83a3f15025e16ab4a64a252818f93f3ae1a9308131e4a8f92d47c63943545d73f86aec8a8a2bad158f81298597d8e3f83fc7dd73f869691e4858eb698fe5d92a759af3))))
(br 102
(br 122
(k 7 11 0x45411eeb8ca9c1fca72892e23c7d24ca7758d746d2706d699413f9414bcfc919434bc3e164fc8da47674dc4de821cc7f469f42747f46a3e2a4fd1b12f432868d94393846a3e5eeb7badc24eeb6b8378bf3f27e361bc839fc1bc7f3ea864cd296bcfce648d2724e1e5418584b8a33acd6758ccfc3aa5230a7e1a42d434643ea860b2eb9f97c3ea7d3abb)
(k 8 12 0x16e5dc7c5b9d689bdc47d7655c1c7683ba564dd0d4e13af30a64dbdc7ba0eed5b87b29e4dbcc29936275d6f71da408b734d3b075d8768c77baac79879c55ee8391541c4798ef775adc7b89f7993783aed2b2509d31c8f7b91f13af75390723641e6675c145289d25ac79f84e98f432a68f75bdd6e274c741c36943a28a1cfd8e31dd6f75d91b27e8fb1d0715650c61a371f23c30926c7528a723ebb28647addd6f74ac644fe164fdee2329d29c50c9b02c92b1f75c654e13b1926d4af76191f41c41e7e42d8ef324693bac18f4326d4a0a19ce17190be9b9f85f23d1b75bdd6e29c9b09b8fa947d3ac47c9b5284ac644d9b4a1b1e7e47dd6f71418f882a831f2833f4dbcc27c3f9373f7991f2333f75c1d770d))
(br 122
(k 8 13 0x59d7c3ad1e224ff430b3308e627b4cef14d24ceba5a2690875d2d13486929cc9c5b9a644e4e468eb2468bcfc4794b278fe4ac9e1a24e69a2449cd33ad1e5196e1ac4f4b9c53b2912e2093346d122ba939fc449cd2a2528da67674950f51841cff3349e270b10d9493a44889ae8b71370b0652de8fa6a1a26ebb432ccc242c1869d97846a764a2348bc3653434b93305fa7a4d131264dd0c1dc9e26c932f8ff0d1292269a2866324dd68f0632348947ace4ef70e2254c21bd122866b9c46ba546ba26362365217cef0fe38ca61a224ef16e7797d3abb)
(br 134
(k 8 13 0x1e682927778ef4ec7c21ca335ddf0b2ec13f85a4d0e4d877cfc77c6dae898d7294914ac89a9648d8e7726e4e75bb42ce4e2962661850d1f277592724f3f29449e7e49d1e8fbad36f724e30a5244cd749e162cd1d0ee5b8fec30c23da6c9489b30badee41c3bcda9b35ceb5d87b1ee48e4e4dc4c13c619fa9648e4e3bd764dc749fa4ed724e9fbadda951e6758ef49ceb8f8d744d27858d73ad7630ca592f132e613a91b0c9c1dc8f12e47c7e4eeb22644e965d88f9392775a6dee0544e72b5292248d37271de97a7e8d891a6e4ed70977b83fa6e4f1327e4a549939059cbadda71)
(k 7 13 0x1db053ccf71ae35d278289d475e6474225864d94a48c9c23e4e4dbadef1f044c7ced82875c7d0b7985991f23dd6612164f25c1963e47c9def133bc8fa26758ed6bc1c6b85d93aeb839292268ec2c75aec9d79885a1c5852648c9d1313ac30f69b11a23d6e47c8f4dbadee08d26def1309749deec311aeb133798c78592742cc326ceb7bc751325))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [101, 115] [103] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
